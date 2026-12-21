# What the watcher and a reader may do

The [goals](Purpose.lagda.md) describe what a client can observe. Here a
run consists of inventory decisions, timed inspections, publication steps,
work orders, responses and resource accounts. The dispatcher must use the
same history for all of them. Otherwise a fast search from one run and a
complete index from another would appear to satisfy one contract.

## Charge each obligation to a real input

Look up the independently selected item before looking for its artifact.
If the passage is required, absence from storage means pending work. A
blocker must be attached to this item. This order matters when no index
rows exist yet. An iteration over stored rows cannot detect that case.

```agda
{-# OPTIONS --safe #-}
module Muninn.Service where

open import Muninn.Purpose
open Reference
open Trace
open View
open Query
open Reply
open Limits
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; suc; zero; _≤_; _+_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤m+n; +-monoˡ-≤; +-monoʳ-≤)
open import Data.Maybe using (just; nothing; Maybe)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.List using (List; []; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
import Muninn.IncrementalEventual as Timer

data Cell (cause : Maybe Cause) : Bool → State → Set where
  excluded : Cell cause false absent
  queued : Cell cause true pending
  stored : Cell cause true ready
  waiting : ∀ b → cause ≡ just b → Cell cause true (blocked b)

present : ∀ {b s} → Cell b true s → s ≢ absent
present queued ()
present stored ()
present (waiting _ _) ()

selectedCell : ∀ {b k s} → Cell b k s → s ≢ absent → k ≡ true
selectedCell excluded p = ⊥-elim (p refl)
selectedCell queued _ = refl
selectedCell stored _ = refl
selectedCell (waiting _ _) _ = refl

explained : ∀ {b k s} → Cell b k s → ∀ x → s ≡ blocked x → b ≡ just x
explained (waiting _ proof) _ refl = proof

cells : ∀ {e t c v s} →
  (∀ i → Cell (obstacle e t c i) (needed e c v i) (item s i)) → Inventory e t c v s
cells f = record
  { accounted = λ i neededHere → present (subst (λ k → Cell _ k _) neededHere (f i))
  ; genuine = λ i → selectedCell (f i)
  ; justified = λ i → explained (f i) }
```

## Audit, publish and finish the missing work

For release qualification inspect the history backwards at the five-minute mark. A completed scan
or an external interruption must have occurred in the interval. Silence is
neither. A scan incurs a publication deadline and a later item deadline.
Each debt follows its original observation. New notifications do not move
those deadlines. For instance, an edit whose event was lost is discovered
by the next audit, even when another checkout generates events continuously.

The scan only needs stability **after** discovery. This is stronger than
assuming that every edit arrives in the event stream. The terminal time is
arbitrary, so an outstanding failure cannot be excused by a past success.

```agda
interval = Timer.auditInterval * 1000

record Schedule (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    checkpoint : ∀ a c → Σ Time λ u → (a ≤ u) × (u ≤ a + interval) ×
      (Running e c u → audit h u c ≡ true)
    commit : ∀ u b c → audit h u c ≡ true → u + build l ≤ b →
      Stable e c u b → published (view h b c) ≡ just (revision e u c)
    finish : ∀ u b c i → audit h u c ≡ true → u + build l + repair l ≤ b →
      Stable e c u b → needed e c (revision e u c) i ≡ true →
      During u b (λ x → obstacle e x c i ≡ nothing) → item (view h b c) i ≡ ready

suffix : ∀ {e c a b u} → Stable e c a b → a ≤ u → u ≤ b → Stable e c u b
suffix stable au ub x ux xb =
  proj₁ (stable x (≤-trans au ux) xb) ,
  trans (proj₂ (stable x (≤-trans au ux) xb)) (sym (proj₂ (stable _ au ub)))

module Progress {l e h} (s : Schedule l e h) where
  open Schedule s

  scans : ∀ a c → During a (a + 300000) (Running e c) →
    Σ Time λ u → (a ≤ u) × (u ≤ a + 300000) × (audit h u c ≡ true)
  scans a c healthy with checkpoint a c
  ... | u , au , end , tick = u , au , end , tick (healthy u au end)

  publishes : ∀ a b c → a + 300000 + build l ≤ b → Stable e c a b →
    published (view h b c) ≡ just (revision e b c)
  publishes a b c due stable with checkpoint a c
  ... | u , au , end , tick =
    let deadlineOK = ≤-trans (+-monoˡ-≤ (build l) end) due
        ub = ≤-trans (m≤m+n u (build l)) deadlineOK
        rest = suffix {e} {c} stable au ub
    in trans (commit u b c (tick (proj₁ (stable u au ub))) deadlineOK rest)
             (cong just (sym (proj₂ (rest b ub ≤-refl))))

  repairs : ∀ a b c i → a + 300000 + build l + repair l ≤ b →
    Stable e c a b → needed e c (revision e b c) i ≡ true →
    During a b (λ x → obstacle e x c i ≡ nothing) → item (view h b c) i ≡ ready
  repairs a b c i due stable required clear with checkpoint a c
  ... | u , au , end , tick =
    let deadlineOK = ≤-trans (+-monoˡ-≤ (repair l) (+-monoˡ-≤ (build l) end)) due
        ub = ≤-trans (m≤m+n u (build l)) (≤-trans (m≤m+n _ (repair l)) deadlineOK)
        rest = suffix {e} {c} stable au ub
    in finish u b c i (tick (proj₁ (stable u au ub))) deadlineOK rest
         (subst (λ v → needed e c v i ≡ true) (proj₂ (rest b ub ≤-refl)) required)
         (λ x ux → clear x (≤-trans au ux))
```

## Commit or retain

A successful replacement carries the source observation that produced it.
A failed transaction has only the retain branch. A successful removal must
have independent authorization and a disabled checkout. Carrying forward
a previously published version is permitted while work is pending.

```agda
data Move (before : View) : Bool → Bool → Bool → View → Set where
  retain : ∀ {permission failed active} → Move before permission failed active before
  install : ∀ {active after v} → published after ≡ just v →
    Move before true false active after
  remove : ∀ {after} → published after ≡ nothing → Move before true false false after

outside : ∀ {s f a next} → Move s false f a next → next ≡ s
outside retain = refl

failed : ∀ {s p a next} → Move s p true a next → next ≡ s
failed retain = refl

survives : ∀ {s p f next v} → Move s p f true next → published s ≡ just v →
  Σ Revision λ w → published next ≡ just w
survives retain prev = _ , prev
survives (install proof) _ = _ , proof

record Storage (e : Reference) (h : Trace) : Set where
  field
    step : ∀ t c → Move (view h t c) (mayChange e h t c) (failedPublication h t c)
      (enabled e (suc t) c) (view h (suc t) c)
    captured : ∀ t c → Σ Time λ u → (u ≤ t) ×
      (∀ v → published (view h t c) ≡ just v → revision e u c ≡ v)
    content : ∀ t c v → published (view h t c) ≡ just v →
      ∀ i → Cell (obstacle e t c i) (needed e c v i) (item (view h t c) i)

```

## Progress when an audit runs late

For each starting tick find a finite checkpoint. For each checkpoint give
a finite delay to publication and to repair. These witnesses may differ
between checkouts and between successive edits. A machine which never
audits cannot supply the first witness. A machine which repeatedly
publishes and loses the result cannot supply the second one. The fixed
schedule above is checked independently for release.

```agda
record Worker (e : Reference) (h : Trace) : Set where
  field
    scan : ∀ a c → Σ Time λ u → (a ≤ u) × (Running e c u → audit h u c ≡ true)
    installBy : ∀ u c → Σ Time λ delay → ∀ b → audit h u c ≡ true →
      u + delay ≤ b → Stable e c u b → published (view h b c) ≡ just (revision e u c)
    repairBy : ∀ u c → Σ Time λ delay → ∀ b i → audit h u c ≡ true →
      u + delay ≤ b → Stable e c u b → needed e c (revision e u c) i ≡ true →
      During u b (λ x → obstacle e x c i ≡ nothing) → item (view h b c) i ≡ ready

module Durable {e h} (s : Worker e h) (db : Storage e h) where
  open Storage db
  open Worker s

  observe : ∀ a c → Σ Time λ b → (a ≤ b) ×
    (During a b (Running e c) → Σ Time λ u → (a ≤ u) × (u ≤ b) × (audit h u c ≡ true))
  observe a c with scan a c
  ... | u , au , tick = u , au , λ healthy → u , au , ≤-refl , tick (healthy u au ≤-refl)

  publish : ∀ a c → Σ Time λ b → (a ≤ b) ×
    (∀ t → b ≤ t → Stable e c a t → published (view h t c) ≡ just (revision e t c))
  publish a c with scan a c
  ... | u , au , tick with installBy u c
  ...   | d , installAt = u + d , ≤-trans au (m≤m+n u d) , λ t due stable →
    let ut = ≤-trans (m≤m+n u d) due
        rest = suffix {e} {c} stable au ut
    in trans (installAt t (tick (proj₁ (stable u au ut))) due rest)
         (cong just (sym (proj₂ (rest t ut ≤-refl))))

  convergence : Convergence e h
  convergence = record { observe = observe ; publish = publish }

  repairAll : ∀ a c → Σ Time λ b → (a ≤ b) ×
    (∀ t i → b ≤ t → Stable e c a t → needed e c (revision e t c) i ≡ true →
     During a t (λ x → obstacle e x c i ≡ nothing) → item (view h t c) i ≡ ready)
  repairAll a c with scan a c
  ... | u , au , tick with repairBy u c
  ...   | d , finishAt = u + d , ≤-trans au (m≤m+n u d) , λ t i due stable required clear →
    let ut = ≤-trans (m≤m+n u d) due
        rest = suffix {e} {c} stable au ut
    in finishAt t i (tick (proj₁ (stable u au ut))) due rest
        (subst (λ v → needed e c v i ≡ true) (proj₂ (rest t ut ≤-refl)) required)
        (λ x ux → clear x (≤-trans au ux))

  recovery : ∀ {l} → Recovery l e h
  recovery = record
    { frame = λ t c p → outside (subst (λ x → Move _ x _ _ _) p (step t c))
    ; rollback = λ t c f → failed (subst (λ x → Move _ (mayChange e h t c) x _ _) f (step t c))
    ; retains = λ t c v prev a → survives (subst (λ x → Move _ (mayChange e h t c) _ x _) a (step t c)) prev
    ; origin = λ t c v prev → let u , early , source = captured t c in u , early , source v prev
    ; repairs = repairAll }
```

## Account before scheduling

An unchanged ready input cannot receive an expensive work order. Count every
attempt, even a failed one. A warning may be emitted on entering a condition,
never on repeated observation of that condition. The release workload accounts for
resident memory separately, so exceeding a cap cannot excuse repeated work.

```agda
data Order : State → Bool → Work → Set where
  reuse : ∀ {s d} → Order s d (record
    { parses = 0 ; embeddings = 0 ; publications = 0 ; duplicateWarnings = 0 })
  schedule : ∀ {s d} → (s ≡ ready → d ≡ true) → ∀ p v w → Order s d (record
    { parses = p ; embeddings = v ; publications = w ; duplicateWarnings = 0 })

saved : ∀ {w} → Order ready false w →
  (Work.parses w ≡ 0) × (Work.embeddings w ≡ 0) × (Work.publications w ≡ 0)
saved reuse = refl , refl , refl
saved (schedule change _ _ _) with change refl
... | ()

quiet : ∀ {s d w} → Order s d w → Work.duplicateWarnings w ≡ 0
quiet reuse = refl
quiet (schedule _ _ _ _) = refl

record Meter (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    orders : ∀ t c i → Order (item (view h t c) i) (changedInput e t c i) (work h t c i)


economy : ∀ {l e h} → Meter l e h → Economy l e h
economy m = record
  { reuse = λ t c i r d → saved (subst (λ x → Order ready x _) d
      (subst (λ x → Order x _ _) r (Meter.orders m t c i)))
  ; quiet = λ t c i → quiet (Meter.orders m t c i)
  }
```

## Read once, then construct the response

The independent ranking is formed from the actual pinned availability mask.
An exact page takes the requested prefix. Approximation can use a different
pool. A miss counts against the release workload. Every returned hit
must come from a visible input. The proofs below trace a hybrid winner
back through diversity, deduplication, sorting and its candidate leg.
For example, vendor weighting may move a lexical hit ahead of a vector
hit but cannot introduce a third source. An unpublished checkout
can provide guidance but cannot provide hits. A report is computed from the
read point, including the negative case. A Boolean supplied by a client or
stored in an old status row is insufficient.

```agda
open import Data.List using (take; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)

subset : ∀ {x xs ys} → OrderedSubset xs ys → x ∈ xs → x ∈ ys
subset (keep order) (here same) = here same
subset (keep order) (there later) = there (subset order later)
subset (skip order) found = there (subset order found)

fromPrefix : ∀ {x : Hit} {xs} n → x ∈ take n xs → x ∈ xs
fromPrefix {xs = x ∷ xs} (suc n) (here same) = here same
fromPrefix {xs = x ∷ xs} (suc n) (there found) = there (fromPrefix n found)

open import Data.List using (_++_)
open import Data.Nat using (_<?_)

appendSubset : ∀ {a b c d} → OrderedSubset a b → OrderedSubset c d →
  OrderedSubset (a ++ c) (b ++ d)
appendSubset empty r = r
appendSubset (keep l) r = keep (appendSubset l r)
appendSubset (skip l) r = skip (appendSubset l r)

insertOrigin : ∀ score y xs {x} → x ∈ insert score y xs → x ∈ (y ∷ xs)
insertOrigin score y [] p = p
insertOrigin score y (z ∷ zs) p with ahead (score y) (score z)
... | true = p
... | false with p
...   | here same = there (here same)
...   | there later with insertOrigin score y zs later
...     | here same = here same
...     | there rest = there (there rest)

orderOrigin : ∀ score acc xs {x} → x ∈ order score acc xs → x ∈ acc ⊎ x ∈ xs
orderOrigin score acc [] p = inj₁ p
orderOrigin score acc (y ∷ ys) p with contains y acc
... | true with orderOrigin score acc ys p
...   | inj₁ old = inj₁ old
...   | inj₂ rest = inj₂ (there rest)
orderOrigin score acc (y ∷ ys) p | false with orderOrigin score (insert score y acc) ys p
... | inj₂ rest = inj₂ (there rest)
... | inj₁ new with insertOrigin score y acc new
...   | here same = inj₂ (here same)
...   | there old = inj₁ old

diverseOrigin : ∀ path seen xs {x} → x ∈ diverse path seen xs → x ∈ xs
diverseOrigin path seen [] ()
diverseOrigin path seen (y ∷ ys) p with frequency (path y) seen <? 3
... | no _ = there (diverseOrigin path seen ys p)
... | yes _ with p
...   | here same = here same
...   | there later = there (diverseOrigin path (path y ∷ seen) ys later)

fusionOrigin : ∀ path tier vectors text {x} →
  x ∈ fusion path tier vectors text → x ∈ (vectors ++ text)
fusionOrigin path tier vectors text p = origin score (diverseOrigin path [] (order score [] (vectors ++ text)) p)
  where
  score : Hit → Weight
  score h = combine (tier h) (contribution h 0 vectors) (contribution h 0 text)
  origin : ∀ s {x} → x ∈ order s [] (vectors ++ text) → x ∈ (vectors ++ text)
  origin s q with orderOrigin s [] (vectors ++ text) q
  ... | inj₁ ()
  ... | inj₂ found = found

selectedHit : ∀ {n ref xs x observed} m → Page m n ref xs observed → x ∈ xs → x ∈ pageUniverse m ref
selectedHit {n} words (_ , refl) p = fromPrefix n p
selectedHit {n} exact (_ , refl) p = fromPrefix n p
selectedHit {n} approximate (_ , a) p = subset (Approx.candidates a)
  (fromPrefix n (subst (_ ∈_) (Approx.page a) p))
selectedHit {n} {ref} hybrid (_ , a) p =
  subset (appendSubset (HybridPage.semanticOrder a) (HybridPage.lexicalOrder a))
    (fusionOrigin (Ranking.pathOf ref) (Ranking.discount ref)
      (HybridPage.vectors a) (HybridPage.text a)
      (fromPrefix n (subst (_ ∈_) (HybridPage.combined a) p)))
selectedHit {n} structural (_ , refl) p = fromPrefix n p
selectedHit {n} notes (_ , refl) p = fromPrefix n p

flag : ∀ {A : Set} → Dec A → Bool
flag (yes _) = true
flag (no _) = false

positiveFlag : ∀ {A : Set} (d : Dec A) → flag d ≡ true → A
positiveFlag (yes proof) _ = proof
positiveFlag (no _) ()

negativeFlag : ∀ {A : Set} (d : Dec A) → A → flag d ≡ true
negativeFlag (yes _) _ = refl
negativeFlag (no absentHere) proof = ⊥-elim (absentHere proof)

describe : ∀ e h t c → Dec (Healthy e h t c) → Report
describe e h t c check = record
  { snapshot = published (view h t c)
  ; source = revision e t c
  ; coverage = item (view h t c)
  ; obstruction = blocker e t c
  ; claimsComplete = flag check }

accurate : ∀ e h t c check → Truth e h t c (describe e h t c check)
accurate e h t c check = record
  { generation = refl ; observed = refl ; inventory = λ i → refl
  ; reason = refl ; sound = positiveFlag check ; candid = negativeFlag check }

record Packet (l : Limits) (e : Reference) (h : Trace) (t : Time) (q : Query) : Set where
  field
    read end : Time
    accepted : t ≤ read
    sent : read ≤ end
    check : Dec (Healthy e h read (selected q))
    rows : List Hit
    observedStreams : Streams
    noView : published (view h read (selected q)) ≡ nothing → rows ≡ []
    page : ∀ v → published (view h read (selected q)) ≡ just v →
      Page (mode q) (limit q)
        (ranking e read q v (usable (view h read (selected q)))) rows observedStreams
    authorized : ∀ v → published (view h read (selected q)) ≡ just v →
      ∀ x → x ∈ pageUniverse (mode q) (ranking e read q v (usable (view h read (selected q)))) →
      allowed e read (selected q) v x ≡ true
  encode : Reply
  encode = record
    { delivery = deliveryFor q (published (view h read (selected q)))
    ; readAt = read ; returned = end ; checkout = selected q
    ; report = describe e h read (selected q) check ; hits = rows ; streams = observedStreams }
  visible : ∀ hit → hit ∈ rows → Σ Revision λ v →
    (published (view h read (selected q)) ≡ just v) ×
    allowed e read (selected q) v hit ≡ true
  visible x found with published (view h read (selected q)) in snapshot
  ... | nothing = impossible (subst (x ∈_) (noView snapshot) found)
    where
    impossible : ∀ {A : Set} → x ∈ [] → A
    impossible ()
  ... | just v = v , refl , authorized v snapshot x
    (selectedHit {limit q} (mode q) (page v snapshot) found)
```

## Observe every arrival and account for every sample

A prepared packet without an observed reply is insufficient. Match the
whole packet to the actual response at the original arrival. A reconnect
does not restart the clock. Check each observed packet, even if a
later removal cancels the ticket. The release check uses these same replies
for individual deadlines and for the independently selected cohorts.

```agda
record Readers (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    admission : ∀ t → Admission e h t
    receipts : ∀ t → intake h t ≡ decisions e h t
    irreversible : ∀ t u id → t ≤ u → expired h t id ≡ true → expired h u id ≡ true
    cleared : ∀ u id → expired h u id ≡ true → held h u id ≡ nothing
    firstLive : ∀ t q a → arrives e h t q → Responded h t q a →
      expired h (returned a) (ticket q) ≡ false
    lastLive : ∀ t q a → arrives e h t q → completed h (ticket q) ≡ just a →
      expired h (returned a) (ticket q) ≡ false
    retainInitial : ∀ t q → arrives e h t q → ∀ u → t ≤ u → expired h u (ticket q) ≡ false →
      (∀ r → Responded h t q r → u Data.Nat.< returned r) → held h u (ticket q) ≡ just (t , q)
    serve : ∀ t q → arrives e h t q → (Survives h t q ⊎ (Σ Reply λ r → Responded h t q r)) → Σ (Packet l e h t q) λ packet →
      answer h t q ≡ just (Packet.encode packet)
    completedPacket : ∀ t q a r → arrives e h t q → Responded h t q a →
      completed h (ticket q) ≡ just r →
      (delivery a ≡ indexing (ticket q)) ×
      Σ (Packet l e h (returned a) q) λ p → Packet.encode p ≡ r ×
        Σ Revision λ w → published (view h (Packet.read p) (selected q)) ≡ just w
    retainQuery : ∀ t q a → arrives e h t q → Responded h t q a →
      delivery a ≡ indexing (ticket q) → ∀ u → returned a ≤ u → expired h u (ticket q) ≡ false →
      (∀ r → completed h (ticket q) ≡ just r → u Data.Nat.< returned r) →
      held h u (ticket q) ≡ just (t , q)
    continued : ∀ t q a → arrives e h t q → Responded h t q a →
      delivery a ≡ indexing (ticket q) → ∀ u v → returned a ≤ u →
      published (view h u (selected q)) ≡ just v →
      Survives h u q → Σ (Packet l e h (returned a) q) λ p →
        (completed h (ticket q) ≡ just (Packet.encode p)) ×
        Σ Revision λ w → published (view h (Packet.read p) (selected q)) ≡ just w
    inspect : ∀ t c r → status h t c ≡ just r → Σ (Dec (Healthy e h t c)) λ check →
      describe e h t c check ≡ r

module Answers {l e h} (r : Readers l e h) where
  open Readers r

  identify : ∀ t q a → arrives e h t q → Responded h t q a →
    Σ (Packet l e h t q) λ packet → Packet.encode packet ≡ a
  identify t q a issued reply with serve t q issued (inj₂ (a , reply))
  ... | packet , delivered = packet , just-injective (trans (sym delivered) reply)

  scoped : Isolation e h
  scoped t q a issued reply with identify t q a issued reply
  ... | packet , refl = refl , Packet.visible packet

  ranked : Retrieval l e h
  ranked t q a issued reply with identify t q a issued reply
  ... | packet , refl = Packet.page packet

  truthful : Honest e h
  truthful = record { search = search ; inspection = statusRead }
    where
    search : ∀ t q a → arrives e h t q → Responded h t q a →
      Truth e h (readAt a) (selected q) (report a)
    search t q a issued reply with identify t q a issued reply
    ... | packet , refl = accurate e h _ _ (Packet.check packet)
    statusRead : ∀ t c a → status h t c ≡ just a → Truth e h t c a
    statusRead t c a observed with inspect t c a observed
    ... | check , refl = accurate e h t c check

  kind : ∀ t q a → arrives e h t q → Responded h t q a →
    delivery a ≡ deliveryFor q (published (view h (readAt a) (selected q)))
  kind t q a issued reply with identify t q a issued reply
  ... | packet , refl = refl

  publication : ∀ t q a result → arrives e h t q → Responded h t q a →
    completed h (ticket q) ≡ just result →
    (delivery a ≡ indexing (ticket q)) × (delivery result ≡ results) ×
    (returned a ≤ readAt result) × (readAt result ≤ returned result) ×
    Σ Revision λ w → published (view h (readAt result) (selected q)) ≡ just w
  publication t q a result issued answered done
    with completedPacket t q a result issued answered done
  ... | indexingReply , p , refl , w , actual =
    indexingReply , cong (deliveryFor q) actual , Packet.accepted p , Packet.sent p , w , actual

  deliveredPage : ∀ t q a r → arrives e h t q → Responded h t q a →
    completed h (ticket q) ≡ just r →
    (checkout r ≡ selected q) × Truth e h (readAt r) (selected q) (report r) ×
    Σ Revision λ w → (published (view h (readAt r) (selected q)) ≡ just w) ×
      Page (mode q) (limit q) (expected e h r q w) (hits r) (streams r) ×
      (∀ x → x ∈ hits r → allowed e (readAt r) (selected q) w x ≡ true)
  deliveredPage t q a result issued answered done
    with completedPacket t q a result issued answered done
  ... | _ , p , refl , w , actual =
    refl , accurate e h _ _ (Packet.check p) , w , actual , Packet.page p w actual ,
    λ x found → Packet.authorized p w actual x
      (selectedHit {limit q} (mode q) (Packet.page p w actual) found)

  resumed : Resumption l e h
  resumed = record { correctKind = kind ; afterPublication = publication ; preserve = retainQuery
    ; deliveredPage = deliveredPage
    ; resume = λ t q a issued replied waiting u v later available live →
      let p , delivered , w , actual = continued t q a issued replied waiting u v later available live
      in Packet.encode p , delivered , Packet.accepted p , Packet.sent p ,
        cong (deliveryFor q) actual , deliveredPage t q a _ issued replied delivered }

  responsive : Responsive l e h
  responsive = record
    { admission = admission ; intakeExact = receipts ; queued = retainInitial
    ; removal = record { permanent = irreversible ; erase = cleared
        ; initial = firstLive ; final = lastLive ; release = releaseExpired h }
    ; delivers = λ t q issued live → let p , received = serve t q issued (inj₁ live) in
        Packet.encode p , received , Packet.accepted p , Packet.sent p }

record Execution (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    worker : Worker e h
    durable : Storage e h
    charges : Meter l e h
    clients : Readers l e h

refines : ∀ {l e h} → Execution l e h → Purpose l e h
refines {l} {e} {h} run = record
  { m1 = Answers.scoped clients
  ; m2 = λ t c v proof → cells {e} {t} {c} {v} {view h t c}
      (Storage.content durable t c v proof)
  ; m3 = Answers.ranked clients
  ; m4 = Durable.convergence worker durable
  ; m5 = Durable.recovery worker durable
  ; m6 = economy charges
  ; m7 = Answers.responsive clients
  ; m8 = Answers.truthful clients
  ; continuation = Answers.resumed clients }
  where open Execution run
```
