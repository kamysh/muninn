# When can an agent rely on Muninn?

An agent looking for a definition in a populated checkout needs the right
source, a useful answer and a response in time to act on it. An empty result
can mean that a definition is absent, that a file was skipped or that the
wrong branch was searched. Counting successful database transactions cannot
distinguish those cases.

The unit of observation is a history. Observe every commit and reply, plus
clock samples during silence. Include the effects of every commit in its tick.
Time records wall milliseconds. Only the search budget deducts verified
external downtime. A request starts when it arrives, including
queueing. A search reads at one point between arrival and reply. A stopped
process still has a history. Otherwise an implementation could satisfy every
completion rule by doing nothing.

## Independent evidence

Fix the reference before considering an execution. Use a separately captured
filesystem, Git state, approved policy history, notes and provider observations.
Never enumerate expected work by asking the index which rows it has. A source
revision identifies the entire selected input, including the effective policy,
parser and encoder versions. Natural numbers here are lossless identities,
not truncated hashes. A hit identity includes its version, source range and
text, or its note scope, or both endpoints of a structural candidate.

The reference is a comparison interface. Constructing it from lower-level
selection and extraction is required by [source binding](SourceInventory.lagda.md).
The external correspondence between a scan, extracted occurrences and
the on-disk source remains a separate verification obligation.
An implementation choosing its own reference would make the comparison useless.
Only raw external observations can be premises of that construction. In
particular, neither a successful scan nor a correct result is an external fact.

```agda
{-# OPTIONS --safe #-}
module Muninn.Purpose where

import Muninn.RepositoryIdentity as Identity
import Muninn.IndexScope as Scope
import Muninn.Worktree as W
import Muninn.Catalog as C
import Muninn.CatalogInputs as I
open import Data.String using (String)
import Muninn.Admission
import Muninn.SearchClock as Clock
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _*_; _≟_; s≤s)
import Data.List.Relation.Unary.Unique.Propositional
open import Data.List using (List; []; _∷_; length; take)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)

Time = ℕ
Checkout = W.CheckoutId
Revision = ℕ
Hit = ℕ

data Kind : Set where
  file passage posting definition relationship vector note : Kind

record Item : Set where
  field kind : Kind
        identity : ℕ

data Mode : Set where
  words exact approximate hybrid structural notes : Mode

-- The two semantic execution plans implement the same wire request.
tool : Mode → C.McpTool
tool words = C.searchFulltext
tool exact = C.searchSemantic
tool approximate = C.searchSemantic
tool hybrid = C.searchHybrid
tool structural = C.searchStructural
tool notes = C.searchKnowledge

Input : Mode → Set
Input m = I.IntentInput (C.mcpIntent (tool m))

catalogText : ∀ m → Input m → String
catalogText words = I.SearchInput.request
catalogText exact = I.SearchInput.request
catalogText approximate = I.SearchInput.request
catalogText hybrid = I.SearchInput.request
catalogText structural = I.StructuralInput.request
catalogText notes = proj₂

locator : ∀ m → Input m → I.Locator
locator words = I.SearchInput.location
locator exact = I.SearchInput.location
locator approximate = I.SearchInput.location
locator hybrid = I.SearchInput.location
locator structural = I.StructuralInput.location
locator notes = λ pair → I.FamilyTarget.location (proj₁ pair)

-- Select the guarantee from the caller's input before choosing a plan.
import Data.Unit
CodeOptions : ∀ m → Input m → ℕ → Set
CodeOptions words q n = n ≡ I.codeLimit q
CodeOptions exact q n = (n ≡ I.codeLimit q) × (I.exactRequested q ≡ true)
CodeOptions approximate q n = (n ≡ I.codeLimit q) × (I.exactRequested q ≡ false)
CodeOptions hybrid q n = n ≡ I.codeLimit q
CodeOptions structural q n = Data.Unit.⊤
CodeOptions notes q n = Data.Unit.⊤

cannotDowngrade : ∀ q n k → CodeOptions exact q n → CodeOptions approximate q k → ⊥
cannotDowngrade q n k (_ , precise) (_ , ordinary) =
  unequal (Relation.Binary.PropositionalEquality.trans
    (Relation.Binary.PropositionalEquality.sym precise) ordinary)
  where
  unequal : true ≢ false
  unequal ()

record Query : Set where
  field ticket : I.OperationId
        submitted : Time
        mode : Mode
        input : Input mode
        limit : ℕ
        options : CodeOptions mode input limit
        positive : 0 < limit
        bounded : limit ≤ 1000

        familyBinding : Identity.FamilyBinding
        checkoutBinding : Identity.CheckoutBinding
        observed : Identity.Observation
        location : Identity.Observation.requested observed ≡ locator mode input
        sameFamily : Identity.FamilyAssociation familyBinding observed
        sameCheckout : Identity.CheckoutAssociation
          (Identity.FamilyBinding.kind familyBinding) checkoutBinding observed

  selected : Checkout
  selected = Identity.CheckoutBinding.id checkoutBinding

  request : C.Request
  request = C.user (C.mcpAdapter (tool mode)) input

  terms : String
  terms = catalogText mode input

module Gate = Muninn.Admission Query

data Cause : Set where
  unreadable unsupported operationInGit offline denied : Cause

data Load : Set where
  idle serving incremental rebuilding : Load

data Temperature : Set where
  first reused competing : Temperature

record Reference : Set where
  field
    revision : Time → Checkout → Revision
    needed : Checkout → Revision → Item → Bool
    obstacle : Time → Checkout → Item → Maybe Cause
    allowed : Time → Checkout → Revision → Hit → Bool
    lexical exhaustive structuralHits noteHits :
      Time → Checkout → String → Revision → (Item → Bool) → List Hit
    fileOf : Hit → ℕ
    vendor : Time → Checkout → Hit → Bool
    blocker : Time → Checkout → Maybe Cause
    enabled : Time → Checkout → Bool
    monitor : Clock.Monitor
    changedInput : Time → Checkout → Item → Bool
    pool : Gate.Pool
    offers : Time → List Query
    chronology : ∀ t q → q ∈ offers t → Query.submitted q ≤ t
    rejectedSave : Time → Query → Maybe ℕ
    batchUnique : ∀ t → Data.List.Relation.Unary.Unique.Propositional.Unique
      (Data.List.map Query.ticket (offers t))
    ticketUnique : ∀ t u q r → q ∈ offers t → r ∈ offers u →
      Query.ticket q ≡ Query.ticket r → (t ≡ u) × (q ≡ r)
    demand : Time → Load
    temperature : Time → Query → Temperature
    familyOf : Checkout → W.FamilyId
    resolved : ∀ t q → q ∈ offers t →
      familyOf (Query.selected q) ≡ Identity.FamilyBinding.id (Query.familyBinding q)
    sample : ℕ → List (Time × Query)
    planned : ∀ k t q → (t , q) ∈ sample k → q ∈ offers t

  available : Time → Bool
  available = Clock.Count.up monitor

  activeTime : Time → Time
  activeTime = Clock.Count.elapsed monitor

record Limits : Set where
  field
    build repair cold warm concurrent median p95 : ℕ
    idleBytes incrementalBytes rebuildBytes : ℕ
    recallPercent : ℕ
    recallPositive : 0 < recallPercent
    recallBounded : recallPercent ≤ 100
    ordered : (median ≤ p95) × (p95 ≤ warm)
```

A blocker must have independent evidence. A Git conflict may prevent a
publication while a previous snapshot remains readable. A parse failure for
one file cannot excuse losing unrelated files. Unsupported syntax is an
item-level limitation. It cannot disable the whole checkout. Availability
means the external resources required by the operation are available. It
excludes internal queues, contention and scheduler decisions.

## What to observe

Record the committed snapshot separately from the working tree. For example,
a checkout may still publish generation 7 after an edit creates revision 8.
A truthful answer can name generation 7 while indicating the lag. A response
assembled from the symbols of revision 8 and passages of revision 7 has no
single witness. An absent snapshot differs from a snapshot with no matches.

```agda
data State : Set where
  absent pending ready : State
  blocked : Cause → State

record View : Set where
  field
    published : Maybe Revision
    item : Item → State

record Report : Set where
  field
    snapshot : Maybe Revision
    source : Revision
    coverage : Item → State
    obstruction : Maybe Cause
    claimsComplete : Bool

data Delivery : Set where
  results : Delivery
  indexing : I.OperationId → Delivery

deliveryFor : Query → Maybe Revision → Delivery
deliveryFor q nothing = indexing (Query.ticket q)
deliveryFor q (just _) = results

-- The verifier observes the two ranked input streams at the database
-- boundary. They are internal evidence, never an extra MCP payload.
record Streams : Set where
  constructor collected
  field semanticIds lexicalIds : List Hit

record Reply : Set where
  field
    delivery : Delivery
    readAt returned : Time
    checkout : Checkout
    report : Report
    hits : List Hit
    streams : Streams

record Work : Set where
  field parses embeddings publications duplicateWarnings : ℕ

```

## Admission is a committed decision

The query records when it entered Muninn. The batch tick records when
the admission transaction resolves. For example, a request received at
100 ms and saved at 350 ms has already consumed 250 ms. The ticket can
be acknowledged only after the committed table contains the original
request. A slot reservation alone is internal. Failure to save returns
a retryable storage error. It never creates an accepted search. A full
pool returns busy without trying to save. A confirmed ticket and a
failed save are mutually exclusive.

Choose the offered workload before replay. Intersect that list with
committed tickets for each run. Otherwise a retryable storage failure
would simultaneously require a successful admission in the benchmark.
Every committed member stays in this list, even if it times out.

A connection loss with an uncertain commit result calls for reading
the ticket back before classification. Treating uncertainty as a
confirmed rollback could create two searches on retry. The failure
receipt in the reference comes from the database boundary. It cannot
be inferred from a worker that simply skipped a write.

```agda
data Acknowledgement : Set where
  acceptedTicket : I.OperationId → Acknowledgement
  retryBusy : ℕ → Acknowledgement
  retryStorage : Acknowledgement

confirm : Bool → Query → Gate.Decision → Acknowledgement
confirm _ _ (Gate.retryableBusy delay) = retryBusy delay
confirm false _ (Gate.reserved _) = retryStorage
confirm true q (Gate.reserved _) = acceptedTicket (Query.ticket q)

failedSave : ∀ q end → confirm false q (Gate.reserved end) ≡ retryStorage
failedSave q end = refl

commitOnly : ∀ saved q decision id → confirm saved q decision ≡ acceptedTicket id →
  (saved ≡ true) × (Query.ticket q ≡ id)
commitOnly true q (Gate.reserved _) _ refl = refl , refl
commitOnly false q (Gate.reserved _) _ ()
commitOnly _ q (Gate.retryableBusy _) _ ()

record Trace : Set where
  field
    operation : Time → Maybe C.Request
    committed : Time → Query → Bool
    intake : Time → List (Query × Acknowledgement)
    status : Time → Checkout → Maybe Report
    view : Time → Checkout → View
    answer : Time → Query → Maybe Reply
    expired : Time → I.OperationId → Bool
    held : Time → I.OperationId → Maybe (Time × Query)
    completed : I.OperationId → Maybe Reply
    audit : Time → Checkout → Bool
    failedPublication : Time → Checkout → Bool
    work : Time → Checkout → Item → Work
    peakBytes watcherBytes : Time → ℕ

open Reference
open Trace
open Query
open Reply
open Limits
open View

open import Data.Nat using (_<?_)

finalBefore : Time → Maybe Reply → Bool
finalBefore t nothing = false
finalBefore t (just r) with delivery r
... | indexing _ = false
... | results = does (returned r <? t)

released : Trace → Time → Time → Query → Bool
released h t a q with expired h t (ticket q)
... | true = true
... | false with committed h a q
...   | false = true
...   | true with answer h a q
...     | nothing = false
...     | just r with delivery r
...       | results = does (returned r <? t)
...       | indexing _ = finalBefore t (completed h (ticket q))

releaseExpired : ∀ h t a q → expired h t (ticket q) ≡ true → released h t a q ≡ true
releaseExpired h t a q gone rewrite gone = refl

reservations : Reference → Trace → Time → List Gate.Receipt
reservations e h = Gate.Stream.decisions (activeTime e) (pool e) (offers e) (released h)

decisions : Reference → Trace → Time → List (Query × Acknowledgement)
decisions e h t = Data.List.map reply (reservations e h t)
  where
  reply : Gate.Receipt → Query × Acknowledgement
  reply (Gate.receipt _ q d) = q , confirm (committed h t q) q d

record Admission (e : Reference) (h : Trace) (t : Time) : Set where
  field
    attempted : ∀ q → q ∈ Gate.accepted (reservations e h t) →
      committed h t q ≡ false → Σ ℕ λ fault → rejectedSave e t q ≡ just fault
    rollback : ∀ q fault → rejectedSave e t q ≡ just fault → committed h t q ≡ false
    scoped : ∀ q → q ∈ offers e t → committed h t q ≡ true →
      q ∈ Gate.accepted (reservations e h t)

arrives : Reference → Trace → Time → Query → Set
arrives e h t q = (q ∈ Gate.accepted (reservations e h t)) × (committed h t q ≡ true)

open import Data.List.Relation.Unary.Any using (here; there)

confirmed : Trace → List (Time × Query) → List (Time × Query)
confirmed h [] = []
confirmed h ((t , q) ∷ rows) with committed h t q
... | true = (t , q) ∷ confirmed h rows
... | false = confirmed h rows

cohortRows : Reference → Trace → ℕ → List (Time × Query)
cohortRows e h k = confirmed h (sample e k)

includesAll : ∀ h rows t q → (t , q) ∈ rows → committed h t q ≡ true →
  (t , q) ∈ confirmed h rows
includesAll h _ t q (here refl) saved rewrite saved = here refl
includesAll h ((u , p) ∷ rest) t q (there later) saved with committed h u p
... | true = there (includesAll h rest t q later saved)
... | false = includesAll h rest t q later saved

onlySaved : ∀ h rows t q → (t , q) ∈ confirmed h rows →
  ((t , q) ∈ rows) × (committed h t q ≡ true)
onlySaved h ((u , p) ∷ rest) t q member with committed h u p in saved
... | false = let found , ok = onlySaved h rest t q member in there found , ok
... | true with member
...   | here refl = here refl , saved
...   | there later = let found , ok = onlySaved h rest t q later in there found , ok

cohortAdmitted : ∀ e h k t q → Admission e h t → (t , q) ∈ cohortRows e h k → arrives e h t q
cohortAdmitted e h k t q rules member with onlySaved h (sample e k) t q member
... | plannedHere , ok = Admission.scoped rules q (planned e k t q plannedHere) ok , ok

orderedAdmission : ∀ e h t q → arrives e h t q → submitted q ≤ t
orderedAdmission e h t q (reserved , _) = chronology e t q
  (proj₁ (Stream.Shift.admitted t (Stream.history t) q reserved))
  where module Stream = Gate.Stream (activeTime e) (pool e) (offers e) (released h)

failedFree : ∀ h t a q → committed h a q ≡ false → released h t a q ≡ true
failedFree h t a q failed with expired h t (ticket q)
... | true = refl
... | false rewrite failed = refl
```

## M1. Read only the selected checkout

Resolve the locator independently at admission. A query here is already
resolved and authorized. A missing locator or missing permission follows
[the first-search dialogue](FirstSearch.lagda.md) before entering this
queue. Compare the observed directory identity, or both the Git common
directory and the checkout administration directory. Two worktrees can
share a common directory without sharing an index. Derive the selected
checkout ID from the matching binding. A separate numeric selector would
let the driver substitute another checkout. At the read point, apply the
current permissions even to retained snapshots. A shared chunk is safe only
when the selected checkout actually references it. Removing a path from the
policy revokes access through an old snapshot too.

```agda
Responded : Trace → Time → Query → Reply → Set
Responded h t q r = answer h t q ≡ just r

Isolation : Reference → Trace → Set
Isolation e h = ∀ t q r → arrives e h t q → Responded h t q r →
  (checkout r ≡ selected q) ×
  (∀ hit → hit ∈ hits r → Σ Revision λ v →
    (published (view h (readAt r) (selected q)) ≡ just v) ×
    allowed e (readAt r) (selected q) v hit ≡ true)
```

## M2. Account for the whole source

A file with three required passages and only two stored ones still owes one
passage. A successful vector requires a published association for that exact
text and profile, with a usable vector. A cache entry alone does not count.
Payment of every outstanding debt is required by M4 and M5. During recovery
the state must distinguish a pending item from an independently justified
block. Equality of row counts would let a duplicate hide an omission.

```agda
record Inventory (e : Reference) (t : Time) (c : Checkout)
                 (v : Revision) (s : View) : Set where
  field
    accounted : ∀ i → needed e c v i ≡ true → item s i ≢ absent
    genuine : ∀ i → item s i ≢ absent → needed e c v i ≡ true
    justified : ∀ i b → item s i ≡ blocked b → obstacle e t c i ≡ just b

Indexing : Reference → Trace → Set
Indexing e h = ∀ t c v → published (view h t c) ≡ just v →
  Inventory e t c v (view h t c)

Complete : Reference → Trace → Time → Checkout → Set
Complete e h t c = (published (view h t c) ≡ just (revision e t c)) ×
  (∀ i → needed e c (revision e t c) i ≡ true → item (view h t c) i ≡ ready)

```

## M3. A useful page

Fix the checkout, publication, visibility rules and ready artifacts at
the read point. Independent rankings describe which identities may enter
each branch and in what order. They are comparison data for the verifier.
They do not require a reader to enumerate the corpus.

An explicit exact search returns the requested prefix of all positive
vector matches. Full-text, structural and note searches keep their own
exact prefix rules. Ordinary semantic search can retrieve a smaller pool.
Rank the candidates by their actual scores with the same identity tie
break, then take the requested prefix. Missing a close neighbour affects
measured quality. Inventing a hit, reversing order, repeating a hit, or
returning no matches when a match exists violates the individual request.
An empty candidate list may require a wider search to establish absence.

With ten expected hits, nine correct identities give 90% recall. Requiring
95% on each such page would demand every identity. Instead the release
workload measures recall across queries. The absolute rules still apply
to every page, including during indexing and after reconnecting.

Bind each candidate pool to the actual ranked identities read during
the request. A verifier cannot choose a convenient subset after seeing
the final page. The internal streams are evidence for verification and
need not be retained with every saved result.

Hybrid search can use a bounded pool on each leg. Keep a contribution
from each leg in which a hit was actually retrieved. For example, a word
match at position one can also occur at vector position 101. If the
vector pool ends at 100, that contribution is absent. If the larger pool
included it, discarding it before fusion would be incorrect. Use the
observed candidate ranks, zero-based reciprocal rank with offset 60,
vendor multiplier 3/10, first appearance in vector then text order for
ties, and at most three hits per file. Apply the page limit last. The
reference for relevance is independent human judgement. Exhaustive
fusion is one legal strategy and need not win that comparison.

```agda
data OrderedSubset : List Hit → List Hit → Set where
  empty : OrderedSubset [] []
  keep : ∀ {x xs ys} → OrderedSubset xs ys → OrderedSubset (x ∷ xs) (x ∷ ys)
  skip : ∀ {x xs ys} → OrderedSubset xs ys → OrderedSubset xs (x ∷ ys)

contains : Hit → List Hit → Bool
contains x [] = false
contains x (y ∷ ys) with x ≟ y
... | yes _ = true
... | no _ = contains x ys

matches : List Hit → List Hit → ℕ
matches [] ys = 0
matches (x ∷ xs) ys with contains x ys
... | true = suc (matches xs ys)
... | false = matches xs ys

data Distinct : List Hit → Set where
  none : Distinct []
  fresh : ∀ {x xs} → contains x xs ≡ false → Distinct xs → Distinct (x ∷ xs)

record Approx (n : ℕ) (all actual candidatePool : List Hit) : Set where
  field
    uniqueReference : Distinct all
    candidates : OrderedSubset candidatePool all
    page : actual ≡ take n candidatePool
    hasCandidate : all ≢ [] → candidatePool ≢ []

useful : ∀ {n all actual candidates} → Approx n all actual candidates → 0 < n →
  all ≢ [] → actual ≢ []
useful {suc n} {_} {_} {candidates} a _ present emptyPage
  with candidates | Approx.page a | Approx.hasCandidate a present
... | [] | _ | nonempty = nonempty refl
... | _ ∷ _ | refl | _ = impossible emptyPage
  where
  impossible : ∀ {x : Hit} {xs} → x ∷ xs ≢ []
  impossible ()

usable : View → Item → Bool
usable s i with item s i
... | ready = true
... | _ = false

open import Data.List using (_++_)
open import Data.Nat using (_<?_)

-- Both vector modes use the same exhaustive observation. Neither the page
-- limit nor the approximation bit is visible to any reference ranking.
record Weight : Set where
  constructor ratio
  field numerator denominator : ℕ

contribution : Hit → ℕ → List Hit → Weight
contribution x n [] = ratio 0 1
contribution x n (y ∷ ys) with x ≟ y
... | yes _ = ratio 1 (60 + n)
... | no _ = contribution x (suc n) ys

combine : Bool → Weight → Weight → Weight
combine false (ratio a b) (ratio c d) = ratio (a * d + c * b) (b * d)
combine true (ratio a b) (ratio c d) = ratio (3 * (a * d + c * b)) (10 * (b * d))

ahead : Weight → Weight → Bool
ahead (ratio a b) (ratio c d) = does ((c * b) <? (a * d))

insert : (Hit → Weight) → Hit → List Hit → List Hit
insert score x [] = x ∷ []
insert score x (y ∷ ys) with ahead (score x) (score y)
... | true = x ∷ y ∷ ys
... | false = y ∷ insert score x ys

order : (Hit → Weight) → List Hit → List Hit → List Hit
order score acc [] = acc
order score acc (x ∷ xs) with contains x acc
... | true = order score acc xs
... | false = order score (insert score x acc) xs

frequency : ℕ → List ℕ → ℕ
frequency n [] = 0
frequency n (k ∷ ks) with n ≟ k
... | yes _ = suc (frequency n ks)
... | no _ = frequency n ks

diverse : (Hit → ℕ) → List ℕ → List Hit → List Hit
diverse path seen [] = []
diverse path seen (x ∷ xs) with frequency (path x) seen <? 3
... | yes _ = x ∷ diverse path (path x ∷ seen) xs
... | no _ = diverse path seen xs

fusion : (Hit → ℕ) → (Hit → Bool) → List Hit → List Hit → List Hit
fusion path tier vectors text =
  diverse path [] (order score [] (vectors ++ text))
  where
  score : Hit → Weight
  score x = combine (tier x) (contribution x 0 vectors) (contribution x 0 text)

-- No combination of weighting and diversity may erase the first hit.
insertNonempty : ∀ score x xs → insert score x xs ≢ []
insertNonempty score x [] ()
insertNonempty score x (y ∷ ys) with ahead (score x) (score y)
... | true = λ ()
... | false = λ ()

orderedNonempty : ∀ score acc rest → acc ≢ [] → order score acc rest ≢ []
orderedNonempty score acc [] present = present
orderedNonempty score acc (x ∷ xs) present with contains x acc
... | true = orderedNonempty score acc xs present
... | false = orderedNonempty score (insert score x acc) xs (insertNonempty score x acc)

firstSurvives : ∀ path xs → xs ≢ [] → diverse path [] xs ≢ []
firstSurvives path [] present = present
firstSurvives path (x ∷ xs) _ ()

fusedNonempty : ∀ path tier vectors text →
  vectors ++ text ≢ [] → fusion path tier vectors text ≢ []
fusedNonempty path tier vectors text present =
  firstSurvives path _ (start score (vectors ++ text) present)
  where
  score : Hit → Weight
  score x = combine (tier x) (contribution x 0 vectors) (contribution x 0 text)
  start : ∀ score xs → xs ≢ [] → order score [] xs ≢ []
  start score [] p = p
  start score (x ∷ xs) _ = orderedNonempty score (x ∷ []) xs (λ ())

record Ranking : Set where
  constructor rankInputs
  field
    primary secondary : List Hit
    pathOf : Hit → ℕ
    discount : Hit → Bool

record HybridPage (n : ℕ) (source : Ranking) (actual : List Hit) (observed : Streams) : Set where
  open Ranking source
  vectors = Streams.semanticIds observed
  text = Streams.lexicalIds observed
  field
    semanticOrder : OrderedSubset vectors primary
    lexicalOrder : OrderedSubset text secondary
    semanticUnique : Distinct primary
    lexicalUnique : Distinct secondary
    semanticPresent : primary ≢ [] → vectors ≢ []
    lexicalPresent : secondary ≢ [] → text ≢ []
    combined : actual ≡ take n (fusion pathOf discount vectors text)

pageRule : Mode → ℕ → Ranking → List Hit → Streams → Set
pageRule approximate n source actual seen = Approx n (Ranking.primary source) actual (Streams.semanticIds seen)
pageRule hybrid n source actual = HybridPage n source actual
pageRule _ n source actual _ = actual ≡ take n (Ranking.primary source)

Page : Mode → ℕ → Ranking → List Hit → Streams → Set
Page m n source actual seen = Distinct actual × pageRule m n source actual seen

-- Authorization precedes fusion and diversity. A fourth eligible hit from
-- one file can become a winner if a candidate pool omits an earlier hit.
pageUniverse : Mode → Ranking → List Hit
pageUniverse hybrid source = Ranking.primary source ++ Ranking.secondary source
pageUniverse _ source = Ranking.primary source

ranking : Reference → Time → Query → Revision → (Item → Bool) → Ranking
ranking e t q v mask = rankInputs (firstLeg (mode q)) (secondLeg (mode q))
  (fileOf e) (vendor e t (selected q))
  where
  firstLeg : Mode → List Hit
  firstLeg words = lexical e t (selected q) (terms q) v mask
  firstLeg structural = structuralHits e t (selected q) (terms q) v mask
  firstLeg notes = noteHits e t (selected q) (terms q) v mask
  firstLeg _ = exhaustive e t (selected q) (terms q) v mask
  secondLeg : Mode → List Hit
  secondLeg hybrid = lexical e t (selected q) (terms q) v mask
  secondLeg _ = []

expected : Reference → Trace → Reply → Query → Revision → Ranking
expected e h r q v = ranking e (readAt r) q v (usable (view h (readAt r) (selected q)))

Retrieval : Limits → Reference → Trace → Set
Retrieval l e h = ∀ t q r → arrives e h t q → Responded h t q r →
  ∀ v → published (view h (readAt r) (selected q)) ≡ just v →
  Page (mode q) (limit q) (expected e h r q v) (hits r) (streams r)

noEmptyApproximation : ∀ {l e h} → Retrieval l e h →
  ∀ t q r → arrives e h t q → Responded h t q r →
  ∀ v → published (view h (readAt r) (selected q)) ≡ just v →
  mode q ≡ approximate → Ranking.primary (expected e h r q v) ≢ [] → hits r ≢ []
noEmptyApproximation {l} {e} {h} law t q r issued answered v snapshot m =
  let result = law t q r issued answered v snapshot
  in useful (proj₂ (subst (λ k → Page k (limit q) (expected e h r q v) (hits r) (streams r)) m result)) (positive q)
```

## M4. Changes must reach readers

A missing event must not postpone a rename forever. Even an endless stream
of unrelated events cannot reset the audit clock. Convergence requires a completed inventory observation in finite time
while a checkout stays runnable. Release qualification additionally
requires one in each uninterrupted five-minute interval. Give publication
a separate processing allowance after discovery. Require the new view at
**every** sufficiently late stable instant. Merely publishing it for a single
instant would allow a later regression. Time here is a monotonic millisecond
clock. When several commits share a tick, observe the intermediate states
separately in the transition proof.

```agda
During : Time → Time → (Time → Set) → Set
During a b P = ∀ u → a ≤ u → u ≤ b → P u

Running : Reference → Checkout → Time → Set
Running e c u = (enabled e u c ≡ true) × (available e u ≡ true) ×
  (blocker e u c ≡ nothing)

Stable : Reference → Checkout → Time → Time → Set
Stable e c a b = During a b λ u →
  Running e c u × (revision e u c ≡ revision e a c)

-- Every stable interval that lasts long enough has a finite audit and
-- a published revision. The witness can vary by checkout and start time.
record Convergence (e : Reference) (h : Trace) : Set where
  field
    observe : ∀ a c → Σ Time λ b → (a ≤ b) ×
      (During a b (Running e c) → Σ Time λ u → (a ≤ u) × (u ≤ b) × (audit h u c ≡ true))
    publish : ∀ a c → Σ Time λ b → (a ≤ b) ×
      (∀ u → b ≤ u → Stable e c a u →
        published (view h u c) ≡ just (revision e u c))

record Freshness (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    observes : ∀ a c → During a (a + 300000) (Running e c) →
      Σ Time λ u → (a ≤ u) × (u ≤ a + 300000) × (audit h u c ≡ true)
    publishes : ∀ a b c → a + 300000 + build l ≤ b → Stable e c a b →
      published (view h b c) ≡ just (revision e b c)
```

## M5. Consistency and recovery

The [operation scope](IndexScope.lagda.md) determines which checkout may change.
Use the same registered family for authorization and query resolution.
A crash during a replacement must leave the durable snapshot intact.
After a restart the watcher owes every missing artifact, even if no new
change arrives. An unreadable file cannot excuse leaving a readable one
pending. A worker that never repairs a continuously accessible item fails
recovery. One that repairs it late still fails the release timing check. There is no assumption of scheduler fairness.

```agda
mayChange : Reference → Trace → Time → Checkout → Bool
mayChange e h t c = Scope.At.allows (familyOf e) (enabled e t) c (operation h t)

record Recovery (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    frame : ∀ t c → mayChange e h t c ≡ false → view h (suc t) c ≡ view h t c
    origin : ∀ t c v → published (view h t c) ≡ just v →
      Σ Time λ u → (u ≤ t) × (revision e u c ≡ v)
    rollback : ∀ t c → failedPublication h t c ≡ true →
      view h (suc t) c ≡ view h t c
    retains : ∀ t c v → published (view h t c) ≡ just v →
      enabled e (suc t) c ≡ true →
      Σ Revision λ w → published (view h (suc t) c) ≡ just w
    repairs : ∀ a c → Σ Time λ b → (a ≤ b) ×
      (∀ u i → b ≤ u → Stable e c a u → needed e c (revision e u c) i ≡ true →
       During a u (λ x → obstacle e x c i ≡ nothing) →
       item (view h u c) i ≡ ready)
```

## M6. Pay for changes, then become quiet

A directory walk can discover an edit after the operating system drops an
event. Banning all observations would break M4. Once the evidence is warm,
an unchanged, already prepared input must cause no parsing, embedding or
publication. A real change in parser, encoder, policy or source invalidates
the corresponding input. A worker discarding its own cache does not count
as an external change. Charge work to its actual input, including work
rolled back before publication. Count a warning as a duplicate if the same
condition has not cleared since the last warning.

For release qualification measure the simultaneous resident footprint across the watcher, clients and
encoder workers for the workload. Include transient peaks between samples.
Select the load class from the external workload and independently observed
outstanding work. A busy loop cannot promote an idle checkout to rebuilding.

```agda
record Economy (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    reuse : ∀ t c i → item (view h t c) i ≡ ready →
      changedInput e t c i ≡ false →
      (Work.parses (work h t c i) ≡ 0) ×
      (Work.embeddings (work h t c i) ≡ 0) ×
      (Work.publications (work h t c i) ≡ 0)
    quiet : ∀ t c i → Work.duplicateWarnings (work h t c i) ≡ 0

```

## M7. Measure the whole request

[Admission](Admission.lagda.md) derives reservations from every offered
query. A pending continuation counts against admission until its final
result has been delivered. Admission assigns distinct operation IDs to repeated identical calls, including
two in the same batch. The mode determines the catalog tool and input type.
The reference reads the original query string from that input. A separate
lookup key could otherwise let the program answer a different question. A busy reply is
explicit, immediately retryable after its reported delay and never a
successful sample. An accepted query with no reply stays in the denominator unless
removal cancels it by its hard deadline. Count from arrival through delivery on the
[search clock](SearchClock.lagda.md). A verified external outage pauses
that clock and leaves the saved request intact. Restart, lock waits and
other internal delays are charged. No second admission is required. A fast provider call is insufficient
if the request waited behind a long indexing job. The release ceiling includes
cold starts and searches competing with recovery. Separate fixed cohorts
measure warm median and p95 by counting on-time replies. For 20 requests
at least 19 must meet the p95 deadline. A missing reply contributes zero
successes. Only timely removal excludes it from the denominator. Use separate cohorts per mode,
checkout size and workload to avoid masking a slow global search.

The release must fix limits, hardware, workload and membership of each
cohort before execution. No numerical acceptance threshold is inferred
from today's implementation. A new release still owes populated, nonempty
workload witnesses. A single successful query does not establish them.

```agda
open import Data.Nat using (_≤?_)


deadline : Limits → Temperature → ℕ
deadline l first = cold l
deadline l reused = warm l
deadline l competing = concurrent l

onTime : Reference → Trace → ℕ → List (Time × Query) → ℕ
onTime e h d [] = 0
onTime e h d ((t , q) ∷ rest) with answer h t q
... | nothing = onTime e h d rest
... | just r with activeTime e (returned r) ≤? (activeTime e (submitted q) + d)
...   | yes _ = suc (onTime e h d rest)
...   | no _ = onTime e h d rest

```

## Removal ends the search

An operation ID belongs to one admission. The commit that retires the
family ends every outstanding search for that family, including a queued
one that has not yet sent an indexing response. The next admission can
use its slot. A later registration cannot revive the old ticket. Earlier
deliveries remain facts of the execution history. They cannot be fetched
from the retired repository. Neither a removal attempt nor a pause counts
as a commit.

If a removal happens after the deadline it cannot excuse a missed reply.
For example, an unanswered two-second request followed by removal at
three seconds still fails the release check. While a result is pending
the original request must survive every earlier tick, including downtime.

```agda
LiveThrough : Reference → Trace → Time → Query → ℕ → Set
LiveThrough e h t q d = ∀ u → t ≤ u → activeTime e u ≤ activeTime e t + d →
  expired h u (ticket q) ≡ false

Due : Limits → Reference → Trace → Time → Query → Set
Due l e h t q = LiveThrough e h (submitted q) q (deadline l (temperature e t q))

record Removal (e : Reference) (h : Trace) : Set where
  field
    permanent : ∀ t u id → t ≤ u → expired h t id ≡ true → expired h u id ≡ true
    erase : ∀ u id → expired h u id ≡ true → held h u id ≡ nothing
    initial : ∀ t q r → arrives e h t q → Responded h t q r →
      expired h (returned r) (ticket q) ≡ false
    final : ∀ t q r → arrives e h t q → completed h (ticket q) ≡ just r →
      expired h (returned r) (ticket q) ≡ false
    release : ∀ t a q → expired h t (ticket q) ≡ true → released h t a q ≡ true

```

## Count cancellations separately

Classify each original admission exactly once. A delivered answer stays
in the sample even if its repository disappears later. With no answer,
inspect expiry at the last live tick of the hard deadline. Looking at
the end of the benchmark instead would turn a timeout into a cancellation
if someone removed the repository afterwards. Using the percentile target
as the cutoff would count a legitimate cancellation at 600 ms as a timeout
despite the two-second service allowance.

For example, six timely cancellations among 100 admissions leave 94
measured searches. Report six cancellations and collect at least six
more measured searches for a full release cohort. Missing replies remain
in the denominator unless removal already took effect by the cutoff.
The numerator counts only replies, so it needs no cancellation adjustment.

```agda
module Latency (l : Limits) (e : Reference) (h : Trace) where
  module Cut = Clock.Window (monitor e)
  open import Data.Nat.Properties using (+-suc; ≤-refl; m≤m+n)
  open import Relation.Binary.PropositionalEquality using (sym; cong)

  budget : Time → Query → ℕ
  budget t q = deadline l (temperature e t q)

  cutoff : Time → Query → Time
  cutoff t q = proj₁ (Cut.liveAt (activeTime e (submitted q) + budget t q))

  within : ∀ t q → (submitted q ≤ cutoff t q) ×
    (activeTime e (cutoff t q) ≡ activeTime e (submitted q) + budget t q)
  within t q with Cut.liveAt (activeTime e (submitted q) + budget t q)
  ... | v , up , same = Cut.last {submitted q} {v} up
    (subst (activeTime e (submitted q) ≤_) (sym same) (m≤m+n _ _)) , same

  cancelled : Time → Query → Bool
  cancelled t q with answer h t q
  ... | just _ = false
  ... | nothing = expired h (cutoff t q) (ticket q)

  deliveredCounts : ∀ t q r → Responded h t q r → cancelled t q ≡ false
  deliveredCounts t q r sent rewrite sent = refl

  timeoutCounts : ∀ t q → Due l e h t q → cancelled t q ≡ false
  timeoutCounts t q due with answer h t q
  ... | just _ = refl
  ... | nothing = due _ (proj₁ (within t q))
    (Data.Nat.Properties.≤-reflexive (proj₂ (within t q)))

  removed : ∀ t q → answer h t q ≡ nothing → ∀ u →
    activeTime e u ≤ activeTime e (submitted q) + budget t q →
    expired h u (ticket q) ≡ true → Removal e h → cancelled t q ≡ true
  removed t q missing u early gone rules rewrite missing
    with Cut.liveAt (activeTime e (submitted q) + budget t q)
  ... | v , up , same = Removal.permanent rules u v _
    (Cut.last {u} {v} up (subst (activeTime e u ≤_) (sym same) early)) gone

  measured cancellations : List (Time × Query) → ℕ
  measured [] = 0
  measured ((t , q) ∷ rows) with cancelled t q
  ... | true = measured rows
  ... | false = suc (measured rows)
  cancellations [] = 0
  cancellations ((t , q) ∷ rows) with cancelled t q
  ... | true = suc (cancellations rows)
  ... | false = cancellations rows

  partition : ∀ rows → measured rows + cancellations rows ≡ length rows
  partition [] = refl
  partition ((t , q) ∷ rows) with cancelled t q
  ... | false = cong suc (partition rows)
  ... | true rewrite +-suc (measured rows) (cancellations rows) = cong suc (partition rows)

-- A deadline is never permission to abandon work. The durable
-- retention and removal laws apply independently at every earlier tick.
Survives : Trace → Time → Query → Set
Survives h t q = ∀ u → t ≤ u → expired h u (ticket q) ≡ false

record Responsive (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    admission : ∀ t → Admission e h t
    intakeExact : ∀ t → intake h t ≡ decisions e h t
    removal : Removal e h
    queued : ∀ t q → arrives e h t q → ∀ u → t ≤ u → expired h u (ticket q) ≡ false →
      (∀ r → Responded h t q r → u < returned r) → held h u (ticket q) ≡ just (t , q)
    delivers : ∀ t q → arrives e h t q → Survives h t q → Σ Reply λ r →
      Responded h t q r × (t ≤ readAt r) × (readAt r ≤ returned r)

```

## M8. Tell the caller what was searched

A complete answer with no matches is useful evidence. An empty answer
before the first publication is not. Compare both search replies and status
reports with the independent observation at their read point. If the first read has no published view, return indexing status with the
original ticket. Release timing includes delivery of this status. Retain the query and locator
through every intervening tick. After publication the accepted request
resumes directly and owes a real page. Time that page separately against
the competing-search allowance.
A reconnect can retrieve that page by ticket. A new admission could
incorrectly turn previously accepted work into a busy refusal. The report
here is logical evidence. A bounded wire summary must be derived from it,
without serializing an entire repository to every client. A complete claim
requires a current snapshot, every required artifact ready and no blocker.
Hiding healthy service behind a permanent degraded flag is also incorrect.
A removal after delivery can invalidate the ticket but cannot erase the
obligation to justify the earlier page. Check every observed completion
independently of whether the ticket survives forever.

```agda
Healthy : Reference → Trace → Time → Checkout → Set
Healthy e h t c = Complete e h t c × (blocker e t c ≡ nothing)

record Truth (e : Reference) (h : Trace) (t : Time) (c : Checkout)
             (r : Report) : Set where
  field
    generation : Report.snapshot r ≡ published (view h t c)
    observed : Report.source r ≡ revision e t c
    inventory : ∀ i → Report.coverage r i ≡ item (view h t c) i
    reason : Report.obstruction r ≡ blocker e t c
    sound : Report.claimsComplete r ≡ true → Healthy e h t c
    candid : Healthy e h t c → Report.claimsComplete r ≡ true

record Resumption (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    correctKind : ∀ t q a → arrives e h t q → Responded h t q a →
      delivery a ≡ deliveryFor q (published (view h (readAt a) (selected q)))
    afterPublication : ∀ t q a r → arrives e h t q → Responded h t q a →
      completed h (ticket q) ≡ just r →
      (delivery a ≡ indexing (ticket q)) × (delivery r ≡ results) ×
      (returned a ≤ readAt r) × (readAt r ≤ returned r) ×
      Σ Revision λ w → published (view h (readAt r) (selected q)) ≡ just w
    deliveredPage : ∀ t q a r → arrives e h t q → Responded h t q a →
      completed h (ticket q) ≡ just r →
      (checkout r ≡ selected q) × Truth e h (readAt r) (selected q) (report r) ×
      Σ Revision λ w → (published (view h (readAt r) (selected q)) ≡ just w) ×
        Page (mode q) (limit q) (expected e h r q w) (hits r) (streams r) ×
        (∀ x → x ∈ hits r → allowed e (readAt r) (selected q) w x ≡ true)
    preserve : ∀ t q a → arrives e h t q → Responded h t q a →
      delivery a ≡ indexing (ticket q) → ∀ u → returned a ≤ u → expired h u (ticket q) ≡ false →
      (∀ r → completed h (ticket q) ≡ just r → u < returned r) →
      held h u (ticket q) ≡ just (t , q)
    resume : ∀ t q a → arrives e h t q → Responded h t q a →
      delivery a ≡ indexing (ticket q) → ∀ u v → returned a ≤ u →
      published (view h u (selected q)) ≡ just v →
      Survives h u q → Σ Reply λ r → (completed h (ticket q) ≡ just r) ×
        (returned a ≤ readAt r) × (readAt r ≤ returned r) ×
        (delivery r ≡ results) ×
        (checkout r ≡ selected q) × Truth e h (readAt r) (selected q) (report r) ×
        Σ Revision λ w → (published (view h (readAt r) (selected q)) ≡ just w) ×
          Page (mode q) (limit q) (expected e h r q w) (hits r) (streams r) ×
          (∀ x → x ∈ hits r → allowed e (readAt r) (selected q) w x ≡ true)

record Honest (e : Reference) (h : Trace) : Set where
  field
    search : ∀ t q r → arrives e h t q → Responded h t q r →
      Truth e h (readAt r) (selected q) (report r)
    inspection : ∀ t c r → status h t c ≡ just r → Truth e h t c r

noHiddenOmission : ∀ {e h t c r} → Truth e h t c r →
  Report.claimsComplete r ≡ true → ∀ i → needed e c (revision e t c) i ≡ true →
  item (view h t c) i ≡ ready
noHiddenOmission evidence claim = proj₂ (proj₁ (Truth.sound evidence claim))
```

## From every lower-level operation to the eight goals

Use the dispatcher's actual [request type](Catalog.agda). This includes
user, background, control and local editor actions. A request may span
many observations. No operation owns an exemption from another operation's
guarantees. For example, cleanup may remove an unreferenced file version,
but it must preserve a reader's pinned version and stay within the same
accounting rules. Even an observation without a dispatch incurs obligations.

The table identifies the additional evidence each owner must produce in
the lower-level refinement. The common obligation below quantifies over
all eight laws for every history containing the operation. A local proof
about a successful branch cannot discharge it.

| Catalog owners | Evidence to reconstruct independently |
| --- | --- |
| Connection, configuration, selection, registration | Resolve identity, eligibility, effective revisions and authorization from requests and observations. A saved but disabled family has no indexing obligation. |
| Indexing, publication, artifacts | Derive each file, passage, posting, relationship and vector from source. Exhibit actual audit completion and coherent publication, including missed events. |
| Retrieval, structure | Bind the locator, mode, query and limit. Check candidate origins against independent rankings, scope and source spans. Measure quality separately. |
| Knowledge | Derive visibility from family and checkout scope. Reconstruct note changes from the durable request history and enforce replay without duplicate writes. |
| Removal, cleanup | Revoke excluded paths immediately, preserve unrelated snapshots and account for work and memory until reclamation. |
| Continuation, concurrency | Preserve request identity, first arrival time and durable progress across interruptions. Include time spent waiting for locks and workers. |
| Observability, interface, metadata | Bind reported state to the actual read. Account for silent failures, retries, idle periods and all process costs. Local editing alone cannot authorize a durable change. |

```agda
record Purpose (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    m1 : Isolation e h
    m2 : Indexing e h
    m3 : Retrieval l e h
    m4 : Convergence e h
    m5 : Recovery l e h
    m6 : Economy l e h
    m7 : Responsive l e h
    m8 : Honest e h
    continuation : Resumption l e h

```

## Coverage without a stopwatch

Consider a missed rename that also invalidates embeddings. Publication
alone would expose a new filename with missing vectors. Repair alone
could leave an obsolete revision visible. Take the later of the two
finite completion times. Every stable observation from then on must be
complete if all required inputs stayed accessible. This consequence of
M4 and M5 holds even for a machine that misses every release target.

```agda
open import Data.Nat using (_⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-trans)

eventualCoverage : ∀ {l e h} → Purpose l e h → ∀ a c →
  Σ Time λ b → (a ≤ b) × (∀ u → b ≤ u → Stable e c a u →
    (∀ i → needed e c (revision e u c) i ≡ true →
      During a u (λ x → obstacle e x c i ≡ nothing)) → Complete e h u c)
eventualCoverage goals a c
  with Convergence.publish (Purpose.m4 goals) a c | Recovery.repairs (Purpose.m5 goals) a c
... | p , ap , installed | r , ar , repaired =
  (p ⊔ r) , ≤-trans ap (m≤m⊔n p r) , λ u later stable clear →
    installed u (≤-trans (m≤m⊔n p r) later) stable ,
    λ i need → repaired u i (≤-trans (m≤n⊔m p r) later) stable need (clear i need)
```

## Release evidence and failed attempts

Correct operation permits a 2,100 ms commit followed by delivery. The
release check counts the time from submission and rejects that run. A
missing answer and a late answer both fail unless removal terminated the
unanswered request by its cutoff. Reconnecting never changes the original
clock. A continuation has a separate bound from publication. Requiring it
for every visible publication includes the first one.

During repair, a caller can see a truthful partial snapshot. Requiring all
artifacts to be ready for admission to the latency sample would discard
precisely the calls that exercise recovery. M2, M3 and M8 still apply to
every returned page. Coverage after stabilization has a separate deadline.

```agda
record Performance (l : Limits) (e : Reference) (h : Trace) : Set where
  field
    freshness : Freshness l e h
    repairs : ∀ a b c i → a + 300000 + build l + repair l ≤ b →
      Stable e c a b → needed e c (revision e b c) i ≡ true →
      During a b (λ u → obstacle e u c i ≡ nothing) →
      item (view h b c) i ≡ ready
    initial : ∀ t q → arrives e h t q → Due l e h t q → Σ Reply λ r →
      Responded h t q r × (t ≤ readAt r) × (readAt r ≤ returned r) ×
      (activeTime e (returned r) ≤ activeTime e (submitted q) + deadline l (temperature e t q))
    continuationDue : ∀ t q a → arrives e h t q → Responded h t q a →
      delivery a ≡ indexing (ticket q) → ∀ u v → returned a ≤ u →
      published (view h u (selected q)) ≡ just v →
      LiveThrough e h u q (concurrent l) → Σ Reply λ r →
        completed h (ticket q) ≡ just r × (activeTime e (returned r) ≤ activeTime e u + concurrent l)
    p50Pass : ∀ k → 50 * Latency.measured l e h (cohortRows e h k) ≤ 100 * onTime e h (median l) (cohortRows e h k)
    p95Pass : ∀ k → 95 * Latency.measured l e h (cohortRows e h k) ≤ 100 * onTime e h (p95 l) (cohortRows e h k)

-- The two measured deadlines compose even if every notification was lost.
open import Data.Nat.Properties using (m≤m+n; ≤-trans)

settledCoverage : ∀ {l e h} → Performance l e h → ∀ a b c →
  a + 300000 + build l + repair l ≤ b → Stable e c a b →
  (∀ i → needed e c (revision e b c) i ≡ true →
    During a b (λ u → obstacle e u c i ≡ nothing)) →
  Complete e h b c
settledCoverage {l} purpose a b c elapsed stable clear =
  Freshness.publishes (Performance.freshness purpose) a b c
    (≤-trans (m≤m+n _ (repair l)) elapsed) stable ,
  λ i required → Performance.repairs purpose a b c i
    elapsed stable required (clear i required)

-- Every actual request, including a background retry, must preserve
-- unrelated checkouts. A failed publication also preserves its own view.
record Step (e : Reference) (h : Trace) (t : Time) : Set where
  field
    unrelated : ∀ c → mayChange e h t c ≡ false →
      view h (suc t) c ≡ view h t c
    atomic : ∀ c → failedPublication h t c ≡ true →
      view h (suc t) c ≡ view h t c
    inspection : ∀ c r → status h t c ≡ just r → Truth e h t c r

atStep : ∀ {l e h} → Purpose l e h → ∀ t → Step e h t
atStep p t = record
  { unrelated = Recovery.frame (Purpose.m5 p) t
  ; atomic = Recovery.rollback (Purpose.m5 p) t
  ; inspection = Honest.inspection (Purpose.m8 p) t
  }

```

[Service](Service.lagda.md) constructs the eight proofs from lower-level
rules. The [dispatcher](Dispatcher.lagda.md) binds the whole registry to
the raw transition relation, including periods without a request. The
step lemma alone is deliberately insufficient for progress.

## What a release must still demonstrate

Fix the real execution relation independently, including errors, dropped
events and stalled paths. It may not filter histories by these requirements.
For each search mode require an actual populated successful workload with
at least one nonempty reference result. This is additional to safety over
all runs. It prevents an empty execution relation or a release test consisting
only of empty databases from serving as the demonstration.

```agda
record Witness (e : Reference) (h : Trace) (m : Mode) : Set where
  field
    cohort arrival : ℕ
    query : Query
    reply : Reply
    inSample : (arrival , query) ∈ cohortRows e h cohort
    requested : mode query ≡ m
    issued : arrives e h arrival query
    delivered : Responded h arrival query reply
    full : Report.claimsComplete (report reply) ≡ true
    found : hits reply ≢ []

```

The dispatcher requires these witnesses on its own raw paths for a release.
The aggregate checks the refinement theorem. It does not establish that a
particular Rust build has supplied source and runtime measurements or that
its operation registry has been certified.
