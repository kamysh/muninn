# Search admission under load

The [capacity theorem](Capacity.lagda.md) rules out accepting every burst
under one finite deadline. A refusal belongs at admission. Accepting and
later discarding queued work would make a caller wait and then lose its place.

A slot runs for a fixed allowance in milliseconds. Each accepted request
keeps its original arrival and receives a finish position after all earlier
reservations. The request may finish early. Use the later of arrival and
the reserved tail when adding a slot. This also handles a quiet period
without accumulating capacity credits. A batch is in arrival order, with
simultaneous requests in transport order. Choose the number of slots and
the slice from the workload contract before admission.

For example, with two slots of 50 ms, three requests at the same instant
reserve finishes at 50 and 100 ms. The third receives an explicit retryable
busy reply with a delay until the first slot is free. If it retries, it
competes at its new arrival. Previously admitted requests retain their times.
Busy replies take the transport path and consume no search slot. Keep them
in the offered workload and outside the successful latency sample.

```agda
{-# OPTIONS --safe #-}
module Muninn.Admission (Query : Set) where


open import Data.Nat using (ℕ; suc; zero; _+_; _∸_; _≤_; _<_; _≤?_; _⊔_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤m⊔n; m≤n⊔m; ≤-refl; +-monoʳ-≤)
open import Data.List using (List; []; _∷_; length; map)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

record Pool : Set where
  field
    slice span slots : ℕ
    fitsAll : slots Data.Nat.* slice ≤ span
    nonempty : 0 < slots
    positive : 0 < slice
    room : slice ≤ span

open Pool

data Decision : Set where
  reserved : ℕ → Decision
  retryableBusy : ℕ → Decision

record Receipt : Set where
  constructor receipt
  field
    arrival : ℕ
    query : Query
    decision : Decision

finish : Pool → ℕ → ℕ → ℕ
finish p now tail = (now ⊔ tail) + slice p

delay : Pool → ℕ → ℕ → ℕ
delay p now tail = finish p now tail ∸ (now + span p)

data Step (p : Pool) (now tail : ℕ) : Decision → ℕ → Set where
  accept : finish p now tail ≤ now + span p →
    Step p now tail (reserved (finish p now tail)) (finish p now tail)
  refuse : ¬ (finish p now tail ≤ now + span p) →
    Step p now tail (retryableBusy (delay p now tail)) tail

record Next (p : Pool) (now tail : ℕ) : Set where
  constructor next
  field
    reply : Decision
    cursor : ℕ
    evidence : Step p now tail reply cursor

admit : ∀ p now tail → Next p now tail
admit p now tail with finish p now tail ≤? now + span p
... | yes fits = next _ _ (accept fits)
... | no full = next _ _ (refuse full)

record Batch : Set where
  constructor batch
  field
    replies : List Receipt
    tail : ℕ

schedule : Pool → ℕ → ℕ → List Query → Batch
schedule p now tail [] = batch [] tail
schedule p now tail (q ∷ qs) with admit p now tail
... | next d end proof with schedule p now end qs
...   | batch rs final = batch (receipt now q d ∷ rs) final

allAccounted : ∀ p now tail qs →
  map Receipt.query (Batch.replies (schedule p now tail qs)) ≡ qs
allAccounted p now tail [] = refl
allAccounted p now tail (q ∷ qs) with admit p now tail
... | next d end proof with schedule p now end qs | allAccounted p now end qs
...   | batch rs final | same = cong (q ∷_) same

timely : ∀ {p now tail end cursor} → Step p now tail (reserved end) cursor →
  (now ≤ end) × (tail + slice p ≤ end) × (end ≤ now + span p)
timely {p} {now} {tail} (accept bound) =
  ≤-trans (m≤m⊔n now tail) (m≤m+n _ _) ,
  Data.Nat.Properties.+-monoˡ-≤ (slice p) (m≤n⊔m now tail) , bound

noDisplacement : ∀ {p now tail wait cursor} →
  Step p now tail (retryableBusy wait) cursor → cursor ≡ tail
noDisplacement (refuse _) = refl

noFalseBusy : ∀ {p now tail wait cursor} →
  Step p now tail (retryableBusy wait) cursor → ¬ (finish p now tail ≤ now + span p)
noFalseBusy (refuse full) = full

withinDeadline : ∀ {p now tail end cursor} → Step p now tail (reserved end) cursor →
  ∀ d → span p ≤ d → end ≤ now + d
withinDeadline {now = now} (accept fits) d bound = ≤-trans fits (+-monoʳ-≤ now bound)
```

## Consecutive arrivals

The next batch inherits the reserved finish subject to reclamation
of completed and cancelled slots. A failed attempt cannot release another caller's
reservation. Compute admissions from the original order, before the program
selects a worker. Counting only calls that returned would lose stalled work.

```agda
accepted : List Receipt → List Query
accepted [] = []
accepted (receipt _ q (reserved _) ∷ rest) = q ∷ accepted rest
accepted (receipt _ q (retryableBusy _) ∷ rest) = accepted rest

busy : List Receipt → List Receipt
busy [] = []
busy (receipt _ q (reserved _) ∷ rest) = busy rest
busy (receipt t q (retryableBusy w) ∷ rest) = receipt t q (retryableBusy w) ∷ busy rest

```

## Trace an accepted search back to its reservation

A proof about a single call to `admit` would miss a batch implementation
that silently inserted a request or reset the cursor. Recover the actual
reservation for each accepted member, including after earlier refusals.
This also identifies the transport input that owns the ticket.

```agda
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ)

Reservation : Pool → ℕ → Query → List Receipt → Set
Reservation p now q rs = Σ ℕ λ end → Σ ℕ λ tail →
  (receipt now q (reserved end) ∈ rs) × Step p now tail (reserved end) end

origin : ∀ p now tail qs q →
  q ∈ accepted (Batch.replies (schedule p now tail qs)) →
  (q ∈ qs) × Reservation p now q (Batch.replies (schedule p now tail qs))
origin p now tail [] q ()
origin p now tail (x ∷ xs) q with admit p now tail
... | next _ end step with schedule p now end xs | origin p now end xs q
...   | batch rs final | previous with step
...     | accept fits = λ where
  (here refl) → here refl , _ , tail , here refl , accept fits
  (there later) → let member , at , from , row , proof = previous later
                  in there member , at , from , there row , proof
...     | refuse full = λ later →
  let member , at , from , row , proof = previous later
  in there member , at , from , there row , proof
```

## Keep a slot through publication

A first search can send its indexing response and remain unfinished for
minutes. Freeing that slot at the first response would let thousands of
searches wake up at publication, all with the same deadline. Count the
original request until a final result was delivered before the current
wall tick. Recompute the waiting set from earlier decisions and observed
deliveries. A missing row in a worker's queue cannot create spare capacity.

If all four reservations are cancelled after one millisecond, retaining
their old finish would refuse the next caller for another 499 ms. Cap
the inherited tail by one slice for each remaining request. The proof
of vacancy uses the pool invariant that all slots fit in the deadline.
For example, if three of four positions are waiting for publication, the
first new request can take the remaining position. Later callers receive
a retry delay of one slice. This is a time to check again, not a promise
that indexing will have finished. A refusal never reserves future time.

```agda
open import Data.Bool using (Bool; true; false)
open import Data.List using (take; drop; _++_)
open import Data.List.Properties using (length-++; take++drop≡id; map-++)
open import Data.Nat.Properties using (m+[n∸m]≡n; +-monoʳ-≤; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (trans; sym; subst)

module Stream (clock : ℕ → ℕ) (pool : Pool) (offers : ℕ → List Query)
              (finished : ℕ → ℕ → Query → Bool) where
  Entry = ℕ × Query

  keep : ℕ → List Entry → List Entry
  keep t [] = []
  keep t ((a , q) ∷ rest) with finished t a q
  ... | true = keep t rest
  ... | false = (a , q) ∷ keep t rest

  shrinking : ∀ t xs → length (keep t xs) ≤ length xs
  shrinking t [] = z≤n
  shrinking t ((a , q) ∷ rest) with finished t a q
  ... | true = Data.Nat.Properties.m≤n⇒m≤1+n (shrinking t rest)
  ... | false = s≤s (shrinking t rest)

  record State : Set where
    constructor state
    field
      tail : ℕ
      waiting : List Entry
      bounded : length waiting ≤ slots pool

  tag : ℕ → List Query → List Entry
  tag t [] = []
  tag t (q ∷ qs) = (t , q) ∷ tag t qs

  counted : ∀ t rs → length (tag t (accepted rs)) ≤ length rs
  counted t [] = z≤n
  counted t (receipt a q (reserved end) ∷ rs) = s≤s (counted t rs)
  counted t (receipt a q (retryableBusy w) ∷ rs) =
    Data.Nat.Properties.m≤n⇒m≤1+n (counted t rs)

  refuseRest : ℕ → List Query → List Receipt
  refuseRest t [] = []
  refuseRest t (q ∷ qs) = receipt (clock t) q (retryableBusy (slice pool)) ∷ refuseRest t qs

  refused : ∀ t qs → map Receipt.query (refuseRest t qs) ≡ qs
  refused t [] = refl
  refused t (q ∷ qs) = cong (q ∷_) (refused t qs)

  unchanged : ∀ t rs qs → accepted (rs ++ refuseRest t qs) ≡ accepted rs
  unchanged t [] [] = refl
  unchanged t [] (q ∷ qs) = unchanged t [] qs
  unchanged t (receipt a q (reserved end) ∷ rs) qs = cong (q ∷_) (unchanged t rs qs)
  unchanged t (receipt a q (retryableBusy w) ∷ rs) qs = unchanged t rs qs

  length-take-≤ : ∀ n (xs : List Query) → length (take n xs) ≤ n
  length-take-≤ zero xs = z≤n
  length-take-≤ (suc n) [] = z≤n
  length-take-≤ (suc n) (x ∷ xs) = s≤s (length-take-≤ n xs)

  open import Data.Nat using (_*_)
  open import Data.Nat.Properties using (m⊓n≤n; m⊓n≤m; ⊔-lub; +-monoˡ-≤; *-monoˡ-≤; +-assoc; +-comm)

  module Shift (t : ℕ) (previous : State) where
    old = keep t (State.waiting previous)
    capacity = slots pool ∸ length old
    prefix = take capacity (offers t)
    suffix = drop capacity (offers t)
    -- Compact only the unused tail. No survivor receives a later finish.
    cursor = State.tail previous Data.Nat.⊓ (clock t + length old Data.Nat.* slice pool)
    planned = schedule pool (clock t) cursor prefix
    rows = Batch.replies planned
    output = rows ++ refuseRest t suffix
    incoming = tag t (accepted rows)

    neverLater : cursor ≤ State.tail previous
    neverLater = m⊓n≤m _ _

    vacancy : length old < slots pool → finish pool (clock t) cursor ≤ clock t + span pool
    vacancy roomForOne = ≤-trans (+-monoˡ-≤ cost
        (⊔-lub (m≤m+n (clock t) amount) (m⊓n≤n (State.tail previous) (clock t + amount))))
      (≤-trans (≤-reflexive (+-assoc (clock t) amount cost))
        (+-monoʳ-≤ (clock t) (≤-trans (≤-reflexive (+-comm amount cost))
          (≤-trans (*-monoˡ-≤ cost roomForOne) (fitsAll pool)))))
      where
      cost = slice pool
      amount = length old * cost

    space : length incoming ≤ capacity
    space = ≤-trans (counted t rows)
      (subst (_≤ capacity) (sym rowCount) (length-take-≤ capacity (offers t)))
      where
      open import Data.List.Properties using (length-map)
      rowCount : length rows ≡ length prefix
      rowCount = trans (sym (length-map Receipt.query rows))
        (cong length (allAccounted pool (clock t) cursor prefix))

    bound : length (old ++ incoming) ≤ slots pool
    bound = subst (_≤ slots pool) (sym (length-++ old))
      (≤-trans (+-monoʳ-≤ (length old) space)
        (≤-reflexive (m+[n∸m]≡n (≤-trans (shrinking t (State.waiting previous)) (State.bounded previous)))))

    nextState = state (Batch.tail planned) (old ++ incoming) bound

    complete : map Receipt.query output ≡ offers t
    complete rewrite map-++ Receipt.query rows (refuseRest t suffix)
                   | allAccounted pool (clock t) cursor prefix
                   | refused t suffix = take++drop≡id capacity (offers t)

    admitted : ∀ q → q ∈ accepted output →
      (q ∈ offers t) × Reservation pool (clock t) q output
    admitted q member with origin pool (clock t) cursor prefix q
      (subst (q ∈_) (unchanged t rows suffix) member)
    ... | input , end , tail , receiptIn , proof =
      subst (q ∈_) (take++drop≡id capacity (offers t)) (lift input) ,
      end , tail , lift receiptIn , proof
      where
      lift : ∀ {A : Set} {x : A} {xs ys} → x ∈ xs → x ∈ xs ++ ys
      lift (here eq) = here eq
      lift (there rest) = there (lift rest)

  history : ℕ → State
  history zero = state zero [] z≤n
  history (suc t) = Shift.nextState t (history t)

  decisions : ℕ → List Receipt
  decisions t = Shift.output t (history t)

  accounted : ∀ t → map Receipt.query (decisions t) ≡ offers t
  accounted t = Shift.complete t (history t)

  survives : ∀ {t a q xs} → (a , q) ∈ xs → finished t a q ≡ false →
    (a , q) ∈ keep t xs
  survives {t} (here refl) pending rewrite pending = here refl
  survives {t} {xs = (u , x) ∷ xs} (there later) pending with finished t u x
  ... | true = survives later pending
  ... | false = there (survives later pending)

  carry : ∀ t a q → (a , q) ∈ State.waiting (history t) → finished t a q ≡ false →
    (a , q) ∈ State.waiting (history (suc t))
  carry t a q waiting pending = lift (survives {t} waiting pending)
    where
    lift : ∀ {x : Entry} {xs ys} → x ∈ xs → x ∈ xs ++ ys
    lift (here eq) = here eq
    lift (there rest) = there (lift rest)
```

## Enter the waiting set

An accepted request must enter the very set whose size is bounded.
Otherwise an empty waiting set would satisfy a size check and still let
the next batch overbook every slot. The proof also covers several calls
accepted in one tick and calls that finish in that same tick. Delivery
releases a slot when the next batch consults the completed history.

```agda
  enters : ∀ t q → q ∈ accepted (decisions t) →
    (t , q) ∈ State.waiting (history (suc t))
  enters t q admitted = append old (tagged (subst (q ∈_) (unchanged t rows suffix) admitted))
    where
    open Shift t (history t) using (old; rows; suffix)
    tagged : ∀ {xs} → q ∈ xs → (t , q) ∈ tag t xs
    tagged (here refl) = here refl
    tagged (there later) = there (tagged later)
    append : ∀ (xs : List Entry) {ys} → (t , q) ∈ ys → (t , q) ∈ xs ++ ys
    append [] present = present
    append (_ ∷ xs) present = there (append xs present)

  reclaimed : ∀ t a q xs → (a , q) ∈ xs → finished t a q ≡ true →
    length (keep t xs) < length xs
  reclaimed t a q (.((a , q)) ∷ xs) (here refl) done rewrite done = s≤s (shrinking t xs)
  reclaimed t a q ((v , x) ∷ xs) (there later) done with finished t v x
  ... | true = s≤s (shrinking t xs)
  ... | false = s≤s (reclaimed t a q xs later done)

  reusable : ∀ t a q → (a , q) ∈ State.waiting (history t) → finished t a q ≡ true →
    finish pool (clock t) (Shift.cursor t (history t)) ≤ clock t + span pool
  reusable t a q member done = Shift.vacancy t (history t)
    (≤-trans (reclaimed t a q _ member done) (State.bounded (history t)))
```
