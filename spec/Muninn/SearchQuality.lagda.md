# Measuring a retrieval workload

A single request has a safety contract. A workload has a quality target.
Returning nine correct neighbours out of ten can be a valid response and
a contribution of 90% to the workload. Paired with a perfect page of ten,
the mean is 95%. A single wrong-checkout hit invalidates the response
even when every other query is perfect.

Fix the workload, size and selectivity boundaries, clients and relevance
judgments independently of the measured replies. The family count comes
from a physical inventory of searchable vector rows. Count eligible rows
for the selected checkout before applying a similarity threshold. These
are external measurements at the same database snapshot. Never use the
number of candidates found by the algorithm as either count. A checkout
with 1,000 visible rows out of 100,000 tests a different filter from one
with 99,000. Require observations on both sides of each predeclared cut.
Choose cuts from the target deployment and include working sets larger
than one process can hold. Proofs can require a spread and check the
arithmetic. Only a comparison with production can justify those cuts.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchQuality where

import Muninn.Purpose as P
import Data.Empty
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_; map; length; take)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _∸_; _<_; _≤_; _≤?_; _+_; _*_)
open import Data.Nat.DivMod using (_/_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open P.Query
open P.Reply

record Plan : Set where
  field
    sizeCut percentCut : ℕ
    sizePositive : 0 < sizeCut
    interior : (0 < percentCut) × (percentCut < 100)
    client : P.Query → ℕ
    judged : P.Checkout → P.Revision → String → List P.Hit
    indexed visible : P.Time → P.Checkout → P.Revision → ℕ

Final : P.Trace → P.Time → P.Query → P.Reply → Set
Final h t q r = delivery r ≡ P.results ×
  (P.Responded h t q r ⊎
    (Σ P.Reply λ a → P.Responded h t q a ×
      (delivery a ≡ P.indexing (ticket q)) ×
      (P.Trace.completed h (ticket q) ≡ just r)))

record Row (e : P.Reference) (h : P.Trace) (m : P.Mode) : Set where
  field
    t : P.Time
    q : P.Query
    r : P.Reply
    v : P.Revision
    admitted : P.arrives e h t q
    method : mode q ≡ m
    depth : limit q ≡ 10
    sent : Final h t q r
    snapshot : P.View.published (P.Trace.view h (readAt r) (selected q)) ≡ just v

  reference = P.Ranking.primary (P.expected e h r q v)
  key = ticket q

record Census (e : P.Reference) (h : P.Trace) (m : P.Mode) : Set where
  field
    rows : List (Row e h m)
    once : Unique (map Row.key rows)
    every : ∀ t q r → P.arrives e h t q → mode q ≡ m → Final h t q r →
      Σ (Row e h m) λ a → a ∈ rows × (Row.t a ≡ t) × (Row.q a ≡ q) × (Row.r a ≡ r)
```

## Counting without letting the reader choose the denominator

Take every delivered semantic or hybrid page in the release trace, even
a late one. Each request has depth ten. Count the final continuation once
instead of scoring the indexing notice as an empty page. The separate
deadline checks still reject missing or late replies. The independent
reference uses the original query at the read revision with the same
readiness mask. Repeating the query later can observe a different corpus.

For semantic retrieval use the first ten exact identities, or all of
them if fewer exist. Count a short answer against the entire reference
page. An expected page of two with one correct answer earns half credit.
2,520 is divisible by every possible nonzero denominator from one to ten.
Thus integer units encode each fraction exactly. Empty references receive
no credit and no weight. Report their count separately.

For hybrid retrieval the assessor identifies relevant passages for the
task before seeing the system output. Record success@10, the fraction
of judged queries with at least one relevant result. The relevant set
can contain more than ten acceptable answers. Exhaustive fusion cannot
supply those judgments. Report the measured rate without inventing a
minimum relevance target. Require judged positives in every group.

```agda
record Tally : Set where
  constructor tally
  field emptyReferences scored units : ℕ

add : Tally → Tally → Tally
add (tally a b c) (tally d f g) = tally (a + d) (b + f) (c + g)

sumBy : ∀ {A : Set} → (A → Tally) → List A → Tally
sumBy measure [] = tally 0 0 0
sumBy measure (x ∷ xs) = add (measure x) (sumBy measure xs)

credit : List P.Hit → List P.Hit → Tally
credit [] _ = tally 1 0 0
credit (x ∷ xs) actual =
  tally 0 1 ((2520 * P.matches (x ∷ xs) actual) / suc (length xs))

recall10 : ∀ {e h} → Row e h P.approximate → Tally
recall10 a = credit (take 10 (Row.reference a)) (take 10 (hits (Row.r a)))

success : List P.Hit → List P.Hit → Tally
success [] _ = tally 1 0 0
success (x ∷ xs) actual with P.matches (x ∷ xs) actual
... | zero = tally 0 1 0
... | suc _ = tally 0 1 2520

relevance10 : ∀ {e h} → Plan → Row e h P.hybrid → Tally
relevance10 plan a = success
  (Plan.judged plan (selected (Row.q a)) (Row.v a) (terms (Row.q a)))
  (take 10 (hits (Row.r a)))

Pass : P.Limits → Tally → Set
Pass l score = 0 < Tally.scored score ×
  (P.Limits.recallPercent l * (2520 * Tally.scored score) ≤ 100 * Tally.units score)

emptyCannotPass : ∀ l score → Tally.scored score ≡ 0 → Pass l score → Data.Empty.⊥
emptyCannotPass l (tally empty .0 points) refl (() , _)

belowTarget : ∀ l score →
  100 * Tally.units score < P.Limits.recallPercent l * (2520 * Tally.scored score) →
  Pass l score → Data.Empty.⊥
belowTarget l score short (_ , enough) =
  Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans short enough)
```

## What qualifies as a measurement

Report the four combinations of smaller or larger inventories and narrow
or broad filters separately. The 95% semantic gate applies to the whole
workload. The breakdown makes a concentrated loss visible. Neither
repeated operation IDs nor a run of only empty searches can supply it.
Include overlapping calls on distinct clients. Count actual completed
pages per elapsed millisecond for throughput. Waiting for the database
or for admission is part of that interval.

```agda
record Scale (plan : Plan) {e h m} (a : Row e h m) : Set where
  open Row a
  size = Plan.indexed plan (readAt r) (selected q) v
  count = Plan.visible plan (readAt r) (selected q) v
  field
    physical : count ≤ size
    sufficient : length reference ≤ count

within : ∀ {e h m} → Plan → Bool → Bool → Row e h m → Bool
within plan small narrow a = same small (does (size ≤? Plan.sizeCut plan)) ∧
  same narrow (does ((100 * count) ≤? (Plan.percentCut plan * size)))
  where
  open Row a
  size = Plan.indexed plan (readAt r) (selected q) v
  count = Plan.visible plan (readAt r) (selected q) v
  same : Bool → Bool → Bool
  same true b = b
  same false true = false
  same false false = true

group : ∀ {e h m} → Plan → (Row e h m → Tally) → Bool → Bool → Row e h m → Tally
group plan measure small narrow a with within plan small narrow a
... | true = measure a
... | false = tally 0 0 0

record Report (plan : Plan) {e h m} (sample : Census e h m)
              (measure : Row e h m → Tally) : Set where
  open Census sample
  overall = sumBy measure rows
  breakdown = λ small narrow → sumBy (group plan measure small narrow) rows
  field
    inventory : ∀ a → a ∈ rows → Scale plan a
    exercised : ∀ small narrow → 0 < Tally.scored (breakdown small narrow)
    first last : ℕ
    elapsed : first < last
    range : ∀ a → a ∈ rows → (first ≤ submitted (Row.q a)) × (returned (Row.r a) ≤ last)
    begins : Σ (Row e h m) λ a → a ∈ rows × (submitted (Row.q a) ≡ first)
    ends : Σ (Row e h m) λ a → a ∈ rows × (returned (Row.r a) ≡ last)
    overlappingClients : Σ (Row e h m) λ a → Σ (Row e h m) λ b →
      a ∈ rows × b ∈ rows × (Plan.client plan (Row.q a) ≢ Plan.client plan (Row.q b)) ×
      (Row.t a < returned (Row.r b)) × (Row.t b < returned (Row.r a))

  -- Report the exact numerator and denominator. Do not round an elapsed
  -- second or drop a slow request before computing throughput.
  throughput : ℕ × ℕ
  throughput = (1000 * length rows) , (last ∸ first)

record Qualified (plan : Plan) (l : P.Limits) (e : P.Reference) (h : P.Trace) : Set where
  field
    semantic : Census e h P.approximate
    hybrid : Census e h P.hybrid
    recall : Report plan semantic recall10
    relevance : Report plan hybrid (relevance10 plan)
    meetsTarget : Pass l (Report.overall recall)
```
