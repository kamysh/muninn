# Can the registry meet every promised deadline?

A search held in the queue is already consuming its caller's time. At the
same time the dispatcher can finish only one action at a clock position.
A closed script has a unique result because each database transaction
determines the next continuation. Even two different derivations of a
reply at that position therefore identify the same query.

For example, with a 50 ms bound and an immediate first reply there are
51 possible delivery positions. A burst of 52 distinct queries cannot fit.
This chapter proves the obstruction for any start, duration, registry,
observation function and workload. No assumptions about CPU speed enter it.

```agda
{-# OPTIONS --safe #-}
module Muninn.Capacity where

open import Muninn.Dispatcher
import Muninn.Purpose as P
import Muninn.SearchClock as C
open import Data.Bool using (true; false)
open import Data.Nat using (ℕ; suc; _+_; _∸_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; ∸-monoˡ-≤; m+n∸m≡n; m+[n∸m]≡n)
open import Data.Fin using (Fin; fromℕ<; toℕ)
open import Data.Fin.Properties using (pigeonhole; toℕ-fromℕ<)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

unique : ∀ {A w x y u v} {script : Execution.Script A} →
  Execution.Completed script w x u → Execution.Completed script w y v → x ≡ y
unique Execution.stop Execution.stop = refl
unique (Execution.committed p) (Execution.committed q) = unique p q

oneSlot : ∀ {reg t t′ q q′ r r′ a w v} →
  Sent reg t q r a w v → Sent reg t′ q′ r′ a w v → q ≡ q′
oneSlot (searchReply p) (searchReply q) = refl

oneReply : ∀ {reg t q r r′ a w v} →
  Sent reg t q r a w v → Sent reg t q r′ a w v →
  P.Reply.returned r ≡ P.Reply.returned r′ → r ≡ r′
oneReply {reg} {t} {q} {r} {r′}
  (searchReply (x , p , first)) (searchReply (y , p′ , second)) same =
  just-injective (trans (sym first) (trans
    (Relation.Binary.PropositionalEquality.cong₂ (Operation.searchReply (reader reg q) t q)
      same (unique p p′)) second))

module Load sources e readView observe system where
  module D = Machine sources e readView observe system
  open P.Reply
  open P.Reference
  module Clock = C.Count (monitor e)

  exclusive : ∀ {path : D.History} {t q q′ r r′} →
    D.Emits path t q r → D.Emits path t q′ r′ → returned r ≡ returned r′ → q ≡ q′
  exclusive {path} {t} {q} {r = r} left right same =
    oneSlot (subst (λ u → Sent (System.registry system) t q r
      (D.action path u) (path u) (path (suc u))) same (proj₂ left)) (proj₂ right)

  limit : ∀ {l} → D.Certified l → ∀ t d n (batch : Fin n → P.Query) →
    (∀ i j → i Data.Fin.< j → batch i ≢ batch j) →
    (∀ i → P.arrives e (D.trace D.path₀) t (batch i)) →
    (∀ i → P.Due l e (D.trace D.path₀) t (batch i)) →
    (∀ i → P.deadline l (temperature e t (batch i)) ≤ d) →
    suc d < n → ⊥
  limit {l} cert t d n batch distinct issued live bounded tooMany =
    collide (pigeonhole tooMany slot)
    where
    open import Data.Nat.Properties using (+-monoʳ-≤; +-mono-≤)
    open import Data.Product using (∃₂)
    service = P.Purpose.m7 (D.everyExecution cert D.path₀ D.nonempty)
    packet = λ i → P.Responsive.delivers service t (batch i) (issued i) (live i)
    reply = λ i → proj₁ (packet i)
    when = λ i → Clock.elapsed (returned (reply i))
    lower : ∀ i → Clock.elapsed t ≤ when i
    lower i = let _ , _ , start , end , _ = packet i in Clock.monotone (≤-trans start end)
    upper : ∀ i → when i ∸ Clock.elapsed t ≤ d
    upper i =
      let _ , _ , _ , _ , finish = packet i
      in subst (_ ≤_) (m+n∸m≡n (Clock.elapsed t) d)
        (∸-monoˡ-≤ (Clock.elapsed t) (≤-trans finish (+-mono-≤ (Clock.monotone (P.orderedAdmission e (D.trace D.path₀) t (batch i) (issued i))) (bounded i))))
    slot : Fin n → Fin (suc d)
    slot i = fromℕ< (s≤s (upper i))
    restore : ∀ i → Clock.elapsed t + toℕ (slot i) ≡ when i
    restore i = trans (cong (Clock.elapsed t +_) (toℕ-fromℕ< (s≤s (upper i)))) (m+[n∸m]≡n (lower i))
    emitted : ∀ i → D.Emits D.path₀ t (batch i) (reply i)
    emitted i = D.Certified.original cert D.path₀ D.nonempty t _ _ (proj₁ (proj₂ (packet i)))
    collide : (∃₂ λ i j → i Data.Fin.< j × slot i ≡ slot j) → ⊥
    collide (i , j , lt , equal) = distinct i j
      lt (exclusive {D.path₀} (emitted i) (emitted j)
        (Clock.uniqueLive _ _ (proj₁ (emitted i)) (proj₁ (emitted j))
          (trans (sym (restore i)) (trans (cong (λ s → Clock.elapsed t + toℕ s) equal) (restore j)))))

  outage : ∀ {l} → D.Certified l → ∀ t q → P.arrives e (D.trace D.path₀) t q →
    P.Due l e (D.trace D.path₀) t q →
    (∀ u → t ≤ u → activeTime e u ≤ activeTime e (P.Query.submitted q) + P.deadline l (temperature e t q) →
      available e u ≡ false) → ⊥
  outage cert t q issued live down
    with P.Responsive.delivers (P.Purpose.m7 (D.everyExecution cert D.path₀ D.nonempty)) t q issued live
  ... | r , received , started , finished , due =
    impossible (trans (sym (proj₁ (D.Certified.original cert D.path₀ D.nonempty t q r received)))
      (down (returned r) (≤-trans started finished) due))
    where
    impossible : true ≢ false
    impossible ()
```

Every delivered search must have a live tick within its charged budget.
A finite external outage leaves the charged time unchanged. The proof
still rules out using a paused tick as an extra delivery slot. The
original arrival and every earlier millisecond of internal waiting count.
