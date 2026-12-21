# From pgvector distance to a search score

PostgreSQL stores single-precision coordinates. The binary32 witness below
identifies those inputs exactly. It does not prescribe a reduction order
inside the database. The external observation is the result of pgvector
`stored <=> query` for that pair in one snapshot. The adapter must return
that value. The proofs do not verify the extension or its CPU instructions.

Muninn subtracts that distance from one in double precision. A distance of
0.25 gives a similarity of 0.75. At distance one there is no positive match.
A second dot product in Rust or an expansion into one SQL row per coordinate
would introduce another rounding rule. Near ties can change order across
engines. Use the same observation for every comparison, break score ties by
identity, and round for display only after selection. A failed or nonfinite
calculation cannot certify either branch of a successful evaluation.

```agda
{-# OPTIONS --safe #-}

module Muninn.RetrievalNumerics where
import Muninn.VectorData as V
open import Muninn.Float using (Float; fromℕF; _+F_; _*F_; _/F_)
open import Agda.Builtin.Float using (primFloatNegate; primFloatMinus; primFloatLess; primFloatIsNaN; primFloatIsInfinite; primFloatToRatio)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _<_; _≤_; _≤?_)
open import Data.Integer using (+_)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- Exponent 255 is deliberately absent: NaN/infinity are not stored vectors.
record Binary32 : Set where
  field negative : Bool
        exponent fraction : ℕ
        finiteExponent : exponent < 255
        fractionWidth : fraction < 8388608

magnitude : Binary32 → Float
magnitude word with Binary32.exponent word
... | zero = fromℕF (Binary32.fraction word) /F fromℕF (2 ^ 149)
... | suc e with suc e ≤? 150
...   | yes small = fromℕF (8388608 + Binary32.fraction word) /F fromℕF (2 ^ (150 ∸ suc e))
...   | no large = fromℕF (8388608 + Binary32.fraction word) *F fromℕF (2 ^ (suc e ∸ 150))
widen : Binary32 → Float
widen word with Binary32.negative word
... | false = magnitude word
... | true = primFloatNegate (magnitude word)

record Stored32 (values : List Float) : Set where
  field words : List Binary32
        exactWidening : map widen words ≡ values

record PgVector : Set where
  field
    distance : List Float → List Float → Float

similarity : PgVector → List Float → List Float → Float
similarity db query stored = primFloatMinus (fromℕF 1) (PgVector.distance db stored query)

-- The exact rational image of the *computed* binary64 score supplies ordering.
-- This avoids asserting algebraic laws that rounded Float operations lack.
record Rank : Set where
  field value : Float
        numerator denominator : ℕ
        notNaN : primFloatIsNaN value ≡ false
        notInfinite : primFloatIsInfinite value ≡ false
        positive : 0 < numerator
        denominatorPositive : 0 < denominator
        exactRatio : primFloatToRatio value ≡ (+ numerator , + denominator)

record Cosine (db : PgVector) (query stored : List Float) : Set where
  field rank : Rank
        calculated : Rank.value rank ≡ similarity db query stored
        bounded : Rank.numerator rank ≤ Rank.denominator rank
        rawFinite : V.finite (similarity db query stored ∷ []) ≡ true

-- A nonpositive result is a legitimate non-match, not missing numerical work.
-- Exhaustive evaluation must classify every usable vector by this fixed rule.
data Evaluation (db : PgVector) (query stored : List Float) : Set where
  positive : Cosine db query stored → Evaluation db query stored
  nonpositive : primFloatLess (fromℕF 0) (similarity db query stored) ≡ false →
    primFloatIsNaN (similarity db query stored) ≡ false →
    primFloatIsInfinite (similarity db query stored) ≡ false → Evaluation db query stored

before : Rank → Rank → Bool
before first second with (Rank.numerator second * Rank.denominator first) ≤? (Rank.numerator first * Rank.denominator second)
... | yes _ = true
... | no _ = false
```
