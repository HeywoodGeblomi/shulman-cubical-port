{-# OPTIONS --cubical --safe --guardedness #-}
-- The three targets of this port, stated once with explicit types.
module Port.Targets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary

open import Port.Definitions
open import Port.Sequential
open import Port.SetLevel
open import Port.NonSplitting

-- (1) Theorem 3.7: on an hSet every pre-idempotent splits.
target1 : ∀ {ℓ} {X : Type ℓ} → isSet X → (f : X → X) → isPreIdempotent f
        → Splitting ℓ f
target1 = Theorem3-7

-- (2) Theorem 5.3: every quasi-idempotent (f , I , J), J x : ap_f (I x) = I (f x),
-- splits (sequential-limit construction; funext only, which is built in).
target2 : ∀ {ℓ} {X : Type ℓ} (f : X → X) (I : isPreIdempotent f)
        → isQuasiIdempotent f I → Splitting ℓ f
target2 = quasiIdempotent→splits

-- (3) Theorem 4.6: on X = BAut(Cantor) there is a PRE-idempotent
-- (f Z = Z + C, I = (4.1)) that is not quasi-idempotent for any I, and
-- has no splitting at any universe level of the splitting type.
target3 : (ℓ' : Level) → Σ[ e ∈ PreIdempotent X ]
            (¬ (Σ[ I ∈ isPreIdempotent (fst e) ] isQuasiIdempotent (fst e) I))
          × (¬ Splitting ℓ' (fst e))
target3 ℓ' = f-preIdempotent , f-not-quasiIdempotent , snd (Theorem4-6 ℓ')
