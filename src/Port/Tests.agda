{-# OPTIONS --cubical --safe --guardedness #-}
-- Positive sanity tests for the port.
module Port.Tests where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Relation.Nullary

open import Port.Definitions
open import Port.Sequential
open import Port.SetLevel
open import Port.Cantor
open import Port.BAut
open import Port.NonSplitting

-- T1: Thm 3.7 on Bool × Bool with snap (w , b) ↦ (w , true); K is refl,
-- and the splitting type is Bool (via Lemma 3.4-style iso).
snap : Bool × Bool → Bool × Bool
snap (w , _) = w , true

snapSplit : Splitting ℓ-zero snap
snapSplit = Theorem3-7 (isSet× isSetBool isSetBool) snap (λ _ → refl)

snap-K-refl : ∀ x → snd snapSplit x ≡ refl
snap-K-refl x = refl

Fix-snap≅Bool : Iso (Retract.A (fst snapSplit)) Bool
Fix-snap≅Bool = iso (λ p → fst (fst p)) (λ w → (w , true) , refl) (λ _ → refl)
  (λ { ((w , b) , p) → Σ≡Prop (λ _ → isSet× isSetBool isSetBool _ _) p })

-- T2: Thm 5.3 on a non-set: const base on BAut Cantor (Kraus' Example 5.1
-- shape) is quasi-idempotent with I = J = refl, so it splits; s ∘ r = f
-- definitionally.
constBase : X → X
constBase _ = base

constBaseSplit : Splitting (ℓ-suc ℓ-zero) constBase
constBaseSplit = quasiIdempotent→splits constBase (λ _ → refl) (λ _ → refl)

constBase-K : ∀ x → Retract.s (fst constBaseSplit) (Retract.r (fst constBaseSplit) x) ≡ base
constBase-K x = refl

-- T3: Lemma 3.6 round trip: the splitting from Thm 5.3 again yields a
-- quasi-idempotence witness (no contradiction with Thm 4.6 for const).
constBase-quasi : Σ[ I ∈ isPreIdempotent constBase ] isQuasiIdempotent constBase I
constBase-quasi = split→quasiIdem constBaseSplit

-- T4: action of f on loops is h ↦ h + id (definitionally, on first components)
f-on-loops : (p : base ≡ base) → cong fst (cong f p) ≡ cong (_⊎ Cantor) (cong fst p)
f-on-loops p = refl

-- T5: the flip of C + C is a genuine non-trivial loop at f(base)
flipLoop : f base ≡ f base
flipLoop = BAut≡ (ua ⊎-swap-≃)

flip-nontrivial : ¬ (flipLoop ≡ refl)
flip-nontrivial q = true≢false (cong isInr (sym (uaβ ⊎-swap-≃ (inl c0)) ∙ cong (λ p → transport (cong fst p) (inl c0)) q ∙ transportRefl (inl c0)))
  where
  c0 : Cantor
  c0 _ = true
  isInr : Cantor ⊎ Cantor → Bool
  isInr (inl _) = false
  isInr (inr _) = true
