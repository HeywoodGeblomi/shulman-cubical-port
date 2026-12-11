{-# OPTIONS --cubical --safe --guardedness #-}
-- Definition 4.5 of Shulman (arXiv:1507.03634) and the basepoint /
-- delooping facts stated in the paragraph after it:
--   BAut(Y) := Σ (Z : Type) . ∥ Z = Y ∥   (propositional truncation ∥_∥₁, a HIT)
--   paths in BAut(Y) are paths of first components (the truncation is a prop),
--   hence (univalence) equivalences;
--   the loop space at the basepoint (Y , |refl|) is Y ≃ Y (= Aut Y);
--   every point is merely equal to the basepoint (BAut Y is connected).
-- Univalence is a theorem in Cubical Agda (Cubical.Foundations.Univalence).
module Port.BAut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT

private variable ℓ : Level

-- Definition 4.5
BAut : Type ℓ → Type (ℓ-suc ℓ)
BAut {ℓ} Y = Σ[ Z ∈ Type ℓ ] ∥ Z ≡ Y ∥₁

module _ {Y : Type ℓ} where
  -- basepoint (Y , |refl_Y|)
  base : BAut Y
  base = Y , ∣ refl ∣₁

  -- paths in BAut Y = paths of underlying types
  BAut≡ : {Z Z' : BAut Y} → fst Z ≡ fst Z' → Z ≡ Z'
  BAut≡ {Z} {Z'} p i =
    p i , isProp→PathP (λ i → squash₁ {A = p i ≡ Y}) (snd Z) (snd Z') i

  BAut≡≃ : {Z Z' : BAut Y} → (fst Z ≡ fst Z') ≃ (Z ≡ Z')
  BAut≡≃ = Σ≡PropEquiv (λ _ → squash₁)

  -- ... and hence equivalences of underlying types (univalence)
  BAutPath≃Equiv : {Z Z' : BAut Y} → (Z ≡ Z') ≃ (fst Z ≃ fst Z')
  BAutPath≃Equiv = compEquiv (invEquiv BAut≡≃) univalence

  -- the loop space at the basepoint is Aut(Y)
  ΩBAut≃Aut : (base ≡ base) ≃ (Y ≃ Y)
  ΩBAut≃Aut = BAutPath≃Equiv

  -- the loop built from an automorphism e acts on the fibre as e
  loop : Y ≃ Y → base ≡ base
  loop e = BAut≡ (ua e)

  loop-acts : (e : Y ≃ Y) (y : Y) → transport (cong fst (loop e)) y ≡ equivFun e y
  loop-acts e y = uaβ e y

  -- BAut Y is connected: every point is merely equal to the basepoint
  BAut-connected : (Z : BAut Y) → ∥ base ≡ Z ∥₁
  BAut-connected Z = PT.map (λ p → BAut≡ (sym p)) (snd Z)
