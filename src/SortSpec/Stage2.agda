{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 2 of the symmetry-invariant sort spec: ties give bins
(parabolic factorization, "S_n factors through ∏ S_{n_i}").

For k bins with sizes ns : Fin k → ℕ (empty bins, ns i = 0, allowed) and
n = totalSum ns:

  binsEquiv ns :
    (Σ[ Z ∈ BAut (Fin n) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ]
       ((i : Fin k) → ∥ fiber f i ≃ Fin (ns i) ∥₁))
    ≃ ((i : Fin k) → BAut (Fin (ns i)))

Forward map: take fibres. Backward map: B ↦ (Σ i , B i , fst).
Fin is Cubical.Data.SumFin.

-}
module SortSpec.Stage2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Functions.Fibration using (fibrationEquiv)

open import Cubical.Data.Nat
import Cubical.Data.Empty as ⊥
open ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.SumFin.Properties using (SumFinΣ≃)
open import Cubical.Data.FinSet.FiniteChoice using (choice≃Fin)

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.PropositionalTruncation.Properties using (propTrunc≃; propTruncIdempotent≃)

open import SortSpec.BAut

-- a map is the sum of its fibres
fibreDecomp : {E B : Type} (f : E → B) → E ≃ Σ B (fiber f)
fibreDecomp {E} {B} f = isoToEquiv i
  where
  i : Iso E (Σ B (fiber f))
  Iso.fun i x = f x , x , refl
  Iso.inv i (b , x , q) = x
  Iso.rightInv i (b , x , q) j = q j , x , λ k → q (j ∧ k)
  Iso.leftInv i x = refl

module _ {k : ℕ} (ns : Fin k → ℕ) where

  private
    n = totalSum ns
    Fib = Σ[ Z ∈ Type ] (Z → Fin k)
    Q : Fib → Type
    Q Zf = (i : Fin k) → ∥ fiber (snd Zf) i ≃ Fin (ns i) ∥₁

    isPropQ : (Zf : Fib) → isProp (Q Zf)
    isPropQ Zf = isPropΠ λ _ → squash₁

  Bins : Type₁
  Bins = Σ[ Z ∈ BAut (Fin n) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ]
           ((i : Fin k) → ∥ fiber f i ≃ Fin (ns i) ∥₁)

  -- the size of the total space follows from the bin sizes (finite choice,
  -- choice≃Fin, proved by induction on k in the library)
  sizeFromBins : (Zf : Fib) → Q Zf → ∥ fst Zf ≡ Fin n ∥₁
  sizeFromBins (Z , f) q =
    PT.map (λ h → ua (compEquiv (fibreDecomp f)
                     (compEquiv (Σ-cong-equiv-snd h) (SumFinΣ≃ k ns))))
           (equivFun (choice≃Fin _) q)

  private
    step1 : Bins ≃ (Σ[ Zf ∈ Fib ] (∥ fst Zf ≡ Fin n ∥₁ × Q Zf))
    step1 = isoToEquiv i
      where
      i : Iso _ _
      Iso.fun i ((Z , p) , f , q) = (Z , f) , p , q
      Iso.inv i ((Z , f) , p , q) = (Z , p) , f , q
      Iso.rightInv i _ = refl
      Iso.leftInv i _ = refl

    step2 : (Σ[ Zf ∈ Fib ] (∥ fst Zf ≡ Fin n ∥₁ × Q Zf)) ≃ Σ Fib Q
    step2 = Σ-cong-equiv-snd λ Zf →
      propBiimpl→Equiv (isProp× squash₁ (isPropQ Zf)) (isPropQ Zf)
        snd (λ q → sizeFromBins Zf q , q)

    step3 : Σ Fib Q ≃ (Σ[ B ∈ (Fin k → Type) ] ((i : Fin k) → ∥ B i ≃ Fin (ns i) ∥₁))
    step3 = Σ-cong-equiv-fst (fibrationEquiv (Fin k) ℓ-zero)

    step4 : (Σ[ B ∈ (Fin k → Type) ] ((i : Fin k) → ∥ B i ≃ Fin (ns i) ∥₁))
          ≃ (Σ[ B ∈ (Fin k → Type) ] ((i : Fin k) → ∥ B i ≡ Fin (ns i) ∥₁))
    step4 = Σ-cong-equiv-snd λ B → equivΠCod λ i → propTrunc≃ (invEquiv univalence)

    step5 : (Σ[ B ∈ (Fin k → Type) ] ((i : Fin k) → ∥ B i ≡ Fin (ns i) ∥₁))
          ≃ ((i : Fin k) → BAut (Fin (ns i)))
    step5 = invEquiv (isoToEquiv Σ-Π-Iso)

  binsEquiv : Bins ≃ ((i : Fin k) → BAut (Fin (ns i)))
  binsEquiv = compEquiv step1 (compEquiv step2 (compEquiv step3 (compEquiv step4 step5)))

  -- the forward map takes fibres
  binsEquiv-fwd : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) (q : _) (i : Fin k)
    → fst (equivFun binsEquiv (Z , f , q) i) ≡ fiber f i
  binsEquiv-fwd Z f q i = refl

  -- the backward map is B ↦ (Σ i , B i , fst)
  binsEquiv-bwd : (B : (i : Fin k) → BAut (Fin (ns i)))
    → fst (fst (invEq binsEquiv B)) ≡ (Σ[ i ∈ Fin k ] fst (B i))
  binsEquiv-bwd B = refl

-- empty bins are harmless: BAut (Fin 0) is contractible
isContrBAutFin0 : isContr (BAut (Fin 0))
isContrBAutFin0 =
  isOfHLevelRespectEquiv 0
    (Σ-cong-equiv-snd λ Z → compEquiv (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl)))
                                      (invEquiv (propTruncIdempotent≃ (isPropZ≡⊥ Z))))
    (isContrSingl ⊥)
  where
  isPropZ≡⊥ : (Z : Type) → isProp (Z ≡ ⊥)
  isPropZ≡⊥ Z = isOfHLevelRespectEquiv 1 (invEquiv univalence)
                  (λ e e' → equivEq (funExt λ z → ⊥.rec (equivFun e z)))

-- the case of two bins: Z with a 2-colouring whose colour classes have
-- sizes a and b is the same as a pair of an a-element and a b-element type
two : ℕ → ℕ → Fin 2 → ℕ
two a b (inl tt) = a
two a b (inr (inl tt)) = b

binsEquiv₂ : (a b : ℕ) → Bins (two a b) ≃ (BAut (Fin a) × BAut (Fin b))
binsEquiv₂ a b = compEquiv (binsEquiv (two a b)) (isoToEquiv i)
  where
  i : Iso ((j : Fin 2) → BAut (Fin (two a b j))) (BAut (Fin a) × BAut (Fin b))
  Iso.fun i f = f (inl tt) , f (inr (inl tt))
  Iso.inv i (x , y) (inl tt) = x
  Iso.inv i (x , y) (inr (inl tt)) = y
  Iso.rightInv i (x , y) = refl
  Iso.leftInv i f = funExt λ { (inl tt) → refl ; (inr (inl tt)) → refl }

-- unfolding Bins for two bins (n = a + (b + 0) = totalSum (two a b))
Bins₂-unfold : (a b : ℕ) → Bins (two a b)
  ≡ (Σ[ Z ∈ BAut (Fin (a + (b + 0))) ] Σ[ f ∈ (⟨ Z ⟩ → Fin 2) ]
       ((j : Fin 2) → ∥ fiber f j ≃ Fin (two a b j) ∥₁))
Bins₂-unfold a b = refl

