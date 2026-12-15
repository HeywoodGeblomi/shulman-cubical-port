{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 3 of the symmetry-invariant sort spec: all compositions at once.

An n-element type together with a k-colouring is the same as a choice of
composition ns of n into k parts (empty parts allowed) together with an
ns i-element type for every colour i:

  allBins n k :
    (Σ[ Z ∈ BAut (Fin n) ] (⟨ Z ⟩ → Fin k))
    ≃ (Σ[ c ∈ Compositions n k ] ((i : Fin k) → BAut (Fin (fst c i))))

  where Compositions n k = Σ[ ns ∈ (Fin k → ℕ) ] (totalSum ns ≡ n).

Route: the colour profile (fibre cardinalities + the fact that they sum to
n + the mere fibre equivalences) of a colouring is a contractible type
(fibres of a map between finite sets are finite; Fin is injective); add it,
regroup by composition, transport the total size along totalSum ns ≡ n,
and finish with Stage 2's binsEquiv for each fixed composition.
Fin is Cubical.Data.SumFin.

-}
module SortSpec.Stage3 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Structure

open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.SumFin.Properties using (SumFinΣ≃)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Data.FinSet.Properties using (isFinSetFin)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Data.FinSet.FiniteChoice using (choice≃Fin)

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)

open import SortSpec.BAut

open import SortSpec.Stage2 using (Bins; binsEquiv; fibreDecomp)

-- Fin (SumFin) is injective on mere equivalences
finInj : {a b : ℕ} → ∥ Fin a ≃ Fin b ∥₁ → a ≡ b
finInj {a} {b} = cardEquiv (Fin a , isFinSetFin) (Fin b , isFinSetFin)

-- bin data with an arbitrary total size m (Bins ns is BinsAt (totalSum ns) ns)
BinsAt : {k : ℕ} (m : ℕ) (ns : Fin k → ℕ) → Type₁
BinsAt {k} m ns = Σ[ Z ∈ BAut (Fin m) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ]
                    ((i : Fin k) → ∥ fiber f i ≃ Fin (ns i) ∥₁)

Bins≡BinsAt : {k : ℕ} (ns : Fin k → ℕ) → Bins ns ≡ BinsAt (totalSum ns) ns
Bins≡BinsAt ns = refl

module _ (n k : ℕ) where

  -- n-element types with a k-colouring
  Coloured : Type₁
  Coloured = Σ[ Z ∈ BAut (Fin n) ] (⟨ Z ⟩ → Fin k)

  -- weak compositions of n into k parts
  Compositions : Type
  Compositions = Σ[ ns ∈ (Fin k → ℕ) ] (totalSum ns ≡ n)

  -- the colour profile of a colouring
  Profile : {Z : Type} (f : Z → Fin k) → Type
  Profile f = Σ[ ns ∈ (Fin k → ℕ) ]
                (totalSum ns ≡ n) × ((i : Fin k) → ∥ fiber f i ≃ Fin (ns i) ∥₁)

  isPropProfile : {Z : Type} (f : Z → Fin k) → isProp (Profile f)
  isPropProfile f (ns , p , h) (ns' , p' , h') =
    Σ≡Prop (λ _ → isProp× (isSetℕ _ _) (isPropΠ λ _ → squash₁))
      (funExt λ i → finInj (PT.map2 (λ e e' → compEquiv (invEquiv e) e') (h i) (h' i)))

  -- fibre cardinalities of a colouring of an n-element type
  binSizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) → Fin k → ℕ
  binSizes (Z , z) f i =
    fst (isFinSetFiber (Z , n , PT.map pathToEquiv z) (Fin k , isFinSetFin) f i)

  profile : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) → Profile f
  profile (Z , z) f = ns , p , h
    where
    zn : ∥ Z ≃ Fin n ∥₁
    zn = PT.map pathToEquiv z
    fib : (i : Fin k) → isFinSet (fiber f i)
    fib = isFinSetFiber (Z , n , zn) (Fin k , isFinSetFin) f
    ns : Fin k → ℕ
    ns i = fst (fib i)
    h : (i : Fin k) → ∥ fiber f i ≃ Fin (ns i) ∥₁
    h i = snd (fib i)
    -- the fibre sizes add up to n
    p : totalSum ns ≡ n
    p = finInj (PT.map2
          (λ hs e → compEquiv (invEquiv (compEquiv (fibreDecomp f)
                      (compEquiv (Σ-cong-equiv-snd hs) (SumFinΣ≃ k ns)))) e)
          (equivFun (choice≃Fin _) h) zn)

  private
    step1 : Coloured ≃ (Σ[ Zf ∈ Coloured ] Profile (snd Zf))
    step1 = invEquiv (Σ-contractSnd λ Zf →
              inhProp→isContr (profile (fst Zf) (snd Zf)) (isPropProfile (snd Zf)))

    step2 : (Σ[ Zf ∈ Coloured ] Profile (snd Zf))
          ≃ (Σ[ c ∈ Compositions ] BinsAt n (fst c))
    step2 = isoToEquiv i
      where
      i : Iso _ _
      Iso.fun i ((Z , f) , ns , p , h) = (ns , p) , Z , f , h
      Iso.inv i ((ns , p) , Z , f , h) = (Z , f) , ns , p , h
      Iso.rightInv i _ = refl
      Iso.leftInv i _ = refl

    step3 : (Σ[ c ∈ Compositions ] BinsAt n (fst c))
          ≃ (Σ[ c ∈ Compositions ] Bins (fst c))
    step3 = Σ-cong-equiv-snd λ c → pathToEquiv (λ j → BinsAt (snd c (~ j)) (fst c))

    step4 : (Σ[ c ∈ Compositions ] Bins (fst c))
          ≃ (Σ[ c ∈ Compositions ] ((i : Fin k) → BAut (Fin (fst c i))))
    step4 = Σ-cong-equiv-snd λ c → binsEquiv (fst c)

  -- all compositions at once, via the Bins of Stage 2
  allBins' : Coloured ≃ (Σ[ c ∈ Compositions ] Bins (fst c))
  allBins' = compEquiv step1 (compEquiv step2 step3)

  -- main theorem
  allBins : Coloured ≃ (Σ[ c ∈ Compositions ] ((i : Fin k) → BAut (Fin (fst c i))))
  allBins = compEquiv allBins' step4

  -- the composition picked out by the forward map is the fibre cardinalities
  allBins-sizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k)
    → fst (fst (equivFun allBins (Z , f))) ≡ binSizes Z f
  allBins-sizes Z f = refl
