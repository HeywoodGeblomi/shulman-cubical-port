{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 11 of the symmetry-invariant sort spec: surjective colourings and
non-empty bins (ordered set partitions).

AllPos ns = every bin size is positive, (i : Fin k) → 0 < ns i.

(1) For a fixed composition (Stage 2's Bins ns), the colouring is surjective
    exactly when every bin is non-empty:
      surj≃allPos : (b : Bins ns) → isSurjection (colouring of b) ≃ AllPos ns
    and for positive ns, Bins ns with a surjectivity witness is still
    Π i BAut (Fin (ns i))                                  (surjBinsEquiv).

(2) Stage 3 restricted to surjective colourings:
      surjAllBins n k :
        (Σ[ Z ∈ BAut (Fin n) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ] isSurjection f)
        ≃ (Σ[ c ∈ PosCompositions n k ] ((i : Fin k) → BAut (Fin (fst c i))))
    with PosCompositions n k = compositions of n into k positive parts.
    These are the ordered set partitions of an n-element type into k blocks
    (Fubini-style counts).

(3) Positivity of a composition is decidable (decAllPos), hence so is
    surjectivity of any colouring of an n-element type (decSurj).

Route: a type F merely equivalent to Fin m is merely inhabited iff 0 < m
(inhab≃pos). Applied fibrewise to the mere fibre equivalences that Bins carries
(Stage 2) or that the colour profile carries (Stage 3, profile), surjectivity
turns into AllPos of the bin sizes; Σ-cong-equiv along allBins and a regrouping
finish (2).

-}
module SortSpec.Stage11 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Univalence using (pathToEquiv)

open import Cubical.Functions.Surjection using (isSurjection; isPropIsSurjection)

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin

open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Relation.Nullary.Properties using (EquivPresDec)

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)

open import SortSpec.BAut
open import SortSpec.Stage2 using (Bins; binsEquiv)
open import SortSpec.Stage3 using (Coloured; Compositions; allBins; allBins-sizes; binSizes; profile)

-- every bin is non-empty
AllPos : {k : ℕ} → (Fin k → ℕ) → Type
AllPos {k} ns = (i : Fin k) → 0 < ns i

isPropAllPos : {k : ℕ} (ns : Fin k → ℕ) → isProp (AllPos ns)
isPropAllPos ns = isPropΠ λ _ → isProp≤

-- Fin m is inhabited iff 0 < m
finPos : {m : ℕ} → Fin m → 0 < m
finPos {zero} ()
finPos {suc m} _ = suc-≤-suc zero-≤

posFin : {m : ℕ} → 0 < m → Fin m
posFin {zero} h = ⊥.rec (¬-<-zero h)
posFin {suc m} _ = inl tt

-- a type merely equivalent to Fin m is merely inhabited iff 0 < m
inhab≃pos : {F : Type} {m : ℕ} → ∥ F ≃ Fin m ∥₁ → ∥ F ∥₁ ≃ (0 < m)
inhab≃pos h = propBiimpl→Equiv squash₁ isProp≤
  (λ x → PT.rec2 isProp≤ (λ e y → finPos (equivFun e y)) h x)
  (λ p → PT.map (λ e → invEq e (posFin p)) h)

----------------------------------------------------------------------------
-- (1) a fixed composition

module _ {k : ℕ} (ns : Fin k → ℕ) where

  surj≃allPos : (b : Bins ns) → isSurjection (fst (snd b)) ≃ AllPos ns
  surj≃allPos (Z , f , q) = equivΠCod λ i → inhab≃pos (q i)

  surj→allPos : (b : Bins ns) → isSurjection (fst (snd b)) → AllPos ns
  surj→allPos b = equivFun (surj≃allPos b)

  allPos→surj : AllPos ns → (b : Bins ns) → isSurjection (fst (snd b))
  allPos→surj pos b = invEq (surj≃allPos b) pos

  -- with positive sizes, demanding surjectivity changes nothing
  surjBinsEquiv : AllPos ns
    → (Σ[ b ∈ Bins ns ] isSurjection (fst (snd b))) ≃ ((i : Fin k) → BAut (Fin (ns i)))
  surjBinsEquiv pos = compEquiv
    (Σ-contractSnd λ b → inhProp→isContr (allPos→surj pos b) isPropIsSurjection)
    (binsEquiv ns)

  -- with an empty bin there is no surjective colouring
  surjBinsEmpty : ¬ AllPos ns → ¬ (Σ[ b ∈ Bins ns ] isSurjection (fst (snd b)))
  surjBinsEmpty np (b , s) = np (surj→allPos b s)

----------------------------------------------------------------------------
-- (2) all positive compositions at once

module _ (n k : ℕ) where

  -- n-element types with a surjective k-colouring
  ColouredSurj : Type₁
  ColouredSurj = Σ[ Z ∈ BAut (Fin n) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ] isSurjection f

  -- compositions of n into k positive parts
  PosCompositions : Type
  PosCompositions = Σ[ ns ∈ (Fin k → ℕ) ] (totalSum ns ≡ n) × AllPos ns

  -- surjective iff the bin sizes read off by Stage 3 are all positive
  surj≃posSizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k)
    → isSurjection f ≃ AllPos (binSizes n k Z f)
  surj≃posSizes Z f = equivΠCod λ i → inhab≃pos (snd (snd (profile n k Z f)) i)

  private
    step1 : ColouredSurj ≃ (Σ[ x ∈ Coloured n k ] isSurjection (snd x))
    step1 = isoToEquiv i
      where
      i : Iso _ _
      Iso.fun i (Z , f , s) = (Z , f) , s
      Iso.inv i ((Z , f) , s) = Z , f , s
      Iso.rightInv i _ = refl
      Iso.leftInv i _ = refl

    step2 : (Σ[ x ∈ Coloured n k ] isSurjection (snd x))
          ≃ (Σ[ y ∈ (Σ[ c ∈ Compositions n k ] ((i : Fin k) → BAut (Fin (fst c i)))) ]
               AllPos (fst (fst y)))
    step2 = Σ-cong-equiv (allBins n k) λ x →
      compEquiv (surj≃posSizes (fst x) (snd x))
                (pathToEquiv (cong AllPos (sym (allBins-sizes n k (fst x) (snd x)))))

    step3 : (Σ[ y ∈ (Σ[ c ∈ Compositions n k ] ((i : Fin k) → BAut (Fin (fst c i)))) ]
               AllPos (fst (fst y)))
          ≃ (Σ[ c ∈ PosCompositions ] ((i : Fin k) → BAut (Fin (fst c i))))
    step3 = isoToEquiv i
      where
      i : Iso _ _
      Iso.fun i (((ns , p) , B) , pos) = (ns , p , pos) , B
      Iso.inv i ((ns , p , pos) , B) = ((ns , p) , B) , pos
      Iso.rightInv i _ = refl
      Iso.leftInv i _ = refl

  -- main theorem: ordered set partitions into k non-empty blocks
  surjAllBins : ColouredSurj ≃ (Σ[ c ∈ PosCompositions ] ((i : Fin k) → BAut (Fin (fst c i))))
  surjAllBins = compEquiv step1 (compEquiv step2 step3)

  -- the composition picked out is the fibre cardinalities
  surjAllBins-sizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) (s : isSurjection f)
    → fst (fst (equivFun surjAllBins (Z , f , s))) ≡ binSizes n k Z f
  surjAllBins-sizes Z f s = refl

----------------------------------------------------------------------------
-- (3) decidability

decAllPos : {k : ℕ} (ns : Fin k → ℕ) → Dec (AllPos ns)
decAllPos {zero} ns = yes λ ()
decAllPos {suc k} ns = go (<Dec 0 (ns (inl tt))) (decAllPos (λ i → ns (inr i)))
  where
  go : Dec (0 < ns (inl tt)) → Dec (AllPos (λ i → ns (inr i))) → Dec (AllPos ns)
  go (yes a) (yes b) = yes λ { (inl tt) → a ; (inr i) → b i }
  go (yes a) (no nb) = no λ h → nb (λ i → h (inr i))
  go (no na) _ = no λ h → na (h (inl tt))

decSurj : (n k : ℕ) (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) → Dec (isSurjection f)
decSurj n k Z f = EquivPresDec (invEquiv (surj≃posSizes n k Z f)) (decAllPos (binSizes n k Z f))
