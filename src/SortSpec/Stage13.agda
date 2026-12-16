{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 13 of the symmetry-invariant sort spec: the right-coset counterpart of
Stage 5's uniqueRep and Stage 6's cosets≃reps.

For a composition ns of n (Stage 4 slices) let W be the slice-preserving
permutations (∏ S_{n_i}). Stage 6 treats left cosets π W with the
IncOnSlices representatives. Here are the right cosets W π, whose minimal
representatives are the SlicesInOrder permutations (Stage 4's τ form).
Everything is derived from the left side by inverting, π ↦ π⁻¹.

(1) Uniqueness (Stage 5's Right gives minimal and minimal≡; this adds):
      uniqueRepR : SlicesInOrder τ → SlicesInOrder (w ∘ τ) → w ≡ idEquiv

(2) The right-coset quotient (module GrassR ns p):
      RepsR       = Σ τ , SlicesInOrder τ
      RR π π'     = SlicePreserving (π' ∘ π⁻¹)            -- π' ∈ W π
      CosetsR     = (Fin n ≃ Fin n) / RR                  -- SetQuotients HIT
      RR→Rinv     : RR π π' → R π⁻¹ π'⁻¹                  -- inversion swaps the sides
      repR-RR     : RR π (fst (repR π))
      cosetsR≃repsR : CosetsR ≃ RepsR                    -- every right coset has exactly one
                                                          -- SlicesInOrder element
      repsR≃reps        : RepsR ≃ Reps                    -- τ ↦ τ⁻¹
      cosetsR≃cosets    : CosetsR ≃ Cosets                -- W \ S_n ≃ S_n / W
      cosetsR≃colourings : CosetsR ≃ Colourings
      binsFiber≃cosetsR : fiber (fst : Bins ns → BAut (Fin n)) baseBAut ≃ CosetsR

-}
module SortSpec.Stage13 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin

import Cubical.HITs.SetQuotients as SQ
open SQ using (_/_; [_]; eq/; squash/)

open import SortSpec.BAut

open import SortSpec.Stage2 using (Bins)
open import SortSpec.Stage4
open import SortSpec.Stage5
open import SortSpec.Stage6

----------------------------------------------------------------------------
-- (1) uniqueness of the SlicesInOrder representative of W τ

module CosetR {n k : ℕ} (ns : Fin k → ℕ) (p : totalSum ns ≡ n) where
  open Slices ns p
  open Coset ns p

  uniqueRepR : (τ : Fin n ≃ Fin n) → SlicesInOrder (equivFun τ)
    → (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → SlicesInOrder (λ u → equivFun w (equivFun τ u)) → w ≡ idEquiv (Fin n)
  uniqueRepR τ ord w sp ord' = equivEq (funExt λ u →
      cong (equivFun w) (sym (cong (λ e → equivFun e u) q)) ∙ secEq w u)
    where
    incτ⁻ : IncOnSlices (invEq τ)
    incτ⁻ = inOrder→inc (invEq τ) (equivFun τ) (secEq τ) ord
    inc' : IncOnSlices (λ u → invEq τ (invEq w u))
    inc' = inOrder→inc (λ u → invEq τ (invEq w u)) (λ u → equivFun w (equivFun τ u))
             (λ s → cong (equivFun w) (secEq τ (invEq w s)) ∙ secEq w s) ord'
    q : invEquiv w ≡ idEquiv (Fin n)
    q = uniqueRep (invEq τ) incτ⁻ (invEquiv w) (spInv w sp) inc'

----------------------------------------------------------------------------
-- (2) right cosets W π

module GrassR {n k : ℕ} (ns : Fin k → ℕ) (p : totalSum ns ≡ n) where
  open Slices ns p
  open Coset ns p
  open Grass ns p
  open CosetR ns p public

  -- permutations whose slices appear in order (minimal right coset representatives)
  RepsR : Type
  RepsR = Σ[ τ ∈ Fin n ≃ Fin n ] SlicesInOrder (equivFun τ)

  isPropInOrder : (g : Fin n → Fin n) → isProp (SlicesInOrder g)
  isPropInOrder g = isPropΠ4 λ _ _ _ _ → isPropΠ4 λ _ _ _ _ → isProp≤

  isSetRepsR : isSet RepsR
  isSetRepsR = isSetΣ (isOfHLevel≃ 2 isSetFin isSetFin) (λ τ → isProp→isSet (isPropInOrder (equivFun τ)))

  private
    invinv : (e : Fin n ≃ Fin n) (u : Fin n) → invEq (invEquiv e) u ≡ equivFun e u
    invinv e u = cong (invEq (invEquiv e)) (sym (retEq e u)) ∙ retEq (invEquiv e) (equivFun e u)

  -- inversion between the two kinds of representative
  invertL : Reps → RepsR
  invertL (σ , inc) = invEquiv σ , inc→inOrder (equivFun σ) (invEq σ) (secEq σ) inc

  invertR : RepsR → Reps
  invertR (τ , ord) = invEquiv τ , inOrder→inc (invEq τ) (equivFun τ) (secEq τ) ord

  repsR≃reps : RepsR ≃ Reps
  repsR≃reps = isoToEquiv (iso invertR invertL secI retI)
    where
    secI : (r : Reps) → invertR (invertL r) ≡ r
    secI (σ , inc) = Σ≡Prop (λ σ' → isPropInc (equivFun σ')) (equivEq (funExt (invinv σ)))
    retI : (r : RepsR) → invertL (invertR r) ≡ r
    retI (τ , ord) = Σ≡Prop (λ τ' → isPropInOrder (equivFun τ')) (equivEq (funExt (invinv τ)))

  -- right cosets W π: π' ∈ W π iff π' ∘ π⁻¹ is slice-preserving
  RR : (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → Type
  RR π π' = SlicePreserving (λ u → equivFun π' (invEq π u))

  -- inversion takes right cosets to left cosets
  RR→Rinv : (π π' : Fin n ≃ Fin n) → RR π π' → R (invEquiv π) (invEquiv π')
  RR→Rinv π π' r u = cong slc (sym (retEq w x) ∙ cong (invEq w) back) ∙ spInv w r u
    where
    w : Fin n ≃ Fin n
    w = compEquiv (invEquiv π) π'
    x : Fin n
    x = invEq (invEquiv π) (invEq π' u)
    back : equivFun w x ≡ u
    back = cong (equivFun π') (secEq (invEquiv π) (invEq π' u)) ∙ secEq π' u

  -- the SlicesInOrder representative of W π: invert the representative of π⁻¹ W
  repR : (Fin n ≃ Fin n) → RepsR
  repR π = invertL (rep (invEquiv π))

  repR-RR : (π : Fin n ≃ Fin n) → RR π (fst (repR π))
  repR-RR π u = sym (h v) ∙ cong (λ z → slc (invEq (invEquiv π) z)) (secEq σ (invEq π u))
              ∙ cong slc (retEq (invEquiv π) u)
    where
    σ : Fin n ≃ Fin n
    σ = fst (rep (invEquiv π))
    h : R (invEquiv π) σ
    h = rep-R (invEquiv π)
    v : Fin n
    v = invEq σ (invEq π u)

  CosetsR : Type
  CosetsR = (Fin n ≃ Fin n) / RR

  cosetsR≃repsR : CosetsR ≃ RepsR
  cosetsR≃repsR = isoToEquiv (iso fwdQ bwdQ secQ retQ)
    where
    fwdQ : CosetsR → RepsR
    fwdQ = SQ.rec isSetRepsR repR
      (λ π π' r → cong invertL (cong toRep (colour-R (invEquiv π) (invEquiv π') (RR→Rinv π π' r))))
    bwdQ : RepsR → CosetsR
    bwdQ r = [ fst r ]
    secQ : (r : RepsR) → fwdQ (bwdQ r) ≡ r
    secQ (τ , ord) = cong invertL (rt1 (invEquiv τ) (snd (invertR (τ , ord))))
                   ∙ Σ≡Prop (λ τ' → isPropInOrder (equivFun τ')) (equivEq (funExt (invinv τ)))
    retQ : (c : CosetsR) → bwdQ (fwdQ c) ≡ c
    retQ = SQ.elimProp (λ _ → squash/ _ _) (λ π → sym (eq/ π (fst (repR π)) (repR-RR π)))

  -- W \ S_n ≃ S_n / W
  cosetsR≃cosets : CosetsR ≃ Cosets
  cosetsR≃cosets = compEquiv cosetsR≃repsR (compEquiv repsR≃reps (invEquiv cosets≃reps))

  cosetsR≃colourings : CosetsR ≃ Colourings
  cosetsR≃colourings = compEquiv cosetsR≃repsR (compEquiv repsR≃reps (invEquiv colourings≃reps))

-- the bin fibre over baseBAut is also the right coset space ∏ S_{n_i} \ S_n
binsFiber≃cosetsR : {k : ℕ} (ns : Fin k → ℕ)
  → fiber (λ (B : Bins ns) → fst B) baseBAut ≃ GrassR.CosetsR ns refl
binsFiber≃cosetsR ns = compEquiv (binsFiber≃cosets ns) (invEquiv (GrassR.cosetsR≃cosets ns refl))
