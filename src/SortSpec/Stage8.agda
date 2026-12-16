{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 8 of the symmetry-invariant sort spec: the Coxeter presentation is a
group isomorphism.

Composition order: evalW (g ∷ ws) = compEquiv (sE g) (evalW ws), whose
function is evalW ws ∘ s_g. So
  evalW-++ : evalW (ws₁ ++ ws₂) ≡ compEquiv (evalW ws₁) (evalW ws₂),
i.e. the function of the left word is applied first.

Pres n = Word n / _~_ carries the group structure
  [ws₁] · [ws₂] = [ws₁ ++ ws₂],  1 = [[]],  [ws]⁻¹ = [rev ws].
S_n = (Fin n ≃ Fin n) carries
  σ · τ = compEquiv σ τ,  1 = idEquiv,  σ⁻¹ = invEquiv σ.

  PresGroup, SymGroup   : the two groups (Group)
  presentationHom       : Stage 7's presentation is a group homomorphism
  presentationIso       : GroupIso (PresGroup n) (SymGroup n)

Optional: cosetsEffective : ([ π ] ≡ [ π' ]) ≃ R π π' for Stage 6 cosets.

-}
module SortSpec.Stage8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.List using (List; []; _∷_; _++_; rev; _∷ʳ_)
open import Cubical.Data.List.Properties using (rev-snoc; rev-++ ; rev-rev)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms using (GroupIso; IsGroupHom)

import Cubical.HITs.SetQuotients as SQ
open SQ using (_/_; [_]; eq/; squash/)
open SQ using (rec2; elimProp2)

open import SortSpec.Stage5 using (module Coset)
open import SortSpec.Stage6
open import SortSpec.Stage7

module _ {n : ℕ} where

  ++-assoc : (a b c : Word n) → (a ++ b) ++ c ≡ a ++ (b ++ c)
  ++-assoc [] b c = refl
  ++-assoc (x ∷ a) b c = cong (x ∷_) (++-assoc a b c)

  ++[] : (ws : Word n) → ws ++ [] ≡ ws
  ++[] [] = refl
  ++[] (g ∷ ws) = cong (g ∷_) (++[] ws)

  -- evaluation respects concatenation (left word applied first)
  evalW-++ : (ws₁ ws₂ : Word n) → evalW (ws₁ ++ ws₂) ≡ compEquiv (evalW ws₁) (evalW ws₂)
  evalW-++ [] ws₂ = equivEq (funExt λ x → refl)
  evalW-++ (g ∷ ws₁) ws₂ = cong (compEquiv (sE g)) (evalW-++ ws₁ ws₂)
                         ∙ equivEq (funExt λ x → refl)

  -- congruence on the right
  ~++R : {ws ws' : Word n} → ws ~ ws' → (p : Word n) → (ws ++ p) ~ (ws' ++ p)
  ~++R ~refl p = ~refl
  ~++R (~sym r) p = ~sym (~++R r p)
  ~++R (~trans r s) p = ~trans (~++R r p) (~++R s p)
  ~++R (~cons g r) p = ~cons g (~++R r p)
  ~++R (~sq g t) p = ~sq g (t ++ p)
  ~++R (~comm g h le t) p = ~comm g h le (t ++ p)
  ~++R (~braid g h e t) p = ~braid g h e (t ++ p)

  -- each word times its reverse is ~ []
  revR : (ws : Word n) → (ws ++ rev ws) ~ []
  revR [] = ~refl
  revR (g ∷ ws) =
      ~trans (~cons g (path→~ (sym (++-assoc ws (rev ws) (g ∷ [])))))
    (~trans (~cons g (~++R (revR ws) (g ∷ [])))
            (~sq g []))

  revL : (ws : Word n) → (rev ws ++ ws) ~ []
  revL ws = ~trans (path→~ (cong (rev ws ++_) (sym (rev-rev ws))))
            (revR (rev ws))

  -- inverse of a composite, pointwise
  inv-compEq : (e f : Fin n ≃ Fin n) → invEquiv (compEquiv e f) ≡ compEquiv (invEquiv f) (invEquiv e)
  inv-compEq e f = equivEq (funExt λ z →
      cong (invEq (compEquiv e f)) (sym (secEq f z) ∙ cong (equivFun f) (sym (secEq e (invEq f z))))
    ∙ retEq (compEquiv e f) (invEq e (invEq f z)))

  sE-inv : (g : Gen n) → invEquiv (sE g) ≡ sE g
  sE-inv g = equivEq (funExt λ x →
    cong (invEq (sE g)) (sym (sw² (fst g) x)) ∙ retEq (sE g) (sw (fst g) x))

  evalW-snoc : (ws : Word n) (g : Gen n) → evalW (ws ∷ʳ g) ≡ compEquiv (evalW ws) (sE g)
  evalW-snoc ws g = evalW-++ ws (g ∷ []) ∙ cong (compEquiv (evalW ws)) (equivEq (funExt λ x → refl))

  -- the reverse word evaluates to the inverse
  evalW-rev : (ws : Word n) → evalW (rev ws) ≡ invEquiv (evalW ws)
  evalW-rev [] = equivEq (funExt λ x → refl)
  evalW-rev (g ∷ ws) =
      evalW-++ (rev ws) (g ∷ [])
    ∙ cong (λ e → compEquiv e (evalW (g ∷ []))) (evalW-rev ws)
    ∙ cong (compEquiv (invEquiv (evalW ws))) (equivEq (funExt λ x → refl))
    ∙ cong (compEquiv (invEquiv (evalW ws))) (sym (sE-inv g))
    ∙ sym (inv-compEq (sE g) (evalW ws))

----------------------------------------------------------------------------
-- groups

module _ (n : ℕ) where

  isSetPres : isSet (Pres n)
  isSetPres = squash/

  isSetSym : isSet (Fin n ≃ Fin n)
  isSetSym = isOfHLevel≃ 2 isSetFin isSetFin

  _·P_ : Pres n → Pres n → Pres n
  _·P_ = rec2 squash/ (λ a b → [ a ++ b ])
           (λ a a' b r → eq/ _ _ (~++R r b))
           (λ a b b' r → eq/ _ _ (~++L a r))

  1P : Pres n
  1P = [ [] ]

  invP : Pres n → Pres n
  invP = SQ.rec squash/ (λ ws → [ rev ws ])
           λ a b r → eq/ _ _ (complete (rev a) (rev b)
             (evalW-rev a ∙ cong invEquiv (soundEq r) ∙ sym (evalW-rev b)))

  ·P-assoc : (x y z : Pres n) → (x ·P y) ·P z ≡ x ·P (y ·P z)
  ·P-assoc = elimProp2 (λ _ _ → isPropΠ λ _ → isSetPres _ _)
               λ a b → SQ.elimProp (λ _ → isSetPres _ _) λ c → cong [_] (++-assoc a b c)

  ·P-idr : (x : Pres n) → x ·P 1P ≡ x
  ·P-idr = SQ.elimProp (λ _ → isSetPres _ _) λ a → cong [_] (++[] a)

  ·P-idl : (x : Pres n) → 1P ·P x ≡ x
  ·P-idl = SQ.elimProp (λ _ → isSetPres _ _) λ a → refl

  ·P-invR : (x : Pres n) → x ·P invP x ≡ 1P
  ·P-invR = SQ.elimProp (λ _ → isSetPres _ _) λ a → eq/ _ _ (revR a)

  ·P-invL : (x : Pres n) → invP x ·P x ≡ 1P
  ·P-invL = SQ.elimProp (λ _ → isSetPres _ _) λ a → eq/ _ _ (revL a)

  PresGroup : Group ℓ-zero
  PresGroup = makeGroup 1P _·P_ invP isSetPres (λ x y z → sym (·P-assoc x y z)) ·P-idr ·P-idl ·P-invR ·P-invL

  _·S_ : (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → Fin n ≃ Fin n
  _·S_ = compEquiv

  invS : (Fin n ≃ Fin n) → Fin n ≃ Fin n
  invS = invEquiv

  ·S-assoc : (x y z : Fin n ≃ Fin n) → (x ·S y) ·S z ≡ x ·S (y ·S z)
  ·S-assoc x y z = equivEq (funExt λ a → refl)

  ·S-idr : (x : Fin n ≃ Fin n) → x ·S idEquiv (Fin n) ≡ x
  ·S-idr x = equivEq (funExt λ a → refl)

  ·S-idl : (x : Fin n ≃ Fin n) → idEquiv (Fin n) ·S x ≡ x
  ·S-idl x = equivEq (funExt λ a → refl)

  ·S-invR : (x : Fin n ≃ Fin n) → x ·S invS x ≡ idEquiv (Fin n)
  ·S-invR x = equivEq (funExt (retEq x))

  ·S-invL : (x : Fin n ≃ Fin n) → invS x ·S x ≡ idEquiv (Fin n)
  ·S-invL x = equivEq (funExt (secEq x))

  SymGroup : Group ℓ-zero
  SymGroup = makeGroup (idEquiv (Fin n)) _·S_ invS isSetSym (λ x y z → sym (·S-assoc x y z)) ·S-idr ·S-idl ·S-invR ·S-invL

  -- Stage 7's presentation, as an isomorphism
  presIso : Iso (Pres n) (Fin n ≃ Fin n)
  presIso = equivToIso (presentation n)

  presFun : Pres n → Fin n ≃ Fin n
  presFun = Iso.fun presIso

  presFun-[] : (ws : Word n) → presFun [ ws ] ≡ evalW ws
  presFun-[] ws = refl

  presentationHom : IsGroupHom (PresGroup .snd) presFun (SymGroup .snd)
  IsGroupHom.pres· presentationHom = elimProp2 (λ _ _ → isSetSym _ _) λ a b → evalW-++ a b
  IsGroupHom.pres1 presentationHom = refl
  IsGroupHom.presinv presentationHom =
    SQ.elimProp (λ _ → isSetSym _ _) λ a → evalW-rev a

  presentationIso : GroupIso PresGroup SymGroup
  presentationIso = presIso , presentationHom

----------------------------------------------------------------------------
-- quotient effectivity for Stage 6 cosets

module _ {n k : ℕ} (ns : Fin k → ℕ) (p : totalSum ns ≡ n) where
  open Grass ns p
  open Coset ns p

  R-refl : (π : Fin n ≃ Fin n) → R π π
  R-refl π u = cong slc (retEq π u)

  colourOf-inj : (π π' : Fin n ≃ Fin n) → colourOf π ≡ colourOf π' → R π π'
  colourOf-inj π π' e u = cong (λ f → f (equivFun π' u)) (cong fst e)
    ∙ cong slc (retEq π' u)

  cosetsEffective : (π π' : Fin n ≃ Fin n) → ([ π ] ≡ [ π' ]) ≃ R π π'
  cosetsEffective π π' = propBiimpl→Equiv (squash/ _ _) isPropR fwd bwd
    where
    isPropR : isProp (R π π')
    isPropR = isPropΠ λ _ → isSetFin _ _
    colRep : (ρ : Fin n ≃ Fin n) → fromRep (equivFun cosets≃reps [ ρ ]) ≡ colourOf ρ
    colRep ρ = cong colourOf (toRep-fst (colourOf ρ)) ∙ rt2 (fst (colourOf ρ)) (snd (colourOf ρ))
    fwd : [ π ] ≡ [ π' ] → R π π'
    fwd e = colourOf-inj π π'
      (sym (colRep π) ∙ cong (fromRep ∘ equivFun cosets≃reps) e ∙ colRep π')
    bwd : R π π' → [ π ] ≡ [ π' ]
    bwd r = eq/ π π' r
