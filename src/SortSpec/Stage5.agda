{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 5 of the symmetry-invariant sort spec: Coxeter-length minimality of
the Stage 4 coset representatives.

  inv f = number of pairs u < v with f v < f u (inversion count; for a
  permutation this is its Coxeter length for adjacent transpositions --
  that standard fact is NOT proved here).

For the prefix-sum slices of a composition ns (Stage 4, Slices ns p) and a
slice-preserving permutation w (slc (w u) ≡ slc u, equivalently
w (sl i r) ≡ sl i (w_i r)):

  inv-comp     : IncOnSlices σ → inv (σ ∘ w) ≡ inv σ + inv w
  minimal      : IncOnSlices σ → inv σ ≤ inv (σ ∘ w)
  minimal≡     : IncOnSlices σ → (inv (σ ∘ w) ≡ inv σ) ≃ (w ≡ idEquiv)
  uniqueRep    : IncOnSlices σ → IncOnSlices (σ ∘ w) → w ≡ idEquiv
  right-coset versions for SlicesInOrder τ via inv f ≡ inv f⁻¹,
  applied to Stage 4's σ / τ (e-sort-relative) and to the stable
  representative (e-in-relative).

inv0→id (zero inversions ⇒ identity) goes through srt-unique on
(Fin m , ≤), never by evaluating sort.

-}
module SortSpec.Stage5 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Empty.Properties using (uninhabEquiv)
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sum.Properties using (⊎-equiv)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.FinSet.Base using (isFinSet; FinSet; card)
open import Cubical.Data.FinSet.Properties using (isFinSetFin; isDecProp→isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet×; isFinSet⊎)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv; cardReflection; card+)

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)

open import Cubical.Relation.Nullary

open import SortSpec.BAut

open import SortSpec.Stage1 using (LinOrd; stdOrd; _≤F_)
open import SortSpec.Stage4

----------------------------------------------------------------------------
-- helpers

private
  dec× : {A B : Type} → Dec A → Dec B → Dec (A × B)
  dec× (yes a) (yes b) = yes (a , b)
  dec× (yes a) (no ¬b) = no (λ ab → ¬b (snd ab))
  dec× (no ¬a) _ = no (λ ab → ¬a (fst ab))

  m+n≡0→m≡0 : (m n : ℕ) → m + n ≡ 0 → m ≡ 0
  m+n≡0→m≡0 zero n _ = refl
  m+n≡0→m≡0 (suc m) n q = ⊥.rec (snotz q)

-- a decidable proposition splits a type in two
decSplit : {A : Type} (P : A → Type) → ((a : A) → isProp (P a)) → ((a : A) → Dec (P a))
  → A ≃ ((Σ A P) ⊎.⊎ (Σ A (λ a → ¬ P a)))
decSplit {A} P isPropP decP = isoToEquiv i
  where
  g : (a : A) → Dec (P a) → (Σ A P) ⊎.⊎ (Σ A (λ a → ¬ P a))
  g a (yes x) = ⊎.inl (a , x)
  g a (no ¬x) = ⊎.inr (a , ¬x)
  inlC : (a : A) → P a → (Σ A P) ⊎.⊎ (Σ A (λ a → ¬ P a))
  inlC a x = ⊎.inl (a , x)
  inrC : (a : A) → ¬ P a → (Σ A P) ⊎.⊎ (Σ A (λ a → ¬ P a))
  inrC a x = ⊎.inr (a , x)
  back : (Σ A P) ⊎.⊎ (Σ A (λ a → ¬ P a)) → A
  back (⊎.inl y) = fst y
  back (⊎.inr y) = fst y
  secl : (a : A) (x : P a) (d : Dec (P a)) → g a d ≡ ⊎.inl (a , x)
  secl a x (yes x') = cong (inlC a) (isPropP a x' x)
  secl a x (no ¬x) = ⊥.rec (¬x x)
  secr : (a : A) (¬x : ¬ P a) (d : Dec (P a)) → g a d ≡ ⊎.inr (a , ¬x)
  secr a ¬x (yes x) = ⊥.rec (¬x x)
  secr a ¬x (no ¬x') = cong (inrC a) (isProp¬ _ ¬x' ¬x)
  retg : (a : A) (d : Dec (P a)) → back (g a d) ≡ a
  retg a (yes _) = refl
  retg a (no _) = refl
  i : Iso A ((Σ A P) ⊎.⊎ (Σ A (λ a → ¬ P a)))
  Iso.fun i a = g a (decP a)
  Iso.inv i = back
  Iso.rightInv i (⊎.inl (a , x)) = secl a x (decP a)
  Iso.rightInv i (⊎.inr (a , ¬x)) = secr a ¬x (decP a)
  Iso.leftInv i a = retg a (decP a)

----------------------------------------------------------------------------
-- inversions

module _ {n : ℕ} where

  InvP : (f : Fin n → Fin n) → Fin n × Fin n → Type
  InvP f (u , v) = (toℕ u < toℕ v) × (toℕ (f v) < toℕ (f u))

  isPropInvP : (f : Fin n → Fin n) (uv : Fin n × Fin n) → isProp (InvP f uv)
  isPropInvP f uv = isProp× isProp≤ isProp≤

  -- inversion pairs of f
  InvPair : (f : Fin n → Fin n) → Type
  InvPair f = Σ (Fin n × Fin n) (InvP f)

  opaque
   isFinSetInvPair : (f : Fin n → Fin n) → isFinSet (InvPair f)
   isFinSetInvPair f =
     isFinSetΣ (_ , isFinSet× (_ , isFinSetFin) (_ , isFinSetFin))
       (λ uv → _ , isDecProp→isFinSet (isPropInvP f uv)
                     (dec× (<Dec _ _) (<Dec _ _)))

   InvFS : (f : Fin n → Fin n) → FinSet ℓ-zero
   InvFS f = InvPair f , isFinSetInvPair f

   -- the inversion count (opaque: only the lemmas below are used)
   inv : (Fin n → Fin n) → ℕ
   inv f = card (InvFS f)

   inv-≃ : (f g : Fin n → Fin n) → InvPair f ≃ InvPair g → inv f ≡ inv g
   inv-≃ f g e = cardEquiv (InvFS f) (InvFS g) ∣ e ∣₁

   inv-⊎ : (f g h : Fin n → Fin n) → InvPair f ≃ (InvPair g ⊎.⊎ InvPair h) → inv f ≡ inv g + inv h
   inv-⊎ f g h e = cardEquiv (InvFS f) (_ , isFinSet⊎ (InvFS g) (InvFS h)) ∣ e ∣₁ ∙ card+ (InvFS g) (InvFS h)

   inv-⊎Fin : (f g : Fin n → Fin n) (m : ℕ) → InvPair f ≃ (InvPair g ⊎.⊎ Fin m) → inv f ≡ inv g + m
   inv-⊎Fin f g m e =
     cardEquiv (InvFS f) (_ , isFinSet⊎ (InvFS g) (Fin m , isFinSetFin)) ∣ e ∣₁
     ∙ card+ (InvFS g) (Fin m , isFinSetFin)

   inv≡0→empty : (f : Fin n → Fin n) → inv f ≡ 0 → ¬ InvPair f
   inv≡0→empty f q x = PT.rec ⊥.isProp⊥ (λ e → equivFun e x) (cardReflection {X = InvFS f} q)

   empty→inv≡0 : (f : Fin n → Fin n) → ¬ InvPair f → inv f ≡ 0
   empty→inv≡0 f h = cardEquiv (InvFS f) (Fin 0 , isFinSetFin) ∣ uninhabEquiv h (λ z → z) ∣₁

  inv-id : inv (idfun (Fin n)) ≡ 0
  inv-id = empty→inv≡0 _ λ x → irr (<-trans (fst (snd x)) (snd (snd x)))

  -- zero inversions ⇒ identity (via srt-unique on (Fin n , ≤))
  inv0→id : (w : Fin n ≃ Fin n) → inv (equivFun w) ≡ 0 → w ≡ idEquiv (Fin n)
  inv0→id w q = w≡srt ∙ sym id≡srt
    where
    W = equivFun w
    none = inv≡0→empty W q
    winj : (a b : Fin n) → W a ≡ W b → a ≡ b
    winj a b e = sym (retEq w a) ∙ cong (invEq w) e ∙ retEq w b
    mono : (a b : Fin n) → toℕ a ≤ toℕ b → toℕ (W a) ≤ toℕ (W b)
    mono a b le = <-asym' λ wlt →
      ⊎.rec (λ lt' → none ((a , b) , lt' , wlt))
            (λ e → irr (subst (λ z → toℕ (W z) < toℕ (W a)) (sym (toℕ-injective e)) wlt))
            (≤-split le)
    refl' : (a b : Fin n) → toℕ (W a) ≤ toℕ (W b) → toℕ a ≤ toℕ b
    refl' a b le = <-asym' λ blt →
      irr (subst (λ z → toℕ b < toℕ z)
                 (winj a b (toℕ-injective (≤-antisym le (mono b a (<-weaken blt))))) blt)
    w≡srt : w ≡ srt baseBAut stdOrd
    w≡srt = srt-unique baseBAut stdOrd w (λ a b → propBiimpl→Equiv isProp≤ isProp≤ (mono a b) (refl' a b))
    id≡srt : idEquiv (Fin n) ≡ srt baseBAut stdOrd
    id≡srt = srt-unique baseBAut stdOrd (idEquiv _) (λ _ _ → idEquiv _)

  -- inv f ≡ inv f⁻¹
  invInv : (e : Fin n ≃ Fin n) → inv (equivFun e) ≡ inv (invEq e)
  invInv e = inv-≃ _ _ (Σ-cong-equiv sw pw)
    where
    E = equivFun e
    sw : (Fin n × Fin n) ≃ (Fin n × Fin n)
    sw = isoToEquiv (iso (λ ab → E (snd ab) , E (fst ab)) (λ cd → invEq e (snd cd) , invEq e (fst cd))
                         (λ cd → ΣPathP (secEq e (fst cd) , secEq e (snd cd)))
                         (λ ab → ΣPathP (retEq e (fst ab) , retEq e (snd ab))))
    pw : (ab : Fin n × Fin n) → InvP E ab ≃ InvP (invEq e) (equivFun sw ab)
    pw (a , b) = propBiimpl→Equiv (isPropInvP E (a , b)) (isPropInvP (invEq e) (E b , E a))
      (λ x → snd x , subst2 (λ y z → toℕ y < toℕ z) (sym (retEq e a)) (sym (retEq e b)) (fst x))
      (λ x → subst2 (λ y z → toℕ y < toℕ z) (retEq e a) (retEq e b) (snd x) , fst x)

  inv-pointwise : (f g : Fin n → Fin n) → (∀ u → f u ≡ g u) → inv f ≡ inv g
  inv-pointwise f g h = cong inv (funExt h)

----------------------------------------------------------------------------
-- slice-preserving permutations and the length formula

module Coset {n k : ℕ} (ns : Fin k → ℕ) (p : totalSum ns ≡ n) where
  open Slices ns p

  -- which slice a position lies in, and its rank there
  slc : Fin n → Fin k
  slc u = fst (invEq sliceEquiv u)

  rk : (u : Fin n) → Fin (ns (slc u))
  rk u = snd (invEq sliceEquiv u)

  slc-sl : (i : Fin k) (r : Fin (ns i)) → slc (sl i r) ≡ i
  slc-sl i r = cong fst (retEq sliceEquiv (i , r))

  sl-at : (u : Fin n) (i : Fin k) (q : slc u ≡ i)
    → sl i (subst (λ j → Fin (ns j)) q (rk u)) ≡ u
  sl-at u i q = J (λ i q → sl i (subst (λ j → Fin (ns j)) q (rk u)) ≡ u)
                  (cong (sl (slc u)) (transportRefl (rk u)) ∙ secEq sliceEquiv u) q

  private
    toℕ-at : (u : Fin n) → toℕ u ≡ offset ns (slc u) + toℕ (rk u)
    toℕ-at u = cong toℕ (sym (secEq sliceEquiv u)) ∙ toℕ-sl (slc u) (rk u)

  -- slices are in order
  slc-mono : (u v : Fin n) → toℕ u < toℕ v → toℕ (slc u) ≤ toℕ (slc v)
  slc-mono u v uv = <-asym' λ svu → <-asym uv (<-weaken
    (<≤-trans (subst (_< offset ns (slc v) + ns (slc v)) (cong toℕ (secEq sliceEquiv v)) (sl-upper (slc v) (rk v)))
              (≤-trans (offset-step ns (slc v) (slc u) svu)
                       (subst (offset ns (slc u) ≤_) (cong toℕ (secEq sliceEquiv u)) (sl-lower (slc u) (rk u))))))

  -- W: the slice-preserving maps
  SlicePreserving : (Fin n → Fin n) → Type
  SlicePreserving w = (u : Fin n) → slc (w u) ≡ slc u

  -- the block form w (sl i r) ≡ sl i (w_i r) gives slice preservation ...
  fromBlocks : (w : Fin n → Fin n) (wi : (i : Fin k) → Fin (ns i) → Fin (ns i))
    → ((i : Fin k) (r : Fin (ns i)) → w (sl i r) ≡ sl i (wi i r)) → SlicePreserving w
  fromBlocks w wi hw u =
    subst (λ z → slc (w z) ≡ slc z) (secEq sliceEquiv u)
      (cong slc (hw _ _) ∙ slc-sl _ _ ∙ sym (slc-sl _ _))

  -- ... and conversely
  toBlocks : (w : Fin n → Fin n) → SlicePreserving w
    → Σ[ wi ∈ ((i : Fin k) → Fin (ns i) → Fin (ns i)) ]
        ((i : Fin k) (r : Fin (ns i)) → w (sl i r) ≡ sl i (wi i r))
  toBlocks w sp = wi , λ i r → sym (sl-at (w (sl i r)) i (q i r))
    where
    q : (i : Fin k) (r : Fin (ns i)) → slc (w (sl i r)) ≡ i
    q i r = sp (sl i r) ∙ slc-sl i r
    wi : (i : Fin k) → Fin (ns i) → Fin (ns i)
    wi i r = subst (λ j → Fin (ns j)) (q i r) (rk (w (sl i r)))

  -- IncOnSlices, read on positions
  incSame : (σ : Fin n → Fin n) → IncOnSlices σ
    → (u v : Fin n) → slc u ≡ slc v → toℕ u < toℕ v → toℕ (σ u) < toℕ (σ v)
  incSame σ inc u v q uv =
    subst2 (λ a c → toℕ (σ a) < toℕ (σ c)) (secEq sliceEquiv u) ev (inc (slc u) (rk u) rv lt')
    where
    rv : Fin (ns (slc u))
    rv = subst (λ j → Fin (ns j)) (sym q) (rk v)
    ev : sl (slc u) rv ≡ v
    ev = sl-at v (slc u) (sym q)
    tv : toℕ v ≡ offset ns (slc u) + toℕ rv
    tv = cong toℕ (sym ev) ∙ toℕ-sl (slc u) rv
    lt' : toℕ (rk u) < toℕ rv
    lt' = k+≤⁻ (offset ns (slc u))
            (subst2 _≤_ (cong suc (toℕ-at u) ∙ sym (+-suc _ _)) tv uv)

  module _ (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w)) where
    private
      W = equivFun w

    spInv : SlicePreserving (invEq w)
    spInv u = sym (sp (invEq w u)) ∙ cong slc (secEq w u)

    -- cross-slice pairs keep their order under w
    crossPres : (a b : Fin n) → ¬ slc a ≡ slc b → toℕ a < toℕ b → toℕ (W a) < toℕ (W b)
    crossPres a b nsame ab = ¬≤→< λ le →
      ⊎.rec (λ lt' → nsame (toℕ-injective (≤-antisym (slc-mono a b ab)
                       (subst2 (λ x y → toℕ x ≤ toℕ y) (sp b) (sp a) (slc-mono (W b) (W a) lt')))))
            (λ e → nsame (sym (sym (sp b) ∙ cong slc (toℕ-injective e) ∙ sp a)))
            (≤-split le)

  ----------------------------------------------------------------------------
  -- left cosets σ W

  module Left (σ : Fin n → Fin n) (inc : IncOnSlices σ)
              (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w)) where
    private
      W : Fin n → Fin n
      W = equivFun w
      σW : Fin n → Fin n
      σW u = σ (W u)

      Same : Fin n × Fin n → Type
      Same ab = slc (fst ab) ≡ slc (snd ab)

      split : InvPair σW ≃ ((Σ (InvPair σW) (λ x → Same (fst x))) ⊎.⊎ (Σ (InvPair σW) (λ x → ¬ Same (fst x))))
      split = decSplit (λ x → Same (fst x)) (λ _ → isSetFin _ _) (λ x → discreteFin _ _)

      notBoth : (x y : ℕ) → x < y → y < x → ⊥.⊥
      notBoth x y a c = irr (<-trans a c)

      wbwa : (a b : Fin n) → Same (a , b) → toℕ a < toℕ b → toℕ (σ (W b)) < toℕ (σ (W a)) → toℕ (W b) < toℕ (W a)
      wbwa a b s ab sw = ¬≤→< λ le →
        ⊎.rec (λ lt' → notBoth _ _ (incSame σ inc (W a) (W b) (sp a ∙ s ∙ sym (sp b)) lt') sw)
              (λ e → irr (subst (λ z → toℕ (σ (W b)) < toℕ (σ z)) (toℕ-injective e) sw))
              (≤-split le)

      sameOf : (a b : Fin n) → toℕ a < toℕ b → toℕ (W b) < toℕ (W a) → Same (a , b)
      sameOf a b ab wba = go (discreteFin (slc a) (slc b))
        where
        go : Dec (slc a ≡ slc b) → slc a ≡ slc b
        go (yes s) = s
        go (no ns') = ⊥.rec (notBoth _ _ (crossPres w sp a b ns' ab) wba)

      partW : Σ (InvPair σW) (λ x → Same (fst x)) ≃ InvPair W
      partW = isoToEquiv i
        where
        i : Iso (Σ (InvPair σW) (λ x → Same (fst x))) (InvPair W)
        Iso.fun i (((a , b) , ab , sw) , s) = (a , b) , ab , wbwa a b s ab sw
        Iso.inv i ((a , b) , ab , wba) =
          ((a , b) , ab , incSame σ inc (W b) (W a) (sp b ∙ sym (sameOf a b ab wba) ∙ sym (sp a)) wba) ,
          sameOf a b ab wba
        Iso.rightInv i x = Σ≡Prop (isPropInvP W) refl
        Iso.leftInv i x = Σ≡Prop (λ _ → isSetFin _ _) (Σ≡Prop (isPropInvP σW) refl)

      partσ : Σ (InvPair σW) (λ x → ¬ Same (fst x)) ≃ InvPair σ
      partσ = isoToEquiv i
        where
        bk : (c d : Fin n) → toℕ c < toℕ d → toℕ (σ d) < toℕ (σ c) → Σ (InvPair σW) (λ x → ¬ Same (fst x))
        bk c d cd sdc = ((a , b) , ab , sw) , nsame
          where
          a = invEq w c
          b = invEq w d
          sw : toℕ (σ (W b)) < toℕ (σ (W a))
          sw = subst2 (λ x y → toℕ (σ x) < toℕ (σ y)) (sym (secEq w d)) (sym (secEq w c)) sdc
          nsame : ¬ slc a ≡ slc b
          nsame s = notBoth _ _ (incSame σ inc c d (sym (spInv w sp c) ∙ s ∙ spInv w sp d) cd) sdc
          ab : toℕ a < toℕ b
          ab = ¬≤→< λ le →
            ⊎.rec (λ ba → notBoth _ _ cd
                     (subst2 (λ x y → toℕ x < toℕ y) (secEq w d) (secEq w c)
                       (crossPres w sp b a (λ q → nsame (sym q)) ba)))
                  (λ e → irr (subst (λ z → toℕ c < toℕ z)
                                (sym (secEq w d) ∙ cong W (toℕ-injective e) ∙ secEq w c) cd))
                  (≤-split le)
        i : Iso (Σ (InvPair σW) (λ x → ¬ Same (fst x))) (InvPair σ)
        Iso.fun i (((a , b) , ab , sw) , nsame) = (W a , W b) , crossPres w sp a b nsame ab , sw
        Iso.inv i ((c , d) , cd , sdc) = bk c d cd sdc
        Iso.rightInv i ((c , d) , _) = Σ≡Prop (isPropInvP σ) (ΣPathP (secEq w c , secEq w d))
        Iso.leftInv i (((a , b) , _) , _) =
          Σ≡Prop (λ _ → isProp¬ _) (Σ≡Prop (isPropInvP σW) (ΣPathP (retEq w a , retEq w b)))

      decomp : InvPair σW ≃ (InvPair W ⊎.⊎ InvPair σ)
      decomp = compEquiv split (⊎-equiv partW partσ)

    -- length formula: ℓ(σ w) = ℓ(σ) + ℓ(w)
    inv-comp : inv (λ u → σ (equivFun w u)) ≡ inv σ + inv (equivFun w)
    inv-comp = inv-⊎ σW W σ decomp ∙ +-comm (inv W) (inv σ)

    minimal : inv σ ≤ inv (λ u → σ (equivFun w u))
    minimal = subst (inv σ ≤_) (sym inv-comp) ≤SumLeft

    minimal≡ : (inv (λ u → σ (equivFun w u)) ≡ inv σ) ≃ (w ≡ idEquiv (Fin n))
    minimal≡ = propBiimpl→Equiv (isSetℕ _ _) (isOfHLevel≃ 2 isSetFin isSetFin _ _)
      (λ e → inv0→id w (inj-m+ (sym inv-comp ∙ e ∙ sym (+-zero _))))
      (λ q → inv-comp ∙ cong (inv σ +_) (cong (λ e → inv (equivFun e)) q ∙ inv-id) ∙ +-zero _)

  -- σ is the only IncOnSlices element of its coset σ W
  uniqueRep : (σ : Fin n → Fin n) → IncOnSlices σ
    → (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → IncOnSlices (λ u → σ (equivFun w u)) → w ≡ idEquiv (Fin n)
  uniqueRep σ inc w sp inc' = inv0→id w (m+n≡0→m≡0 _ _ (sym (inj-m+ chain)))
    where
    σW : Fin n → Fin n
    σW u = σ (equivFun w u)
    back : inv σ ≡ inv σW + inv (invEq w)
    back = inv-pointwise σ (λ u → σW (invEq w u)) (λ u → cong σ (sym (secEq w u)))
         ∙ Left.inv-comp σW inc' (invEquiv w) (spInv w sp)
    chain : inv σ + 0 ≡ inv σ + (inv (equivFun w) + inv (invEq w))
    chain = +-zero _ ∙ back ∙ cong (_+ inv (invEq w)) (Left.inv-comp σ inc w sp) ∙ sym (+-assoc (inv σ) (inv (equivFun w)) (inv (invEq w)))

  ----------------------------------------------------------------------------
  -- right cosets W τ, via inverses

  module Right (τ : Fin n ≃ Fin n) (ord : SlicesInOrder (equivFun τ))
               (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w)) where
    private
      ρ : Fin n ≃ Fin n
      ρ = compEquiv τ w
      incτ⁻ : IncOnSlices (invEq τ)
      incτ⁻ = inOrder→inc (invEq τ) (equivFun τ) (secEq τ) ord
      invρ : (u : Fin n) → invEq ρ u ≡ invEq τ (invEq w u)
      invρ u = sym (cong (invEq ρ) (cong (equivFun w) (secEq τ _) ∙ secEq w u)) ∙ retEq ρ _

    inv-comp : inv (λ u → equivFun w (equivFun τ u)) ≡ inv (equivFun τ) + inv (equivFun w)
    inv-comp = invInv ρ ∙ inv-pointwise (invEq ρ) (λ u → invEq τ (invEq w u)) invρ
             ∙ Left.inv-comp (invEq τ) incτ⁻ (invEquiv w) (spInv w sp)
             ∙ cong₂ _+_ (sym (invInv τ)) (sym (invInv w))

    minimal : inv (equivFun τ) ≤ inv (λ u → equivFun w (equivFun τ u))
    minimal = subst (inv (equivFun τ) ≤_) (sym inv-comp) ≤SumLeft

    minimal≡ : (inv (λ u → equivFun w (equivFun τ u)) ≡ inv (equivFun τ)) ≃ (w ≡ idEquiv (Fin n))
    minimal≡ = propBiimpl→Equiv (isSetℕ _ _) (isOfHLevel≃ 2 isSetFin isSetFin _ _)
      (λ e → inv0→id w (inj-m+ (sym inv-comp ∙ e ∙ sym (+-zero _))))
      (λ q → inv-comp ∙ cong (inv (equivFun τ) +_) (cong (λ e → inv (equivFun e)) q ∙ inv-id) ∙ +-zero _)

----------------------------------------------------------------------------
-- applications to Stage 4

-- e-sort-relative: σ = e-sort ∘ e-bin-sort⁻¹ and τ = e-bin-sort ∘ e-sort⁻¹
module BinSortMinimal {n k : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (b : ⟨ Z ⟩ → Fin k)
    (ns : Fin k → ℕ) (p : totalSum ns ≡ n) (h : (i : Fin k) → ∥ fiber b i ≃ Fin (ns i) ∥₁) where
  private
    module B = BinSort Z T b
    module P = B.Placement ns p h
  open Coset ns p
  open Slices ns p

  τ≃ : Fin n ≃ Fin n
  τ≃ = compEquiv (invEquiv B.e-sort) B.e-bin-sort

  σ-minimal : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → inv B.σ ≤ inv (λ u → B.σ (equivFun w u))
  σ-minimal w sp = Left.minimal B.σ P.σ-inc w sp

  σ-minimal≡ : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → (inv (λ u → B.σ (equivFun w u)) ≡ inv B.σ) ≃ (w ≡ idEquiv (Fin n))
  σ-minimal≡ w sp = Left.minimal≡ B.σ P.σ-inc w sp

  σ-unique : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → IncOnSlices (λ u → B.σ (equivFun w u)) → w ≡ idEquiv (Fin n)
  σ-unique w sp = uniqueRep B.σ P.σ-inc w sp

  τ-minimal : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → inv B.τ ≤ inv (λ u → equivFun w (B.τ u))
  τ-minimal w sp = Right.minimal τ≃ P.τ-inOrder w sp

  τ-minimal≡ : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → (inv (λ u → equivFun w (B.τ u)) ≡ inv B.τ) ≃ (w ≡ idEquiv (Fin n))
  τ-minimal≡ w sp = Right.minimal≡ τ≃ P.τ-inOrder w sp

-- e-in-relative: the stable representative e-in ∘ e-stable⁻¹
module StableMinimal {n k : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (b : ⟨ Z ⟩ → Fin k)
    (e-in : ⟨ Z ⟩ ≃ Fin n)
    (ns : Fin k → ℕ) (p : totalSum ns ≡ n) (h : (i : Fin k) → ∥ fiber b i ≃ Fin (ns i) ∥₁) where
  private
    module F = Framed Z T b e-in
  open Coset ns p
  open Slices ns p

  ρ : Fin n → Fin n
  ρ u = equivFun e-in (invEq F.e-stable u)

  stable-minimal : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → inv ρ ≤ inv (λ u → ρ (equivFun w u))
  stable-minimal w sp = Left.minimal ρ (F.stable-inc ns p h) w sp

  stable-minimal≡ : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → (inv (λ u → ρ (equivFun w u)) ≡ inv ρ) ≃ (w ≡ idEquiv (Fin n))
  stable-minimal≡ w sp = Left.minimal≡ ρ (F.stable-inc ns p h) w sp

  stable-unique : (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
    → IncOnSlices (λ u → ρ (equivFun w u)) → w ≡ idEquiv (Fin n)
  stable-unique w sp = uniqueRep ρ (F.stable-inc ns p h) w sp
