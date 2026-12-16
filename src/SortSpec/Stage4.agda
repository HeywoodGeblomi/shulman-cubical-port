{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 4 of the symmetry-invariant sort spec: bin-sort, prefix-sum slices,
and minimal coset representatives (e_sort-relative vs e_in-relative).

Fix Z : BAut (Fin n) with a linear order T (Stage 1) and a bin map
b : ⟨ Z ⟩ → Fin k with composition ns, totalSum ns ≡ n (Stage 3).

 (1) offset ns i = Σ_{j<i} ns j. Slices.sliceEquiv : Σ i , Fin (ns i) ≃ Fin n
     with toℕ (sl i r) ≡ offset ns i + toℕ r; slices are injective,
     pairwise disjoint, jointly covering, and in order (offset-step).
 (2) e-bin-sort = srt Z (lexOrd T (toℕ ∘ b)), the Stage 1 sort for the
     lexicographic order (b x , x). It equals "sort each fibre by T and put
     it in slice i" (binSort-place).
 (3) square : (e-bin-sort ≡ e-sort) ≃ Monotone. Monotone implies
     Contiguous, and Contiguous does not imply Monotone (swap on Fin 2).
 (4) σ = e-sort ∘ e-bin-sort⁻¹ is increasing on every prefix-sum slice
     (σ-inc); τ = e-bin-sort ∘ e-sort⁻¹ = σ⁻¹ satisfies the right-coset
     form (τ-inOrder). Coxeter-length minimality is NOT proved here.
 (5) Framed: π = e-sort ∘ e-in⁻¹. The stable bin-sort (ties broken by the
     order pulled back from e-in) gives e-in ∘ e-stable⁻¹ increasing on
     slices. The T-tie bin-sort need not: tieFails (n = 2, k = 1).

srt is Stage 1's sort behind an opaque wrapper (srt≡sort), so that the
typechecker never unfolds sort; everything is proved through sort-pres /
sort-unique, never by evaluation.

Fin is Cubical.Data.SumFin. No surjectivity (ns i > 0) is assumed anywhere.

-}
module SortSpec.Stage4 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.SumFin.Properties using (SumFin⊎≃; SumFinΣ≃)

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)

open import Cubical.Relation.Nullary
open import Cubical.Relation.Binary.Order.Toset

open import SortSpec.BAut

open import SortSpec.Stage1 using (LinOrd; _≤F_; stdOrd; toℕ<n; sort; sort-pres; sort-unique)
open import SortSpec.Stage2 using (fibreDecomp)

----------------------------------------------------------------------------
-- Stage 1's sort behind an opaque wrapper

opaque
  srt : {n : ℕ} (Z : BAut (Fin n)) → LinOrd ⟨ Z ⟩ → ⟨ Z ⟩ ≃ Fin n
  srt = sort

  srt≡sort : {n : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) → srt Z T ≡ sort Z T
  srt≡sort Z T = refl

  srt-pres : {n : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (x y : ⟨ Z ⟩)
    → TosetStr._≤_ T x y ≃ (equivFun (srt Z T) x ≤F equivFun (srt Z T) y)
  srt-pres = sort-pres

  srt-unique : {n : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (e : ⟨ Z ⟩ ≃ Fin n)
    → ((x y : ⟨ Z ⟩) → TosetStr._≤_ T x y ≃ (equivFun e x ≤F equivFun e y))
    → e ≡ srt Z T
  srt-unique = sort-unique

----------------------------------------------------------------------------
-- small ℕ facts (stated here to be portable across library versions)

irr : {m : ℕ} → ¬ m < m
irr {zero} q = ¬-<-zero q
irr {suc m} q = irr (pred-≤-pred q)

k+≤ : (k : ℕ) {m n : ℕ} → m ≤ n → k + m ≤ k + n
k+≤ zero q = q
k+≤ (suc k) q = suc-≤-suc (k+≤ k q)

k+≤⁻ : (k : ℕ) {m n : ℕ} → k + m ≤ k + n → m ≤ n
k+≤⁻ zero q = q
k+≤⁻ (suc k) q = k+≤⁻ k (pred-≤-pred q)

k+< : (k : ℕ) {m n : ℕ} → m < n → k + m < k + n
k+< k {m} {n} q = subst (_≤ k + n) (+-suc k m) (k+≤ k q)

¬≤→<' : {m n : ℕ} → Trichotomy m n → ¬ n ≤ m → m < n
¬≤→<' (lt q) _ = q
¬≤→<' (eq q) h = ⊥.rec (h (subst (_≤ _) q ≤-refl))
¬≤→<' (gt q) h = ⊥.rec (h (<-weaken q))

¬≤→< : {m n : ℕ} → ¬ n ≤ m → m < n
¬≤→< {m} {n} = ¬≤→<' (m ≟ n)

----------------------------------------------------------------------------
-- (1) prefix-sum offsets and slices

offset : {k : ℕ} (ns : Fin k → ℕ) → Fin k → ℕ
offset {suc k} ns (inl tt) = 0
offset {suc k} ns (inr i) = ns (inl tt) + offset (λ j → ns (inr j)) i

-- slices come in order: slice i ends before slice j starts when i < j
offset-step : {k : ℕ} (ns : Fin k → ℕ) (i j : Fin k)
  → toℕ i < toℕ j → offset ns i + ns i ≤ offset ns j
offset-step {suc k} ns (inl tt) (inl tt) q = ⊥.rec (irr q)
offset-step {suc k} ns (inl tt) (inr j) q = ≤SumLeft
offset-step {suc k} ns (inr i) (inl tt) q = ⊥.rec (¬-<-zero q)
offset-step {suc k} ns (inr i) (inr j) q =
  subst (_≤ ns (inl tt) + offset ns' j) (+-assoc (ns (inl tt)) (offset ns' i) (ns' i))
    (k+≤ (ns (inl tt)) (offset-step ns' i j (pred-≤-pred q)))
  where
  ns' : Fin k → ℕ
  ns' j = ns (inr j)

private
  toℕ-⊎inl : (m n : ℕ) (x : Fin m) → toℕ (equivFun (SumFin⊎≃ m n) (⊎.inl x)) ≡ toℕ x
  toℕ-⊎inl (suc m) n (inl tt) = refl
  toℕ-⊎inl (suc m) n (inr x) = cong suc (toℕ-⊎inl m n x)

  toℕ-⊎inr : (m n : ℕ) (y : Fin n) → toℕ (equivFun (SumFin⊎≃ m n) (⊎.inr y)) ≡ m + toℕ y
  toℕ-⊎inr zero n y = refl
  toℕ-⊎inr (suc m) n y = cong suc (toℕ-⊎inr m n y)

toℕ-SumFinΣ : {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) (r : Fin (ns i))
  → toℕ (equivFun (SumFinΣ≃ k ns) (i , r)) ≡ offset ns i + toℕ r
toℕ-SumFinΣ {suc k} ns (inl tt) r = toℕ-⊎inl (ns (inl tt)) (totalSum (λ j → ns (inr j))) r
toℕ-SumFinΣ {suc k} ns (inr i) r =
  toℕ-⊎inr (ns (inl tt)) _ _
  ∙ cong (ns (inl tt) +_) (toℕ-SumFinΣ (λ j → ns (inr j)) i r)
  ∙ +-assoc (ns (inl tt)) _ _

toℕ-transport : {a b : ℕ} (p : a ≡ b) (x : Fin a) → toℕ (transport (cong Fin p) x) ≡ toℕ x
toℕ-transport {a} p x = J (λ b p → toℕ (transport (cong Fin p) x) ≡ toℕ x) (cong toℕ (transportRefl x)) p

module Slices {n k : ℕ} (ns : Fin k → ℕ) (p : totalSum ns ≡ n) where

  sliceEquiv : (Σ[ i ∈ Fin k ] Fin (ns i)) ≃ Fin n
  sliceEquiv = compEquiv (SumFinΣ≃ k ns) (pathToEquiv (cong Fin p))

  -- the slice embedding Fin (ns i) → Fin n, r ↦ offset i + r
  sl : (i : Fin k) → Fin (ns i) → Fin n
  sl i r = equivFun sliceEquiv (i , r)

  toℕ-sl : (i : Fin k) (r : Fin (ns i)) → toℕ (sl i r) ≡ offset ns i + toℕ r
  toℕ-sl i r = toℕ-transport p _ ∙ toℕ-SumFinΣ ns i r

  sl-lower : (i : Fin k) (r : Fin (ns i)) → offset ns i ≤ toℕ (sl i r)
  sl-lower i r = subst (offset ns i ≤_) (sym (toℕ-sl i r)) ≤SumLeft

  sl-upper : (i : Fin k) (r : Fin (ns i)) → toℕ (sl i r) < offset ns i + ns i
  sl-upper i r = subst (_< offset ns i + ns i) (sym (toℕ-sl i r)) (k+< (offset ns i) (toℕ<n r))

  sl-inj : (i : Fin k) (r r' : Fin (ns i)) → sl i r ≡ sl i r' → r ≡ r'
  sl-inj i r r' q = toℕ-injective (inj-m+ (sym (toℕ-sl i r) ∙ cong toℕ q ∙ toℕ-sl i r'))

  sl-disjoint : (i j : Fin k) (r : Fin (ns i)) (r' : Fin (ns j)) → sl i r ≡ sl j r' → i ≡ j
  sl-disjoint i j r r' q =
    cong fst (sym (retEq sliceEquiv (i , r)) ∙ cong (invEq sliceEquiv) q ∙ retEq sliceEquiv (j , r'))

  sl-cover : (u : Fin n) → Σ[ i ∈ Fin k ] Σ[ r ∈ Fin (ns i) ] sl i r ≡ u
  sl-cover u = fst (invEq sliceEquiv u) , snd (invEq sliceEquiv u) , secEq sliceEquiv u

  -- left-coset form: f is increasing on each slice
  IncOnSlices : (Fin n → Fin n) → Type
  IncOnSlices f = (i : Fin k) (r r' : Fin (ns i))
    → toℕ r < toℕ r' → toℕ (f (sl i r)) < toℕ (f (sl i r'))

  -- right-coset form: g visits each slice in increasing order
  SlicesInOrder : (Fin n → Fin n) → Type
  SlicesInOrder g = (u v : Fin n) (i : Fin k) (r r' : Fin (ns i))
    → g u ≡ sl i r → g v ≡ sl i r' → toℕ u < toℕ v → toℕ r < toℕ r'

  inc→inOrder : (f g : Fin n → Fin n) → (∀ u → f (g u) ≡ u)
    → IncOnSlices f → SlicesInOrder g
  inc→inOrder f g fg inc u v i r r' gu gv uv = ¬≤→< λ le →
    ⊎.rec (λ lt' → <-asym (inc i r' r lt') (<-weaken uv'))
          (λ e → irr (subst (λ w → toℕ (f (sl i r)) < toℕ (f (sl i w))) (toℕ-injective e) uv'))
          (≤-split le)
    where
    uv' : toℕ (f (sl i r)) < toℕ (f (sl i r'))
    uv' = subst2 (λ a c → toℕ a < toℕ c) (sym (fg u) ∙ cong f gu) (sym (fg v) ∙ cong f gv) uv

  inOrder→inc : (f g : Fin n → Fin n) → (∀ s → g (f s) ≡ s)
    → SlicesInOrder g → IncOnSlices f
  inOrder→inc f g gf ord i r r' rr' = ¬≤→< λ le →
    ⊎.rec (λ lt' → <-asym (ord v u i r' r (gf _) (gf _) lt') (<-weaken rr'))
          (λ e → irr (subst (λ w → toℕ r < toℕ w)
                       (sl-inj i r' r (sym (gf _) ∙ cong g (toℕ-injective e) ∙ gf _)) rr'))
          (≤-split le)
    where
    u v : Fin n
    u = f (sl i r)
    v = f (sl i r')

----------------------------------------------------------------------------
-- the lexicographic order (key x , x)

module Lex {A : Type} (T : LinOrd A) (c : A → ℕ) where
  open TosetStr T renaming (_≤_ to _⊑_)

  _⊑L_ : A → A → Type
  x ⊑L y = (c x < c y) ⊎.⊎ ((c x ≡ c y) × (x ⊑ y))

  isPropL : (x y : A) → isProp (x ⊑L y)
  isPropL x y = isProp⊎ isProp≤ (isProp× (isSetℕ _ _) (is-prop-valued x y))
                  (λ a el → irr (subst (_< c y) (fst el) a))

  private
    transL : (x y z : A) → x ⊑L y → y ⊑L z → x ⊑L z
    transL x y z (⊎.inl a) (⊎.inl b) = ⊎.inl (<-trans a b)
    transL x y z (⊎.inl a) (⊎.inr (e , _)) = ⊎.inl (subst (c x <_) e a)
    transL x y z (⊎.inr (e , _)) (⊎.inl b) = ⊎.inl (subst (_< c z) (sym e) b)
    transL x y z (⊎.inr (e , l)) (⊎.inr (e' , l')) = ⊎.inr (e ∙ e' , is-trans x y z l l')

    antisymL : (x y : A) → x ⊑L y → y ⊑L x → x ≡ y
    antisymL x y (⊎.inl a) (⊎.inl b) = ⊥.rec (irr (<-trans a b))
    antisymL x y (⊎.inl a) (⊎.inr (e , _)) = ⊥.rec (irr (subst (c x <_) e a))
    antisymL x y (⊎.inr (e , _)) (⊎.inl b) = ⊥.rec (irr (subst (c y <_) e b))
    antisymL x y (⊎.inr (_ , l)) (⊎.inr (_ , l')) = is-antisym x y l l'

    totCase : (x y : A) → Trichotomy (c x) (c y) → ∥ (x ⊑L y) ⊎.⊎ (y ⊑L x) ∥₁
    totCase x y (lt q) = ∣ ⊎.inl (⊎.inl q) ∣₁
    totCase x y (eq q) = PT.map (⊎.map (λ l → ⊎.inr (q , l)) (λ l → ⊎.inr (sym q , l))) (is-total x y)
    totCase x y (gt q) = ∣ ⊎.inr (⊎.inl q) ∣₁

  lexOrd : LinOrd A
  lexOrd = tosetstr _⊑L_
    (istoset is-set isPropL (λ x → ⊎.inr (refl , is-refl x)) transL antisymL
             (λ x y → totCase x y (c x ≟ c y)))

----------------------------------------------------------------------------
-- (2)-(4) bin-sort relative to the global sort

module BinSort {n k : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (b : ⟨ Z ⟩ → Fin k) where
  open TosetStr T renaming (_≤_ to _⊑_)

  key : ⟨ Z ⟩ → ℕ
  key x = toℕ (b x)

  open Lex T key public

  -- (2) bin-sort: Stage 1 sort for the lexicographic order (b x , x)
  e-sort e-bin-sort : ⟨ Z ⟩ ≃ Fin n
  e-sort = srt Z T
  e-bin-sort = srt Z lexOrd

  -- (3) commuting square iff b is monotone
  Monotone : Type
  Monotone = (x y : ⟨ Z ⟩) → x ⊑ y → b x ≤F b y

  isPropMonotone : isProp Monotone
  isPropMonotone = isPropΠ3 λ _ _ _ → isProp≤

  Contiguous : Type
  Contiguous = (x y z : ⟨ Z ⟩) → x ⊑ y → y ⊑ z → b x ≡ b z → b y ≡ b x

  mono→contig : Monotone → Contiguous
  mono→contig mono x y z l1 l2 e =
    toℕ-injective (≤-antisym (subst (key y ≤_) (cong toℕ (sym e)) (mono y z l2)) (mono x y l1))

  private
    module _ (mono : Monotone) where
      lexIffT : (x y : ⟨ Z ⟩) → (x ⊑L y) ≃ (x ⊑ y)
      lexIffT x y = propBiimpl→Equiv (isPropL x y) (is-prop-valued x y) f g
        where
        f : x ⊑L y → x ⊑ y
        f (⊎.inl q) = PT.rec (is-prop-valued x y)
                        (⊎.rec (λ l → l) (λ l → ⊥.rec (<-asym q (mono y x l)))) (is-total x y)
        f (⊎.inr (_ , l)) = l
        g : x ⊑ y → x ⊑L y
        g l = ⊎.rec ⊎.inl (λ e → ⊎.inr (e , l)) (≤-split (mono x y l))

    mono→sq : Monotone → e-bin-sort ≡ e-sort
    mono→sq mono = sym (srt-unique Z lexOrd e-sort
                         (λ x y → compEquiv (lexIffT mono x y) (srt-pres Z T x y)))

    sq→mono : e-bin-sort ≡ e-sort → Monotone
    sq→mono q x y l =
      ⊎.rec <-weaken (λ el → subst (key x ≤_) (fst el) ≤-refl)
        (invEq (srt-pres Z lexOrd x y)
          (subst (λ e → equivFun e x ≤F equivFun e y) (sym q) (equivFun (srt-pres Z T x y) l)))

  square : (e-bin-sort ≡ e-sort) ≃ Monotone
  square = propBiimpl→Equiv (isOfHLevel≃ 2 is-set isSetFin _ _) isPropMonotone sq→mono mono→sq

  -- the coset permutations (relative to e-sort)
  σ τ : Fin n → Fin n
  σ u = equivFun e-sort (invEq e-bin-sort u)
  τ u = equivFun e-bin-sort (invEq e-sort u)

  στ : (u : Fin n) → σ (τ u) ≡ u
  στ u = cong (equivFun e-sort) (retEq e-bin-sort _) ∙ secEq e-sort u

  -- (2) placement and (4) coset representative, for a composition of b
  module Placement (ns : Fin k → ℕ) (p : totalSum ns ≡ n)
                   (h : (i : Fin k) → ∥ fiber b i ≃ Fin (ns i) ∥₁) where
    open Slices ns p

    Bin : (i : Fin k) → BAut (Fin (ns i))
    Bin i = fiber b i , PT.map ua (h i)

    binT : (i : Fin k) → LinOrd (fiber b i)
    binT i = tosetstr (λ u v → fst u ⊑ fst v)
      (istoset (isSetΣ is-set (λ _ → isProp→isSet (isSetFin _ _)))
               (λ u v → is-prop-valued _ _) (λ u → is-refl _) (λ u v w → is-trans _ _ _)
               (λ u v l l' → Σ≡Prop (λ _ → isSetFin _ _) (is-antisym _ _ l l'))
               (λ u v → is-total _ _))

    -- rank inside bin i: Stage 1 sort of the fibre
    rank : (i : Fin k) → fiber b i ≃ Fin (ns i)
    rank i = srt (Bin i) (binT i)

    rank-pres : (i : Fin k) (u v : fiber b i)
      → (fst u ⊑ fst v) ≃ (equivFun (rank i) u ≤F equivFun (rank i) v)
    rank-pres i = srt-pres (Bin i) (binT i)

    S : Σ[ i ∈ Fin k ] fiber b i → Fin n
    S (i , w) = sl i (equivFun (rank i) w)

    -- sort each fibre, place it in slice i
    place : ⟨ Z ⟩ ≃ Fin n
    place = compEquiv (fibreDecomp b) (compEquiv (Σ-cong-equiv-snd rank) sliceEquiv)

    place-S : (x : ⟨ Z ⟩) → equivFun place x ≡ S (b x , x , refl)
    place-S x = refl

    private
      G : Σ[ i ∈ Fin k ] fiber b i → ℕ
      G (i , w) = offset ns i + toℕ (equivFun (rank i) w)

      toℕ-S : (s : Σ[ i ∈ Fin k ] fiber b i) → toℕ (S s) ≡ G s
      toℕ-S (i , w) = toℕ-sl i _

      pt : ⟨ Z ⟩ → Σ[ i ∈ Fin k ] fiber b i
      pt x = b x , x , refl

      toℕ-place : (x : ⟨ Z ⟩) → toℕ (equivFun place x) ≡ G (pt x)
      toℕ-place x = cong toℕ (place-S x) ∙ toℕ-S (pt x)

      move : (y : ⟨ Z ⟩) (i : Fin k) (q : b y ≡ i) → pt y ≡ (i , y , q)
      move y i q j = q j , y , λ t → q (j ∧ t)

      fwd : (x y : ⟨ Z ⟩) → x ⊑L y → G (pt x) ≤ G (pt y)
      fwd x y (⊎.inl q) =
        ≤-trans (<-weaken (k+< (offset ns (b x)) (toℕ<n (equivFun (rank (b x)) (x , refl)))))
                (≤-trans (offset-step ns (b x) (b y) q) ≤SumLeft)
      fwd x y (⊎.inr (e , l)) =
        subst (G (pt x) ≤_) (sym (cong G (move y (b x) q)))
          (k+≤ (offset ns (b x)) (equivFun (rank-pres (b x) (x , refl) (y , q)) l))
        where
        q : b y ≡ b x
        q = toℕ-injective (sym e)

      bwd' : (x y : ⟨ Z ⟩) → Trichotomy (key x) (key y) → G (pt x) ≤ G (pt y) → x ⊑L y
      bwd' x y (lt q) le = ⊎.inl q
      bwd' x y (eq e) le =
        ⊎.inr (e , invEq (rank-pres (b x) (x , refl) (y , q))
                     (k+≤⁻ (offset ns (b x)) (subst (G (pt x) ≤_) (cong G (move y (b x) q)) le)))
        where
        q : b y ≡ b x
        q = toℕ-injective (sym e)
      bwd' x y (gt g) le = ⊥.rec (<-asym
        (<≤-trans (k+< (offset ns (b y)) (toℕ<n (equivFun (rank (b y)) (y , refl))))
                  (≤-trans (offset-step ns (b y) (b x) g) ≤SumLeft)) le)

    place-pres : (x y : ⟨ Z ⟩) → (x ⊑L y) ≃ (equivFun place x ≤F equivFun place y)
    place-pres x y = propBiimpl→Equiv (isPropL x y) isProp≤
      (λ l → subst2 _≤_ (sym (toℕ-place x)) (sym (toℕ-place y)) (fwd x y l))
      (λ le → bwd' x y (key x ≟ key y) (subst2 _≤_ (toℕ-place x) (toℕ-place y) le))

    place≡binSort : place ≡ e-bin-sort
    place≡binSort = srt-unique Z lexOrd place place-pres

    -- (2) bin-sort = sort each fibre by ⊑ and place it in slice (b x)
    binSort-place : (x : ⟨ Z ⟩) → equivFun e-bin-sort x ≡ sl (b x) (equivFun (rank (b x)) (x , refl))
    binSort-place x = cong (λ e → equivFun e x) (sym place≡binSort) ∙ place-S x

    binSort-offset : (x : ⟨ Z ⟩)
      → toℕ (equivFun e-bin-sort x) ≡ offset ns (b x) + toℕ (equivFun (rank (b x)) (x , refl))
    binSort-offset x = cong toℕ (binSort-place x) ∙ toℕ-sl (b x) _

    binSort-inSlice : (x : ⟨ Z ⟩)
      → (offset ns (b x) ≤ toℕ (equivFun e-bin-sort x))
      × (toℕ (equivFun e-bin-sort x) < offset ns (b x) + ns (b x))
    binSort-inSlice x =
      subst (offset ns (b x) ≤_) (cong toℕ (sym (binSort-place x))) (sl-lower (b x) _) ,
      subst (_< offset ns (b x) + ns (b x)) (cong toℕ (sym (binSort-place x))) (sl-upper (b x) _)

    private
      pre : (i : Fin k) (r : Fin (ns i)) → invEq e-bin-sort (sl i r) ≡ fst (invEq (rank i) r)
      pre i r = cong (invEq e-bin-sort) q ∙ retEq e-bin-sort (fst w)
        where
        w : fiber b i
        w = invEq (rank i) r
        q : sl i r ≡ equivFun e-bin-sort (fst w)
        q = sym (cong (sl i) (secEq (rank i) r))
          ∙ sym (binSort-place (fst w) ∙ cong S (move (fst w) i (snd w)))

    -- (4) σ = e-sort ∘ e-bin-sort⁻¹ is increasing on every slice (left coset S_n / ∏ S_{n_i})
    σ-inc : IncOnSlices σ
    σ-inc i r r' rr' =
      subst2 (λ a c → toℕ (equivFun e-sort a) < toℕ (equivFun e-sort c)) (sym (pre i r)) (sym (pre i r'))
        (¬≤→< λ le → <-asym rr'
          (subst2 (λ a c → toℕ a ≤ toℕ c) (secEq (rank i) r') (secEq (rank i) r)
            (equivFun (rank-pres i w' w) (invEq (srt-pres Z T (fst w') (fst w)) le))))
      where
      w w' : fiber b i
      w = invEq (rank i) r
      w' = invEq (rank i) r'

    -- (4) τ = e-bin-sort ∘ e-sort⁻¹ = σ⁻¹ visits each slice in order (right coset ∏ S_{n_i} \ S_n)
    τ-inOrder : SlicesInOrder τ
    τ-inOrder = inc→inOrder σ τ στ σ-inc

----------------------------------------------------------------------------
-- (3) counterexample: contiguous bins that are indexed out of order

swap2 : Fin 2 → Fin 2
swap2 (inl tt) = inr (inl tt)
swap2 (inr (inl tt)) = inl tt

swap2² : (x : Fin 2) → swap2 (swap2 x) ≡ x
swap2² (inl tt) = refl
swap2² (inr (inl tt)) = refl

swap2≃ : Fin 2 ≃ Fin 2
swap2≃ = isoToEquiv (iso swap2 swap2 swap2² swap2²)

module SwapBins = BinSort {n = 2} {k = 2} baseBAut stdOrd swap2

swap-contiguous : SwapBins.Contiguous
swap-contiguous x y z l1 l2 e = cong swap2 yx
  where
  xz : x ≡ z
  xz = sym (swap2² x) ∙ cong swap2 e ∙ swap2² z
  yx : y ≡ x
  yx = toℕ-injective (≤-antisym (subst (λ w → toℕ y ≤ toℕ w) (sym xz) l2) l1)

swap-notMonotone : ¬ SwapBins.Monotone
swap-notMonotone mono = ¬-<-zero (mono (inl tt) (inr (inl tt)) zero-≤)

swap-noSquare : ¬ (SwapBins.e-bin-sort ≡ SwapBins.e-sort)
swap-noSquare q = swap-notMonotone (equivFun SwapBins.square q)

----------------------------------------------------------------------------
-- (5) framed permutation and the e-in-relative coset representative

module Framed {n k : ℕ} (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (b : ⟨ Z ⟩ → Fin k)
              (e-in : ⟨ Z ⟩ ≃ Fin n) where

  -- the framed permutation
  π : Fin n → Fin n
  π u = equivFun (srt Z T) (invEq e-in u)

  -- the order pulled back from the input framing
  inOrd : LinOrd ⟨ Z ⟩
  inOrd = tosetstr (λ x y → equivFun e-in x ≤F equivFun e-in y)
    (istoset (TosetStr.is-set T) (λ _ _ → isProp≤) (λ _ → ≤-refl) (λ _ _ _ → ≤-trans)
      (λ x y a c → sym (retEq e-in x) ∙ cong (invEq e-in) (toℕ-injective (≤-antisym a c)) ∙ retEq e-in y)
      (λ x y → ∣ ⊎.map (idfun _) <-weaken
                   (splitℕ-≤ (toℕ (equivFun e-in x)) (toℕ (equivFun e-in y))) ∣₁))

  sort-inOrd : srt Z inOrd ≡ e-in
  sort-inOrd = sym (srt-unique Z inOrd e-in (λ x y → idEquiv _))

  module Stable = BinSort Z inOrd b
  module Tie = BinSort Z T b

  -- stable bin-sort: Stage 1 sort for the lexicographic order (b x , e-in x)
  e-stable : ⟨ Z ⟩ ≃ Fin n
  e-stable = Stable.e-bin-sort

  module _ (ns : Fin k → ℕ) (p : totalSum ns ≡ n)
           (h : (i : Fin k) → ∥ fiber b i ≃ Fin (ns i) ∥₁) where
    open Slices ns p
    private
      module P = Stable.Placement ns p h

    -- e-in ∘ e-stable⁻¹ is increasing on every slice
    stable-inc : IncOnSlices (λ u → equivFun e-in (invEq e-stable u))
    stable-inc = subst (λ e → IncOnSlices (λ u → equivFun e (invEq e-stable u))) sort-inOrd P.σ-inc

    -- e-stable ∘ e-in⁻¹ visits each slice in order
    stable-inOrder : SlicesInOrder (λ u → equivFun e-stable (invEq e-in u))
    stable-inOrder = inc→inOrder (λ u → equivFun e-in (invEq e-stable u)) (λ u → equivFun e-stable (invEq e-in u))
      (λ u → cong (equivFun e-in) (retEq e-stable _) ∙ secEq e-in u) stable-inc

    -- for the T-tie bin-sort the two forms are linked the same way
    tie-inOrder→inc : SlicesInOrder (λ u → equivFun Tie.e-bin-sort (invEq e-in u))
      → IncOnSlices (λ u → equivFun e-in (invEq Tie.e-bin-sort u))
    tie-inOrder→inc = inOrder→inc (λ u → equivFun e-in (invEq Tie.e-bin-sort u)) (λ u → equivFun Tie.e-bin-sort (invEq e-in u))
      (λ s → cong (equivFun Tie.e-bin-sort) (retEq e-in _) ∙ secEq Tie.e-bin-sort s)

-- (5) counterexample: n = 2, one bin, T standard, e-in = swap.
-- The T-tie bin-sort is the identity (sort-unique, not evaluation), so
-- e-in ∘ e-bin-sort⁻¹ = swap, which is not increasing on the single slice.
module TieCE = Framed {n = 2} {k = 1} baseBAut stdOrd (λ _ → inl tt) swap2≃
module S21 = Slices {n = 2} {k = 1} (λ _ → 2) refl

private
  sl0 : (r : Fin 2) → S21.sl (inl tt) r ≡ r
  sl0 r = toℕ-injective (S21.toℕ-sl (inl tt) r)

  sortId : srt {n = 2} baseBAut stdOrd ≡ idEquiv (Fin 2)
  sortId = sym (srt-unique baseBAut stdOrd (idEquiv _) (λ x y → idEquiv _))

  binId : TieCE.Tie.e-bin-sort ≡ idEquiv (Fin 2)
  binId = invEq TieCE.Tie.square (λ x y _ → ≤-refl) ∙ sortId

tieFails : ¬ S21.IncOnSlices (λ u → equivFun swap2≃ (invEq TieCE.Tie.e-bin-sort u))
tieFails inc = ¬-<-zero
  (subst2 (λ a c → toℕ (swap2 a) < toℕ (swap2 c)) (sl0 (inl tt)) (sl0 (inr (inl tt)))
    (subst (λ e → toℕ (swap2 (invEq e (S21.sl (inl tt) (inl tt))))
                < toℕ (swap2 (invEq e (S21.sl (inl tt) (inr (inl tt))))))
           binId
           (inc (inl tt) (inl tt) (inr (inl tt)) ≤-refl)))

tieFails-inOrder : ¬ S21.SlicesInOrder (λ u → equivFun TieCE.Tie.e-bin-sort (invEq swap2≃ u))
tieFails-inOrder ord = tieFails (TieCE.tie-inOrder→inc (λ _ → 2) refl h ord)
  where
  h : (i : Fin 1) → ∥ fiber (λ (_ : Fin 2) → inl tt) i ≃ Fin 2 ∥₁
  h (inl tt) = ∣ isoToEquiv (iso fst (λ r → r , refl) (λ _ → refl)
                   (λ w → Σ≡Prop (λ _ → isSetFin _ _) refl)) ∣₁
