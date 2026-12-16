{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 16 of the symmetry-invariant sort spec: the sign is the determinant of
the permutation matrix, and the even permutations Aₙ are the kernel of the sign.

Built on Stage 14's sgn (inversion-count parity), sgn-id, sgn-comp, sgn-gen and
Stage 6's adjacent transpositions sE. Cubical's compEquiv f g is g ∘ f.
Integers are cubical's ℤ; Fin is SumFin (Fin (suc m) = ⊤ ⊎ Fin m).

(1) Finite sums and products over Fin m, with the reindexing lemmas used below:
      ∑ m f, ∏ m f    -- by recursion on m
      ∑-zero         : all terms 0 → ∑ m f ≡ 0
      ∑-single       : all terms but the k₀-th are 0 → ∑ m f ≡ f k₀
      ∏-one          : all factors 1 → ∏ m g ≡ 1
      ∏-zero         : one factor 0 → ∏ m g ≡ 0
    The sum over Sₙ is an honest enumeration: the library's Lehmer-code
    equivalence SumFin≃≃ n : Perm n ≃ Fin (n !), so every permutation is hit
    exactly once.
      enum           : Fin (n !) ≃ Perm n
      ∑Perm n f      = ∑ (n !) (f ∘ enum)
      ∑Perm-single   : f τ ≡ 0 for τ ≢ σ₀ → ∑Perm n f ≡ f σ₀

(2) Matrices over ℤ; permutation matrices; the Leibniz determinant:
      P σ i j        = δ (σ i) j                    -- row i has its 1 in column σ i
      det M          = Σ_{τ ∈ Sₙ} signℤ τ · Π_i M i (τ i),  signℤ τ = ±1 from sgn τ
      det-perm       : det (P σ) ≡ signℤ σ          -- only τ = σ contributes
      det-perm-comp  : det (P (σ ∘ τ)) ≡ det (P σ) · det (P τ)
      P-mult         : P σ ·ₘ P τ ≡ P (τ ∘ σ)       -- P is a (contravariant) hom into matrices
      P-id           : P id ≡ 𝟙ₘ ;  det-id : det 𝟙ₘ ≡ 1
      det-mult-perm  : det (P σ ·ₘ P τ) ≡ det (P σ) · det (P τ)
      P-transpose    : (P σ)ᵀ ≡ P σ⁻¹ ;  det-transpose-perm : det ((P σ)ᵀ) ≡ det (P σ)

(3) The alternating group Aₙ = ker sgn (sgn ≡ false is even):
      Alt n          = Σ σ , sgn σ ≡ false   ( = fiber sgn false, Alt≡ker )
      sgn-inv        : sgn σ⁻¹ ≡ sgn σ
      alt-id, alt-comp, alt-inv
      alt-normal     : σ ∈ Aₙ → τ σ τ⁻¹ ∈ Aₙ       (sgn-conj : sgn (τ σ τ⁻¹) ≡ sgn σ)
      coset-iff      : (sgn σ ≡ sgn τ) ≃ (σ⁻¹ τ ∈ Aₙ)   -- same sign ⇔ same left coset
    For n = m + 2, with t₀ = s₀ (swap 0 1):
      Alt≃Odd        : Alt n ≃ Odd n                 (σ ↦ σ ∘ t₀; index 2)
      Perm≃Alt⊎Odd   : Perm n ≃ Alt n ⊎ Odd n        (any n)
      Perm≃Alt⊎Alt   : Perm n ≃ Alt n ⊎ Alt n
      sgn-fiber      : fiber sgn b ≃ Alt n            (every fiber of sgn is a copy of Aₙ)
      S/A≃Bool       : Perm n / SameSign ≃ Bool       (Sₙ/Aₙ ≃ ℤ/2 as sets; SameSign = same left coset)
      sgn/-hom       : sgn/ [ σ ∘ τ ] ≡ sgn/ [ σ ] ⊕ sgn/ [ τ ]

(4) Cayley, for Sₙ itself:
      cayley         : Perm n → (Perm n ≃ Perm n)     (left multiplication)
      cayley-hom, cayley-inj
      cayleyFin      : Perm n → Perm (n !)            (Sₙ ↪ S_{n!} through enum)
      cayleyFin-hom, cayleyFin-inj

-}
module SortSpec.Stage16 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function

open import Cubical.Data.Nat using (ℕ; zero; suc; _!)
open import Cubical.Data.Nat.Order using (zero-≤; suc-≤-suc)
open import Cubical.Data.Bool using (Bool; true; false; not; _⊕_)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin; fzero; fsuc; discreteFin; tt)
open import Cubical.Data.SumFin.Properties using (SumFin≃≃)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv)
open import Cubical.Relation.Nullary
import Cubical.HITs.SetQuotients as SQ
open SQ using (_/_; [_]; eq/; squash/)
import Cubical.Data.Int as Z
open Z using (ℤ)

open import SortSpec.Stage6 using (Gen; sE; sw²)
open import SortSpec.Stage14 using (sgn; sgn-id; sgn-comp; sgn-gen; ⊕≡false; ⊕-true)

----------------------------------------------------------------------------
-- (0) integers and signs

𝟘 𝟙 -𝟙 : ℤ
𝟘 = Z.pos 0
𝟙 = Z.pos 1
-𝟙 = Z.negsuc 0

infixl 6 _+ℤ_
infixl 7 _·ℤ_

_+ℤ_ _·ℤ_ : ℤ → ℤ → ℤ
_+ℤ_ = Z._+_
_·ℤ_ = Z._·_

-- the sign bit as ±1: false (even) ↦ 1, true (odd) ↦ -1
signB : Bool → ℤ
signB false = 𝟙
signB true = -𝟙

-- (Bool, ⊕) → (±1, ·) is a homomorphism
signB-⊕ : (a b : Bool) → signB (a ⊕ b) ≡ signB a ·ℤ signB b
signB-⊕ false false = refl
signB-⊕ false true = refl
signB-⊕ true false = refl
signB-⊕ true true = refl

⊕-diag : (a : Bool) → a ⊕ a ≡ false
⊕-diag false = refl
⊕-diag true = refl

⊕-cancel : (a b : Bool) → a ⊕ (b ⊕ a) ≡ b
⊕-cancel false false = refl
⊕-cancel false true = refl
⊕-cancel true false = refl
⊕-cancel true true = refl

----------------------------------------------------------------------------
-- (1) finite sums and products over Fin m

∑ : (m : ℕ) → (Fin m → ℤ) → ℤ
∑ zero f = 𝟘
∑ (suc m) f = f fzero +ℤ ∑ m (λ k → f (fsuc k))

∏ : (m : ℕ) → (Fin m → ℤ) → ℤ
∏ zero g = 𝟙
∏ (suc m) g = g fzero ·ℤ ∏ m (λ k → g (fsuc k))

private
  isL : {m : ℕ} → Fin (suc m) → Bool
  isL (inl _) = true
  isL (inr _) = false

  fzero≢fsuc : {m : ℕ} {x : Fin m} → ¬ (fzero ≡ fsuc x)
  fzero≢fsuc p = true≢false (cong isL p)

  unr : {m : ℕ} → Fin m → Fin (suc m) → Fin m
  unr d (inl _) = d
  unr d (inr x) = x

∑-zero : (m : ℕ) (f : Fin m → ℤ) → ((k : Fin m) → f k ≡ 𝟘) → ∑ m f ≡ 𝟘
∑-zero zero f h = refl
∑-zero (suc m) f h = cong₂ _+ℤ_ (h fzero) (∑-zero m (λ k → f (fsuc k)) (λ k → h (fsuc k)))

-- a sum with at most one non-zero term is that term
∑-single : (m : ℕ) (f : Fin m → ℤ) (k₀ : Fin m)
  → ((k : Fin m) → ¬ k ≡ k₀ → f k ≡ 𝟘) → ∑ m f ≡ f k₀
∑-single (suc m) f (inl tt) h =
  cong (f fzero +ℤ_) (∑-zero m (λ k → f (fsuc k)) (λ k → h (fsuc k) (λ p → fzero≢fsuc (sym p))))
∑-single (suc m) f (inr k₀) h =
    cong₂ _+ℤ_ (h fzero fzero≢fsuc)
      (∑-single m (λ k → f (fsuc k)) k₀ (λ k ne → h (fsuc k) (λ p → ne (cong (unr k) p))))
  ∙ sym (Z.pos0+ (f (fsuc k₀)))

∏-one : (m : ℕ) (g : Fin m → ℤ) → ((k : Fin m) → g k ≡ 𝟙) → ∏ m g ≡ 𝟙
∏-one zero g h = refl
∏-one (suc m) g h = cong₂ _·ℤ_ (h fzero) (∏-one m (λ k → g (fsuc k)) (λ k → h (fsuc k)))

∏-zero : (m : ℕ) (g : Fin m → ℤ) (k₀ : Fin m) → g k₀ ≡ 𝟘 → ∏ m g ≡ 𝟘
∏-zero (suc m) g (inl tt) h = cong (_·ℤ ∏ m (λ k → g (fsuc k))) h ∙ Z.·AnnihilL (∏ m (λ k → g (fsuc k)))
∏-zero (suc m) g (inr k₀) h = cong (g fzero ·ℤ_) (∏-zero m (λ k → g (fsuc k)) k₀ h) ∙ Z.·AnnihilR (g fzero)

-- a decidable predicate on Fin m holds everywhere or fails somewhere
allOrWitness : (m : ℕ) (Q : Fin m → Type) → ((k : Fin m) → Dec (Q k))
  → ((k : Fin m) → Q k) ⊎ (Σ[ k ∈ Fin m ] ¬ Q k)
allOrWitness zero Q d = inl (λ k → ⊥.rec k)
allOrWitness (suc m) Q d = go (d fzero)
  where
  rest : ((k : Fin m) → Q (fsuc k)) ⊎ (Σ[ k ∈ Fin m ] ¬ Q (fsuc k))
  rest = allOrWitness m (λ k → Q (fsuc k)) (λ k → d (fsuc k))
  glue : Q fzero → ((k : Fin m) → Q (fsuc k)) → (k : Fin (suc m)) → Q k
  glue q a (inl tt) = q
  glue q a (inr k) = a k
  go : Dec (Q fzero) → ((k : Fin (suc m)) → Q k) ⊎ (Σ[ k ∈ Fin (suc m) ] ¬ Q k)
  go (no ¬q) = inr (fzero , ¬q)
  go (yes q) with rest
  ... | inl a = inl (glue q a)
  ... | inr (k , ¬q') = inr (fsuc k , ¬q')

----------------------------------------------------------------------------
-- (1b) the sum over Sₙ

Perm : ℕ → Type
Perm n = Fin n ≃ Fin n

-- every permutation exactly once (Lehmer code, from the library)
enum : (n : ℕ) → Fin (n !) ≃ Perm n
enum n = invEquiv (SumFin≃≃ n)

∑Perm : (n : ℕ) → (Perm n → ℤ) → ℤ
∑Perm n f = ∑ (n !) (λ k → f (equivFun (enum n) k))

∑Perm-single : (n : ℕ) (f : Perm n → ℤ) (σ₀ : Perm n)
  → ((τ : Perm n) → ¬ τ ≡ σ₀ → f τ ≡ 𝟘) → ∑Perm n f ≡ f σ₀
∑Perm-single n f σ₀ h =
    ∑-single (n !) (λ k → f (equivFun E k)) (invEq E σ₀)
      (λ k ne → h (equivFun E k) (λ p → ne (sym (retEq E k) ∙ cong (invEq E) p)))
  ∙ cong f (secEq E σ₀)
  where
  E = enum n

----------------------------------------------------------------------------
-- (2) matrices, permutation matrices, the Leibniz determinant

Mat : ℕ → Type
Mat n = Fin n → Fin n → ℤ

module _ {n : ℕ} where

  -- Kronecker delta
  δD : {a b : Fin n} → Dec (a ≡ b) → ℤ
  δD (yes _) = 𝟙
  δD (no _) = 𝟘

  δ : Fin n → Fin n → ℤ
  δ a b = δD (discreteFin a b)

  δ-refl : (a : Fin n) → δ a a ≡ 𝟙
  δ-refl a = go (discreteFin a a)
    where
    go : (d : Dec (a ≡ a)) → δD d ≡ 𝟙
    go (yes _) = refl
    go (no ¬p) = ⊥.rec (¬p refl)

  δ-ne : {a b : Fin n} → ¬ a ≡ b → δ a b ≡ 𝟘
  δ-ne {a} {b} ne = go (discreteFin a b)
    where
    go : (d : Dec (a ≡ b)) → δD d ≡ 𝟘
    go (yes p) = ⊥.rec (ne p)
    go (no _) = refl

  δ-≡ : {a b c d : Fin n} → (a ≡ b → c ≡ d) → (c ≡ d → a ≡ b) → δ a b ≡ δ c d
  δ-≡ {a} {b} {c} {d} f g = go (discreteFin a b) (discreteFin c d)
    where
    go : (x : Dec (a ≡ b)) (y : Dec (c ≡ d)) → δD x ≡ δD y
    go (yes _) (yes _) = refl
    go (yes p) (no ¬q) = ⊥.rec (¬q (f p))
    go (no ¬p) (yes q) = ⊥.rec (¬p (g q))
    go (no _) (no _) = refl

  signℤ : Perm n → ℤ
  signℤ σ = signB (sgn σ)

  -- permutation matrix: row i has its single 1 in column σ i
  P : Perm n → Mat n
  P σ i j = δ (equivFun σ i) j

  𝟙ₘ : Mat n
  𝟙ₘ i j = δ i j

  _ᵀ : Mat n → Mat n
  (M ᵀ) i j = M j i

  infixl 7 _·ₘ_
  _·ₘ_ : Mat n → Mat n → Mat n
  (A ·ₘ B) i j = ∑ n (λ k → A i k ·ℤ B k j)

  -- Leibniz: det M = Σ_τ sign(τ) · Π_i M i (τ i)
  det : Mat n → ℤ
  det M = ∑Perm n (λ τ → signℤ τ ·ℤ ∏ n (λ i → M i (equivFun τ i)))

  -- τ ≢ σ: some i has σ i ≢ τ i, so the diagonal product of P σ along τ is 0
  diagProd-0 : (σ τ : Perm n) → ¬ τ ≡ σ → ∏ n (λ i → P σ i (equivFun τ i)) ≡ 𝟘
  diagProd-0 σ τ ne = go (allOrWitness n (λ i → equivFun σ i ≡ equivFun τ i) (λ i → discreteFin _ _))
    where
    go : ((i : Fin n) → equivFun σ i ≡ equivFun τ i) ⊎ (Σ[ i ∈ Fin n ] ¬ equivFun σ i ≡ equivFun τ i)
      → ∏ n (λ i → P σ i (equivFun τ i)) ≡ 𝟘
    go (inl all) = ⊥.rec (ne (equivEq (funExt λ i → sym (all i))))
    go (inr (i , ¬e)) = ∏-zero n (λ i → P σ i (equivFun τ i)) i (δ-ne ¬e)

  diagProd-1 : (σ : Perm n) → ∏ n (λ i → P σ i (equivFun σ i)) ≡ 𝟙
  diagProd-1 σ = ∏-one n _ (λ i → δ-refl (equivFun σ i))

  det-perm : (σ : Perm n) → det (P σ) ≡ signℤ σ
  det-perm σ =
      ∑Perm-single n _ σ (λ τ ne → cong (signℤ τ ·ℤ_) (diagProd-0 σ τ ne) ∙ Z.·AnnihilR (signℤ τ))
    ∙ cong (signℤ σ ·ℤ_) (diagProd-1 σ)
    ∙ Z.·IdR _

  -- compEquiv τ σ = σ ∘ τ
  det-perm-comp : (σ τ : Perm n) → det (P (compEquiv τ σ)) ≡ det (P σ) ·ℤ det (P τ)
  det-perm-comp σ τ =
      det-perm (compEquiv τ σ)
    ∙ cong signB (sgn-comp σ τ)
    ∙ signB-⊕ (sgn σ) (sgn τ)
    ∙ sym (cong₂ _·ℤ_ (det-perm σ) (det-perm τ))

  P-id : P (idEquiv (Fin n)) ≡ 𝟙ₘ
  P-id = refl

  det-id : det 𝟙ₘ ≡ 𝟙
  det-id = det-perm (idEquiv (Fin n)) ∙ cong signB sgn-id

  -- (P σ · P τ) i j = Σ_k δ(σ i, k) δ(τ k, j) = δ(τ (σ i), j)
  P-mult : (σ τ : Perm n) → P σ ·ₘ P τ ≡ P (compEquiv σ τ)
  P-mult σ τ = funExt λ i → funExt λ j →
      ∑-single n (λ k → P σ i k ·ℤ P τ k j) (equivFun σ i)
        (λ k ne → cong (_·ℤ P τ k j) (δ-ne (λ p → ne (sym p))) ∙ Z.·AnnihilL (P τ k j))
    ∙ cong (_·ℤ P τ (equivFun σ i) j) (δ-refl (equivFun σ i))
    ∙ Z.·IdL _

  det-mult-perm : (σ τ : Perm n) → det (P σ ·ₘ P τ) ≡ det (P σ) ·ℤ det (P τ)
  det-mult-perm σ τ = cong det (P-mult σ τ) ∙ det-perm-comp τ σ ∙ Z.·Comm (det (P τ)) (det (P σ))

----------------------------------------------------------------------------
-- (3) the alternating group

module _ {n : ℕ} where

  sgn-inv : (σ : Perm n) → sgn (invEquiv σ) ≡ sgn σ
  sgn-inv σ = sym (⊕≡false (sgn σ) (sgn (invEquiv σ))
    (sym (sgn-comp σ (invEquiv σ)) ∙ cong sgn (invEquiv-is-linv σ) ∙ sgn-id))

  P-transpose : (σ : Perm n) → (P σ) ᵀ ≡ P (invEquiv σ)
  P-transpose σ = funExt λ i → funExt λ j →
    δ-≡ (λ p → sym (cong (invEq σ) p) ∙ retEq σ j)
        (λ q → sym (cong (equivFun σ) q) ∙ secEq σ i)

  det-transpose-perm : (σ : Perm n) → det ((P σ) ᵀ) ≡ det (P σ)
  det-transpose-perm σ =
      cong det (P-transpose σ) ∙ det-perm (invEquiv σ)
    ∙ cong signB (sgn-inv σ) ∙ sym (det-perm σ)

  -- conjugation τ σ τ⁻¹
  conj : Perm n → Perm n → Perm n
  conj τ σ = compEquiv (compEquiv (invEquiv τ) σ) τ

  sgn-conj : (τ σ : Perm n) → sgn (conj τ σ) ≡ sgn σ
  sgn-conj τ σ =
      sgn-comp τ (compEquiv (invEquiv τ) σ)
    ∙ cong (sgn τ ⊕_) (sgn-comp σ (invEquiv τ) ∙ cong (sgn σ ⊕_) (sgn-inv τ))
    ∙ ⊕-cancel (sgn τ) (sgn σ)

  Alt Odd : Type
  Alt = Σ[ σ ∈ Perm n ] sgn σ ≡ false
  Odd = Σ[ σ ∈ Perm n ] sgn σ ≡ true

  -- Aₙ is literally the kernel (fiber over the unit false) of sgn
  Alt≡ker : Alt ≡ fiber sgn false
  Alt≡ker = refl

  alt-id : sgn (idEquiv (Fin n)) ≡ false
  alt-id = sgn-id

  alt-comp : {σ τ : Perm n} → sgn σ ≡ false → sgn τ ≡ false → sgn (compEquiv τ σ) ≡ false
  alt-comp {σ} {τ} p q = sgn-comp σ τ ∙ cong₂ _⊕_ p q

  alt-inv : {σ : Perm n} → sgn σ ≡ false → sgn (invEquiv σ) ≡ false
  alt-inv {σ} p = sgn-inv σ ∙ p

  alt-normal : (τ : Perm n) {σ : Perm n} → sgn σ ≡ false → sgn (conj τ σ) ≡ false
  alt-normal τ {σ} p = sgn-conj τ σ ∙ p

  -- σ Aₙ = τ Aₙ ⇔ σ⁻¹ τ ∈ Aₙ ⇔ same sign
  coset-iff : (σ τ : Perm n) → (sgn σ ≡ sgn τ) ≃ (sgn (compEquiv τ (invEquiv σ)) ≡ false)
  coset-iff σ τ = propBiimpl→Equiv (isSetBool _ _) (isSetBool _ _)
    (λ e → sgn-comp (invEquiv σ) τ ∙ cong (_⊕ sgn τ) (sgn-inv σ ∙ e) ∙ ⊕-diag (sgn τ))
    (λ e → sym (sgn-inv σ) ∙ ⊕≡false _ _ (sym (sgn-comp (invEquiv σ) τ) ∙ e))

  -- every permutation is even or odd, exactly one of the two (any n)
  private
    split : (σ : Perm n) (c : Bool) → sgn σ ≡ c → Alt ⊎ Odd
    split σ false e = inl (σ , e)
    split σ true e = inr (σ , e)

    unsplit : Alt ⊎ Odd → Perm n
    unsplit (inl s) = fst s
    unsplit (inr u) = fst u

    unsplit-split : (σ : Perm n) (c : Bool) (e : sgn σ ≡ c) → unsplit (split σ c e) ≡ σ
    unsplit-split σ false e = refl
    unsplit-split σ true e = refl

    split-inl : (σ : Perm n) (c : Bool) (e' : sgn σ ≡ c) (e : sgn σ ≡ false)
      → split σ c e' ≡ inl (σ , e)
    split-inl σ false e' e = cong inl (Σ≡Prop (λ _ → isSetBool _ _) refl)
    split-inl σ true e' e = ⊥.rec (true≢false (sym e' ∙ e))

    split-inr : (σ : Perm n) (c : Bool) (e' : sgn σ ≡ c) (e : sgn σ ≡ true)
      → split σ c e' ≡ inr (σ , e)
    split-inr σ false e' e = ⊥.rec (false≢true (sym e' ∙ e))
    split-inr σ true e' e = cong inr (Σ≡Prop (λ _ → isSetBool _ _) refl)

  Perm≃Alt⊎Odd : Perm n ≃ (Alt ⊎ Odd)
  Perm≃Alt⊎Odd = isoToEquiv (iso (λ σ → split σ (sgn σ) refl) unsplit sec ret)
    where
    sec : (z : Alt ⊎ Odd) → split (unsplit z) (sgn (unsplit z)) refl ≡ z
    sec (inl (σ , e)) = split-inl σ (sgn σ) refl e
    sec (inr (σ , e)) = split-inr σ (sgn σ) refl e
    ret : (σ : Perm n) → unsplit (split σ (sgn σ) refl) ≡ σ
    ret σ = unsplit-split σ (sgn σ) refl

  -- the coset space Sₙ / Aₙ: permutations up to having the same sign
  SameSign : Perm n → Perm n → Type
  SameSign σ τ = sgn σ ≡ sgn τ

  sgn/ : Perm n / SameSign → Bool
  sgn/ = SQ.rec isSetBool sgn (λ _ _ r → r)

  sgn/-hom : (σ τ : Perm n) → sgn/ [ compEquiv τ σ ] ≡ sgn/ [ σ ] ⊕ sgn/ [ τ ]
  sgn/-hom = sgn-comp

----------------------------------------------------------------------------
-- (3b) index 2, for n = m + 2

module _ {m : ℕ} where

  private
    N : ℕ
    N = suc (suc m)

  -- the adjacent transposition (0 1)
  g₀ : Gen (suc (suc m))
  g₀ = 0 , suc-≤-suc (suc-≤-suc zero-≤)

  t₀ : Perm (suc (suc m))
  t₀ = sE g₀

  -- σ ↦ σ ∘ t₀ flips the sign and is an involution
  flipT : Perm N → Perm N
  flipT σ = compEquiv t₀ σ

  sgn-flipT : (σ : Perm N) → sgn (flipT σ) ≡ not (sgn σ)
  sgn-flipT σ = sgn-comp σ t₀ ∙ cong (sgn σ ⊕_) (sgn-gen g₀) ∙ ⊕-true (sgn σ)

  flipT² : (σ : Perm N) → flipT (flipT σ) ≡ σ
  flipT² σ = equivEq (funExt λ x → cong (equivFun σ) (sw² 0 x))

  Alt≃Odd : Alt {N} ≃ Odd {N}
  Alt≃Odd = isoToEquiv (iso to from sec ret)
    where
    to : Alt {N} → Odd {N}
    to (σ , e) = flipT σ , sgn-flipT σ ∙ cong not e
    from : Odd {N} → Alt {N}
    from (σ , e) = flipT σ , sgn-flipT σ ∙ cong not e
    sec : (u : Odd {N}) → to (from u) ≡ u
    sec (σ , e) = Σ≡Prop (λ _ → isSetBool _ _) (flipT² σ)
    ret : (s : Alt {N}) → from (to s) ≡ s
    ret (σ , e) = Σ≡Prop (λ _ → isSetBool _ _) (flipT² σ)

  Perm≃Alt⊎Alt : Perm N ≃ (Alt {N} ⊎ Alt {N})
  Perm≃Alt⊎Alt = compEquiv Perm≃Alt⊎Odd (⊎-equiv (idEquiv _) (invEquiv Alt≃Odd))

  -- first-isomorphism content: each fiber of sgn is a copy of Aₙ, and sgn is onto
  sgn-fiber : (b : Bool) → fiber (sgn {N}) b ≃ Alt {N}
  sgn-fiber false = idEquiv _
  sgn-fiber true = invEquiv Alt≃Odd

  sgnRep : Bool → Perm N
  sgnRep false = idEquiv _
  sgnRep true = t₀

  sgn-sgnRep : (b : Bool) → sgn (sgnRep b) ≡ b
  sgn-sgnRep false = sgn-id
  sgn-sgnRep true = sgn-gen g₀

  -- Sₙ / Aₙ ≃ ℤ/2 (as sets; the bijection carries ∘ to ⊕ by sgn/-hom)
  S/A≃Bool : (Perm N / SameSign) ≃ Bool
  S/A≃Bool = isoToEquiv (iso sgn/ (λ b → [ sgnRep b ]) sgn-sgnRep ret)
    where
    ret : (x : Perm N / SameSign) → [ sgnRep (sgn/ x) ] ≡ x
    ret = SQ.elimProp (λ _ → squash/ _ _) (λ σ → eq/ _ _ (sgn-sgnRep (sgn σ)))

----------------------------------------------------------------------------
-- (4) Cayley's theorem for Sₙ

module _ {n : ℕ} where

  -- left multiplication ρ ↦ σ ∘ ρ
  cayley : Perm n → (Perm n ≃ Perm n)
  cayley σ = isoToEquiv (iso (λ ρ → compEquiv ρ σ) (λ ρ → compEquiv ρ (invEquiv σ))
    (λ ρ → equivEq (funExt λ x → secEq σ (equivFun ρ x)))
    (λ ρ → equivEq (funExt λ x → retEq σ (equivFun ρ x))))

  cayley-hom : (σ τ : Perm n) → cayley (compEquiv τ σ) ≡ compEquiv (cayley τ) (cayley σ)
  cayley-hom σ τ = equivEq (funExt λ ρ → equivEq refl)

  cayley-inj : {σ σ' : Perm n} → cayley σ ≡ cayley σ' → σ ≡ σ'
  cayley-inj {σ} {σ'} p =
    sym (compEquivIdEquiv σ) ∙ cong (λ c → equivFun c (idEquiv _)) p ∙ compEquivIdEquiv σ'

  -- through the enumeration: Sₙ ↪ S_{n!}
  cayleyFin : Perm n → Perm (n !)
  cayleyFin σ = compEquiv (compEquiv (enum n) (cayley σ)) (invEquiv (enum n))

  cayleyFin-hom : (σ τ : Perm n)
    → cayleyFin (compEquiv τ σ) ≡ compEquiv (cayleyFin τ) (cayleyFin σ)
  cayleyFin-hom σ τ = equivEq (funExt λ k →
      cong (invEq (enum n)) (compEquiv-assoc (equivFun (enum n) k) τ σ)
    ∙ cong (λ r → invEq (enum n) (compEquiv r σ))
      (sym (secEq (enum n) (compEquiv (equivFun (enum n) k) τ))))

  cayleyFin-inj : {σ σ' : Perm n} → cayleyFin σ ≡ cayleyFin σ' → σ ≡ σ'
  cayleyFin-inj {σ} {σ'} p = cayley-inj (equivEq (funExt λ ρ →
      sym (secEq E (compEquiv ρ σ))
    ∙ cong (equivFun E) (H ρ)
    ∙ secEq E (compEquiv ρ σ')))
    where
    E = enum n
    H : (ρ : Perm n) → invEq E (compEquiv ρ σ) ≡ invEq E (compEquiv ρ σ')
    H ρ = sym (cong (λ r → invEq E (compEquiv r σ)) (secEq E ρ))
        ∙ cong (λ c → equivFun c (invEq E ρ)) p
        ∙ cong (λ r → invEq E (compEquiv r σ')) (secEq E ρ)
