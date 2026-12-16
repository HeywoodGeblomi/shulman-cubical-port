{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 18 of the symmetry-invariant sort spec: the determinant story finished for
all integer matrices, and Sₙ/Aₙ ≅ ℤ/2 as groups.

Built on Stage 16 (Perm n = Fin n ≃ Fin n, enum : Fin (n !) ≃ Perm n, ∑Perm,
signℤ, the Leibniz det, Alt) and Stage 14 (sgn, sgn-comp, transpositions trE).
Cubical's compEquiv f g is g ∘ f.

(1) Finite big operators over any commutative monoid, on SumFin:
      ⨀-perm        : ⨀ N (f ∘ π) ≡ ⨀ N f      for every π : Fin N ≃ Fin N
      ⨀-hom, ⨀-fubini, ⨀-+ (Fin (a + b)), ⨀-· (Fin (a · b), via pairE)
    The proof of ⨀-perm: swap π 0 to the front with the transposition swap0,
    restrict the resulting 0-fixing permutation to Fin N (restrictE), induct.
    Specialised to ℤ: ∑-perm, ∏-perm, ∑-fubini, ∏-hom, …

(2) Reindexing the sum over Sₙ:
      ∑Perm-perm    : ∑Perm n (f ∘ φ) ≡ ∑Perm n f   for every φ : Perm n ≃ Perm n
      ∑Perm-rec     : ∑Perm (suc n) G ≡ Σ_k ∑Perm n (G ∘ Θ k)   (ΘE : Fin (suc n) × Perm n ≃ Perm (suc n))

(3) The determinant, for all n × n integer matrices:
      det-transpose : det (A ᵀ) ≡ det A
      det-rows-perm : det (rows of B permuted by ρ) ≡ signℤ ρ · det B
      det-equal-rows: two equal rows ⇒ det ≡ 0                    (alternating)
      prod-sum      : Π_i Σ_k h i k ≡ Σ_{g : Fin n → Fin m} Π_i h i (g i)
      SumFun-inj    : a sum over all functions Fin n → Fin n of a term that vanishes
                      on non-injective functions is a sum over Sₙ
      det-mult      : det (A ·ₘ B) ≡ det A · det B

(4) Sₙ / Aₙ ≅ ℤ/2 as groups (n = m + 2):
      sgnHom        : GroupHom (SymGroup) BoolGroup     (σ ↦ not (sgn σ); BoolGroup's unit is true)
      ker≃Alt       : σ ∈ ker sgnHom ≃ σ ∈ Aₙ
      S/A≅ℤ/2       : GroupIso (SymGroup / kerNormalSubgroup sgnHom) BoolGroup
      S/A≅ℤ/2-[σ]   : the isomorphism sends the coset [ σ ] to not (sgn σ)

(5) |Aₙ| = n!/2 as a number (n = m + 2):
      Fin-inj'      : Fin a ≃ Fin b → a ≡ b
      Alt≃Fin       : Alt ≃ Fin altCount         (altCount = number of even σ in the enumeration)
      card-Alt      : altCount + altCount ≡ n !

-}
module SortSpec.Stage18 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure using (⟨_⟩)

open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _!; discreteℕ)
open import Cubical.Data.Bool using (Bool; true; false; not; _⊕_; ⊕-comm; notnot; Bool→Type)
open import Cubical.Data.Bool.Properties using (true≢false; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin; fzero; fsuc; tt; toℕ; toℕ-injective)
import Cubical.Data.Empty as Em
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv)
open import Cubical.Data.SumFin.Properties using (SumFinSub≃; trueCount)
open import Cubical.Data.Unit using (isPropUnit)
open import Cubical.Relation.Nullary
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import Cubical.HITs.SetQuotients as SQ
import Cubical.Data.Int as Z
open Z using (ℤ)

open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.QuotientGroup using (_/_)
open import Cubical.Algebra.Group.IsomorphismTheorems using (kerNormalSubgroup)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)

open import SortSpec.Stage1 using (toℕ<n)
open import SortSpec.Stage8 using (SymGroup)
open import SortSpec.Stage14 using (sgn; sgn-id; sgn-comp; ⊕≡false; ⊕-true;
  swapℕ; swapℕ-a; swapℕ-b; swapℕ-other; trF; trE; toℕ-trF; trE-odd)
open import SortSpec.Stage16 using (𝟘; 𝟙; -𝟙; _+ℤ_; _·ℤ_; signB; signB-⊕; ∑; ∏; ∑-zero;
  Perm; enum; ∑Perm; Mat; signℤ; det; _ᵀ; _·ₘ_; sgn-inv; sgnRep; sgn-sgnRep; ⊕-diag; Alt; Perm≃Alt⊎Alt)

----------------------------------------------------------------------------
-- (0) Fin helpers

private
  isL : {m : ℕ} → Fin (suc m) → Bool
  isL (inl _) = true
  isL (inr _) = false

  unr : {m : ℕ} → Fin m → Fin (suc m) → Fin m
  unr d (inl _) = d
  unr d (inr x) = x

fzero≢fsuc' : {N : ℕ} {x : Fin N} → ¬ fzero ≡ fsuc x
fzero≢fsuc' p = true≢false (cong isL p)

fsuc≢fzero' : {N : ℕ} {x : Fin N} → ¬ fsuc x ≡ fzero
fsuc≢fzero' p = fzero≢fsuc' (sym p)

fsuc-inj : {N : ℕ} {x y : Fin N} → fsuc x ≡ fsuc y → x ≡ y
fsuc-inj {x = x} p = cong (unr x) p

-- the transposition (0 k) of Fin (suc N), by structural recursion
shiftF : {N : ℕ} → Fin (suc N) → Fin (suc (suc N))
shiftF (inl tt) = inl tt
shiftF (inr y) = inr (inr y)

-- swp k j = "0 if j = k, else j + 1"
swp : {N : ℕ} → Fin N → Fin N → Fin (suc N)
swp {suc N} (inl tt) (inl tt) = fzero
swp {suc N} (inl tt) (inr j) = fsuc (fsuc j)
swp {suc N} (inr k) (inl tt) = fsuc fzero
swp {suc N} (inr k) (inr j) = shiftF (swp k j)

swap0 : {N : ℕ} → Fin (suc N) → Fin (suc N) → Fin (suc N)
swap0 (inl tt) x = x
swap0 (inr k) (inl tt) = inr k
swap0 (inr k) (inr j) = swp k j

swap0-0 : {N : ℕ} (k : Fin (suc N)) → swap0 k fzero ≡ k
swap0-0 (inl tt) = refl
swap0-0 (inr k) = refl

swp-self : {N : ℕ} (k : Fin N) → swp k k ≡ fzero
swp-self {suc N} (inl tt) = refl
swp-self {suc N} (inr k) = cong shiftF (swp-self k)

swap0-self : {N : ℕ} (k : Fin (suc N)) → swap0 k k ≡ fzero
swap0-self (inl tt) = refl
swap0-self (inr k) = swp-self k

swap0-shift : {N : ℕ} (k : Fin N) (y : Fin (suc N)) → swap0 (fsuc (fsuc k)) (shiftF y) ≡ shiftF (swap0 (fsuc k) y)
swap0-shift k (inl tt) = refl
swap0-shift k (inr y) = refl

swp-inv : {N : ℕ} (k j : Fin N) → swap0 (fsuc k) (swp k j) ≡ fsuc j
swp-inv {suc N} (inl tt) (inl tt) = refl
swp-inv {suc N} (inl tt) (inr j) = refl
swp-inv {suc N} (inr k) (inl tt) = refl
swp-inv {suc N} (inr k) (inr j) = swap0-shift k (swp k j) ∙ cong shiftF (swp-inv k j)

swap0-invol : {N : ℕ} (k x : Fin (suc N)) → swap0 k (swap0 k x) ≡ x
swap0-invol (inl tt) x = refl
swap0-invol (inr k) (inl tt) = swp-self k
swap0-invol (inr k) (inr j) = swp-inv k j

swap0E : {N : ℕ} → Fin (suc N) → Fin (suc N) ≃ Fin (suc N)
swap0E k = isoToEquiv (iso (swap0 k) (swap0 k) (swap0-invol k) (swap0-invol k))

-- restricting a 0-fixing permutation of Fin (suc N) to Fin N
outF : {N : ℕ} (x : Fin (suc N)) → ¬ x ≡ fzero → Fin N
outF (inl tt) ne = Em.rec (ne refl)
outF (inr y) ne = y

outF-eq : {N : ℕ} (x : Fin (suc N)) (ne : ¬ x ≡ fzero) → fsuc (outF x ne) ≡ x
outF-eq (inl tt) ne = Em.rec (ne refl)
outF-eq (inr y) ne = refl

module _ {N M : ℕ} (e : Fin (suc N) ≃ Fin (suc M)) (e0 : equivFun e fzero ≡ fzero) where
  private
    e-ne : (j : Fin N) → ¬ equivFun e (fsuc j) ≡ fzero
    e-ne j q = fsuc≢fzero' (sym (retEq e (fsuc j)) ∙ cong (invEq e) (q ∙ sym e0) ∙ retEq e fzero)

  resF : Fin N → Fin M
  resF j = outF (equivFun e (fsuc j)) (e-ne j)

  resF-eq : (j : Fin N) → fsuc (resF j) ≡ equivFun e (fsuc j)
  resF-eq j = outF-eq _ (e-ne j)

invFix0 : {N M : ℕ} (e : Fin (suc N) ≃ Fin (suc M)) → equivFun e fzero ≡ fzero → invEq e fzero ≡ fzero
invFix0 e e0 = sym (cong (invEq e) e0) ∙ retEq e fzero

restrictE : {N M : ℕ} (e : Fin (suc N) ≃ Fin (suc M)) → equivFun e fzero ≡ fzero → Fin N ≃ Fin M
restrictE e e0 = isoToEquiv (iso (resF e e0) (resF (invEquiv e) e0') sec ret)
  where
  e0' = invFix0 e e0
  sec : (j : _) → resF e e0 (resF (invEquiv e) e0' j) ≡ j
  sec j = fsuc-inj (resF-eq e e0 _ ∙ cong (equivFun e) (resF-eq (invEquiv e) e0' j) ∙ secEq e (fsuc j))
  ret : (j : _) → resF (invEquiv e) e0' (resF e e0 j) ≡ j
  ret j = fsuc-inj (resF-eq (invEquiv e) e0' _ ∙ cong (invEq e) (resF-eq e e0 j) ∙ retEq e (fsuc j))

-- Fin (a + b) and Fin (a · b)
finl : (a b : ℕ) → Fin a → Fin (a + b)
finl (suc a) b (inl tt) = inl tt
finl (suc a) b (inr i) = inr (finl a b i)

finr : (a b : ℕ) → Fin b → Fin (a + b)
finr zero b j = j
finr (suc a) b j = inr (finr a b j)

private
  liftL : {a b : ℕ} → Fin a ⊎ Fin b → Fin (suc a) ⊎ Fin b
  liftL (inl i) = inl (inr i)
  liftL (inr j) = inr j

splt : (a b : ℕ) → Fin (a + b) → Fin a ⊎ Fin b
splt zero b x = inr x
splt (suc a) b (inl tt) = inl (inl tt)
splt (suc a) b (inr x) = liftL (splt a b x)

joinF : (a b : ℕ) → Fin a ⊎ Fin b → Fin (a + b)
joinF a b (inl i) = finl a b i
joinF a b (inr j) = finr a b j

splt-finl : (a b : ℕ) (i : Fin a) → splt a b (finl a b i) ≡ inl i
splt-finl (suc a) b (inl tt) = refl
splt-finl (suc a) b (inr i) = cong liftL (splt-finl a b i)

splt-finr : (a b : ℕ) (j : Fin b) → splt a b (finr a b j) ≡ inr j
splt-finr zero b j = refl
splt-finr (suc a) b j = cong liftL (splt-finr a b j)

joinF-splt : (a b : ℕ) (x : Fin (a + b)) → joinF a b (splt a b x) ≡ x
joinF-splt zero b x = refl
joinF-splt (suc a) b (inl tt) = refl
joinF-splt (suc a) b (inr x) = lem (splt a b x) ∙ cong inr (joinF-splt a b x)
  where
  lem : (s : Fin a ⊎ Fin b) → joinF (suc a) b (liftL s) ≡ inr (joinF a b s)
  lem (inl i) = refl
  lem (inr j) = refl

fpair : (a b : ℕ) → Fin a → Fin b → Fin (a · b)
fpair (suc a) b (inl tt) j = finl b (a · b) j
fpair (suc a) b (inr i) j = finr b (a · b) (fpair a b i j)

private
  unpS : (a b : ℕ) → (Fin (a · b) → Fin a × Fin b) → Fin b ⊎ Fin (a · b) → Fin (suc a) × Fin b
  unpS a b u (inl j) = fzero , j
  unpS a b u (inr y) = fsuc (fst (u y)) , snd (u y)

unpair : (a b : ℕ) → Fin (a · b) → Fin a × Fin b
unpair zero b x = Em.rec x
unpair (suc a) b x = unpS a b (unpair a b) (splt b (a · b) x)

unpair-fpair : (a b : ℕ) (i : Fin a) (j : Fin b) → unpair a b (fpair a b i j) ≡ (i , j)
unpair-fpair (suc a) b (inl tt) j = cong (unpS a b (unpair a b)) (splt-finl b (a · b) j)
unpair-fpair (suc a) b (inr i) j =
    cong (unpS a b (unpair a b)) (splt-finr b (a · b) (fpair a b i j))
  ∙ cong (λ r → fsuc (fst r) , snd r) (unpair-fpair a b i j)

fpair-unpair : (a b : ℕ) (x : Fin (a · b)) → fpair a b (fst (unpair a b x)) (snd (unpair a b x)) ≡ x
fpair-unpair zero b x = Em.rec x
fpair-unpair (suc a) b x = lem (splt b (a · b) x) ∙ joinF-splt b (a · b) x
  where
  lem : (s : Fin b ⊎ Fin (a · b))
    → fpair (suc a) b (fst (unpS a b (unpair a b) s)) (snd (unpS a b (unpair a b) s)) ≡ joinF b (a · b) s
  lem (inl j) = refl
  lem (inr y) = cong (finr b (a · b)) (fpair-unpair a b y)

sumE : (a b : ℕ) → (Fin a ⊎ Fin b) ≃ Fin (a + b)
sumE a b = isoToEquiv (iso (joinF a b) (splt a b) (joinF-splt a b) back)
  where
  back : (s : Fin a ⊎ Fin b) → splt a b (joinF a b s) ≡ s
  back (inl i) = splt-finl a b i
  back (inr j) = splt-finr a b j

-- Fin is injective (via the same swap-and-restrict step as ⨀-perm)
Fin-inj' : (a b : ℕ) → Fin a ≃ Fin b → a ≡ b
Fin-inj' zero zero e = refl
Fin-inj' zero (suc b) e = Em.rec (invEq e fzero)
Fin-inj' (suc a) zero e = Em.rec (equivFun e fzero)
Fin-inj' (suc a) (suc b) e = cong suc (Fin-inj' a b
  (restrictE (compEquiv e (swap0E (equivFun e fzero))) (swap0-self (equivFun e fzero))))

pairE : (a b : ℕ) → (Fin a × Fin b) ≃ Fin (a · b)
pairE a b = isoToEquiv (iso (λ p → fpair a b (fst p) (snd p)) (unpair a b)
  (fpair-unpair a b) (λ p → unpair-fpair a b (fst p) (snd p)))

----------------------------------------------------------------------------
-- (1) big operators over a commutative monoid

module BigOp {M : Type} (ε : M) (_⊙_ : M → M → M)
  (⊙-assoc : (a b c : M) → a ⊙ (b ⊙ c) ≡ (a ⊙ b) ⊙ c)
  (⊙-comm : (a b : M) → a ⊙ b ≡ b ⊙ a)
  (⊙-idL : (a : M) → ε ⊙ a ≡ a) where

  ⨀ : (N : ℕ) → (Fin N → M) → M
  ⨀ zero f = ε
  ⨀ (suc N) f = f fzero ⊙ ⨀ N (λ k → f (fsuc k))

  ⊙-lcomm : (a b c : M) → a ⊙ (b ⊙ c) ≡ b ⊙ (a ⊙ c)
  ⊙-lcomm a b c = ⊙-assoc a b c ∙ cong (_⊙ c) (⊙-comm a b) ∙ sym (⊙-assoc b a c)

  ⊙-interchange : (a b c d : M) → (a ⊙ b) ⊙ (c ⊙ d) ≡ (a ⊙ c) ⊙ (b ⊙ d)
  ⊙-interchange a b c d =
    sym (⊙-assoc a b (c ⊙ d)) ∙ cong (a ⊙_) (⊙-lcomm b c d) ∙ ⊙-assoc a c (b ⊙ d)

  ⨀-ext : (N : ℕ) (f g : Fin N → M) → ((k : Fin N) → f k ≡ g k) → ⨀ N f ≡ ⨀ N g
  ⨀-ext N f g h = cong (⨀ N) (funExt h)

  ⨀-ε : (N : ℕ) → ⨀ N (λ _ → ε) ≡ ε
  ⨀-ε zero = refl
  ⨀-ε (suc N) = cong (ε ⊙_) (⨀-ε N) ∙ ⊙-idL ε

  ⨀-hom : (N : ℕ) (f g : Fin N → M) → ⨀ N (λ k → f k ⊙ g k) ≡ ⨀ N f ⊙ ⨀ N g
  ⨀-hom zero f g = sym (⊙-idL ε)
  ⨀-hom (suc N) f g =
    cong ((f fzero ⊙ g fzero) ⊙_) (⨀-hom N (λ k → f (fsuc k)) (λ k → g (fsuc k)))
    ∙ ⊙-interchange _ _ _ _

  ⨀-fubini : (N K : ℕ) (h : Fin N → Fin K → M)
    → ⨀ N (λ a → ⨀ K (λ b → h a b)) ≡ ⨀ K (λ b → ⨀ N (λ a → h a b))
  ⨀-fubini zero K h = sym (⨀-ε K)
  ⨀-fubini (suc N) K h =
    cong (⨀ K (λ b → h fzero b) ⊙_) (⨀-fubini N K (λ a → h (fsuc a)))
    ∙ sym (⨀-hom K (λ b → h fzero b) (λ b → ⨀ N (λ a → h (fsuc a) b)))

  ⨀-+ : (a b : ℕ) (f : Fin (a + b) → M)
    → ⨀ (a + b) f ≡ ⨀ a (λ i → f (finl a b i)) ⊙ ⨀ b (λ j → f (finr a b j))
  ⨀-+ zero b f = sym (⊙-idL _)
  ⨀-+ (suc a) b f = cong (f fzero ⊙_) (⨀-+ a b (λ x → f (fsuc x))) ∙ ⊙-assoc _ _ _

  ⨀-· : (a b : ℕ) (f : Fin (a · b) → M)
    → ⨀ (a · b) f ≡ ⨀ a (λ i → ⨀ b (λ j → f (fpair a b i j)))
  ⨀-· zero b f = refl
  ⨀-· (suc a) b f =
    ⨀-+ b (a · b) f ∙ cong (⨀ b (λ j → f (finl b (a · b) j)) ⊙_) (⨀-· a b (λ y → f (finr b (a · b) y)))

  -- exchanging a term with the head
  private
    exch : (N : ℕ) (k : Fin N) (f : Fin (suc N) → M)
      → f (fsuc k) ⊙ ⨀ N (λ j → f (swp k j)) ≡ f fzero ⊙ ⨀ N (λ j → f (fsuc j))
    exch (suc N) (inl tt) f = ⊙-lcomm _ _ _
    exch (suc N) (inr k) f =
        ⊙-lcomm _ _ _
      ∙ cong (f (fsuc fzero) ⊙_) (exch N k (λ x → f (shiftF x)))
      ∙ ⊙-lcomm _ _ _

  ⨀-swap0 : (N : ℕ) (k : Fin (suc N)) (f : Fin (suc N) → M)
    → ⨀ (suc N) (λ x → f (swap0 k x)) ≡ ⨀ (suc N) f
  ⨀-swap0 N (inl tt) f = refl
  ⨀-swap0 N (inr k) f = exch N k f

  -- invariance under every permutation
  ⨀-perm : (N : ℕ) (π : Fin N ≃ Fin N) (f : Fin N → M)
    → ⨀ N (λ x → f (equivFun π x)) ≡ ⨀ N f
  ⨀-perm zero π f = refl
  ⨀-perm (suc N) π f = step1 ∙ step2 ∙ ⨀-swap0 N k f
    where
    k : Fin (suc N)
    k = equivFun π fzero
    π' : Fin (suc N) ≃ Fin (suc N)
    π' = compEquiv π (swap0E k)
    π'0 : equivFun π' fzero ≡ fzero
    π'0 = swap0-self k
    g : Fin (suc N) → M
    g x = f (swap0 k x)
    step1 : ⨀ (suc N) (λ x → f (equivFun π x)) ≡ ⨀ (suc N) (λ x → g (equivFun π' x))
    step1 = cong (⨀ (suc N)) (funExt λ x → cong f (sym (swap0-invol k (equivFun π x))))
    step2 : ⨀ (suc N) (λ x → g (equivFun π' x)) ≡ ⨀ (suc N) g
    step2 = cong₂ _⊙_ (cong g π'0)
      (⨀-ext N _ _ (λ j → cong g (sym (resF-eq π' π'0 j)))
       ∙ ⨀-perm N (restrictE π' π'0) (λ j → g (fsuc j)))

  -- any two enumerations of the same type give the same sum
  ⨀-enum : {X : Type} (N : ℕ) (e₁ e₂ : Fin N ≃ X) (f : X → M)
    → ⨀ N (λ k → f (equivFun e₂ k)) ≡ ⨀ N (λ k → f (equivFun e₁ k))
  ⨀-enum N e₁ e₂ f =
      cong (⨀ N) (funExt λ k → cong f (sym (secEq e₁ (equivFun e₂ k))))
    ∙ ⨀-perm N (compEquiv e₂ (invEquiv e₁)) (λ k → f (equivFun e₁ k))

module S+ = BigOp 𝟘 _+ℤ_ Z.+Assoc Z.+Comm (λ a → sym (Z.pos0+ a))
module P· = BigOp 𝟙 _·ℤ_ Z.·Assoc Z.·Comm Z.·IdL

∑≡⨀ : ∑ ≡ S+.⨀
∑≡⨀ = funExt λ N → funExt λ f → go N f
  where
  go : (N : ℕ) (f : Fin N → ℤ) → ∑ N f ≡ S+.⨀ N f
  go zero f = refl
  go (suc N) f = cong (f fzero +ℤ_) (go N (λ k → f (fsuc k)))

∏≡⨀ : ∏ ≡ P·.⨀
∏≡⨀ = funExt λ N → funExt λ f → go N f
  where
  go : (N : ℕ) (f : Fin N → ℤ) → ∏ N f ≡ P·.⨀ N f
  go zero f = refl
  go (suc N) f = cong (f fzero ·ℤ_) (go N (λ k → f (fsuc k)))

∑-perm : (N : ℕ) (π : Fin N ≃ Fin N) (f : Fin N → ℤ) → ∑ N (λ x → f (equivFun π x)) ≡ ∑ N f
∑-perm N π f = subst (λ S → S N (λ x → f (equivFun π x)) ≡ S N f) (sym ∑≡⨀) (S+.⨀-perm N π f)

∏-perm : (N : ℕ) (π : Fin N ≃ Fin N) (f : Fin N → ℤ) → ∏ N (λ x → f (equivFun π x)) ≡ ∏ N f
∏-perm N π f = subst (λ S → S N (λ x → f (equivFun π x)) ≡ S N f) (sym ∏≡⨀) (P·.⨀-perm N π f)

∑-enum : {X : Type} (N : ℕ) (e₁ e₂ : Fin N ≃ X) (f : X → ℤ)
  → ∑ N (λ k → f (equivFun e₂ k)) ≡ ∑ N (λ k → f (equivFun e₁ k))
∑-enum N e₁ e₂ f = subst (λ S → S N (λ k → f (equivFun e₂ k)) ≡ S N (λ k → f (equivFun e₁ k)))
  (sym ∑≡⨀) (S+.⨀-enum N e₁ e₂ f)

∑-fubini : (N K : ℕ) (h : Fin N → Fin K → ℤ)
  → ∑ N (λ a → ∑ K (λ b → h a b)) ≡ ∑ K (λ b → ∑ N (λ a → h a b))
∑-fubini N K h = subst (λ S → S N (λ a → S K (λ b → h a b)) ≡ S K (λ b → S N (λ a → h a b)))
  (sym ∑≡⨀) (S+.⨀-fubini N K h)

∑-· : (a b : ℕ) (f : Fin (a · b) → ℤ) → ∑ (a · b) f ≡ ∑ a (λ i → ∑ b (λ j → f (fpair a b i j)))
∑-· a b f = subst (λ S → S (a · b) f ≡ S a (λ i → S b (λ j → f (fpair a b i j)))) (sym ∑≡⨀) (S+.⨀-· a b f)

∏-hom : (N : ℕ) (f g : Fin N → ℤ) → ∏ N (λ k → f k ·ℤ g k) ≡ ∏ N f ·ℤ ∏ N g
∏-hom N f g = subst (λ S → S N (λ k → f k ·ℤ g k) ≡ S N f ·ℤ S N g) (sym ∏≡⨀) (P·.⨀-hom N f g)

∑-ext : (N : ℕ) (f g : Fin N → ℤ) → ((k : Fin N) → f k ≡ g k) → ∑ N f ≡ ∑ N g
∑-ext N f g h = cong (∑ N) (funExt h)

∑-scalL : (N : ℕ) (c : ℤ) (f : Fin N → ℤ) → c ·ℤ ∑ N f ≡ ∑ N (λ k → c ·ℤ f k)
∑-scalL zero c f = Z.·AnnihilR c
∑-scalL (suc N) c f = Z.·DistR+ c _ _ ∙ cong (c ·ℤ f fzero +ℤ_) (∑-scalL N c (λ k → f (fsuc k)))

∑-scalR : (N : ℕ) (c : ℤ) (f : Fin N → ℤ) → ∑ N f ·ℤ c ≡ ∑ N (λ k → f k ·ℤ c)
∑-scalR N c f = Z.·Comm _ c ∙ ∑-scalL N c f ∙ ∑-ext N _ _ (λ k → Z.·Comm c (f k))

∑-neg : (N : ℕ) (f : Fin N → ℤ) → ∑ N (λ k → Z.- f k) ≡ Z.- ∑ N f
∑-neg zero f = refl
∑-neg (suc N) f = cong (Z.- f fzero +ℤ_) (∑-neg N (λ k → f (fsuc k))) ∙ sym (Z.-Dist+ (f fzero) (∑ N (λ k → f (fsuc k))))

-- x ≡ -x only for x ≡ 0
selfNeg→0 : (x : ℤ) → x ≡ Z.- x → x ≡ 𝟘
selfNeg→0 (Z.pos zero) p = refl
selfNeg→0 (Z.pos (suc n)) p = Em.rec (Z.posNotnegsuc (suc n) n p)
selfNeg→0 (Z.negsuc n) p = Em.rec (Z.negsucNotpos n (suc n) p)

----------------------------------------------------------------------------
-- (2) reindexing the sum over Sₙ

module _ {n : ℕ} where

  ∑Perm-ext : (f g : Perm n → ℤ) → ((σ : Perm n) → f σ ≡ g σ) → ∑Perm n f ≡ ∑Perm n g
  ∑Perm-ext f g h = cong (∑Perm n) (funExt h)

  ∑Perm-perm : (φ : Perm n ≃ Perm n) (f : Perm n → ℤ) → ∑Perm n (λ σ → f (equivFun φ σ)) ≡ ∑Perm n f
  ∑Perm-perm φ f = ∑-enum (n !) (enum n) (compEquiv (enum n) φ) f

  ∑Perm-scalL : (c : ℤ) (f : Perm n → ℤ) → ∑Perm n (λ σ → c ·ℤ f σ) ≡ c ·ℤ ∑Perm n f
  ∑Perm-scalL c f = sym (∑-scalL (n !) c _)

  ∑Perm-scalR : (c : ℤ) (f : Perm n → ℤ) → ∑Perm n (λ σ → f σ ·ℤ c) ≡ ∑Perm n f ·ℤ c
  ∑Perm-scalR c f = sym (∑-scalR (n !) c _)

  ∑Perm-neg : (f : Perm n → ℤ) → ∑Perm n (λ σ → Z.- f σ) ≡ Z.- ∑Perm n f
  ∑Perm-neg f = ∑-neg (n !) _

  -- σ ↦ σ ∘ τ and σ ↦ σ⁻¹ are bijections of Sₙ
  rmulE : Perm n → Perm n ≃ Perm n
  rmulE τ = isoToEquiv (iso (λ σ → compEquiv τ σ) (λ σ → compEquiv (invEquiv τ) σ)
    (λ σ → equivEq (funExt λ x → cong (equivFun σ) (retEq τ x)))
    (λ σ → equivEq (funExt λ x → cong (equivFun σ) (secEq τ x))))

  invE : Perm n ≃ Perm n
  invE = isoToEquiv (iso invEquiv invEquiv (λ σ → equivEq refl) (λ σ → equivEq refl))

-- inserting: Perm (suc n) ≃ Fin (suc n) × Perm n
module _ {n : ℕ} where

  liftF : Perm n → Fin (suc n) → Fin (suc n)
  liftF h (inl tt) = inl tt
  liftF h (inr j) = inr (equivFun h j)

  liftE : Perm n → Perm (suc n)
  liftE h = isoToEquiv (iso (liftF h) (liftF (invEquiv h)) sec ret)
    where
    sec : (x : Fin (suc n)) → liftF h (liftF (invEquiv h) x) ≡ x
    sec (inl tt) = refl
    sec (inr j) = cong inr (secEq h j)
    ret : (x : Fin (suc n)) → liftF (invEquiv h) (liftF h x) ≡ x
    ret (inl tt) = refl
    ret (inr j) = cong inr (retEq h j)

  -- Θ (k , h) = (0 k) ∘ (id ⊎ h): sends 0 to k
  Θ : Fin (suc n) × Perm n → Perm (suc n)
  Θ (k , h) = compEquiv (liftE h) (swap0E k)

  private
    Θ⁻ : Perm (suc n) → Fin (suc n) × Perm n
    Θ⁻ σ = equivFun σ fzero , restrictE (compEquiv σ (swap0E (equivFun σ fzero))) (swap0-self (equivFun σ fzero))

    sec : (σ : Perm (suc n)) → Θ (Θ⁻ σ) ≡ σ
    sec σ = equivEq (funExt pt)
      where
      k = equivFun σ fzero
      E = compEquiv σ (swap0E k)
      pt : (x : Fin (suc n)) → equivFun (Θ (Θ⁻ σ)) x ≡ equivFun σ x
      pt (inl tt) = swap0-0 k
      pt (inr j) = cong (swap0 k) (resF-eq E (swap0-self k) j) ∙ swap0-invol k (equivFun σ (fsuc j))

    ret : (p : Fin (suc n) × Perm n) → Θ⁻ (Θ p) ≡ p
    ret (k , h) = ΣPathP (swap0-0 k , equivEq (funExt λ j → fsuc-inj (resF-eq E E0 j ∙ q j)))
      where
      σ = Θ (k , h)
      E = compEquiv σ (swap0E (equivFun σ fzero))
      E0 = swap0-self (equivFun σ fzero)
      q : (j : Fin n) → swap0 (equivFun σ fzero) (equivFun σ (fsuc j)) ≡ fsuc (equivFun h j)
      q j = cong (λ z → swap0 z (equivFun σ (fsuc j))) (swap0-0 k) ∙ swap0-invol k (fsuc (equivFun h j))

  ΘE : (Fin (suc n) × Perm n) ≃ Perm (suc n)
  ΘE = isoToEquiv (iso Θ Θ⁻ sec ret)

  Θ-fun : (k : Fin (suc n)) (h : Perm n) (x : Fin (suc n)) → equivFun (Θ (k , h)) x ≡ swap0 k (liftF h x)
  Θ-fun k h x = refl

-- the sum over S_{n+1} as a double sum
∑Perm-rec : (n : ℕ) (G : Perm (suc n) → ℤ)
  → ∑Perm (suc n) G ≡ ∑ (suc n) (λ k → ∑Perm n (λ h → G (Θ (k , h))))
∑Perm-rec n G =
    sym (∑-enum (suc n · (n !)) (enum (suc n)) e₂ G)
  ∙ ∑-· (suc n) (n !) (λ x → G (equivFun e₂ x))
  ∙ ∑-ext (suc n) _ _ (λ k → ∑-ext (n !) _ _ (λ j →
      cong (λ p → G (Θ (fst p , equivFun (enum n) (snd p)))) (retEq (pairE (suc n) (n !)) (k , j))))
  where
  e₂ : Fin (suc n · (n !)) ≃ Perm (suc n)
  e₂ = compEquiv (invEquiv (pairE (suc n) (n !))) (compEquiv (≃-× (idEquiv _) (enum n)) ΘE)

----------------------------------------------------------------------------
-- (3) the determinant for all matrices

module _ {n : ℕ} where

  private
    ·-lcommℤ : (a b c : ℤ) → a ·ℤ (b ·ℤ c) ≡ b ·ℤ (a ·ℤ c)
    ·-lcommℤ a b c = Z.·Assoc a b c ∙ cong (_·ℤ c) (Z.·Comm a b) ∙ sym (Z.·Assoc b a c)

  -- det Aᵀ = det A
  det-transpose : (A : Mat n) → det (A ᵀ) ≡ det A
  det-transpose A =
      ∑Perm-ext _ _ (λ τ → cong₂ _·ℤ_ (cong signB (sym (sgn-inv τ))) (prodT τ))
    ∙ ∑Perm-perm invE V
    where
    V : Perm n → ℤ
    V τ = signℤ τ ·ℤ ∏ n (λ i → A i (equivFun τ i))
    prodT : (τ : Perm n) → ∏ n (λ i → A (equivFun τ i) i) ≡ ∏ n (λ i → A i (invEq τ i))
    prodT τ = cong (∏ n) (funExt λ i → cong (A (equivFun τ i)) (sym (retEq τ i)))
            ∙ ∏-perm n τ (λ i → A i (invEq τ i))

  -- selecting rows: (rowSel B g) i = row g i of B
  rowSel : Mat n → (Fin n → Fin n) → Mat n
  rowSel B g i j = B (g i) j

  -- permuting the rows multiplies det by the sign
  det-rows-perm : (B : Mat n) (ρ : Perm n) → det (rowSel B (equivFun ρ)) ≡ signℤ ρ ·ℤ det B
  det-rows-perm B ρ =
      ∑Perm-ext _ _ (λ σ → cong₂ _·ℤ_ (cong signℤ (sym (back σ))) (prodR σ))
    ∙ ∑Perm-perm (rmulE (invEquiv ρ)) U
    ∙ ∑Perm-ext _ _ (λ τ → cong (_·ℤ PB τ)
                              (cong signB (sgn-comp τ ρ) ∙ signB-⊕ (sgn τ) (sgn ρ) ∙ Z.·Comm (signℤ τ) (signℤ ρ))
                          ∙ sym (Z.·Assoc (signℤ ρ) (signℤ τ) (PB τ)))
    ∙ ∑Perm-scalL {n} (signℤ ρ) (λ τ → signℤ τ ·ℤ PB τ)
    where
    PB : Perm n → ℤ
    PB τ = ∏ n (λ i → B i (equivFun τ i))
    U : Perm n → ℤ
    U τ = signℤ (compEquiv ρ τ) ·ℤ PB τ
    back : (σ : Perm n) → compEquiv ρ (compEquiv (invEquiv ρ) σ) ≡ σ
    back σ = equivEq (funExt λ x → cong (equivFun σ) (retEq ρ x))
    prodR : (σ : Perm n) → ∏ n (λ i → B (equivFun ρ i) (equivFun σ i))
                         ≡ ∏ n (λ i → B i (equivFun σ (invEq ρ i)))
    prodR σ = cong (∏ n) (funExt λ i → cong (λ z → B (equivFun ρ i) (equivFun σ z)) (sym (retEq ρ i)))
            ∙ ∏-perm n ρ (λ i → B i (equivFun σ (invEq ρ i)))

  -- the transposition (i j), for i ≠ j, from Stage 14
  module _ (i j : Fin n) (ne : ¬ i ≡ j) where
    private
      neℕ : ¬ toℕ i ≡ toℕ j
      neℕ p = ne (toℕ-injective p)

    tij : Perm n
    tij = trE (toℕ i) (toℕ j) (toℕ<n i) (toℕ<n j) neℕ

    tij-odd : sgn tij ≡ true
    tij-odd = trE-odd (toℕ i) (toℕ j) (toℕ<n i) (toℕ<n j) neℕ

    tij-fix : {X : Type} (g : Fin n → X) → g i ≡ g j → (x : Fin n) → g (equivFun tij x) ≡ g x
    tij-fix g p x = go (discreteℕ (toℕ x) (toℕ i)) (discreteℕ (toℕ x) (toℕ j))
      where
      tℕ : toℕ (equivFun tij x) ≡ swapℕ (toℕ i) (toℕ j) (toℕ x)
      tℕ = toℕ-trF (toℕ i) (toℕ j) (toℕ<n i) (toℕ<n j) x
      go : Dec (toℕ x ≡ toℕ i) → Dec (toℕ x ≡ toℕ j) → g (equivFun tij x) ≡ g x
      go (yes q) _ = cong g (toℕ-injective (tℕ ∙ cong (swapℕ (toℕ i) (toℕ j)) q ∙ swapℕ-a (toℕ i) (toℕ j)))
                   ∙ sym p ∙ cong g (toℕ-injective (sym q))
      go (no _) (yes q) = cong g (toℕ-injective (tℕ ∙ cong (swapℕ (toℕ i) (toℕ j)) q ∙ swapℕ-b (toℕ i) (toℕ j) neℕ))
                   ∙ p ∙ cong g (toℕ-injective (sym q))
      go (no q₁) (no q₂) = cong g (toℕ-injective (tℕ ∙ swapℕ-other (toℕ i) (toℕ j) (toℕ x) q₁ q₂))

  private
    signB-not : (b : Bool) → signB (not b) ≡ Z.- signB b
    signB-not false = refl
    signB-not true = refl

  -- alternating: two equal rows make det vanish
  det-equal-rows : (B : Mat n) (g : Fin n → Fin n) (i j : Fin n) → ¬ i ≡ j → g i ≡ g j
    → det (rowSel B g) ≡ 𝟘
  det-equal-rows B g i j ne p = selfNeg→0 _
    ( sym (∑Perm-perm (rmulE t) T)
    ∙ ∑Perm-ext _ _ flipS
    ∙ ∑Perm-neg T)
    where
    t = tij i j ne
    T : Perm n → ℤ
    T σ = signℤ σ ·ℤ ∏ n (λ l → B (g l) (equivFun σ l))
    flipS : (σ : Perm n) → T (compEquiv t σ) ≡ Z.- T σ
    flipS σ = cong₂ _·ℤ_
        (cong signB (sgn-comp σ t ∙ cong (sgn σ ⊕_) (tij-odd i j ne) ∙ ⊕-true (sgn σ)) ∙ signB-not (sgn σ))
        (cong (∏ n) (funExt λ l → cong (λ r → B r (equivFun σ (equivFun t l))) (sym (tij-fix i j ne g p l)))
         ∙ ∏-perm n t (λ l → B (g l) (equivFun σ l)))
      ∙ sym (Z.-DistL· (signℤ σ) (∏ n (λ l → B (g l) (equivFun σ l))))

----------------------------------------------------------------------------
-- (3b) sums over all functions Fin n → Fin m

consF : {n m : ℕ} → Fin m → (Fin n → Fin m) → Fin (suc n) → Fin m
consF k g (inl tt) = k
consF k g (inr i) = g i

emptyF : {m : ℕ} → Fin 0 → Fin m
emptyF ()

SumFun : (n m : ℕ) → ((Fin n → Fin m) → ℤ) → ℤ
SumFun zero m F = F emptyF
SumFun (suc n) m F = ∑ m (λ k → SumFun n m (λ g → F (consF k g)))

SumFun-ext : (n m : ℕ) (F G : (Fin n → Fin m) → ℤ) → ((g : Fin n → Fin m) → F g ≡ G g)
  → SumFun n m F ≡ SumFun n m G
SumFun-ext n m F G h = cong (SumFun n m) (funExt h)

SumFun-zero : (n m : ℕ) (F : (Fin n → Fin m) → ℤ) → ((g : Fin n → Fin m) → F g ≡ 𝟘) → SumFun n m F ≡ 𝟘
SumFun-zero zero m F h = h emptyF
SumFun-zero (suc n) m F h = ∑-zero m _ (λ k → SumFun-zero n m _ (λ g → h (consF k g)))

SumFun-scal : (n m : ℕ) (c : ℤ) (F : (Fin n → Fin m) → ℤ)
  → c ·ℤ SumFun n m F ≡ SumFun n m (λ g → c ·ℤ F g)
SumFun-scal zero m c F = refl
SumFun-scal (suc n) m c F =
  ∑-scalL m c _ ∙ ∑-ext m _ _ (λ k → SumFun-scal n m c (λ g → F (consF k g)))

-- Fubini against a finite sum
SumFun-∑ : (N n m : ℕ) (H : Fin N → (Fin n → Fin m) → ℤ)
  → ∑ N (λ a → SumFun n m (H a)) ≡ SumFun n m (λ g → ∑ N (λ a → H a g))
SumFun-∑ N zero m H = refl
SumFun-∑ N (suc n) m H =
    ∑-fubini N m (λ a k → SumFun n m (λ g → H a (consF k g)))
  ∙ ∑-ext m _ _ (λ k → SumFun-∑ N n m (λ a g → H a (consF k g)))

-- a product of sums is a sum over choice functions
prod-sum : (n m : ℕ) (h : Fin n → Fin m → ℤ)
  → ∏ n (λ i → ∑ m (h i)) ≡ SumFun n m (λ g → ∏ n (λ i → h i (g i)))
prod-sum zero m h = refl
prod-sum (suc n) m h =
    cong (∑ m (h fzero) ·ℤ_) (prod-sum n m (λ i → h (fsuc i)))
  ∙ ∑-scalR m _ (h fzero)
  ∙ ∑-ext m _ _ (λ k → SumFun-scal n m (h fzero k) (λ g → ∏ n (λ i → h (fsuc i) (g i))))

-- functions that hit k contribute nothing: sum over functions into Fin (suc m) ∖ {k}
SumFun-avoid : (n m : ℕ) (k : Fin (suc m)) (F : (Fin n → Fin (suc m)) → ℤ)
  → ((g : Fin n → Fin (suc m)) (i : Fin n) → g i ≡ k → F g ≡ 𝟘)
  → SumFun n (suc m) F ≡ SumFun n m (λ g → F (λ i → swap0 k (fsuc (g i))))
SumFun-avoid zero m k F h = cong F (funExt λ ())
SumFun-avoid (suc n) m k F h =
    sym (∑-perm (suc m) (swap0E k) T)
  ∙ cong (_+ℤ ∑ m (λ c → T (swap0 k (fsuc c))))
      (SumFun-zero n (suc m) _ (λ g → h (consF (swap0 k fzero) g) fzero (swap0-0 k)))
  ∙ sym (Z.pos0+ _)
  ∙ ∑-ext m _ _ (λ c →
      SumFun-avoid n m k (λ g → F (consF (swap0 k (fsuc c)) g)) (λ g i p → h _ (fsuc i) p)
    ∙ SumFun-ext n m _ _ (λ g' → cong F (funExt (pt c g'))))
  where
  T : Fin (suc m) → ℤ
  T c = SumFun n (suc m) (λ g → F (consF c g))
  pt : (c : Fin m) (g' : Fin n → Fin m) (x : Fin (suc n))
    → consF (swap0 k (fsuc c)) (λ i → swap0 k (fsuc (g' i))) x ≡ swap0 k (fsuc (consF c g' x))
  pt c g' (inl tt) = refl
  pt c g' (inr i) = refl

-- a sum over all endofunctions, of a term vanishing off the injective ones, is a sum over Sₙ
SumFun-inj : (n : ℕ) (F : (Fin n → Fin n) → ℤ)
  → ((g : Fin n → Fin n) (i j : Fin n) → ¬ i ≡ j → g i ≡ g j → F g ≡ 𝟘)
  → SumFun n n F ≡ ∑Perm n (λ σ → F (equivFun σ))
SumFun-inj zero F h = cong F (funExt λ ())
SumFun-inj (suc n) F h =
    ∑-ext (suc n) _ _ (λ k →
        SumFun-avoid n n k (λ g → F (consF k g))
          (λ g i p → h (consF k g) fzero (fsuc i) fzero≢fsuc' (sym p))
      ∙ SumFun-inj n (λ g' → F (consF k (λ i → swap0 k (fsuc (g' i)))))
          (λ g' i j ne q → h _ (fsuc i) (fsuc j) (λ r → ne (fsuc-inj r))
                              (cong (λ z → swap0 k (fsuc z)) q))
      ∙ ∑Perm-ext _ _ (λ ρ → cong F (funExt (pt k ρ))))
  ∙ sym (∑Perm-rec n (λ σ → F (equivFun σ)))
  where
  pt : (k : Fin (suc n)) (ρ : Perm n) (x : Fin (suc n))
    → consF k (λ i → swap0 k (fsuc (equivFun ρ i))) x ≡ equivFun (Θ (k , ρ)) x
  pt k ρ (inl tt) = sym (swap0-0 k)
  pt k ρ (inr i) = refl

-- det (A B) = det A · det B
module _ {n : ℕ} where

  det-mult : (A B : Mat n) → det (A ·ₘ B) ≡ det A ·ℤ det B
  det-mult A B =
      ∑Perm-ext _ _ (λ σ →
          cong (signℤ σ ·ℤ_) (prod-sum n n (λ i k → A i k ·ℤ B k (equivFun σ i)))
        ∙ SumFun-scal n n (signℤ σ) _
        ∙ SumFun-ext n n _ _ (λ g → cong (signℤ σ ·ℤ_) (∏-hom n (λ i → A i (g i)) (λ i → B (g i) (equivFun σ i)))
                                  ∙ lcomm (signℤ σ) (PA g) (∏ n (λ i → B (g i) (equivFun σ i)))))
    ∙ SumFun-∑ (n !) n n _
    ∙ SumFun-ext n n _ _ (λ g → ∑-ext (n !) _ _ (λ _ → refl) ∙ sym (∑-scalL (n !) (PA g) _))
    ∙ SumFun-inj n (λ g → PA g ·ℤ det (rowSel B g))
        (λ g i j ne p → cong (PA g ·ℤ_) (det-equal-rows B g i j ne p) ∙ Z.·AnnihilR (PA g))
    ∙ ∑Perm-ext _ _ (λ ρ → cong (PA (equivFun ρ) ·ℤ_) (det-rows-perm B ρ)
                          ∙ lcomm (PA (equivFun ρ)) (signℤ ρ) (det B) ∙ Z.·Assoc (signℤ ρ) (PA (equivFun ρ)) (det B))
    ∙ ∑Perm-scalR {n} (det B) (λ ρ → signℤ ρ ·ℤ PA (equivFun ρ))
    where
    PA : (Fin n → Fin n) → ℤ
    PA g = ∏ n (λ i → A i (g i))
    lcomm : (a b c : ℤ) → a ·ℤ (b ·ℤ c) ≡ b ·ℤ (a ·ℤ c)
    lcomm a b c = Z.·Assoc a b c ∙ cong (_·ℤ c) (Z.·Comm a b) ∙ sym (Z.·Assoc b a c)

----------------------------------------------------------------------------
-- (4) Sₙ / Aₙ ≅ ℤ/2 as groups

private
  _·B_ : Bool → Bool → Bool
  _·B_ = GroupStr._·_ (snd BoolGroup)

  not⊕ : (a b : Bool) → not (a ⊕ b) ≡ not a ·B not b
  not⊕ false false = refl
  not⊕ false true = refl
  not⊕ true false = refl
  not⊕ true true = refl

module _ {m : ℕ} where
  private
    N : ℕ
    N = suc (suc m)

  sgnHom : GroupHom (SymGroup N) BoolGroup
  sgnHom = (λ σ → not (sgn σ)) , makeIsGroupHom (λ σ τ →
    cong not (sgn-comp τ σ ∙ ⊕-comm (sgn τ) (sgn σ)) ∙ not⊕ (sgn σ) (sgn τ))

  ker≃Alt : (σ : Perm N) → (not (sgn σ) ≡ true) ≃ (sgn σ ≡ false)
  ker≃Alt σ = propBiimpl→Equiv (isSetBool _ _) (isSetBool _ _)
    (λ p → sym (notnot (sgn σ)) ∙ cong not p)
    (λ p → cong not p)

  sgnHom-surj : isSurjective sgnHom
  sgnHom-surj b = ∣ sgnRep (not b) , cong not (sgn-sgnRep (not b)) ∙ notnot b ∣₁

  private
    Q : Group ℓ-zero
    Q = SymGroup N / kerNormalSubgroup sgnHom

    sgn-rel : (x y : Perm N) → not (sgn (compEquiv x (invEquiv y))) ≡ true → sgn y ≡ sgn x
    sgn-rel x y r = ⊕≡false (sgn y) (sgn x)
      (cong (_⊕ sgn x) (sym (sgn-inv y)) ∙ sym (sgn-comp (invEquiv y) x) ∙ sym (notnot _) ∙ cong not r)

    sgnQ : ⟨ Q ⟩ → Bool
    sgnQ = SQ.rec isSetBool (λ σ → not (sgn σ)) (λ x y r → cong not (sym (sgn-rel x y r)))

    rep : Bool → ⟨ Q ⟩
    rep b = SQ.[ sgnRep (not b) ]

    rep-rel : (σ : Perm N) → not (sgn (compEquiv (sgnRep (not (not (sgn σ)))) (invEquiv σ))) ≡ true
    rep-rel σ = cong not (sgn-comp (invEquiv σ) ρ ∙ cong₂ _⊕_ (sgn-inv σ) (sgn-sgnRep _ ∙ notnot _) ∙ ⊕-diag (sgn σ))
      where
      ρ = sgnRep (not (not (sgn σ)))

    isoQ : Iso ⟨ Q ⟩ Bool
    Iso.fun isoQ = sgnQ
    Iso.inv isoQ = rep
    Iso.rightInv isoQ b = cong not (sgn-sgnRep (not b)) ∙ notnot b
    Iso.leftInv isoQ = SQ.elimProp (λ _ → SQ.squash/ _ _) (λ σ → SQ.eq/ _ _ (rep-rel σ))

  -- Sₙ / Aₙ ≅ ℤ/2, as groups (the quotient by the kernel of sgnHom)
  S/A≅ℤ/2 : GroupIso (SymGroup N / kerNormalSubgroup sgnHom) BoolGroup
  fst S/A≅ℤ/2 = isoQ
  snd S/A≅ℤ/2 = makeIsGroupHom (SQ.elimProp2 (λ _ _ → isSetBool _ _) (λ σ τ → snd sgnHom .IsGroupHom.pres· σ τ))

  S/A≅ℤ/2-[σ] : (σ : Perm N) → Iso.fun (fst S/A≅ℤ/2) SQ.[ σ ] ≡ not (sgn σ)
  S/A≅ℤ/2-[σ] σ = refl

----------------------------------------------------------------------------
-- (5) |Aₙ| = n! / 2, for n = m + 2

private
  notT≃ : (b : Bool) → Bool→Type (not b) ≃ (b ≡ false)
  notT≃ false = propBiimpl→Equiv isPropUnit (isSetBool _ _) (λ _ → refl) (λ _ → tt)
  notT≃ true = propBiimpl→Equiv Em.isProp⊥ (isSetBool _ _) Em.rec (λ p → Em.rec (true≢false p))

module _ {m : ℕ} where
  private
    N : ℕ
    N = suc (suc m)

  -- the number of even permutations, counted through the enumeration
  altCount : ℕ
  altCount = trueCount {N !} (λ x → not (sgn (equivFun (enum N) x)))

  Alt≃Fin : Alt {N} ≃ Fin altCount
  Alt≃Fin = compEquiv
    (invEquiv (Σ-cong-equiv (enum N) (λ x → notT≃ (sgn (equivFun (enum N) x)))))
    (SumFinSub≃ (N !) (λ x → not (sgn (equivFun (enum N) x))))

  card-Alt : altCount + altCount ≡ N !
  card-Alt = sym (Fin-inj' (N !) (altCount + altCount)
    (compEquiv (enum N) (compEquiv (Perm≃Alt⊎Alt {m})
      (compEquiv (⊎-equiv Alt≃Fin Alt≃Fin) (sumE altCount altCount)))))

