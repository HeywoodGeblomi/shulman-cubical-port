{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 1 of the symmetry-invariant sort spec: sorting = trivializing BAut.

  * isContrLinBAut : isContr (Σ[ Z ∈ BAut (Fin n) ] LinOrd ⟨ Z ⟩)
    the type of n-element types with a (prop-valued, total) linear order
    is contractible, with centre (Fin n , ∣ refl ∣₁ , standard ≤).
  * sort Z T : ⟨ Z ⟩ ≃ Fin n, the canonical order-preserving equivalence,
    defined constructively: order isomorphisms into (Fin n , ≤) form a
    proposition (rigid), so PropTrunc.rec on the witness ∥ ⟨ Z ⟩ ≃ Fin n ∥₁
    (via BAut≃TypeEqvTo) extracts it; no choice is used.

Fin is Cubical.Data.SumFin (Fin (suc k) = ⊤ ⊎ Fin k), which is equivalent
to Cubical.Data.Fin.Fin by SumFin≃Fin.

-}
module SortSpec.Stage1 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
open ⊥ using (⊥)
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)

open import Cubical.Relation.Nullary
open import Cubical.Relation.Binary.Order.Toset

open import SortSpec.BAut

private
  variable
    n : ℕ

----------------------------------------------------------------------------
-- Linear orders and order-preserving equivalences

-- A linear order on A: prop-valued, reflexive, transitive, antisymmetric,
-- total (∥ x ≤ y ⊎ y ≤ x ∥₁) relation on a set, i.e. the library's Toset.
LinOrd : Type → Type₁
LinOrd A = TosetStr ℓ-zero A

Le : (P : Toset ℓ-zero ℓ-zero) → ⟨ P ⟩ → ⟨ P ⟩ → Type
Le P = TosetStr._≤_ (snd P)

isPropLe : (P : Toset ℓ-zero ℓ-zero) (x y : ⟨ P ⟩) → isProp (Le P x y)
isPropLe P = TosetStr.is-prop-valued (snd P)

-- order-preserving equivalences (this is TosetEquiv, unwrapped)
_≃ₒ_ : Toset ℓ-zero ℓ-zero → Toset ℓ-zero ℓ-zero → Type
P ≃ₒ S = Σ[ e ∈ ⟨ P ⟩ ≃ ⟨ S ⟩ ] ((x y : ⟨ P ⟩) → Le P x y ≃ Le S (equivFun e x) (equivFun e y))

toTosetEquiv : {P S : Toset ℓ-zero ℓ-zero} → P ≃ₒ S → TosetEquiv P S
toTosetEquiv (e , p) = e , istosetequiv p

invOrd : {P S : Toset ℓ-zero ℓ-zero} → P ≃ₒ S → S ≃ₒ P
invOrd {P} {S} (e , p) = invEquiv e , λ x y →
  invEquiv (compEquiv (p (invEq e x) (invEq e y))
                      (pathToEquiv (λ i → Le S (secEq e x i) (secEq e y i))))

----------------------------------------------------------------------------
-- The standard order on Fin n

_≤F_ : Fin n → Fin n → Type
x ≤F y = toℕ x ≤ toℕ y

isTosetStd : IsToset (_≤F_ {n})
isTosetStd = istoset isSetFin (λ _ _ → isProp≤) (λ _ → ≤-refl) (λ _ _ _ → ≤-trans)
  (λ _ _ a b → toℕ-injective (≤-antisym a b))
  (λ x y → ∣ ⊎.map (idfun _) <-weaken (splitℕ-≤ (toℕ x) (toℕ y)) ∣₁)

stdOrd : LinOrd (Fin n)
stdOrd = tosetstr _≤F_ isTosetStd

FinToset : ℕ → Toset ℓ-zero ℓ-zero
FinToset n = Fin n , stdOrd

----------------------------------------------------------------------------
-- Rigidity: order isomorphisms into (Fin n , ≤) form a proposition

toℕ<n : (x : Fin n) → toℕ x < n
toℕ<n {suc n} (inl tt) = suc-≤-suc zero-≤
toℕ<n {suc n} (inr x) = suc-≤-suc (toℕ<n x)

elemAt : (m : ℕ) → m < n → Σ[ y ∈ Fin n ] toℕ y ≡ m
elemAt {zero} m p = ⊥.rec (¬-<-zero p)
elemAt {suc n} zero p = inl tt , refl
elemAt {suc n} (suc m) p = inr (fst r) , cong suc (snd r)
  where r = elemAt {n} m (pred-≤-pred p)

-- a strictly monotone endomap of Fin n is inflationary
module _ (h : Fin n → Fin n)
         (hmono : (x y : Fin n) → toℕ x < toℕ y → toℕ (h x) < toℕ (h y)) where

  private
    infl' : (m : ℕ) (x : Fin n) → toℕ x ≡ m → m ≤ toℕ (h x)
    infl' zero x _ = zero-≤
    infl' (suc m) x p = ≤<-trans (infl' m (fst r) (snd r))
                                 (hmono (fst r) x (subst2 _<_ (sym (snd r)) (sym p) ≤-refl))
      where r = elemAt {n} m (<-trans (subst (m <_) (sym p) ≤-refl) (toℕ<n x))

  inflationary : (x : Fin n) → toℕ x ≤ toℕ (h x)
  inflationary x = infl' _ x refl

-- a monotone injection is strictly monotone
strictMono : (f : Fin n → Fin n) → (∀ x y → f x ≡ f y → x ≡ y)
  → (∀ x y → x ≤F y → f x ≤F f y)
  → ∀ x y → toℕ x < toℕ y → toℕ (f x) < toℕ (f y)
strictMono f inj mon x y hlt =
  ⊎.rec (idfun _)
    (λ heq → ⊥.rec (¬m<m (subst (λ z → toℕ x < toℕ z) (sym (inj x y (toℕ-injective heq))) hlt)))
    (≤-split (mon x y (<-weaken hlt)))

-- an order automorphism of (Fin n , ≤) is the identity
autId : (f f' : Fin n → Fin n)
  → (∀ x → f' (f x) ≡ x) → (∀ x → f (f' x) ≡ x)
  → (∀ x y → x ≤F y → f x ≤F f y) → (∀ x y → x ≤F y → f' x ≤F f' y)
  → ∀ x → f x ≡ x
autId f f' ret sec fm f'm x = toℕ-injective (≤-antisym a b)
  where
  injf : ∀ x y → f x ≡ f y → x ≡ y
  injf x y p = sym (ret x) ∙ cong f' p ∙ ret y
  injf' : ∀ x y → f' x ≡ f' y → x ≡ y
  injf' x y p = sym (sec x) ∙ cong f p ∙ sec y
  b : toℕ x ≤ toℕ (f x)
  b = inflationary f (strictMono f injf fm) x
  a : toℕ (f x) ≤ toℕ x
  a = subst (λ z → toℕ (f x) ≤ toℕ z) (ret x) (inflationary f' (strictMono f' injf' f'm) (f x))

rigid : (P : Toset ℓ-zero ℓ-zero) → isProp (P ≃ₒ FinToset n)
rigid {n} P (e₁ , p₁) (e₂ , p₂) =
  Σ≡Prop (λ e → isPropΠ2 λ x y → isOfHLevel≃ 1 (isPropLe P x y) isProp≤)
         (equivEq (funExt pt))
  where
  f f' : Fin n → Fin n
  f x = equivFun e₂ (invEq e₁ x)
  f' x = equivFun e₁ (invEq e₂ x)
  ret : ∀ x → f' (f x) ≡ x
  ret x = cong (equivFun e₁) (retEq e₂ _) ∙ secEq e₁ x
  sec : ∀ x → f (f' x) ≡ x
  sec x = cong (equivFun e₂) (retEq e₁ _) ∙ secEq e₂ x
  fm : ∀ x y → x ≤F y → f x ≤F f y
  fm x y le = equivFun (p₂ _ _) (invEq (p₁ _ _)
                (subst2 _≤F_ (sym (secEq e₁ x)) (sym (secEq e₁ y)) le))
  f'm : ∀ x y → x ≤F y → f' x ≤F f' y
  f'm x y le = equivFun (p₁ _ _) (invEq (p₂ _ _)
                (subst2 _≤F_ (sym (secEq e₂ x)) (sym (secEq e₂ y)) le))
  pt : (x : ⟨ P ⟩) → equivFun e₁ x ≡ equivFun e₂ x
  pt x = sym (cong (equivFun e₂) (sym (retEq e₁ x)) ∙ autId f f' ret sec fm f'm (equivFun e₁ x))

----------------------------------------------------------------------------
-- Decidability of a linear order on a discrete type

module _ {A : Type} (T : LinOrd A) (dA : Discrete A) where
  open TosetStr T renaming (_≤_ to _⊑_)

  tot⊎ : (x y : A) → (x ⊑ y) ⊎.⊎ (y ⊑ x)
  tot⊎ x y = go (dA x y)
    where
    go : Dec (x ≡ y) → (x ⊑ y) ⊎.⊎ (y ⊑ x)
    go (yes p) = ⊎.inl (subst (x ⊑_) p (is-refl x))
    go (no ¬p) = PT.rec (isProp⊎ (is-prop-valued x y) (is-prop-valued y x)
                                 (λ a b → ¬p (is-antisym x y a b)))
                        (idfun _) (is-total x y)

  decLe : (x y : A) → Dec (x ⊑ y)
  decLe x y = go (tot⊎ x y) (dA x y)
    where
    go : (x ⊑ y) ⊎.⊎ (y ⊑ x) → Dec (x ≡ y) → Dec (x ⊑ y)
    go (⊎.inl a) _ = yes a
    go (⊎.inr b) (yes p) = yes (subst (x ⊑_) p (is-refl x))
    go (⊎.inr b) (no ¬p) = no (λ a → ¬p (is-antisym x y a b))

isPropDiscrete : {A : Type} → isProp (Discrete A)
isPropDiscrete d d' = funExt λ x → funExt λ y → isPropDec (Discrete→isSet d x y) (d x y) (d' x y)

-- the carrier of a point of BAut (Fin n) is discrete (descended through ∥_∥₁)
discreteBAut : (Z : BAut (Fin n)) → Discrete ⟨ Z ⟩
discreteBAut Z = PT.rec isPropDiscrete (λ p → subst Discrete (sym p) discreteFin) (snd Z)

decLeBAut : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (x y : ⟨ Z ⟩) → Dec (TosetStr._≤_ T x y)
decLeBAut Z T = decLe T (discreteBAut Z)

----------------------------------------------------------------------------
-- Existence: every linear order on an n-element type is isomorphic to Fin n

-- minimum of a total preorder on Fin (suc m)
minFin : (m : ℕ) (R : Fin (suc m) → Fin (suc m) → Type)
  → (∀ x → R x x) → (∀ x y z → R x y → R y z → R x z) → (∀ x y → R x y ⊎.⊎ R y x)
  → Σ[ μ ∈ Fin (suc m) ] (∀ x → R μ x)
minFin zero R rf tr t = inl tt , λ { (inl tt) → rf (inl tt) }
minFin (suc m) R rf tr t = go (t (inl tt) (inr (fst IH)))
  where
  IH = minFin m (λ x y → R (inr x) (inr y)) (λ x → rf (inr x))
                (λ x y z → tr (inr x) (inr y) (inr z)) (λ x y → t (inr x) (inr y))
  go : R (inl tt) (inr (fst IH)) ⊎.⊎ R (inr (fst IH)) (inl tt) → Σ[ μ ∈ Fin (suc (suc m)) ] (∀ x → R μ x)
  go (⊎.inl a) = inl tt , λ { (inl tt) → rf (inl tt) ; (inr x) → tr _ _ _ a (snd IH x) }
  go (⊎.inr b) = inr (fst IH) , λ { (inl tt) → b ; (inr x) → snd IH x }

Compl : (X : Type) → X → Type
Compl X a = Σ[ x ∈ X ] ¬ x ≡ a

complEquiv : {X Y : Type} (e : X ≃ Y) (a : X) → Compl X a ≃ Compl Y (equivFun e a)
complEquiv e a = Σ-cong-equiv e λ x →
  propBiimpl→Equiv (isProp¬ _) (isProp¬ _)
    (λ ne q → ne (invEq (congEquiv e) q)) (λ ne q → ne (cong (equivFun e) q))

private
  inl≢inr : {B : Type} {b : B} → ¬ Path (⊤ ⊎.⊎ B) (inl tt) (inr b)
  inl≢inr q = subst (⊎.rec (λ _ → ⊤) (λ _ → ⊥)) q tt

  inrInj : {B : Type} {b b' : B} → Path (⊤ ⊎.⊎ B) (inr b) (inr b') → b ≡ b'
  inrInj {b = b} = cong (⊎.rec (λ _ → b) (idfun _))

-- removing a point from ⊤ ⊎ B leaves B
complUnit⊎ : {B : Type} (dB : Discrete B) (c : ⊤ ⊎.⊎ B) → Compl (⊤ ⊎.⊎ B) c ≃ B
complUnit⊎ {B} dB (inl tt) = isoToEquiv i
  where
  i : Iso (Compl (⊤ ⊎.⊎ B) (inl tt)) B
  Iso.fun i (inl tt , ne) = ⊥.rec (ne refl)
  Iso.fun i (inr b , ne) = b
  Iso.inv i b = inr b , λ q → inl≢inr (sym q)
  Iso.rightInv i b = refl
  Iso.leftInv i (inl tt , ne) = ⊥.rec (ne refl)
  Iso.leftInv i (inr b , ne) = Σ≡Prop (λ _ → isProp¬ _) refl
complUnit⊎ {B} dB (inr b₀) = isoToEquiv i
  where
  inv' : (b : B) → Dec (b ≡ b₀) → Compl (⊤ ⊎.⊎ B) (inr b₀)
  inv' b (yes _) = inl tt , inl≢inr
  inv' b (no ¬p) = inr b , λ q → ¬p (inrInj q)
  fun' : Compl (⊤ ⊎.⊎ B) (inr b₀) → B
  fun' (inl tt , _) = b₀
  fun' (inr b , _) = b
  sec' : (b : B) (d : Dec (b ≡ b₀)) → fun' (inv' b d) ≡ b
  sec' b (yes p) = sym p
  sec' b (no _) = refl
  retl : (d : Dec (b₀ ≡ b₀)) (ne : _) → inv' b₀ d ≡ (inl tt , ne)
  retl (yes _) ne = Σ≡Prop (λ _ → isProp¬ _) refl
  retl (no ¬p) ne = ⊥.rec (¬p refl)
  retr : (b : B) (d : Dec (b ≡ b₀)) (ne : _) → inv' b d ≡ (inr b , ne)
  retr b (yes p) ne = ⊥.rec (ne (cong inr p))
  retr b (no _) ne = Σ≡Prop (λ _ → isProp¬ _) refl
  i : Iso (Compl (⊤ ⊎.⊎ B) (inr b₀)) B
  Iso.fun i = fun'
  Iso.inv i b = inv' b (dB b b₀)
  Iso.rightInv i b = sec' b (dB b b₀)
  Iso.leftInv i (inl tt , ne) = retl (dB b₀ b₀) ne
  Iso.leftInv i (inr b , ne) = retr b (dB b b₀) ne

module Step (m : ℕ)
  (IH : (P : Toset ℓ-zero ℓ-zero) → ⟨ P ⟩ ≃ Fin m → P ≃ₒ FinToset m)
  (A : Type) (T : LinOrd A) (e : A ≃ Fin (suc m)) where
  open TosetStr T renaming (_≤_ to _⊑_)

  dA : Discrete A
  dA x y = mapDec (invEq (congEquiv e)) (λ ¬p q → ¬p (cong (equivFun e) q))
                  (discreteFin (equivFun e x) (equivFun e y))

  minF = minFin m (λ i j → invEq e i ⊑ invEq e j) (λ i → is-refl _)
                  (λ i j k → is-trans _ _ _) (λ i j → tot⊎ T dA _ _)

  μ : A
  μ = invEq e (fst minF)

  isMin : (x : A) → μ ⊑ x
  isMin x = subst (μ ⊑_) (retEq e x) (snd minF (equivFun e x))

  A' : Type
  A' = Compl A μ

  A'≃ : A' ≃ Fin m
  A'≃ = compEquiv (complEquiv e μ) (complUnit⊎ discreteFin (equivFun e μ))

  T' : LinOrd A'
  T' = tosetstr (λ x y → fst x ⊑ fst y)
    (istoset (isSetΣ is-set (λ _ → isProp→isSet (isProp¬ _)))
             (λ x y → is-prop-valued (fst x) (fst y))
             (λ x → is-refl (fst x))
             (λ x y z → is-trans (fst x) (fst y) (fst z))
             (λ x y a b → Σ≡Prop (λ _ → isProp¬ _) (is-antisym (fst x) (fst y) a b))
             (λ x y → is-total (fst x) (fst y)))

  g : (A' , T') ≃ₒ FinToset m
  g = IH (A' , T') A'≃

  F' : (a : A) → Dec (a ≡ μ) → Fin (suc m)
  F' a (yes _) = inl tt
  F' a (no ne) = inr (equivFun (fst g) (a , ne))

  F : A → Fin (suc m)
  F a = F' a (dA a μ)

  G : Fin (suc m) → A
  G (inl tt) = μ
  G (inr k) = fst (invEq (fst g) k)

  secl : (d : Dec (μ ≡ μ)) → F' μ d ≡ inl tt
  secl (yes _) = refl
  secl (no ¬p) = ⊥.rec (¬p refl)

  secr : (k : Fin m) (d : Dec (G (inr k) ≡ μ)) → F' (G (inr k)) d ≡ inr k
  secr k (yes p) = ⊥.rec (snd (invEq (fst g) k) p)
  secr k (no ne) = cong inr (cong (equivFun (fst g)) (Σ≡Prop (λ _ → isProp¬ _) refl)
                             ∙ secEq (fst g) k)

  retH : (a : A) (d : Dec (a ≡ μ)) → G (F' a d) ≡ a
  retH a (yes p) = sym p
  retH a (no ne) = cong fst (retEq (fst g) (a , ne))

  FIso : Iso A (Fin (suc m))
  Iso.fun FIso = F
  Iso.inv FIso = G
  Iso.rightInv FIso (inl tt) = secl (dA μ μ)
  Iso.rightInv FIso (inr k) = secr k (dA (G (inr k)) μ)
  Iso.leftInv FIso a = retH a (dA a μ)

  fwd : (x y : A) (dx : Dec (x ≡ μ)) (dy : Dec (y ≡ μ)) → x ⊑ y → toℕ (F' x dx) ≤ toℕ (F' y dy)
  fwd x y (yes _) dy le = zero-≤
  fwd x y (no nx) (yes py) le = ⊥.rec (nx (is-antisym x μ (subst (x ⊑_) py le) (isMin x)))
  fwd x y (no nx) (no ny) le = suc-≤-suc (equivFun (snd g (x , nx) (y , ny)) le)

  bwd : (x y : A) (dx : Dec (x ≡ μ)) (dy : Dec (y ≡ μ)) → toℕ (F' x dx) ≤ toℕ (F' y dy) → x ⊑ y
  bwd x y (yes px) dy le = subst (_⊑ y) (sym px) (isMin y)
  bwd x y (no nx) (yes py) le = ⊥.rec (¬-<-zero le)
  bwd x y (no nx) (no ny) le = invEq (snd g (x , nx) (y , ny)) (pred-≤-pred le)

  result : (A , T) ≃ₒ FinToset (suc m)
  result = isoToEquiv FIso , λ x y →
    propBiimpl→Equiv (is-prop-valued x y) isProp≤
      (fwd x y (dA x μ) (dA y μ)) (bwd x y (dA x μ) (dA y μ))

exist : (n : ℕ) (P : Toset ℓ-zero ℓ-zero) → ⟨ P ⟩ ≃ Fin n → P ≃ₒ FinToset n
exist zero P e = e , λ x y → ⊥.rec (equivFun e x)
exist (suc m) (A , T) e = Step.result m (exist m) A T e

----------------------------------------------------------------------------
-- Stage 1: the canonical sort, and contractibility

module _ {n : ℕ} where

  -- constructive: PropTrunc.rec into the proposition (Z , T) ≃ₒ Fin n
  sortOrd : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) → (⟨ Z ⟩ , T) ≃ₒ FinToset n
  sortOrd Z T = PT.rec (rigid (⟨ Z ⟩ , T)) (exist n (⟨ Z ⟩ , T))
                       (snd (equivFun BAut≃TypeEqvTo Z))

  sort : (Z : BAut (Fin n)) → LinOrd ⟨ Z ⟩ → ⟨ Z ⟩ ≃ Fin n
  sort Z T = fst (sortOrd Z T)

  -- sort is order-preserving (and reflecting)
  sort-pres : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (x y : ⟨ Z ⟩)
    → TosetStr._≤_ T x y ≃ (equivFun (sort Z T) x ≤F equivFun (sort Z T) y)
  sort-pres Z T = snd (sortOrd Z T)

  -- sort is the unique order-preserving equivalence
  sort-unique : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (e : ⟨ Z ⟩ ≃ Fin n)
    → ((x y : ⟨ Z ⟩) → TosetStr._≤_ T x y ≃ (equivFun e x ≤F equivFun e y))
    → e ≡ sort Z T
  sort-unique Z T e p = cong fst (rigid (⟨ Z ⟩ , T) (e , p) (sortOrd Z T))

  isContrLinBAut : isContr (Σ[ Z ∈ BAut (Fin n) ] LinOrd ⟨ Z ⟩)
  fst isContrLinBAut = baseBAut , stdOrd
  snd isContrLinBAut (Z , T) i =
    (fst (q i) , isProp→PathP (λ i → squash₁ {A = fst (q i) ≡ Fin n}) ∣ refl ∣₁ (snd Z) i)
    , snd (q i)
    where
    q : FinToset n ≡ (⟨ Z ⟩ , T)
    q = equivFun (TosetPath (FinToset n) (⟨ Z ⟩ , T)) (toTosetEquiv {P = FinToset n} {S = ⟨ Z ⟩ , T}
          (invOrd {P = ⟨ Z ⟩ , T} {S = FinToset n} (sortOrd Z T)))

----------------------------------------------------------------------------
-- Sanity check: sort computes. On Fin 3 with the REVERSED order, sort sends
-- 0 ↦ 2, 1 ↦ 1, 2 ↦ 0, and this holds by refl.

_≥F_ : Fin 3 → Fin 3 → Type
x ≥F y = toℕ y ≤ toℕ x

revOrd : LinOrd (Fin 3)
revOrd = tosetstr _≥F_
  (istoset isSetFin (λ _ _ → isProp≤) (λ _ → ≤-refl) (λ _ _ _ a b → ≤-trans b a)
           (λ _ _ a b → toℕ-injective (≤-antisym b a))
           (λ x y → ∣ ⊎.map (idfun _) <-weaken (splitℕ-≤ (toℕ y) (toℕ x)) ∣₁))

sortRev : Fin 3 → Fin 3
sortRev = equivFun (sort baseBAut revOrd)

sortRev-check : Path (Fin 3 × Fin 3 × Fin 3)
                (sortRev fzero , sortRev (fsuc fzero) , sortRev (fsuc (fsuc fzero)))
                (fsuc (fsuc fzero) , fsuc fzero , fzero)
sortRev-check = refl

