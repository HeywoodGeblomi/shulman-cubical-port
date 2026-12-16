{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 17 of the SortSpec library: a constructive starter on ω-cpos and the
Kleene least fixed point theorem.

Constructivity is the point. An ω-cpo here is a poset WITH a chosen operation
⨆ on ω-chains, together with the proof that ⨆ c is the least upper bound of c.
Nothing asserts that a sup merely exists; there is no excluded middle, no choice,
and no impredicativity: chains are indexed by ℕ, so every structure lives at the
universe levels of its carrier and its order.

(1) Posets and ω-chains
      PosetOn ℓ' D      : a proposition-valued order on a set D (reflexive,
                          transitive, antisymmetric)
      Chain P           = Σ c ∶ ℕ → D , (∀ n → c n ⊑ c (suc n))
      chain-+, chain-≤  : c n ⊑ c (k + n),  n ≤ m → c n ⊑ c m

(2) ω-cpos and Scott-continuous maps
      ωCPO ℓ ℓ'         : carrier, order, bottom ⊥ (bot), chain-sup operation ⨆ with
                          ⨆-ub (upper bound) and ⨆-least (least such)
      ⨆-≡, ⨆-const      : sups agree on mutually cofinal chains; ⨆ of a constant chain
      isMonotone, mapChain, isContinuous (monotone and f (⨆ c) ≡ ⨆ (f ∘ c)),
      isPropIsContinuous, continuous-from-⊑ (the ⊑ half suffices),
      id-continuous, ∘-continuous, const-continuous

(3) Kleene's fixed point theorem, for any ω-cpo D
      iterK f n         = fⁿ ⊥ ;  kleeneChain f : Chain
      lfp f             = ⨆ₙ fⁿ(⊥)
      lfp-least         : f monotone, f x ⊑ x → lfp f ⊑ x       (Park induction)
      lfp-post          : f monotone → lfp f ⊑ f (lfp f)
      lfp-fix           : f continuous → f (lfp f) ≡ lfp f
      lfp-leastFix      : f continuous, f x ≡ x → lfp f ⊑ x
      lfp-unique        : any least pre-fixed point of a continuous f is lfp f
      scott-induction   : Q ⊥, Q closed under chain sups, Q x → Q (f x) ⟹ Q (lfp f)

(4) Instances and a no-go
      Πωcpo X D         : pointwise ω-cpo of functions X → D
      𝓛 A               : the lifting of a set A, Σ P ∶ hProp , (P → A); ⊥ = (⊥ , ⊥-elim),
                          ⨆ of a chain is (∃ n. Pₙ , the glued value), well defined
                          because a chain's defined values agree (no choice used)
      𝓛-ωcpo            : 𝓛 A is an ω-cpo (antisymmetry by univalence for propositions)
      η𝓛, η𝓛-inj        : total elements
      sierpBool-WLPO    : a lub operation on ω-chains in the two-point order on Bool
                          (false ⊑ true) decides, for every chain, whether it is
                          constantly false. So the Bool Sierpiński space is not
                          constructively an ω-cpo; 𝓛 Unit (= hProp) is its constructive
                          replacement.

-}
module SortSpec.Stage17 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua; ua→)
open import Cubical.Foundations.Structure using (⟨_⟩)

open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (Bool; true; false; true≢false; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*; isPropUnit*)
import Cubical.Data.Empty as Em
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.PropositionalTruncation.Properties using (module SetElim)

private
  variable
    ℓ ℓ' ℓ'' ℓ''' : Level

----------------------------------------------------------------------------
-- (1) posets and ω-chains

record PosetOn (ℓ' : Level) (D : Type ℓ) : Type (ℓ-max ℓ (ℓ-suc ℓ')) where
  field
    _⊑_       : D → D → Type ℓ'
    isSetD    : isSet D
    ⊑-prop    : (x y : D) → isProp (x ⊑ y)
    ⊑-refl    : (x : D) → x ⊑ x
    ⊑-trans   : (x y z : D) → x ⊑ y → y ⊑ z → x ⊑ z
    ⊑-antisym : (x y : D) → x ⊑ y → y ⊑ x → x ≡ y

  infix 4 _⊑_

module _ {D : Type ℓ} (P : PosetOn ℓ' D) where
  open PosetOn P

  isMonoSeq : (ℕ → D) → Type ℓ'
  isMonoSeq c = (n : ℕ) → c n ⊑ c (suc n)

  Chain : Type (ℓ-max ℓ ℓ')
  Chain = Σ (ℕ → D) isMonoSeq

  chain-+ : (c : Chain) (n k : ℕ) → fst c n ⊑ fst c (k + n)
  chain-+ c n zero = ⊑-refl _
  chain-+ c n (suc k) = ⊑-trans _ _ _ (chain-+ c n k) (snd c (k + n))

  -- n ≤ m, as k + n ≡ m
  chain-≤ : (c : Chain) {n m : ℕ} → Σ[ k ∈ ℕ ] k + n ≡ m → fst c n ⊑ fst c m
  chain-≤ c {n} (k , p) = subst (λ m → fst c n ⊑ fst c m) p (chain-+ c n k)

  constChain : D → Chain
  constChain x = (λ _ → x) , (λ _ → ⊑-refl x)

private
  +-zero' : (m : ℕ) → m + 0 ≡ m
  +-zero' zero = refl
  +-zero' (suc m) = cong suc (+-zero' m)

-- n ≤ m or m ≤ n, with explicit differences
≤-total' : (n m : ℕ) → (Σ[ k ∈ ℕ ] k + n ≡ m) ⊎ (Σ[ k ∈ ℕ ] k + m ≡ n)
≤-total' zero m = inl (m , +-zero' m)
≤-total' (suc n) zero = inr (suc n , +-zero' (suc n))
≤-total' (suc n) (suc m) with ≤-total' n m
... | inl (k , p) = inl (k , +-suc k n ∙ cong suc p)
... | inr (k , p) = inr (k , +-suc k m ∙ cong suc p)

----------------------------------------------------------------------------
-- (2) ω-cpos (with chosen sups) and Scott-continuous maps

record ωCPO (ℓ ℓ' : Level) : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  field
    Carrier  : Type ℓ
    pos      : PosetOn ℓ' Carrier
  open PosetOn pos public
  field
    bot       : Carrier
    bot-least : (x : Carrier) → bot ⊑ x
    ⨆        : Chain pos → Carrier
    ⨆-ub     : (c : Chain pos) (n : ℕ) → fst c n ⊑ ⨆ c
    ⨆-least  : (c : Chain pos) (x : Carrier) → ((n : ℕ) → fst c n ⊑ x) → ⨆ c ⊑ x

module ωCPOFacts (D : ωCPO ℓ ℓ') where
  open ωCPO D

  -- sups of mutually cofinal chains agree
  ⨆-≡ : (c d : Chain pos) → ((n : ℕ) → fst c n ⊑ ⨆ d) → ((n : ℕ) → fst d n ⊑ ⨆ c) → ⨆ c ≡ ⨆ d
  ⨆-≡ c d h k = ⊑-antisym _ _ (⨆-least c _ h) (⨆-least d _ k)

  ⨆-const : (x : Carrier) → ⨆ (constChain pos x) ≡ x
  ⨆-const x = ⊑-antisym _ _ (⨆-least _ x (λ _ → ⊑-refl x)) (⨆-ub (constChain pos x) 0)

  -- monotone in the chain
  ⨆-mono : (c d : Chain pos) → ((n : ℕ) → fst c n ⊑ fst d n) → ⨆ c ⊑ ⨆ d
  ⨆-mono c d h = ⨆-least c _ (λ n → ⊑-trans _ _ _ (h n) (⨆-ub d n))

module _ (D : ωCPO ℓ ℓ') (E : ωCPO ℓ'' ℓ''') where
  private
    module D = ωCPO D
    module E = ωCPO E

  isMonotone : (D.Carrier → E.Carrier) → Type (ℓ-max (ℓ-max ℓ ℓ') ℓ''')
  isMonotone f = (x y : D.Carrier) → x D.⊑ y → f x E.⊑ f y

  mapChain : (f : D.Carrier → E.Carrier) → isMonotone f → Chain D.pos → Chain E.pos
  mapChain f m (c , mc) = (λ n → f (c n)) , (λ n → m _ _ (mc n))

  isContinuous : (D.Carrier → E.Carrier) → Type (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') ℓ'') ℓ''')
  isContinuous f = Σ[ m ∈ isMonotone f ] ((c : Chain D.pos) → f (D.⨆ c) ≡ E.⨆ (mapChain f m c))

  isPropIsMonotone : (f : D.Carrier → E.Carrier) → isProp (isMonotone f)
  isPropIsMonotone f = isPropΠ3 λ x y _ → E.⊑-prop (f x) (f y)

  isPropIsContinuous : (f : D.Carrier → E.Carrier) → isProp (isContinuous f)
  isPropIsContinuous f = isPropΣ (isPropIsMonotone f) (λ _ → isPropΠ λ _ → E.isSetD _ _)

  -- the ⊑ half of preservation suffices; the ⊒ half follows from monotonicity
  continuous-from-⊑ : (f : D.Carrier → E.Carrier) (m : isMonotone f)
    → ((c : Chain D.pos) → f (D.⨆ c) E.⊑ E.⨆ (mapChain f m c)) → isContinuous f
  continuous-from-⊑ f m h = m , λ c → E.⊑-antisym _ _ (h c)
    (E.⨆-least (mapChain f m c) _ (λ n → m _ _ (D.⨆-ub c n)))

  ContMap : Type (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') ℓ'') ℓ''')
  ContMap = Σ (D.Carrier → E.Carrier) isContinuous

module _ (D : ωCPO ℓ ℓ') where
  private module D = ωCPO D

  id-continuous : isContinuous D D (λ x → x)
  id-continuous = (λ _ _ p → p) , (λ c → refl)

module _ (D : ωCPO ℓ ℓ') (E : ωCPO ℓ'' ℓ''') where
  private
    module D = ωCPO D
    module E = ωCPO E

  const-continuous : (e : E.Carrier) → isContinuous D E (λ _ → e)
  const-continuous e = (λ _ _ _ → E.⊑-refl e) , (λ c → sym (ωCPOFacts.⨆-const E e))

module _ {ℓ₁ ℓ₁' ℓ₂ ℓ₂' ℓ₃ ℓ₃' : Level}
  (D : ωCPO ℓ₁ ℓ₁') (E : ωCPO ℓ₂ ℓ₂') (F : ωCPO ℓ₃ ℓ₃') where
  private
    module D = ωCPO D
    module E = ωCPO E
    module F = ωCPO F

  ∘-continuous : (g : E.Carrier → F.Carrier) (f : D.Carrier → E.Carrier)
    → isContinuous E F g → isContinuous D E f → isContinuous D F (λ x → g (f x))
  ∘-continuous g f (gm , gc) (fm , fc) =
    (λ x y p → gm _ _ (fm x y p)) ,
    (λ c → cong g (fc c) ∙ gc (mapChain D E f fm c))

----------------------------------------------------------------------------
-- (3) Kleene's least fixed point theorem

module Kleene (D : ωCPO ℓ ℓ') where
  open ωCPO D
  open ωCPOFacts D

  module _ (f : Carrier → Carrier) (fm : isMonotone D D f) where

    iterK : ℕ → Carrier
    iterK zero = bot
    iterK (suc n) = f (iterK n)

    iterK-mono : (n : ℕ) → iterK n ⊑ iterK (suc n)
    iterK-mono zero = bot-least _
    iterK-mono (suc n) = fm _ _ (iterK-mono n)

    kleeneChain : Chain pos
    kleeneChain = iterK , iterK-mono

    lfp : Carrier
    lfp = ⨆ kleeneChain

    -- every pre-fixed point is above every fⁿ ⊥
    iterK-below : (x : Carrier) → f x ⊑ x → (n : ℕ) → iterK n ⊑ x
    iterK-below x h zero = bot-least x
    iterK-below x h (suc n) = ⊑-trans _ _ _ (fm _ _ (iterK-below x h n)) h

    -- Park induction: lfp is below every pre-fixed point (only monotonicity used)
    lfp-least : (x : Carrier) → f x ⊑ x → lfp ⊑ x
    lfp-least x h = ⨆-least kleeneChain x (iterK-below x h)

    lfp-post : lfp ⊑ f lfp
    lfp-post = ⨆-least kleeneChain _ go
      where
      go : (n : ℕ) → iterK n ⊑ f lfp
      go zero = bot-least _
      go (suc n) = fm _ _ (⨆-ub kleeneChain n)

  module _ (f : Carrier → Carrier) (fc : isContinuous D D f) where
    private
      fm = fst fc

    -- Kleene: lfp f = ⨆ₙ fⁿ(⊥) is a fixed point
    lfp-fix : f (lfp f fm) ≡ lfp f fm
    lfp-fix = snd fc (kleeneChain f fm)
      ∙ ⨆-≡ (mapChain D D f fm (kleeneChain f fm)) (kleeneChain f fm)
          (λ n → ⨆-ub (kleeneChain f fm) (suc n))
          (λ n → ⊑-trans _ _ _ (iterK-mono f fm n) (⨆-ub (mapChain D D f fm (kleeneChain f fm)) n))

    -- … and the least one
    lfp-leastFix : (x : Carrier) → f x ≡ x → lfp f fm ⊑ x
    lfp-leastFix x p = lfp-least f fm x (subst (f x ⊑_) p (⊑-refl (f x)))

    -- a fixed point below every pre-fixed point is lfp f
    lfp-unique : (y : Carrier) → f y ≡ y → ((x : Carrier) → f x ⊑ x → y ⊑ x) → y ≡ lfp f fm
    lfp-unique y p h = ⊑-antisym _ _
      (h (lfp f fm) (subst (_⊑ lfp f fm) (sym lfp-fix) (⊑-refl _)))
      (lfp-leastFix y p)

    -- Scott (fixed-point) induction for admissible predicates
    scott-induction : (Q : Carrier → Type ℓ'')
      → Q bot
      → ((c : Chain pos) → ((n : ℕ) → Q (fst c n)) → Q (⨆ c))
      → ((x : Carrier) → Q x → Q (f x))
      → Q (lfp f fm)
    scott-induction Q qb qs qf = qs (kleeneChain f fm) go
      where
      go : (n : ℕ) → Q (iterK f fm n)
      go zero = qb
      go (suc n) = qf _ (go n)

----------------------------------------------------------------------------
-- (4a) the pointwise ω-cpo of functions

module _ (X : Type ℓ'') (D : ωCPO ℓ ℓ') where
  private module D = ωCPO D

  Πposet : PosetOn (ℓ-max ℓ'' ℓ') (X → D.Carrier)
  PosetOn._⊑_ Πposet f g = (x : X) → f x D.⊑ g x
  PosetOn.isSetD Πposet = isSetΠ (λ _ → D.isSetD)
  PosetOn.⊑-prop Πposet f g = isPropΠ (λ x → D.⊑-prop (f x) (g x))
  PosetOn.⊑-refl Πposet f x = D.⊑-refl (f x)
  PosetOn.⊑-trans Πposet f g h p q x = D.⊑-trans _ _ _ (p x) (q x)
  PosetOn.⊑-antisym Πposet f g p q = funExt λ x → D.⊑-antisym _ _ (p x) (q x)

  evalChain : Chain Πposet → X → Chain D.pos
  evalChain (c , mc) x = (λ n → c n x) , (λ n → mc n x)

  Πωcpo : ωCPO (ℓ-max ℓ'' ℓ) (ℓ-max ℓ'' ℓ')
  ωCPO.Carrier Πωcpo = X → D.Carrier
  ωCPO.pos Πωcpo = Πposet
  ωCPO.bot Πωcpo = λ _ → D.bot
  ωCPO.bot-least Πωcpo f x = D.bot-least (f x)
  ωCPO.⨆ Πωcpo c x = D.⨆ (evalChain c x)
  ωCPO.⨆-ub Πωcpo c n x = D.⨆-ub (evalChain c x) n
  ωCPO.⨆-least Πωcpo c g h x = D.⨆-least (evalChain c x) (g x) (λ n → h n x)

----------------------------------------------------------------------------
-- (4b) the lifting of a set: partial elements with a propositional domain of definition

module Lifting {A : Type ℓ} (isSetA : isSet A) where

  𝓛 : Type (ℓ-suc ℓ)
  𝓛 = Σ[ P ∈ hProp ℓ ] (⟨ P ⟩ → A)

  -- u ⊑ v: wherever u is defined so is v, with the same value
  _⊑𝓛_ : 𝓛 → 𝓛 → Type ℓ
  (P , φ) ⊑𝓛 (Q , ψ) = Σ[ f ∈ (⟨ P ⟩ → ⟨ Q ⟩) ] ((p : ⟨ P ⟩) → φ p ≡ ψ (f p))

  ⊑𝓛-prop : (u v : 𝓛) → isProp (u ⊑𝓛 v)
  ⊑𝓛-prop (P , φ) (Q , ψ) =
    isPropΣ (isPropΠ (λ _ → snd Q)) (λ _ → isPropΠ (λ _ → isSetA _ _))

  ⊑𝓛-antisym : (u v : 𝓛) → u ⊑𝓛 v → v ⊑𝓛 u → u ≡ v
  ⊑𝓛-antisym (P , φ) (Q , ψ) (f , fφ) (g , _) = ΣPathP (PQ , ua→ fφ)
    where
    e : ⟨ P ⟩ ≃ ⟨ Q ⟩
    e = propBiimpl→Equiv (snd P) (snd Q) f g
    PQ : P ≡ Q
    PQ = Σ≡Prop (λ _ → isPropIsProp) (ua e)

  𝓛-poset : PosetOn ℓ 𝓛
  PosetOn._⊑_ 𝓛-poset = _⊑𝓛_
  PosetOn.isSetD 𝓛-poset = isSetΣ isSetHProp (λ _ → isSetΠ (λ _ → isSetA))
  PosetOn.⊑-prop 𝓛-poset = ⊑𝓛-prop
  PosetOn.⊑-refl 𝓛-poset u = (λ p → p) , (λ _ → refl)
  PosetOn.⊑-trans 𝓛-poset u v w (f , p) (g , q) = (λ x → g (f x)) , (λ x → p x ∙ q (f x))
  PosetOn.⊑-antisym 𝓛-poset = ⊑𝓛-antisym

  -- total elements and the undefined element
  η𝓛 : A → 𝓛
  η𝓛 a = (Unit* , isPropUnit*) , (λ _ → a)

  η𝓛-inj : {a b : A} → η𝓛 a ≡ η𝓛 b → a ≡ b
  η𝓛-inj {a} p = snd (subst (η𝓛 a ⊑𝓛_) p (PosetOn.⊑-refl 𝓛-poset (η𝓛 a))) tt*

  ⊥𝓛 : 𝓛
  ⊥𝓛 = (Em.⊥* , λ ()) , (λ ())

  ⊥𝓛-least : (u : 𝓛) → ⊥𝓛 ⊑𝓛 u
  ⊥𝓛-least u = (λ ()) , (λ ())

  -- the sup of a chain: defined iff some stage is; the value is glued along the
  -- chain, which is well defined because defined stages agree
  module _ (c : Chain 𝓛-poset) where
    private
      Pn : ℕ → Type ℓ
      Pn n = ⟨ fst (fst c n) ⟩
      φn : (n : ℕ) → Pn n → A
      φn n = snd (fst c n)

      val : Σ ℕ Pn → A
      val (n , p) = φn n p

      agree : (x y : Σ ℕ Pn) → val x ≡ val y
      agree (n , p) (m , q) with ≤-total' n m
      ... | inl le = let (f , h) = chain-≤ 𝓛-poset c le in
            h p ∙ cong (φn m) (snd (fst (fst c m)) (f p) q)
      ... | inr le = let (f , h) = chain-≤ 𝓛-poset c le in
            sym (h q ∙ cong (φn n) (snd (fst (fst c n)) (f q) p))

    ⨆𝓛 : 𝓛
    ⨆𝓛 = (∥ Σ ℕ Pn ∥₁ , squash₁) , SetElim.rec→Set isSetA val agree

    ⨆𝓛-ub : (n : ℕ) → fst c n ⊑𝓛 ⨆𝓛
    ⨆𝓛-ub n = (λ p → ∣ n , p ∣₁) , (λ p → refl)

    ⨆𝓛-least : (v : 𝓛) → ((n : ℕ) → fst c n ⊑𝓛 v) → ⨆𝓛 ⊑𝓛 v
    ⨆𝓛-least (Q , ψ) h = to , PT.elim (λ _ → isSetA _ _) (λ { (n , p) → snd (h n) p })
      where
      to : ∥ Σ ℕ Pn ∥₁ → ⟨ Q ⟩
      to = PT.rec (snd Q) (λ { (n , p) → fst (h n) p })

  𝓛-ωcpo : ωCPO (ℓ-suc ℓ) ℓ
  ωCPO.Carrier 𝓛-ωcpo = 𝓛
  ωCPO.pos 𝓛-ωcpo = 𝓛-poset
  ωCPO.bot 𝓛-ωcpo = ⊥𝓛
  ωCPO.bot-least 𝓛-ωcpo = ⊥𝓛-least
  ωCPO.⨆ 𝓛-ωcpo = ⨆𝓛
  ωCPO.⨆-ub 𝓛-ωcpo = ⨆𝓛-ub
  ωCPO.⨆-least 𝓛-ωcpo = ⨆𝓛-least

----------------------------------------------------------------------------
-- (4c) the two-point order on Bool is not constructively an ω-cpo

_≤B_ : Bool → Bool → Type
false ≤B _ = Unit
true ≤B true = Unit
true ≤B false = Em.⊥

≤B-false : (b : Bool) → b ≤B false → b ≡ false
≤B-false false _ = refl

-- any lub operation on chains in (Bool, ≤B) decides "the chain is constantly false"
-- (WLPO restricted to monotone sequences)
sierpBool-WLPO :
    (sup : (c : ℕ → Bool) → ((n : ℕ) → c n ≤B c (suc n)) → Bool)
  → ((c : ℕ → Bool) (m : (n : ℕ) → c n ≤B c (suc n)) (n : ℕ) → c n ≤B sup c m)
  → ((c : ℕ → Bool) (m : (n : ℕ) → c n ≤B c (suc n)) (b : Bool) → ((n : ℕ) → c n ≤B b) → sup c m ≤B b)
  → (c : ℕ → Bool) → ((n : ℕ) → c n ≤B c (suc n))
  → ((n : ℕ) → c n ≡ false) ⊎ (¬ ((n : ℕ) → c n ≡ false))
sierpBool-WLPO sup ub least c m = go (sup c m) refl
  where
  go : (b : Bool) → sup c m ≡ b → ((n : ℕ) → c n ≡ false) ⊎ (¬ ((n : ℕ) → c n ≡ false))
  go false e = inl (λ n → ≤B-false (c n) (subst (c n ≤B_) e (ub c m n)))
  go true e = inr (λ allF → subst (_≤B false) e
    (least c m false (λ n → subst (_≤B false) (sym (allF n)) tt)))
