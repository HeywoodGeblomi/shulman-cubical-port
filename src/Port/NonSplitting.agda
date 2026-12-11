{-# OPTIONS --cubical --safe --guardedness #-}
-- Section 4 of M. Shulman, "Idempotents in intensional type theory"
-- (arXiv:1507.03634): Theorem 4.6.
--   C       := Cantor space ℕ → Bool (Definition 4.2, Port.Cantor)
--   X       := BAut(C) = Σ (Z : Type) ∥ Z ≡ C ∥₁  (Definition 4.5, Port.BAut)
--   f(Z)    := Z + C, with the mere witness built from Lemma 4.3 (fold)
--   I₄₁     := (4.1): (Z+C)+C ≃ Z+(C+C) ≃ Z+C, via ua
-- Hypotheses used (Assumption 4.4): univalence (a theorem of Cubical Agda:
-- ua / uaβ / univalence) and propositional truncation (the HIT ∥_∥₁);
-- funext is built in.  No postulates.
-- f is a PRE-idempotent.  Proven: for EVERY witness I there is no J
-- (f is not quasi-idempotent), hence (Lemma 3.6) f does not split.  This is
-- consistent with Theorem 5.3 (Port.Sequential): coherent ones always split.
-- Proof follows the paper's proof of Thm 4.6 (naturality square (4.3) for
-- the flip of C+C, then J at the basepoint).
-- Adapted from the earlier shulman-agda development (Shulman/NonSplitting.agda).
module Port.NonSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool
open import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sum.Properties
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary
open import Cubical.HITs.PropositionalTruncation as PT

open import Port.Definitions
open import Port.Cantor
open import Port.BAut

X : Type₁
X = BAut Cantor

pt : X
pt = base

-- the endomorphism f(Z) := Z + C
f : X → X
f Z = (fst Z ⊎ Cantor) , PT.map (λ p → cong (_⊎ Cantor) p ∙ ua fold) (snd Z)

-- its witness of pre-idempotency (4.1): (Z + C) + C ≃ Z + (C + C) ≃ Z + C
I₄₁ : isPreIdempotent f
I₄₁ Z = BAut≡ (ua (compEquiv ⊎-assoc-≃ (⊎-equiv (idEquiv (fst Z)) fold)))

f-preIdempotent : PreIdempotent X
f-preIdempotent = f , I₄₁

------------------------------------------------------------------------
-- commuting square of types ⇒ commuting square of transports
private
  sqTransport : {A B C D : Type} {t : A ≡ B} {u : C ≡ D} {l : A ≡ C} {r : B ≡ D}
              → Square t u l r → ∀ x
              → transport r (transport t x) ≡ transport u (transport l x)
  sqTransport {t = t} {u} {l} {r} sq x =
      sym (transportComposite t r x)
    ∙ cong (λ p → transport p x) (sym (Square→compPath sq))
    ∙ transportComposite l u x

  isR : {A B : Type} → A ⊎ B → Bool
  isR (inl _) = false
  isR (inr _) = true

  isLL : {A B C : Type} → (A ⊎ B) ⊎ C → Bool
  isLL (inl (inl _)) = true
  isLL (inl (inr _)) = false
  isLL (inr _)       = false

C2 = Cantor ⊎ Cantor

swapP : C2 ≡ C2
swapP = ua ⊎-swap-≃

-- elements of (C + C) + C fixed by flip + id lie in the last summand
fixed→isR : (y : C2 ⊎ Cantor)
          → transport (λ i → swapP i ⊎ Cantor) y ≡ y → isR y ≡ true
fixed→isR (inr c) _ = refl
fixed→isR (inl w) p = ⊥.rec (lemma w (cong isLL p))
  where
  lemma : (w : C2) → isLL {C = Cantor} (inl (transport swapP w)) ≡ isLL (inl w) → ⊥
  lemma w q with cong (λ v → isLL {C = Cantor} (inl v)) (sym (uaβ ⊎-swap-≃ w)) ∙ q
  lemma (inl c) q | e = false≢true e
  lemma (inr c) q | e = true≢false e

------------------------------------------------------------------------
-- Theorem 4.6 (strong form, as noted at the end of its proof):
-- f is not quasi-idempotent for ANY witness I.
module _ (I : isPreIdempotent f) (J : isQuasiIdempotent f I) where
  private
    Z1 = f pt                             -- the type C + C
    flipLoop : Z1 ≡ Z1
    flipLoop = BAut≡ swapP

    I0 : ((C2 ⊎ Cantor) ⊎ Cantor) → C2 ⊎ Cantor
    I0 = transport (cong fst (I Z1))

    -- naturality (4.3) of I along the flip, as a square of types
    natSq : Square (cong fst (I Z1)) (cong fst (I Z1))
                   (λ i → (swapP i ⊎ Cantor) ⊎ Cantor) (λ i → swapP i ⊎ Cantor)
    natSq i j = fst (I (flipLoop i) j)

    c0 : Cantor
    c0 _ = true

    inj3 : Cantor → (C2 ⊎ Cantor) ⊎ Cantor
    inj3 c = inl (inr c)

    x : (C2 ⊎ Cantor) ⊎ Cantor              -- an element of the third summand
    x = inj3 c0

    x-fixed : transport (λ i → (swapP i ⊎ Cantor) ⊎ Cantor) x ≡ x
    x-fixed = cong inj3 (transportRefl c0)

    -- I0 x is fixed by flip + id, hence lies in the last summand ...
    I0x-isR : isR (I0 x) ≡ true
    I0x-isR = fixed→isR (I0 x)
      (sqTransport natSq x ∙ cong I0 x-fixed)

    -- ... but J says I(f C) = ap_f (I C) = I C + id, which keeps x in inl
    I0x-isL : isR (I0 x) ≡ false
    I0x-isL = cong (λ p → isR (transport p x)) (sym (cong (cong fst) (J pt)))

  impossible : ⊥
  impossible = false≢true (sym I0x-isL ∙ I0x-isR)

f-not-quasiIdempotent : ¬ (Σ[ I ∈ isPreIdempotent f ] isQuasiIdempotent f I)
f-not-quasiIdempotent (I , J) = impossible I J

-- Theorem 4.6: there exists a pre-idempotent on BAut(C) that does not split
-- (at any universe level of the splitting type), using Lemma 3.6.
Theorem4-6 : (ℓ' : Level) → Σ[ e ∈ PreIdempotent X ] ¬ Splitting ℓ' (fst e)
Theorem4-6 ℓ' = f-preIdempotent , λ S → f-not-quasiIdempotent (split→quasiIdem S)

-- Corollary 4.7 ("it is impossible to prove in MLTT that all pre-idempotents
-- split") is a metatheorem (independence, via consistency of univalence +
-- propositional truncation); it is not stated internally here.  What is
-- internal is the refutation of the universal statement in Cubical Agda:
not-all-preIdempotents-split :
  ¬ (∀ (X : Type₁) (e : PreIdempotent X) → Splitting ℓ-zero (fst e))
not-all-preIdempotents-split h = snd (Theorem4-6 ℓ-zero) (h _ f-preIdempotent)

-- In particular the paper's own witness (4.1) admits no coherence J.
I₄₁-incoherent : ¬ isQuasiIdempotent f I₄₁
I₄₁-incoherent J = f-not-quasiIdempotent (I₄₁ , J)
