{-# OPTIONS --cubical --safe --guardedness #-}
-- Theorem 3.7 of M. Shulman, "Idempotents in intensional type theory"
-- (LMCS 12(3:9) 2016, arXiv:1507.03634):
--   "If X is a set, then any pre-idempotent on X has a splitting."
-- Splitting type A := Σ (x : X) . f x = x, s = fst, r x = (f x , I x),
-- K = refl (definitional, as in the paper), H from isSet X.
-- Adapted from the earlier shulman-agda development (Shulman/SetLevel.agda; the
-- cheddar/Panama toy there is not part of this port).
module Port.SetLevel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import Port.Definitions
open import Port.Sequential

private variable ℓ : Level

module SetSplit {X : Type ℓ} (isSetX : isSet X) (f : X → X)
                (I : isPreIdempotent f) where
  Fix : Type ℓ
  Fix = Σ[ x ∈ X ] f x ≡ x

  s : Fix → X
  s = fst

  r : X → Fix
  r x = f x , I x

  -- the paper's H(x,p): take q :≡ p on the first component; the second
  -- component (a path-over between I x and p) comes from X being a set
  H : ∀ a → r (s a) ≡ a
  H (x , p) = ΣPathP (p , isProp→PathP (λ i → isSetX _ _) (I x) p)

  K : ∀ x → s (r x) ≡ f x
  K x = refl

  set-splitting : Splitting ℓ f
  set-splitting = record { A = Fix ; s = s ; r = r ; H = H } , K

  -- on a set, the coherence J of Definition 3.5 is automatic
  set-quasi : isQuasiIdempotent f I
  set-quasi x = isSetX _ _ _ _

  -- so Theorem 5.3 applies too; by Lemma 3.4 the two splitting types agree
  Fix≅Lim : Iso Fix (Limit.Lim f)
  Fix≅Lim = splitting-unique set-splitting (quasiIdempotent→splits f I set-quasi)

-- Theorem 3.7
Theorem3-7 : {X : Type ℓ} → isSet X → (f : X → X) → isPreIdempotent f
           → Splitting ℓ f
Theorem3-7 isSetX f I = SetSplit.set-splitting isSetX f I

-- and for an idempotent given as (f , I) : PreIdempotent X
Theorem3-7' : {X : Type ℓ} → isSet X → (e : PreIdempotent X) → Splitting ℓ (fst e)
Theorem3-7' isSetX (f , I) = Theorem3-7 isSetX f I
