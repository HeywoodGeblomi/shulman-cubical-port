{-# OPTIONS --cubical --safe --guardedness #-}
-- Definition 4.2 and Lemma 4.3 of Shulman (arXiv:1507.03634):
-- the Cantor space C := ℕ → 2, and C ≃ C + C.
-- Adapted from the earlier shulman-agda development (Shulman/NonSplitting.agda).
module Port.Cantor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Bool
open import Cubical.Data.Sum

-- Definition 4.2
Cantor : Type
Cantor = ℕ → Bool

cons : Bool → Cantor → Cantor
cons b c zero    = b
cons b c (suc n) = c n

private
  split' : Bool → Cantor → Cantor ⊎ Cantor
  split' false t = inl t
  split' true  t = inr t

  to : Cantor → Cantor ⊎ Cantor
  to c = split' (c 0) (λ n → c (suc n))

  from : Cantor ⊎ Cantor → Cantor
  from (inl c) = cons false c
  from (inr c) = cons true c

  from-split : ∀ b t → from (split' b t) ≡ cons b t
  from-split false t = refl
  from-split true  t = refl

  cons-η : ∀ c → cons (c 0) (λ n → c (suc n)) ≡ c
  cons-η c = funExt λ { zero → refl ; (suc n) → refl }

-- Lemma 4.3 (function extensionality is built into Cubical Agda)
Cantor≃Cantor⊎Cantor : Cantor ≃ (Cantor ⊎ Cantor)
Cantor≃Cantor⊎Cantor = isoToEquiv
  (iso to from (λ { (inl c) → refl ; (inr c) → refl })
               (λ c → from-split (c 0) _ ∙ cons-η c))

-- the "fold" equivalence C + C ≃ C
fold : (Cantor ⊎ Cantor) ≃ Cantor
fold = invEquiv Cantor≃Cantor⊎Cantor
