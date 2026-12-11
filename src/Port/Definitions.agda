{-# OPTIONS --cubical --safe --guardedness #-}
-- Adapted (copied with light edits) from /workspace/shulman-agda/src/Shulman/Definitions.agda
-- (earlier local port on this box). Self-contained: depends only on cubical-0.9.
-- Definitions from M. Shulman, "Idempotents in intensional type theory",
-- LMCS 12(3:9) 2016, arXiv:1507.03634, Section 3.
module Port.Definitions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism

private variable ℓ ℓ' ℓ'' : Level

-- Definition 3.1: a pre-idempotent is f : X → X with I : f ∘ f ∼ f.
isPreIdempotent : {X : Type ℓ} → (X → X) → Type ℓ
isPreIdempotent f = ∀ x → f (f x) ≡ f x

PreIdempotent : Type ℓ → Type ℓ
PreIdempotent X = Σ[ f ∈ (X → X) ] isPreIdempotent f

-- Definition 3.5: a quasi-idempotent is a pre-idempotent (f , I) with
--   J : Π (x : X) . ap_f (I x) = I (f x).
isQuasiIdempotent : {X : Type ℓ} (f : X → X) → isPreIdempotent f → Type ℓ
isQuasiIdempotent f I = ∀ x → cong f (I x) ≡ I (f x)

QuasiIdempotent : Type ℓ → Type ℓ
QuasiIdempotent X =
  Σ[ f ∈ (X → X) ] Σ[ I ∈ isPreIdempotent f ] isQuasiIdempotent f I

-- Definition 3.2: a retract (A, s, r, H : r ∘ s ∼ id_A) of X, and a
-- splitting of f : X → X: a retract together with K : s ∘ r ∼ f.
record Retract (X : Type ℓ) (ℓ' : Level) : Type (ℓ-max ℓ (ℓ-suc ℓ')) where
  field
    A : Type ℓ'
    s : A → X
    r : X → A
    H : ∀ a → r (s a) ≡ a

Splitting : {X : Type ℓ} (ℓ' : Level) → (X → X) → Type (ℓ-max ℓ (ℓ-suc ℓ'))
Splitting {X = X} ℓ' f =
  Σ[ R ∈ Retract X ℓ' ] (∀ x → Retract.s R (Retract.r R x) ≡ f x)

-- Lemma 3.3: if f has a splitting, then it is pre-idempotent.
split→preIdem : {X : Type ℓ} {f : X → X} → Splitting ℓ' f → isPreIdempotent f
split→preIdem {f = f} (R , K) x =
  cong f (sym (K x)) ∙ sym (K (s (r x))) ∙ cong s (H (r x)) ∙ K x
  where open Retract R

-- Key step of Lemma 3.6 (the "automatic" coherence of a retraction):
-- for a retraction H : r ∘ s ∼ id, ap_{r∘s} (H a) = H (r (s a)).
private
  cancelR : {A : Type ℓ} {x y z : A} (p p' : x ≡ y) (q : y ≡ z)
          → p ∙ q ≡ p' ∙ q → p ≡ p'
  cancelR p p' q e =
      rUnit p
    ∙ cong (p ∙_) (sym (rCancel q))
    ∙ assoc p q (sym q)
    ∙ cong (_∙ sym q) e
    ∙ sym (assoc p' q (sym q))
    ∙ cong (p' ∙_) (rCancel q)
    ∙ sym (rUnit p')

retraction-coh : {A : Type ℓ} {g : A → A} (H : ∀ a → g a ≡ a) (a : A)
               → cong g (H a) ≡ H (g a)
retraction-coh {g = g} H a =
  sym (cancelR (H (g a)) (cong g (H a)) (H a) (homotopyNatural H (H a)))

-- Lemma 3.6, for the composite s ∘ r of a retract (the case the paper's
-- proof reduces to): s ∘ r is quasi-idempotent, with I x = ap_s (H (r x)).
module _ {X : Type ℓ} (R : Retract X ℓ') where
  open Retract R
  retract-preIdem : isPreIdempotent (s ∘ r)
  retract-preIdem x = cong s (H (r x))

  retract-quasiIdem : isQuasiIdempotent (s ∘ r) retract-preIdem
  retract-quasiIdem x = cong (cong s) (retraction-coh H (r x))

-- Lemma 3.6 for an arbitrary splitting (R , K): transport the retract case
-- along the path s ∘ r ≡ f given by function extensionality from K.
split→quasiIdem : {X : Type ℓ} {f : X → X} → Splitting ℓ' f
                → Σ[ I ∈ isPreIdempotent f ] isQuasiIdempotent f I
split→quasiIdem (R , K) =
  subst (λ g → Σ[ I ∈ isPreIdempotent g ] isQuasiIdempotent g I)
        (funExt K) (retract-preIdem R , retract-quasiIdem R)

-- Lemma 3.4: any two splittings of f have equivalent splitting types.
splitting-unique : {X : Type ℓ} {f : X → X}
                 → (S : Splitting ℓ' f) (S' : Splitting ℓ'' f)
                 → Iso (Retract.A (fst S)) (Retract.A (fst S'))
splitting-unique (R , K) (R' , K') = iso to from ri li
  where
  open Retract R
  module R' = Retract R'
  to = λ a → R'.r (s a)
  from = λ a' → r (R'.s a')
  ri : ∀ a' → to (from a') ≡ a'
  ri a' = cong R'.r (K (R'.s a') ∙ sym (K' (R'.s a')))
        ∙ R'.H (R'.r (R'.s a')) ∙ R'.H a'
  li : ∀ a → from (to a) ≡ a
  li a = cong r (K' (s a) ∙ sym (K (s a))) ∙ H (r (s a)) ∙ H a
