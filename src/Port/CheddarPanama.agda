{-# OPTIONS --cubical --safe --guardedness #-}
-- Cheddar/Panama item: the subtype of a decidable, proposition-valued
-- predicate on an hSet is a retract of the ambient set, via
--   s = fst : A → X                      (section, A = Σ[ x ∈ X ] P x)
--   r : X → A,  r x = (x , p) if the decision is yes p, a₀ if it is no.
--
-- Orientation: the port's Definitions Retract (Def 3.2 of Shulman,
-- arXiv:1507.03634) has
--   s : A → X,  r : X → A,  H : ∀ a → r (s a) ≡ a,
-- i.e. s is a SECTION of the retraction r (r ∘ s ∼ id_A), and A is a
-- retract of X.  That is exactly the orientation of this item, so no
-- adaptation is needed.
module Port.CheddarPanama where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Relation.Nullary
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Fin.Literals
open import Cubical.Data.Fin.Properties using (isSetFin ; discreteFin)

open import Port.Definitions

private variable ℓ ℓ' : Level

module Subtype {X : Type ℓ} (isSetX : isSet X)
         (P : X → Type ℓ') (isPropP : ∀ x → isProp (P x))
         (decP : ∀ x → Dec (P x)) (a₀ : Σ[ x ∈ X ] P x) where

  A : Type (ℓ-max ℓ ℓ')
  A = Σ[ x ∈ X ] P x

  isSetA : isSet A
  isSetA = isSetΣ isSetX (λ x → isProp→isSet (isPropP x))

  -- section
  s : A → X
  s = fst

  -- retraction: keep x when it lies in A, otherwise fall back to a₀
  r : X → A
  r x with decP x
  ... | yes p = x , p
  ... | no  _ = a₀

  -- s is injective because P is proposition-valued
  s-injective : ∀ a b → s a ≡ s b → a ≡ b
  s-injective a b = Σ≡Prop isPropP

  -- r is a retraction of s: needs P prop-valued (the decided witness
  -- equals snd a)
  r∘s : ∀ a → r (s a) ≡ a
  r∘s (x , p) with decP x
  ... | yes q = Σ≡Prop isPropP refl
  ... | no ¬p = ⊥.rec (¬p p)

  -- hence r is surjective
  r-surjective : ∀ a → Σ[ x ∈ X ] r x ≡ a
  r-surjective a = s a , r∘s a

  retraction : Retract X (ℓ-max ℓ ℓ')
  retraction = record { A = A ; s = s ; r = r ; H = r∘s }

------------------------------------------------------------------------
-- Concrete test.  X = Fin 7, the seven Fano points.
-- Indexing convention: cubical's Fin n = Σ[ k ∈ ℕ ] k < n.  The element
-- named kf below is the Fin literal k, whose first component (toℕ) is k.
-- So the elements of Fin 7 are 0,1,2,3,4,5,6 (named 0f..6f), and the OCT line {3,5,6} is written with the labels
-- 3, 5, 6 LITERALLY (no shift; label 0 is not an OCT label, labels are
-- 1..7, and the line {3,6,5} is the 7th entry of the oriented OCT table).

Fano : Type
Fano = Fin 7

-- literal labels 0..6 as elements of Fin 7, via the numeral literals of
-- Cubical.Data.Fin.Literals (numeral m ↦ the element with toℕ = m)
0f 1f 2f 3f 4f 5f 6f : Fano
0f = 0
1f = 1
2f = 2
3f = 3
4f = 4
5f = 5
6f = 6

-- membership in the OCT line {3,5,6}
OnLine : Fano → Type
OnLine x = ((x ≡ 3f) ⊎ (x ≡ 5f)) ⊎ (x ≡ 6f)

3≢≡5 : (3f ≡ 5f) → ⊥
3≢≡5 p = snotz (sym (cong (_∸ 4) (cong fst p)))

3≢≡6 : (3f ≡ 6f) → ⊥
3≢≡6 p = snotz (sym (cong (_∸ 5) (cong fst p)))

5≢≡6 : (5f ≡ 6f) → ⊥
5≢≡6 p = snotz (sym (cong (_∸ 5) (cong fst p)))

isPropOnLine : ∀ x → isProp (OnLine x)
isPropOnLine x =
  isProp⊎ (isProp⊎ (isSetFin _ _) (isSetFin _ _) (λ e f → 3≢≡5 (sym e ∙ f)))
          (isSetFin _ _)
          λ { (inl e) f → 3≢≡6 (sym e ∙ f)
            ; (inr e) f → 5≢≡6 (sym e ∙ f) }

decOnLine : ∀ x → Dec (OnLine x)
decOnLine x with discreteFin x 3f
... | yes e = yes (inl (inl e))
... | no ¬3 with discreteFin x 5f
...   | yes e = yes (inl (inr e))
...   | no ¬5 with discreteFin x 6f
...     | yes e = yes (inr e)
...     | no ¬6 = no λ { (inl (inl e)) → ¬3 e
                       ; (inl (inr e)) → ¬5 e
                       ; (inr e)       → ¬6 e }

Line : Type
Line = Σ[ x ∈ Fano ] OnLine x

p3 : Line
p3 = 3f , inl (inl refl)

p5 : Line
p5 = 5f , inl (inr refl)

p6 : Line
p6 = 6f , inr refl

module FanoLine = Subtype isSetFin OnLine isPropOnLine decOnLine p3

octLineRetraction : Retract Fano ℓ-zero
octLineRetraction = FanoLine.retraction

-- r ∘ s = id on the three points of the line, by computation (refl)
check-3 : FanoLine.r (FanoLine.s p3) ≡ p3
check-3 = refl

check-5 : FanoLine.r (FanoLine.s p5) ≡ p5
check-5 = refl

check-6 : FanoLine.r (FanoLine.s p6) ≡ p6
check-6 = refl

-- points off the line are sent to a₀ = p3, by computation
r-off-line-0 : FanoLine.r 0f ≡ p3
r-off-line-0 = refl

r-off-line-1 : FanoLine.r 1f ≡ p3
r-off-line-1 = refl
