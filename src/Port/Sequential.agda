{-# OPTIONS --cubical --safe --guardedness #-}
-- Adapted (copied with light edits) from the earlier shulman-agda development (Shulman/Sequential.agda).
-- Theorem 5.3 of Shulman (arXiv:1507.03634): assuming function
-- extensionality (built into Cubical Agda), any quasi-idempotent splits,
-- via the sequential limit  A := Σ (a : ℕ → X) Π (n : ℕ) . f (a (n+1)) = a n.
-- The proof follows the paper (and its Coq formalization, HoTT library
-- theories/Idempotents.v, Section Splitting), with the path algebra
-- replaced by cubical squares.
module Port.Sequential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Function
open import Cubical.Data.Nat using (ℕ ; zero ; suc)

open import Port.Definitions

private variable ℓ : Level

-- adjust the four sides of a square along paths between them
adjSq : {A : Type ℓ} {a b c d : A}
        {t t' : a ≡ b} {u u' : c ≡ d} {l l' : a ≡ c} {r r' : b ≡ d}
      → t ≡ t' → u ≡ u' → l ≡ l' → r ≡ r'
      → Square t u l r → Square t' u' l' r'
adjSq pt pu pl pr sq =
  transport (λ k → Square (pt k) (pu k) (pl k) (pr k)) sq

module Limit {X : Type ℓ} (f : X → X) where
  -- the splitting type (sequential limit of ... → X → X → X)
  Lim : Type ℓ
  Lim = Σ[ a ∈ (ℕ → X) ] (∀ n → f (a (suc n)) ≡ a n)

  -- Lemma 5.2 (sufficiency): paths in Lim from componentwise paths ξ
  -- with commuting squares (5.2).  In cubical form the square
  -- "α n ∙ ξ n = ap_f (ξ (n+1)) ∙ β n" is a Square.
  pathLim : {x y : Lim} (ξ : ∀ n → fst x n ≡ fst y n)
          → (∀ n → Square (snd x n) (snd y n) (cong f (ξ (suc n))) (ξ n))
          → x ≡ y
  pathLim ξ sq i = (λ n → ξ n i) , (λ n → sq n i)

  -- ... and it computes as expected under the section a ↦ a 0
  -- (definitionally, unlike the Coq version's sect_path_split_idem).
  sect-pathLim : {x y : Lim} (ξ : ∀ n → fst x n ≡ fst y n)
               (sq : ∀ n → Square (snd x n) (snd y n) (cong f (ξ (suc n))) (ξ n))
               → cong (λ z → fst z 0) (pathLim ξ sq) ≡ ξ 0
  sect-pathLim ξ sq = refl

module Split {X : Type ℓ} (f : X → X) (I : isPreIdempotent f)
             (J : isQuasiIdempotent f I) where
  open Limit f public

  s : Lim → X
  s (a , _) = a 0

  r : X → Lim
  r x = (λ _ → f x) , (λ _ → I x)

  K : ∀ x → s (r x) ≡ f x
  K x = refl

  -- naturality square of I along a path p, read with left side ap_f (I _)
  -- by means of J
  natJ : {z y : X} (p : f z ≡ y)
       → Square (cong (f ∘ f) p) (cong f p) (cong f (I z)) (I y)
  natJ {z} {y} p =
    adjSq refl refl (sym (J z)) refl (λ i j → I (p j) i)

  module _ (x : Lim) where
    a = fst x
    α = snd x

    a' : Lim
    a' = (λ n → f (a (suc n))) , (λ n → cong f (α (suc n)))

    nudge : Lim
    nudge = (λ n → f (f (a (suc n)))) , (λ n → cong (f ∘ f) (α (suc n)))

    a'≡x : a' ≡ x
    a'≡x = pathLim α (λ n → compPath→Square refl)

    nudge≡a' : nudge ≡ a'
    nudge≡a' = pathLim (λ n → I (a (suc n))) (λ n → natJ (α (suc n)))

    -- the paths ξ n : f (f (a (n+1))) = f (a 0), by induction on n
    ξ : ∀ n → f (f (a (suc n))) ≡ f (a 0)
    ξ zero    = cong f (α 0)
    ξ (suc n) = cong f (α (suc n)) ∙ sym (I (a (suc n))) ∙ ξ n

    -- the commuting squares, by induction on n; J is used in each case
    Q : ∀ n → Square (cong (f ∘ f) (α (suc n))) (I (a 0))
                     (cong f (ξ (suc n))) (ξ n)
    Q zero =
      adjSq refl refl leftEq rightEq (S1 ∙v (S2 ∙v S3))
      where
      u = cong (f ∘ f) (α 1)
      g = cong f (I (a 1))
      S1 : Square u refl u refl
      S1 i j = u (i ∨ j)
      S2 : Square refl g (sym g) refl
      S2 i j = g (~ i ∨ j)
      S3 : Square g (I (a 0)) (cong (f ∘ f) (α 0)) (cong f (α 0))
      S3 = adjSq (sym (J (a 1))) refl refl refl (λ i j → I (α 0 i) j)
      leftEq : u ∙ (sym g ∙ cong (f ∘ f) (α 0)) ≡ cong f (ξ 1)
      leftEq = sym ( cong-∙ f (cong f (α 1)) (sym (I (a 1)) ∙ cong f (α 0))
                   ∙ cong (u ∙_) (cong-∙ f (sym (I (a 1))) (cong f (α 0))))
      rightEq : refl ∙ (refl ∙ cong f (α 0)) ≡ cong f (α 0)
      rightEq = cong (refl ∙_) (sym (lUnit _)) ∙ sym (lUnit _)
    Q (suc n) =
      adjSq refl refl leftEq refl (S1 ∙v (S2 ∙v Q n))
      where
      u = cong (f ∘ f) (α (suc (suc n)))
      v = cong f (α (suc n))
      S1 : Square u v u v
      S1 = compPath→Square refl
      S2 : Square v (cong (f ∘ f) (α (suc n)))
                  (sym (cong f (I (a (suc (suc n)))))) (sym (I (a (suc n))))
      S2 = adjSq refl refl (cong sym (sym (J (a (suc (suc n))))))
                 refl (λ i j → I (α (suc n) j) (~ i))
      leftEq : u ∙ (sym (cong f (I (a (suc (suc n))))) ∙ cong f (ξ (suc n)))
             ≡ cong f (ξ (suc (suc n)))
      leftEq = sym ( cong-∙ f (cong f (α (suc (suc n))))
                              (sym (I (a (suc (suc n)))) ∙ ξ (suc n))
                   ∙ cong (u ∙_) (cong-∙ f (sym (I (a (suc (suc n))))) (ξ (suc n))))

    nudge≡rs : nudge ≡ r (s x)
    nudge≡rs = pathLim ξ Q

    H : r (s x) ≡ x
    H = sym nudge≡rs ∙ nudge≡a' ∙ a'≡x

  retract : Retract X ℓ
  retract = record { A = Lim ; s = s ; r = r ; H = H }

  splitting : Splitting ℓ f
  splitting = retract , K

-- Theorem 5.3
quasiIdempotent→splits : {X : Type ℓ} (f : X → X) (I : isPreIdempotent f)
                       → isQuasiIdempotent f I → Splitting ℓ f
quasiIdempotent→splits f I J = Split.splitting f I J

-- Remark 5.4 (checked definitionally): A and s do not depend on I or J,
-- and r, K depend only on I.
