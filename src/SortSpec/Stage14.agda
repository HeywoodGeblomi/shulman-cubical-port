{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 14 of the symmetry-invariant sort spec: the sign of a permutation, odd
transpositions, and the parity invariant of the 8-puzzle.

Built on Stage 5's inversion count inv, Stage 6's step lemmas (one adjacent
transposition changes inv by exactly one) and words, and Stage 8's evalW-++.
inv is opaque, so every sign below is computed through those lemmas, never by
normalising inv. Cubical's compEquiv f g is g ∘ f (diagrammatic order).

(1) Sign (any n):
      sgn w          = par (inv (equivFun w))             -- false = even, true = odd
      sgn-left       : sgn (s_g ∘ w) ≡ not (sgn w)
      sgn-right      : sgn (w ∘ s_g) ≡ not (sgn w)
      sgn-word       : sgn (evalW ws) ≡ par (length ws)
      sgn-comp       : sgn (σ ∘ τ) ≡ sgn σ ⊕ sgn τ         -- homomorphism to ℤ/2 = (Bool, ⊕)
      sgn-gen        : sgn (sE g) ≡ true                   -- adjacent transpositions are odd

(2) Transpositions (any n): trE a b swaps the positions a ≠ b.
      tWord d a c    = s_a (tWord d (a+1) c) s_a,  c = a + d + 1, length 2d+1
      tWord-eval     : evalW (tWord d a c …) ≡ trE a c …   -- the word acts as the swap
      trE-odd        : sgn (trE a b ha hb ne) ≡ true       -- every transposition is odd

(3) The 8-puzzle. A board is τ : Fin 9 ≃ Fin 9, tile ↦ cell, tile 0 the blank.
    Cells are numbered r·3 + c; the colour of a cell is par (row + column).
    A legal slide exchanges the contents of two edge-adjacent cells, one of
    which holds the blank.
      sgn-move       : sgn (doMove τ m) ≡ not (sgn τ)
      blank-move     : colour of the blank's cell flips
      reach-invar    : Reachable τ₀ τ → invar τ ≡ invar τ₀  -- invar = sgn ⊕ colour
      reach-solved   : Reachable solved τ → sgn τ ≡ cellColour (blankAt τ)
      swap78-unreachable : ¬ Reachable solved swap78       -- tiles 7, 8 exchanged

-}
module SortSpec.Stage14 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Properties using (+-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool hiding (_≤_; _≟_)
open import Cubical.Data.Bool.Properties using (true≢false; notnot)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.List using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (length++)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary

open import SortSpec.Stage1 using (elemAt; toℕ<n)
open import SortSpec.Stage5
open import SortSpec.Stage6
open import SortSpec.Stage8

----------------------------------------------------------------------------
-- (0) parity of a natural number; Bool lemmas

par : ℕ → Bool
par zero = false
par (suc k) = not (par k)

⊕-not-l : (a b : Bool) → not a ⊕ b ≡ not (a ⊕ b)
⊕-not-l false b = refl
⊕-not-l true b = sym (notnot b)

⊕comm : (a b : Bool) → a ⊕ b ≡ b ⊕ a
⊕comm false false = refl
⊕comm false true = refl
⊕comm true false = refl
⊕comm true true = refl

⊕-true : (a : Bool) → a ⊕ true ≡ not a
⊕-true false = refl
⊕-true true = refl

not⊕not : (a b : Bool) → not a ⊕ not b ≡ a ⊕ b
not⊕not false b = notnot b
not⊕not true b = refl

⊕≡false : (a b : Bool) → a ⊕ b ≡ false → a ≡ b
⊕≡false false false _ = refl
⊕≡false false true p = ⊥.rec (true≢false p)
⊕≡false true false p = ⊥.rec (true≢false p)
⊕≡false true true _ = refl

par-+ : (a b : ℕ) → par (a + b) ≡ par a ⊕ par b
par-+ zero b = refl
par-+ (suc a) b = cong not (par-+ a b) ∙ sym (⊕-not-l (par a) (par b))

----------------------------------------------------------------------------
-- (1) the sign of a permutation

module _ {n : ℕ} where

  sgn : (Fin n ≃ Fin n) → Bool
  sgn w = par (inv (equivFun w))

  sgn-id : sgn (idEquiv (Fin n)) ≡ false
  sgn-id = cong par inv-id

  step→flip : {w w' : Fin n → Fin n} → StepResult w w'
    → par (inv w') ≡ not (par (inv w))
  step→flip (inl e) = cong par e
  step→flip {w} {w'} (inr e) =
    sym (notnot (par (inv w'))) ∙ cong not (cong par e)

  -- compEquiv w (sE g) = s_g ∘ w
  sgn-left : (w : Fin n ≃ Fin n) (g : Gen n)
    → sgn (compEquiv w (sE g)) ≡ not (sgn w)
  sgn-left w g = step→flip (inv-step-left w g)

  -- compEquiv (sE g) w = w ∘ s_g
  sgn-right : (w : Fin n ≃ Fin n) (g : Gen n)
    → sgn (compEquiv (sE g) w) ≡ not (sgn w)
  sgn-right w g = step→flip (inv-step w g)

  -- every adjacent transposition is odd
  sgn-gen : (g : Gen n) → sgn (sE g) ≡ true
  sgn-gen g = sgn-left (idEquiv _) g ∙ cong not sgn-id

  -- a word's length and its permutation's inversion count share parity
  sgn-word : (ws : Word n) → sgn (evalW ws) ≡ par (length ws)
  sgn-word [] = sgn-id
  sgn-word (g ∷ ws) = sgn-right (evalW ws) g ∙ cong not (sgn-word ws)

  wordFor : (w : Fin n ≃ Fin n) → Σ[ ws ∈ Word n ] evalW ws ≡ w
  wordFor w = fst (wordExists _ w refl) , fst (snd (wordExists _ w refl))

  -- sign is a homomorphism to (Bool, ⊕) = ℤ/2; compEquiv τ σ = σ ∘ τ
  sgn-comp : (σ τ : Fin n ≃ Fin n) → sgn (compEquiv τ σ) ≡ sgn σ ⊕ sgn τ
  sgn-comp σ τ =
      cong sgn (sym e)
    ∙ sgn-word (fst wτ ++ fst wσ)
    ∙ cong par (length++ (fst wτ) (fst wσ))
    ∙ par-+ (length (fst wτ)) (length (fst wσ))
    ∙ ⊕comm (par (length (fst wτ))) (par (length (fst wσ)))
    ∙ cong₂ _⊕_ (sym (sgn-word (fst wσ)) ∙ cong sgn (snd wσ))
               (sym (sgn-word (fst wτ)) ∙ cong sgn (snd wτ))
    where
    wσ = wordFor σ
    wτ = wordFor τ
    e : evalW (fst wτ ++ fst wσ) ≡ compEquiv τ σ
    e = evalW-++ (fst wτ) (fst wσ) ∙ cong₂ compEquiv (snd wτ) (snd wσ)

----------------------------------------------------------------------------
-- (2a) swapping two numbers

_≡ᵇℕ_ : ℕ → ℕ → Bool
zero  ≡ᵇℕ zero  = true
zero  ≡ᵇℕ suc _ = false
suc _ ≡ᵇℕ zero  = false
suc m ≡ᵇℕ suc l = m ≡ᵇℕ l

≡ᵇℕ-refl : (k : ℕ) → (k ≡ᵇℕ k) ≡ true
≡ᵇℕ-refl zero = refl
≡ᵇℕ-refl (suc k) = ≡ᵇℕ-refl k

≡ᵇℕ-true : (k l : ℕ) → (k ≡ᵇℕ l) ≡ true → k ≡ l
≡ᵇℕ-true zero    zero    _ = refl
≡ᵇℕ-true zero    (suc _) p = ⊥.rec (true≢false (sym p))
≡ᵇℕ-true (suc _) zero    p = ⊥.rec (true≢false (sym p))
≡ᵇℕ-true (suc k) (suc l) p = cong suc (≡ᵇℕ-true k l p)

≡ᵇℕ-false : {k l : ℕ} → ¬ k ≡ l → (k ≡ᵇℕ l) ≡ false
≡ᵇℕ-false {k} {l} ne = go (k ≡ᵇℕ l) refl
  where
  go : (t : Bool) → (k ≡ᵇℕ l) ≡ t → t ≡ false
  go true  e = ⊥.rec (ne (≡ᵇℕ-true k l e))
  go false _ = refl

-- swapℕ a b exchanges a and b and fixes everything else
swapℕ : ℕ → ℕ → ℕ → ℕ
swapℕ a b k = if (k ≡ᵇℕ a) then b else (if (k ≡ᵇℕ b) then a else k)

swapℕ-a : (a b : ℕ) → swapℕ a b a ≡ b
swapℕ-a a b = cong (λ t → if t then b else (if (a ≡ᵇℕ b) then a else a)) (≡ᵇℕ-refl a)

swapℕ-b : (a b : ℕ) → ¬ a ≡ b → swapℕ a b b ≡ a
swapℕ-b a b ne =
    cong (λ t → if t then b else (if (b ≡ᵇℕ b) then a else b)) (≡ᵇℕ-false (ne ∘ sym))
  ∙ cong (λ t → if false then b else (if t then a else b)) (≡ᵇℕ-refl b)

swapℕ-other : (a b k : ℕ) → ¬ k ≡ a → ¬ k ≡ b → swapℕ a b k ≡ k
swapℕ-other a b k ka kb =
    cong (λ t → if t then b else (if (k ≡ᵇℕ b) then a else k)) (≡ᵇℕ-false ka)
  ∙ cong (λ t → if false then b else (if t then a else k)) (≡ᵇℕ-false kb)

swapℕ² : (a b : ℕ) → ¬ a ≡ b → (k : ℕ) → swapℕ a b (swapℕ a b k) ≡ k
swapℕ² a b ne k = goA (k ≡ᵇℕ a) refl
  where
  goB : (tb : Bool) → (k ≡ᵇℕ b) ≡ tb → (k ≡ᵇℕ a) ≡ false → swapℕ a b (swapℕ a b k) ≡ k
  goB true eb _ =
    cong (swapℕ a b) (cong (swapℕ a b) (≡ᵇℕ-true k b eb) ∙ swapℕ-b a b ne)
    ∙ swapℕ-a a b ∙ sym (≡ᵇℕ-true k b eb)
  goB false eb ea = cong (swapℕ a b) step ∙ step
    where
    step : swapℕ a b k ≡ k
    step = swapℕ-other a b k
      (λ e → true≢false (sym (≡ᵇℕ-refl a) ∙ cong (_≡ᵇℕ a) (sym e) ∙ ea))
      (λ e → true≢false (sym (≡ᵇℕ-refl b) ∙ cong (_≡ᵇℕ b) (sym e) ∙ eb))
  goA : (ta : Bool) → (k ≡ᵇℕ a) ≡ ta → swapℕ a b (swapℕ a b k) ≡ k
  goA true ea =
    cong (swapℕ a b) (cong (swapℕ a b) (≡ᵇℕ-true k a ea) ∙ swapℕ-a a b)
    ∙ swapℕ-b a b ne ∙ sym (≡ᵇℕ-true k a ea)
  goA false ea = goB (k ≡ᵇℕ b) refl ea

swapℕ-sym : (a b k : ℕ) → ¬ a ≡ b → swapℕ a b k ≡ swapℕ b a k
swapℕ-sym a b k ne = go (k ≡ᵇℕ a) (k ≡ᵇℕ b) refl refl
  where
  go : (t u : Bool) → (k ≡ᵇℕ a) ≡ t → (k ≡ᵇℕ b) ≡ u
    → (if t then b else (if u then a else k)) ≡ (if u then a else (if t then b else k))
  go true  true  ea eb = ⊥.rec (ne (sym (≡ᵇℕ-true k a ea) ∙ ≡ᵇℕ-true k b eb))
  go true  false _ _ = refl
  go false true  _ _ = refl
  go false false _ _ = refl

swapℕ-suc : (a b k : ℕ) → swapℕ (suc a) (suc b) (suc k) ≡ suc (swapℕ a b k)
swapℕ-suc a b k = go (k ≡ᵇℕ a) (k ≡ᵇℕ b)
  where
  go : (t u : Bool)
    → (if t then suc b else (if u then suc a else suc k)) ≡ suc (if t then b else (if u then a else k))
  go true  _ = refl
  go false true = refl
  go false false = refl

-- any property of a, b and k holds of swapℕ a b k
swap-bound : (P : ℕ → Type) {a b k : ℕ} → P a → P b → P k → P (swapℕ a b k)
swap-bound P {a} {b} {k} pa pb pk = go (k ≡ᵇℕ a) (k ≡ᵇℕ b)
  where
  go : (t u : Bool) → P (if t then b else (if u then a else k))
  go true  _ = pb
  go false true = pa
  go false false = pk

-- Stage 6's swℕ i is the swap of i and i+1
swℕ-swap : (i k : ℕ) → swℕ i k ≡ swapℕ i (suc i) k
swℕ-swap zero zero = refl
swℕ-swap zero (suc zero) = refl
swℕ-swap zero (suc (suc k)) = refl
swℕ-swap (suc i) zero = refl
swℕ-swap (suc i) (suc k) = cong suc (swℕ-swap i k) ∙ sym (swapℕ-suc i (suc i) k)

-- conjugation: (a c) = s_a (a+1 c) s_a when a + 2 ≤ c
conjℕ : (a c k : ℕ) → suc (suc a) ≤ c → swapℕ a c k ≡ swℕ a (swapℕ (suc a) c (swℕ a k))
conjℕ zero zero k h = ⊥.rec (¬-<-zero h)
conjℕ zero (suc zero) k h = ⊥.rec (¬-<-zero (pred-≤-pred h))
conjℕ zero (suc (suc d)) zero h = refl
conjℕ zero (suc (suc d)) (suc zero) h = refl
conjℕ zero (suc (suc d)) (suc (suc m)) h = go (m ≡ᵇℕ d)
  where
  go : (t : Bool) → (if t then 0 else suc (suc m)) ≡ swℕ 0 (if t then 1 else suc (suc m))
  go true = refl
  go false = refl
conjℕ (suc a) zero k h = ⊥.rec (¬-<-zero h)
conjℕ (suc a) (suc c) zero h = refl
conjℕ (suc a) (suc c) (suc k) h =
    swapℕ-suc a c k
  ∙ cong suc (conjℕ a c k (pred-≤-pred h))
  ∙ cong (swℕ (suc a)) (sym (swapℕ-suc (suc a) c (swℕ a k)))

----------------------------------------------------------------------------
-- (2b) transpositions of Fin n

module _ {n : ℕ} where

  equivℕ : (e e' : Fin n ≃ Fin n)
    → ((x : Fin n) → toℕ (equivFun e x) ≡ toℕ (equivFun e' x)) → e ≡ e'
  equivℕ e e' h = equivEq (funExt λ x → toℕ-injective (h x))

  trF : (a b : ℕ) → a < n → b < n → Fin n → Fin n
  trF a b ha hb x = pos (swapℕ a b (toℕ x)) (swap-bound (_< n) ha hb (toℕ<n x))

  toℕ-trF : (a b : ℕ) (ha : a < n) (hb : b < n) (x : Fin n)
    → toℕ (trF a b ha hb x) ≡ swapℕ a b (toℕ x)
  toℕ-trF a b ha hb x = toℕ-pos _ _

  trF² : (a b : ℕ) (ha : a < n) (hb : b < n) → ¬ a ≡ b
    → (x : Fin n) → trF a b ha hb (trF a b ha hb x) ≡ x
  trF² a b ha hb ne x = toℕ-injective
    (toℕ-trF a b ha hb _ ∙ cong (swapℕ a b) (toℕ-trF a b ha hb x) ∙ swapℕ² a b ne (toℕ x))

  -- the transposition (a b), a ≠ b
  trE : (a b : ℕ) → a < n → b < n → ¬ a ≡ b → Fin n ≃ Fin n
  trE a b ha hb ne = isoToEquiv
    (iso (trF a b ha hb) (trF a b ha hb) (trF² a b ha hb ne) (trF² a b ha hb ne))

  trE-sym : (a b : ℕ) (ha : a < n) (hb : b < n) (ne : ¬ a ≡ b)
    → trE a b ha hb ne ≡ trE b a hb ha (ne ∘ sym)
  trE-sym a b ha hb ne = equivℕ _ _ λ x →
    toℕ-trF a b ha hb x ∙ swapℕ-sym a b (toℕ x) ne ∙ sym (toℕ-trF b a hb ha x)

  trE-conj : (a c : ℕ) (ha : a < n) (hc : c < n) (ne : ¬ a ≡ c)
    (h : suc a < n) (ne' : ¬ suc a ≡ c) (hac : suc (suc a) ≤ c)
    → trE a c ha hc ne ≡ compEquiv (sE (a , h)) (compEquiv (trE (suc a) c h hc ne') (sE (a , h)))
  trE-conj a c ha hc ne h ne' hac = equivℕ _ _ λ x →
      toℕ-trF a c ha hc x
    ∙ conjℕ a c (toℕ x) hac
    ∙ cong (λ m → swℕ a (swapℕ (suc a) c m)) (sym (toℕ-sw a h x))
    ∙ cong (swℕ a) (sym (toℕ-trF (suc a) c h hc (sw a x)))
    ∙ sym (toℕ-sw a h (trF (suc a) c h hc (sw a x)))

  -- the explicit word for (a c), c = a + d + 1: s_a s_{a+1} … s_{c-1} … s_{a+1} s_a
  hac-of : (d a c : ℕ) → c ≡ suc (suc d + a) → suc (suc a) ≤ c
  hac-of d a c e = d , (+-suc d (suc a) ∙ cong suc (+-suc d a) ∙ sym e)

  e-of : (d a c : ℕ) → c ≡ suc (suc d + a) → c ≡ suc (d + suc a)
  e-of d a c e = e ∙ cong suc (sym (+-suc d a))

  tWord : (d a c : ℕ) → c ≡ suc (d + a) → c < n → Word n
  tWord zero a c e hc = (a , subst (_< n) e hc) ∷ []
  tWord (suc d) a c e hc =
    (a , <-trans (hac-of d a c e) hc)
      ∷ (tWord d (suc a) c (e-of d a c e) hc ++ ((a , <-trans (hac-of d a c e) hc) ∷ []))

  tWord-odd : (d a c : ℕ) (e : c ≡ suc (d + a)) (hc : c < n)
    → par (length (tWord d a c e hc)) ≡ true
  tWord-odd zero a c e hc = refl
  tWord-odd (suc d) a c e hc =
      cong (λ m → not (par m)) (length++ W (g ∷ []))
    ∙ cong not (par-+ (length W) 1)
    ∙ cong not (⊕-true (par (length W)))
    ∙ notnot _
    ∙ tWord-odd d (suc a) c (e-of d a c e) hc
    where
    g : Gen n
    g = a , <-trans (hac-of d a c e) hc
    W : Word n
    W = tWord d (suc a) c (e-of d a c e) hc

  tWord-eval : (d a c : ℕ) (e : c ≡ suc (d + a)) (hc : c < n) (ha : a < n) (ne : ¬ a ≡ c)
    → evalW (tWord d a c e hc) ≡ trE a c ha hc ne
  tWord-eval zero a c e hc ha ne = equivℕ _ _ λ x →
      toℕ-sw a h x
    ∙ swℕ-swap a (toℕ x)
    ∙ cong (λ m → swapℕ a m (toℕ x)) (sym e)
    ∙ sym (toℕ-trF a c ha hc x)
    where
    h : suc a < n
    h = subst (_< n) e hc
  tWord-eval (suc d) a c e hc ha ne =
      cong (compEquiv (sE g))
        (evalW-++ W (g ∷ []) ∙ cong₂ compEquiv (tWord-eval d (suc a) c (e-of d a c e) hc h ne') single)
    ∙ sym (trE-conj a c ha hc ne h ne' hac)
    where
    hac : suc (suc a) ≤ c
    hac = hac-of d a c e
    h : suc a < n
    h = <-trans hac hc
    ne' : ¬ suc a ≡ c
    ne' q = ¬m<m (subst (suc a <_) (sym q) hac)
    g : Gen n
    g = a , h
    W : Word n
    W = tWord d (suc a) c (e-of d a c e) hc
    single : evalW (g ∷ []) ≡ sE g
    single = equivEq refl

  trE-odd-d : (d a c : ℕ) (e : c ≡ suc (d + a)) (hc : c < n) (ha : a < n) (ne : ¬ a ≡ c)
    → sgn (trE a c ha hc ne) ≡ true
  trE-odd-d d a c e hc ha ne =
      cong sgn (sym (tWord-eval d a c e hc ha ne))
    ∙ sgn-word (tWord d a c e hc)
    ∙ tWord-odd d a c e hc

  -- every transposition is odd
  trE-odd : (a b : ℕ) (ha : a < n) (hb : b < n) (ne : ¬ a ≡ b) → sgn (trE a b ha hb ne) ≡ true
  trE-odd a b ha hb ne = go (a ≟ b)
    where
    go : Trichotomy a b → sgn (trE a b ha hb ne) ≡ true
    go (lt (k , p)) = trE-odd-d k a b (sym p ∙ +-suc k a) hb ha ne
    go (eq q) = ⊥.rec (ne q)
    go (gt (k , p)) =
      cong sgn (trE-sym a b ha hb ne) ∙ trE-odd-d k b a (sym p ∙ +-suc k b) ha hb (ne ∘ sym)

----------------------------------------------------------------------------
-- (3) the 8-puzzle

-- cell r c of the 3×3 board
cell : ℕ → ℕ → ℕ
cell r c = r · 3 + c

-- (row , column) of a cell number
rcOf : ℕ → ℕ × ℕ
rcOf zero = 0 , 0
rcOf (suc p) = next (rcOf p)
  where
  next : ℕ × ℕ → ℕ × ℕ
  next (r , c) = if c ≡ᵇℕ 2 then (suc r , 0) else (r , suc c)

rcOf-cell : (r c : ℕ) → r < 3 → c < 3 → rcOf (cell r c) ≡ (r , c)
rcOf-cell r (suc (suc (suc c))) _ hc = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred hc))))
rcOf-cell (suc (suc (suc r))) c hr _ = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred hr))))
rcOf-cell zero zero _ _ = refl
rcOf-cell zero (suc zero) _ _ = refl
rcOf-cell zero (suc (suc zero)) _ _ = refl
rcOf-cell (suc zero) zero _ _ = refl
rcOf-cell (suc zero) (suc zero) _ _ = refl
rcOf-cell (suc zero) (suc (suc zero)) _ _ = refl
rcOf-cell (suc (suc zero)) zero _ _ = refl
rcOf-cell (suc (suc zero)) (suc zero) _ _ = refl
rcOf-cell (suc (suc zero)) (suc (suc zero)) _ _ = refl

-- chessboard colour of a cell: par (row + column)
cellColour : ℕ → Bool
cellColour p = par (fst (rcOf p) + snd (rcOf p))

-- the twelve edges of the grid
data Slide : ℕ → ℕ → Type where
  horiz : (r c : ℕ) → r < 3 → c < 2 → Slide (cell r c) (cell r (suc c))
  vert  : (r c : ℕ) → r < 2 → c < 3 → Slide (cell r c) (cell (suc r) c)

SlideFacts : ℕ → ℕ → Type
SlideFacts u v = (u < 9) × ((v < 9) × ((¬ u ≡ v) × (cellColour v ≡ not (cellColour u))))

mkF : (u v : ℕ) → (9 ∸ suc u) + suc u ≡ 9 → (9 ∸ suc v) + suc v ≡ 9
  → (v ∸ suc u) + suc u ≡ v → cellColour v ≡ not (cellColour u) → SlideFacts u v
mkF u v p q r s = (_ , p) , (_ , q) , (λ e → ¬m<m (subst (_< v) e (_ , r))) , s

-- both ends are cells, they differ, and their colours differ
slideFacts : {u v : ℕ} → Slide u v → SlideFacts u v
slideFacts (horiz r (suc (suc c)) _ hc) = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred hc)))
slideFacts (horiz (suc (suc (suc r))) c hr _) =
  ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred hr))))
slideFacts (horiz zero zero _ _) = mkF _ _ refl refl refl refl
slideFacts (horiz zero (suc zero) _ _) = mkF _ _ refl refl refl refl
slideFacts (horiz (suc zero) zero _ _) = mkF _ _ refl refl refl refl
slideFacts (horiz (suc zero) (suc zero) _ _) = mkF _ _ refl refl refl refl
slideFacts (horiz (suc (suc zero)) zero _ _) = mkF _ _ refl refl refl refl
slideFacts (horiz (suc (suc zero)) (suc zero) _ _) = mkF _ _ refl refl refl refl
slideFacts (vert r (suc (suc (suc c))) _ hc) =
  ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred hc))))
slideFacts (vert (suc (suc r)) c hr _) = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred hr)))
slideFacts (vert zero zero _ _) = mkF _ _ refl refl refl refl
slideFacts (vert zero (suc zero) _ _) = mkF _ _ refl refl refl refl
slideFacts (vert zero (suc (suc zero)) _ _) = mkF _ _ refl refl refl refl
slideFacts (vert (suc zero) zero _ _) = mkF _ _ refl refl refl refl
slideFacts (vert (suc zero) (suc zero) _ _) = mkF _ _ refl refl refl refl
slideFacts (vert (suc zero) (suc (suc zero)) _ _) = mkF _ _ refl refl refl refl

trOf : {u v : ℕ} → SlideFacts u v → Fin 9 ≃ Fin 9
trOf {u} {v} f = trE u v (fst f) (fst (snd f)) (fst (snd (snd f)))

trOf-odd : {u v : ℕ} (f : SlideFacts u v) → sgn (trOf f) ≡ true
trOf-odd {u} {v} f = trE-odd u v (fst f) (fst (snd f)) (fst (snd (snd f)))

-- the cell swap of a slide
slideE : {u v : ℕ} → Slide u v → Fin 9 ≃ Fin 9
slideE s = trOf (slideFacts s)

-- a board: tile ↦ cell; tile 0 (fzero) is the blank
Board : Type
Board = Fin 9 ≃ Fin 9

blankAt : Board → ℕ
blankAt τ = toℕ (equivFun τ fzero)

-- a legal move: an edge of the grid with the blank at one end
Move : Board → Type
Move τ = Σ[ u ∈ ℕ ] Σ[ v ∈ ℕ ] Slide u v × ((blankAt τ ≡ u) ⊎ (blankAt τ ≡ v))

-- the contents of cells u and v are exchanged: τ' = swap ∘ τ
doMove : (τ : Board) → Move τ → Board
doMove τ (u , v , s , _) = compEquiv τ (slideE s)

sgn-move : (τ : Board) (m : Move τ) → sgn (doMove τ m) ≡ not (sgn τ)
sgn-move τ (u , v , s , _) = sgn-comp (slideE s) τ ∙ cong (_⊕ sgn τ) (trOf-odd (slideFacts s))

blank-move : (τ : Board) (m : Move τ)
  → cellColour (blankAt (doMove τ m)) ≡ not (cellColour (blankAt τ))
blank-move τ (u , v , s , inl p) =
    cong cellColour (toℕ-trF u v ha hb (equivFun τ fzero) ∙ cong (swapℕ u v) p ∙ swapℕ-a u v)
  ∙ col
  ∙ cong (λ m → not (cellColour m)) (sym p)
  where
  f = slideFacts s
  ha = fst f
  hb = fst (snd f)
  col = snd (snd (snd f))
blank-move τ (u , v , s , inr p) =
    cong cellColour (toℕ-trF u v ha hb (equivFun τ fzero) ∙ cong (swapℕ u v) p ∙ swapℕ-b u v ne)
  ∙ sym (notnot (cellColour u))
  ∙ cong not (sym col)
  ∙ cong (λ m → not (cellColour m)) (sym p)
  where
  f = slideFacts s
  ha = fst f
  hb = fst (snd f)
  ne = fst (snd (snd f))
  col = snd (snd (snd f))

-- sign ⊕ blank colour is invariant under every slide
invar : Board → Bool
invar τ = sgn τ ⊕ cellColour (blankAt τ)

invar-move : (τ : Board) (m : Move τ) → invar (doMove τ m) ≡ invar τ
invar-move τ m = cong₂ _⊕_ (sgn-move τ m) (blank-move τ m) ∙ not⊕not (sgn τ) (cellColour (blankAt τ))

data Reachable (τ₀ : Board) : Board → Type where
  start : Reachable τ₀ τ₀
  move  : {τ : Board} → Reachable τ₀ τ → (m : Move τ) → Reachable τ₀ (doMove τ m)

reach-invar : {τ₀ τ : Board} → Reachable τ₀ τ → invar τ ≡ invar τ₀
reach-invar start = refl
reach-invar (move {τ} r m) = invar-move τ m ∙ reach-invar r

unreachable : {τ₀ τ : Board} → ¬ invar τ ≡ invar τ₀ → ¬ Reachable τ₀ τ
unreachable ne r = ne (reach-invar r)

-- the solved board: tile k on cell k, blank on cell 0 (colour false)
solved : Board
solved = idEquiv (Fin 9)

invar-solved : invar solved ≡ false
invar-solved = cong (_⊕ false) sgn-id

-- from the solved board: sign ≡ colour of the blank's cell
reach-solved : {τ : Board} → Reachable solved τ → sgn τ ≡ cellColour (blankAt τ)
reach-solved r = ⊕≡false _ _ (reach-invar r ∙ invar-solved)

-- tiles 7 and 8 exchanged, blank home: the classic unsolvable position
swap78 : Board
swap78 = sE (7 , (0 , refl))

swap78-unreachable : ¬ Reachable solved swap78
swap78-unreachable r = true≢false (sym (sgn-gen (7 , (0 , refl))) ∙ reach-solved r)
