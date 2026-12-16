{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 6 of the symmetry-invariant sort spec.

(A) inv is reduced-word length. With adjacent transpositions s_i
    (sw i, i + 1 < n) and words evaluated by evalW:
      inv-step      : inv (w ∘ s_i) ≡ suc (inv w)  or  suc (inv (w ∘ s_i)) ≡ inv w
      inv-step-left : the same for s_i ∘ w
      wordLower     : inv (evalW ws) ≤ length ws
      wordExists    : every w has a word of length inv w (bubble-sort a descent)
      invIsWordLength : inv w is the least length of a word for w.

(B) The k-bin fibre is the coset space S_n / ∏ S_{n_i} (Grassmannian for
    k = 2). For a composition ns of n, with W = slice-preserving
    permutations and R π π' = "π' ∈ π W":
      colourings≃reps : Colourings ≃ Reps
      cosets≃reps     : (Fin n ≃ Fin n) / R ≃ Reps
      cosets≃colourings, and Grass2.grassmannian for ns = two a b.
    Colourings = maps Fin n → Fin k with fibre sizes ns (the fibre of
    Stage 2's Bins over baseBAut, binsFiber); Reps = permutations that are
    increasing on every slice (Stage 4/5 minimal representatives).

As before, sort is only used through the opaque srt (srt-pres / srt-unique),
and inv only through its Stage 5 lemmas.

-}
module SortSpec.Stage6 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Functions.Fibration using (fiberEquiv)

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sum.Properties using (⊎-equiv; ⊎-swap-≃)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.SumFin.Properties using (isContrSumFin1)
open import Cubical.Data.List using (List; []; _∷_; length)

import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.SetQuotients as SQ
open SQ using (_/_; [_]; eq/; squash/)

open import Cubical.Relation.Nullary

open import SortSpec.BAut

open import SortSpec.Stage1 using (LinOrd; stdOrd; _≤F_; elemAt; toℕ<n)
open import SortSpec.Stage2 using (Bins; two)
open import SortSpec.Stage4
open import SortSpec.Stage5

----------------------------------------------------------------------------
-- (A) adjacent transpositions

swℕ : ℕ → ℕ → ℕ
swℕ zero zero = 1
swℕ zero (suc zero) = 0
swℕ zero (suc (suc m)) = suc (suc m)
swℕ (suc i) zero = 0
swℕ (suc i) (suc m) = suc (swℕ i m)

swℕ-i : (i : ℕ) → swℕ i i ≡ suc i
swℕ-i zero = refl
swℕ-i (suc i) = cong suc (swℕ-i i)

swℕ-si : (i : ℕ) → swℕ i (suc i) ≡ i
swℕ-si zero = refl
swℕ-si (suc i) = cong suc (swℕ-si i)

-- s_i keeps the order of every pair except (i , i+1)
swℕ-mono : (i m m' : ℕ) → m < m' → ¬ ((m ≡ i) × (m' ≡ suc i)) → swℕ i m < swℕ i m'
swℕ-mono zero zero zero q _ = ⊥.rec (¬-<-zero q)
swℕ-mono zero zero (suc zero) q ns = ⊥.rec (ns (refl , refl))
swℕ-mono zero zero (suc (suc m')) q _ = suc-≤-suc (suc-≤-suc zero-≤)
swℕ-mono zero (suc zero) zero q _ = ⊥.rec (¬-<-zero q)
swℕ-mono zero (suc zero) (suc zero) q _ = ⊥.rec (irr q)
swℕ-mono zero (suc zero) (suc (suc m')) q _ = suc-≤-suc zero-≤
swℕ-mono zero (suc (suc m)) zero q _ = ⊥.rec (¬-<-zero q)
swℕ-mono zero (suc (suc m)) (suc zero) q _ = ⊥.rec (¬-<-zero (pred-≤-pred q))
swℕ-mono zero (suc (suc m)) (suc (suc m')) q _ = q
swℕ-mono (suc i) zero zero q _ = ⊥.rec (¬-<-zero q)
swℕ-mono (suc i) zero (suc m') q _ = suc-≤-suc zero-≤
swℕ-mono (suc i) (suc m) zero q _ = ⊥.rec (¬-<-zero q)
swℕ-mono (suc i) (suc m) (suc m') q ns =
  suc-≤-suc (swℕ-mono i m m' (pred-≤-pred q) (λ e → ns (cong suc (fst e) , cong suc (snd e))))

-- s_i on Fin n (the identity when i + 1 ≥ n); split on i first
swF : ℕ → (n : ℕ) → Fin n → Fin n
swF zero zero ()
swF zero (suc zero) x = x
swF zero (suc (suc n)) (inl tt) = inr (inl tt)
swF zero (suc (suc n)) (inr (inl tt)) = inl tt
swF zero (suc (suc n)) (inr (inr x)) = inr (inr x)
swF (suc i) zero ()
swF (suc i) (suc n) (inl tt) = inl tt
swF (suc i) (suc n) (inr x) = inr (swF i n x)

sw : {n : ℕ} → ℕ → Fin n → Fin n
sw {n} i = swF i n

sw² : {n : ℕ} (i : ℕ) (x : Fin n) → sw i (sw i x) ≡ x
sw² {zero} zero ()
sw² {suc zero} zero x = refl
sw² {suc (suc n)} zero (inl tt) = refl
sw² {suc (suc n)} zero (inr (inl tt)) = refl
sw² {suc (suc n)} zero (inr (inr x)) = refl
sw² {zero} (suc i) ()
sw² {suc n} (suc i) (inl tt) = refl
sw² {suc n} (suc i) (inr x) = cong inr (sw² i x)

toℕ-sw : {n : ℕ} (i : ℕ) → suc i < n → (x : Fin n) → toℕ (sw i x) ≡ swℕ i (toℕ x)
toℕ-sw {zero} zero h ()
toℕ-sw {suc zero} zero h x = ⊥.rec (¬-<-zero (pred-≤-pred h))
toℕ-sw {suc (suc n)} zero h (inl tt) = refl
toℕ-sw {suc (suc n)} zero h (inr (inl tt)) = refl
toℕ-sw {suc (suc n)} zero h (inr (inr x)) = refl
toℕ-sw {zero} (suc i) h ()
toℕ-sw {suc n} (suc i) h (inl tt) = refl
toℕ-sw {suc n} (suc i) h (inr x) = cong suc (toℕ-sw i (pred-≤-pred h) x)

-- generators and words
Gen : ℕ → Type
Gen n = Σ[ i ∈ ℕ ] (suc i < n)

sE : {n : ℕ} → Gen n → Fin n ≃ Fin n
sE g = isoToEquiv (iso (sw (fst g)) (sw (fst g)) (sw² (fst g)) (sw² (fst g)))

Word : ℕ → Type
Word n = List (Gen n)

-- evalW (g ∷ ws) = evalW ws ∘ s_g
evalW : {n : ℕ} → Word n → Fin n ≃ Fin n
evalW [] = idEquiv _
evalW (g ∷ ws) = compEquiv (sE g) (evalW ws)

pos : {n : ℕ} (m : ℕ) → m < n → Fin n
pos m h = fst (elemAt m h)

toℕ-pos : {n : ℕ} (m : ℕ) (h : m < n) → toℕ (pos m h) ≡ m
toℕ-pos m h = snd (elemAt m h)

-- one adjacent transposition changes inv by exactly one
module Adj {n : ℕ} (i : ℕ) (h : suc i < n) (x y : Fin n) (hx : toℕ x ≡ i) (hy : toℕ y ≡ suc i) where

  s : Fin n → Fin n
  s = sw i

  sx : s x ≡ y
  sx = toℕ-injective (toℕ-sw i h x ∙ cong (swℕ i) hx ∙ swℕ-i i ∙ sym hy)

  sy : s y ≡ x
  sy = toℕ-injective (toℕ-sw i h y ∙ cong (swℕ i) hy ∙ swℕ-si i ∙ sym hx)

  Special : Fin n × Fin n → Type
  Special (u , v) = (toℕ u ≡ i) × (toℕ v ≡ suc i)

  isPropSpecial : (uv : Fin n × Fin n) → isProp (Special uv)
  isPropSpecial uv = isProp× (isSetℕ _ _) (isSetℕ _ _)

  decSpecial : (uv : Fin n × Fin n) → Dec (Special uv)
  decSpecial (u , v) = go (discreteℕ (toℕ u) i) (discreteℕ (toℕ v) (suc i))
    where
    go : Dec (toℕ u ≡ i) → Dec (toℕ v ≡ suc i) → Dec (Special (u , v))
    go (yes a) (yes b) = yes (a , b)
    go (yes a) (no ¬b) = no (λ q → ¬b (snd q))
    go (no ¬a) _ = no (λ q → ¬a (fst q))

  order : (u v : Fin n) → toℕ u < toℕ v → ¬ Special (u , v) → toℕ (s u) < toℕ (s v)
  order u v uv ns =
    subst2 _<_ (sym (toℕ-sw i h u)) (sym (toℕ-sw i h v)) (swℕ-mono i (toℕ u) (toℕ v) uv ns)

  module Up (w : Fin n → Fin n) (asc : toℕ (w x) < toℕ (w y)) where

    ws : Fin n → Fin n
    ws u = w (s u)

    SP : InvPair ws → Type
    SP q = Special (fst q)

    private
      ctr : Σ (InvPair ws) SP
      ctr = ((x , y) , subst2 _<_ (sym hx) (sym hy) ≤-refl
                     , subst2 (λ a b → toℕ (w a) < toℕ (w b)) (sym sy) (sym sx) asc) , hx , hy

      prSP : isProp (Σ (InvPair ws) SP)
      prSP ((uv , q) , hu , hv) ((uv' , q') , hu' , hv') =
        Σ≡Prop (λ q → isPropSpecial (fst q))
          (Σ≡Prop (isPropInvP ws)
            (ΣPathP (toℕ-injective (hu ∙ sym hu') , toℕ-injective (hv ∙ sym hv'))))

    isContrSP : isContr (Σ (InvPair ws) SP)
    isContrSP = inhProp→isContr ctr prSP

    private
      fw : Σ (InvPair ws) (λ q → ¬ SP q) → InvPair w
      fw (((u , v) , uv , wvu) , ns) = (s u , s v) , order u v uv ns , wvu

      bw : InvPair w → Σ (InvPair ws) (λ q → ¬ SP q)
      bw ((c , d) , cd , wdc) = ((s c , s d) , order c d cd nsCD , wdc') , nsS
        where
        nsCD : ¬ Special (c , d)
        nsCD (hc , hd) = irr (<-trans asc
          (subst2 (λ a b → toℕ (w a) < toℕ (w b))
                  (toℕ-injective (hd ∙ sym hy)) (toℕ-injective (hc ∙ sym hx)) wdc))
        wdc' : toℕ (w (s (s d))) < toℕ (w (s (s c)))
        wdc' = subst2 (λ a b → toℕ (w a) < toℕ (w b)) (sym (sw² i d)) (sym (sw² i c)) wdc
        nsS : ¬ Special (s c , s d)
        nsS (hc , hd) = irr (<-trans (subst2 _<_ ec ed cd) ≤-refl)
          where
          ec : toℕ c ≡ suc i
          ec = cong toℕ (sym (sw² i c)) ∙ toℕ-sw i h (s c) ∙ cong (swℕ i) hc ∙ swℕ-i i
          ed : toℕ d ≡ i
          ed = cong toℕ (sym (sw² i d)) ∙ toℕ-sw i h (s d) ∙ cong (swℕ i) hd ∙ swℕ-si i

      isoNS : Iso (Σ (InvPair ws) (λ q → ¬ SP q)) (InvPair w)
      Iso.fun isoNS = fw
      Iso.inv isoNS = bw
      Iso.rightInv isoNS ((c , d) , _) = Σ≡Prop (isPropInvP w) (ΣPathP (sw² i c , sw² i d))
      Iso.leftInv isoNS (((u , v) , _) , _) =
        Σ≡Prop (λ _ → isProp¬ _) (Σ≡Prop (isPropInvP ws) (ΣPathP (sw² i u , sw² i v)))

    decomp : InvPair ws ≃ (InvPair w ⊎.⊎ Fin 1)
    decomp = compEquiv (decSplit SP (λ q → isPropSpecial (fst q)) (λ q → decSpecial (fst q)))
               (compEquiv (⊎-equiv (isContr→Equiv isContrSP isContrSumFin1) (isoToEquiv isoNS))
                          ⊎-swap-≃)

    inv-up : inv ws ≡ suc (inv w)
    inv-up = inv-⊎Fin ws w 1 decomp ∙ +-comm (inv w) 1

  inv-down : (w : Fin n → Fin n) → toℕ (w y) < toℕ (w x) → suc (inv (λ u → w (s u))) ≡ inv w
  inv-down w desc =
    sym (Up.inv-up (λ u → w (s u)) asc') ∙ inv-pointwise (λ u → w (s (s u))) w (λ u → cong w (sw² i u))
    where
    asc' : toℕ (w (s x)) < toℕ (w (s y))
    asc' = subst2 (λ a b → toℕ (w a) < toℕ (w b)) (sym sx) (sym sy) desc

module _ {n : ℕ} where

  StepResult : (w : Fin n → Fin n) (w' : Fin n → Fin n) → Type
  StepResult w w' = (inv w' ≡ suc (inv w)) ⊎.⊎ (suc (inv w') ≡ inv w)

  -- right multiplication: inv (w ∘ s_i) ≡ inv w ± 1
  inv-step : (w : Fin n ≃ Fin n) (g : Gen n)
    → StepResult (equivFun w) (λ u → equivFun w (sw (fst g) u))
  inv-step w (i , h) = go (toℕ (W x) ≟ toℕ (W y))
    where
    W : Fin n → Fin n
    W = equivFun w
    x y : Fin n
    x = pos i (<-trans ≤-refl h)
    y = pos (suc i) h
    module A = Adj i h x y (toℕ-pos _ _) (toℕ-pos _ _)
    go : Trichotomy (toℕ (W x)) (toℕ (W y)) → StepResult W (λ u → W (sw i u))
    go (lt q) = ⊎.inl (A.Up.inv-up W q)
    go (eq q) = ⊥.rec (irr (subst (λ z → z < suc i) e ≤-refl))
      where
      e : i ≡ suc i
      e = sym (toℕ-pos _ _)
        ∙ cong toℕ (sym (retEq w x) ∙ cong (invEq w) (toℕ-injective q) ∙ retEq w y)
        ∙ toℕ-pos _ _
    go (gt q) = ⊎.inr (A.inv-down W q)

  -- left multiplication: inv (s_i ∘ w) ≡ inv w ± 1
  inv-step-left : (w : Fin n ≃ Fin n) (g : Gen n)
    → StepResult (equivFun w) (λ u → sw (fst g) (equivFun w u))
  inv-step-left w g = ⊎.map (λ q → L ∙ q ∙ cong suc R) (λ q → cong suc L ∙ q ∙ R) (inv-step (invEquiv w) g)
    where
    ρ : Fin n ≃ Fin n
    ρ = compEquiv w (sE g)
    pt : (u : Fin n) → invEq ρ u ≡ invEq w (sw (fst g) u)
    pt u = sym (cong (invEq ρ) (cong (sw (fst g)) (secEq w _) ∙ sw² (fst g) u)) ∙ retEq ρ _
    L : inv (λ u → sw (fst g) (equivFun w u)) ≡ inv (λ u → invEq w (sw (fst g) u))
    L = invInv ρ ∙ inv-pointwise (invEq ρ) (λ u → invEq w (sw (fst g) u)) pt
    R : inv (invEq w) ≡ inv (equivFun w)
    R = sym (invInv w)

  -- no word is shorter than inv
  wordLower : (ws : Word n) → inv (equivFun (evalW ws)) ≤ length ws
  wordLower [] = subst (_≤ 0) (sym inv-id) ≤-refl
  wordLower (g ∷ ws) =
    ⊎.rec (λ e → subst (_≤ suc (length ws)) (sym e) (suc-≤-suc (wordLower ws)))
          (λ e → ≤-trans (subst (inv (λ u → equivFun (evalW ws) (sw (fst g) u)) ≤_) e (1 , refl))
                         (≤-trans (wordLower ws) (1 , refl)))
          (inv-step (evalW ws) g)

  -- searching Fin m
  decΣFin : {m : ℕ} (P : Fin m → Type) → ((x : Fin m) → Dec (P x)) → Dec (Σ (Fin m) P)
  decΣFin {zero} P d = no (λ q → fst q)
  decΣFin {suc m} P d = go (d (inl tt)) (decΣFin (λ x → P (inr x)) (λ x → d (inr x)))
    where
    go : Dec (P (inl tt)) → Dec (Σ (Fin m) (λ x → P (inr x))) → Dec (Σ (Fin (suc m)) P)
    go (yes q) _ = yes (inl tt , q)
    go (no ¬q) (yes (x , q)) = yes (inr x , q)
    go (no ¬q) (no ¬r) = no λ { (inl tt , q) → ¬q q ; (inr x , q) → ¬r (x , q) }

  Desc : (Fin n → Fin n) → Type
  Desc W = Σ[ x ∈ Fin n ] Σ[ y ∈ Fin n ] (suc (toℕ x) ≡ toℕ y) × (toℕ (W y) < toℕ (W x))

  decDesc : (W : Fin n → Fin n) → Dec (Desc W)
  decDesc W = decΣFin _ λ x → decΣFin _ λ y → go (discreteℕ (suc (toℕ x)) (toℕ y)) (<Dec (toℕ (W y)) (toℕ (W x)))
    where
    go : {A B : Type} → Dec A → Dec B → Dec (A × B)
    go (yes a) (yes b) = yes (a , b)
    go (yes a) (no ¬b) = no (λ q → ¬b (snd q))
    go (no ¬a) _ = no (λ q → ¬a (fst q))

  -- no adjacent descent ⇒ no inversion
  noDesc→noInv : (w : Fin n ≃ Fin n) → ¬ Desc (equivFun w) → ¬ InvPair (equivFun w)
  noDesc→noInv w nd ((u , v) , uv , wvu) = irr (<-trans (chain (fst uv) u v e) wvu)
    where
    W : Fin n → Fin n
    W = equivFun w
    adjInc : (x y : Fin n) → suc (toℕ x) ≡ toℕ y → toℕ (W x) < toℕ (W y)
    adjInc x y e = ¬≤→< λ le →
      ⊎.rec (λ lt' → nd (x , y , e , lt'))
            (λ q → irr (subst (λ z → toℕ x < z)
                          (e ∙ cong toℕ (sym (retEq w y) ∙ cong (invEq w) (toℕ-injective q) ∙ retEq w x))
                          ≤-refl))
            (≤-split le)
    chain : (d : ℕ) (x y : Fin n) → toℕ x + suc d ≡ toℕ y → toℕ (W x) < toℕ (W y)
    chain zero x y e = adjInc x y (sym (+-comm (toℕ x) 1) ∙ e)
    chain (suc d) x y e = <-trans (chain d x z (sym tz)) (adjInc z y (cong suc tz ∙ sym (+-suc _ _) ∙ e))
      where
      zb : toℕ x + suc d < n
      zb = <-trans (subst (toℕ x + suc d <_) e (k+< (toℕ x) ≤-refl)) (toℕ<n y)
      z : Fin n
      z = pos (toℕ x + suc d) zb
      tz : toℕ z ≡ toℕ x + suc d
      tz = toℕ-pos _ _
    e : toℕ u + suc (fst uv) ≡ toℕ v
    e = +-suc _ _ ∙ cong suc (+-comm (toℕ u) (fst uv)) ∙ sym (+-suc _ _) ∙ snd uv

  -- every w has a word of length inv w (bubble-sort a descent)
  wordExists : (m : ℕ) (w : Fin n ≃ Fin n) → inv (equivFun w) ≡ m
    → Σ[ ws ∈ Word n ] (evalW ws ≡ w) × (length ws ≡ m)
  wordExists zero w e = [] , sym (inv0→id w e) , refl
  wordExists (suc m) w e = go (decDesc (equivFun w))
    where
    W : Fin n → Fin n
    W = equivFun w
    go : Dec (Desc W) → Σ[ ws ∈ Word n ] (evalW ws ≡ w) × (length ws ≡ suc m)
    go (no nd) = ⊥.rec (snotz (sym e ∙ empty→inv≡0 W (noDesc→noInv w nd)))
    go (yes (x , y , adj , desc)) = (g ∷ fst r') , evalEq , cong suc (snd (snd r'))
      where
      h : suc (toℕ x) < n
      h = subst (_< n) (sym adj) (toℕ<n y)
      g : Gen n
      g = toℕ x , h
      w' : Fin n ≃ Fin n
      w' = compEquiv (sE g) w
      module A = Adj (toℕ x) h x y refl (sym adj)
      r' = wordExists m w' (injSuc (A.inv-down W desc ∙ e))
      evalEq : evalW (g ∷ fst r') ≡ w
      evalEq = cong (compEquiv (sE g)) (fst (snd r'))
             ∙ equivEq (funExt λ u → cong W (sw² (toℕ x) u))

  -- inv is the minimal word length
  invIsWordLength : (w : Fin n ≃ Fin n)
    → (Σ[ ws ∈ Word n ] (evalW ws ≡ w) × (length ws ≡ inv (equivFun w)))
    × ((ws : Word n) → evalW ws ≡ w → inv (equivFun w) ≤ length ws)
  invIsWordLength w = wordExists _ w refl
                    , λ ws q → subst (λ e → inv (equivFun e) ≤ length ws) q (wordLower ws)

----------------------------------------------------------------------------
-- (B) the bin fibre as a coset space

fiberPre : {A B C : Type} (e : A ≃ B) (g : B → C) (c : C) → isSet C
  → fiber (λ a → g (equivFun e a)) c ≃ fiber g c
fiberPre e g c isSetC = isoToEquiv i
  where
  i : Iso (fiber (λ a → g (equivFun e a)) c) (fiber g c)
  Iso.fun i (a , q) = equivFun e a , q
  Iso.inv i (b , q) = invEq e b , cong g (secEq e b) ∙ q
  Iso.rightInv i (b , q) = Σ≡Prop (λ _ → isSetC _ _) (secEq e b)
  Iso.leftInv i (a , q) = Σ≡Prop (λ _ → isSetC _ _) (retEq e a)

module Grass {n k : ℕ} (ns : Fin k → ℕ) (p : totalSum ns ≡ n) where
  open Slices ns p
  open Coset ns p

  -- k-colourings of Fin n with colour classes of sizes ns
  Colourings : Type
  Colourings = Σ[ f ∈ (Fin n → Fin k) ] ((j : Fin k) → ∥ fiber f j ≃ Fin (ns j) ∥₁)

  -- permutations increasing on every slice (minimal coset representatives)
  Reps : Type
  Reps = Σ[ σ ∈ Fin n ≃ Fin n ] IncOnSlices (equivFun σ)

  isPropInc : (f : Fin n → Fin n) → isProp (IncOnSlices f)
  isPropInc f = isPropΠ4 λ _ _ _ _ → isProp≤

  isSetReps : isSet Reps
  isSetReps = isSetΣ (isOfHLevel≃ 2 isSetFin isSetFin) (λ σ → isProp→isSet (isPropInc (equivFun σ)))

  private
    eSort : Fin n ≃ Fin n
    eSort = srt baseBAut stdOrd

    eSort≡id : eSort ≡ idEquiv (Fin n)
    eSort≡id = sym (srt-unique baseBAut stdOrd (idEquiv _) (λ _ _ → idEquiv _))

    eBin : (Fin n → Fin k) → Fin n ≃ Fin n
    eBin f = BinSort.e-bin-sort {n = n} {k = k} baseBAut stdOrd f

  σ≃ : (Fin n → Fin k) → Fin n ≃ Fin n
  σ≃ f = compEquiv (invEquiv (eBin f)) eSort

  opaque
    toRep : Colourings → Reps
    toRep c = σ≃ (fst c) , BinSort.Placement.σ-inc {n = n} {k = k} baseBAut stdOrd (fst c) ns p (snd c)

    toRep-fst : (c : Colourings) → fst (toRep c) ≡ σ≃ (fst c)
    toRep-fst c = refl

  colourOf : (Fin n ≃ Fin n) → Colourings
  colourOf σ = (λ u → slc (invEq σ u)) , λ j →
    ∣ compEquiv (fiberPre (invEquiv σ) slc j isSetFin)
        (compEquiv (fiberPre (invEquiv sliceEquiv) fst j isSetFin)
                   (fiberEquiv (λ i → Fin (ns i)) j)) ∣₁

  fromRep : Reps → Colourings
  fromRep r = colourOf (fst r)

  module _ (σ : Fin n ≃ Fin n) (inc : IncOnSlices (equivFun σ)) where
    private
      f : Fin n → Fin k
      f = fst (colourOf σ)

      fwd : (x y : Fin n) → BinSort._⊑L_ {n = n} {k = k} baseBAut stdOrd f x y
        → toℕ (invEq σ x) ≤ toℕ (invEq σ y)
      fwd x y (⊎.inl lt') = <-asym' λ qp → <-asym lt' (slc-mono (invEq σ y) (invEq σ x) qp)
      fwd x y (⊎.inr (e , le)) = <-asym' λ qp → <-asym
        (subst2 (λ a b → toℕ a < toℕ b) (secEq σ y) (secEq σ x)
          (incSame (equivFun σ) inc (invEq σ y) (invEq σ x) (toℕ-injective (sym e)) qp)) le

      bwd : (x y : Fin n) → toℕ (invEq σ x) ≤ toℕ (invEq σ y)
        → BinSort._⊑L_ {n = n} {k = k} baseBAut stdOrd f x y
      bwd x y le = ⊎.rec ltCase eqCase (≤-split le)
        where
        eqCase : toℕ (invEq σ x) ≡ toℕ (invEq σ y) → BinSort._⊑L_ {n = n} {k = k} baseBAut stdOrd f x y
        eqCase e = ⊎.inr (cong (λ z → toℕ (f z)) xy , subst (λ z → toℕ x ≤ toℕ z) xy ≤-refl)
          where
          xy : x ≡ y
          xy = sym (secEq σ x) ∙ cong (equivFun σ) (toℕ-injective e) ∙ secEq σ y
        ltCase : toℕ (invEq σ x) < toℕ (invEq σ y) → BinSort._⊑L_ {n = n} {k = k} baseBAut stdOrd f x y
        ltCase pq = ⊎.rec ⊎.inl
          (λ e → ⊎.inr (e , <-weaken (subst2 (λ a b → toℕ a < toℕ b) (secEq σ x) (secEq σ y)
                    (incSame (equivFun σ) inc (invEq σ x) (invEq σ y) (toℕ-injective e) pq))))
          (≤-split (slc-mono (invEq σ x) (invEq σ y) pq))

      eBin≡ : invEquiv σ ≡ eBin f
      eBin≡ = srt-unique baseBAut (BinSort.lexOrd {n = n} {k = k} baseBAut stdOrd f) (invEquiv σ)
        (λ x y → propBiimpl→Equiv (BinSort.isPropL {n = n} {k = k} baseBAut stdOrd f x y) isProp≤
                   (fwd x y) (bwd x y))

      invinv : (u : Fin n) → invEq (invEquiv σ) u ≡ equivFun σ u
      invinv u = cong (invEq (invEquiv σ)) (sym (retEq σ u)) ∙ retEq (invEquiv σ) (equivFun σ u)

    rt1 : toRep (colourOf σ) ≡ (σ , inc)
    rt1 = Σ≡Prop (λ τ → isPropInc (equivFun τ)) (toRep-fst (colourOf σ) ∙ equivEq (funExt pt))
      where
      pt : (u : Fin n) → equivFun (σ≃ f) u ≡ equivFun σ u
      pt u = (λ t → equivFun (eSort≡id t) (invEq (eBin f) u))
           ∙ cong (λ e → invEq e u) (sym eBin≡)
           ∙ invinv u

  module _ (f : Fin n → Fin k) (h : (j : Fin k) → ∥ fiber f j ≃ Fin (ns j) ∥₁) where
    private
      σf : Fin n ≃ Fin n
      σf = σ≃ f
      back : (u : Fin n) → equivFun σf (equivFun (eBin f) u) ≡ u
      back u = cong (equivFun eSort) (retEq (eBin f) u) ∙ (λ t → equivFun (eSort≡id t) u)
      eqv : (u : Fin n) → invEq σf u ≡ equivFun (eBin f) u
      eqv u = cong (invEq σf) (sym (back u)) ∙ retEq σf (equivFun (eBin f) u)

    slc-bin : (u : Fin n) → slc (invEq (σ≃ f) u) ≡ f u
    slc-bin u = cong slc (eqv u)
              ∙ cong slc (BinSort.Placement.binSort-place {n = n} {k = k} baseBAut stdOrd f ns p h u)
              ∙ slc-sl (f u) _

    rt2 : colourOf (σ≃ f) ≡ (f , h)
    rt2 = Σ≡Prop (λ g → isPropΠ λ _ → squash₁) (funExt slc-bin)

  colourings≃reps : Colourings ≃ Reps
  colourings≃reps = isoToEquiv (iso toRep fromRep secR retR)
    where
    secR : (r : Reps) → toRep (fromRep r) ≡ r
    secR r = rt1 (fst r) (snd r)
    retR : (c : Colourings) → fromRep (toRep c) ≡ c
    retR c = cong colourOf (toRep-fst c) ∙ rt2 (fst c) (snd c)

  -- left cosets π W, W = slice-preserving permutations (∏ S_{n_i})
  R : (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → Type
  R π π' = SlicePreserving (λ u → invEq π (equivFun π' u))

  colour-R : (π π' : Fin n ≃ Fin n) → R π π' → colourOf π ≡ colourOf π'
  colour-R π π' r = Σ≡Prop (λ g → isPropΠ λ _ → squash₁) (funExt λ u →
    cong (λ z → slc (invEq π z)) (sym (secEq π' u)) ∙ r (invEq π' u))

  -- the (unique, Stage 5) IncOnSlices representative of the coset π W
  rep : (Fin n ≃ Fin n) → Reps
  rep π = toRep (colourOf π)

  rep-R : (π : Fin n ≃ Fin n) → R π (fst (rep π))
  rep-R π v = cong (λ τ → slc (invEq π (equivFun τ v))) (toRep-fst (colourOf π))
            ∙ sym (slc-bin (fst (colourOf π)) (snd (colourOf π)) (equivFun σ v))
            ∙ cong slc (retEq σ v)
    where
    σ : Fin n ≃ Fin n
    σ = σ≃ (fst (colourOf π))

  Cosets : Type
  Cosets = (Fin n ≃ Fin n) / R

  cosets≃reps : Cosets ≃ Reps
  cosets≃reps = isoToEquiv (iso fwdQ bwdQ secQ retQ)
    where
    fwdQ : Cosets → Reps
    fwdQ = SQ.rec isSetReps rep (λ π π' r → cong toRep (colour-R π π' r))
    bwdQ : Reps → Cosets
    bwdQ r = [ fst r ]
    secQ : (r : Reps) → fwdQ (bwdQ r) ≡ r
    secQ r = rt1 (fst r) (snd r)
    retQ : (c : Cosets) → bwdQ (fwdQ c) ≡ c
    retQ = SQ.elimProp (λ _ → squash/ _ _) (λ π → sym (eq/ π (fst (rep π)) (rep-R π)))

  cosets≃colourings : Cosets ≃ Colourings
  cosets≃colourings = compEquiv cosets≃reps (invEquiv colourings≃reps)

-- Stage 2's bin data over the base point: the fibre of fst over baseBAut
-- is the type of colourings with profile ns (fibre of a Σ over a point)
binsFiber : {k : ℕ} (ns : Fin k → ℕ)
  → fiber (λ (B : Bins ns) → fst B) baseBAut ≃ Grass.Colourings ns refl
binsFiber {k} ns =
  fiberEquiv (λ Z → Σ[ f ∈ (⟨ Z ⟩ → Fin k) ] ((j : Fin k) → ∥ fiber f j ≃ Fin (ns j) ∥₁)) baseBAut

-- ... and therefore the coset space S_n / ∏ S_{n_i}
binsFiber≃cosets : {k : ℕ} (ns : Fin k → ℕ)
  → fiber (λ (B : Bins ns) → fst B) baseBAut ≃ Grass.Cosets ns refl
binsFiber≃cosets ns = compEquiv (binsFiber ns) (invEquiv (Grass.cosets≃colourings ns refl))

-- k = 2: S_{a+b} / (S_a × S_b) ≃ two-colourings with classes of sizes a, b
module Grass2 (a b : ℕ) where
  open Grass {n = a + b} {k = 2} (two a b) (cong (a +_) (+-zero b)) public

  grassmannian : Cosets ≃ Colourings
  grassmannian = cosets≃colourings

  grassmannianReps : Cosets ≃ Reps
  grassmannianReps = cosets≃reps

-- the k = 2 bin fibre is S_{a+b} / (S_a × S_b) (with n = a + (b + 0) = totalSum (two a b))
binsFiber₂ : (a b : ℕ)
  → fiber (λ (B : Bins (two a b)) → fst B) baseBAut ≃ Grass.Cosets (two a b) refl
binsFiber₂ a b = binsFiber≃cosets (two a b)
