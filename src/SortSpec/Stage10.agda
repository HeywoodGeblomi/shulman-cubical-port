{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 10 of the symmetry-invariant sort spec: the exchange and deletion
theorems for S_n with the adjacent transpositions s_i.

Convention (Stage 8): evalW (g ∷ ws) has function evalW ws ∘ s_g, and
evalW (ws₁ ++ ws₂) ≡ compEquiv (evalW ws₁) (evalW ws₂) (left word first).
So in the diagram-order product of PresGroup / SymGroup
  g ∷ ws   is  s · w        ws ∷ʳ g  is  w · s.

OneDel ws ws' : ws' is ws with exactly one letter removed (the position is
the depth of the 'here' constructor); SubW ws ws' : ws' is a subword.

(1) Length step / descent test. For g = s_i let x, y be positions i, i+1 and
    W = evalW ws:
      W x < W y  →  inv (W ∘ s_i) ≡ suc (inv W)                   (ascent)
      W y < W x  →  suc (inv (W ∘ s_i)) ≡ inv W                   (descent)
    lengthStep, ascOrDsc; for reduced ws: Reduced (g ∷ ws) iff ascent.

(2) Strong exchange (no reducedness needed): if positions a < b are an
    inversion of evalW ws, deleting one letter of ws gives a word whose
    evaluation is evalW ws ∘ (a b)                          (strongDel)

(3) Exchange.
      exchangeDsc : descent at s → s · w = word with one letter deleted
      exchangeL   : Reduced ws → ¬ Reduced (g ∷ ws)
                      → Σ ws' , OneDel ws ws' × evalW (g ∷ ws) ≡ evalW ws' × Reduced ws'
      exchangeR   : the same for ws ∷ʳ g (by reversal, evalW-rev)

(4) Deletion.
      deletion       : ¬ Reduced ws → two letters can be deleted, same evaluation
      reducedSubword : every word has a reduced subword with the same evaluation

Route for (2): induction on ws = h ∷ t. If (a , b) = (h , h+1), drop the
first letter. Otherwise s_h keeps a < b, so (s_h a , s_h b) is an inversion
of evalW t; the induction hypothesis deletes a letter of t, and conjugating the
transposition by s_h is free because everything is stated pointwise.

-}
module SortSpec.Stage10 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.List using (List; []; _∷_; _++_; length; rev; _∷ʳ_)
open import Cubical.Data.List.Properties using (rev-snoc; rev-rev)

open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)

open import SortSpec.Stage5 using (inv; invInv; inv-id)
open import SortSpec.Stage6
open import SortSpec.Stage8 using (evalW-rev)
open import SortSpec.Stage9 using (Reduced)

private
  irrℕ : {m : ℕ} → ¬ m < m
  irrℕ {zero} h = ¬-<-zero h
  irrℕ {suc m} h = irrℕ (pred-≤-pred h)

----------------------------------------------------------------------------
-- deleting letters

data OneDel {n : ℕ} : Word n → Word n → Type where
  here  : (g : Gen n) (ws : Word n) → OneDel (g ∷ ws) ws
  there : (g : Gen n) {ws ws' : Word n} → OneDel ws ws' → OneDel (g ∷ ws) (g ∷ ws')

-- SubW as a function into Type, by recursion on both words (no indexed matching)
SubW : {n : ℕ} → Word n → Word n → Type
SubW [] [] = Unit
SubW [] (_ ∷ _) = ⊥.⊥
SubW (g ∷ ws) [] = SubW ws []
SubW (g ∷ ws) (h ∷ ws') = ((g ≡ h) × SubW ws ws') ⊎.⊎ SubW ws (h ∷ ws')

sub[] : {n : ℕ} → SubW {n} [] []
sub[] = tt

keep : {n : ℕ} (g : Gen n) (ws ws' : Word n) → SubW ws ws' → SubW (g ∷ ws) (g ∷ ws')
keep g ws ws' p = ⊎.inl (refl , p)

skip : {n : ℕ} (g : Gen n) (ws ws' : Word n) → SubW ws ws' → SubW (g ∷ ws) ws'
skip g ws [] p = p
skip g ws (_ ∷ _) p = ⊎.inr p

swℕ-fix : (i m : ℕ) → ¬ (m ≡ i) → ¬ (m ≡ suc i) → swℕ i m ≡ m
swℕ-fix zero zero na nb = ⊥.rec (na refl)
swℕ-fix zero (suc zero) na nb = ⊥.rec (nb refl)
swℕ-fix zero (suc (suc m)) na nb = refl
swℕ-fix (suc i) zero na nb = refl
swℕ-fix (suc i) (suc m) na nb = cong suc (swℕ-fix i m (λ e → na (cong suc e)) (λ e → nb (cong suc e)))

module _ {n : ℕ} where

  evW : Word n → Fin n → Fin n
  evW ws = equivFun (evalW ws)

  OneDel-length : {ws ws' : Word n} → OneDel ws ws' → length ws ≡ suc (length ws')
  OneDel-length (here g ws) = refl
  OneDel-length (there g d) = cong suc (OneDel-length d)

  SubW-refl : (ws : Word n) → SubW ws ws
  SubW-refl [] = sub[] {n}
  SubW-refl (g ∷ ws) = keep g ws ws (SubW-refl ws)

  OneDel→SubW : {ws ws' : Word n} → OneDel ws ws' → SubW ws ws'
  OneDel→SubW (here g ws) = skip g ws ws (SubW-refl ws)
  OneDel→SubW (there g {ws} {ws'} d) = keep g ws ws' (OneDel→SubW {ws} {ws'} d)

  -- (words explicit so that SubW reduces)
  SubWT : (a b c : Word n) → SubW a b → SubW b c → SubW a c
  SubWT [] [] [] p q = tt
  SubWT [] [] (_ ∷ _) p q = ⊥.rec q
  SubWT [] (_ ∷ _) c p q = ⊥.rec p
  SubWT (g ∷ as) [] [] p q = p
  SubWT (g ∷ as) [] (_ ∷ _) p q = ⊥.rec q
  SubWT (g ∷ as) (h ∷ bs) [] (⊎.inl (_ , p)) q = SubWT as bs [] p q
  SubWT (g ∷ as) (h ∷ bs) [] (⊎.inr p) q = SubWT as (h ∷ bs) [] p q
  SubWT (g ∷ as) (h ∷ bs) (k ∷ cs) (⊎.inl (e , p)) (⊎.inl (e' , q)) =
    ⊎.inl (e ∙ e' , SubWT as bs cs p q)
  SubWT (g ∷ as) (h ∷ bs) (k ∷ cs) (⊎.inl (e , p)) (⊎.inr q) =
    ⊎.inr (SubWT as bs (k ∷ cs) p q)
  SubWT (g ∷ as) (h ∷ bs) (k ∷ cs) (⊎.inr p) q =
    ⊎.inr (SubWT as (h ∷ bs) (k ∷ cs) p q)

  SubW-trans = SubWT

  -- reversal
  OneDel-snoc : (p : Word n) (g : Gen n) → OneDel (p ++ (g ∷ [])) p
  OneDel-snoc [] g = here g []
  OneDel-snoc (h ∷ p) g = there h (OneDel-snoc p g)

  OneDel-++R : {a b : Word n} → OneDel a b → (c : Word n) → OneDel (a ++ c) (b ++ c)
  OneDel-++R (here g ws) c = here g (ws ++ c)
  OneDel-++R (there g d) c = there g (OneDel-++R d c)

  OneDel-rev : {a b : Word n} → OneDel a b → OneDel (rev a) (rev b)
  OneDel-rev (here g ws) = OneDel-snoc (rev ws) g
  OneDel-rev (there g d) = OneDel-++R (OneDel-rev d) (g ∷ [])

  length-++ : (a b : Word n) → length (a ++ b) ≡ length a + length b
  length-++ [] b = refl
  length-++ (g ∷ a) b = cong suc (length-++ a b)

  length-rev : (ws : Word n) → length (rev ws) ≡ length ws
  length-rev [] = refl
  length-rev (g ∷ ws) = length-++ (rev ws) (g ∷ []) ∙ +-comm (length (rev ws)) 1 ∙ cong suc (length-rev ws)

  Reduced[] : Reduced {n} []
  Reduced[] = sym inv-id

  decReduced : (ws : Word n) → Dec (Reduced ws)
  decReduced ws = discreteℕ _ _

  Reduced-rev : (ws : Word n) → Reduced ws → Reduced (rev ws)
  Reduced-rev ws red = length-rev ws ∙ red ∙ invInv (evalW ws)
                     ∙ cong (λ e → inv (equivFun e)) (sym (evalW-rev ws))

  Reduced-unrev : (ws : Word n) → Reduced (rev ws) → Reduced ws
  Reduced-unrev ws r = subst Reduced (rev-rev ws) (Reduced-rev (rev ws) r)

----------------------------------------------------------------------------
-- (1) the descent test

  posL posR : Gen n → Fin n
  posL g = pos (fst g) (<-trans ≤-refl (snd g))
  posR g = pos (suc (fst g)) (snd g)

  Asc Dsc : (Fin n ≃ Fin n) → Gen n → Type
  Asc w g = toℕ (equivFun w (posL g)) < toℕ (equivFun w (posR g))
  Dsc w g = toℕ (equivFun w (posR g)) < toℕ (equivFun w (posL g))

  ascUp : (w : Fin n ≃ Fin n) (g : Gen n) → Asc w g
    → inv (λ u → equivFun w (sw (fst g) u)) ≡ suc (inv (equivFun w))
  ascUp w (i , h) a = A.Up.inv-up (equivFun w) a
    where
    module A = Adj i h (pos i (<-trans ≤-refl h)) (pos (suc i) h) (toℕ-pos _ _) (toℕ-pos _ _)

  dscDown : (w : Fin n ≃ Fin n) (g : Gen n) → Dsc w g
    → suc (inv (λ u → equivFun w (sw (fst g) u))) ≡ inv (equivFun w)
  dscDown w (i , h) d = A.inv-down (equivFun w) d
    where
    module A = Adj i h (pos i (<-trans ≤-refl h)) (pos (suc i) h) (toℕ-pos _ _) (toℕ-pos _ _)

  ascOrDsc : (w : Fin n ≃ Fin n) (g : Gen n) → Asc w g ⊎.⊎ Dsc w g
  ascOrDsc w (i , h) = go (toℕ (W x) ≟ toℕ (W y))
    where
    W : Fin n → Fin n
    W = equivFun w
    x y : Fin n
    x = pos i (<-trans ≤-refl h)
    y = pos (suc i) h
    go : Trichotomy (toℕ (W x)) (toℕ (W y)) → Asc w (i , h) ⊎.⊎ Dsc w (i , h)
    go (lt q) = ⊎.inl q
    go (eq q) = ⊥.rec (irrℕ (subst (λ z → z < suc i) e ≤-refl))
      where
      e : i ≡ suc i
      e = sym (toℕ-pos _ _)
        ∙ cong toℕ (sym (retEq w x) ∙ cong (invEq w) (toℕ-injective q) ∙ retEq w y)
        ∙ toℕ-pos _ _
    go (gt q) = ⊎.inr q

  -- ℓ(s · w) = ℓ(w) ± 1, sign decided by the inversion test at (i , i+1)
  lengthStep : (g : Gen n) (ws : Word n)
    → (Asc (evalW ws) g → inv (evW (g ∷ ws)) ≡ suc (inv (evW ws)))
    × (Dsc (evalW ws) g → suc (inv (evW (g ∷ ws))) ≡ inv (evW ws))
  lengthStep g ws = ascUp (evalW ws) g , dscDown (evalW ws) g

  ascReduced : (g : Gen n) (ws : Word n) → Reduced ws → Asc (evalW ws) g → Reduced (g ∷ ws)
  ascReduced g ws red a = cong suc red ∙ sym (ascUp (evalW ws) g a)

  dscNotReduced : (g : Gen n) (ws : Word n) → Dsc (evalW ws) g → ¬ Reduced (g ∷ ws)
  dscNotReduced g ws d red' =
    irrℕ (≤-trans ≤-sucℕ (subst (_≤ length ws) (sym (cong suc red' ∙ dscDown (evalW ws) g d)) (wordLower ws)))

  notReduced→Dsc : (g : Gen n) (ws : Word n) → Reduced ws → ¬ Reduced (g ∷ ws) → Dsc (evalW ws) g
  notReduced→Dsc g ws red nr = ⊎.rec (λ a → ⊥.rec (nr (ascReduced g ws red a))) (λ d → d) (ascOrDsc (evalW ws) g)

----------------------------------------------------------------------------
-- (2) strong exchange: delete one letter to multiply by an inversion (a b)

  SwapAt : (V W : Fin n → Fin n) (a b : Fin n) → Type
  SwapAt V W a b = (V a ≡ W b) × (V b ≡ W a) × ((u : Fin n) → ¬ (u ≡ a) → ¬ (u ≡ b) → V u ≡ W u)

  sw-fix : (i : ℕ) → suc i < n → (u : Fin n) → ¬ (toℕ u ≡ i) → ¬ (toℕ u ≡ suc i) → sw i u ≡ u
  sw-fix i h u na nb = toℕ-injective (toℕ-sw i h u ∙ swℕ-fix i (toℕ u) na nb)

  strongDel : (ws : Word n) (a b : Fin n) → toℕ a < toℕ b → toℕ (evW ws b) < toℕ (evW ws a)
    → Σ[ ws' ∈ Word n ] OneDel ws ws' × SwapAt (evW ws') (evW ws) a b
  strongDel [] a b ab d = ⊥.rec (irrℕ (<-trans ab d))
  strongDel (g ∷ t) a b ab d = go (discreteℕ (toℕ a) i) (discreteℕ (toℕ b) (suc i))
    where
    i : ℕ
    i = fst g
    h : suc i < n
    h = snd g
    s : Fin n → Fin n
    s = sw i
    Res : Type
    Res = Σ[ ws' ∈ Word n ] OneDel (g ∷ t) ws' × SwapAt (evW ws') (evW (g ∷ t)) a b

    special : toℕ a ≡ i → toℕ b ≡ suc i → Res
    special ea eb = t , here g t , cong (evW t) (sym sb) , cong (evW t) (sym sa) , fix
      where
      sa : s a ≡ b
      sa = toℕ-injective (toℕ-sw i h a ∙ cong (swℕ i) ea ∙ swℕ-i i ∙ sym eb)
      sb : s b ≡ a
      sb = toℕ-injective (toℕ-sw i h b ∙ cong (swℕ i) eb ∙ swℕ-si i ∙ sym ea)
      fix : (u : Fin n) → ¬ (u ≡ a) → ¬ (u ≡ b) → evW t u ≡ evW t (s u)
      fix u na nb = cong (evW t) (sym (sw-fix i h u (λ e → na (toℕ-injective (e ∙ sym ea)))
                                                   (λ e → nb (toℕ-injective (e ∙ sym eb)))))

    generic : ¬ ((toℕ a ≡ i) × (toℕ b ≡ suc i)) → Res
    generic ns = (g ∷ fst r) , there g (fst (snd r)) , fst q , fst (snd q) , fix
      where
      ab' : toℕ (s a) < toℕ (s b)
      ab' = subst2 _<_ (sym (toℕ-sw i h a)) (sym (toℕ-sw i h b)) (swℕ-mono i (toℕ a) (toℕ b) ab ns)
      r = strongDel t (s a) (s b) ab' d
      q = snd (snd r)
      fix : (u : Fin n) → ¬ (u ≡ a) → ¬ (u ≡ b) → evW (fst r) (s u) ≡ evW t (s u)
      fix u na nb = snd (snd q) (s u) (λ e → na (sym (sw² i u) ∙ cong s e ∙ sw² i a))
                                      (λ e → nb (sym (sw² i u) ∙ cong s e ∙ sw² i b))

    go : Dec (toℕ a ≡ i) → Dec (toℕ b ≡ suc i) → Res
    go (yes ea) (yes eb) = special ea eb
    go (yes ea) (no nb) = generic (λ p → nb (snd p))
    go (no na) _ = generic (λ p → na (fst p))

  -- a swap at (i , i+1) is precomposition with s_i
  swapToStep : (V W : Fin n → Fin n) (g : Gen n) → SwapAt V W (posL g) (posR g)
    → (u : Fin n) → V u ≡ W (sw (fst g) u)
  swapToStep V W (i , h) (p1 , p2 , p3) u = go (discreteℕ (toℕ u) i) (discreteℕ (toℕ u) (suc i))
    where
    x y : Fin n
    x = pos i (<-trans ≤-refl h)
    y = pos (suc i) h
    module A = Adj i h x y (toℕ-pos _ _) (toℕ-pos _ _)
    go : Dec (toℕ u ≡ i) → Dec (toℕ u ≡ suc i) → V u ≡ W (sw i u)
    go (yes e) _ = subst (λ z → V z ≡ W (sw i z)) (sym ux) (p1 ∙ cong W (sym A.sx))
      where
      ux : u ≡ x
      ux = toℕ-injective (e ∙ sym (toℕ-pos _ _))
    go (no ne) (yes e) = subst (λ z → V z ≡ W (sw i z)) (sym uy) (p2 ∙ cong W (sym A.sy))
      where
      uy : u ≡ y
      uy = toℕ-injective (e ∙ sym (toℕ-pos _ _))
    go (no ne) (no ne') = p3 u (λ q → ne (cong toℕ q ∙ toℕ-pos _ _)) (λ q → ne' (cong toℕ q ∙ toℕ-pos _ _))
                        ∙ cong W (sym (sw-fix i h u ne ne'))

----------------------------------------------------------------------------
-- (3) exchange

  -- descent at s: s · w is w with one letter deleted
  exchangeDsc : (g : Gen n) (ws : Word n) → Dsc (evalW ws) g
    → Σ[ ws' ∈ Word n ] OneDel ws ws' × (evalW (g ∷ ws) ≡ evalW ws')
  exchangeDsc g ws d =
    fst r , fst (snd r) , equivEq (funExt λ u → sym (swapToStep (evW (fst r)) (evW ws) g (snd (snd r)) u))
    where
    lt' : toℕ (posL g) < toℕ (posR g)
    lt' = subst2 _<_ (sym (toℕ-pos _ _)) (sym (toℕ-pos _ _)) ≤-refl
    r = strongDel ws (posL g) (posR g) lt' d

  -- left exchange: ℓ(s · w) < ℓ(w) for reduced w
  exchangeL : (g : Gen n) (ws : Word n) → Reduced ws → ¬ Reduced (g ∷ ws)
    → Σ[ ws' ∈ Word n ] OneDel ws ws' × (evalW (g ∷ ws) ≡ evalW ws') × Reduced ws'
  exchangeL g ws red nr = fst r , fst (snd r) , snd (snd r) , red'
    where
    d : Dsc (evalW ws) g
    d = notReduced→Dsc g ws red nr
    r = exchangeDsc g ws d
    red' : Reduced (fst r)
    red' = injSuc (sym (OneDel-length (fst (snd r))) ∙ red ∙ sym (dscDown (evalW ws) g d))
         ∙ cong (λ e → inv (equivFun e)) (snd (snd r))

  -- right exchange: ℓ(w · s) < ℓ(w) for reduced w (by reversal)
  exchangeR : (ws : Word n) (g : Gen n) → Reduced ws → ¬ Reduced (ws ∷ʳ g)
    → Σ[ ws' ∈ Word n ] OneDel ws ws' × (evalW (ws ∷ʳ g) ≡ evalW ws') × Reduced ws'
  exchangeR ws g red nr = rev u , d' , ev≡ , Reduced-rev u (snd (snd (snd r)))
    where
    nr' : ¬ Reduced (g ∷ rev ws)
    nr' q = nr (Reduced-unrev (ws ∷ʳ g) (subst Reduced (sym (rev-snoc ws g)) q))
    r = exchangeL g (rev ws) (Reduced-rev ws red) nr'
    u : Word n
    u = fst r
    d' : OneDel ws (rev u)
    d' = subst (λ v → OneDel v (rev u)) (rev-rev ws) (OneDel-rev (fst (snd r)))
    ev≡ : evalW (ws ∷ʳ g) ≡ evalW (rev u)
    ev≡ = cong evalW (sym (rev-rev (ws ∷ʳ g)))
        ∙ evalW-rev (rev (ws ∷ʳ g))
        ∙ cong (λ v → invEquiv (evalW v)) (rev-snoc ws g)
        ∙ cong invEquiv (fst (snd (snd r)))
        ∙ sym (evalW-rev u)

----------------------------------------------------------------------------
-- (4) deletion

  deletion : (ws : Word n) → ¬ Reduced ws
    → Σ[ u ∈ Word n ] Σ[ v ∈ Word n ] OneDel ws u × OneDel u v × (evalW v ≡ evalW ws)
  deletion [] nr = ⊥.rec (nr Reduced[])
  deletion (g ∷ ws) nr = go (decReduced ws)
    where
    Res : Type
    Res = Σ[ u ∈ Word n ] Σ[ v ∈ Word n ] OneDel (g ∷ ws) u × OneDel u v × (evalW v ≡ evalW (g ∷ ws))
    go : Dec (Reduced ws) → Res
    go (yes red) = ws , fst r , here g ws , fst (snd r) , sym (snd (snd r))
      where
      r = exchangeDsc g ws (notReduced→Dsc g ws red nr)
    go (no nr') = (g ∷ fst r) , (g ∷ fst (snd r)) , there g (fst (snd (snd r)))
                , there g (fst (snd (snd (snd r)))) , cong (compEquiv (sE g)) (snd (snd (snd (snd r))))
      where
      r = deletion ws nr'

  reducedSubword : (ws : Word n) → Σ[ v ∈ Word n ] SubW ws v × Reduced v × (evalW v ≡ evalW ws)
  reducedSubword ws = go (length ws) ws ≤-refl
    where
    Res : Word n → Type
    Res ws = Σ[ v ∈ Word n ] SubW ws v × Reduced v × (evalW v ≡ evalW ws)
    go : (m : ℕ) (ws : Word n) → length ws ≤ m → Res ws
    go zero [] le = [] , sub[] {n} , Reduced[] , refl
    go zero (g ∷ ws) le = ⊥.rec (¬-<-zero le)
    go (suc m) ws le = step (decReduced ws)
      where
      step : Dec (Reduced ws) → Res ws
      step (yes red) = ws , SubW-refl ws , red , refl
      step (no nr) = fst r , SubW-trans ws (fst D) (fst r) (OneDel→SubW d1) (SubW-trans (fst D) v (fst r) (OneDel→SubW d2) (fst (snd r)))
                   , fst (snd (snd r)) , snd (snd (snd r)) ∙ e
        where
        D = deletion ws nr
        v : Word n
        v = fst (snd D)
        d1 = fst (snd (snd D))
        d2 = fst (snd (snd (snd D)))
        e : evalW v ≡ evalW ws
        e = snd (snd (snd (snd D)))
        lenv : suc (suc (length v)) ≡ length ws
        lenv = cong suc (sym (OneDel-length d2)) ∙ sym (OneDel-length d1)
        r = go m v (≤-trans ≤-sucℕ (pred-≤-pred (subst (_≤ suc m) (sym lenv) le)))
