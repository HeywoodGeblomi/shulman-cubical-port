{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 12 of the symmetry-invariant sort spec: the exchange theorem with an
explicit, computed index for the deleted letter.

Stage 10 gives the deleted letter as a OneDel proof. Here it is a position
j : Fin (length ws), and delAt ws j is ws with letter j removed. The index is
produced by a proof-free function, so it can be evaluated on closed words.

(1) Positions.
      delAt ws j          : ws with letter j deleted
      delAt-OneDel        : OneDel ws (delAt ws j)
      delIdx, delIdx-spec : every OneDel is delAt at some index

(2) The index function (left). firstHit ws a b walks along ws carrying the pair
    (a , b). At a letter s_h it stops if (a , b) = (h , h+1), and otherwise
    replaces (a , b) by (s_h a , s_h b). This is the recursion of Stage 10's
    strongDel with the proofs removed.
      exchIdxL g ws = firstHit ws (posL g) (posR g)

(3) Exchange with an explicit index.
      exchangeDscIdx : descent at s → exchIdxL g ws ≡ just j and
                         s · w = delAt ws j
      exchangeIdxL   : Reduced ws → ¬ Reduced (g ∷ ws)
                         → Σ j , exchIdxL g ws ≡ just j
                               × evalW (g ∷ ws) ≡ evalW (delAt ws j) × Reduced (delAt ws j)
      exchangeIdxR   : the same for ws ∷ʳ g with exchIdxR ws g, which is the
                         left index on rev ws mirrored by j ↦ length ws ∸ suc j
      exchIdxL-nothing : for reduced ws, exchIdxL g ws ≡ nothing → Reduced (g ∷ ws)

(4) Closed examples, checked by refl (w₀ = s₁ s₀ s₁ in S_3).

-}
module SortSpec.Stage12 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as ⊥
import Cubical.Data.Sum as ⊎
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.Maybe using (Maybe; nothing; just; map-Maybe; ¬nothing≡just)
open import Cubical.Data.List using (List; []; _∷_; _++_; length; rev; _∷ʳ_)
open import Cubical.Data.List.Properties using (rev-snoc; rev-rev)

open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)

open import SortSpec.Stage5 using (inv)
open import SortSpec.Stage6
open import SortSpec.Stage8 using (evalW-rev)
open import SortSpec.Stage9 using (Reduced)
open import SortSpec.Stage10

-- case split used by firstHit: the first branch iff both tests succeed
hitCase : {P Q A : Type} → Dec P → Dec Q → A → A → A
hitCase (yes _) (yes _) x y = x
hitCase (yes _) (no _) x y = y
hitCase (no _) _ x y = y

private
  toℕ<len : {m : ℕ} (j : Fin m) → toℕ j < m
  toℕ<len {zero} ()
  toℕ<len {suc m} fzero = suc-≤-suc zero-≤
  toℕ<len {suc m} (fsuc j) = suc-≤-suc (toℕ<len j)

  ∸-sucR : (m k : ℕ) → suc k ≤ m → m ∸ k ≡ suc (m ∸ suc k)
  ∸-sucR zero k le = ⊥.rec (¬-<-zero le)
  ∸-sucR (suc m) zero le = refl
  ∸-sucR (suc m) (suc k) le = ∸-sucR m k (pred-≤-pred le)

  ∸-suc< : (m k : ℕ) → k < m → m ∸ suc k < m
  ∸-suc< zero k kl = ⊥.rec (¬-<-zero kl)
  ∸-suc< (suc m) k kl = suc-≤-suc (∸-≤ m k)

module _ {n : ℕ} where

----------------------------------------------------------------------------
-- (1) deleting the letter at a position

  delAt : (ws : Word n) → Fin (length ws) → Word n
  delAt [] ()
  delAt (g ∷ ws) fzero = ws
  delAt (g ∷ ws) (fsuc j) = g ∷ delAt ws j

  delAt-OneDel : (ws : Word n) (j : Fin (length ws)) → OneDel ws (delAt ws j)
  delAt-OneDel [] ()
  delAt-OneDel (g ∷ ws) fzero = here g ws
  delAt-OneDel (g ∷ ws) (fsuc j) = there g (delAt-OneDel ws j)

  delIdx : {ws ws' : Word n} → OneDel ws ws' → Fin (length ws)
  delIdx (here g ws) = fzero
  delIdx (there g d) = fsuc (delIdx d)

  delIdx-spec : {ws ws' : Word n} (d : OneDel ws ws') → delAt ws (delIdx d) ≡ ws'
  delIdx-spec (here g ws) = refl
  delIdx-spec (there g d) = cong (g ∷_) (delIdx-spec d)

----------------------------------------------------------------------------
-- (2) the index function

  firstHit : (ws : Word n) → Fin n → Fin n → Maybe (Fin (length ws))
  firstHit [] a b = nothing
  firstHit (g ∷ t) a b =
    hitCase (discreteℕ (toℕ a) (fst g)) (discreteℕ (toℕ b) (suc (fst g)))
      (just fzero) (map-Maybe fsuc (firstHit t (sw (fst g) a) (sw (fst g) b)))

  exchIdxL : Gen n → (ws : Word n) → Maybe (Fin (length ws))
  exchIdxL g ws = firstHit ws (posL g) (posR g)

  -- strongDel with the deleted position named and computed by firstHit
  strongDelIdx : (ws : Word n) (a b : Fin n) → toℕ a < toℕ b → toℕ (evW ws b) < toℕ (evW ws a)
    → Σ[ j ∈ Fin (length ws) ] (firstHit ws a b ≡ just j) × SwapAt (evW (delAt ws j)) (evW ws) a b
  strongDelIdx [] a b ab d = ⊥.rec (¬m<m (<-trans ab d))
  strongDelIdx (g ∷ t) a b ab d = go (discreteℕ (toℕ a) i) (discreteℕ (toℕ b) (suc i))
    where
    i : ℕ
    i = fst g
    h : suc i < n
    h = snd g
    s : Fin n → Fin n
    s = sw i
    rest : Maybe (Fin (length (g ∷ t)))
    rest = map-Maybe fsuc (firstHit t (s a) (s b))
    Res : Dec (toℕ a ≡ i) → Dec (toℕ b ≡ suc i) → Type
    Res da db = Σ[ j ∈ Fin (length (g ∷ t)) ] (hitCase da db (just fzero) rest ≡ just j)
              × SwapAt (evW (delAt (g ∷ t) j)) (evW (g ∷ t)) a b

    special : toℕ a ≡ i → toℕ b ≡ suc i → SwapAt (evW t) (evW (g ∷ t)) a b
    special ea eb = cong (evW t) (sym sb) , cong (evW t) (sym sa) , fix
      where
      sa : s a ≡ b
      sa = toℕ-injective (toℕ-sw i h a ∙ cong (swℕ i) ea ∙ swℕ-i i ∙ sym eb)
      sb : s b ≡ a
      sb = toℕ-injective (toℕ-sw i h b ∙ cong (swℕ i) eb ∙ swℕ-si i ∙ sym ea)
      fix : (u : Fin n) → ¬ (u ≡ a) → ¬ (u ≡ b) → evW t u ≡ evW t (s u)
      fix u na nb = cong (evW t) (sym (sw-fix i h u (λ e → na (toℕ-injective (e ∙ sym ea)))
                                                   (λ e → nb (toℕ-injective (e ∙ sym eb)))))

    generic : ¬ ((toℕ a ≡ i) × (toℕ b ≡ suc i))
      → Σ[ j ∈ Fin (length t) ] (rest ≡ just (fsuc j)) × SwapAt (evW (g ∷ delAt t j)) (evW (g ∷ t)) a b
    generic ns = fst r , cong (map-Maybe fsuc) (fst (snd r)) , fst q , fst (snd q) , fix
      where
      ab' : toℕ (s a) < toℕ (s b)
      ab' = subst2 _<_ (sym (toℕ-sw i h a)) (sym (toℕ-sw i h b)) (swℕ-mono i (toℕ a) (toℕ b) ab ns)
      r = strongDelIdx t (s a) (s b) ab' d
      q = snd (snd r)
      fix : (u : Fin n) → ¬ (u ≡ a) → ¬ (u ≡ b) → evW (delAt t (fst r)) (s u) ≡ evW t (s u)
      fix u na nb = snd (snd q) (s u) (λ e → na (sym (sw² i u) ∙ cong s e ∙ sw² i a))
                                      (λ e → nb (sym (sw² i u) ∙ cong s e ∙ sw² i b))

    go : (da : Dec (toℕ a ≡ i)) (db : Dec (toℕ b ≡ suc i)) → Res da db
    go (yes ea) (yes eb) = fzero , refl , special ea eb
    go (yes ea) (no nb) = fsuc (fst r) , snd r
      where r = generic (λ p → nb (snd p))
    go (no na) db = fsuc (fst r) , snd r
      where r = generic (λ p → na (fst p))

----------------------------------------------------------------------------
-- (3) exchange with an explicit index

  exchangeDscIdx : (g : Gen n) (ws : Word n) → Dsc (evalW ws) g
    → Σ[ j ∈ Fin (length ws) ] (exchIdxL g ws ≡ just j) × (evalW (g ∷ ws) ≡ evalW (delAt ws j))
  exchangeDscIdx g ws d =
    fst r , fst (snd r)
    , equivEq (funExt λ u → sym (swapToStep (evW (delAt ws (fst r))) (evW ws) g (snd (snd r)) u))
    where
    lt' : toℕ (posL g) < toℕ (posR g)
    lt' = subst2 _<_ (sym (toℕ-pos _ _)) (sym (toℕ-pos _ _)) ≤-refl
    r = strongDelIdx ws (posL g) (posR g) lt' d

  -- left exchange: ℓ(s · w) < ℓ(w) for reduced w, deleting letter j = exchIdxL g ws
  exchangeIdxL : (g : Gen n) (ws : Word n) → Reduced ws → ¬ Reduced (g ∷ ws)
    → Σ[ j ∈ Fin (length ws) ] (exchIdxL g ws ≡ just j)
        × (evalW (g ∷ ws) ≡ evalW (delAt ws j)) × Reduced (delAt ws j)
  exchangeIdxL g ws red nr = fst r , fst (snd r) , snd (snd r) , red'
    where
    d : Dsc (evalW ws) g
    d = notReduced→Dsc g ws red nr
    r = exchangeDscIdx g ws d
    red' : Reduced (delAt ws (fst r))
    red' = injSuc (sym (OneDel-length (delAt-OneDel ws (fst r))) ∙ red ∙ sym (dscDown (evalW ws) g d))
         ∙ cong (λ e → inv (equivFun e)) (snd (snd r))

  -- the computed index decides the length step for reduced ws: nothing means s · w is longer
  exchIdxL-nothing : (g : Gen n) (ws : Word n) → Reduced ws → exchIdxL g ws ≡ nothing → Reduced (g ∷ ws)
  exchIdxL-nothing g ws red e = go (decReduced (g ∷ ws))
    where
    go : Dec (Reduced (g ∷ ws)) → Reduced (g ∷ ws)
    go (yes red') = red'
    go (no nr) = ⊥.rec (¬nothing≡just (sym e ∙ fst (snd (exchangeIdxL g ws red nr))))

  -- right side: positions in rev ws mirrored back to ws
  delℕ : Word n → ℕ → Word n
  delℕ [] k = []
  delℕ (g ∷ t) zero = t
  delℕ (g ∷ t) (suc k) = g ∷ delℕ t k

  delAt≡delℕ : (ws : Word n) (j : Fin (length ws)) → delAt ws j ≡ delℕ ws (toℕ j)
  delAt≡delℕ [] ()
  delAt≡delℕ (g ∷ ws) fzero = refl
  delAt≡delℕ (g ∷ ws) (fsuc j) = cong (g ∷_) (delAt≡delℕ ws j)

  delℕ-++ : (a c : Word n) (k : ℕ) → k < length a → delℕ (a ++ c) k ≡ delℕ a k ++ c
  delℕ-++ [] c k kl = ⊥.rec (¬-<-zero kl)
  delℕ-++ (g ∷ a) c zero kl = refl
  delℕ-++ (g ∷ a) c (suc k) kl = cong (g ∷_) (delℕ-++ a c k (pred-≤-pred kl))

  delℕ-last : (a : Word n) (g : Gen n) → delℕ (a ++ (g ∷ [])) (length a) ≡ a
  delℕ-last [] g = refl
  delℕ-last (h ∷ a) g = cong (h ∷_) (delℕ-last a g)

  rev-delℕ : (ws : Word n) (k : ℕ) → k < length ws
    → rev (delℕ (rev ws) k) ≡ delℕ ws (length ws ∸ suc k)
  rev-delℕ [] k kl = ⊥.rec (¬-<-zero kl)
  rev-delℕ (g ∷ t) k kl = ⊎.rec inner last (<-split kl)
    where
    lenR : length (rev t) ≡ length t
    lenR = length-rev t
    inner : k < length t → rev (delℕ (rev t ++ (g ∷ [])) k) ≡ delℕ (g ∷ t) (length t ∸ k)
    inner klt = cong rev (delℕ-++ (rev t) (g ∷ []) k (subst (k <_) (sym lenR) klt))
              ∙ rev-snoc (delℕ (rev t) k) g
              ∙ cong (g ∷_) (rev-delℕ t k klt)
              ∙ cong (delℕ (g ∷ t)) (sym (∸-sucR (length t) k klt))
    last : k ≡ length t → rev (delℕ (rev t ++ (g ∷ [])) k) ≡ delℕ (g ∷ t) (length t ∸ k)
    last e = cong (λ m → rev (delℕ (rev t ++ (g ∷ [])) m)) (e ∙ sym lenR)
           ∙ cong rev (delℕ-last (rev t) g)
           ∙ rev-rev t
           ∙ cong (delℕ (g ∷ t)) (sym (cong (length t ∸_) e ∙ n∸n (length t)))

  revBound : (ws : Word n) (j : Fin (length (rev ws))) → toℕ j < length ws
  revBound ws j = subst (toℕ j <_) (length-rev ws) (toℕ<len j)

  -- position j of rev ws is position length ws ∸ suc j of ws
  unrevIdx : (ws : Word n) → Fin (length (rev ws)) → Fin (length ws)
  unrevIdx ws j = pos (length ws ∸ suc (toℕ j)) (∸-suc< (length ws) (toℕ j) (revBound ws j))

  unrevIdx-spec : (ws : Word n) (j : Fin (length (rev ws))) → delAt ws (unrevIdx ws j) ≡ rev (delAt (rev ws) j)
  unrevIdx-spec ws j = delAt≡delℕ ws (unrevIdx ws j)
                     ∙ cong (delℕ ws) (toℕ-pos _ _)
                     ∙ sym (rev-delℕ ws (toℕ j) (revBound ws j))
                     ∙ cong rev (sym (delAt≡delℕ (rev ws) j))

  exchIdxR : (ws : Word n) → Gen n → Maybe (Fin (length ws))
  exchIdxR ws g = map-Maybe (unrevIdx ws) (exchIdxL g (rev ws))

  -- right exchange: ℓ(w · s) < ℓ(w) for reduced w, deleting letter j = exchIdxR ws g
  exchangeIdxR : (ws : Word n) (g : Gen n) → Reduced ws → ¬ Reduced (ws ∷ʳ g)
    → Σ[ j ∈ Fin (length ws) ] (exchIdxR ws g ≡ just j)
        × (evalW (ws ∷ʳ g) ≡ evalW (delAt ws j)) × Reduced (delAt ws j)
  exchangeIdxR ws g red nr = unrevIdx ws k , cong (map-Maybe (unrevIdx ws)) (fst (snd r)) , ev≡ , red'
    where
    nr' : ¬ Reduced (g ∷ rev ws)
    nr' q = nr (Reduced-unrev (ws ∷ʳ g) (subst Reduced (sym (rev-snoc ws g)) q))
    r = exchangeIdxL g (rev ws) (Reduced-rev ws red) nr'
    k : Fin (length (rev ws))
    k = fst r
    u : Word n
    u = delAt (rev ws) k
    spec : delAt ws (unrevIdx ws k) ≡ rev u
    spec = unrevIdx-spec ws k
    ev≡ : evalW (ws ∷ʳ g) ≡ evalW (delAt ws (unrevIdx ws k))
    ev≡ = cong evalW (sym (rev-rev (ws ∷ʳ g)))
        ∙ evalW-rev (rev (ws ∷ʳ g))
        ∙ cong (λ v → invEquiv (evalW v)) (rev-snoc ws g)
        ∙ cong invEquiv (fst (snd (snd r)))
        ∙ sym (evalW-rev u)
        ∙ cong evalW (sym spec)
    red' : Reduced (delAt ws (unrevIdx ws k))
    red' = subst Reduced (sym spec) (Reduced-rev u (snd (snd (snd r))))

----------------------------------------------------------------------------
-- (4) closed examples in S_3: w₀ = s₁ s₀ s₁

private
  s₀ s₁ : Gen 3
  s₀ = 0 , (1 , refl)
  s₁ = 1 , (0 , refl)

  w₀ : Word 3
  w₀ = s₁ ∷ s₀ ∷ s₁ ∷ []

  -- s₀ · w₀ : delete the last letter, leaving s₁ s₀
  exL : exchIdxL s₀ w₀ ≡ just (fsuc (fsuc fzero))
  exL = refl

  exL-word : delAt w₀ (fsuc (fsuc fzero)) ≡ s₁ ∷ s₀ ∷ []
  exL-word = refl

  -- w₀ · s₀ : delete the first letter, leaving s₀ s₁
  exR : exchIdxR w₀ s₀ ≡ just fzero
  exR = refl
