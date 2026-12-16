{-# OPTIONS --cubical --safe --guardedness #-}
{-

Stage 15 of the symmetry-invariant sort spec: the converse of Stage 14's parity
invariant. Every 8-puzzle board whose sign agrees with the colour of the blank's
cell is reachable from the solved board, so Stage 14's invariant is exactly
solvability.

Boards, moves, Reachable, sgn, invar and reach-invar are Stage 14's. Nothing is
decided by searching the 9!/2 states inside Agda; the proof is structural, and
the only evaluation is 27 fixed blank loops (at most 22 slides each) checked on
naturals.

(1) Reachability toolkit:
      reach-trans    : Reachable a b → Reachable b c → Reachable a c
      undo           : Reachable (doMove τ m) τ        -- the same slide undoes a move
      reach-sym      : Reachable a b → Reachable b a
      reach-right    : ρ fixes the blank tile → Reachable a b → Reachable (a ∘ ρ) (b ∘ ρ)

(2) Walks: a list of grid edges, legal from a blank cell (checked on ℕ).
      runW-reach     : okFrom b es ≡ true → Reachable τ₀ τ → Reachable τ₀ (runW τ es)
      walkHome       : a fixed walk taking the blank from any cell to cell 0

(3) Blank-fixing 3-cycles of cells: cyc k p = (p → k → q → p), q = qOf p ∈ {1,2}.
      cycReach       : the 27 cycles with 1 ≤ p < k ≤ 8 are each a blank loop
      cycStep        : Home τ → Reachable τ (cyc ∘ τ)

(4) Sorting by 3-cycles, cells 8, 7, …, 3 in turn; cells 1, 2 are then forced
    by the sign.
      sortLoop       : Home τ → Σ τ' , Reachable τ τ' × Home τ' × FixFrom 3 τ'
      endgame        : Home τ → FixFrom 3 τ → sgn τ ≡ false → τ ≡ solved

(5) The converse and the characterisation:
      solvable       : sgn τ ≡ cellColour (blankAt τ) → Reachable solved τ
      solvable-iff   : (Reachable solved τ → …) × (… → Reachable solved τ)
      solvable-≃     : ∥ Reachable solved τ ∥₁ ≃ (sgn τ ≡ cellColour (blankAt τ))

(6) Exactly half: swapping tiles 7 and 8 is an equivalence between the boards
    with invar false (the solvable ones) and those with invar true.
      half           : Solv ≃ Unsolv
      board-split    : Board ≃ Solv ⊎ Unsolv
      board≃2×Solv   : Board ≃ Solv ⊎ Solv
      Solv≃Reach     : Solv ≃ Σ τ , ∥ Reachable solved τ ∥₁

-}
module SortSpec.Stage15 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool hiding (_≤_; _≟_)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Data.List using (List; []; _∷_)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv)
open import Cubical.Relation.Nullary
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁)

open import SortSpec.Stage1 using (toℕ<n)
open import SortSpec.Stage6 using (pos; toℕ-pos)
open import SortSpec.Stage14

----------------------------------------------------------------------------
-- (0) helpers

and-l : (a b : Bool) → (a and b) ≡ true → a ≡ true
and-l true b _ = refl
and-l false b p = ⊥.rec (false≢true p)

and-r : (a b : Bool) → (a and b) ≡ true → b ≡ true
and-r true b p = p
and-r false b p = ⊥.rec (false≢true p)

or-split : (a b : Bool) → (a or b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
or-split true b _ = inl refl
or-split false b p = inr p

⊕-self : (a : Bool) → a ⊕ a ≡ false
⊕-self false = refl
⊕-self true = refl

⊕-false : (a : Bool) → a ⊕ false ≡ a
⊕-false false = refl
⊕-false true = refl

lt≢ : {m n : ℕ} → m < n → ¬ m ≡ n
lt≢ {m} {n} hl e = ¬m<m (subst (_< n) e hl)

≢0→≥1 : (n : ℕ) → ¬ n ≡ 0 → 1 ≤ n
≢0→≥1 zero ne = ⊥.rec (ne refl)
≢0→≥1 (suc n) _ = suc-≤-suc zero-≤

≥1→≢0 : {n : ℕ} → 1 ≤ n → ¬ 0 ≡ n
≥1→≢0 h e = ¬-<-zero (subst (1 ≤_) (sym e) h)

≥3→≢0 : {n : ℕ} → 3 ≤ n → ¬ 0 ≡ n
≥3→≢0 h e = ¬-<-zero (subst (3 ≤_) (sym e) h)

-- a board is injective, read on naturals
injℕ : (τ : Board) (x y : Fin 9) → toℕ (equivFun τ x) ≡ toℕ (equivFun τ y) → x ≡ y
injℕ τ x y e = sym (retEq τ x) ∙ cong (invEq τ) (toℕ-injective e) ∙ retEq τ y

pos-of : (x : Fin 9) {m : ℕ} (h : m < 9) → toℕ x ≡ m → x ≡ pos m h
pos-of x {m} h e = toℕ-injective (e ∙ sym (toℕ-pos m h))

upTo9 : (P : ℕ → Type) → P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → P 8
  → (j : ℕ) → j < 9 → P j
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 zero _ = a0
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc zero) _ = a1
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc zero)) _ = a2
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc zero))) _ = a3
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc (suc zero)))) _ = a4
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc (suc (suc zero))))) _ = a5
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc (suc (suc (suc zero)))))) _ = a6
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc (suc (suc (suc (suc zero))))))) _ = a7
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) _ = a8
upTo9 P a0 a1 a2 a3 a4 a5 a6 a7 a8 (suc (suc (suc (suc (suc (suc (suc (suc (suc j))))))))) h =
  ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred
    (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred h))))))))))

----------------------------------------------------------------------------
-- (1) reachability: transitive, symmetric, right-invariant

reach-trans : {τ₀ τ₁ τ₂ : Board} → Reachable τ₀ τ₁ → Reachable τ₁ τ₂ → Reachable τ₀ τ₂
reach-trans r start = r
reach-trans r (move r' m) = move (reach-trans r r') m

-- the same slide undoes a move
undo : (τ : Board) (m : Move τ) → Reachable (doMove τ m) τ
undo τ (u , v , s , e) = subst (Reachable τ') back (move start m')
  where
  f = slideFacts s
  ha = fst f
  hb = fst (snd f)
  ne = fst (snd (snd f))
  τ' : Board
  τ' = compEquiv τ (slideE s)
  bl : blankAt τ' ≡ swapℕ u v (blankAt τ)
  bl = toℕ-trF u v ha hb (equivFun τ fzero)
  go : (blankAt τ ≡ u) ⊎ (blankAt τ ≡ v) → (blankAt τ' ≡ u) ⊎ (blankAt τ' ≡ v)
  go (inl p) = inr (bl ∙ cong (swapℕ u v) p ∙ swapℕ-a u v)
  go (inr p) = inl (bl ∙ cong (swapℕ u v) p ∙ swapℕ-b u v ne)
  m' : Move τ'
  m' = u , v , s , go e
  back : compEquiv τ' (slideE s) ≡ τ
  back = equivEq (funExt λ x → trF² u v ha hb ne (equivFun τ x))

reach-sym : {τ₀ τ : Board} → Reachable τ₀ τ → Reachable τ τ₀
reach-sym start = start
reach-sym (move {τ} r m) = reach-trans (undo τ m) (reach-sym r)

assocB : (ρ τ σ : Board) → compEquiv (compEquiv ρ τ) σ ≡ compEquiv ρ (compEquiv τ σ)
assocB ρ τ σ = equivEq refl

-- precomposing with a relabelling of tiles that keeps the blank tile
reach-right : (ρ : Board) → equivFun ρ fzero ≡ fzero → {τ₀ τ₁ : Board}
  → Reachable τ₀ τ₁ → Reachable (compEquiv ρ τ₀) (compEquiv ρ τ₁)
reach-right ρ h start = start
reach-right ρ h (move {τ} r (u , v , s , e)) =
  subst (Reachable _) (assocB ρ τ (slideE s)) (move (reach-right ρ h r) (u , v , s , shift e))
  where
  q : blankAt (compEquiv ρ τ) ≡ blankAt τ
  q = cong (λ y → toℕ (equivFun τ y)) h
  shift : (blankAt τ ≡ u) ⊎ (blankAt τ ≡ v)
    → (blankAt (compEquiv ρ τ) ≡ u) ⊎ (blankAt (compEquiv ρ τ) ≡ v)
  shift (inl p) = inl (q ∙ p)
  shift (inr p) = inr (q ∙ p)

----------------------------------------------------------------------------
-- (2) walks of the blank

data Edge : Type where
  h01 h12 h34 h45 h67 h78 v03 v14 v25 v36 v47 v58 : Edge

src dst : Edge → ℕ
src h01 = 0
src h12 = 1
src h34 = 3
src h45 = 4
src h67 = 6
src h78 = 7
src v03 = 0
src v14 = 1
src v25 = 2
src v36 = 3
src v47 = 4
src v58 = 5
dst h01 = 1
dst h12 = 2
dst h34 = 4
dst h45 = 5
dst h67 = 7
dst h78 = 8
dst v03 = 3
dst v14 = 4
dst v25 = 5
dst v36 = 6
dst v47 = 7
dst v58 = 8

eSlide : (e : Edge) → Slide (src e) (dst e)
eSlide h01 = horiz 0 0 (2 , refl) (1 , refl)
eSlide h12 = horiz 0 1 (2 , refl) (0 , refl)
eSlide h34 = horiz 1 0 (1 , refl) (1 , refl)
eSlide h45 = horiz 1 1 (1 , refl) (0 , refl)
eSlide h67 = horiz 2 0 (0 , refl) (1 , refl)
eSlide h78 = horiz 2 1 (0 , refl) (0 , refl)
eSlide v03 = vert 0 0 (1 , refl) (2 , refl)
eSlide v14 = vert 0 1 (1 , refl) (1 , refl)
eSlide v25 = vert 0 2 (1 , refl) (0 , refl)
eSlide v36 = vert 1 0 (0 , refl) (2 , refl)
eSlide v47 = vert 1 1 (0 , refl) (1 , refl)
eSlide v58 = vert 1 2 (0 , refl) (0 , refl)

stepB : ℕ → Edge → ℕ
stepB b e = swapℕ (src e) (dst e) b

legal : ℕ → Edge → Bool
legal b e = (b ≡ᵇℕ src e) or (b ≡ᵇℕ dst e)

-- every slide of the list has the blank (tracked on ℕ) at one end
okFrom : ℕ → List Edge → Bool
okFrom b [] = true
okFrom b (e ∷ es) = legal b e and okFrom (stepB b e) es

-- the walk's action on cell numbers
applyW : List Edge → ℕ → ℕ
applyW [] j = j
applyW (e ∷ es) j = applyW es (stepB j e)

runW : Board → List Edge → Board
runW τ [] = τ
runW τ (e ∷ es) = runW (compEquiv τ (slideE (eSlide e))) es

toℕ-slide : (τ : Board) (e : Edge) (x : Fin 9)
  → toℕ (equivFun (compEquiv τ (slideE (eSlide e))) x) ≡ stepB (toℕ (equivFun τ x)) e
toℕ-slide τ e x = toℕ-trF (src e) (dst e) (fst f) (fst (snd f)) (equivFun τ x)
  where f = slideFacts (eSlide e)

runW-toℕ : (τ : Board) (es : List Edge) (x : Fin 9)
  → toℕ (equivFun (runW τ es) x) ≡ applyW es (toℕ (equivFun τ x))
runW-toℕ τ [] x = refl
runW-toℕ τ (e ∷ es) x =
  runW-toℕ (compEquiv τ (slideE (eSlide e))) es x ∙ cong (applyW es) (toℕ-slide τ e x)

runW-blank : (τ : Board) (b : ℕ) → blankAt τ ≡ b → (es : List Edge)
  → blankAt (runW τ es) ≡ applyW es b
runW-blank τ b p es = runW-toℕ τ es fzero ∙ cong (applyW es) p

legal→ : (b : ℕ) (e : Edge) → legal b e ≡ true → (b ≡ src e) ⊎ (b ≡ dst e)
legal→ b e p = go (or-split (b ≡ᵇℕ src e) (b ≡ᵇℕ dst e) p)
  where
  go : ((b ≡ᵇℕ src e) ≡ true) ⊎ ((b ≡ᵇℕ dst e) ≡ true) → (b ≡ src e) ⊎ (b ≡ dst e)
  go (inl q) = inl (≡ᵇℕ-true b (src e) q)
  go (inr q) = inr (≡ᵇℕ-true b (dst e) q)

runW-reach : {τ₀ : Board} (τ : Board) (b : ℕ) → Reachable τ₀ τ → blankAt τ ≡ b
  → (es : List Edge) → okFrom b es ≡ true → Reachable τ₀ (runW τ es)
runW-reach τ b r p [] _ = r
runW-reach {τ₀} τ b r p (e ∷ es) ok =
  runW-reach (compEquiv τ (slideE (eSlide e))) (stepB b e) (move r m)
    (toℕ-slide τ e fzero ∙ cong (λ c → stepB c e) p) es (and-r (legal b e) _ ok)
  where
  go : (b ≡ src e) ⊎ (b ≡ dst e) → (blankAt τ ≡ src e) ⊎ (blankAt τ ≡ dst e)
  go (inl q) = inl (p ∙ q)
  go (inr q) = inr (p ∙ q)
  m : Move τ
  m = src e , dst e , eSlide e , go (legal→ b e (and-l (legal b e) _ ok))

-- take the blank home: left along its row, then up column 0
walkHome : ℕ → List Edge
walkHome zero = []
walkHome (suc zero) = h01 ∷ []
walkHome (suc (suc zero)) = h12 ∷ h01 ∷ []
walkHome (suc (suc (suc zero))) = v03 ∷ []
walkHome (suc (suc (suc (suc zero)))) = h34 ∷ v03 ∷ []
walkHome (suc (suc (suc (suc (suc zero))))) = h45 ∷ h34 ∷ v03 ∷ []
walkHome (suc (suc (suc (suc (suc (suc zero)))))) = v36 ∷ v03 ∷ []
walkHome (suc (suc (suc (suc (suc (suc (suc zero))))))) = h67 ∷ v36 ∷ v03 ∷ []
walkHome (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = h78 ∷ h67 ∷ v36 ∷ v03 ∷ []
walkHome (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))) = []

----------------------------------------------------------------------------
-- (3) blank-fixing 3-cycles of cells

qOf : ℕ → ℕ
qOf zero = 1
qOf (suc zero) = 2
qOf (suc (suc _)) = 1

q≢p : (p : ℕ) → ¬ p ≡ qOf p
q≢p zero e = znots e
q≢p (suc zero) e = znots (injSuc e)
q≢p (suc (suc m)) e = snotz (injSuc e)

q≤2 : (p : ℕ) → qOf p ≤ 2
q≤2 zero = 1 , refl
q≤2 (suc zero) = 0 , refl
q≤2 (suc (suc _)) = 1 , refl

q≥1 : (p : ℕ) → 1 ≤ qOf p
q≥1 zero = 0 , refl
q≥1 (suc zero) = 1 , refl
q≥1 (suc (suc _)) = 0 , refl

-- cyc k p : cell p → k → q → p (as a map of cells), q = qOf p
module _ (k p : ℕ) (hk : k < 9) (hp : p < 9) (hq : qOf p < 9) (npk : ¬ p ≡ k) (nkq : ¬ k ≡ qOf p) where

  cyc : Board
  cyc = compEquiv (trE k (qOf p) hk hq nkq) (trE p k hp hk npk)

  toℕ-cyc : (x : Fin 9) → toℕ (equivFun cyc x) ≡ swapℕ p k (swapℕ k (qOf p) (toℕ x))
  toℕ-cyc x = toℕ-trF p k hp hk (trF k (qOf p) hk hq x) ∙ cong (swapℕ p k) (toℕ-trF k (qOf p) hk hq x)

  -- a legal loop of the blank from cell 0 that acts as the cycle
  cyc-from-walk : (W : List Edge) → okFrom 0 W ≡ true
    → ((j : ℕ) → j < 9 → applyW W j ≡ swapℕ p k (swapℕ k (qOf p) j))
    → Reachable solved cyc
  cyc-from-walk W ok agree = subst (Reachable solved) wEq (runW-reach solved 0 start refl W ok)
    where
    wEq : runW solved W ≡ cyc
    wEq = equivℕ _ _ λ x → runW-toℕ solved W x ∙ agree (toℕ x) (toℕ<n x) ∙ sym (toℕ-cyc x)



walkHome-ok : (b : ℕ) → b < 9 → (okFrom b (walkHome b) ≡ true) × (applyW (walkHome b) b ≡ 0)
walkHome-ok zero _ = refl , refl
walkHome-ok (suc zero) _ = refl , refl
walkHome-ok (suc (suc zero)) _ = refl , refl
walkHome-ok (suc (suc (suc zero))) _ = refl , refl
walkHome-ok (suc (suc (suc (suc zero)))) _ = refl , refl
walkHome-ok (suc (suc (suc (suc (suc zero))))) _ = refl , refl
walkHome-ok (suc (suc (suc (suc (suc (suc zero)))))) _ = refl , refl
walkHome-ok (suc (suc (suc (suc (suc (suc (suc zero))))))) _ = refl , refl
walkHome-ok (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) _ = refl , refl
walkHome-ok (suc (suc (suc (suc (suc (suc (suc (suc (suc b))))))))) h = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred h))))))))))

-- the 27 blank loops, found by breadth-first search (shortest), checked here by evaluation
loop31 : List Edge
loop31 = h01 ∷ h12 ∷ v25 ∷ h45 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ h45 ∷ v25 ∷ h12 ∷ h01 ∷ []
loop32 : List Edge
loop32 = h01 ∷ h12 ∷ v25 ∷ h45 ∷ v14 ∷ h01 ∷ v03 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ h01 ∷ []
loop41 : List Edge
loop41 = v03 ∷ h34 ∷ v14 ∷ h12 ∷ v25 ∷ h45 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ h45 ∷ v25 ∷ h12 ∷ h01 ∷ []
loop42 : List Edge
loop42 = h01 ∷ h12 ∷ v25 ∷ h45 ∷ v14 ∷ h01 ∷ v03 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop43 : List Edge
loop43 = h01 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop51 : List Edge
loop51 = v03 ∷ h34 ∷ v14 ∷ h12 ∷ v25 ∷ h45 ∷ h34 ∷ v03 ∷ []
loop52 : List Edge
loop52 = v03 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop53 : List Edge
loop53 = h01 ∷ v14 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ h01 ∷ h12 ∷ v25 ∷ h45 ∷ v14 ∷ h01 ∷ []
loop54 : List Edge
loop54 = v03 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ h01 ∷ h12 ∷ v25 ∷ h45 ∷ v14 ∷ h01 ∷ []
loop61 : List Edge
loop61 = h01 ∷ h12 ∷ v25 ∷ h45 ∷ h34 ∷ v36 ∷ h67 ∷ v47 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ v47 ∷ h67 ∷ v36 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ h01 ∷ []
loop62 : List Edge
loop62 = h01 ∷ h12 ∷ v25 ∷ h45 ∷ h34 ∷ v36 ∷ h67 ∷ v47 ∷ v14 ∷ h01 ∷ v03 ∷ h34 ∷ v47 ∷ h67 ∷ v36 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ h01 ∷ []
loop63 : List Edge
loop63 = v03 ∷ v36 ∷ h67 ∷ v47 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ v47 ∷ h67 ∷ v36 ∷ v03 ∷ []
loop64 : List Edge
loop64 = h01 ∷ v14 ∷ h34 ∷ v36 ∷ h67 ∷ v47 ∷ v14 ∷ h01 ∷ v03 ∷ h34 ∷ v47 ∷ h67 ∷ v36 ∷ h34 ∷ v14 ∷ h01 ∷ []
loop65 : List Edge
loop65 = v03 ∷ h34 ∷ h45 ∷ v58 ∷ h78 ∷ v47 ∷ v14 ∷ h01 ∷ v03 ∷ v36 ∷ h67 ∷ h78 ∷ v58 ∷ h45 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop71 : List Edge
loop71 = v03 ∷ h34 ∷ v47 ∷ h78 ∷ v58 ∷ h45 ∷ v14 ∷ h12 ∷ v25 ∷ v58 ∷ h78 ∷ v47 ∷ h34 ∷ v03 ∷ []
loop72 : List Edge
loop72 = v03 ∷ h34 ∷ v47 ∷ h78 ∷ v58 ∷ v25 ∷ h12 ∷ v14 ∷ h45 ∷ v58 ∷ h78 ∷ v47 ∷ h34 ∷ v03 ∷ []
loop73 : List Edge
loop73 = v03 ∷ h34 ∷ v47 ∷ h67 ∷ v36 ∷ v03 ∷ h01 ∷ v14 ∷ h34 ∷ v36 ∷ h67 ∷ v47 ∷ h34 ∷ v03 ∷ []
loop74 : List Edge
loop74 = h01 ∷ v14 ∷ v47 ∷ h67 ∷ v36 ∷ h34 ∷ v14 ∷ h01 ∷ v03 ∷ v36 ∷ h67 ∷ v47 ∷ v14 ∷ h01 ∷ []
loop75 : List Edge
loop75 = v03 ∷ h34 ∷ v14 ∷ h12 ∷ v25 ∷ h45 ∷ v47 ∷ h78 ∷ v58 ∷ v25 ∷ h12 ∷ v14 ∷ h45 ∷ v58 ∷ h78 ∷ v47 ∷ h34 ∷ v03 ∷ []
loop76 : List Edge
loop76 = h01 ∷ v14 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ v47 ∷ h67 ∷ v36 ∷ v03 ∷ h01 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop81 : List Edge
loop81 = v03 ∷ h34 ∷ h45 ∷ v58 ∷ h78 ∷ v47 ∷ v14 ∷ h12 ∷ v25 ∷ h45 ∷ v47 ∷ h78 ∷ v58 ∷ h45 ∷ h34 ∷ v03 ∷ []
loop82 : List Edge
loop82 = v03 ∷ h34 ∷ h45 ∷ v58 ∷ h78 ∷ v47 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ v47 ∷ h78 ∷ v58 ∷ h45 ∷ h34 ∷ v03 ∷ []
loop83 : List Edge
loop83 = h01 ∷ h12 ∷ v25 ∷ h45 ∷ h34 ∷ v36 ∷ h67 ∷ h78 ∷ v58 ∷ h45 ∷ v47 ∷ h78 ∷ v58 ∷ v25 ∷ h12 ∷ v14 ∷ v47 ∷ h67 ∷ v36 ∷ v03 ∷ []
loop84 : List Edge
loop84 = v03 ∷ v36 ∷ h67 ∷ v47 ∷ v14 ∷ h12 ∷ v25 ∷ v58 ∷ h78 ∷ h67 ∷ v36 ∷ h34 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop85 : List Edge
loop85 = v03 ∷ h34 ∷ v14 ∷ h01 ∷ v03 ∷ v36 ∷ h67 ∷ h78 ∷ v58 ∷ h45 ∷ v47 ∷ h67 ∷ v36 ∷ v03 ∷ h01 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop86 : List Edge
loop86 = h01 ∷ v14 ∷ h34 ∷ v03 ∷ h01 ∷ v14 ∷ v47 ∷ h67 ∷ v36 ∷ v03 ∷ h01 ∷ h12 ∷ v25 ∷ v58 ∷ h78 ∷ v47 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ []
loop87 : List Edge
loop87 = v03 ∷ h34 ∷ v14 ∷ h12 ∷ v25 ∷ v58 ∷ h78 ∷ v47 ∷ h45 ∷ v25 ∷ h12 ∷ v14 ∷ h34 ∷ v03 ∷ []

cycReach : (k p : ℕ) (hk : k < 9) (hp : p < 9) (hq : qOf p < 9) (npk : ¬ p ≡ k) (nkq : ¬ k ≡ qOf p)
  → 3 ≤ k → 1 ≤ p → p < k → Reachable solved (cyc k p hk hp hq npk nkq)
cycReach zero p hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero k3)
cycReach (suc zero) p hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred k3))
cycReach (suc (suc zero)) p hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred k3)))
cycReach (suc (suc (suc zero))) zero hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero p1)
cycReach (suc (suc (suc zero))) (suc zero) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 3 1 hk hp hq npk nkq loop31 refl
    (upTo9 (λ j → applyW loop31 j ≡ swapℕ 1 3 (swapℕ 3 2 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc zero))) (suc (suc zero)) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 3 2 hk hp hq npk nkq loop32 refl
    (upTo9 (λ j → applyW loop32 j ≡ swapℕ 2 3 (swapℕ 3 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc zero))) (suc (suc (suc p))) hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred plk))))
cycReach (suc (suc (suc (suc zero)))) zero hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero p1)
cycReach (suc (suc (suc (suc zero)))) (suc zero) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 4 1 hk hp hq npk nkq loop41 refl
    (upTo9 (λ j → applyW loop41 j ≡ swapℕ 1 4 (swapℕ 4 2 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc zero)))) (suc (suc zero)) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 4 2 hk hp hq npk nkq loop42 refl
    (upTo9 (λ j → applyW loop42 j ≡ swapℕ 2 4 (swapℕ 4 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc zero)))) (suc (suc (suc zero))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 4 3 hk hp hq npk nkq loop43 refl
    (upTo9 (λ j → applyW loop43 j ≡ swapℕ 3 4 (swapℕ 4 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc zero)))) (suc (suc (suc (suc p)))) hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred plk)))))
cycReach (suc (suc (suc (suc (suc zero))))) zero hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero p1)
cycReach (suc (suc (suc (suc (suc zero))))) (suc zero) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 5 1 hk hp hq npk nkq loop51 refl
    (upTo9 (λ j → applyW loop51 j ≡ swapℕ 1 5 (swapℕ 5 2 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc zero))))) (suc (suc zero)) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 5 2 hk hp hq npk nkq loop52 refl
    (upTo9 (λ j → applyW loop52 j ≡ swapℕ 2 5 (swapℕ 5 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc zero))))) (suc (suc (suc zero))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 5 3 hk hp hq npk nkq loop53 refl
    (upTo9 (λ j → applyW loop53 j ≡ swapℕ 3 5 (swapℕ 5 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc zero)))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 5 4 hk hp hq npk nkq loop54 refl
    (upTo9 (λ j → applyW loop54 j ≡ swapℕ 4 5 (swapℕ 5 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc (suc p))))) hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred plk))))))
cycReach (suc (suc (suc (suc (suc (suc zero)))))) zero hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero p1)
cycReach (suc (suc (suc (suc (suc (suc zero)))))) (suc zero) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 6 1 hk hp hq npk nkq loop61 refl
    (upTo9 (λ j → applyW loop61 j ≡ swapℕ 1 6 (swapℕ 6 2 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc zero)))))) (suc (suc zero)) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 6 2 hk hp hq npk nkq loop62 refl
    (upTo9 (λ j → applyW loop62 j ≡ swapℕ 2 6 (swapℕ 6 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc zero)))))) (suc (suc (suc zero))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 6 3 hk hp hq npk nkq loop63 refl
    (upTo9 (λ j → applyW loop63 j ≡ swapℕ 3 6 (swapℕ 6 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc zero)))))) (suc (suc (suc (suc zero)))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 6 4 hk hp hq npk nkq loop64 refl
    (upTo9 (λ j → applyW loop64 j ≡ swapℕ 4 6 (swapℕ 6 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc zero)))))) (suc (suc (suc (suc (suc zero))))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 6 5 hk hp hq npk nkq loop65 refl
    (upTo9 (λ j → applyW loop65 j ≡ swapℕ 5 6 (swapℕ 6 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc zero)))))) (suc (suc (suc (suc (suc (suc p)))))) hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred plk)))))))
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) zero hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero p1)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc zero) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 7 1 hk hp hq npk nkq loop71 refl
    (upTo9 (λ j → applyW loop71 j ≡ swapℕ 1 7 (swapℕ 7 2 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc zero)) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 7 2 hk hp hq npk nkq loop72 refl
    (upTo9 (λ j → applyW loop72 j ≡ swapℕ 2 7 (swapℕ 7 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc zero))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 7 3 hk hp hq npk nkq loop73 refl
    (upTo9 (λ j → applyW loop73 j ≡ swapℕ 3 7 (swapℕ 7 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc (suc zero)))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 7 4 hk hp hq npk nkq loop74 refl
    (upTo9 (λ j → applyW loop74 j ≡ swapℕ 4 7 (swapℕ 7 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc (suc (suc zero))))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 7 5 hk hp hq npk nkq loop75 refl
    (upTo9 (λ j → applyW loop75 j ≡ swapℕ 5 7 (swapℕ 7 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc (suc (suc (suc zero)))))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 7 6 hk hp hq npk nkq loop76 refl
    (upTo9 (λ j → applyW loop76 j ≡ swapℕ 6 7 (swapℕ 7 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc (suc (suc (suc (suc p))))))) hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred plk))))))))
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) zero hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero p1)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc zero) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 1 hk hp hq npk nkq loop81 refl
    (upTo9 (λ j → applyW loop81 j ≡ swapℕ 1 8 (swapℕ 8 2 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc zero)) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 2 hk hp hq npk nkq loop82 refl
    (upTo9 (λ j → applyW loop82 j ≡ swapℕ 2 8 (swapℕ 8 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc (suc zero))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 3 hk hp hq npk nkq loop83 refl
    (upTo9 (λ j → applyW loop83 j ≡ swapℕ 3 8 (swapℕ 8 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc (suc (suc zero)))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 4 hk hp hq npk nkq loop84 refl
    (upTo9 (λ j → applyW loop84 j ≡ swapℕ 4 8 (swapℕ 8 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc (suc (suc (suc zero))))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 5 hk hp hq npk nkq loop85 refl
    (upTo9 (λ j → applyW loop85 j ≡ swapℕ 5 8 (swapℕ 8 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc (suc (suc (suc (suc zero)))))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 6 hk hp hq npk nkq loop86 refl
    (upTo9 (λ j → applyW loop86 j ≡ swapℕ 6 8 (swapℕ 8 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc (suc (suc (suc (suc (suc zero))))))) hk hp hq npk nkq k3 p1 plk =
  cyc-from-walk 8 7 hk hp hq npk nkq loop87 refl
    (upTo9 (λ j → applyW loop87 j ≡ swapℕ 7 8 (swapℕ 8 1 j)) refl refl refl refl refl refl refl refl refl)
cycReach (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc (suc (suc (suc (suc (suc (suc p)))))))) hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred plk)))))))))
cycReach (suc (suc (suc (suc (suc (suc (suc (suc (suc k))))))))) p hk hp hq npk nkq k3 p1 plk = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred hk))))))))))


-- a cycle loop moves the contents of a board with the blank home
Home : Board → Type
Home τ = blankAt τ ≡ 0

home-fzero : (τ : Board) → Home τ → equivFun τ fzero ≡ fzero
home-fzero τ h = toℕ-injective h

cycStep : (τ c : Board) → Home τ → Reachable solved c → Reachable τ (compEquiv τ c)
cycStep τ c h r =
  subst (λ σ → Reachable σ (compEquiv τ c)) (equivEq refl) (reach-right τ (home-fzero τ h) r)

----------------------------------------------------------------------------
-- (4) sorting by 3-cycles

-- cells k, k+1, …, 8 hold their own tiles
FixFrom : ℕ → Board → Type
FixFrom k τ = (x : Fin 9) → k ≤ toℕ x → toℕ (equivFun τ x) ≡ toℕ x

-- a tile below k, other than the blank, sits on a cell in 1 … k-1
tileRange : (τ : Board) (k : ℕ) → Home τ → FixFrom k τ → (x : Fin 9)
  → ¬ toℕ x ≡ 0 → toℕ x < k
  → (¬ toℕ (equivFun τ x) ≡ 0) × (toℕ (equivFun τ x) < k)
tileRange τ k h fx x nz hl = nz' , lt'
  where
  a : ℕ
  a = toℕ (equivFun τ x)
  nz' : ¬ a ≡ 0
  nz' p = nz (cong toℕ (injℕ τ x fzero (p ∙ sym h)))
  clash : k ≤ a → ⊥.⊥
  clash le = ¬m<m (<≤-trans hl (subst (k ≤_) (sym tx) le))
    where
    hy : a < 9
    hy = toℕ<n (equivFun τ x)
    y : Fin 9
    y = pos a hy
    e : a ≡ toℕ (equivFun τ y)
    e = sym (fx y (subst (k ≤_) (sym (toℕ-pos a hy)) le) ∙ toℕ-pos a hy)
    tx : toℕ x ≡ a
    tx = cong toℕ (injℕ τ x y e) ∙ toℕ-pos a hy
  lt' : a < k
  lt' = go (a ≟ k)
    where
    go : Trichotomy a k → a < k
    go (lt p) = p
    go (eq p) = ⊥.rec (clash (0 , sym p))
    go (gt p) = ⊥.rec (clash (<-weaken p))

-- one round: put tile k on cell k with at most one 3-cycle
sortStep : (k : ℕ) → 3 ≤ k → k < 9 → (τ : Board) → Home τ → FixFrom (suc k) τ
  → Σ[ τ' ∈ Board ] Reachable τ τ' × Home τ' × FixFrom k τ'
sortStep k k3 hk τ h fx = go (p ≟ k)
  where
  xk : Fin 9
  xk = pos k hk
  txk : toℕ xk ≡ k
  txk = toℕ-pos k hk
  p : ℕ
  p = toℕ (equivFun τ xk)
  rg = tileRange τ (suc k) h fx xk (λ e → ≥3→≢0 k3 (sym (sym txk ∙ e)))
         (subst (_< suc k) (sym txk) ≤-refl)
  p1 : 1 ≤ p
  p1 = ≢0→≥1 p (fst rg)
  fixK : (σ : Board) → FixFrom (suc k) σ → toℕ (equivFun σ xk) ≡ k → FixFrom k σ
  fixK σ fs e x le = cases (≤-split le)
    where
    cases : (k < toℕ x) ⊎ (k ≡ toℕ x) → toℕ (equivFun σ x) ≡ toℕ x
    cases (inl l) = fs x l
    cases (inr q) = cong (λ z → toℕ (equivFun σ z)) (pos-of x hk (sym q)) ∙ e ∙ q
  go : Trichotomy p k → Σ[ τ' ∈ Board ] Reachable τ τ' × Home τ' × FixFrom k τ'
  go (eq pe) = τ , start , h , fixK τ fx pe
  go (gt pg) = ⊥.rec (¬m<m (<≤-trans pg (pred-≤-pred (snd rg))))
  go (lt plk) = τ' , cycStep τ c h (cycReach k p hk hp hq npk nkq k3 p1 plk) , home' , fixK τ' fs e
    where
    q = qOf p
    q<k : q < k
    q<k = ≤<-trans (q≤2 p) k3
    hp : p < 9
    hp = <-trans plk hk
    hq : q < 9
    hq = <-trans q<k hk
    npk : ¬ p ≡ k
    npk = lt≢ plk
    nkq : ¬ k ≡ q
    nkq e = lt≢ q<k (sym e)
    c : Board
    c = cyc k p hk hp hq npk nkq
    τ' : Board
    τ' = compEquiv τ c
    home' : Home τ'
    home' = cong (λ y → toℕ (equivFun c y)) (home-fzero τ h)
          ∙ toℕ-cyc k p hk hp hq npk nkq fzero
          ∙ cong (swapℕ p k) (swapℕ-other k q 0 (≥3→≢0 k3) (≥1→≢0 (q≥1 p)))
          ∙ swapℕ-other p k 0 (≥1→≢0 p1) (≥3→≢0 k3)
    fs : FixFrom (suc k) τ'
    fs y le = toℕ-cyc k p hk hp hq npk nkq (equivFun τ y)
            ∙ cong (λ j → swapℕ p k (swapℕ k q j)) jy
            ∙ cong (swapℕ p k) (swapℕ-other k q j (λ e → lt≢ le (sym e))
                                                  (λ e → lt≢ (<-trans q<k le) (sym e)))
            ∙ swapℕ-other p k j (λ e → lt≢ (<-trans plk le) (sym e)) (λ e → lt≢ le (sym e))
      where
      j = toℕ y
      jy : toℕ (equivFun τ y) ≡ j
      jy = fx y le
    e : toℕ (equivFun τ' xk) ≡ k
    e = toℕ-cyc k p hk hp hq npk nkq (equivFun τ xk)
      ∙ cong (swapℕ p k) (swapℕ-other k q p npk (q≢p p))
      ∙ swapℕ-a p k

sortLoop : (d : ℕ) → 3 + d ≤ 9 → (τ : Board) → Home τ → FixFrom (3 + d) τ
  → Σ[ τ' ∈ Board ] Reachable τ τ' × Home τ' × FixFrom 3 τ'
sortLoop zero _ τ h fx = τ , start , h , fx
sortLoop (suc d) le τ h fx =
  fst s2 , reach-trans (fst (snd s1)) (fst (snd s2)) , snd (snd s2)
  where
  s1 = sortStep (3 + d) (d , +-comm d 3) le τ h fx
  s2 = sortLoop d (<-weaken le) (fst s1) (fst (snd (snd s1))) (snd (snd (snd s1)))

-- with cells 0 and 3 … 8 fixed, an even board is solved
oneOrTwo : (n : ℕ) → ¬ n ≡ 0 → n < 3 → (n ≡ 1) ⊎ (n ≡ 2)
oneOrTwo zero nz _ = ⊥.rec (nz refl)
oneOrTwo (suc zero) _ _ = inl refl
oneOrTwo (suc (suc zero)) _ _ = inr refl
oneOrTwo (suc (suc (suc n))) _ h = ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred h))))

endgame : (τ : Board) → Home τ → FixFrom 3 τ → sgn τ ≡ false → τ ≡ solved
endgame τ h fx sg = go (oneOrTwo a (fst ra) (snd ra)) (oneOrTwo b (fst rb) (snd rb))
  where
  f = equivFun τ
  x1 x2 : Fin 9
  x1 = fsuc fzero
  x2 = fsuc (fsuc fzero)
  a = toℕ (f x1)
  b = toℕ (f x2)
  ra = tileRange τ 3 h fx x1 snotz (1 , refl)
  rb = tileRange τ 3 h fx x2 snotz (0 , refl)
  a≢b : ¬ a ≡ b
  a≢b e = snotz (injSuc (sym (cong toℕ (injℕ τ x1 x2 e))))
  pointwise : (g : ℕ → ℕ) → toℕ (f fzero) ≡ g 0 → a ≡ g 1 → b ≡ g 2
    → ((n : ℕ) → 3 ≤ n → g n ≡ n) → (x : Fin 9) → toℕ (f x) ≡ g (toℕ x)
  pointwise g g0 g1 g2 g3 (inl tt) = g0
  pointwise g g0 g1 g2 g3 (inr (inl tt)) = g1
  pointwise g g0 g1 g2 g3 (inr (inr (inl tt))) = g2
  pointwise g g0 g1 g2 g3 (inr (inr (inr y))) =
    fx (inr (inr (inr y))) le ∙ sym (g3 _ le)
    where
    le : 3 ≤ suc (suc (suc (toℕ y)))
    le = toℕ y , +-comm (toℕ y) 3
  go : (a ≡ 1) ⊎ (a ≡ 2) → (b ≡ 1) ⊎ (b ≡ 2) → τ ≡ solved
  go (inl a1) (inl b1) = ⊥.rec (a≢b (a1 ∙ sym b1))
  go (inr a2) (inr b2) = ⊥.rec (a≢b (a2 ∙ sym b2))
  go (inl a1) (inr b2) = equivℕ τ solved (pointwise (λ n → n) h a1 b2 (λ _ _ → refl))
  go (inr a2) (inl b1) = ⊥.rec (true≢false (sym (trE-odd 1 2 h1 h2 ne) ∙ cong sgn (sym sw12) ∙ sg))
    where
    h1 : 1 < 9
    h1 = 7 , refl
    h2 : 2 < 9
    h2 = 6 , refl
    ne : ¬ 1 ≡ 2
    ne = lt≢ (0 , refl)
    sw12 : τ ≡ trE 1 2 h1 h2 ne
    sw12 = equivℕ _ _ λ x →
        pointwise (swapℕ 1 2) h a2 b1
          (λ n le → swapℕ-other 1 2 n (λ e → lt≢ (≤<-trans (1 , refl) le) (sym e))
                                      (λ e → lt≢ le (sym e))) x
      ∙ sym (toℕ-trF 1 2 h1 h2 x)

----------------------------------------------------------------------------
-- (5) the converse: the invariant is exactly solvability

solvable : (τ : Board) → sgn τ ≡ cellColour (blankAt τ) → Reachable solved τ
solvable τ inv = reach-sym (subst (Reachable τ) (endgame τe hE fE sgE) r)
  where
  b : ℕ
  b = blankAt τ
  wh = walkHome-ok b (toℕ<n (equivFun τ fzero))
  τh : Board
  τh = runW τ (walkHome b)
  r₁ : Reachable τ τh
  r₁ = runW-reach τ b start refl (walkHome b) (fst wh)
  hh : Home τh
  hh = runW-blank τ b refl (walkHome b) ∙ snd wh
  fix9 : FixFrom 9 τh
  fix9 x le = ⊥.rec (¬m<m (<≤-trans (toℕ<n x) le))
  srt = sortLoop 6 ≤-refl τh hh fix9
  τe : Board
  τe = fst srt
  r : Reachable τ τe
  r = reach-trans r₁ (fst (snd srt))
  hE : Home τe
  hE = fst (snd (snd srt))
  fE : FixFrom 3 τe
  fE = snd (snd (snd srt))
  sgE : sgn τe ≡ false
  sgE = sym (⊕-false (sgn τe))
      ∙ cong (λ c → sgn τe ⊕ cellColour c) (sym hE)
      ∙ reach-invar r
      ∙ cong (_⊕ cellColour b) inv
      ∙ ⊕-self (cellColour b)

solvable-iff : (τ : Board)
  → (Reachable solved τ → sgn τ ≡ cellColour (blankAt τ))
  × (sgn τ ≡ cellColour (blankAt τ) → Reachable solved τ)
solvable-iff τ = reach-solved , solvable τ

solvable-≃ : (τ : Board) → ∥ Reachable solved τ ∥₁ ≃ (sgn τ ≡ cellColour (blankAt τ))
solvable-≃ τ = propBiimpl→Equiv PT.isPropPropTrunc (isSetBool _ _)
  (PT.rec (isSetBool _ _) reach-solved) (λ e → ∣ solvable τ e ∣₁)

-- invar ≡ false is the same condition
invar≡false→ : (τ : Board) → invar τ ≡ false → sgn τ ≡ cellColour (blankAt τ)
invar≡false→ τ = ⊕≡false _ _

→invar≡false : (τ : Board) → sgn τ ≡ cellColour (blankAt τ) → invar τ ≡ false
→invar≡false τ e = cong (_⊕ cellColour (blankAt τ)) e ∙ ⊕-self (cellColour (blankAt τ))

----------------------------------------------------------------------------
-- (6) exactly half of the boards are solvable

Solv Unsolv : Type
Solv = Σ[ τ ∈ Board ] invar τ ≡ false
Unsolv = Σ[ τ ∈ Board ] invar τ ≡ true

t78 : Board
t78 = trE 7 8 (1 , refl) (0 , refl) (lt≢ (0 , refl))

-- relabel tiles 7 and 8: the blank stays put, the sign flips
flip78 : Board → Board
flip78 τ = compEquiv t78 τ

invar-flip : (τ : Board) → invar (flip78 τ) ≡ not (invar τ)
invar-flip τ =
    cong (_⊕ cellColour (blankAt τ))
      (sgn-comp τ t78 ∙ cong (sgn τ ⊕_) (trE-odd 7 8 (1 , refl) (0 , refl) (lt≢ (0 , refl)))
                      ∙ ⊕-true (sgn τ))
  ∙ ⊕-not-l (sgn τ) (cellColour (blankAt τ))

flip² : (τ : Board) → flip78 (flip78 τ) ≡ τ
flip² τ = equivEq (funExt λ x → cong (equivFun τ) (trF² 7 8 (1 , refl) (0 , refl) (lt≢ (0 , refl)) x))

notFalse : {c : Bool} → c ≡ false → not c ≡ true
notFalse e = cong not e

notTrue : {c : Bool} → c ≡ true → not c ≡ false
notTrue e = cong not e

half : Solv ≃ Unsolv
half = isoToEquiv (iso to from sec ret)
  where
  to : Solv → Unsolv
  to (τ , e) = flip78 τ , invar-flip τ ∙ cong not e
  from : Unsolv → Solv
  from (τ , e) = flip78 τ , invar-flip τ ∙ cong not e
  sec : (u : Unsolv) → to (from u) ≡ u
  sec (τ , e) = Σ≡Prop (λ _ → isSetBool _ _) (flip² τ)
  ret : (s : Solv) → from (to s) ≡ s
  ret (τ , e) = Σ≡Prop (λ _ → isSetBool _ _) (flip² τ)

Solv≃Reach : Solv ≃ (Σ[ τ ∈ Board ] ∥ Reachable solved τ ∥₁)
Solv≃Reach = Σ-cong-equiv-snd λ τ →
  propBiimpl→Equiv (isSetBool _ _) PT.isPropPropTrunc
    (λ e → ∣ solvable τ (invar≡false→ τ e) ∣₁)
    (PT.rec (isSetBool _ _) (λ r → →invar≡false τ (reach-solved r)))


-- every board is solvable or unsolvable, exactly one of the two
private
  split : (τ : Board) (c : Bool) → invar τ ≡ c → Solv ⊎ Unsolv
  split τ false e = inl (τ , e)
  split τ true e = inr (τ , e)

  unsplit : Solv ⊎ Unsolv → Board
  unsplit (inl s) = fst s
  unsplit (inr u) = fst u

  unsplit-split : (τ : Board) (c : Bool) (e : invar τ ≡ c) → unsplit (split τ c e) ≡ τ
  unsplit-split τ false e = refl
  unsplit-split τ true e = refl

  split-inl : (τ : Board) (c : Bool) (e' : invar τ ≡ c) (e : invar τ ≡ false)
    → split τ c e' ≡ inl (τ , e)
  split-inl τ false e' e = cong inl (Σ≡Prop (λ _ → isSetBool _ _) refl)
  split-inl τ true e' e = ⊥.rec (true≢false (sym e' ∙ e))

  split-inr : (τ : Board) (c : Bool) (e' : invar τ ≡ c) (e : invar τ ≡ true)
    → split τ c e' ≡ inr (τ , e)
  split-inr τ false e' e = ⊥.rec (false≢true (sym e' ∙ e))
  split-inr τ true e' e = cong inr (Σ≡Prop (λ _ → isSetBool _ _) refl)

board-split : Board ≃ (Solv ⊎ Unsolv)
board-split = isoToEquiv (iso (λ τ → split τ (invar τ) refl) unsplit sec ret)
  where
  sec : (z : Solv ⊎ Unsolv) → split (unsplit z) (invar (unsplit z)) refl ≡ z
  sec (inl (τ , e)) = split-inl τ (invar τ) refl e
  sec (inr (τ , e)) = split-inr τ (invar τ) refl e
  ret : (τ : Board) → unsplit (split τ (invar τ) refl) ≡ τ
  ret τ = unsplit-split τ (invar τ) refl

-- so the boards are two copies of the solvable ones
board≃2×Solv : Board ≃ (Solv ⊎ Solv)
board≃2×Solv = compEquiv board-split (⊎-equiv (idEquiv Solv) (invEquiv half))

