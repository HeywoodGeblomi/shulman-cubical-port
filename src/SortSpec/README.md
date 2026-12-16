# SortSpec: a symmetry-invariant sort specification on BAut (Fin n)

Cubical Agda development, checked with `--safe`, with no holes, postulates or
`TERMINATING` pragmas.

| File | Content |
|---|---|
| `BAut.agda` | Vendored copy of `Cubical/Homotopy/BAut.agda` from agda/cubical PR #1346 (branch `add-baut`, commit `9d1e78c`). Module renamed to `SortSpec.BAut`; otherwise unchanged. MIT, copyright (c) 2018 github.com/agda/cubical contributors. |
| `Stage1.agda` | Totally ordered n-element types are contractible; constructive `sort`. |
| `Stage2.agda` | Bins equivalence for k bins of fixed sizes. |
| `Stage3.agda` | All compositions at once: k-coloured n-element types split as a composition of n plus one BAut per bin. |
| `Stage4.agda` | Bin-sort, prefix-sum slices, commuting square iff monotone, coset representatives (e_sort- vs e_in-relative). |
| `Stage5.agda` | Inversion count; the Stage 4 coset representatives are the unique minimal-length elements of their cosets. |
| `Stage6.agda` | `inv` is reduced-word length in adjacent transpositions; the bin fibre over `baseBAut` is the coset space `S_n / ∏ S_{n_i}` (for two bins `S_n / (S_a × S_b)`). |
| `Stage7.agda` | Braid and commutation relations; the Coxeter presentation `Word n / ~ ≃ (Fin n ≃ Fin n)`. |
| `Stage8.agda` | The Coxeter presentation is a group isomorphism `GroupIso (PresGroup n) (SymGroup n)`; Stage 6 cosets are effective. |
| `Stage9.agda` | Matsumoto's theorem: reduced words for the same permutation are connected by commutation and braid moves alone. |
| `Stage10.agda` | Exchange (left and right) and deletion properties; every word has a reduced subword with the same evaluation; the ±1 length step for `sᵢ · w`. |
| `Stage11.agda` | Surjective colourings: surjective iff every bin is non-empty; k-coloured n-element types with a surjective colouring split as a composition of n into k positive parts plus one BAut per bin (ordered set partitions). |
| `Stage12.agda` | Exchange with an explicit index: the deleted letter is a position `j : Fin (length ws)` computed by a proof-free function (`exchIdxL`, `exchIdxR`), left and right. |
| `Stage13.agda` | Right cosets `W π`: the `SlicesInOrder` representative is unique (`uniqueRepR`), and every right coset has exactly one (`cosetsR≃repsR`); `W \ S_n ≃ S_n / W` by inversion, so the bin fibre over `baseBAut` is also the right coset space. |
| `Stage14.agda` | Sign of a permutation (`par ∘ inv`): a homomorphism to ℤ/2, every adjacent transposition and every transposition `(a b)` is odd (with the explicit odd-length word); the 8-puzzle parity invariant, so a board with tiles 7 and 8 exchanged is unreachable. |
| `Stage15.agda` | The 8-puzzle converse: every board whose sign matches the colour of the blank's cell is reachable from the solved board (`solvable`), so the Stage 14 invariant is exactly solvability (`solvable-iff`, `solvable-≃`); exactly half of the boards are solvable (`half`, `board≃2×Solv`). |
| `Stage16.agda` | The sign is the determinant: permutation matrices `P σ` over ℤ, the Leibniz determinant summed over an explicit enumeration `Fin (n !) ≃ Perm n`, `det (P σ) ≡ ±1` by `sgn σ` (`det-perm`), multiplicativity (`det-perm-comp`, `P-mult`, `det-mult-perm`); the alternating group `Aₙ = ker sgn` is a normal subgroup of index 2 (`alt-normal`, `Alt≃Odd`, `Perm≃Alt⊎Alt`, `S/A≃Bool`); Cayley `Sₙ ↪ S_{n!}`. |
| `Stage17.agda` | Constructive domain theory starter: posets, ω-chains, ω-cpos with a chosen chain-sup operation, Scott-continuous maps; Kleene's least fixed point theorem (`lfp-fix`, `lfp-least`, `lfp-unique`) and Scott induction; the pointwise cpo, the lifting cpo `𝓛 A` of a set, and a WLPO no-go for the Bool Sierpiński order. |
| `Stage18.agda` | The determinant for all integer matrices: invariance of finite sums under any permutation, reindexing `∑Perm`, `det (Aᵀ) ≡ det A`, `det (A ·ₘ B) ≡ det A · det B`, rows-permutation and equal-rows (alternating) lemmas; `Sₙ / Aₙ ≅ ℤ/2` as a `GroupIso`; `|Aₙ| = n!/2` (`card-Alt`). |
| `All.agda` | Imports Stage1 to Stage18. |

The vendored `BAut` module is needed because this repository builds against
agda/cubical v0.9, which does not contain `Cubical/Homotopy/BAut.agda`.

## Typecheck

With Agda 2.8.0.2 and agda/cubical v0.9 registered (see the top-level README and SETUP.md):

```sh
agda src/SortSpec/All.agda
```

`src/Everything.agda` (and so `./build_all.sh` and CI) also imports these modules.

## Conventions

* `Fin` is `Cubical.Data.SumFin` (`Fin (suc k) = ⊤ ⊎ Fin k`), equivalent to `Cubical.Data.Fin.Fin`.
* `BAut Y = Σ[ Z ∈ Type ] ∥ Z ≡ Y ∥₁`, from `SortSpec.BAut`; `⟨ Z ⟩ = fst Z`.
* Orders are non-strict: `LinOrd A = TosetStr ℓ-zero A`, the library's total order, with a
  proposition-valued `≤` that is reflexive, transitive, antisymmetric and total
  (`∥ x ≤ y ⊎ y ≤ x ∥₁`). A strict order `<` is recoverable as `(x ≤ y) × (x ≢ y)`.
  The strict `<` development is not restated here.

## Statements

Stage 1 (`SortSpec.Stage1`):

```agda
LinOrd : Type → Type₁
LinOrd A = TosetStr ℓ-zero A

sort : (Z : BAut (Fin n)) → LinOrd ⟨ Z ⟩ → ⟨ Z ⟩ ≃ Fin n
sort-pres : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (x y : ⟨ Z ⟩)
  → TosetStr._≤_ T x y ≃ (equivFun (sort Z T) x ≤F equivFun (sort Z T) y)
sort-unique : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (e : ⟨ Z ⟩ ≃ Fin n)
  → ((x y : ⟨ Z ⟩) → TosetStr._≤_ T x y ≃ (equivFun e x ≤F equivFun e y))
  → e ≡ sort Z T
isContrLinBAut : isContr (Σ[ Z ∈ BAut (Fin n) ] LinOrd ⟨ Z ⟩)
decLeBAut : (Z : BAut (Fin n)) (T : LinOrd ⟨ Z ⟩) (x y : ⟨ Z ⟩) → Dec (TosetStr._≤_ T x y)

sortRev-check : (sortRev fzero , sortRev (fsuc fzero) , sortRev (fsuc (fsuc fzero)))
              ≡ (fsuc (fsuc fzero) , fsuc fzero , fzero)
sortRev-check = refl
```

`sort` is defined by `PropTrunc.rec` on the witness `∥ ⟨ Z ⟩ ≃ Fin n ∥₁` carried by `Z`
(via `BAut≃TypeEqvTo`). This is legitimate because order isomorphisms into `(Fin n , ≤)`
form a proposition (`rigid`). No choice principle is used. `sortRev` is
`equivFun (sort baseBAut revOrd)` on `Fin 3` with the reversed order, so `sortRev-check`
shows that `sort` computes: it sends 0, 1, 2 to 2, 1, 0.

Stage 2 (`SortSpec.Stage2`), for `k : ℕ` and `ns : Fin k → ℕ` with `n = totalSum ns`:

```agda
Bins : Type₁
Bins = Σ[ Z ∈ BAut (Fin n) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ]
         ((i : Fin k) → ∥ fiber f i ≃ Fin (ns i) ∥₁)

binsEquiv : Bins ≃ ((i : Fin k) → BAut (Fin (ns i)))
binsEquiv-fwd : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) (q : _) (i : Fin k)
  → fst (equivFun binsEquiv (Z , f , q) i) ≡ fiber f i      -- proved by refl
binsEquiv-bwd : (B : (i : Fin k) → BAut (Fin (ns i)))
  → fst (fst (invEq binsEquiv B)) ≡ (Σ[ i ∈ Fin k ] fst (B i))  -- proved by refl

isContrBAutFin0 : isContr (BAut (Fin 0))
binsEquiv₂ : (a b : ℕ) → Bins (two a b) ≃ (BAut (Fin a) × BAut (Fin b))
```

Empty bins (`ns i = 0`) are allowed. The sizes `ns` are fixed inputs, so the fiber-size
condition is carried as data.

Stage 3 (`SortSpec.Stage3`), for `n k : ℕ`:

```agda
Coloured : Type₁
Coloured = Σ[ Z ∈ BAut (Fin n) ] (⟨ Z ⟩ → Fin k)

Compositions : Type
Compositions = Σ[ ns ∈ (Fin k → ℕ) ] (totalSum ns ≡ n)

allBins  : Coloured ≃ (Σ[ c ∈ Compositions ] ((i : Fin k) → BAut (Fin (fst c i))))
allBins' : Coloured ≃ (Σ[ c ∈ Compositions ] Bins (fst c))
allBins-sizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k)
  → fst (fst (equivFun allBins (Z , f))) ≡ binSizes Z f   -- proved by refl
finInj : ∥ Fin a ≃ Fin b ∥₁ → a ≡ b
```

The composition is read off as the fiber cardinalities (`binSizes`, from the
library's `isFinSetFiber`); they sum to `n` by finite choice and `SumFinΣ≃`.
The colour profile (sizes, sum, mere fiber equivalences) is a proposition by `finInj`, so
adding it is an equivalence; then regroup by composition, transport along
`totalSum ns ≡ n`, and apply Stage 2's `binsEquiv` in each summand. Empty bins allowed.

Stage 4 (`SortSpec.Stage4`). `srt` is Stage 1's `sort` behind an `opaque` wrapper
(`srt≡sort : srt Z T ≡ sort Z T`, proved by `refl` inside the block), so nothing is proved by
evaluating `sort`; everything goes through `sort-pres` / `sort-unique`.

(1) Prefix-sum slices, for `ns : Fin k → ℕ` and `p : totalSum ns ≡ n` (module `Slices ns p`):

```agda
offset : (ns : Fin k → ℕ) → Fin k → ℕ          -- offset ns i = Σ_{j<i} ns j
offset-step : toℕ i < toℕ j → offset ns i + ns i ≤ offset ns j
sliceEquiv : (Σ[ i ∈ Fin k ] Fin (ns i)) ≃ Fin n
sl i r = equivFun sliceEquiv (i , r)
toℕ-sl : toℕ (sl i r) ≡ offset ns i + toℕ r
sl-lower : offset ns i ≤ toℕ (sl i r)
sl-upper : toℕ (sl i r) < offset ns i + ns i
sl-inj : sl i r ≡ sl i r' → r ≡ r'
sl-disjoint : sl i r ≡ sl j r' → i ≡ j
sl-cover : (u : Fin n) → Σ[ i ∈ Fin k ] Σ[ r ∈ Fin (ns i) ] sl i r ≡ u
```

Coset conditions on `f g : Fin n → Fin n`:

```agda
IncOnSlices f   = ∀ i r r' → toℕ r < toℕ r' → toℕ (f (sl i r)) < toℕ (f (sl i r'))       -- left coset form
SlicesInOrder g = ∀ u v i r r' → g u ≡ sl i r → g v ≡ sl i r' → toℕ u < toℕ v → toℕ r < toℕ r'  -- right coset form
inc→inOrder : (∀ u → f (g u) ≡ u) → IncOnSlices f → SlicesInOrder g
inOrder→inc : (∀ s → g (f s) ≡ s) → SlicesInOrder g → IncOnSlices f
```

(2)–(4), module `BinSort Z T b` with `Z : BAut (Fin n)`, `T : LinOrd ⟨ Z ⟩`, `b : ⟨ Z ⟩ → Fin k`:

```agda
lexOrd : LinOrd ⟨ Z ⟩     -- x ⊑L y = (toℕ (b x) < toℕ (b y)) ⊎ ((toℕ (b x) ≡ toℕ (b y)) × x ≤ y)
e-sort     = srt Z T
e-bin-sort = srt Z lexOrd                 -- (2)
Monotone   = ∀ x y → x ≤ y → b x ≤F b y
Contiguous = ∀ x y z → x ≤ y → y ≤ z → b x ≡ b z → b y ≡ b x
square : (e-bin-sort ≡ e-sort) ≃ Monotone  -- (3)
mono→contig : Monotone → Contiguous
σ u = equivFun e-sort (invEq e-bin-sort u)
τ u = equivFun e-bin-sort (invEq e-sort u)
```

and, for a composition (`module Placement ns p h`, `h : ∀ i → ∥ fiber b i ≃ Fin (ns i) ∥₁`, as
produced by Stage 3), with `rank i = srt (fiber b i , …) (T restricted)`:

```agda
place≡binSort  : place ≡ e-bin-sort       -- place = sort each fibre by T, put it in slice i
binSort-place  : equivFun e-bin-sort x ≡ sl (b x) (equivFun (rank (b x)) (x , refl))   -- (2)
binSort-offset : toℕ (equivFun e-bin-sort x) ≡ offset ns (b x) + toℕ (equivFun (rank (b x)) (x , refl))
binSort-inSlice : offset ns (b x) ≤ toℕ (e-bin-sort x) < offset ns (b x) + ns (b x)
σ-inc     : IncOnSlices σ       -- (4) e-sort ∘ e-bin-sort⁻¹ increasing on every slice
τ-inOrder : SlicesInOrder τ     -- (4) e-bin-sort ∘ e-sort⁻¹, right-coset form
```

(3) counterexample (`Fin 2`, standard order, `b = swap2`, two singleton bins):
`swap-contiguous : Contiguous`, `swap-notMonotone : ¬ Monotone`,
`swap-noSquare : ¬ (e-bin-sort ≡ e-sort)`. So contiguous bins are strictly weaker than monotone.

(5), module `Framed Z T b e-in`, `e-in : ⟨ Z ⟩ ≃ Fin n` (input framing):

```agda
π u = equivFun (srt Z T) (invEq e-in u)                   -- framed permutation
inOrd : LinOrd ⟨ Z ⟩                                      -- x ⊑ y = e-in x ≤F e-in y
sort-inOrd : srt Z inOrd ≡ e-in
e-stable = srt Z (lexOrd for (b x , e-in x))              -- stable bin-sort
stable-inc     : IncOnSlices   (λ u → equivFun e-in (invEq e-stable u))
stable-inOrder : SlicesInOrder (λ u → equivFun e-stable (invEq e-in u))
tieFails         : ¬ IncOnSlices   (λ u → equivFun swap2≃ (invEq e-bin-sort u))   -- n = 2, k = 1
tieFails-inOrder : ¬ SlicesInOrder (λ u → equivFun e-bin-sort (invEq swap2≃ u))
```

The coset statements are relative to a reference: `σ-inc`/`τ-inOrder` are relative to `e-sort`;
`stable-inc`/`stable-inOrder` are relative to `e-in`. The T-tie bin-sort is in general **not**
the e-in-relative representative: `tieFails` (one bin of size 2, `T` standard, `e-in` = swap)
shows it fails both coset forms. The stable bin-sort, which breaks ties by the order pulled back
from `e-in`, satisfies both. No surjectivity (`ns i > 0`) is assumed anywhere.

Stage 5 (`SortSpec.Stage5`): Coxeter-length minimality of the Stage 4 representatives.
`inv` is opaque and is used only through the lemmas listed; `inv0→id` goes through
`srt-unique` on `(Fin n , ≤)`, never by evaluating `sort`.

```agda
InvPair f = Σ[ (u , v) ∈ Fin n × Fin n ] (toℕ u < toℕ v) × (toℕ (f v) < toℕ (f u))
inv : (Fin n → Fin n) → ℕ                      -- inv f = card (InvPair f)
inv-≃ : InvPair f ≃ InvPair g → inv f ≡ inv g
inv-⊎ : InvPair f ≃ (InvPair g ⊎ InvPair h) → inv f ≡ inv g + inv h
inv-id : inv (idfun (Fin n)) ≡ 0
inv0→id : (w : Fin n ≃ Fin n) → inv (equivFun w) ≡ 0 → w ≡ idEquiv (Fin n)
invInv : (e : Fin n ≃ Fin n) → inv (equivFun e) ≡ inv (invEq e)
```

Slice-preserving maps, module `Coset ns p` (slices from Stage 4's `Slices ns p`):

```agda
slc u = fst (invEq sliceEquiv u)               -- the slice containing u
SlicePreserving w = ∀ u → slc (w u) ≡ slc u
fromBlocks : (∀ i r → w (sl i r) ≡ sl i (wi i r)) → SlicePreserving w
toBlocks   : SlicePreserving w → Σ[ wi ∈ (∀ i → Fin (ns i) → Fin (ns i)) ] (∀ i r → w (sl i r) ≡ sl i (wi i r))
slc-mono   : toℕ u < toℕ v → toℕ (slc u) ≤ toℕ (slc v)
```

For `σ : Fin n → Fin n` with `IncOnSlices σ` and `w : Fin n ≃ Fin n` slice-preserving (`module Left σ inc w sp`):

```agda
inv-comp : inv (σ ∘ w) ≡ inv σ + inv w
minimal  : inv σ ≤ inv (σ ∘ w)
minimal≡ : (inv (σ ∘ w) ≡ inv σ) ≃ (w ≡ idEquiv (Fin n))
uniqueRep : IncOnSlices σ → IncOnSlices (σ ∘ w) → w ≡ idEquiv (Fin n)
```

The proof splits the inversion pairs of `σ ∘ w` into same-slice pairs, which are exactly the
inversions of `w` because `σ` is increasing on slices, and cross-slice pairs, which match the
inversions of `σ` after reindexing by `w` because `w` keeps cross-slice order.
So `σ` is the unique minimal-`inv` element of its left coset `σ W`, where `W` is the group of
slice-preserving permutations, i.e. `∏ S_{n_i}` acting inside the slices.

Right cosets, for `τ : Fin n ≃ Fin n` with `SlicesInOrder τ` (`module Right τ ord w sp`), via `invInv`:

```agda
inv-comp : inv (w ∘ τ) ≡ inv τ + inv w
minimal  : inv τ ≤ inv (w ∘ τ)
minimal≡ : (inv (w ∘ τ) ≡ inv τ) ≃ (w ≡ idEquiv (Fin n))
```

Applications:

* e-sort-relative (`BinSortMinimal Z T b ns p h`): `σ-minimal`, `σ-minimal≡` and `σ-unique` for
  `σ = e-sort ∘ e-bin-sort⁻¹`; `τ-minimal` and `τ-minimal≡` for `τ = e-bin-sort ∘ e-sort⁻¹`.
* e-in-relative (`StableMinimal Z T b e-in ns p h`): `stable-minimal`, `stable-minimal≡` and
  `stable-unique` for `ρ = e-in ∘ e-stable⁻¹`.

Stage 5 also exports `inv-⊎Fin : InvPair f ≃ (InvPair g ⊎ Fin m) → inv f ≡ inv g + m`
(added with Stage 6, inside the opaque `inv` block).

Stage 6 (`SortSpec.Stage6`):

(A) Adjacent transpositions `sw i` (`s_i`, swapping positions `i` and `i+1`), generators
`Gen n = Σ[ i ∈ ℕ ] (suc i < n)`, words `Word n = List (Gen n)` and
`evalW (g ∷ ws) = evalW ws ∘ s_g`.

```agda
inv-step        : StepResult w (w ∘ s_i)   -- inv (w ∘ s_i) ≡ suc (inv w)  or  suc (inv (w ∘ s_i)) ≡ inv w
inv-step-left   : StepResult w (s_i ∘ w)   -- the same on the left
wordLower       : (ws : Word n) → inv (evalW ws) ≤ length ws
wordExists      : (m : ℕ) (w : Fin n ≃ Fin n) → inv w ≡ m
                → Σ[ ws ∈ Word n ] (evalW ws ≡ w) × (length ws ≡ m)
invIsWordLength : (w : Fin n ≃ Fin n)
                → (Σ[ ws ∈ Word n ] (evalW ws ≡ w) × (length ws ≡ inv w))
                × ((ws : Word n) → evalW ws ≡ w → inv w ≤ length ws)
```

`wordExists` is constructive: it searches for an adjacent descent and removes it
(bubble sort). With no adjacent descent there is no inversion, so `inv w ≡ 0` and `w` is the identity.

(B) For a composition `ns` of `n` (`module Grass ns p`):

```agda
Colourings = Σ[ f ∈ (Fin n → Fin k) ] (∀ j → ∥ fiber f j ≃ Fin (ns j) ∥₁)
Reps       = Σ[ σ ∈ Fin n ≃ Fin n ] IncOnSlices (equivFun σ)
R π π'     = SlicePreserving (π⁻¹ ∘ π')      -- π' ∈ π W,  W = ∏ S_{n_i}
Cosets     = (Fin n ≃ Fin n) / R             -- set-quotient HIT

colourings≃reps   : Colourings ≃ Reps        -- f ↦ e-sort ∘ e-bin-sort⁻¹ (Stage 4 σ)
cosets≃reps       : Cosets ≃ Reps            -- every coset has exactly one IncOnSlices element
cosets≃colourings : Cosets ≃ Colourings
binsFiber         : fiber (fst : Bins ns → BAut (Fin n)) baseBAut ≃ Colourings
binsFiber≃cosets  : fiber (fst : Bins ns → BAut (Fin n)) baseBAut ≃ Cosets
```

For two bins, `Grass2 a b` gives `grassmannian : Cosets ≃ Colourings` for `S_{a+b} / (S_a × S_b)`,
and `binsFiber₂ a b` identifies the fibre of `Bins (two a b)` over `baseBAut` with the coset set.
The inverse of `cosets≃reps` is `σ ↦ [ σ ]`. Its well-definedness goes through the colouring
`slc ∘ π⁻¹`, which is constant on cosets. The quotient is the full `SetQuotients` HIT.

Stage 7 (`SortSpec.Stage7`):

(1) Relations on the Stage 6 generators (`sw²` is from Stage 6):

```agda
sw-invol : (λ x → sw i (sw i x)) ≡ (λ x → x)
sw-comm  : suc j < n → suc (suc i) ≤ j → (x : Fin n) → sw i (sw j x) ≡ sw j (sw i x)
sw-braid : suc (suc i) < n → (x : Fin n)
         → sw i (sw (suc i) (sw i x)) ≡ sw (suc i) (sw i (sw (suc i) x))
```

(2) The presentation. `_~_` is an inductive relation on `Word n`: refl, sym, trans, `~cons`
(congruence under `g ∷_`), and the three rules `~sq : g ∷ g ∷ t ~ t`,
`~comm : g ∷ h ∷ t ~ h ∷ g ∷ t` (when `fst g + 2 ≤ fst h`) and
`~braid : g ∷ h ∷ g ∷ t ~ h ∷ g ∷ h ∷ t` (when `fst h ≡ suc (fst g)`).
Rewriting inside a word follows from `~cons` (`~++L`).

```agda
soundEq      : ws ~ ws' → evalW ws ≡ evalW ws'          -- easy direction
complete     : evalW ws ≡ evalW ws' → ws ~ ws'          -- hard direction
Pres n       = Word n / _~_                             -- SetQuotients HIT
presentation : (n : ℕ) → Pres n ≃ (Fin n ≃ Fin n)
codeEquiv    : (n : ℕ) → Code n ≃ (Fin n ≃ Fin n)       -- Code 0 = Unit, Code (suc n) = (Σ j , j < suc n) × Code n
```

The hard direction uses normal forms `nfC (suc n) ((j , _) , c) = C_j ++ liftW (nfC n c)`.
Here `C_j = [j-1, …, 1, 0]` is a descending run, and `liftW` shifts generators up by one,
so they act on positions `1 … n`.
* `CL`: one generator times a normal form is ~ a normal form. The four cases (i = j, i+1 = j,
  i+1 < j, j < i) use `~sq`, `~braid` (`braidPast`) and `~comm` (`commPast`), plus the
  induction hypothesis on `n` through `~lift`.
* `toNF`: every word is ~ a normal form.
* `codeInj`: equal evaluations force equal codes. `j` is the position sent to 0.
* The inverse of `presentation` is the bubble-sort word of Stage 6 (`wordExists`).

Stage 8 (`SortSpec.Stage8`):

Composition order: `evalW (g ∷ ws) = compEquiv (sE g) (evalW ws)`, whose function is
`evalW ws ∘ s_g`.

```agda
evalW-++ : (ws₁ ws₂ : Word n) → evalW (ws₁ ++ ws₂) ≡ compEquiv (evalW ws₁) (evalW ws₂)
           -- function: evalW ws₂ ∘ evalW ws₁, so the left word is applied first
evalW-rev : (ws : Word n) → evalW (rev ws) ≡ invEquiv (evalW ws)
```

Group structures:

* `PresGroup n` on `Pres n`: `[ws₁] · [ws₂] = [ws₁ ++ ws₂]` (`rec2`, well-defined by `~++R` and `~++L`),
  unit `[[]]`, inverse `[ws]⁻¹ = [rev ws]` (well-defined by `complete` and `evalW-rev`).
  The inverse laws are `revR : ws ++ rev ws ~ []` and `revL : rev ws ++ ws ~ []`.
* `SymGroup n` on `Fin n ≃ Fin n`: `σ · τ = compEquiv σ τ`, unit `idEquiv`, inverse `invEquiv`.

```agda
presentationHom : IsGroupHom (PresGroup n .snd) (Iso.fun (equivToIso (presentation n))) (SymGroup n .snd)
presentationIso : GroupIso (PresGroup n) (SymGroup n)
```

Optional: Stage 6 cosets are effective,
`cosetsEffective ns p : (π π' : Fin n ≃ Fin n) → ([ π ] ≡ [ π' ]) ≃ R π π'`,
via `cosets≃reps` and `rt2`.

Stage 9 (`SortSpec.Stage9`):

`_≈_` is the inductive congruence on `Word n` generated by `≈comm` and `≈braid` only (same side
conditions as Stage 7, no `g ∷ g ∷ t ≈ t`), with refl, sym, trans and `≈cons`.

```agda
≈length   : ws ≈ ws' → length ws ≡ length ws'
≈evalW    : ws ≈ ws' → evalW ws ≡ evalW ws'
Reduced ws = length ws ≡ inv (equivFun (evalW ws))
reduced→minimal : Reduced ws → (ws' : Word n) → evalW ws' ≡ evalW ws → length ws ≤ length ws'
minimal→reduced : ((ws' : Word n) → evalW ws' ≡ evalW ws → length ws ≤ length ws') → Reduced ws
tailRed   : Reduced (g ∷ ws) → Reduced ws
toNF≈     : (n : ℕ) (ws : Word n) → Reduced ws → Σ[ c ∈ Code n ] (ws ≈ nfC n c)
matsumoto : (ws ws' : Word n) → Reduced ws → Reduced ws' → evalW ws ≡ evalW ws' → ws ≈ ws'
```

The proof goes through Stage 7's normal forms, not the exchange property.
* `CL≈` redoes Stage 7's `CL` with length-preserving moves only (`commPast≈`, `braidPast≈`).
  For a generator `g` and a code `c`, either `g ∷ nfC c ≈ nfC c'`, or `nfC c ≈ g ∷ nfC c'`.
  The second case is the one where Stage 7 used `~sq`.
* In `toNF≈`, the second case would make the reduced word `g ∷ ws` ≈ `g ∷ g ∷ nfC c'`.
  That evaluates like `nfC c'` but is two letters longer, which contradicts `wordLower`.
* Two reduced words with equal evaluation reach normal forms with equal codes (`codeInj`).

Stage 10 (`SortSpec.Stage10`):

`OneDel ws ws'` says `ws'` is `ws` with exactly one letter deleted (`here`/`there`); `SubW` is the
subword relation. `Asc w g` / `Dsc w g` compare `w` at positions `i` and `i+1` for `g = sᵢ`.
`SwapAt V W a b` says `V` agrees with `W ∘ (a b)` pointwise. With Stage 8's diagram order,
`g ∷ ws` is `s·w` and `ws ∷ʳ g` is `w·s`.

```agda
lengthStep : (g : Gen n) (ws : Word n)
  → (Asc (evalW ws) g → inv (evW (g ∷ ws)) ≡ suc (inv (evW ws)))
  × (Dsc (evalW ws) g → suc (inv (evW (g ∷ ws))) ≡ inv (evW ws))
strongDel : (ws : Word n) (a b : Fin n) → toℕ a < toℕ b → toℕ (evW ws b) < toℕ (evW ws a)
  → Σ[ ws' ∈ Word n ] OneDel ws ws' × SwapAt (evW ws') (evW ws) a b
exchangeL : (g : Gen n) (ws : Word n) → Reduced ws → ¬ Reduced (g ∷ ws)
  → Σ[ ws' ∈ Word n ] OneDel ws ws' × (evalW (g ∷ ws) ≡ evalW ws') × Reduced ws'
exchangeR : (ws : Word n) (g : Gen n) → Reduced ws → ¬ Reduced (ws ∷ʳ g)
  → Σ[ ws' ∈ Word n ] OneDel ws ws' × (evalW (ws ∷ʳ g) ≡ evalW ws') × Reduced ws'
deletion : (ws : Word n) → ¬ Reduced ws
  → Σ[ u ∈ Word n ] Σ[ v ∈ Word n ] OneDel ws u × OneDel u v × (evalW v ≡ evalW ws)
reducedSubword : (ws : Word n) → Σ[ v ∈ Word n ] SubW ws v × Reduced v × (evalW v ≡ evalW ws)
```

* `strongDel` is a strong exchange that needs no reducedness: if `a < b` is an inversion of
  `evalW ws`, deleting one letter gives `evalW ws ∘ (a b)`. Induction on the word: delete the
  head when `(a, b) = (h, h+1)`; otherwise `s_h` preserves `a < b` (`swℕ-mono`) and the
  transposition is conjugated through `s_h` pointwise.
* `exchangeL` is `strongDel` at `(i, i+1)`; the descent comes from Stage 6's `inv-up`/`inv-down`,
  and `ws'` is reduced by counting length. `exchangeR` follows by reversal (`evalW-rev`).
* `deletion` and `reducedSubword` iterate the exchange step (fuel on length, no `TERMINATING`).
* The deleted letter is given as a `OneDel` proof here; Stage 12 names it by an explicit index.

Stage 11 (`SortSpec.Stage11`): non-empty bins. `AllPos ns = (i : Fin k) → 0 < ns i`;
`isSurjection` is the library's (`(b : B) → ∥ fiber f b ∥₁`).

```agda
inhab≃pos : ∥ F ≃ Fin m ∥₁ → ∥ F ∥₁ ≃ (0 < m)

-- fixed composition ns (Stage 2)
surj≃allPos   : (b : Bins ns) → isSurjection (fst (snd b)) ≃ AllPos ns
surjBinsEquiv : AllPos ns
  → (Σ[ b ∈ Bins ns ] isSurjection (fst (snd b))) ≃ ((i : Fin k) → BAut (Fin (ns i)))
surjBinsEmpty : ¬ AllPos ns → ¬ (Σ[ b ∈ Bins ns ] isSurjection (fst (snd b)))

-- all positive compositions (Stage 3), for n k : ℕ
ColouredSurj    = Σ[ Z ∈ BAut (Fin n) ] Σ[ f ∈ (⟨ Z ⟩ → Fin k) ] isSurjection f
PosCompositions = Σ[ ns ∈ (Fin k → ℕ) ] (totalSum ns ≡ n) × AllPos ns
surj≃posSizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) → isSurjection f ≃ AllPos (binSizes n k Z f)
surjAllBins   : ColouredSurj ≃ (Σ[ c ∈ PosCompositions ] ((i : Fin k) → BAut (Fin (fst c i))))
surjAllBins-sizes : (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) (s : isSurjection f)
  → fst (fst (equivFun surjAllBins (Z , f , s))) ≡ binSizes n k Z f   -- proved by refl

decAllPos : (ns : Fin k → ℕ) → Dec (AllPos ns)
decSurj   : (n k : ℕ) (Z : BAut (Fin n)) (f : ⟨ Z ⟩ → Fin k) → Dec (isSurjection f)
```

* `inhab≃pos`: `Fin m` has an element iff `0 < m`; both sides are propositions.
* Applied to each bin, it turns surjectivity into `AllPos` of the bin sizes. Stage 2's `Bins`
  carries the mere fiber equivalences, and so does Stage 3's colour profile (`profile`).
* `surjAllBins` is `Σ-cong-equiv` along Stage 3's `allBins` with that fiberwise equivalence,
  then a regrouping. The right side is the ordered set partitions of an n-element type into
  k non-empty blocks.

Stage 12 (`SortSpec.Stage12`): exchange with an explicit index. `delAt ws j` is `ws` with letter
`j : Fin (length ws)` deleted. `firstHit ws a b` walks along `ws` carrying `(a , b)`: at `s_h` it stops
if `(a , b) = (h , h+1)` and otherwise moves to `(s_h a , s_h b)`. It is Stage 10's `strongDel`
recursion with the proofs removed, so the index evaluates on closed words.

```agda
delAt        : (ws : Word n) → Fin (length ws) → Word n
delAt-OneDel : (ws : Word n) (j : Fin (length ws)) → OneDel ws (delAt ws j)
delIdx-spec  : (d : OneDel ws ws') → delAt ws (delIdx d) ≡ ws'

firstHit : (ws : Word n) → Fin n → Fin n → Maybe (Fin (length ws))
exchIdxL : Gen n → (ws : Word n) → Maybe (Fin (length ws))
exchIdxL g ws = firstHit ws (posL g) (posR g)
exchIdxR : (ws : Word n) → Gen n → Maybe (Fin (length ws))
exchIdxR ws g = map-Maybe (unrevIdx ws) (exchIdxL g (rev ws))

strongDelIdx : (ws : Word n) (a b : Fin n) → toℕ a < toℕ b → toℕ (evW ws b) < toℕ (evW ws a)
  → Σ[ j ∈ Fin (length ws) ] (firstHit ws a b ≡ just j) × SwapAt (evW (delAt ws j)) (evW ws) a b
exchangeDscIdx : (g : Gen n) (ws : Word n) → Dsc (evalW ws) g
  → Σ[ j ∈ Fin (length ws) ] (exchIdxL g ws ≡ just j) × (evalW (g ∷ ws) ≡ evalW (delAt ws j))
exchangeIdxL : (g : Gen n) (ws : Word n) → Reduced ws → ¬ Reduced (g ∷ ws)
  → Σ[ j ∈ Fin (length ws) ] (exchIdxL g ws ≡ just j)
      × (evalW (g ∷ ws) ≡ evalW (delAt ws j)) × Reduced (delAt ws j)
exchangeIdxR : (ws : Word n) (g : Gen n) → Reduced ws → ¬ Reduced (ws ∷ʳ g)
  → Σ[ j ∈ Fin (length ws) ] (exchIdxR ws g ≡ just j)
      × (evalW (ws ∷ʳ g) ≡ evalW (delAt ws j)) × Reduced (delAt ws j)
exchIdxL-nothing : (g : Gen n) (ws : Word n) → Reduced ws → exchIdxL g ws ≡ nothing → Reduced (g ∷ ws)
```

* The `Σ` in the exchange theorems is pinned down by `exchIdxL g ws ≡ just j`: the index is
  the value of the function, not an arbitrary witness.
* `exchangeIdxR` mirrors the left index on `rev ws` by `unrevIdx ws j = length ws ∸ suc j`
  (`unrevIdx-spec : delAt ws (unrevIdx ws j) ≡ rev (delAt (rev ws) j)`).
* Closed check by `refl` in S_3 with `w₀ = s₁ s₀ s₁`: `exchIdxL s₀ w₀ ≡ just 2` (leaving `s₁ s₀`) and
  `exchIdxR w₀ s₀ ≡ just 0` (leaving `s₀ s₁`).
* The converse of `exchIdxL-nothing` (an ascent gives `nothing`) is not proved.

Stage 13 (`SortSpec.Stage13`): right cosets `W π`, where `W` is the slice-preserving permutations
(`∏ S_{n_i}`). Everything comes from the left side by inverting, `π ↦ π⁻¹`.

```agda
uniqueRepR : (τ : Fin n ≃ Fin n) → SlicesInOrder (equivFun τ)
  → (w : Fin n ≃ Fin n) (sp : SlicePreserving (equivFun w))
  → SlicesInOrder (λ u → equivFun w (equivFun τ u)) → w ≡ idEquiv (Fin n)
```

For a composition `ns` of `n` (`module GrassR ns p`):

```agda
RepsR    = Σ[ τ ∈ Fin n ≃ Fin n ] SlicesInOrder (equivFun τ)
RR π π'  = SlicePreserving (λ u → equivFun π' (invEq π u))   -- π' ∈ W π
CosetsR  = (Fin n ≃ Fin n) / RR                              -- set-quotient HIT

RR→Rinv            : RR π π' → R (invEquiv π) (invEquiv π')
repR-RR            : (π : Fin n ≃ Fin n) → RR π (fst (repR π))
cosetsR≃repsR      : CosetsR ≃ RepsR       -- every right coset has exactly one SlicesInOrder element
repsR≃reps         : RepsR ≃ Reps          -- τ ↦ τ⁻¹
cosetsR≃cosets     : CosetsR ≃ Cosets      -- W \ S_n ≃ S_n / W
cosetsR≃colourings : CosetsR ≃ Colourings
binsFiber≃cosetsR  : fiber (fst : Bins ns → BAut (Fin n)) baseBAut ≃ GrassR.CosetsR ns refl
```

* `uniqueRepR` applies Stage 5's `uniqueRep` to `τ⁻¹` and `w⁻¹`, using `inOrder→inc` on
  `τ` and on `w ∘ τ`. With Stage 5's `Right.minimal≡`, the `SlicesInOrder` element is the
  unique minimal-`inv` element of `W τ`.
* `repR π` inverts the Stage 6 representative of `π⁻¹ W`. The quotient map is well-defined
  because `RR→Rinv` sends right-coset relatedness to left-coset relatedness of the inverses.
* The Stage 4 `τ = e-bin-sort ∘ e-sort⁻¹` is a `RepsR` element (`τ-inOrder`).

Stage 14 (`SortSpec.Stage14`): the sign of a permutation and the 8-puzzle. `inv` is opaque, so every
sign is computed through the Stage 6 step lemmas, never by normalising `inv`. Note that
`compEquiv f g = g ∘ f`.

```agda
sgn       : (Fin n ≃ Fin n) → Bool               -- par (inv (equivFun w)); true = odd
sgn-left  : sgn (compEquiv w (sE g)) ≡ not (sgn w)   -- s_g ∘ w
sgn-right : sgn (compEquiv (sE g) w) ≡ not (sgn w)   -- w ∘ s_g
sgn-word  : (ws : Word n) → sgn (evalW ws) ≡ par (length ws)
sgn-comp  : (σ τ : Fin n ≃ Fin n) → sgn (compEquiv τ σ) ≡ sgn σ ⊕ sgn τ
sgn-gen   : (g : Gen n) → sgn (sE g) ≡ true

trE        : (a b : ℕ) → a < n → b < n → ¬ a ≡ b → Fin n ≃ Fin n   -- the transposition (a b)
tWord      : (d a c : ℕ) → c ≡ suc (d + a) → c < n → Word n      -- s_a … s_{c-1} … s_a
tWord-odd  : par (length (tWord d a c e hc)) ≡ true
tWord-eval : evalW (tWord d a c e hc) ≡ trE a c ha hc ne
trE-odd    : (a b : ℕ) (ha : a < n) (hb : b < n) (ne : ¬ a ≡ b) → sgn (trE a b ha hb ne) ≡ true
```

The 8-puzzle: a board is `τ : Fin 9 ≃ Fin 9` (tile ↦ cell, tile 0 is the blank). Cell `r · 3 + c` has
colour `par (r + c)` (`cellColour`, read off by `rcOf`, with `rcOf-cell`). `Slide u v` is one of the
twelve grid edges (`horiz`, `vert`); a `Move τ` is an edge with the blank at one end, and
`doMove τ m = compEquiv τ (slideE s)` exchanges the contents of the two cells.

```agda
slideFacts  : Slide u v → (u < 9) × (v < 9) × (¬ u ≡ v) × (cellColour v ≡ not (cellColour u))
sgn-move    : (τ : Board) (m : Move τ) → sgn (doMove τ m) ≡ not (sgn τ)
blank-move  : (τ : Board) (m : Move τ) → cellColour (blankAt (doMove τ m)) ≡ not (cellColour (blankAt τ))
invar τ     = sgn τ ⊕ cellColour (blankAt τ)
reach-invar : Reachable τ₀ τ → invar τ ≡ invar τ₀
unreachable : ¬ invar τ ≡ invar τ₀ → ¬ Reachable τ₀ τ
reach-solved       : Reachable solved τ → sgn τ ≡ cellColour (blankAt τ)
swap78-unreachable : ¬ Reachable solved swap78   -- swap78 = sE (7 , _): tiles 7 and 8 exchanged
```

* `sgn-comp` writes both permutations as words (Stage 6 `wordExists`), concatenates them
  (Stage 8 `evalW-++`) and uses `sgn-word` with `par (a + b) ≡ par a ⊕ par b`.
* `tWord-eval` is induction on the distance, using the conjugation
  `(a c) = s_a ∘ (a+1 c) ∘ s_a` (`trE-conj`, from the ℕ-level `conjℕ`). The word has length `2d + 1`.
* The colour flips on every edge because each slide moves the blank one row or one column.

Stage 15 (`SortSpec.Stage15`): the converse of the 8-puzzle invariant. Boards, moves, `Reachable`,
`sgn` and `invar` are Stage 14's. No search over the `9!/2` states happens inside Agda.

```agda
reach-sym    : Reachable τ₀ τ → Reachable τ τ₀
reach-right  : (ρ : Board) → equivFun ρ fzero ≡ fzero → Reachable τ₀ τ₁ → Reachable (compEquiv ρ τ₀) (compEquiv ρ τ₁)
runW-reach   : (τ : Board) (b : ℕ) → Reachable τ₀ τ → blankAt τ ≡ b → (es : List Edge) → okFrom b es ≡ true → Reachable τ₀ (runW τ es)
cycReach     : … → 3 ≤ k → 1 ≤ p → p < k → Reachable solved (cyc k p …)   -- cell 3-cycle p → k → qOf p → p
sortLoop     : (d : ℕ) → 3 + d ≤ 9 → (τ : Board) → Home τ → FixFrom (3 + d) τ → Σ[ τ' ∈ Board ] Reachable τ τ' × Home τ' × FixFrom 3 τ'
endgame      : (τ : Board) → Home τ → FixFrom 3 τ → sgn τ ≡ false → τ ≡ solved

solvable     : (τ : Board) → sgn τ ≡ cellColour (blankAt τ) → Reachable solved τ
solvable-iff : (τ : Board) → (Reachable solved τ → sgn τ ≡ cellColour (blankAt τ)) × (sgn τ ≡ cellColour (blankAt τ) → Reachable solved τ)
solvable-≃   : (τ : Board) → ∥ Reachable solved τ ∥₁ ≃ (sgn τ ≡ cellColour (blankAt τ))

half         : Solv ≃ Unsolv          -- Solv = Σ τ , invar τ ≡ false;  Unsolv = Σ τ , invar τ ≡ true
board-split  : Board ≃ (Solv ⊎ Unsolv)
board≃2×Solv : Board ≃ (Solv ⊎ Solv)
Solv≃Reach   : Solv ≃ (Σ[ τ ∈ Board ] ∥ Reachable solved τ ∥₁)
```

* Moves are left composition by a cell swap and their legality depends only on where the blank
  is, so precomposing with a tile relabelling that fixes the blank tile preserves reachability
  (`reach-right`). Every slide is its own inverse (`undo`), so `Reachable` is symmetric.
* The blank is walked home to cell 0 (`walkHome`). Then cells 8, 7, …, 3 are filled in turn: tile
  `k` sits on some cell `p` with `1 ≤ p ≤ k` (`tileRange`), and if `p < k` one cell 3-cycle
  `p → k → q → p` with `q ∈ {1, 2}` puts it home without disturbing cells 0 and `k+1 … 8`. Each
  of the 27 cycles needed is a fixed blank loop (at most 22 slides, found by breadth-first search
  outside Agda) whose legality and action are checked by evaluation on naturals (`cycReach`).
* With cells 0 and 3 … 8 fixed, the board is the identity or the transposition `(1 2)`; the
  invariant makes the sign even, so it is the identity (`endgame`).
* Relabelling tiles 7 and 8 keeps the blank and flips the sign, so it swaps the solvable and
  unsolvable boards (`half`); with `board-split` the boards are two copies of the solvable ones.

Stage 16 (`SortSpec.Stage16`): the sign as a determinant, and the alternating group. `sgn`,
`sgn-comp` and `sgn-gen` are Stage 14's. Matrices are `Fin n → Fin n → ℤ` (cubical's `ℤ`).

```agda
enum               : (n : ℕ) → Fin (n !) ≃ Perm n                      -- library Lehmer code, inverted
∑-single           : (m : ℕ) (f : Fin m → ℤ) (k₀ : Fin m) → ((k : Fin m) → ¬ k ≡ k₀ → f k ≡ 𝟘) → ∑ m f ≡ f k₀
∑Perm-single       : (n : ℕ) (f : Perm n → ℤ) (σ₀ : Perm n) → ((τ : Perm n) → ¬ τ ≡ σ₀ → f τ ≡ 𝟘) → ∑Perm n f ≡ f σ₀

P σ i j            = δ (equivFun σ i) j
det M              = ∑Perm n (λ τ → signℤ τ ·ℤ ∏ n (λ i → M i (equivFun τ i)))      -- signℤ τ = signB (sgn τ) ∈ {1, -1}

det-perm           : (σ : Perm n) → det (P σ) ≡ signℤ σ
det-perm-comp      : (σ τ : Perm n) → det (P (compEquiv τ σ)) ≡ det (P σ) ·ℤ det (P τ)
P-mult             : (σ τ : Perm n) → P σ ·ₘ P τ ≡ P (compEquiv σ τ)
det-mult-perm      : (σ τ : Perm n) → det (P σ ·ₘ P τ) ≡ det (P σ) ·ℤ det (P τ)
det-id             : det 𝟙ₘ ≡ 𝟙
P-transpose        : (σ : Perm n) → (P σ) ᵀ ≡ P (invEquiv σ)
det-transpose-perm : (σ : Perm n) → det ((P σ) ᵀ) ≡ det (P σ)

Alt≡ker            : Alt ≡ fiber sgn false                    -- Alt = Σ σ , sgn σ ≡ false
sgn-inv            : (σ : Perm n) → sgn (invEquiv σ) ≡ sgn σ
alt-comp           : sgn σ ≡ false → sgn τ ≡ false → sgn (compEquiv τ σ) ≡ false
alt-inv            : sgn σ ≡ false → sgn (invEquiv σ) ≡ false
alt-normal         : (τ : Perm n) → sgn σ ≡ false → sgn (conj τ σ) ≡ false     -- conj τ σ = τ ∘ σ ∘ τ⁻¹
coset-iff          : (σ τ : Perm n) → (sgn σ ≡ sgn τ) ≃ (sgn (compEquiv τ (invEquiv σ)) ≡ false)
Perm≃Alt⊎Odd       : Perm n ≃ (Alt ⊎ Odd)
Alt≃Odd            : Alt {suc (suc m)} ≃ Odd {suc (suc m)}             -- σ ↦ σ ∘ (0 1)
Perm≃Alt⊎Alt       : Perm (suc (suc m)) ≃ (Alt ⊎ Alt)
sgn-fiber          : (b : Bool) → fiber sgn b ≃ Alt {suc (suc m)}
S/A≃Bool           : (Perm (suc (suc m)) / SameSign) ≃ Bool            -- SameSign σ τ = sgn σ ≡ sgn τ
sgn/-hom           : (σ τ : Perm n) → sgn/ [ compEquiv τ σ ] ≡ sgn/ [ σ ] ⊕ sgn/ [ τ ]

cayley-hom         : (σ τ : Perm n) → cayley (compEquiv τ σ) ≡ compEquiv (cayley τ) (cayley σ)
cayleyFin-hom      : (σ τ : Perm n) → cayleyFin (compEquiv τ σ) ≡ compEquiv (cayleyFin τ) (cayleyFin σ)
cayleyFin-inj      : cayleyFin σ ≡ cayleyFin σ' → σ ≡ σ'                -- Sₙ ↪ S_{n!}
```

* The sum over `Sₙ` is an honest finite sum: `∑ (n !)` over `Fin (n !)`, pushed through the
  equivalence `enum` (the library's `SumFin≃≃`), so every permutation is counted exactly once.
  The only reindexing used is `∑-single` (a sum with one possibly non-zero term) transported
  along `enum` (`∑Perm-single`).
* In `det (P σ)` the `τ`-th product is `Π_i δ (σ i) (τ i)`. If `τ ≢ σ`, a decidable search over
  `Fin n` finds an `i` with `σ i ≢ τ i`, so one factor is 0 (`diagProd-0`); for `τ = σ` every factor
  is 1. So `det (P σ) = signℤ σ`, and multiplicativity is `sgn-comp` through
  `signB (a ⊕ b) ≡ signB a · signB b`.
* `Aₙ` is the fiber of `sgn` over `false`. Closure, inverses and normality follow from
  `sgn-comp` and `sgn-inv`; composing with the adjacent transposition `(0 1)` swaps even and odd
  (`Alt≃Odd`, the same move as Stage 15's `half`). `S/A≃Bool` is the first-isomorphism content
  for `sgn`, stated on the set quotient by "same sign", which `coset-iff` identifies with "same
  left coset of `Aₙ`".

Stage 17 (`SortSpec.Stage17`): a constructive starter on ω-cpos and Kleene's fixed point theorem.
Independent of the earlier stages.

```agda
record PosetOn ℓ' D      -- _⊑_ proposition-valued, reflexive, transitive, antisymmetric; D a set
Chain P = Σ (ℕ → D) (λ c → (n : ℕ) → c n ⊑ c (suc n))
chain-≤        : (c : Chain P) → Σ[ k ∈ ℕ ] k + n ≡ m → fst c n ⊑ fst c m

record ωCPO ℓ ℓ'         -- Carrier, pos, bot, bot-least, ⨆ : Chain pos → Carrier, ⨆-ub, ⨆-least
isContinuous D E f = Σ[ m ∈ isMonotone D E f ] ((c : Chain _) → f (⨆ c) ≡ ⨆ (mapChain D E f m c))
isPropIsContinuous, continuous-from-⊑, id-continuous, const-continuous, ∘-continuous

-- Kleene D, for f monotone (fm) or continuous (fc = (fm , _)):
lfp f fm        = ⨆ (kleeneChain f fm)        -- ⨆ₙ fⁿ(⊥)
lfp-least       : (x : Carrier) → f x ⊑ x → lfp f fm ⊑ x          -- Park induction, monotone f
lfp-post        : lfp f fm ⊑ f (lfp f fm)
lfp-fix         : f (lfp f fm) ≡ lfp f fm                          -- continuous f
lfp-leastFix    : f x ≡ x → lfp f fm ⊑ x
lfp-unique      : f y ≡ y → ((x : Carrier) → f x ⊑ x → y ⊑ x) → y ≡ lfp f fm
scott-induction : (Q : Carrier → Type ℓ'') → Q bot → ((c : Chain pos) → ((n : ℕ) → Q (fst c n)) → Q (⨆ c))
                  → ((x : Carrier) → Q x → Q (f x)) → Q (lfp f fm)

Πωcpo X D       : ωCPO                                   -- pointwise order and sups
Lifting.𝓛-ωcpo  : isSet A → ωCPO (ℓ-suc ℓ) ℓ           -- 𝓛 A = Σ[ P ∈ hProp ℓ ] (⟨ P ⟩ → A)
Lifting.η𝓛-inj  : η𝓛 a ≡ η𝓛 b → a ≡ b
sierpBool-WLPO  : (lub operation on chains in Bool with false ≤ true)
                  → (c : ℕ → Bool) → monotone c → ((n : ℕ) → c n ≡ false) ⊎ ¬ ((n : ℕ) → c n ≡ false)
```

* Constructivity is the point. An ω-cpo carries its chain-sup `⨆` as an operation (structure), not
  as a proof that a least upper bound merely exists. No excluded middle, choice or impredicativity is
  used, and chains are indexed by ℕ, so everything stays at the levels of the carrier and its order.
* `lfp-least` and `lfp-post` need only monotonicity; `lfp-fix` uses continuity, as in Kleene's theorem.
* In `𝓛 A` an element is a proposition (where it is defined) with a value there. The sup of a chain
  is defined on `∥ Σ ℕ Pₙ ∥₁` and its value is glued with `rec→Set`, which is legitimate because
  the defined stages of a chain agree; antisymmetry is univalence for propositions (`ua→`).
* `sierpBool-WLPO` shows why `𝓛` is needed: a sup operation on the two-point order on `Bool`
  would decide whether any monotone binary sequence is constantly false (WLPO). `𝓛 Unit` (propositions
  under implication) is the constructive Sierpiński domain.

Stage 18 (`SortSpec.Stage18`): the determinant for all matrices, and `Sₙ / Aₙ ≅ ℤ/2` as groups.
Built on Stage 16 (`∑Perm`, `det`, `Alt`) and Stage 14 (`sgn`, the transpositions `trE`).

```agda
⨀-perm        : (N : ℕ) (π : Fin N ≃ Fin N) (f : Fin N → M) → ⨀ N (λ x → f (equivFun π x)) ≡ ⨀ N f   -- any comm. monoid
∑-perm, ∏-perm : the same for ∑ and ∏ over ℤ;   ∑-fubini, ∑-· (Fin (a · b) via pairE), ∏-hom
Fin-inj'      : Fin a ≃ Fin b → a ≡ b
∑Perm-perm    : (φ : Perm n ≃ Perm n) (f : Perm n → ℤ) → ∑Perm n (λ σ → f (equivFun φ σ)) ≡ ∑Perm n f
∑Perm-rec     : ∑Perm (suc n) G ≡ ∑ (suc n) (λ k → ∑Perm n (λ h → G (Θ (k , h))))     -- ΘE : Fin (suc n) × Perm n ≃ Perm (suc n)

det-transpose  : (A : Mat n) → det (A ᵀ) ≡ det A
det-rows-perm  : (B : Mat n) (ρ : Perm n) → det (rowSel B (equivFun ρ)) ≡ signℤ ρ ·ℤ det B
det-equal-rows : (B : Mat n) (g : Fin n → Fin n) (i j : Fin n) → ¬ i ≡ j → g i ≡ g j → det (rowSel B g) ≡ 𝟘
prod-sum       : ∏ n (λ i → ∑ m (h i)) ≡ SumFun n m (λ g → ∏ n (λ i → h i (g i)))     -- sum over all g : Fin n → Fin m
SumFun-inj     : (F vanishes on non-injective g) → SumFun n n F ≡ ∑Perm n (λ σ → F (equivFun σ))
det-mult       : (A B : Mat n) → det (A ·ₘ B) ≡ det A ·ℤ det B

sgnHom         : GroupHom (SymGroup (suc (suc m))) BoolGroup           -- σ ↦ not (sgn σ); BoolGroup's unit is true
ker≃Alt        : (σ : Perm (suc (suc m))) → (not (sgn σ) ≡ true) ≃ (sgn σ ≡ false)
S/A≅ℤ/2        : GroupIso (SymGroup (suc (suc m)) / kerNormalSubgroup sgnHom) BoolGroup
S/A≅ℤ/2-[σ]    : Iso.fun (fst S/A≅ℤ/2) [ σ ] ≡ not (sgn σ)               -- by refl
Alt≃Fin        : Alt {suc (suc m)} ≃ Fin altCount
card-Alt       : altCount + altCount ≡ (suc (suc m)) !                      -- |Aₙ| = n!/2
```

* `⨀-perm` is proved once for any commutative monoid: move `π 0` to the front with the
  transposition `swap0` (defined by structural recursion, so the exchange lemma is by computation),
  restrict the remaining 0-fixing permutation to `Fin N` (`restrictE`), and induct.
* `det-transpose`: reindex each product by `τ`, then the sum by `σ ↦ σ⁻¹`, using `sgn-inv`.
* `det-mult` is the textbook Leibniz proof with no Cauchy–Binet: expand `Π_i Σ_k A i k B k (σ i)` into a
  sum over all functions `g` (`prod-sum`), swap the sums (`SumFun-∑`), get `Σ_g (Π_i A i (g i)) · det (rows g of B)`.
  Non-injective `g` give two equal rows, so 0 (`det-equal-rows`: pair `σ` with `σ ∘ (i j)`, so `S ≡ -S`).
  The rest is a sum over `Sₙ` (`SumFun-inj`, through `∑Perm-rec`), and `det-rows-perm` finishes it.
* `S/A≅ℤ/2` uses the library's quotient group by the kernel of `sgnHom`. That kernel is `Aₙ`
  (`ker≃Alt`, with the Stage 16 `Alt`); the carrier map is `[ σ ] ↦ not (sgn σ)`.

## Not proved here

* The geometric side of the Grassmannian or flag link: Stage 6 identifies the bin fibre with
  the coset set `S_n / ∏ S_{n_i}` (`binsFiber≃cosets`, `Grass2.grassmannian`). Nothing here
  mentions Gr(a, n), Schubert cells or flag varieties themselves.
* Any positroid or amplituhedron cell readout.
* A numeric count `9! / 2` of the solvable boards: Stage 15 gives `Board ≃ Solv ⊎ Solv`, but
  `Board` is not identified with a finite set of size `9!` here.
* Shortest solutions or a bound on the number of moves for the 8-puzzle.
* Other board sizes such as the 15-puzzle (only the 3×3 board is formalised).
* Multilinearity in a row and row operations for general matrices, Laplace expansion, and that the
  Leibniz `det` is the unique alternating multilinear normalised form (Stage 18 proves
  `det (Aᵀ)`, `det (A ·ₘ B)`, the alternating property and the row-permutation rule, but not
  multilinearity as a separate statement).
* Determinants over a general commutative ring (only ℤ here).
* Domain theory beyond Stage 17: directed (rather than ω-chain) sups, dcpos, algebraic or continuous
  domains, function-space cpos of continuous maps, the partiality monad or guarded recursion, and
  any concrete lfp computation.
* Closed evaluation of `sgn` by `refl`: `inv` is opaque, so concrete signs go through the lemmas.
