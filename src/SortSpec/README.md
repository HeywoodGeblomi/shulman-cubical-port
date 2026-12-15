# SortSpec: a symmetry-invariant sort specification on BAut (Fin n)

Cubical Agda development, checked with `--safe`, with no holes, postulates or
`TERMINATING` pragmas.

| File | Content |
|---|---|
| `BAut.agda` | Vendored copy of `Cubical/Homotopy/BAut.agda` from agda/cubical PR #1346 (branch `add-baut`, commit `9d1e78c`). Module renamed to `SortSpec.BAut`; otherwise unchanged. MIT, copyright (c) 2018 github.com/agda/cubical contributors. |
| `Stage1.agda` | Totally ordered n-element types are contractible; constructive `sort`. |
| `Stage2.agda` | Bins equivalence for k bins of fixed sizes. |
| `All.agda` | Imports Stage1 and Stage2. |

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

## Not proved here

* The version that sums over all compositions of `n` (all `ns` at once). That would need
  fiber-cardinality extraction using `Discrete (Fin k)`.
* The correspondence with Grassmannians or partial flag varieties through the coset
  `S_n / ∏ S_{n_i}` (for two bins, `S_n / (S_a × S_b)`). This is a stated external link
  only. `binsEquiv₂` is an equivalence of classifying spaces; the coset set appears only
  in a fiber over `baseBAut` once an input framing `Z ≃ Fin n` is fixed. No Agda statement
  here mentions it.
* Any positroid or amplituhedron cell readout.
* Stability and minimal-length coset representatives.
