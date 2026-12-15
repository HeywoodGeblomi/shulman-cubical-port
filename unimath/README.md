# Shulman §4, Thm 6.2 / 7.1 and Cor 6.4 / 6.5 in agda-unimath style

This directory formalizes §4 of M. Shulman, *Idempotents in intensional type
theory* (LMCS 12(3:9), 2016, arXiv:1507.03634) in the style of
[agda-unimath](https://github.com/UniMath/agda-unimath). It is meant to fill
the `-- TODO` blocks of agda-unimath's literature page
`literature.idempotents-in-intensional-type-theory`.

It is separate from the Cubical Agda port in `../src`.

## Pins

| | |
|---|---|
| Agda | 2.8.0 (official prebuilt Linux binary, sha256 `824081b8…2632faf`, the version agda-unimath CI uses) |
| agda-unimath | `6ccc9c784201eb7c07f0cdc4eb646d20c5d36817` (master, 2026-12-01) |
| Flags | agda-unimath's own: `--without-K --exact-split --no-import-sorts --auto-inline --no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality --no-postfix-projections` |

## Build

```sh
AGDA_BIN=/path/to/agda-2.8.0 ./build.sh          # clones the pinned agda-unimath
AGDA_UNIMATH=/path/to/checkout ./build.sh         # or reuse a checkout at the pin
```

`build.sh` does three things.

1. It scans `src/` for `postulate`, termination or positivity pragmas,
   `--type-in-type`, holes and `TODO`s.
2. It typechecks `src/shulman-section-4.lagda.md` (which imports everything)
   against the pinned agda-unimath.
3. It applies `upstream/agda-unimath-sec4.patch` and then
   `upstream/agda-unimath-sec6.patch` to a copy of the pinned agda-unimath,
   checks that the §4 files equal `src/`, scans the added lines for forbidden
   constructs, and typechecks the edited `foundation.sequential-limits` and
   `foundation.split-idempotent-maps`, the new
   `foundation.splittings-of-quasicoherently-idempotent-maps`, the literature
   page and the `foundation` and `set-theory` index modules.

## What is proved

| Paper | Agda name | File |
|---|---|---|
| Lemma 4.3: `C ≃ C + C` | `equiv-coproduct-decomposition-cantor-space` (and `equiv-fold-cantor-space : C + C ≃ C`) | `src/set-theory/coproduct-decomposition-cantor-space.lagda.md` |
| Example 4.1: `I x ≐ p` is an idempotence witness for `const x₀` with no quasicoherence when `p ≠ refl` | `is-not-quasicoherent-is-idempotent-const-loop`; instance at `(UU lzero, bool, ua neg)`: `is-not-quasicoherent-is-idempotent-const-bool-loop-neg-bool`; the remark that `I' ≐ refl` works: `is-quasicoherently-idempotent-const` | `src/foundation/incoherent-idempotence-witnesses.lagda.md` |
| Construction before Thm 4.6: `f Z ≐ Z + C` on `BAut C`, idempotent via (4.1) | `endo-coproduct-component-UU`, `is-idempotent-endo-coproduct-component-UU` | `src/foundation/idempotent-maps-that-do-not-split.lagda.md` |
| Naturality square (4.2) | `naturality-map-is-idempotent-endo-coproduct-component-UU` | same |
| Thm 4.6, and the end-of-proof remark (not even quasi-idempotent) | `is-not-quasicoherently-idempotent-endo-coproduct-component-UU`, `is-not-split-idempotent-endo-coproduct-component-UU` (general `C`); `…-cantor-space` versions | same |
| Cor 4.7, internal form | `not-all-idempotent-maps-are-quasicoherently-idempotent l`, `not-all-idempotent-maps-split l l2` | same |

### Exact statements

```agda
equiv-coproduct-decomposition-cantor-space :
  cantor-space ≃ (cantor-space + cantor-space)

is-not-quasicoherent-is-idempotent-const-loop :          -- {X : UU l} (x₀ : X) (p : x₀ ＝ x₀)
  p ≠ refl →
  ¬ (quasicoherence-is-idempotent (const X x₀) (is-idempotent-const-loop x₀ p))

-- for any C : UU l and e : (C + C) ≃ C
is-idempotent-endo-coproduct-component-UU :
  is-idempotent (endo-coproduct-component-UU C e)
is-not-quasicoherently-idempotent-endo-coproduct-component-UU :
  C → ¬ (is-quasicoherently-idempotent (endo-coproduct-component-UU C e))
is-not-split-idempotent-endo-coproduct-component-UU :
  {l2 : Level} → C → ¬ (is-split-idempotent l2 (endo-coproduct-component-UU C e))

is-not-split-idempotent-endo-coproduct-component-UU-cantor-space :
  {l : Level} → ¬ (is-split-idempotent l endo-coproduct-component-UU-cantor-space)

not-all-idempotent-maps-split :                           -- (l : Level)
  (l2 : Level) →
  ¬ ((X : UU (lsuc l)) (f : X → X) → is-idempotent f → is-split-idempotent l2 f)
```

## Deviations and assumptions

* **Generalization, not weakening.** Thm 4.6 is proved for any type `C` with
  an equivalence `C + C ≃ C` and a point of `C`; the Cantor space is the
  instance. The paper's proof uses only these two facts about `C`.
* **Axioms.** No file here contains a postulate. As everywhere in
  agda-unimath, function extensionality, univalence and propositional
  truncations are the library's postulates (`foundation.function-extensionality`,
  `foundation.univalence`, `foundation.truncations`). This matches the paper's
  Assumption 4.4 (univalence + propositional truncation).
* **The proof avoids colimits and group deloopings**, as the paper does. The
  naturality square (4.2) is proved by path induction on an arbitrary
  identification in `BAut C`, and `ap f` on identifications is computed, also by
  path induction, to be `ε ↦ ε + id`.
* **Cor 4.7** is a metatheorem (unprovability in MLTT). Only its internal
  content is stated: for every universe level, not every idempotent map on a
  type in `UU (lsuc l)` is quasicoherently idempotent or split. The Cantor
  space is raised to level `l` for this.
* Paper convention for Lemma 4.3: `inl ↦` head `0`. Here `0` is `false`.

## Thm 6.2, Thm 7.1 and Cor 6.4 / 6.5 (`upstream/agda-unimath-sec6.patch`)

These need small additions to existing library files, so they live only in the
upstream-shaped patch (applied on top of the §4 patch), not in `src/`.

### Changes to existing files (additions only)

* `foundation/sequential-limits`: new section with
  `compute-ap-sequence-eq-standard-sequential-limit` (by path induction) and
  `compute-ap-sequence-eq-Eq-standard-sequential-limit`: the `n`-th component
  of `eq-Eq-standard-sequential-limit s t E` is `pr1 E n`.
* `foundation/split-idempotent-maps`:
  * inside the existing `abstract` block of
    `compute-retraction-splitting-type-is-quasicoherently-idempotent`:
    `compute-ap-inclusion-compute-retraction-splitting-type-is-quasicoherently-idempotent`;
  * right after `is-retraction-map-retraction-splitting-type-is-quasicoherently-idempotent`:
    `compute-ap-inclusion-is-retraction-map-retraction-splitting-type-is-quasicoherently-idempotent`,
    i.e. `ap i' (H' x) ＝ ap f (α 0) ∙ (I (a 1) ∙ inv (α 0))` for `x = (a , α)`.
  * No existing definition, statement or `abstract` boundary is changed.
* `literature/idempotents-in-intensional-type-theory`: entries for `split`,
  `uli`, Thm 6.2, Cor 6.4, Cor 6.5 (with the caveat below) and Thm 7.1; the
  rest of §7 is marked as remaining.
* `foundation.lagda.md`: index entry for the new module.

### New module `foundation.splittings-of-quasicoherently-idempotent-maps`

```agda
quasicoherently-idempotent-map-retracts :            -- uli (Lemma 3.6)
  retracts l2 A → quasicoherently-idempotent-map A
retracts-quasicoherently-idempotent-map :            -- split (Thm 5.3)
  quasicoherently-idempotent-map A → retracts l A

-- Thm 6.2, for A : UU l. The proof works for any coherence J of
-- I ≐ i ·l H ·r r; Thm 6.2 is the instance J ≐ the coherence chosen by uli.
eq-splitting-retracts :
  (R : retracts l A)
  (J : quasicoherence-is-idempotent (i ∘ r) (is-idempotent-retracts R)) →
  splitting-is-quasicoherently-idempotent (is-idempotent-retracts R , J) ＝ R
is-retraction-retracts-quasicoherently-idempotent-map :
  is-retraction quasicoherently-idempotent-map-retracts
    retracts-quasicoherently-idempotent-map
retract-quasicoherently-idempotent-map-retracts :
  retracts l A retract-of quasicoherently-idempotent-map A
retract-quasicoherently-idempotent-map-split-idempotent-map :
  split-idempotent-map l A retract-of quasicoherently-idempotent-map A

-- Thm 7.1, for H : is-quasicoherently-idempotent f
compute-is-idempotent-is-split-idempotent-is-quasicoherently-idempotent :
  is-idempotent-is-split-idempotent
    (is-split-idempotent-is-quasicoherently-idempotent H) ~
  is-idempotent-is-quasicoherently-idempotent H

-- Cor 6.4, for A : UU l and any f : A → A (uli_f and split_f are the library's
-- is-quasicoherently-idempotent-is-split-idempotent and
-- is-split-idempotent-is-quasicoherently-idempotent)
is-retraction-is-split-idempotent-is-quasicoherently-idempotent :
  is-retraction
    (is-quasicoherently-idempotent-is-split-idempotent {l2 = l} {f = f})
    is-split-idempotent-is-quasicoherently-idempotent
retract-is-quasicoherently-idempotent-is-split-idempotent :
  is-split-idempotent l f retract-of is-quasicoherently-idempotent f

-- Cor 6.5, for I : is-idempotent f, where
--   split-idempotence-over-is-idempotent l I ≐
--     Σ (S : is-split-idempotent l f), is-idempotent-is-split-idempotent S ~ I
retract-quasicoherence-is-idempotent-split-idempotence-over-is-idempotent :
  split-idempotence-over-is-idempotent l I retract-of
  quasicoherence-is-idempotent f I

-- the general lemma behind Cor 6.5 (any s, r, p : r ∘ s ~ id, v, τ : v ∘ s ∘ r ~ v)
retract-fiber-retraction-over-map :
  (z : Z) → fiber (v ∘ s) z retract-of fiber v z

-- the core of Cor 6.4: for R ≐ (B , i , r , H) and any coherence J,
-- splitting (i ∘ r , i ·l H ·r r , J) gives back (B , i , r , H , refl-htpy)
eq-is-split-idempotent-splitting-retracts :
  (R : retracts l A) (J : …) →
  is-split-idempotent-is-quasicoherently-idempotent (is-idempotent-retracts R , J) ＝
  is-split-idempotent-retracts R
```

Thm 7.1 is a statement about the underlying idempotence witness only: it says
that splitting `(f , I , J)` by Thm 5.3 and then reading off the induced
idempotence witness via Lemma 3.3 gives back `I` (pointwise). It says nothing
about the higher coherence `J`.

Plus a general helper, `equiv-is-coherently-invertible-is-invertible` and
`compute-is-retraction-map-inv-equiv-is-coherently-invertible-is-invertible`:
for an invertible map `(f , g , G , H)`, the equivalence obtained via
`is-coherently-invertible-is-invertible` has retracting homotopy `H`.

### Deviation in the proof of Thm 6.2 (statement unchanged)

The paper fixes the equivalence data `(g , h , η , ε)` from Lemma 3.4 and then
checks the coherence (4) of Lemma 6.3 by the naturality calculation
(6.1)/(6.2). The formalization takes `g ≐ r' ∘ i`, `h ≐ r ∘ i'`,
`η ≐ H' ·r (r' ∘ i') ∙h H'`, `Q ≐ (i ·l H)⁻¹`, `P ≐ (H ·r r)⁻¹`, and *defines*
`ε` so that (4) holds by construction. It then makes the equivalence coherently
invertible keeping `ε` fixed (agda-unimath's Vogt's lemma adjusts `η`), so the
retracting homotopy that `extensionality-retracts` sees is exactly `ε`. So the
calculation (6.1)/(6.2), and the new computation lemmas, are not needed for
Thm 6.2. They are used for Thm 7.1.

### Cor 6.4: the (6.1)/(6.2) naturality calculation

Cor 6.4 says that for each `f : X → X`, `Split(X, f)` is a retract of
`QIdem(X, f)`, i.e. that `split ∘ uli ＝ id` holds fiberwise over `X → X`. In
agda-unimath, `is-split-idempotent l f` is `Σ B, Σ (i , r , H), i ∘ r ~ f`, and
the splitting `split_f (f , I , J)` has `i' ∘ r' ≐ f` with homotopy
`refl-htpy`. So the fiberwise statement needs one more coherence than Thm 6.2:
for the equivalence data above, the homotopy `K : i ∘ r ~ f` must match the
composite of `Q`, `P` and the *section* homotopy `η` of the equivalence
(`coherence-equiv-is-split-idempotent`). The free choice of `ε` doesn't help
here: `η` is now pinned down by Vogt's lemma, and agda-unimath keeps it
`abstract`.

The proof (`compute-ap-inclusion-is-section-equiv-splitting-retracts`) is the
naturality calculation:

1. Apply naturality of `i' ·l η` along `H' (r' x) : g (r x) ＝ r' x`, and the
   half-adjoint coherence `η (g b) ＝ ap g (ε b)`. This is the only property of
   the abstract `η` that is used.
2. `ap i' (H' (r' x)) ＝ I x` is the computation from Thm 7.1 (it uses `J`).
3. `ε b` is unfolded, using step 2 again at `i b`, into a term built only from
   `φ ≐ r ∘ i` and `H : φ ~ id`.
4. What is left is `ap i` of an identity among paths built from `φ` and
   `H : φ ~ id` (`compute-coherence-htpy-id-splitting-retracts`). This holds
   for every such pair, by homotopy induction on `H` (after reversing it).

This proves the fiberwise statement for `(i ∘ r , i ·l H ·r r , J)` with any
`J`. Two homotopy inductions then extend it to every witness. The first is on
an idempotence witness homotopic to `i ·l H ·r r`, quantifying over its
coherence. The second is on `K : i ∘ r ~ f`. The library's `uli_f` keeps its
coherence `abstract`, which is why the core lemma is stated for an arbitrary
`J`. The Thm 6.2 module is now parameterized by `J` too. Thm 6.2 itself
(`is-retraction-retracts-quasicoherently-idempotent-map`,
`retract-quasicoherently-idempotent-map-retracts`) is unchanged and still
uses the free-`ε` proof.

**Deviation from the paper.** Shulman obtains Cor 6.4 and 6.5 by observing
that the Thm 6.2 identification lies over `refl`. Here Cor 6.4 is proved
directly as a fiberwise identification. It uses agda-unimath's characterization
of equality of split-idempotence witnesses, `equiv-is-split-idempotent`, with
the Thm 6.2 data plus the coherence above. The paper's Split(X, f) is a fiber
over `f`, while `is-split-idempotent l f` uses a homotopy `i ∘ r ~ f`. These
are equivalent by function extensionality, but the formal statement uses the
homotopy version. Cor 6.4 is proved for splitting types in the same universe as
`X`, as in Thm 6.2.

### Cor 6.5, and what it does not say

Cor 6.5 says that for each `(f, I)`, `Split(X, f, I)` is a retract of
`QIdem(X, f, I)`. Here `Split(X, f, I)` is
`split-idempotence-over-is-idempotent l I`, i.e. pairs of a witness `S` that
`f` is split idempotent and a homotopy `I_S ~ I` (`I_S` from Lemma 3.3), and
`QIdem(X, f, I)` is `quasicoherence-is-idempotent f I`.

**Route (deviation from the paper).** The paper gets Cor 6.5 by observing that
the Thm 6.2 identification also lies over `I`. That would mean showing that
`ap (λ S → I_S x)` of the Cor 6.4 identification (built by
`eq-equiv-is-split-idempotent`) equals the Thm 7.1 homotopy, a 3-dimensional
coherence. That is **not** proved here. Instead Cor 6.5 is derived from Cor 6.4
and Thm 7.1 by a general lemma, `retract-fiber-retraction-over-map`: if
`p : r ∘ s ~ id` and `τ : v ∘ s ∘ r ~ v`, then for every `z` the fiber of
`v ∘ s` over `z` is a retract of the fiber of `v` over `z`, with no
compatibility between `p` and `τ` required. The retraction uses `τ y` corrected
by the loop `inv (τ (s (r y))) ∙ ap (v ∘ s) (p (r y))`; the proof uses only
naturality of `τ` and `coh-htpy-id p`. It is applied with `s ≐ uli_f`,
`r ≐ split_f`, `p ≐` Cor 6.4, `v` the projection to the idempotence witness and
`τ ≐ eq-htpy` of Thm 7.1, then transported along `equiv-fiber-pr1` and
`equiv-funext`.

**Consequence for the maps.** The inclusion is `uli` restricted to the fibers
(it transports the coherence `J_S` along `I_S ~ I`). The retraction sends `J`
to the splitting of `(f, I, J)`, so its first component is `split`, but its
homotopy `I_{split(f,I,J)} ~ I` is the Thm 7.1 homotopy *corrected by the loop
above*, not the Thm 7.1 homotopy itself. Whether that loop is trivial (equivalently,
whether the Cor 6.4 identification lies over the Thm 7.1 homotopy) is open
here; a general formula for `ap (λ S → I_S x)` on `eq-equiv-is-split-idempotent`
was not developed. The statement of Cor 6.5 (existence of a retraction) does
not depend on it.

## Relation to UniMath/agda-unimath#1103

Issue #1103's overarching goal is the *positive* results of the paper, and it
says explicitly that it "does not aim to have [the negative results]
formalized". §4 is a negative result. The literature page nevertheless has
`-- TODO` blocks for Example 4.1, Lemma 4.3 and Theorem 4.6, which this fills.
The one open checkbox of #1103, "split idempotents are a retract of
quasiidempotents" (§6, Thm 6.2), is done in `upstream/agda-unimath-sec6.patch`
(see above).
