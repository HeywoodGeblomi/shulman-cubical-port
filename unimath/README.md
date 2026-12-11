# Shulman §4 and Thm 6.2 / 7.1 in agda-unimath style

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

## Thm 6.2 and Thm 7.1 (`upstream/agda-unimath-sec6.patch`)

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
  `uli`, Thm 6.2 and Thm 7.1; Cor 6.4/6.5 and the rest of §7 are marked as
  remaining.
* `foundation.lagda.md`: index entry for the new module.

### New module `foundation.splittings-of-quasicoherently-idempotent-maps`

```agda
quasicoherently-idempotent-map-retracts :            -- uli (Lemma 3.6)
  retracts l2 A → quasicoherently-idempotent-map A
retracts-quasicoherently-idempotent-map :            -- split (Thm 5.3)
  quasicoherently-idempotent-map A → retracts l A

-- Thm 6.2, for A : UU l
eq-splitting-retracts :
  (R : retracts l A) →
  retracts-quasicoherently-idempotent-map (quasicoherently-idempotent-map-retracts R) ＝ R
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

A consequence: the identification `split (uli R) ＝ R` built here is not
claimed to lie over the identity of `X → X`. That compatibility is what Cor 6.4
and 6.5 (fiberwise versions) need, and they are not formalized.

## Relation to UniMath/agda-unimath#1103

Issue #1103's overarching goal is the *positive* results of the paper, and it
says explicitly that it "does not aim to have [the negative results]
formalized". §4 is a negative result. The literature page nevertheless has
`-- TODO` blocks for Example 4.1, Lemma 4.3 and Theorem 4.6, which this fills.
The one open checkbox of #1103, "split idempotents are a retract of
quasiidempotents" (§6, Thm 6.2), is done in `upstream/agda-unimath-sec6.patch`
(see above).
