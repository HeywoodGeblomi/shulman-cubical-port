# Shulman §4 in agda-unimath style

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
3. It applies `upstream/agda-unimath-sec4.patch` to a copy of the pinned
   agda-unimath, checks that the patched files equal `src/`, and typechecks the
   patched literature page and the `foundation` and `set-theory` index modules.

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

## Relation to UniMath/agda-unimath#1103

Issue #1103's overarching goal is the *positive* results of the paper, and it
says explicitly that it "does not aim to have [the negative results]
formalized". §4 is a negative result. The literature page nevertheless has
`-- TODO` blocks for Example 4.1, Lemma 4.3 and Theorem 4.6, which this fills.
The one open checkbox of #1103, "split idempotents are a retract of
quasiidempotents" (§6, Thm 6.2), is not done here.
