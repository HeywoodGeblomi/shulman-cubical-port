# shulman-cubical-port — Shulman's idempotents, three results in Cubical Agda

[![CI](https://github.com/HeywoodGeblomi/shulman-cubical-port/actions/workflows/ci.yml/badge.svg)](https://github.com/HeywoodGeblomi/shulman-cubical-port/actions/workflows/ci.yml)

Source: M. Shulman, *Idempotents in intensional type theory*, LMCS 12(3:9) 2016,
arXiv:1507.03634. Code was copied from the earlier local port in /workspace/shulman-agda, with
attribution in each file header. This folder is self-contained and depends only on cubical-0.9.
This repository is public: https://github.com/HeywoodGeblomi/shulman-cubical-port

## Status
| Target | Paper | Where | Status |
|---|---|---|---|
| (1) every pre-idempotent on an hSet splits | Thm 3.7 | `Port/SetLevel.agda:53` `Theorem3-7`; `Port/Targets.agda:16` `target1` | **clean** |
| (2) every quasi-idempotent (f, I, J with J x : ap_f (I x) = I (f x), Def 3.5) splits | Thm 5.3 (+ Lemma 5.2) | `Port/Sequential.agda:139` `quasiIdempotent→splits`; `target2` | **clean** |
| (3) f(Z)=Z+C on BAut(C) is a pre-idempotent that does not split; it is not quasi-idempotent for ANY I | Thm 4.6 (+ end-of-proof remark) | `Port/NonSplitting.agda:132,137` `f-not-quasiIdempotent`, `Theorem4-6`; `target3` | **clean** |

**Nothing is stuck.** No file contains a hole, and no file was excluded from the --safe build.

### Precise content of (3)
* **C** is the Cantor space `ℕ → Bool` (Def 4.2). Lemma 4.3, `C ≃ C + C`, is in `Port/Cantor.agda`.
* **X** is `BAut C = Σ (Z : Type) ∥ Z ≡ C ∥₁` (Def 4.5). It uses the propositional-truncation HIT
  `∥_∥₁` from `Cubical.HITs.PropositionalTruncation`.
* **f Z = Z ⊎ C.** Its mere witness is `PT.map (λ p → cong (_⊎ C) p ∙ ua fold)`.
* **I₄₁** is (4.1): `(Z+C)+C ≃ Z+(C+C) ≃ Z+C`, via `ua`. This makes f a **pre-idempotent**.
* **Hypotheses (Assumption 4.4).** Univalence and propositional truncation are used.
  * Univalence is a theorem in Cubical Agda (`ua`, `uaβ`, `univalence`), not an axiom.
  * Truncation is a HIT.
  * Function extensionality is built in.
  * Nothing is postulated.
* **What is proved.** `f-not-quasiIdempotent` shows that no `I` and `J` exist for f.
  * So, by Lemma 3.6 (`split→quasiIdem`), f has no splitting at any universe level: `Theorem4-6 ℓ'`.
  * The paper's own witness I₄₁ is therefore incoherent: `I₄₁-incoherent`.
  * This agrees with (2), which says coherent idempotents always split.
* **Basepoint and delooping step.** The proof follows the paper.
  1. Naturality square (4.3) of an arbitrary `I` along the flip loop of `f base = C+C`, written
     `natSq i j = fst (I (flipLoop i) j)`.
  2. Elements fixed by `flip + id` lie in the last summand.
  3. `J` at the basepoint `(C , ∣refl∣)` contradicts this.
  * The basepoint is just `(C , ∣ refl ∣₁)`. Loops are built with `BAut≡`; the truncation component is
    filled by `isProp→PathP`.
  * The paper's classifying-space facts are proved separately in `Port/BAut.agda`, though (3) does not
    need them:
    * paths in BAut Y ≃ equivalences (`BAutPath≃Equiv`);
    * Ω(BAut Y, base) ≃ Aut Y (`ΩBAut≃Aut`);
    * `loop-acts`;
    * connectedness (`BAut-connected`).
  * No delooping of a group (no "automorphism of Aut(C) induces a map of BAut(C)") is used. The paper
    avoids that too, by defining f directly on types.
  * As a result, the step that blocked four-turns does not come up here.
* **Cor 4.7** (independence for MLTT) is a metatheorem and is not stated internally. The internal
  refutation is `not-all-preIdempotents-split`.

## Modules (src/)
| File | Content |
|---|---|
| Port/Definitions.agda | Def 3.1/3.2/3.5; Lemma 3.3 (split ⇒ pre-idem); Lemma 3.4 (uniqueness of splitting type); Lemma 3.6 (split ⇒ quasi-idem) |
| Port/Sequential.agda | Lemma 5.2, Thm 5.3: splitting through `Σ (a : ℕ → X) Π n. f (a (n+1)) = a n`; uses the paper's nudge and induction, with cubical squares |
| Port/SetLevel.agda | Thm 3.7 via `Σ x. f x = x`, with K = refl; J is automatic on sets; Fix ≅ sequential limit |
| Port/Cantor.agda | Def 4.2, Lemma 4.3 |
| Port/BAut.agda | Def 4.5; basepoint; BAut≡; paths ≃ equivalences; ΩBAut ≃ Aut; connected |
| Port/NonSplitting.agda | f, I₄₁, Thm 4.6 (strong form), I₄₁-incoherent |
| Port/Targets.agda | The three targets with explicit types |
| Port/Tests.agda | Positive tests: Thm 3.7 on Bool×Bool; Thm 5.3 on const-base over BAut C (a non-set); f acts on loops as h+id (refl); the flip loop is not refl |
| Everything.agda | Imports all clean modules |
| NegControls/N1–N5 | Files that must be rejected (not imported by Everything) |

## Safety
* Every `.agda` file begins with `{-# OPTIONS --cubical --safe --guardedness #-}`.
  * `--guardedness` is needed because cubical-0.9 is compiled with it. Without it Agda reports
    `[InfectiveImport] Importing module Cubical.Foundations.Prelude using the --guardedness flag from a
    module which does not`.
  * The flag is compatible with --safe.
* No `postulate`, holes, or `TERMINATING`/`NON_TERMINATING` pragmas appear in the clean modules. These
  occur only in the negative controls N2, N4 and N5, on purpose.

## Negative controls (`./run-negcontrols.sh`; all must be rejected)
| File | Bad term | Expected error |
|---|---|---|
| N1WrongSplitting | Thm 3.7 applied to `not` with I = refl | UnequalTerms |
| N2Postulate | `postulate cheat : Splitting ℓ-zero f` | SafeFlagPostulate |
| N3FalseCoherence | J := refl for the paper's I₄₁ | UnequalTerms |
| N4Hole | `{! !}` as a splitting of f | UnsolvedInteractionMetas |
| N5Terminating | `{-# TERMINATING #-} loop : ⊥` | SafeFlagTerminating |

## Tools and build
* **Agda 2.8.0.2** (prebuilt static binary) and **agda/cubical v0.9**. Both were copied from
  /var/tmp/shulman-agda/tools into **/var/tmp/shulman-cubical-port-build/tools**, together with
  cubical's prebuilt `_build`.
  * Because of the copy, nothing in shulman-agda's shared tools is read for writing or rebuilt.
* The library registry is `AGDA_DIR=/var/tmp/shulman-cubical-port-build/agda-dir` (file `libraries`).
* Project build output goes to `./_build`, which is a symlink to
  `/var/tmp/shulman-cubical-port-build/project-_build`. `./tools` is a symlink to the tools dir.
* `./build_all.sh` typechecks `src/Everything.agda` and exits nonzero on failure.
* `./run-negcontrols.sh` exits nonzero if any control is accepted.
* `sha256sum -c SHA256SUMS` verifies all source, script and doc files. Build output is not covered.

## See also
* [SETUP.md](SETUP.md): toolchain, build and negative-control commands, credits.
* [RELATED.md](RELATED.md): existing formalizations and how our modules correspond.
* [LICENSE](LICENSE): MIT.
* [CITATION.cff](CITATION.cff): how to cite this port and the paper.
