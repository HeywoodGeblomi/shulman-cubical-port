# Related formalizations

This port formalizes results from M. Shulman, *Idempotents in intensional
type theory*, LMCS 12(3:9) 2016, [arXiv:1507.03634](https://arxiv.org/abs/1507.03634).
The same results, or closely related material, already exist in several
libraries. This page lists them and says how our modules correspond.
Every link below was checked on 2026-12-10 and returned HTTP 200.

## Shulman's Coq development (HoTT/Coq-HoTT library)

The paper says its results were verified in Coq with the HoTT library, and
tags the library version `idempotents-paper`.

* [HoTT.Idempotents (coqdoc)](https://hott.github.io/Coq-HoTT/coqdoc-html/HoTT.Idempotents.html),
  source [theories/Idempotents.v](https://github.com/HoTT/Coq-HoTT/blob/master/theories/Idempotents.v).
  This covers sections 3, 5 to 7 and 9.
  * `RetractOf` / `Splitting` correspond to our `Retract` / `Splitting` in `Port/Definitions.agda`.
  * `split_preidem_set` (Thm 3.7) corresponds to our `Theorem3-7` in `Port/SetLevel.agda`.
  * `split_idem_split'` (Thm 5.3) corresponds to our `quasiIdempotent→splits` in `Port/Sequential.agda`.
  * `isqidem_split` (Lemma 3.6) corresponds to our `split→quasiIdem`.
* [theories/Spaces/BAut/Cantor.v](https://github.com/HoTT/Coq-HoTT/blob/master/theories/Spaces/BAut/Cantor.v)
  covers section 4.
  * `baut_cantor_idem` corresponds to our `f`.
  * `preidem_baut_cantor_idem` corresponds to our `I₄₁`.
  * `not_qidem_baut_cantor_idem` corresponds to our `f-not-quasiIdempotent`, which gives
    `Theorem4-6` in `Port/NonSplitting.agda`.
* [theories/Universes/BAut.v](https://github.com/HoTT/Coq-HoTT/blob/master/theories/Universes/BAut.v)
  defines `BAut` and `path_baut`. These correspond to our `BAut` and `BAut≡` in `Port/BAut.agda`.
* [idempotents-paper tag](https://github.com/HoTT/Coq-HoTT/tree/idempotents-paper)
  is the library version cited by the paper.

## agda-unimath

agda-unimath tracks the paper in its literature section,
[Idempotents in Intensional Type Theory](https://unimath.github.io/agda-unimath/literature.idempotents-in-intensional-type-theory.html).
Its tracking issue is [#1103](https://github.com/UniMath/agda-unimath/issues/1103).

* [Split idempotent maps](https://unimath.github.io/agda-unimath/foundation.split-idempotent-maps.html)
  * `is-split-idempotent` corresponds to our `Splitting`.
  * `is-idempotent-is-split-idempotent` (Lemma 3.3) corresponds to our `split→preIdem`.
  * `essentially-unique-splitting-type-is-split-idempotent` (Lemma 3.4) corresponds to our `splitting-unique`.
  * `is-quasicoherently-idempotent-is-split-idempotent` (Lemma 3.6) corresponds to our `split→quasiIdem`.
  * `is-split-idempotent-is-idempotent-is-set` (Thm 3.7) corresponds to our `Theorem3-7`.
  * `is-split-idempotent-is-quasicoherently-idempotent` (Thm 5.3) corresponds to our `quasiIdempotent→splits`.
* [Quasicoherently idempotent maps](https://unimath.github.io/agda-unimath/foundation.quasicoherently-idempotent-maps.html)
  defines `quasicoherence-is-idempotent` and `is-quasicoherently-idempotent`.
  These correspond to our `isQuasiIdempotent` (Def 3.5). The page notes that
  not every idempotent map is quasicoherently idempotent, citing section 4.
* [Idempotent maps](https://unimath.github.io/agda-unimath/foundation.idempotent-maps.html)
  defines `is-idempotent`, which corresponds to our `isPreIdempotent` (Def 3.1).
* [Connected components of universes](https://unimath.github.io/agda-unimath/foundation.connected-components-universes.html)
  defines `component-UU`, which is their name for `BAut(-)`, and characterizes its identity types.
  * `is-equiv-equiv-eq-component-UU` corresponds to our `BAutPath≃Equiv` and `ΩBAut≃Aut`.
  * `0`-connectedness corresponds to our `BAut-connected`.
* [Cantor space](https://unimath.github.io/agda-unimath/set-theory.cantor-space.html)
  defines `cantor-space`, which corresponds to our `Cantor`.
* Section 4 of their literature page, including Lemma 4.3 and Theorem 4.6,
  is marked "This section remains to be formalized."
* [Decidable subtypes](https://unimath.github.io/agda-unimath/foundation.decidable-subtypes.html)
  and [retracts of types](https://unimath.github.io/agda-unimath/foundation-core.retracts-of-types.html)
  are the closest matches to our `Port/CheddarPanama.agda`. Neither page states
  that an inhabited decidable subtype is a retract of its ambient type.
* [Contributing to the library](https://unimath.github.io/agda-unimath/CONTRIBUTING.html)
  and the [repository](https://github.com/UniMath/agda-unimath).

## agda/cubical (v0.9)

* [cubical v0.9 tree](https://github.com/agda/cubical/tree/v0.9).
  Neither v0.9 nor the current master branch has a module named for
  idempotents, retracts, `BAut` or the Cantor space.
  * The nearest material is the section/retract vocabulary of equivalences:
    `hasSection` and `retract` in `Cubical.Foundations.Equiv`, and
    `isSurjection` in `Cubical.Functions.Surjection`.
  * Our `Retract` record in `Port/Definitions.agda` is the type-level notion
    from Def 3.2, not the map-level `retract f g`.
* [CONTRIBUTING.md (v0.9)](https://github.com/agda/cubical/blob/v0.9/CONTRIBUTING.md)
  gives the style rules for a possible contribution. Among them:
  * lines under 100 characters;
  * informative names, with theorem numbers in comments rather than in names;
  * universe polymorphism.

  Some of our files use names like `Theorem3-7` and have lines over 100
  characters, so they would need restyling before any upstream PR.

## 1Lab

* [Idempotents (categorical)](https://1lab.dev/Cat.Diagram.Idempotent.html)
  defines `is-idempotent`, `is-split` and `is-idempotent-complete` for
  morphisms of a category. This is the categorical analogue of our
  `Splitting`, not the type-theoretic coherence story.
* [Deloopings of automorphism groups](https://1lab.dev/Algebra.Group.Homotopy.BAut.html)
  defines `BAut`, `base` and `connected`, and proves π₁(BAut) ≃ Aut via
  `encode`/`decode`. These correspond to our `BAut`, `base`,
  `BAut-connected` and `ΩBAut≃Aut` in `Port/BAut.agda`.
* [Closure of h-levels](https://1lab.dev/1Lab.HLevel.Closure.html) covers
  retractions, for example `retract→is-hlevel`.
* [Surjections](https://1lab.dev/1Lab.Function.Surjection.html) covers split
  surjections and sections.
* [Contributing](https://github.com/the1lab/1lab/blob/main/CONTRIBUTING.md).

## Possible upstream contributions (candidates only)

Nothing here has been proposed, opened or submitted anywhere.

* **Theorem 4.6 counterexample**, `Port/NonSplitting.agda` together with
  `Port/Cantor.agda`. This gap looks real for agda-unimath: its literature
  page marks section 4 as not yet formalized, and issue #1103 says it does not
  aim to formalize the negative results. It is also absent from cubical and
  1Lab. It is already formalized in Coq.
* **BAut path and loop lemmas**, `Port/BAut.agda`. This gap looks real for
  cubical, which has no `BAut` module. It is **not** a gap for agda-unimath,
  which has `component-UU` with its identity-type characterization, or for
  1Lab, which has `Algebra.Group.Homotopy.BAut`.
* **Decidable-subset retract**, `Port/CheddarPanama.agda`, where an inhabited
  decidable subtype of a set is a retract of the ambient set. This is an
  elementary lemma. We found no named statement of it in the upstream pages
  we checked, but we did not search exhaustively. Treat it as a weak candidate.

Any upstream version would have to be rewritten in that library's style and
terminology.
