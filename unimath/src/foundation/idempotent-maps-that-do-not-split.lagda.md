# Idempotent maps that do not split

```agda
module foundation.idempotent-maps-that-do-not-split where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.connected-components-universes
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-types
open import foundation.functoriality-coproduct-types
open import foundation.functoriality-propositional-truncation
open import foundation.homotopies
open import foundation.idempotent-maps
open import foundation.identity-types
open import foundation.negation
open import foundation.propositional-truncations
open import foundation.quasicoherently-idempotent-maps
open import foundation.raising-universe-levels
open import foundation.split-idempotent-maps
open import foundation.type-arithmetic-coproduct-types
open import foundation.universe-levels

open import set-theory.cantor-space
open import set-theory.coproduct-decomposition-cantor-space
```

</details>

## Idea

Let `C` be a type equipped with an
[equivalence](foundation-core.equivalences.md) `e : C + C ≃ C`, for instance the
[Cantor space](set-theory.cantor-space.md). On the
[connected component](foundation.connected-components-universes.md)
`BAut C ≐ Σ (Z : 𝒰), ║ C ≃ Z ║` of the universe at `C`, the map

```text
  f : BAut C → BAut C
  f Z ≐ Z + C
```

is [idempotent](foundation.idempotent-maps.md), via the equivalences

```text
  (Z + C) + C ≃ Z + (C + C) ≃ Z + C.
```

If `C` is moreover inhabited, then `f` is not
[quasicoherently idempotent](foundation.quasicoherently-idempotent-maps.md):
there is no idempotence witness `I` for `f` at all, coherent or not with the one
above, that admits a quasicoherence witness. Since split idempotent maps are
quasicoherently idempotent, it follows that `f` does not
[split](foundation.split-idempotent-maps.md), in any universe. This is Theorem
4.6 of {{#cite Shu17}}, stated there for the Cantor space `C ≐ (ℕ → bool)`.

**Proof sketch.** Write `φ_Z : (Z + C) + C ≃ Z + C` for the equivalence
underlying `I Z`. By path induction, every identification `p : Z ＝ Z'` in
`BAut C`, with underlying equivalence `ε`, gives a commuting square

```text
                  φ_Z
  (Z + C) + C ---------> Z + C
       |                   |
  (ε+id)+id              ε+id
       ∨                   ∨
  (Z'+ C) + C ---------> Z'+ C.
                  φ_Z'
```

Also by path induction, the equivalence underlying `ap f q` is `ε_q + id`. Now
let `Z ≐ f C ≐ C + C` and let `ε` be the swap of `C + C`. An element `y` in the
first added summand of `((C + C) + C) + C` is fixed by `(ε+id)+id`, so `φ_Z y`
is fixed by `ε + id`. On the other hand, the quasicoherence
`ap f (I C) ＝ I (f C)` gives `φ_Z ~ φ_C + id`, so `φ_Z y` lies in the left
summand `C + C` of `(C + C) + C`, where `ε + id` has no fixed points.

## Definitions

### The endomorphism `Z ↦ Z + C` of `BAut C`

```agda
module _
  {l : Level} (C : UU l) (e : (C + C) ≃ C)
  where

  equiv-add-summand-equiv-coproduct-self :
    {Z : UU l} → C ≃ Z → C ≃ (Z + C)
  equiv-add-summand-equiv-coproduct-self h =
    equiv-coproduct h id-equiv ∘e inv-equiv e

  endo-coproduct-component-UU : component-UU C → component-UU C
  pr1 (endo-coproduct-component-UU Z) = type-component-UU Z + C
  pr2 (endo-coproduct-component-UU Z) =
    map-trunc-Prop
      ( equiv-add-summand-equiv-coproduct-self)
      ( mere-equiv-component-UU Z)
```

## Properties

### The endomorphism `Z ↦ Z + C` is idempotent

```agda
module _
  {l : Level} (C : UU l) (e : (C + C) ≃ C)
  where

  equiv-is-idempotent-endo-coproduct-component-UU :
    (Z : component-UU C) →
    ((type-component-UU Z + C) + C) ≃ (type-component-UU Z + C)
  equiv-is-idempotent-endo-coproduct-component-UU Z =
    equiv-coproduct id-equiv e ∘e associative-coproduct

  is-idempotent-endo-coproduct-component-UU :
    is-idempotent (endo-coproduct-component-UU C e)
  is-idempotent-endo-coproduct-component-UU Z =
    eq-equiv-component-UU
      ( endo-coproduct-component-UU C e (endo-coproduct-component-UU C e Z))
      ( endo-coproduct-component-UU C e Z)
      ( equiv-is-idempotent-endo-coproduct-component-UU Z)
```

### Equivalences underlying identifications in the image of `Z ↦ Z + C`

```agda
module _
  {l : Level} (C : UU l) (e : (C + C) ≃ C)
  where

  htpy-equiv-eq-ap-endo-coproduct-component-UU :
    {Z W : component-UU C} (q : Z ＝ W) →
    map-equiv
      ( equiv-eq-component-UU (ap (endo-coproduct-component-UU C e) q)) ~
    map-coproduct (map-equiv (equiv-eq-component-UU q)) id
  htpy-equiv-eq-ap-endo-coproduct-component-UU {Z} refl =
    inv-htpy (id-map-coproduct (type-component-UU Z) C)
```

### Naturality of idempotence witnesses of `Z ↦ Z + C`

```agda
module _
  {l : Level} (C : UU l) (e : (C + C) ≃ C)
  (I : is-idempotent (endo-coproduct-component-UU C e))
  where

  map-is-idempotent-endo-coproduct-component-UU :
    (Z : component-UU C) →
    (type-component-UU Z + C) + C → type-component-UU Z + C
  map-is-idempotent-endo-coproduct-component-UU Z =
    map-equiv (equiv-eq-component-UU (I Z))

  abstract
    htpy-id-map-coproduct-map-coproduct-id :
      {A : UU l} →
      map-coproduct (map-coproduct (id {A = A}) (id {A = C})) (id {A = C}) ~ id
    htpy-id-map-coproduct-map-coproduct-id {A} (inl x) =
      ap inl (id-map-coproduct A C x)
    htpy-id-map-coproduct-map-coproduct-id (inr x) = refl

  abstract
    naturality-map-is-idempotent-endo-coproduct-component-UU :
      {Z W : component-UU C} (p : Z ＝ W) →
      ( map-is-idempotent-endo-coproduct-component-UU W ∘
        map-coproduct
          ( map-coproduct (map-equiv (equiv-eq-component-UU p)) id)
          ( id)) ~
      ( map-coproduct (map-equiv (equiv-eq-component-UU p)) id ∘
        map-is-idempotent-endo-coproduct-component-UU Z)
    naturality-map-is-idempotent-endo-coproduct-component-UU {Z} refl y =
      ( ap
        ( map-is-idempotent-endo-coproduct-component-UU Z)
        ( htpy-id-map-coproduct-map-coproduct-id y)) ∙
      ( inv
        ( id-map-coproduct
          ( type-component-UU Z)
          ( C)
          ( map-is-idempotent-endo-coproduct-component-UU Z y)))
```

### The swap of `C + C` has no fixed points

```agda
module _
  {l : Level} {C : UU l}
  where

  abstract
    no-fixed-points-map-commutative-coproduct :
      (w : C + C) → ¬ (w ＝ map-commutative-coproduct w)
    no-fixed-points-map-commutative-coproduct (inl x) = neq-inl-inr
    no-fixed-points-map-commutative-coproduct (inr x) = neq-inr-inl
```

### The endomorphism `Z ↦ Z + C` is not quasicoherently idempotent if `C` is inhabited

```agda
module _
  {l : Level} (C : UU l) (e : (C + C) ≃ C)
  where

  point-component-UU : component-UU C
  pr1 point-component-UU = C
  pr2 point-component-UU = unit-trunc-Prop id-equiv

  loop-swap-component-UU :
    endo-coproduct-component-UU C e point-component-UU ＝
    endo-coproduct-component-UU C e point-component-UU
  loop-swap-component-UU =
    eq-equiv-component-UU
      ( endo-coproduct-component-UU C e point-component-UU)
      ( endo-coproduct-component-UU C e point-component-UU)
      ( commutative-coproduct)

  compute-equiv-eq-loop-swap-component-UU :
    equiv-eq-component-UU loop-swap-component-UU ＝ commutative-coproduct
  compute-equiv-eq-loop-swap-component-UU =
    is-section-map-inv-is-equiv
      ( is-equiv-equiv-eq-component-UU-Level
        ( endo-coproduct-component-UU C e point-component-UU)
        ( endo-coproduct-component-UU C e point-component-UU))
      ( commutative-coproduct)

  is-not-quasicoherently-idempotent-endo-coproduct-component-UU :
    C → ¬ (is-quasicoherently-idempotent (endo-coproduct-component-UU C e))
  is-not-quasicoherently-idempotent-endo-coproduct-component-UU c (I , J) =
    no-fixed-points-map-commutative-coproduct w
      ( ( is-injective-inl
          ( ( inv α) ∙
            ( ( naturality-map-is-idempotent-endo-coproduct-component-UU
                ( C)
                ( e)
                ( I)
                ( loop-swap-component-UU)
                ( y)) ∙
              ( ap
                ( map-coproduct
                  ( map-equiv (equiv-eq-component-UU loop-swap-component-UU))
                  ( id))
                ( α))))) ∙
        ( ap
          ( λ ε → map-equiv ε w)
          ( compute-equiv-eq-loop-swap-component-UU)))
    where
    Z : component-UU C
    Z = endo-coproduct-component-UU C e point-component-UU
    φ : (Z' : component-UU C) →
        (type-component-UU Z' + C) + C → type-component-UU Z' + C
    φ = map-is-idempotent-endo-coproduct-component-UU C e I
    y : ((C + C) + C) + C
    y = inl (inr c)
    w : C + C
    w = φ point-component-UU (inr c)
    α : φ Z y ＝ inl w
    α =
      ( ap
        ( λ q → map-equiv (equiv-eq-component-UU q) y)
        ( inv (J point-component-UU))) ∙
      ( htpy-equiv-eq-ap-endo-coproduct-component-UU C e
        ( I point-component-UU)
        ( y))
```

### The endomorphism `Z ↦ Z + C` does not split if `C` is inhabited

```agda
module _
  {l : Level} (C : UU l) (e : (C + C) ≃ C)
  where

  is-not-split-idempotent-endo-coproduct-component-UU :
    {l2 : Level} → C →
    ¬ (is-split-idempotent l2 (endo-coproduct-component-UU C e))
  is-not-split-idempotent-endo-coproduct-component-UU c H =
    is-not-quasicoherently-idempotent-endo-coproduct-component-UU C e c
      ( is-quasicoherently-idempotent-is-split-idempotent H)

  is-not-quasicoherent-is-idempotent-endo-coproduct-component-UU :
    C →
    ¬ ( quasicoherence-is-idempotent
        ( endo-coproduct-component-UU C e)
        ( is-idempotent-endo-coproduct-component-UU C e))
  is-not-quasicoherent-is-idempotent-endo-coproduct-component-UU c J =
    is-not-quasicoherently-idempotent-endo-coproduct-component-UU C e c
      ( is-idempotent-endo-coproduct-component-UU C e , J)
```

## Theorem 4.6: an idempotent on `BAut` of the Cantor space that does not split

```agda
endo-coproduct-component-UU-cantor-space :
  component-UU cantor-space → component-UU cantor-space
endo-coproduct-component-UU-cantor-space =
  endo-coproduct-component-UU cantor-space equiv-fold-cantor-space

is-idempotent-endo-coproduct-component-UU-cantor-space :
  is-idempotent endo-coproduct-component-UU-cantor-space
is-idempotent-endo-coproduct-component-UU-cantor-space =
  is-idempotent-endo-coproduct-component-UU
    ( cantor-space)
    ( equiv-fold-cantor-space)

is-not-quasicoherently-idempotent-endo-coproduct-component-UU-cantor-space :
  ¬ (is-quasicoherently-idempotent endo-coproduct-component-UU-cantor-space)
is-not-quasicoherently-idempotent-endo-coproduct-component-UU-cantor-space =
  is-not-quasicoherently-idempotent-endo-coproduct-component-UU
    ( cantor-space)
    ( equiv-fold-cantor-space)
    ( point-cantor-space)

is-not-split-idempotent-endo-coproduct-component-UU-cantor-space :
  {l : Level} →
  ¬ (is-split-idempotent l endo-coproduct-component-UU-cantor-space)
is-not-split-idempotent-endo-coproduct-component-UU-cantor-space =
  is-not-split-idempotent-endo-coproduct-component-UU
    ( cantor-space)
    ( equiv-fold-cantor-space)
    ( point-cantor-space)
```

## Corollary: not every idempotent map is quasicoherently idempotent

The following is the internal content of Corollary 4.7 of {{#cite Shu17}}. The
corollary itself, that the statement "all pre-idempotents split" is not provable
in Martin-Löf type theory, is a metatheorem; it follows from the theorem above
together with the consistency of univalence and propositional truncations, and
is not stated in Agda.

```agda
module _
  (l : Level)
  where

  raise-cantor-space : UU l
  raise-cantor-space = raise l cantor-space

  equiv-fold-raise-cantor-space :
    (raise-cantor-space + raise-cantor-space) ≃ raise-cantor-space
  equiv-fold-raise-cantor-space =
    ( compute-raise l cantor-space) ∘e
    ( equiv-fold-cantor-space) ∘e
    ( equiv-coproduct
      ( inv-equiv (compute-raise l cantor-space))
      ( inv-equiv (compute-raise l cantor-space)))

  not-all-idempotent-maps-are-quasicoherently-idempotent :
    ¬ ( (X : UU (lsuc l)) (f : X → X) →
        is-idempotent f → is-quasicoherently-idempotent f)
  not-all-idempotent-maps-are-quasicoherently-idempotent H =
    is-not-quasicoherently-idempotent-endo-coproduct-component-UU
      ( raise-cantor-space)
      ( equiv-fold-raise-cantor-space)
      ( map-raise point-cantor-space)
      ( H _ _
        ( is-idempotent-endo-coproduct-component-UU
          ( raise-cantor-space)
          ( equiv-fold-raise-cantor-space)))

  not-all-idempotent-maps-split :
    (l2 : Level) →
    ¬ ( (X : UU (lsuc l)) (f : X → X) →
        is-idempotent f → is-split-idempotent l2 f)
  not-all-idempotent-maps-split l2 H =
    not-all-idempotent-maps-are-quasicoherently-idempotent
      ( λ X f I → is-quasicoherently-idempotent-is-split-idempotent (H X f I))
```

## References

{{#bibliography}}
