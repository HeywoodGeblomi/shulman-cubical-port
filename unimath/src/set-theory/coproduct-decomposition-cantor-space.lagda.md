# The coproduct decomposition of the Cantor space

```agda
module set-theory.coproduct-decomposition-cantor-space where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.booleans
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.function-extensionality
open import foundation.function-types
open import foundation.homotopies
open import foundation.identity-types
open import foundation.retractions
open import foundation.sections
open import foundation.universe-levels

open import lists.sequences

open import set-theory.cantor-space
```

</details>

## Idea

The [Cantor space](set-theory.cantor-space.md) `C ≐ (ℕ → bool)` is
[equivalent](foundation-core.equivalences.md) to its
[coproduct](foundation.coproduct-types.md) with itself, `C ≃ C + C`: a binary
sequence is sent to its tail, placed in the left or right summand according to
whether its head is `false` or `true`. This is Lemma 4.3 of {{#cite Shu17}}, and
it is the property of the Cantor space that is used to construct an
[idempotent map](foundation.idempotent-maps.md) that does not split, see
[`foundation.idempotent-maps-that-do-not-split`](foundation.idempotent-maps-that-do-not-split.md).

## Definitions

### Prepending a boolean to a binary sequence

```agda
cons-cantor-space : bool → cantor-space → cantor-space
cons-cantor-space b c zero-ℕ = b
cons-cantor-space b c (succ-ℕ n) = c n

htpy-cons-head-tail-cantor-space :
  (c : cantor-space) →
  cons-cantor-space (c zero-ℕ) (tail-sequence c) ~ c
htpy-cons-head-tail-cantor-space c zero-ℕ = refl
htpy-cons-head-tail-cantor-space c (succ-ℕ n) = refl

eq-cons-head-tail-cantor-space :
  (c : cantor-space) → cons-cantor-space (c zero-ℕ) (tail-sequence c) ＝ c
eq-cons-head-tail-cantor-space c =
  eq-htpy (htpy-cons-head-tail-cantor-space c)
```

### The maps of the decomposition

```agda
summand-cantor-space : bool → cantor-space → cantor-space + cantor-space
summand-cantor-space false c = inl c
summand-cantor-space true c = inr c

map-coproduct-decomposition-cantor-space :
  cantor-space → cantor-space + cantor-space
map-coproduct-decomposition-cantor-space c =
  summand-cantor-space (c zero-ℕ) (tail-sequence c)

map-inv-coproduct-decomposition-cantor-space :
  cantor-space + cantor-space → cantor-space
map-inv-coproduct-decomposition-cantor-space (inl c) = cons-cantor-space false c
map-inv-coproduct-decomposition-cantor-space (inr c) = cons-cantor-space true c
```

## Properties

### The decomposition maps are mutually inverse

```agda
compute-map-inv-summand-cantor-space :
  (b : bool) (c : cantor-space) →
  map-inv-coproduct-decomposition-cantor-space (summand-cantor-space b c) ＝
  cons-cantor-space b c
compute-map-inv-summand-cantor-space false c = refl
compute-map-inv-summand-cantor-space true c = refl

is-section-map-inv-coproduct-decomposition-cantor-space :
  is-section
    ( map-coproduct-decomposition-cantor-space)
    ( map-inv-coproduct-decomposition-cantor-space)
is-section-map-inv-coproduct-decomposition-cantor-space (inl c) = refl
is-section-map-inv-coproduct-decomposition-cantor-space (inr c) = refl

is-retraction-map-inv-coproduct-decomposition-cantor-space :
  is-retraction
    ( map-coproduct-decomposition-cantor-space)
    ( map-inv-coproduct-decomposition-cantor-space)
is-retraction-map-inv-coproduct-decomposition-cantor-space c =
  ( compute-map-inv-summand-cantor-space (c zero-ℕ) (tail-sequence c)) ∙
  ( eq-cons-head-tail-cantor-space c)

is-equiv-map-coproduct-decomposition-cantor-space :
  is-equiv map-coproduct-decomposition-cantor-space
is-equiv-map-coproduct-decomposition-cantor-space =
  is-equiv-is-invertible
    ( map-inv-coproduct-decomposition-cantor-space)
    ( is-section-map-inv-coproduct-decomposition-cantor-space)
    ( is-retraction-map-inv-coproduct-decomposition-cantor-space)
```

### The Cantor space is equivalent to its coproduct with itself

```agda
equiv-coproduct-decomposition-cantor-space :
  cantor-space ≃ (cantor-space + cantor-space)
pr1 equiv-coproduct-decomposition-cantor-space =
  map-coproduct-decomposition-cantor-space
pr2 equiv-coproduct-decomposition-cantor-space =
  is-equiv-map-coproduct-decomposition-cantor-space

equiv-fold-cantor-space : (cantor-space + cantor-space) ≃ cantor-space
equiv-fold-cantor-space = inv-equiv equiv-coproduct-decomposition-cantor-space
```

### The Cantor space is inhabited

```agda
point-cantor-space : cantor-space
point-cantor-space _ = false
```

## References

{{#bibliography}}
