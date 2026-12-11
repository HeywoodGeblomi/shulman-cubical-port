# Incoherent idempotence witnesses

```agda
module foundation.incoherent-idempotence-witnesses where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.boolean-operations
open import foundation.booleans
open import foundation.constant-maps
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.idempotent-maps
open import foundation.identity-types
open import foundation.negated-equality
open import foundation.negation
open import foundation.quasicoherently-idempotent-maps
open import foundation.univalence
open import foundation.universe-levels
```

</details>

## Idea

It is easy to give an [idempotence witness](foundation.idempotent-maps.md)
`I : f ∘ f ~ f` that cannot be extended to a
[quasicoherence](foundation.quasicoherently-idempotent-maps.md) witness: if
`p : x₀ ＝ x₀` is a nontrivial loop, then `I x ≐ p` is an idempotence witness
for the constant map at `x₀`, but the quasicoherence condition at any point says
`refl ＝ p`. This is Example 4.1 of {{#cite Shu17}}. Note that the constant map
is nevertheless quasicoherently idempotent, via the trivial witness
`I' x ≐ refl`, so this example says nothing about the _map_; for a map that
admits no quasicoherent idempotence witness at all, see
[`foundation.idempotent-maps-that-do-not-split`](foundation.idempotent-maps-that-do-not-split.md).

## Definitions

### The idempotence witness of a constant map given by a loop

```agda
module _
  {l : Level} {X : UU l} (x₀ : X) (p : x₀ ＝ x₀)
  where

  is-idempotent-const-loop : is-idempotent (const X x₀)
  is-idempotent-const-loop _ = p
```

## Properties

### The idempotence witness given by a nontrivial loop is not quasicoherent

```agda
module _
  {l : Level} {X : UU l} (x₀ : X) (p : x₀ ＝ x₀)
  where

  eq-refl-quasicoherence-is-idempotent-const-loop :
    quasicoherence-is-idempotent (const X x₀) (is-idempotent-const-loop x₀ p) →
    refl ＝ p
  eq-refl-quasicoherence-is-idempotent-const-loop J =
    inv (ap-const x₀ p) ∙ J x₀

  is-not-quasicoherent-is-idempotent-const-loop :
    p ≠ refl →
    ¬ ( quasicoherence-is-idempotent
        ( const X x₀)
        ( is-idempotent-const-loop x₀ p))
  is-not-quasicoherent-is-idempotent-const-loop np J =
    np (inv (eq-refl-quasicoherence-is-idempotent-const-loop J))
```

### Constant maps are quasicoherently idempotent

```agda
module _
  {l : Level} {X : UU l} (x₀ : X)
  where

  is-quasicoherently-idempotent-const :
    is-quasicoherently-idempotent (const X x₀)
  pr1 is-quasicoherently-idempotent-const _ = refl
  pr2 is-quasicoherently-idempotent-const _ = refl
```

## Examples

### An incoherent idempotence witness on the universe

By [univalence](foundation.univalence.md), negation of booleans gives a loop at
`bool` in the universe that is not `refl`.

```agda
loop-neg-bool : bool ＝ bool
loop-neg-bool = eq-equiv equiv-neg-bool

neq-refl-loop-neg-bool : loop-neg-bool ≠ refl
neq-refl-loop-neg-bool q =
  neq-false-true-bool
    ( ap
      ( λ e → map-equiv e true)
      ( inv (is-section-eq-equiv equiv-neg-bool) ∙ ap equiv-eq q))

is-idempotent-const-bool-loop-neg-bool : is-idempotent (const (UU lzero) bool)
is-idempotent-const-bool-loop-neg-bool =
  is-idempotent-const-loop bool loop-neg-bool

is-not-quasicoherent-is-idempotent-const-bool-loop-neg-bool :
  ¬ ( quasicoherence-is-idempotent
      ( const (UU lzero) bool)
      ( is-idempotent-const-bool-loop-neg-bool))
is-not-quasicoherent-is-idempotent-const-bool-loop-neg-bool =
  is-not-quasicoherent-is-idempotent-const-loop
    ( bool)
    ( loop-neg-bool)
    ( neq-refl-loop-neg-bool)
```

## References

{{#bibliography}}
