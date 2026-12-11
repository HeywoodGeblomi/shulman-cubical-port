{-# OPTIONS --cubical --safe --guardedness #-}
-- MUST BE REJECTED: `not` on Bool is not pre-idempotent, so the
-- "witness" I = refl for Thm 3.7 is ill-typed (not (not x) ≠ not x).
module NegControls.N1WrongSplitting where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Port.Definitions
open import Port.SetLevel

bad : Splitting ℓ-zero not
bad = Theorem3-7 isSetBool not (λ x → refl)
