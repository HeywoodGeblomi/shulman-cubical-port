{-# OPTIONS --cubical --safe --guardedness #-}
-- MUST BE REJECTED: the constant "retraction" r x = a₀ = p3 does not
-- satisfy r ∘ s ≡ id on the OCT test line {3,5,6}: at p5 it gives p3.
module NegControls.N6ConstantRetraction where
open import Cubical.Foundations.Prelude
open import Port.CheddarPanama

constR : Fano → Line
constR _ = p3

bad : ∀ a → constR (FanoLine.s a) ≡ a
bad a = refl
