{-# OPTIONS --cubical --safe --guardedness #-}
-- MUST BE REJECTED: an unfilled hole (unsolved interaction meta) for the
-- splitting of the Thm 4.6 pre-idempotent.
module NegControls.N4Hole where
open import Cubical.Foundations.Prelude
open import Port.Definitions
open import Port.NonSplitting

holey : Splitting ℓ-zero f
holey = {! !}
