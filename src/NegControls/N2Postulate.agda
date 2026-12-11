{-# OPTIONS --cubical --safe --guardedness #-}
-- MUST BE REJECTED: postulates are not allowed under --safe
-- (here: postulating that the Thm 4.6 pre-idempotent splits).
module NegControls.N2Postulate where
open import Cubical.Foundations.Prelude
open import Port.Definitions
open import Port.NonSplitting

postulate cheat : Splitting ℓ-zero f
