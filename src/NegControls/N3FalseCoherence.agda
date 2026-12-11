{-# OPTIONS --cubical --safe --guardedness #-}
-- MUST BE REJECTED: the paper's witness (4.1) is not coherent; J := refl
-- is ill-typed (ap_f (I Z) and I (f Z) are different paths).
module NegControls.N3FalseCoherence where
open import Cubical.Foundations.Prelude
open import Port.Definitions
open import Port.NonSplitting

badJ : isQuasiIdempotent f I₄₁
badJ Z = refl
