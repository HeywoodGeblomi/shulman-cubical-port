{-# OPTIONS --cubical --safe --guardedness #-}
-- MUST BE REJECTED: a TERMINATING pragma (here used to "prove" ⊥ by a
-- non-terminating definition) is not allowed under --safe.
module NegControls.N5Terminating where
open import Cubical.Data.Empty

{-# TERMINATING #-}
loop : ⊥
loop = loop
