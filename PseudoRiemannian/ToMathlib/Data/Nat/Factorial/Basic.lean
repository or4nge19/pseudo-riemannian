/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The factorial is nonzero, as an instance

With `NeZero.charZero`, it makes `NeZero ((n !) : R)` automatic in characteristic zero.
-/

@[expose] public section

open scoped Nat

/-- The factorial of a natural number is nonzero. -/
instance Nat.instNeZeroFactorial (n : ℕ) : NeZero n ! := ⟨n.factorial_ne_zero⟩
