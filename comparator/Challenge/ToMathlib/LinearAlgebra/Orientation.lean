/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Tactic.NormNum

/-!
# The certified core of `PseudoRiemannian.ToMathlib.LinearAlgebra.Orientation`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
open Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The sign of a frame against a linear orientation: `1`, `-1`, or `0` on a degenerate frame. -/
noncomputable def Orientation.frameSign (o : Orientation ℝ E (Fin n)) (v : Fin n → E) : ℝ :=
  (SignType.sign (Module.Ray.someVector o v) : ℝ)

end
end
