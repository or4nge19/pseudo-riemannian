/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.Orientation

/-!
# Frame signs of nondegenerate frames square to one

`Orientation.frameSign_mul_self_of_ne_zero`: a frame sign that does not vanish squares to `1`;
`Orientation.frameSign_mul_frameSign_basis`: so does the frame sign of a basis, against every
orientation. Upstream target: `Mathlib/LinearAlgebra/Orientation.lean`, with
`Orientation.frameSign` (`Noether/FromMathlib/LinearAlgebra/Orientation.lean`).
-/

@[expose] public section

namespace Orientation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- A nonvanishing frame sign squares to `1`. -/
theorem frameSign_mul_self_of_ne_zero (o : Orientation ℝ E (Fin n)) {v : Fin n → E}
    (hv : o.frameSign v ≠ 0) : o.frameSign v * o.frameSign v = 1 := by
  rw [Orientation.frameSign, ← SignType.coe_mul, ← sign_mul,
    sign_pos (mul_self_pos.2 fun h ↦ hv (by rw [Orientation.frameSign, h, sign_zero,
      SignType.coe_zero])), SignType.coe_one]

/-- The frame sign of a basis squares to `1`, against every orientation. -/
theorem frameSign_mul_frameSign_basis (o : Orientation ℝ E (Fin n))
    (e : Module.Basis (Fin n) ℝ E) :
    o.frameSign e * o.frameSign e = 1 :=
  o.frameSign_mul_self_of_ne_zero (o.frameSign_ne_zero e)

end Orientation
