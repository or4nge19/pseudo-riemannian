/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.Orientation

/-!
# Frame signs of nondegenerate frames square to one

The frame sign `Orientation.frameSign` takes values in `{-1, 0, 1}`, so a frame sign that does
not vanish squares to `1` (`Orientation.frameSign_mul_self_of_ne_zero`). In particular the frame
sign of a basis squares to `1` against every orientation
(`Orientation.frameSign_mul_frameSign_basis`).
-/

@[expose] public section

namespace Orientation

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E]
  [Module K E] {ι : Type*}

/-- A nonvanishing frame sign squares to `1`. -/
theorem frameSign_mul_self_of_ne_zero (o : Orientation K E ι) {v : ι → E}
    (hv : o.frameSign v ≠ 0) : o.frameSign v * o.frameSign v = 1 := by
  rw [Orientation.frameSign, ← SignType.coe_mul, ← sign_mul,
    sign_pos (mul_self_pos.2 fun h ↦ hv (by rw [Orientation.frameSign, h, sign_zero,
      SignType.coe_zero])), SignType.coe_one]

/-- The frame sign of a basis squares to `1`, against every orientation. -/
theorem frameSign_mul_frameSign_basis [Fintype ι] (o : Orientation K E ι)
    (e : Module.Basis ι K E) :
    o.frameSign e * o.frameSign e = 1 :=
  o.frameSign_mul_self_of_ne_zero (o.frameSign_ne_zero e)

end Orientation
