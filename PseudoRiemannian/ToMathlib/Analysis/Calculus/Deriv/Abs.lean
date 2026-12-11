/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The derivative of `x ↦ x |x|`

`x ↦ x |x|` has derivative `2 |x|` everywhere (`hasDerivAt_mul_abs`), at `0` included through
`hasDerivAt_of_hasDerivAt_of_ne'`; so it is `C¹` (`contDiff_one_mul_abs`), with a derivative that
is not differentiable at `0` (`not_differentiableAt_abs_zero`). It is the standard `C¹` function
whose derivative has a corner. Mathlib's `hasDerivAt_abs_rpow` and `contDiff_norm_rpow` treat the
even function `|x| ^ p`; `x |x|` is odd.
-/

@[expose] public section

/-- `x ↦ x |x|` has derivative `2 |x|` at every `x`, at `0` included. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y * |y|) (2 * |x|) x :=
  hasDerivAt_of_hasDerivAt_of_ne' (g := fun y : ℝ ↦ 2 * |y|) (fun y hy ↦
    ((hasDerivAt_id y).mul (hasDerivAt_abs hy)).congr_deriv (by
      simp only [id_eq, one_mul, self_mul_sign]
      ring))
    (continuous_id.mul continuous_abs).continuousAt
    (continuous_const.mul continuous_abs).continuousAt x

/-- `x ↦ x |x|` is `C¹`. -/
theorem contDiff_one_mul_abs : ContDiff ℝ 1 (fun y : ℝ ↦ y * |y|) :=
  contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_mul_abs x).differentiableAt,
    (continuous_const.mul continuous_abs).congr fun x ↦ (hasDerivAt_mul_abs x).deriv.symm⟩
