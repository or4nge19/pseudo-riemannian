/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.ODE.ParameterDependence
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `C¹` is forced in the dependence of solutions on parameters

The theorems of `PseudoRiemannian.ToMathlib.Analysis.ODE.ParameterDependence` ask the field to be
`C^n` with `1 ≤ n`. This file shows that a continuous field does not suffice, even for continuity.

The field `f x = 2 * √|x|` on `ℝ` is continuous, and Peano's non-uniqueness lets its solutions
leave the rest point `0` at once. The family `z u t = (t + √u) ^ 2` for `u > 0`, with `z 0 = 0`,
consists of solutions of `z' = f (z)` on `[0, 1]` with `z u 0 = u` (`hasDerivWithinAt_z`,
`z_apply_zero`), the initial value being the identity of `u ∈ [0, ∞)`. Every hypothesis of
`ODE.contDiffWithinAt_apply_of_hasDerivWithinAt` holds with `n = 0`, `K = U = univ`
(`hypotheses`), but `u ↦ z u 1` is not continuous at `0` within `[0, ∞)`
(`not_continuousWithinAt`).

## Main statements

* `Counterexample.PeanoFamily.hypotheses`: the hypotheses at order `0`.
* `Counterexample.PeanoFamily.not_continuousWithinAt`: the conclusion fails at order `0`.
-/

@[expose] public section

open Set

noncomputable section

namespace Counterexample.PeanoFamily

/-- The continuous field `2 √|x|`. -/
def f (x : ℝ) : ℝ := 2 * √|x|

/-- The solutions from `u ≥ 0`: the rest point for `u = 0`, the branch `(t + √u) ^ 2` otherwise. -/
def z (u t : ℝ) : ℝ := if u = 0 then 0 else (t + √u) ^ 2

theorem continuous_f : Continuous f :=
  continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)

theorem z_apply_zero {u : ℝ} (hu : 0 ≤ u) : z u 0 = u := by
  by_cases h : u = 0
  · simp [z, h]
  · simp [z, h, Real.sq_sqrt hu]

/-- Each `z u` solves `z' = f (z)` on `[0, 1]`. -/
theorem hasDerivWithinAt_z (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (z u) (f (z u t)) (Icc 0 1) t := by
  by_cases h : u = 0
  · have hz : z u = fun _ => 0 := funext fun τ => by simp [z, h]
    rw [hz]
    simpa [f] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
  · have hz : z u = fun τ => (τ + √u) ^ 2 := funext fun τ => by simp [z, h]
    have hpos : 0 ≤ t + √u := add_nonneg ht.1 (Real.sqrt_nonneg u)
    rw [hz]
    convert (HasDerivAt.comp_add_const t √u (hasDerivAt_pow 2 (t + √u))).hasDerivWithinAt
      using 1
    rw [f, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hpos]
    simp

/-- The hypotheses of `ODE.contDiffWithinAt_apply_of_hasDerivWithinAt` at order `0`, with
`K = U = univ`, the initial value `id` and the parameters `[0, ∞)`. -/
theorem hypotheses : ContDiffOn ℝ 0 f (univ ∩ univ) ∧ ContDiff ℝ ⊤ (id : ℝ → ℝ) ∧
    ∀ u ∈ Ici (0 : ℝ), z u 0 = id u ∧
      ∀ t ∈ Icc (0 : ℝ) 1, z u t ∈ univ ∩ univ ∧ HasDerivWithinAt (z u) (f (z u t)) (Icc 0 1) t :=
  ⟨contDiffOn_zero.2 continuous_f.continuousOn, contDiff_id,
    fun _ hu => ⟨z_apply_zero hu, fun _ ht => ⟨⟨mem_univ _, mem_univ _⟩, hasDerivWithinAt_z _ ht⟩⟩⟩

/-- The conclusion fails even at order `0`: the value at time `1` jumps from `0` at `u = 0` to at
least `1` for `u > 0`. -/
theorem not_continuousWithinAt : ¬ ContinuousWithinAt (fun u => z u 1) (Ici 0) 0 := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 h 1 one_pos
  have hu : (0 : ℝ) < δ / 2 := half_pos hδ
  have h1 := hball (mem_Ici.2 hu.le) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; linarith)
  have h0 : z 0 1 = 0 := by simp [z]
  have h2 : 1 ≤ z (δ / 2) 1 := by
    simp only [z, hu.ne', ↓reduceIte]
    nlinarith [Real.sqrt_nonneg (δ / 2)]
  rw [h0, Real.dist_eq, sub_zero, abs_of_pos (one_pos.trans_le h2)] at h1
  linarith

end Counterexample.PeanoFamily
