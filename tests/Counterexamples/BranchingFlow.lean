/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.BranchingLine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Maximal

/-!
# Hausdorffness is forced in the uniqueness of integral curves

The uniqueness theorem `isMIntegralCurveOn_eqOn_of_contMDiffAt` asks `T2Space M`, and the maximal
flow inherits the hypothesis from it (`eqOn_maximalIntegralCurve`, `maximalIntegralCurve_add`). This
file shows that it cannot be dropped.

The datum is the branching line `X` (`Counterexample.BranchingLine`), a boundaryless `C^∞`
manifold modelled on `ℝ` whose tangent coordinate changes are all the identity. Its coordinate
field `∂_c` is smooth (`contMDiff_v`), and the two copies of the line are integral curves of it
(`isMIntegralCurve_left`, `isMIntegralCurve_right`) which agree at time `-1` and differ at time
`1` (`uniqueness_fails`).

## Main statements

* `Counterexample.BranchingFlow.contMDiff_v`: the field is smooth.
* `Counterexample.BranchingFlow.uniqueness_fails`: two integral curves through one point at one
  time differ, every hypothesis of the uniqueness theorem except `T2Space` holding.
-/

@[expose] public section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Counterexample.BranchingFlow

open Counterexample.BranchingLine

/-- The coordinate field `∂_c` of the branching line. -/
def v (x : X) : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)

/-- The coordinate field is smooth: every trivialization reads it as the constant `1`. -/
theorem contMDiff_v : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% v) := fun x₀ ↦ by
  refine (contMDiffAt_section_iff x₀).2 ((contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_))
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (tangentCoordChange_eq x x₀ x)
  rw [tangentCoordChange_def] at h
  exact h

/-- The chart field of `∂_c` is the constant `1`. -/
theorem writtenInExtChartAt_v (p : X) (z : ℝ) :
    VectorField.writtenInExtChartAt 𝓘(ℝ, ℝ) p v z = 1 := by
  rw [VectorField.writtenInExtChartAt, tangentCoordChange_eq]
  rfl

/-- Every extended chart of the branching line has the whole line as target. -/
theorem extChartAt_target_eq (x : X) : (extChartAt 𝓘(ℝ, ℝ) x).target = univ := by
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  cases x <;> rfl

/-- An integral curve of `∂_c` through every point of the first copy: the first copy itself. -/
theorem isMIntegralCurve_left : IsMIntegralCurve X.left v := fun t ↦ by
  have h := hasMFDerivAt_extChartAt_symm_comp (I := 𝓘(ℝ, ℝ)) (p := X.left 0) (v := v) (g := id)
    (t := t) (by rw [writtenInExtChartAt_v]; exact hasDerivAt_id t)
    (by rw [extChartAt_target_eq, interior_univ]; exact mem_univ _)
  exact h

/-- An integral curve of `∂_c` through every point of the second copy: the second line. -/
theorem isMIntegralCurve_right : IsMIntegralCurve (fun t ↦ q (.inr t)) v := fun t ↦ by
  have h := hasMFDerivAt_extChartAt_symm_comp (I := 𝓘(ℝ, ℝ))
    (p := X.right ⟨0, le_rfl⟩) (v := v) (g := id) (t := t)
    (by rw [writtenInExtChartAt_v]; exact hasDerivAt_id t)
    (by rw [extChartAt_target_eq, interior_univ]; exact mem_univ _)
  exact h

/-- **Uniqueness of integral curves fails without `T2Space`**: the smooth field `∂_c` of the
branching line has two global integral curves which agree at time `-1` and differ at time `1`.
Every hypothesis of `isMIntegralCurveOn_eqOn_of_contMDiffAt` except `T2Space X` holds, on the
preconnected set `univ`. -/
theorem uniqueness_fails : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% v) ∧
    IsMIntegralCurveOn X.left v univ ∧ IsMIntegralCurveOn (fun t ↦ q (.inr t)) v univ ∧
    X.left (-1) = q (.inr (-1)) ∧ ¬ EqOn X.left (fun t ↦ q (.inr t)) univ := by
  refine ⟨contMDiff_v, isMIntegralCurve_left.isMIntegralCurveOn _,
    isMIntegralCurve_right.isMIntegralCurveOn _, (q_inr_of_neg (by norm_num)).symm,
    fun h ↦ ?_⟩
  have h1 : X.left 1 = q (.inr 1) := h (mem_univ (1 : ℝ))
  rw [q_inr_of_nonneg zero_le_one] at h1
  cases h1

end Counterexample.BranchingFlow
