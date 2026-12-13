/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Parallel
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

/-!
# Parallel sections on a disconnected parameter set

On the parameter set `{0, 1}` both parameters are isolated, so every section along the identity
of `ℝ` is parallel within `{0, 1}` for the trivial connection of the trivial line bundle. The zero
section and the section `t ↦ t` agree at `0` and not at `1`: the interval hypothesis of the
uniqueness theorem `CovariantDerivative.IsParallelOn.eqOn` is forced, the components of a
disconnected parameter set carrying independent constants.

## Main statements

* `Counterexample.ParallelDisconnected.isParallelOn_zero_one`: every section is parallel within
  `{0, 1}`.
* `Counterexample.ParallelDisconnected.exists_isParallelOn_ne`: two parallel sections agreeing at
  `0` and not at `1`.
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold Topology

namespace Counterexample.ParallelDisconnected

/-- The points of `{0, 1}` are isolated. -/
theorem not_accPt_zero_one {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ¬AccPt t (𝓟 ({0, 1} : Set ℝ)) := by
  rw [accPt_iff_nhds]
  push Not
  refine ⟨Metric.ball t (1 / 2), Metric.ball_mem_nhds t (by norm_num), fun y hy ↦ ?_⟩
  obtain ⟨hyb, hy01⟩ := hy
  rw [Metric.mem_ball, Real.dist_eq] at hyb
  rcases ht with rfl | rfl <;> rcases hy01 with rfl | rfl <;> first | rfl | norm_num at hyb

/-- Every section along the identity is parallel within `{0, 1}` for the trivial connection. -/
theorem isParallelOn_zero_one (X : Π t : ℝ, Bundle.Trivial ℝ ℝ (id t)) :
    (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).IsParallelOn id {0, 1} X :=
  ⟨fun _ ht ↦ mdifferentiableWithinAt_of_not_accPt (not_accPt_zero_one ht),
    fun _ ht ↦ CovariantDerivative.covDerivWithin_zero_of_not_accPt _ (not_accPt_zero_one ht)⟩

/-- **Uniqueness of parallel sections fails on a disconnected parameter set**: within `{0, 1}`,
the zero section and the section `t ↦ t` are parallel and agree at `0`, not at `1`. -/
theorem exists_isParallelOn_ne :
    ∃ X Y : Π t : ℝ, Bundle.Trivial ℝ ℝ (id t),
      (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).IsParallelOn id {0, 1} X ∧
      (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).IsParallelOn id {0, 1} Y ∧ X 0 = Y 0 ∧
        X 1 ≠ Y 1 :=
  ⟨0, fun t ↦ (t : ℝ), isParallelOn_zero_one _, isParallelOn_zero_one _, rfl,
    zero_ne_one (α := ℝ)⟩

end Counterexample.ParallelDisconnected
