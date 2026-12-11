/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import comparator.Challenge.ToMathlib.Analysis.Calculus.Nemytskii
public import comparator.Challenge.ToMathlib.Analysis.ODE.LocalFlow
public import comparator.Challenge.ToMathlib.Analysis.ODE.PicardFunctional
public import comparator.Challenge.ToMathlib.Analysis.ODE.VolterraOperator
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.LocalFlow`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
public section
open Set Function Filter
open scoped Manifold Topology ContDiff
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

/-- **The smooth local flow of a vector field** of class `C^n` (`1 ≤ n ≤ ∞`) near `x₀`, on a
boundaryless manifold modelled on a Banach space: there are `ε > 0`, an open `U ∋ x₀` and
`F : ℝ × M → M`, `C^n` on `(-ε, ε) × U`, with `F (0, ·) = id` and `t ↦ F (t, y)` an integral curve
of `v` on `(-ε, ε)` for every `y ∈ U`. The chart transfer of the model-space flow of the chart
field; no completeness is assumed. -/
theorem exists_contMDiffOn_isMIntegralCurveOn [CompleteSpace E] [BoundarylessManifold I M]
    {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {x₀ : M}
    (hv : ∀ᶠ y in 𝓝 x₀, CMDiffAt n (T% v) y) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ F : ℝ × M → M,
      ContMDiffOn (𝓘(ℝ).prod I) I n F (Ioo (-ε) ε ×ˢ U) ∧ (∀ y, F (0, y) = y) ∧
      ∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, y)) v (Ioo (-ε) ε) :=
  sorry

end
end
