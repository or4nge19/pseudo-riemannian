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
public import comparator.Challenge.ToMathlib.Geometry.Manifold.IntegralCurve.Flow
public import comparator.Challenge.ToMathlib.Geometry.Manifold.IntegralCurve.LocalFlow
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
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.FlowSmooth`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
open Set Function Filter
open scoped Manifold Topology ContDiff
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}
namespace IsMComplete
variable [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] {n : ℕ∞} [IsManifold I n M]

/-- **Joint smoothness of the flow map**, function form: `(t, x) ↦ φ_t x` is `C^n` on `ℝ × M`. -/
theorem contMDiff_uncurry_flow (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => hc.flow q.1 q.2) :=
  sorry

end IsMComplete
end
end
