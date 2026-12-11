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
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.ODE.Spray`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
public section
open Set Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The flow of a quadratic spray on a prescribed time interval: for `Γ` of class `C^n`
(`1 ≤ n`) on an open `U ∋ z₀` and any `T > 0`, there are an open `V ∋ (z₀, 0)` and a map `Φ`,
jointly `C^n` on `(-T, T) × V`, such that `t ↦ Φ (t, q)` solves `z' = w`, `w' = -Γ(z)(w, w)` on
`(-T, T)` from `Φ (0, q) = q`, with position in `U`. It is the local flow of the spray, run at the
speed `c = ε / T` from the initial velocity divided by `c`. -/
theorem ContDiffOn.exists_contDiffOn_spray_flow {n : ℕ∞} (hn : 1 ≤ n)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ n Γ U)
    {z₀ : E} (hz₀ : z₀ ∈ U) {T : ℝ} (hT : 0 < T) :
    ∃ V : Set (E × E), IsOpen V ∧ (z₀, 0) ∈ V ∧ ∃ Φ : ℝ × (E × E) → E × E,
      ContDiffOn ℝ n Φ (Ioo (-T) T ×ˢ V) ∧ (∀ p ∈ Ioo (-T) T ×ˢ V, (Φ p).1 ∈ U) ∧
      (∀ q ∈ V, Φ (0, q) = q) ∧
      ∀ q ∈ V, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun t ↦ Φ (t, q))
        ((Φ (t, q)).2, -Γ (Φ (t, q)).1 (Φ (t, q)).2 (Φ (t, q)).2) t :=
  sorry

end
end
