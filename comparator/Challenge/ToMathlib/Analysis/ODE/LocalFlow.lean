/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import comparator.Challenge.ToMathlib.Analysis.Calculus.Nemytskii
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
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.ODE.LocalFlow`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
public section
open Function Set Filter Topology ContinuousMap Metric
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {U : Set E}
open ODE

/-- The smooth local flow of a `C^n` vector field (`1 ≤ n ≤ ∞`) on an open subset `U` of a
Banach space: near `x₀ ∈ U` there are `ε > 0`, an open `V ∋ x₀` and `F : ℝ × E → E`, jointly `C^n`
on `(-ε, ε) × V` with values in `U`, with `F (0, x) = x` and `t ↦ F (t, x)` an integral curve of
`f` on `(-ε, ε)` for `x ∈ V`. The proof applies Robbin's implicit-function solution map to the
time-rescaling suspension `(s, x) ↦ (0, s • f x)`, whose initial coordinate `s` is the time. -/
theorem ContDiffOn.exists_contDiffOn_isIntegralCurveOn {n : ℕ∞} (hn : 1 ≤ n) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ ∃ F : ℝ × E → E,
      ContDiffOn ℝ n F (Ioo (-ε) ε ×ˢ V) ∧ MapsTo F (Ioo (-ε) ε ×ˢ V) U ∧
      (∀ x ∈ V, F (0, x) = x) ∧
      ∀ x ∈ V, IsIntegralCurveOn (fun t ↦ F (t, x)) (fun _ ↦ f) (Ioo (-ε) ε) :=
  sorry

end
end
