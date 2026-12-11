/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.ODE.Gronwall`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
public section
open Set MeasureTheory Filter
open scoped Topology Interval

/-- Inhomogeneous Grönwall inequality with time-dependent integrable coefficients, an
almost-everywhere differential inequality in the interior, and continuous endpoint data. -/
theorem norm_le_exp_integral_mul_add_integral_of_norm_deriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {k q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hk : IntervalIntegrable k volume a b) (hq : IntervalIntegrable q volume a b)
    (hB : ∀ᵐ t, t ∈ Ioo a b → ‖deriv f t‖ ≤ k t * ‖f t‖ + q t) :
    ‖f b‖ ≤ Real.exp (∫ t in a..b, k t) * (‖f a‖ +
      ∫ t in a..b, Real.exp (-(∫ u in a..t, k u)) * q t) :=
  sorry

end
end
