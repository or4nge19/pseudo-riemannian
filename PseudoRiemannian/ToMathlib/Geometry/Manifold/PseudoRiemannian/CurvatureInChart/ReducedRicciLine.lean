/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Normed.Operator.Mul
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CurvatureInChart.ReducedRicci

/-! # Harmonic reduction on the real line

The intrinsic Ricci tensor vanishes on a line. In an arbitrary coordinate the reduced
operator records both the second derivative of the metric and the square of its first
derivative. This gives exact checks on the wave coefficient and the index convention.
-/

public section

open ContinuousLinearMap Module Filter
open scoped Topology ContDiff

namespace PseudoRiemannian

local notation "Form" => ℝ →L[ℝ] ℝ →L[ℝ] ℝ

open ContinuousLinearMap (apply_apply_eq_mul_mul_apply_one_one)

/-- On the line, inverse-metric contraction divides by the metric coefficient. -/
theorem contractInverseMetric_line (G T : Form) (hi : G.IsInvertible) :
    contractInverseMetric G T = T 1 1 / G 1 1 := by
  let b := Basis.singleton Unit ℝ
  have ho : G.toBilinForm.IsOrthoᵢ b := fun i j h ↦ (h (Subsingleton.elim i j)).elim
  rw [contractInverseMetric_eq_sum b, Fintype.sum_unique,
    coord_eq_smul_of_orthogonal b hi ho, G.inverse.map_smul, hi.inverse_apply_self]
  simp [b, Basis.singleton_apply, div_eq_inv_mul]
  rw [apply_apply_eq_mul_mul_apply_one_one T 1 ((G 1 1)⁻¹), one_mul]

/-- In one dimension the Riemann endomorphism has zero trace for every chart metric. -/
theorem ricciInChart_line (g : ℝ → Form) (x : ℝ) : ricciInChart g x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [apply_apply_eq_mul_mul_apply_one_one (ricciInChart g x), ricciInChart_apply,
    LinearMap.trace_eq_matrix_trace ℝ (Basis.singleton Unit ℝ), Matrix.trace, Fintype.sum_unique,
    Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [riemannInChartLM, Basis.singleton_apply]

/-- For a line element `f(x) dx²` the contravariant harmonic coordinate source is
`f′/(2 f²)`. -/
theorem waveGaugeVectorInChart_line {g : ℝ → Form} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hi : (g x).IsInvertible) :
    waveGaugeVectorInChart g x = deriv (fun y ↦ g y 1 1) x / (2 * (g x 1 1) ^ 2) := by
  have h := apply_christoffel hi (1 : ℝ) 1 1
  rw [apply_apply_eq_mul_mul_apply_one_one (g x), fderiv_apply₂ hg] at h
  change _ = (deriv (fun y ↦ g y 1 1) x + _ - _) / 2 at h
  have hn := hi.apply_one_one_ne_zero
  rw [waveGaugeVectorInChart, contractInverseMetric_line _ _ hi]
  field_simp [hn] at h ⊢
  nlinarith

/-- The sole component of harmonic-reduced Ricci in the coordinate of a line with metric
coefficient `f = g(1,1)` is `−f″/(2 f) + (f′/f)²`. -/
theorem reducedRicciInChart_line {g : ℝ → Form} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hi : (g x).IsInvertible) :
    let f := fun y ↦ g y 1 1
    reducedRicciInChart g x 1 1 = -(deriv (deriv f) x) / (2 * f x) + (deriv f x / f x) ^ 2 := by
  let f := fun y ↦ g y 1 1
  have hc : ContDiffAt ℝ 2 f x := (hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hf := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hd := ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hn : f x ≠ 0 := hi.apply_one_one_ne_zero
  have he : waveGaugeVectorInChart g =ᶠ[𝓝 x] fun y ↦ deriv f y / (2 * f y ^ 2) := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt.eventually hi.eventually_nhds]
      with y hy hyi
    exact waveGaugeVectorInChart_line (hy.differentiableAt (by norm_num)) hyi
  have hdiff := hd.div ((hf.pow 2).const_mul (2 : ℝ)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn))
  change HasDerivAt (fun y ↦ deriv f y / (2 * f y ^ 2)) _ x at hdiff
  dsimp only
  rw [reducedRicciInChart_apply, ricciInChart_line, apply_apply_eq_mul_mul_apply_one_one (g x)]
  change 0 - (deriv (waveGaugeVectorInChart g) x * 1 * f x +
    deriv (waveGaugeVectorInChart g) x * 1 * f x) / 2 = _
  rw [he.deriv_eq, hdiff.deriv]
  change _ = -(deriv (deriv f) x) / (2 * f x) + (deriv f x / f x) ^ 2
  simp only [Pi.pow_apply]
  field_simp [hn]
  ring

end PseudoRiemannian
