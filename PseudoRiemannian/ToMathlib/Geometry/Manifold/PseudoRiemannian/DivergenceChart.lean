/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Christoffel.Trace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Coordinates
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Divergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The divergence in a chart

Let `M` be a boundaryless manifold, `φ = extChartAt I x₀` a chart, `x` a point of its source and
`z = φ x`. For a vector field `X` differentiable at `x`, let
`X̂ = VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I)` be its chart representative
(Mathlib's, that of `mlieBracket`). The divergence `div X = tr (∇X)`
(`CovariantDerivative.divergence`) reads in the chart as follows.

* For any connection on `TM`, `div X = tr (D X̂ z) + tr (u ↦ Γ(z)(u, X̂ z))`, `Γ` the connection
  coefficients (`CovariantDerivative.connectionCoeff`): the trace of `∇_u X = D X̂ (u) + Γ(u, X̂)`,
  the coordinate formula `div X = ∂_i X^i + Γ^i_{ij} X^j`.
* For a Levi-Civita connection, of any signature, with `G = metricInChart I x₀` read on a basis
  `b` of `E` and `m = √|det G|` the volume density in the chart,
  `div X = tr (D X̂ z) + D m (z) (X̂ z) / m z = tr (D (m • X̂) z) / m z`, the classical
  `div X = |g|^{-1/2} ∂_i (|g|^{1/2} X^i)`.

The Levi-Civita case is the general one with `Γ` the Christoffel symbols of the metric in the
chart (`CovariantDerivative.IsLeviCivitaConnection.connectionCoeff_eq_christoffel`), whose
contraction is the logarithmic derivative of `m` (`PseudoRiemannian.trace_christoffel_flip_eq_div`).
Since `tr (D (m • X̂)) = D m (X̂) + m tr (D X̂)`, it says that the Levi-Civita divergence is the
divergence of the volume density, `θ_X (m dx) = (X m + m div X) dx` (Bourbaki, *Variétés*
11.3.4, read in a chart).

## Main statements

* `CovariantDerivative.divergence_eq_trace_fderiv_add_trace_connectionCoeff`: **the divergence
  in a chart**, for any connection on `TM`.
* `CovariantDerivative.IsLeviCivitaConnection.divergence_eq_trace_fderiv_add_fderiv_sqrt_div`:
  **the Levi-Civita divergence in a chart**, `div X = tr (D X̂) + D m (X̂) / m`.
* `CovariantDerivative.IsLeviCivitaConnection.divergence_eq_trace_fderiv_sqrt_smul_div`: **the
  divergence of the volume density**, `div X = tr (D (m • X̂)) / m`.

## Implementation notes

The chart representative is Mathlib's `VectorField.mpullbackWithin`, which on the chart target is
the readout in `trivializationAt E (TangentSpace I) x₀` (`mpullbackWithin_extChartAt_symm_apply`) of
`CovariantDerivative.continuousLinearMapAt_apply_eq_connectionCoeff`; and `m` reads the metric on
frames as `√|det (g (b i) (b j))|`. These are the shapes of the chart formula of the divergence of a
density in noether (`DifferentialForm.chartDensity_divergence`), whose `fderivWithin _ (range I)` is
`fderiv` here since `range I = univ`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3 (Proposition 3.13; the divergence, after Definition 3.47).
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.3.4.
-/

open Bundle Set Filter ContinuousLinearMap PseudoRiemannian
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {x₀ x : M} {X : Π x : M, TangentSpace I x}

public section

namespace CovariantDerivative

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The divergence in a chart**, for any connection on `TM`: the trace of
`∇_u X = D X̂ (u) + Γ(u, X̂)` (`continuousLinearMapAt_apply_eq_connectionCoeff`), conjugated to
the model space by the tangent frame at `x₀`, is `tr (D X̂) + tr (u ↦ Γ(u, X̂))`, i.e.
`div X = ∂_i X^i + Γ^i_{ij} X^j`. No metric or torsion assumption. -/
theorem divergence_eq_trace_fderiv_add_trace_connectionCoeff
    (hx : x ∈ (chartAt H x₀).source) (hX : MDiffAt (T% X) x) :
    cov.divergence X x =
      LinearMap.trace ℝ E (fderiv ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I))
          (extChartAt I x₀ x)).toLinearMap +
      LinearMap.trace ℝ E ((cov.connectionCoeff x₀ (extChartAt I x₀ x)).flip
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I)
          (extChartAt I x₀ x))).toLinearMap := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  set eT := trivializationAt E (TangentSpace I) x₀
  set φ := extChartAt I x₀
  have hxT : x ∈ eT.baseSet := by simpa [eT] using hx
  have hev : VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) =ᶠ[𝓝 (φ x)]
      fun z ↦ eT.continuousLinearMapAt ℝ (φ.symm z) (X (φ.symm z)) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds
      (φ.map_source (by rwa [extChartAt_source]))] with z hz
    have hzs : φ.symm z ∈ (chartAt H x₀).source := by
      simpa [φ, extChartAt_source] using φ.map_target hz
    conv_lhs => rw [← φ.right_inv hz]
    exact mpullbackWithin_extChartAt_symm_apply I X hzs
  rw [hev.fderiv_eq, mpullbackWithin_extChartAt_symm_apply I X hx, divergence_apply,
    ← LinearMap.trace_conj' _ (eT.continuousLinearEquivAt ℝ x hxT).toLinearEquiv, ← map_add]
  congr 1
  refine LinearMap.ext fun w ↦ ?_
  have h := cov.continuousLinearMapAt_apply_eq_connectionCoeff hx hxT hX (eT.symmL ℝ x w)
  rw [eT.continuousLinearMapAt_symmL hxT] at h
  rw [LinearEquiv.conj_apply_apply, ← ContinuousLinearEquiv.toLinearEquiv_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
    Trivialization.coe_continuousLinearEquivAt_eq, Trivialization.symm_continuousLinearEquivAt_eq,
    LinearMap.add_apply]
  simp only [coe_coe, flip_apply]
  exact h

end CovariantDerivative

namespace CovariantDerivative.IsLeviCivitaConnection

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)

/-- **The Levi-Civita divergence in a chart**, in every signature:
`div X = tr (D X̂) + D m (X̂) / m` with `m = √|det G|` the volume density of the metric in the
chart, read on any basis `b`. The Christoffel symbols contract to `D m / m`
(`trace_christoffel_flip_eq_div`). -/
theorem divergence_eq_trace_fderiv_add_fderiv_sqrt_div (hcov : cov.IsLeviCivitaConnection)
    (hx : x ∈ (chartAt H x₀).source) (hX : MDiffAt (T% X) x) :
    cov.divergence X x =
      LinearMap.trace ℝ E (fderiv ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I))
          (extChartAt I x₀ x)).toLinearMap +
      fderiv ℝ (fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det|)
          (extChartAt I x₀ x)
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I)
            (extChartAt I x₀ x)) /
        √|(Matrix.of fun i j ↦ metricInChart I x₀ (extChartAt I x₀ x) (b i) (b j)).det| := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  have hopen := isOpen_extChartAt_target (I := I) x₀
  have hG : DifferentiableAt ℝ (metricInChart I x₀) (extChartAt I x₀ x) :=
    ((contDiffOn_metricInChart (n := 1) x₀).differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds hz)
  have hsymm : ∀ᶠ y in 𝓝 (extChartAt I x₀ x), ∀ u v,
      metricInChart I x₀ y u v = metricInChart I x₀ y v u := by
    filter_upwards [hopen.mem_nhds hz] with y hy using metricInChart_comm hy
  rw [cov.divergence_eq_trace_fderiv_add_trace_connectionCoeff hx hX,
    hcov.connectionCoeff_eq_christoffel hz]
  exact congrArg (_ + ·) (trace_christoffel_flip_eq_div b hG hsymm _)

/-- **The divergence of the volume density** (Bourbaki, *Variétés* 11.3.4, in a chart), in every
signature: `div X = tr (D (m • X̂)) / m`, i.e. `div X = |g|^{-1/2} ∂_i (|g|^{1/2} X^i)`, by the
Leibniz rule `tr (D (m • X̂)) = m tr (D X̂) + D m (X̂)`; `m ≠ 0` since the metric is
nondegenerate. -/
theorem divergence_eq_trace_fderiv_sqrt_smul_div (hcov : cov.IsLeviCivitaConnection)
    (hx : x ∈ (chartAt H x₀).source) (hX : MDiffAt (T% X) x) :
    cov.divergence X x =
      LinearMap.trace ℝ E (fderiv ℝ
        (fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det| •
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I) z : E))
          (extChartAt I x₀ x)).toLinearMap /
        √|(Matrix.of fun i j ↦ metricInChart I x₀ (extChartAt I x₀ x) (b i) (b j)).det| := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  rw [hcov.divergence_eq_trace_fderiv_add_fderiv_sqrt_div b hx hX]
  set eT := trivializationAt E (TangentSpace I) x₀
  set φ := extChartAt I x₀
  have hxs : x ∈ φ.source := by rwa [extChartAt_source]
  have hxT : x ∈ eT.baseSet := by simpa [eT] using hx
  have hz : φ x ∈ φ.target := φ.map_source hxs
  have hopen := isOpen_extChartAt_target (I := I) x₀
  have hG : DifferentiableAt ℝ (metricInChart I x₀) (φ x) :=
    ((contDiffOn_metricInChart (n := 1) x₀).differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds hz)
  have hm := differentiableAt_sqrt_abs_det_gram b hG (isInvertible_metricInChart hz)
  have hm0 : √|(Matrix.of fun i j ↦ metricInChart I x₀ (φ x) (b i) (b j)).det| ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 ((det_gram_ne_zero_iff b).2 (isInvertible_metricInChart hz)))).ne'
  have hev : VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) =ᶠ[𝓝 (φ x)]
      fun z ↦ eT.continuousLinearMapAt ℝ (φ.symm z) (X (φ.symm z)) := by
    filter_upwards [hopen.mem_nhds hz] with z hz'
    have hzs : φ.symm z ∈ (chartAt H x₀).source := by
      simpa [φ, extChartAt_source] using φ.map_target hz'
    conv_lhs => rw [← φ.right_inv hz']
    exact mpullbackWithin_extChartAt_symm_apply I X hzs
  have hXd : DifferentiableAt ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I))
      (φ x) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hsymm : MDiffAt φ.symm (φ x) :=
      ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
        (hopen.mem_nhds hz)).mdifferentiableAt one_ne_zero
    have hr : MDiffAt (fun y ↦ eT.continuousLinearMapAt ℝ y (X y)) (φ.symm (φ x)) := by
      rw [φ.left_inv hxs]
      exact eT.mdifferentiableAt_continuousLinearMapAt_section hxT hX
    exact mdifferentiableAt_iff_differentiableAt.mp (hr.comp (φ x) hsymm)
  have hD : fderiv ℝ (fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det| •
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) z : E)) (φ x) =
      √|(Matrix.of fun i j ↦ metricInChart I x₀ (φ x) (b i) (b j)).det| •
        fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I)) (φ x) +
      (fderiv ℝ (fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det|)
        (φ x)).smulRight (M₂ := E)
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) (φ x)) :=
    fderiv_fun_smul hm hXd
  have htr : LinearMap.trace ℝ E ((fderiv ℝ
      (fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det|) (φ x)).smulRight
        (M₂ := E) (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) (φ x))).toLinearMap =
      fderiv ℝ (fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det|) (φ x)
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) (φ x)) :=
    LinearMap.trace_smulRight _ _
  rw [hD, toLinearMap_add, toLinearMap_smul, map_add, map_smul, htr, smul_eq_mul]
  field_simp

end CovariantDerivative.IsLeviCivitaConnection
