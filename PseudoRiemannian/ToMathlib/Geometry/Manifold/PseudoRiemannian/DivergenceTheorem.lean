/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.DivergenceChart
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DivergenceChart

/-!
# The divergence theorem of a pseudo-Riemannian manifold

Let `M` be a boundaryless pseudo-Riemannian manifold of dimension `k + 1` and any signature, with
metric `g y = innerSL` the fibrewise pseudo-inner product, a `C¹` field of nondegenerate forms.
Its volume density is noether's `μ_g = Manifold.volumeDensity I g`, `b ↦ √|det g (bᵢ, bⱼ)|` on
tangent frames, with no orientation of `M`. This file identifies the Levi-Civita divergence
`div X = tr ∇X` (`CovariantDerivative.divergence`) with noether's divergence of the density,
`d̃ (i_X μ_g) = θ_X μ_g` (Bourbaki, *Variétés* 11.3.4), and so integrates it:

* `PseudoRiemannian.chartDensity_volumeDensity_innerSL`: on the chart target, the chart density
  of `μ_g` is `√|det G|`, `G = metricInChart I x₀` on the model basis `e = finBasisOfFinrankEq`:
  both read `⟪∂ᵢ, ∂ⱼ⟫` through the tangent coordinate change.
  `PseudoRiemannian.sqrt_abs_det_metricInChart_eq_abs_det_mul_chartDensity`: on any frame `b`,
  `√|det G_b| = |det_e b| · m` (the Gram law); the constant cancels in `D m / m`.
* `CovariantDerivative.IsLeviCivitaConnection.orientedDensity_divergence_volumeDensity`:
  **`d̃ (i_X μ_g) = div X • μ_g`** at every point where `X` is differentiable, for every
  orientation field: noether's chart formula `(D m (X̂) + tr (D X̂) m) / m` at the chart centre
  (`DifferentialForm.orientedDensity_divergence_eq_div_smul`) is the Levi-Civita divergence in
  the chart (`IsLeviCivitaConnection.divergence_eq_trace_fderiv_add_fderiv_sqrt_div`). This is
  the hypothesis `hdiv` of noether's divergence theorems, discharged.
* `CovariantDerivative.IsLeviCivitaConnection.densityIntegral_divergence_mul_volumeDensity_eq_zero`:
  **the divergence theorem**, `∫_M div X dvol_g = 0` for a `C¹` field of compact support.
* `CovariantDerivative.IsLeviCivitaConnection.densityIntegral_divergence_mul_volumeDensity_eq_flux`:
  **the divergence theorem with boundary**, `∫_A div X dvol_g` is the flux of `X` through the
  regular boundary of a region `A`, read along any admissible parametrization (noether's
  `DifferentialForm.densityIntegral_smul_eq_flux_of_divergence`).

**Hypotheses.**
* `I.Boundaryless`, `IsManifold I 2 M`: ROUTE (the Levi-Civita divergence in a chart, where
  `range I = univ` turns noether's `fderivWithin _ (range I)` into `fderiv`, and the chart formula
  of `d̃`). In the closed theorem the boundarylessness it supplies is FORCED (noether: `[0, ∞)`,
  `X = -φ ∂ₓ`).
* `T2Space M`, `MeasurableSpace E`, `BorelSpace E`: ROUTE (noether's density integral and Stokes).
* `IsContMDiffPseudoRiemannianBundle I 1`: the hypothesis of the Levi-Civita chart formula, and
  with nondegeneracy what makes the chart density of `μ_g` of class `C¹`
  (`Manifold.contDiffWithinAt_chartDensity_volumeDensity`; there nondegeneracy is FORCED,
  `g = y² dy²` on `ℝ` having chart density `|y|`).
* `X` differentiable at the point: the hypothesis of both chart formulas.
* `X` of class `C¹` and vanishing off a compact `K`: FORCED (noether's examples on `ℝ`, Euclidean
  metric: `X = tanh x ∂ₓ` has `∫ div X = 2`; a Cantor-function field).
* `finrank ℝ E = k + 1`: definition (a density is read on top-degree frames).
* The boundary data `hA … hbi` of the flux theorem: noether's, with its verdicts.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.3.4.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983): the divergence (after Definition 3.47) and the divergence theorem.
-/

open Bundle Set Filter Module PseudoRiemannian ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

public section

namespace PseudoRiemannian

variable [IsManifold I 1 M] {n : ℕ} [Fact (finrank ℝ E = n)] {x₀ : M} {z : E}

/-- **The chart density of the volume density is `√|det G|`**, `G` the metric in the chart on the
model basis: both read `⟪∂ᵢ, ∂ⱼ⟫` at `φ⁻¹ z`, the coordinate vectors being carried by the tangent
coordinate change (`TangentBundle.symmL_trivializationAt_eq_core`). -/
theorem chartDensity_volumeDensity_innerSL (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (Manifold.volumeDensity (n := n) I fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x₀ z =
      √|(Matrix.of fun i j ↦ metricInChart I x₀ z
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  simp only [Manifold.chartDensity, Manifold.volumeDensity, metricInChart_apply_of_mem_target hz,
    TangentBundle.symmL_trivializationAt_eq_core hy]
  congr 3
  ext i j
  exact PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) _ _

/-- **The Gram law in the chart**: on any frame `b` of the model space, `√|det G_b|` is the chart
density of the volume density times `|det_e b|`, `e` the model basis (`G_b = Pᵀ G_e P`). -/
theorem sqrt_abs_det_metricInChart_eq_abs_det_mul_chartDensity
    (hz : z ∈ (extChartAt I x₀).target) (b : Fin n → E) :
    √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det| =
      |(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).det b| *
        Manifold.chartDensity I (Manifold.volumeDensity (n := n) I fun y ↦
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x₀ z := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hG : LinearMap.toMatrix₂ e e (metricInChart I x₀ z).toLinearMap₁₂ =
      Matrix.of fun i j ↦ metricInChart I x₀ z (e i) (e j) := by
    ext i j
    simp
  rw [chartDensity_volumeDensity_innerSL hz]
  refine (congrArg (fun t : ℝ ↦ √|t|) (LinearMap.det_of_apply_eq
    (metricInChart I x₀ z).toLinearMap₁₂ e e b b)).trans ?_
  rw [hG, mul_right_comm, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_mul_self,
    Real.sqrt_mul_self_eq_abs]

end PseudoRiemannian

namespace CovariantDerivative.IsLeviCivitaConnection

variable [I.Boundaryless] [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] {X : Π x : M, TangentSpace I x}

/-- **The Levi-Civita divergence is the divergence of the volume density** (Bourbaki, *Variétés*
11.3.4), in every signature: `d̃ (i_X μ_g) = div X • μ_g` at a point where `X` is differentiable,
for every orientation field `o`. In the chart at `x` noether's formula
`(D m (X̂) + tr (D X̂) m) / m` is `tr (D X̂) + D m (X̂) / m` with `m = √|det G|`
(`chartDensity_volumeDensity_innerSL`), which is `div X`
(`divergence_eq_trace_fderiv_add_fderiv_sqrt_div`); `m ≠ 0` since `g` is nondegenerate. -/
theorem orientedDensity_divergence_volumeDensity (hcov : cov.IsLeviCivitaConnection)
    (o : M → Orientation ℝ E (Fin (k + 1))) {x : M} (hX : MDiffAt (T% X) x) :
    DifferentialForm.orientedDensity I o (fun y ↦ DifferentialForm.twistedExtDeriv I
        (fun y o' ↦ curryLeft (E := E) (F := ℝ) (DifferentialForm.ofDensity I
          (Manifold.volumeDensity (n := k + 1) I fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) y o') (X y))
          y (o y)) x =
      fun b ↦ cov.divergence X x * Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b := by
  set g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
    PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  have hnd : ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0 := fun v hv ↦
    PseudoInnerProductSpace.innerSL_nondegenerate v hv
  have hμd := (Manifold.contDiffWithinAt_chartDensity_volumeDensity (n := k + 1) I
    (contMDiff_innerSL I 1 E (TangentSpace I : M → Type _)).contMDiffAt hnd
    ).differentiableWithinAt one_ne_zero
  have hμx : Manifold.volumeDensity (n := k + 1) I g x e ≠ 0 :=
    (Manifold.volumeDensity_ne_zero_iff I g x e).2 ⟨e.linearIndependent, hnd⟩
  rw [DifferentialForm.orientedDensity_divergence_eq_div_smul I (Manifold.volumeDensity_comp I g)
    o hμd hX hμx]
  funext b
  rw [smul_eq_mul]
  congr 1
  have hev : Manifold.chartDensity I (Manifold.volumeDensity (n := k + 1) I g) x
      =ᶠ[𝓝 (extChartAt I x x)]
        fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x z (e i) (e j)).det| :=
    eventually_of_mem (extChartAt_target_mem_nhds x) fun _ hz ↦
      chartDensity_volumeDensity_innerSL hz
  have hμe : Manifold.volumeDensity (n := k + 1) I g x e =
      √|(Matrix.of fun i j ↦ metricInChart I x (extChartAt I x x) (e i) (e j)).det| :=
    (Manifold.chartDensity_extChartAt_self I _ x).symm.trans hev.eq_of_nhds
  rw [hμe] at hμx
  have hr : range I ∈ 𝓝 (extChartAt I x x) := by
    rw [I.range_eq_univ]
    exact univ_mem
  have hD : fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (X ·)
      (range I)) (range I) (extChartAt I x x) = fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
        (extChartAt I x).symm (X ·) (range I)) (extChartAt I x x) :=
    fderivWithin_of_mem_nhds hr
  rw [fderivWithin_of_mem_nhds hr, hD, hev.fderiv_eq, hev.eq_of_nhds, hμe,
    hcov.divergence_eq_trace_fderiv_add_fderiv_sqrt_div e (mem_chart_source H x) hX]
  field_simp
  rw [smul_eq_mul]
  ring

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- **The divergence theorem** (O'Neill; Bourbaki, *Variétés* 11.3.4), in every signature and
with no orientation of `M`: `∫_M div X dvol_g = 0` for a Levi-Civita connection and a field `X`
of class `C¹` vanishing off a compact set. noether's
`Manifold.densityIntegral_smul_volumeDensity_eq_zero_of_divergence` with its `hdiv` discharged by
`orientedDensity_divergence_volumeDensity`: `X` is differentiable on `K` and zero near any point
off the closed set `K`. -/
theorem densityIntegral_divergence_mul_volumeDensity_eq_zero (hcov : cov.IsLeviCivitaConnection)
    {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) :
    Manifold.densityIntegral I (fun x b ↦ cov.divergence X x *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) = 0 := by
  have hXd (x : M) : MDiffAt (T% X) x := by
    by_cases hx : x ∈ K
    · exact (hX x hx).mdifferentiableAt one_ne_zero
    · refine (mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type _)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hXK y hy]
      rfl
  exact Manifold.densityIntegral_smul_volumeDensity_eq_zero_of_divergence I hK hXK hX
    (fun _ _ ↦ (contMDiff_innerSL I 1 E (TangentSpace I : M → Type _)).contMDiffAt)
    (fun _ _ v hv ↦ PseudoInnerProductSpace.innerSL_nondegenerate v hv)
    (fun _ ↦ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation)
    (funext fun x ↦ hcov.orientedDensity_divergence_volumeDensity _ (hXd x))

open Classical in
/-- **The divergence theorem with boundary** (O'Neill; Bourbaki, *Variétés* 11.3.4), in every
signature and with no orientation of `M`: for a Levi-Civita connection, a field `X` of class `C¹`
on `A ∩ K` vanishing off the closed set `K`, and a region `A` with `A ∩ K` compact,
`∫_A div X dvol_g` is the flux of `X` through the regular boundary of `A`, read along any
admissible parametrization `f : M₀ → M` with outward orientation map `ĩ` (the hypotheses
`hA … hbi` of noether's `DifferentialForm.densityIntegral_divergence_eq_flux`). -/
theorem densityIntegral_divergence_mul_volumeDensity_eq_flux
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ 1 M₀] [Fact (finrank ℝ E₀ = k)]
    (hcov : cov.IsLeviCivitaConnection) {A K Z : Set M} (hK : IsClosed K) (hXK : ∀ x ∉ K, X x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hX : ∀ x ∈ A ∩ K, CMDiffAt 1 (T% X) x)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcover : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, MeasureTheory.Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hbi : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := ℝ)
        (DifferentialForm.ofDensity I (Manifold.volumeDensity (n := k + 1) I fun y ↦
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (ĩ y (o₀ y)))
        (X x)) y)) :
    Manifold.densityIntegral I (fun x b ↦ if x ∈ A then cov.divergence X x *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := ℝ)
          (DifferentialForm.ofDensity I (Manifold.volumeDensity (n := k + 1) I fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (ĩ y (o₀ y)))
          (X x)) y) := by
  have hXd (x : M) (hx : x ∈ A) : MDiffAt (T% X) x := by
    by_cases hxK : x ∈ K
    · exact (hX x ⟨hx, hxK⟩).mdifferentiableAt one_ne_zero
    · refine (mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type _)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      rw [hXK y hy]
      rfl
  exact DifferentialForm.densityIntegral_smul_eq_flux_of_divergence I hK
    (Manifold.volumeDensity_comp I _) hXK hA hc hZ hX
    (fun _ _ ↦ Manifold.contDiffWithinAt_chartDensity_volumeDensity I
      (contMDiff_innerSL I 1 E (TangentSpace I : M → Type _)).contMDiffAt
      fun v hv ↦ PseudoInnerProductSpace.innerSL_nondegenerate v hv)
    hf hfi hfr hcover hout
    (fun _ ↦ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation) o₀ hbi
    fun x hx ↦ hcov.orientedDensity_divergence_volumeDensity _ (hXd x hx)

end CovariantDerivative.IsLeviCivitaConnection
