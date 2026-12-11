/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinHilbert
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ScalarCurvatureAdjoint

/-!
# The first variation of the weighted Einstein–Hilbert action

Let `g` be a `C³` pseudo-Riemannian metric of any signature on a smooth boundaryless manifold `M`
of dimension `k + 1`, `∇` a Levi-Civita connection, `Λ` a constant, `φ` a `C²` function (the
weight, with no support condition) and `dvol` noether's volume density. Along `gₛ = g + s h` and
`φₛ = φ + s ψ`, with `h` a symmetric `C³` field of bilinear forms and `ψ` a continuous function,
both vanishing off a compact set, this file proves for the relative action
`d/ds ∫ (φₛ (scal_{gₛ} - 2Λ) dvol_{gₛ} - φ (scal_g - 2Λ) dvol_g) = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`,
`G` the Einstein tensor, with no condition on `φ` or `g` at infinity; the same formula is the
variation of `∫ φₛ (scal_{gₛ} - 2Λ) dvol_{gₛ}` when `φ (scal - 2Λ) dvol_g` is integrable. For
`φ = 1`, `ψ = 0`,
`Λ = 0` it is Hilbert's variation (`hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity`);
in dimension two `G = 0` and the operator is the dilaton operator of Jackiw–Teitelboim gravity.

* `PseudoRiemannian.contDiffAt_sqrt_abs_det_add_smul`,
  `contDiffAt_scalarCurvatureInChart_sub_mul_sqrt_abs_det_add_smul`: in a chart the volume
  `√|det (G + s H)|` and the integrand `(scal(G + s H) - c) √|det (G + s H)|` are jointly `C¹`.
* `ContDiffAt.exists_eventually_abs_add_mul_mul_sub_le`: a jointly `C¹` integrand, weighted by
  `Φ + s Ψ` with `Φ`, `Ψ` continuous, has increments `O(|s|)` uniformly near `(0, z₀)`.
* `PseudoRiemannian.chartDensity_volumeDensity_eq_formInChart`: the chart density of the volume
  density of any field of forms is `√|det g_c|` (`g_c = formInChart`).
* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`: **the first
  variation of the relative weighted volume**, `d/ds ∫ f (dvol_{g + s h} - dvol_g) = ∫ ½ f tr_g h
  dvol_g` at `s = 0`, for a `C¹` metric, a continuous weight `f` and a `C¹` field `h` vanishing off
  a compact set (the cosmological term of the action, and the variation of the volume);
  `hasDerivAt_densityIntegral_mul_volumeDensity_add_smul` for `∫ f dvol_{g + s h}` when `f dvol_g`
  is integrable.
* `PseudoRiemannian.contDiffAt_trace_inverse_comp_family`: in coordinates `tr (G⁻¹ A)` and
  `tr (G⁻¹ A G⁻¹ A)` (the readouts of `tr_g h` and `|h|²_g`) are `C^m` in families, `G` invertible.
* `PseudoRiemannian.contDiffAt_chartDensity_mul_volumeDensity_family`: the chart readout
  `F √|det G|` of `f_p dvol_{g p}` is `C^m` in `(p, z)` when the readouts `F`, `G` of `f_p`, `g p`
  are.
* `PseudoRiemannian.densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity`:
  **differentiation under the density integral for `C¹` chart readouts**,
  `d/ds ∫ ρ s = ∫ ∂ₛ ρ s` at `s = 0`, for densities `ρ s` equal to `ρ 0` off a compact set whose
  readouts `(s, z) ↦ chartDensity (ρ s) x₀ z` are `C¹`: the integrand may vary with `s` in any
  smooth way, e.g. `f_s = Ψ(g + s h, k)` read with the inverse of `g + s h`.
* `IsLeviCivitaConnection.continuous_scalarCurvature`: the scalar curvature of a `C³` metric is
  continuous (`continuous_scalarCurvature_of_two` for `C²`, `EinsteinHilbert.lean`).
* `hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two`
  (namespace `IsLeviCivitaConnection`): **the first variation of the relative weighted
  Einstein–Hilbert action** at the textbook `C²` regularity;
  `hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity` (`C³`) and
  `…_of_two` (`C²`) for the action itself when it is integrable.

**Route.** As for Hilbert's variation (`EinsteinHilbert.lean`): in the chart at a point the
integrand reads `(Φ + s Ψ)(z) · (scal(G + s H)(z) - 2Λ) √|det (G + s H)(z)|`, whose increments
are `O(|s|) √|det G|` near `(0, z₀)`; compactness gives the dominating density, and
differentiation under noether's integral
(`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`) reduces to the pointwise variation
`ψ (scal - 2Λ) + φ (-⟨G, h⟩ + div div h - Δ tr_g h) - Λ φ tr_g h`, the product of
`hasDerivAt_scalarCurvature_mul_volumeDensity` and
`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`.
Green's formula for the linearized scalar curvature
(`densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`) moves the
two derivatives onto `φ`: `∫ φ (div div h - Δ tr_g h) = ∫ ⟨h, Hess φ - (Δ φ) g⟩`.

**Hypotheses** of the relative volume variation.
* `I.Boundaryless`: ROUTE (open chart targets).
* `IsManifold I 2 M`, the metric and `h` of class `C¹`: ROUTE (the chart volume
  `√|det (G + s H)|` is then `C¹` in `(s, z)`).
* `h` vanishing off a compact set: FORCED (flat `ℝ`, `f = (1 + |x|³)⁻¹`, `h = x² dx²`: the relative
  volume `∫ f (√(1 + s x²) - 1) dx` is at least `(s / 6) log (1 / s)` for small `s > 0`, so it is
  not differentiable at `0`, while `∫ ½ f tr_g h dvol_g` is the junk `0`).
* `f` continuous: ROUTE (the chart readout).
* No integrability of `f dvol_g` is asked. For `∫ f dvol_{g + s h}` itself
  (`hasDerivAt_densityIntegral_mul_volumeDensity_add_smul`) it is FORCED (flat `ℝ`, `f = 1`, `h` a
  bump times `dx²`: every `∫ f dvol_{g + s h}` is the junk `0`, while
  `∫ ½ f tr_g h dvol_g = ½ ∫ h(∂ₓ, ∂ₓ) dx ≠ 0`).

**Hypotheses** of the `C¹`-readout derivative.
* The `|det|` law: ROUTE (as for noether's derivative theorem).
* `ρ s = ρ 0` off a compact `K`: FORCED (flat `ℝ`, `ρ s = (1 + x²)⁻¹ √|1 + s x²| dx`: the readouts
  are `C¹` everywhere, `∫ ρ s` is the junk `0` for `s ≠ 0` and `π` at `0`).
* `ρ 0` integrable: FORCED (flat `ℝ`, `ρ s = (1 + s χ) dx`, `χ` a bump: every `∫ ρ s` is the junk
  `0`, while `∫ ∂ₛ ρ = ∫ χ dx ≠ 0`).
* `ρ s` chart-continuous at the points of `K` for `s` near `0`: ROUTE (measurability of the
  increments; it follows from the `C¹` readouts through a chart change, not derived here).
* `C¹` readouts at `(0, φ x₀)`, `x₀ ∈ K`: ROUTE (they give the domination `O(|s|) dvol_g`; a
  Lipschitz bound in `s`, uniform near each point of `K`, would do).
* The metric, continuous: ROUTE (the reference density `dvol_g` of the domination; any signature,
  no orientation).

**Hypotheses** of the chart readout of `f_p dvol_{g p}`: `I.Boundaryless`: ROUTE (the readout
identity holds on the chart target, a neighbourhood of `φ x₀`); `G (p₀, φ x₀)` invertible:
FORCED (`g p = p dx²` on `ℝ`, `f = 1`, `p₀ = 0`: the readout `√|p|` is not `C¹`).

**Hypotheses** of the relative integral theorem.
* `I.Boundaryless`, `IsManifold I 3 M` (`IsManifold I ∞ M` in the `C³` corollary), the metric and
  `h` of class `C²` (`…_of_two`; `C³` in the corollary of the same name without suffix), `h`
  vanishing off a compact set, the family `gₛ`, `∇ˢ`: as for Hilbert's variation, with the verdicts
  there (boundary flux on a half-space; flux at infinity on flat `ℝ³`).
* `ψ` vanishing off the compact set: FORCED (flat `ℝ²`, `Λ = 1`, `φ = 1`, `ψ = 1`, `h = χ g` for a
  bump `χ ≥ 0`, `χ ≠ 0`: off the support of `χ` the relative integrand is `-2 s dvol`, so every
  relative action with `s ≠ 0` is the junk `0`, while the formula gives `-2 ∫ χ dvol ≠ 0`).
  `ψ` continuous: ROUTE (the chart readout; for a non-measurable `ψ` the same jump occurs).
* `φ` of class `C²`: ROUTE (Green's formula needs `grad φ` of class `C¹` and the classical
  Hessian); the weight carries no support condition.
* No integrability of `φ (scal - 2Λ) dvol_g` is asked. For the action itself
  (`hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two`) it is
  FORCED (hyperbolic plane, `φ = 1`, `Λ = 1`: `φ (scal - 2Λ) = -4` is not integrable, nor is any
  compactly supported perturbation of it, so every action is the junk `0`, while
  `∫ ψ (scal - 2Λ) dvol = -4 ∫ ψ dvol ≠ 0` for a bump `ψ ≥ 0`, `h = 0`); there the relative
  action is `-4 s ∫ ψ dvol`, as the relative formula says.
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

/-! ### Weighted increments of a `C¹` integrand -/

section Increment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weighted increments of a `C¹` integrand are `O(|s|)`**: for `F` jointly `C¹` at `(0, z₀)`,
weights `Φ`, `Ψ` continuous at `z₀` and `D` continuous at `z₀` with `D z₀ > 0`, the increment
`(Φ + s Ψ)(z) F(s, z) - Φ(z) F(0, z)` is bounded by `C |s| D(z)` uniformly for `(s, z)` near
`(0, z₀)`: `F` is Lipschitz near `(0, z₀)` and `Φ`, `Ψ`, `F` are bounded there. -/
theorem ContDiffAt.exists_eventually_abs_add_mul_mul_sub_le {F : ℝ × E → ℝ} {Φ Ψ D : E → ℝ}
    {z₀ : E} (hF : ContDiffAt ℝ 1 F (0, z₀)) (hΦ : ContinuousAt Φ z₀) (hΨ : ContinuousAt Ψ z₀)
    (hD : ContinuousAt D z₀) (hD0 : 0 < D z₀) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 (0, z₀),
      |(Φ p.2 + p.1 * Ψ p.2) * F p - (Φ p.2 + 0 * Ψ p.2) * F (0, p.2)| ≤ C * |p.1| * D p.2 := by
  obtain ⟨L, t, ht, hL⟩ := hF.exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  set a := |Φ z₀| + 1
  set c := |Ψ z₀| + 1
  set f := |F (0, z₀)| + 1
  have hΦb : ∀ᶠ z in 𝓝 z₀, |Φ z| ≤ a :=
    (hΦ.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hΨb : ∀ᶠ z in 𝓝 z₀, |Ψ z| ≤ c :=
    (hΨ.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hFb : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), |F p| ≤ f :=
    (hF.continuousAt.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hDev : ∀ᶠ z in 𝓝 z₀, D z₀ / 2 ≤ D z :=
    (hD.eventually (eventually_gt_nhds (half_lt_self hD0))).mono fun _ hz ↦ hz.le
  have hsnd := continuous_snd.continuousAt (x := ((0 : ℝ), z₀))
  refine ⟨2 * (a * L + c * f) / D z₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), z₀) hε, hsnd.eventually hΦb,
    hsnd.eventually hΨb, hFb, hsnd.eventually hDev] with p hp hpΦ hpΨ hpF hpD
  have hp0 : ((0 : ℝ), p.2) ∈ Metric.ball ((0 : ℝ), z₀) ε := by
    rw [Metric.mem_ball, Prod.dist_eq] at hp ⊢
    exact lt_of_le_of_lt (max_le (by simp [dist_self]) (le_max_right _ _)) hp
  have hLd := hL.dist_le_mul p (hεt hp) ((0 : ℝ), p.2) (hεt hp0)
  have hdist : Dist.dist p ((0 : ℝ), p.2) = |p.1| := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_eq_left (abs_nonneg _)
  rw [hdist, Real.dist_eq] at hLd
  have ha : 0 ≤ a := by positivity
  have hc : 0 ≤ c := by positivity
  have hf : 0 ≤ f := by positivity
  have hs : 0 ≤ |p.1| := abs_nonneg _
  have key : |(Φ p.2 + p.1 * Ψ p.2) * F p - (Φ p.2 + 0 * Ψ p.2) * F (0, p.2)| ≤
      (a * L + c * f) * |p.1| := by
    have he : (Φ p.2 + p.1 * Ψ p.2) * F p - (Φ p.2 + 0 * Ψ p.2) * F (0, p.2) =
        Φ p.2 * (F p - F (0, p.2)) + p.1 * (Ψ p.2 * F p) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |Φ p.2| * |F p - F (0, p.2)| ≤ a * (L * |p.1|) :=
      mul_le_mul hpΦ hLd (abs_nonneg _) ha
    have h2 : |p.1| * (|Ψ p.2| * |F p|) ≤ |p.1| * (c * f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hpΨ hpF (abs_nonneg _) hc) hs
    nlinarith
  have h1 : 1 ≤ 2 / D z₀ * D p.2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
    linarith
  calc _ ≤ (a * L + c * f) * |p.1| := key
    _ = (a * L + c * f) * |p.1| * 1 := (mul_one _).symm
    _ ≤ (a * L + c * f) * |p.1| * (2 / D z₀ * D p.2) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hs)
    _ = 2 * (a * L + c * f) / D z₀ * |p.1| * D p.2 := by ring

end Increment

namespace PseudoRiemannian

/-! ### The volume and the cosmological integrand in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The chart volume of a linear family is `C¹`**: for fields of forms `G`, `H` of class `C¹` at
`z₁` and `G z₁ + s₁ H z₁` invertible, `(s, z) ↦ √|det (G + s H)(z)|` (Gram determinant on any
basis `e`) is `C¹` at `(s₁, z₁)`. -/
theorem contDiffAt_sqrt_abs_det_add_smul {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ} {s₁ : ℝ} {z₁ : E}
    (hG : ContDiffAt ℝ 1 G z₁) (hH : ContDiffAt ℝ 1 Hf z₁)
    (hinv : (G z₁ + s₁ • Hf z₁).IsInvertible) {n : ℕ} (e : Basis (Fin n) ℝ E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) (s₁, z₁) := by
  have hGp := contDiffAt_add_smul_family (s₁ := s₁) hG hH
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      (Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det) (s₁, z₁) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦ ((hGp.clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ (G z₁ + s₁ • Hf z₁) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  exact h2

/-- **The cosmological Einstein–Hilbert integrand of a linear family in a chart is `C¹`**: for
fields of forms `G`, `H` of class `C³` on an open set `U`, `G z₁ + s₁ H z₁` invertible and a
constant `c`, `(s, z) ↦ (scal(G + s H)(z) - c) · √|det (G + s H)(z)|` is `C¹` at `(s₁, z₁)`. -/
theorem contDiffAt_scalarCurvatureInChart_sub_mul_sqrt_abs_det_add_smul
    {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U)
    (hH : ContDiffOn ℝ 3 Hf U) {s₁ : ℝ} {z₁ : E} (hz₁ : z₁ ∈ U)
    (hinv : (G z₁ + s₁ • Hf z₁).IsInvertible) (c : ℝ) {n : ℕ} (e : Basis (Fin n) ℝ E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      (scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 - c) *
        √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) (s₁, z₁) := by
  have h1 := contDiffAt_scalarCurvatureInChart_mul_sqrt_abs_det_add_smul hU hG hH hz₁ hinv e
  have h2 := contDiffAt_sqrt_abs_det_add_smul (((hG.contDiffAt (hU.mem_nhds hz₁)).of_le
    (by norm_num))) ((hH.contDiffAt (hU.mem_nhds hz₁)).of_le (by norm_num)) hinv e
  refine (h1.sub (h2.const_smul c)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- **Metric traces of families are smooth in coordinates**: for families of forms `G`, `A` of
class `C^m` at `y₀` with `G y₀` invertible, `tr (G⁻¹ A)` and `tr (G⁻¹ A G⁻¹ A)` (the readouts of
`tr_g h` and `|h|²_g`, `metricTrace_eq_trace_inChart`, `metricNormSq_eq_trace_inChart`) are `C^m`
at `y₀`: inversion is smooth on invertible maps. -/
theorem contDiffAt_trace_inverse_comp_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G A : P → E →L[ℝ] E →L[ℝ] ℝ} {y₀ : P} {m : ℕ∞ω} (hG : ContDiffAt ℝ m G y₀)
    (hA : ContDiffAt ℝ m A y₀) (hinv : (G y₀).IsInvertible) :
    ContDiffAt ℝ m (fun y ↦ LinearMap.trace ℝ E (((G y).inverse).comp (A y)).toLinearMap) y₀ ∧
      ContDiffAt ℝ m (fun y ↦ LinearMap.trace ℝ E
        ((((G y).inverse).comp (A y)).comp (((G y).inverse).comp (A y))).toLinearMap) y₀ := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hB : ContDiffAt ℝ m (fun y ↦ ((G y).inverse).comp (A y)) y₀ :=
    (hinv.contDiffAt_map_inverse.comp y₀ hG).clm_comp hA
  exact ⟨traceCLM'.contDiff.contDiffAt.comp y₀ hB,
    traceCLM'.contDiff.contDiffAt.comp y₀ (hB.clm_comp hB)⟩

end Chart

section VolumeChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The volume density of a field of forms in a chart**: on the chart target its chart density
is `√|det g_c|`, `g_c = formInChart x₀ g` on the model basis; no symmetry or nondegeneracy. -/
theorem chartDensity_volumeDensity_eq_formInChart {n : ℕ} [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x₀ z =
      √|(Matrix.of fun i j ↦ formInChart x₀ g z
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have h := formInChart_apply (h := g) hy
  rw [(extChartAt I x₀).right_inv hz] at h
  simp only [Manifold.chartDensity, Manifold.volumeDensity, h,
    TangentBundle.symmL_trivializationAt_eq_core hy]
  rfl

end VolumeChart

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **The first variation of the relative weighted volume**, in every signature, with no
orientation and no integrability of `f dvol_g`: for a `C¹` metric `g` on a boundaryless manifold,
a continuous weight `f` and a `C¹` field of forms `h` vanishing off a compact set,
`d/ds ∫ f (dvol_{g + s h} - dvol_g) = ∫ ½ f tr_g h dvol_g` at `s = 0`. In the chart at a point
the integrand is `f(z) √|det (G + s H)(z)|`, jointly `C¹` in the second factor, so its increments
are `O(|s|) √|det G|` and vanish off the compact set; compactness gives the dominating density,
and the pointwise derivative is Jacobi's formula
(`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`). No symmetry of `h` is used. -/
theorem hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) {f : M → ℝ} (hf : Continuous f) :
    HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x b ↦ f x *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ (flatEquiv (TangentSpace I y) :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b - f x *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b))
      (Manifold.densityIntegral I (fun x b ↦ 2⁻¹ * f x * metricTrace (h x) *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b)) 0 := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1) with he
  set g₀ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y) with hg₀
  have hflat : (fun y ↦ (flatEquiv (TangentSpace I y) :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) = g₀ := funext fun y ↦ coe_flatEquiv
  have hlaw (c : M → ℝ) (g' : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
      ∀ x (L : E →L[ℝ] E) b, c x * Manifold.volumeDensity (n := k + 1) I g' x (⇑L ∘ b) =
        |L.det| • (c x * Manifold.volumeDensity (n := k + 1) I g' x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  set vol : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ :=
    Manifold.volumeDensity (n := k + 1) I g₀ with hvol
  set ρ : ℝ → Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun s x b ↦
    f x * Manifold.volumeDensity (n := k + 1) I (fun y ↦ (flatEquiv (TangentSpace I y) :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b with hρ_def
  have hρg (s : ℝ) : ρ s = fun x b ↦
      f x * Manifold.volumeDensity (n := k + 1) I (fun y ↦ g₀ y + s • h y) x b := by
    rw [← hflat]
  have hρlaw (s : ℝ) : ∀ x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b :=
    hlaw f _
  have hg0 : (fun y ↦ g₀ y + (0 : ℝ) • h y) = g₀ := funext fun y ↦ by
    ext a b
    simp
  have hρ0 : ρ 0 = fun x b ↦ f x * vol x b := by
    rw [hρg, hg0]
  -- The chart readouts.
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hG (x₀ : M) : ContDiffOn ℝ 1 (formInChart x₀ g₀) (extChartAt I x₀).target :=
    contDiffOn_metricInChart (n := 1) x₀
  have hH (x₀ : M) : ContDiffOn ℝ 1 (formInChart x₀ h) (extChartAt I x₀).target :=
    contDiffOn_formInChart hh.contMDiffOn
  set F : M → ℝ × E → ℝ := fun x₀ p ↦ √|(Matrix.of fun i j ↦
    (formInChart x₀ g₀ p.2 + p.1 • formInChart x₀ h p.2) (e i) (e j)).det| with hF_def
  have hread (s : ℝ) (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I (ρ s) x₀ z = f ((extChartAt I x₀).symm z) * F x₀ (s, z) := by
    have h1 : Manifold.chartDensity I (ρ s) x₀ z = f ((extChartAt I x₀).symm z) *
        Manifold.chartDensity I (Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ g₀ y + s • h y)) x₀ z := by rw [hρg]; rfl
    rw [h1, chartDensity_volumeDensity_eq_formInChart _ hz, formInChart_add,
      formInChart_smul (fun _ ↦ s)]
  have hvolread (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I vol x₀ z =
        √|(Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det| :=
    chartDensity_volumeDensity_eq_formInChart _ hz
  have hFC1 (x₀ : M) : ContDiffAt ℝ 1 (F x₀) (0, extChartAt I x₀ x₀) := by
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hO := (isOpen_extChartAt_target x₀).mem_nhds hz₀
    refine contDiffAt_sqrt_abs_det_add_smul ((hG x₀).contDiffAt hO) ((hH x₀).contDiffAt hO) ?_ e
    convert isInvertible_metricInChart (I := I) hz₀ using 1
    ext a b
    simp only [add_apply, smul_apply, zero_smul, add_zero]
    rfl
  -- Off the compact set the integrands do not move.
  have hoff (s : ℝ) (x : M) (hx : x ∉ K) (b : Fin (k + 1) → E) : ρ s x b = ρ 0 x b := by
    have h1 (c : ℝ) : g₀ x + c • h x = g₀ x := by
      rw [hhK x hx]
      ext a d
      simp
    simp only [hρg, Manifold.volumeDensity, h1]
  -- The increments are integrable: compactly supported and chart-continuous.
  have hsec (s : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (TB% fun y ↦ g₀ y + s • h y) :=
    fun x ↦ ((contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)) x).add_section
      ((hh.of_le zero_le_one).const_smul_section (a := s) x)
  have hc (s : ℝ) (x : M) : ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I)
      (extChartAt I x x) := by
    rw [hρg]
    exact Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I hf.continuousAt (hsec s x)
  have hdlaw (s : ℝ) : ∀ x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) - ρ 0 x (⇑L ∘ b) =
      |L.det| • (ρ s x b - ρ 0 x b) := fun x L b ↦ by
    rw [hρlaw, hρlaw, smul_sub]
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (fun x b ↦ ρ s x b - ρ 0 x b) :=
    Eventually.of_forall fun s ↦ Manifold.densityIntegrable_of_continuousWithinAt I (hdlaw s) hK
      (fun x hx ↦ funext fun b ↦ by rw [hoff s x hx b, sub_self]; rfl)
      fun x _ ↦ (hc s x).sub (hc 0 x)
  -- The increments are `O(|s|)` near each point of the compact set, uniformly.
  have hΦc (x₀ : M) : ContinuousAt (fun z ↦ f ((extChartAt I x₀).symm z)) (extChartAt I x₀ x₀) :=
    hf.continuousAt.comp (continuousAt_extChartAt_symm x₀)
  have hloc : ∀ x₀ ∈ K, ∃ C : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C * |s| * vol x b := by
    intro x₀ _
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hd0 : (Matrix.of fun i j ↦ formInChart x₀ g₀ (extChartAt I x₀ x₀) (e i) (e j)).det ≠ 0 :=
      (ContinuousLinearMap.det_gram_ne_zero_iff e).2 (isInvertible_metricInChart (I := I) hz₀)
    have hdet : ContinuousAt (fun z ↦ (Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det)
        (extChartAt I x₀ x₀) := by
      rw [← continuousWithinAt_univ]
      exact (ContDiffWithinAt.matrix_det (n := 0) fun i j ↦ (((((hG x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz₀)).of_le (by norm_num)).clm_apply
          contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt).continuousWithinAt
    obtain ⟨C, hC⟩ := ContDiffAt.exists_eventually_abs_add_mul_mul_sub_le (Ψ := fun _ ↦ 0)
      (hFC1 x₀) (hΦc x₀) continuousAt_const
      ((Real.continuous_sqrt.comp continuous_abs).continuousAt.comp hdet)
      (Real.sqrt_pos.2 (abs_pos.2 hd0))
    rw [nhds_prod_eq] at hC
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hC
    refine ⟨C, (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z},
      inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds hpb), ?_⟩
    filter_upwards [hpa] with s hsa x hx b
    obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hx.1 b
    have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx.1
    have hb := hP hsa hx.2
    simp only [mul_zero, add_zero] at hb
    rw [hr (ρ s) (hρlaw s), hr (ρ 0) (hρlaw 0), hr vol (Manifold.volumeDensity_comp I g₀),
      hread s x₀ _ hz, hread 0 x₀ _ hz, hvolread x₀ _ hz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * |_| ≤ r * (C * |s| * √|(Matrix.of fun i j ↦
          formInChart x₀ g₀ (extChartAt I x₀ x) (e i) (e j)).det|) :=
          mul_le_mul_of_nonneg_left hb hr0
      _ = _ := by ring
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  set ρ₀ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦ χ x * vol x b
  have hρ₀ : Manifold.DensityIntegrable I ρ₀ :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b, ‖ρ s x b - ρ 0 x b - (ρ 0 x b - ρ 0 x b)‖ ≤
      (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖ρ₀ x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀)] with s hs x b
    have hv : 0 ≤ vol x b := Manifold.volumeDensity_nonneg I g₀ x b
    have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [sub_self, sub_zero, sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      have hρ₀x : ‖ρ₀ x b‖ = vol x b := by
        simp only [ρ₀, hχK hx, Pi.one_apply, one_mul, Real.norm_eq_abs, abs_of_nonneg hv]
      rw [hρ₀x]
      refine (hs x₀ hx₀t x hxV b).trans ?_
      have hCt : C x₀ ≤ ∑ x₀ ∈ t, |C x₀| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
          (fun _ _ ↦ abs_nonneg _) hx₀t)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (abs_nonneg _)) hv
    · rw [hoff s x hx b, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  -- The pointwise derivative: Jacobi's formula.
  set ρ' : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦
    2⁻¹ * f x * metricTrace (h x) * vol x b with hρ'_def
  have hρ'law : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b :=
    hlaw (fun x ↦ 2⁻¹ * f x * metricTrace (h x)) g₀
  have hderiv (x : M) (b : Fin (k + 1) → E) : HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0 := by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    let eT : Basis (Fin (k + 1)) ℝ (TangentSpace I x) := e
    have hv := (hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul eT (h x)).const_mul (f x)
    have hvole : √|(Matrix.of fun i j ↦ inner ℝ (eT i) (eT j) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det| = vol x eT := by
      simp only [hvol, hg₀]
      unfold Manifold.volumeDensity
      congr 3
      ext i j
      exact (PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) _ _).symm
    have hde : HasDerivAt (fun s ↦ ρ s x eT) (ρ' x eT) 0 := by
      refine hv.congr_deriv ?_
      rw [hρ'_def]
      dsimp only
      rw [← hvole]
      ring
    have hb (s : ℝ) := Manifold.apply_eq_abs_det_smul_apply_finBasis I (hρlaw s) x b
    rw [funext hb, Manifold.apply_eq_abs_det_smul_apply_finBasis I hρ'law x b]
    simp only [smul_eq_mul]
    exact hde.const_mul _
  have hD := (Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    (ρ := fun s x b ↦ ρ s x b - ρ 0 x b) hdlaw hρ'law hi hρ₀ hdom (N := ∅) (fun _ ↦ by simp)
    fun x _ b ↦ (hderiv x b).sub_const _).2
  rw [hρ0] at hD
  exact hD

/-- **The first variation of the weighted volume**, in every signature and with no orientation:
for a `C¹` metric `g` on a boundaryless manifold, a continuous weight `f` with `f dvol_g`
integrable and a `C¹` field of forms `h` vanishing off a compact set,
`d/ds ∫ f dvol_{g + s h} = ∫ ½ f tr_g h dvol_g` at `s = 0`: the relative variation
(`hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`) plus the constant `∫ f dvol_g`, the
increments being integrable (`Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity`).
No symmetry of `h` is used. -/
theorem hasDerivAt_densityIntegral_mul_volumeDensity_add_smul
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) {f : M → ℝ} (hf : Continuous f)
    (hint : Manifold.DensityIntegrable I (fun x b ↦ f x *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x b)) :
    HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x b ↦ f x *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ (flatEquiv (TangentSpace I y) :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b))
      (Manifold.densityIntegral I (fun x b ↦ 2⁻¹ * f x * metricTrace (h x) *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b)) 0 := by
  refine ((hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul hh hK hhK hf).add_const
    (Manifold.densityIntegral I (fun x b ↦ f x * Manifold.volumeDensity (n := k + 1) I
      (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hi := Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity (k := k) (f := f)
    (f' := f) (g := fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (g' := fun y ↦ (flatEquiv (TangentSpace I y) :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) hK
    (fun _ _ ↦ rfl) (fun x hx ↦ by
      ext a b
      simp only [hhK x hx, add_apply, smul_apply, zero_apply, smul_zero, add_zero,
        coe_flatEquiv_apply]
      exact (real_innerSL_apply a b).symm)
    (fun _ _ ↦ hf.continuousAt) (fun _ _ ↦ hf.continuousAt)
    (fun x _ ↦ (((contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).add_section
      ((hh.of_le zero_le_one).const_smul_section (a := s))).congr fun y ↦ by
        simp only [coe_flatEquiv, Pi.add_apply, Pi.smul_apply]) x)
    fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  rw [← (Manifold.densityIntegrable_add_and_densityIntegral_add I
    (fun x L b ↦ by simp only [Manifold.volumeDensity_comp, smul_eq_mul]; ring)
    (fun x L b ↦ by simp only [Manifold.volumeDensity_comp, smul_eq_mul]; ring) hi hint).2]
  congr 1
  funext x b
  simp only [Pi.add_apply, sub_add_cancel]

end Volume

section ChartFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ} [Fact (finrank ℝ E = n)]

/-- **Weighted volume densities of families have smooth chart readouts**: for fields of forms
`g p` and weights `f p` whose readouts in the chart at `x₀` are `G (p, ·)` and `F (p, ·)` near
`(p₀, φ x₀)`, with `G`, `F` of class `C^m` there and `G (p₀, φ x₀)` invertible, the chart density
of `f p dvol_{g p}`, `F (p, z) √|det G (p, z)|`, is `C^m` in `(p, z)` at `(p₀, φ x₀)`. -/
theorem contDiffAt_chartDensity_mul_volumeDensity_family [I.Boundaryless] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (f : P → M → ℝ)
    {G : P × E → E →L[ℝ] E →L[ℝ] ℝ} {F : P × E → ℝ} {p₀ : P} {x₀ : M} {m : ℕ∞ω}
    (hG : ContDiffAt ℝ m G (p₀, extChartAt I x₀ x₀))
    (hinv : (G (p₀, extChartAt I x₀ x₀)).IsInvertible)
    (hF : ContDiffAt ℝ m F (p₀, extChartAt I x₀ x₀))
    (hgG : ∀ᶠ y in 𝓝 (p₀, extChartAt I x₀ x₀), formInChart x₀ (g y.1) y.2 = G y)
    (hfF : ∀ᶠ y in 𝓝 (p₀, extChartAt I x₀ x₀), f y.1 ((extChartAt I x₀).symm y.2) = F y) :
    ContDiffAt ℝ m (fun y : P × E ↦ Manifold.chartDensity I
      (fun x b ↦ f y.1 x * Manifold.volumeDensity (n := n) I (g y.1) x b) x₀ y.2)
      (p₀, extChartAt I x₀ x₀) := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hd : ContDiffAt ℝ m (fun y ↦ (Matrix.of fun i j ↦ G y (e i) (e j)).det)
      (p₀, extChartAt I x₀ x₀) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦
      ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ G (p₀, extChartAt I x₀ x₀) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  have hT : ∀ᶠ y : P × E in 𝓝 (p₀, extChartAt I x₀ x₀), y.2 ∈ (extChartAt I x₀).target :=
    continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  refine (hF.mul h2).congr_of_eventuallyEq ?_
  filter_upwards [hT, hgG, hfF] with y hy hyG hyF
  change f y.1 _ * Manifold.chartDensity I (Manifold.volumeDensity (n := n) I (g y.1)) x₀ y.2 = _
  rw [chartDensity_volumeDensity_eq_formInChart _ hy, hyG, hyF]

end ChartFamily

section DensityFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {n : ℕ} [Fact (finrank ℝ E = n)]

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **Differentiation under the density integral for `C¹` chart readouts**: densities `ρ s` with
the `|det|` law, equal to `ρ 0` off a compact `K`, with `ρ 0` integrable, chart-continuous at the
points of `K` for `s` near `0`, and whose chart readouts `(s, z) ↦ chartDensity (ρ s) x₀ z` are
`C¹` at `(0, φ x₀)` for every `x₀ ∈ K`, have an integrable pointwise derivative and
`d/ds ∫ ρ s = ∫ ∂ₛ ρ s` at `s = 0`. A continuous metric supplies the dominating density: the
readout increments are `O(|s|)` against `√|det g_c|` near each point of `K` (Lipschitz bound of a
`C¹` map), and compactness makes the constant uniform (noether's
`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`). -/
theorem densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity
    {ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b)
    {K : Set M} (hK : IsCompact K) (hoff : ∀ s, ∀ x ∉ K, ρ s x = ρ 0 x)
    (hi : Manifold.DensityIntegrable I (ρ 0))
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I) (extChartAt I x x))
    (hC : ∀ x₀ ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × E ↦ Manifold.chartDensity I (ρ p.1) x₀ p.2)
      (0, extChartAt I x₀ x₀)) :
    Manifold.DensityIntegrable I (fun x b ↦ deriv (fun s ↦ ρ s x b) 0) ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s))
        (Manifold.densityIntegral I fun x b ↦ deriv (fun s ↦ ρ s x b) 0) 0 := by
  set g₀ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y) with hg₀
  set vol : Π x : M, (Fin n → TangentSpace I x) → ℝ :=
    Manifold.volumeDensity (n := n) I g₀ with hvol
  have hg0c (x : M) : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% g₀) x :=
    (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  -- Integrability near `0`: the increments are compactly supported and chart-continuous.
  have hdlaw (s : ℝ) : ∀ x (L : E →L[ℝ] E) b, (ρ s - ρ 0) x (⇑L ∘ b) =
      |L.det| • (ρ s - ρ 0) x b := fun x L b ↦ by
    change ρ s x (⇑L ∘ b) - ρ 0 x (⇑L ∘ b) = |L.det| • (ρ s x b - ρ 0 x b)
    rw [hρ, hρ, smul_sub]
  have hi' : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (ρ s) := by
    filter_upwards [hc] with s hs
    have hd : Manifold.DensityIntegrable I (ρ s - ρ 0) :=
      Manifold.densityIntegrable_of_continuousWithinAt I (hdlaw s) hK
        (fun x hx ↦ funext fun b ↦ by
          change ρ s x b - ρ 0 x b = 0
          rw [hoff s x hx, sub_self])
        fun x hx ↦ (hs x hx).sub (hc.self_of_nhds x hx)
    have h1 := (Manifold.densityIntegrable_add_and_densityIntegral_add I (hρ 0) (hdlaw s) hi
      hd).1
    rwa [add_sub_cancel] at h1
  -- The increments are `O(|s|)` against the volume near each point of `K`.
  have hloc : ∀ x₀ ∈ K, ∃ C : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C * |s| * vol x b := by
    intro x₀ hx₀
    set D : E → ℝ := Manifold.chartDensity I vol x₀ with hD
    set z₀ := extChartAt I x₀ x₀
    have hz₀ : z₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
    have hD0 : 0 < D z₀ := by
      rw [hD, hvol, chartDensity_volumeDensity_eq_formInChart _ hz₀]
      exact Real.sqrt_pos.2 (abs_pos.2 ((ContinuousLinearMap.det_gram_ne_zero_iff _).2
        (isInvertible_metricInChart (I := I) hz₀)))
    have hDc : ContinuousAt (fun x ↦ D (extChartAt I x₀ x)) x₀ :=
      ((Manifold.continuousWithinAt_chartDensity_volumeDensity (n := n) I (hg0c x₀)).comp
        (continuousAt_extChartAt x₀).continuousWithinAt
        (fun x hx ↦ extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx))
        ).continuousAt (extChartAt_source_mem_nhds x₀)
    obtain ⟨L, t, ht, hL⟩ := (hC x₀ hx₀).exists_lipschitzOnWith
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨2 * L / D z₀, ((extChartAt I x₀).source ∩
      extChartAt I x₀ ⁻¹' Metric.ball z₀ ε) ∩ {x | D z₀ / 2 < D (extChartAt I x₀ x)},
      inter_mem (inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds z₀ hε)))
        (hDc.eventually (eventually_gt_nhds (half_lt_self hD0))), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs x hx b
    obtain ⟨⟨hxs, hxb⟩, hxD⟩ := hx
    set z := extChartAt I x₀ x
    obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hxs b
    have hp : ((s, z) : ℝ × E) ∈ Metric.ball ((0 : ℝ), z₀) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa using hs) hxb
    have hp0 : ((0 : ℝ), z) ∈ Metric.ball ((0 : ℝ), z₀) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa using hε) hxb
    have hLd := hL.dist_le_mul (s, z) (hεt hp) (0, z) (hεt hp0)
    have hdist : Dist.dist ((s, z) : ℝ × E) ((0 : ℝ), z) = |s| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_eq_left (abs_nonneg _)
    rw [hdist, dist_eq_norm] at hLd
    rw [hr (ρ s) (hρ s), hr (ρ 0) (hρ 0), hr vol (Manifold.volumeDensity_comp I g₀),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg hr0]
    have hxD' : D z₀ / 2 < D z := hxD
    have h1 : 1 ≤ 2 / D z₀ * D z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
      linarith
    have hL0 : 0 ≤ (L : ℝ) * |s| := mul_nonneg L.coe_nonneg (abs_nonneg _)
    calc r * ‖Manifold.chartDensity I (ρ s) x₀ z - Manifold.chartDensity I (ρ 0) x₀ z‖
        ≤ r * (L * |s|) := mul_le_mul_of_nonneg_left hLd hr0
      _ = r * (L * |s|) * 1 := (mul_one _).symm
      _ ≤ r * (L * |s|) * (2 / D z₀ * D z) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hr0 hL0)
      _ = 2 * L / D z₀ * |s| * (r * D z) := by ring
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  set ρ₀ : Π x : M, (Fin n → TangentSpace I x) → ℝ := fun x b ↦ χ x * vol x b
  have hρ₀ : Manifold.DensityIntegrable I ρ₀ :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun x _ ↦ hg0c x
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b,
      ‖ρ s x b - ρ 0 x b‖ ≤ (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖ρ₀ x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀)] with s hs x b
    have hv : 0 ≤ vol x b := Manifold.volumeDensity_nonneg I g₀ x b
    have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      have hρ₀x : ‖ρ₀ x b‖ = vol x b := by
        simp only [ρ₀, hχK hx, Pi.one_apply, one_mul, Real.norm_eq_abs, abs_of_nonneg hv]
      rw [hρ₀x]
      refine (hs x₀ hx₀t x hxV b).trans ?_
      have hCt : C x₀ ≤ ∑ x₀ ∈ t, |C x₀| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
          (fun _ _ ↦ abs_nonneg _) hx₀t)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (abs_nonneg _)) hv
    · rw [hoff s x hx, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  -- The pointwise derivative: from the readout in the chart at the point itself.
  have hdiff (x : M) (b : Fin n → TangentSpace I x) :
      DifferentiableAt ℝ (fun s ↦ ρ s x b) 0 := by
    by_cases hx : x ∈ K
    · obtain ⟨r, -, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ)
        (mem_extChartAt_source (I := I) x) b
      have h1 : (fun s ↦ ρ s x b) =
          fun s ↦ r • Manifold.chartDensity I (ρ s) x (extChartAt I x x) :=
        funext fun s ↦ hr (ρ s) (hρ s)
      rw [h1]
      have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦ ((s, extChartAt I x x) : ℝ × E)) 0 := by
        fun_prop
      exact (((hC x hx).differentiableAt one_ne_zero).comp (0 : ℝ) hcurve).const_smul r
    · have h1 : (fun s ↦ ρ s x b) = fun _ ↦ ρ 0 x b := funext fun s ↦ by rw [hoff s x hx]
      rw [h1]
      exact differentiableAt_const _
  have hρ' : ∀ x (L : E →L[ℝ] E) b, deriv (fun s ↦ ρ s x (⇑L ∘ b)) 0 =
      |L.det| • deriv (fun s ↦ ρ s x b) 0 := fun x L b ↦ by
    rw [show (fun s ↦ ρ s x (⇑L ∘ b)) = fun s ↦ |L.det| • ρ s x b from
      funext fun s ↦ hρ s x L b]
    simp only [smul_eq_mul]
    exact ((hdiff x b).hasDerivAt.const_mul _).deriv
  exact Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I hρ hρ' hi' hρ₀ hdom
    (N := ∅) (fun _ ↦ by simp) fun x _ b ↦ (hdiff x b).hasDerivAt

end DensityFamily

end PseudoRiemannian

namespace CovariantDerivative.IsLeviCivitaConnection

section IntegralTwo

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **The first variation of the relative weighted Einstein–Hilbert action**, in every signature,
with no orientation of `M` and no integrability of the action of `g`: for a `C²` metric `g` on a
smooth boundaryless manifold, a constant `Λ`, a `C²` weight `φ`, a symmetric `C²` field of forms
`h` and a continuous `ψ`, both vanishing off a compact set, and metrics `gₛ = g + s h` for `s` near
`0` with Levi-Civita connections `∇ˢ`,
`d/ds ∫ ((φ + s ψ)(scal_{gₛ} - 2Λ) dvol_{gₛ} - φ (scal_g - 2Λ) dvol_g) = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`, `G` the Einstein tensor. The
integrand vanishes off the compact set, so it is integrable whatever `φ` and `g` do at infinity.
The pointwise variation is `ψ (scal - 2Λ) + φ (-⟨G, h⟩ + div div h - Δ tr_g h) - Λ φ tr_g h`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`, `hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`);
differentiation under the integral is dominated as for Hilbert's variation, and Green's formula
(`densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`) moves the
divergences onto `φ`. -/
theorem hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two
    (hcov : cov.IsLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : Continuous ψ)
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (hψK : ∀ x ∉ K, ψ x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x =
      (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x b ↦ (φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (gs s).metric x b -
        φ x * (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := k + 1) I (fun y ↦
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b))
      (Manifold.densityIntegral I (fun x b ↦ ψ x * (cov.scalarCurvature x - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) -
        Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (φ x • cov.einsteinTensor x +
            (((cov.laplacian φ x + Λ * φ x) • PseudoInnerProductSpace.innerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
              cov.hessian (trivial I M ℝ) φ x)) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b)) 0 := by
  classical
  -- `h` is symmetric: `g + s h` is, for some `s ≠ 0`.
  have hsymm : ∀ x a b, h x a b = h x b a := by
    have hgs' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x, (gs s).metric x =
        (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
          s • h x :=
      nhdsWithin_le_nhds hgs
    obtain ⟨s, hs, hs0⟩ := (hgs'.and self_mem_nhdsWithin).exists
    intro x a b
    have h1 := (gs s).symm x a b
    rw [hs x] at h1
    simp only [add_apply, smul_apply, coe_flatEquiv_apply, smul_eq_mul,
      PseudoInnerProductSpace.inner_comm a b] at h1
    exact mul_left_cancel₀ hs0 (by linarith)
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1) with he
  set g₀ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y) with hg₀
  -- The `|det|` laws.
  have hlaw (f : M → ℝ) (g' : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
      ∀ x (L : E →L[ℝ] E) b, f x * Manifold.volumeDensity (n := k + 1) I g' x (⇑L ∘ b) =
        |L.det| • (f x * Manifold.volumeDensity (n := k + 1) I g' x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hlawsub {ρ₁ ρ₂ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ}
      (h₁ : ∀ x (L : E →L[ℝ] E) b, ρ₁ x (⇑L ∘ b) = |L.det| • ρ₁ x b)
      (h₂ : ∀ x (L : E →L[ℝ] E) b, ρ₂ x (⇑L ∘ b) = |L.det| • ρ₂ x b) :
      ∀ x (L : E →L[ℝ] E) b, (ρ₁ - ρ₂) x (⇑L ∘ b) = |L.det| • (ρ₁ - ρ₂) x b := fun x L b ↦ by
    change ρ₁ x (⇑L ∘ b) - ρ₂ x (⇑L ∘ b) = |L.det| • (ρ₁ x b - ρ₂ x b)
    rw [h₁, h₂, smul_sub]
  set vol : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ :=
    Manifold.volumeDensity (n := k + 1) I g₀ with hvol
  set ρ : ℝ → Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun s x b ↦ (φ x + s * ψ x) *
    ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
      Manifold.volumeDensity (n := k + 1) I (gs s).metric x b with hρ_def
  set S₀ : Set ℝ := {s | (∀ x, (gs s).metric x = (flatEquiv (TangentSpace I x) :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) ∧
    (letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection)} with hS₀_def
  have hS₀ : S₀ ∈ 𝓝 (0 : ℝ) := hgs.and hcovs
  have h0S : (0 : ℝ) ∈ S₀ := mem_of_mem_nhds hS₀
  have hρlaw (s : ℝ) : ∀ x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b :=
    hlaw _ (gs s).metric
  -- At `s = 0` the metric is `g` and the scalar curvature is that of `∇`.
  have hflat0 (y : M) : (flatEquiv (TangentSpace I y) :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y = g₀ y := by
    ext a b
    simp only [add_apply, smul_apply, zero_smul, add_zero, coe_flatEquiv_apply, hg₀]
    exact (real_innerSL_apply a b).symm
  have hmet0 : (gs 0).metric = g₀ := funext fun y ↦ by rw [h0S.1 y, hflat0]
  have hscal0 (x : M) :
      (letI := (gs 0).toPseudoInnerProductSpace; (covs 0).scalarCurvature x) =
        cov.scalarCurvature x := by
    have hz := mem_extChartAt_target (I := I) x
    have hy : (extChartAt I x).symm (extChartAt I x x) ∈ (chartAt H x).source := by
      simp
    have h1 : (letI := (gs 0).toPseudoInnerProductSpace; (covs 0).scalarCurvature x) =
        scalarCurvatureInChart (formInChart x (gs 0).metric) (extChartAt I x x) := by
      let _ := (gs 0).toPseudoInnerProductSpace
      have h := scalarCurvature_eq_scalarCurvatureInChart h0S.2 hy
      rw [extChartAt_to_inv] at h
      exact h
    have h2 := scalarCurvature_eq_scalarCurvatureInChart hcov hy
    rw [extChartAt_to_inv] at h2
    rw [h1, h2, hmet0]
    rfl
  have hρ0 : ρ 0 = fun x b ↦ φ x * (cov.scalarCurvature x - 2 * Λ) * vol x b := by
    funext x b
    simp only [hρ_def, zero_mul, add_zero, hscal0, hmet0]
    rfl
  -- The family in charts.
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hG3 (x₀ : M) : ContDiffOn ℝ 2 (formInChart x₀ g₀) (extChartAt I x₀).target :=
    contDiffOn_metricInChart (n := 2) x₀
  have hH3 (x₀ : M) : ContDiffOn ℝ 2 (formInChart x₀ h) (extChartAt I x₀).target :=
    contDiffOn_formInChart hh.contMDiffOn
  have hform (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (w : E) : formInChart x₀ (gs s).metric w =
      formInChart x₀ g₀ w + s • formInChart x₀ h w := by
    rw [show (gs s).metric = fun y ↦ g₀ y + s • h y from
      funext fun y ↦ by rw [hs.1 y, coe_flatEquiv], formInChart_add]
    congr 1
    exact formInChart_smul (fun _ ↦ s) h w
  have hinvS (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      (formInChart x₀ g₀ z + s • formInChart x₀ h z).IsInvertible := by
    rw [← hform s hs x₀ z]
    let _ := (gs s).toPseudoInnerProductSpace
    exact isInvertible_metricInChart (I := I) hz
  -- The weighted integrand in a chart.
  set F : M → ℝ × E → ℝ := fun x₀ p ↦
    (scalarCurvatureInChart (fun w ↦ formInChart x₀ g₀ w + p.1 • formInChart x₀ h w) p.2 -
      2 * Λ) * √|(Matrix.of fun i j ↦
        (formInChart x₀ g₀ p.2 + p.1 • formInChart x₀ h p.2) (e i) (e j)).det| with hF_def
  have hread (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I (ρ s) x₀ z = (φ ((extChartAt I x₀).symm z) +
        s * ψ ((extChartAt I x₀).symm z)) * F x₀ (s, z) := by
    have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
      simpa using (extChartAt I x₀).map_target hz
    have h1 : (letI := (gs s).toPseudoInnerProductSpace;
        (covs s).scalarCurvature ((extChartAt I x₀).symm z)) =
          scalarCurvatureInChart (formInChart x₀ (gs s).metric) z := by
      let _ := (gs s).toPseudoInnerProductSpace
      rw [scalarCurvature_eq_scalarCurvatureInChart hs.2 hy, (extChartAt I x₀).right_inv hz]
      rfl
    have h2 : Manifold.chartDensity I (Manifold.volumeDensity (n := k + 1) I (gs s).metric) x₀ z =
        √|(Matrix.of fun i j ↦ formInChart x₀ (gs s).metric z (e i) (e j)).det| := by
      let _ := (gs s).toPseudoInnerProductSpace
      exact chartDensity_volumeDensity_innerSL hz
    have h3 : Manifold.chartDensity I (ρ s) x₀ z = (φ ((extChartAt I x₀).symm z) +
        s * ψ ((extChartAt I x₀).symm z)) * ((letI := (gs s).toPseudoInnerProductSpace;
          (covs s).scalarCurvature ((extChartAt I x₀).symm z)) - 2 * Λ) *
        Manifold.chartDensity I (Manifold.volumeDensity (n := k + 1) I (gs s).metric) x₀ z :=
      rfl
    rw [h3, h1, h2, mul_assoc, show formInChart x₀ (gs s).metric =
      fun w ↦ formInChart x₀ g₀ w + s • formInChart x₀ h w from funext (hform s hs x₀)]
  have hvolread (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I vol x₀ z =
        √|(Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det| :=
    chartDensity_volumeDensity_innerSL hz
  have hFc (s : ℝ) (hs : s ∈ S₀) (x₀ : M) :
      ContinuousAt (fun z ↦ F x₀ (s, z)) (extChartAt I x₀ x₀) := by
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hO := (isOpen_extChartAt_target (I := I) x₀).mem_nhds hz₀
    have hGp := contDiffAt_add_smul_family (s₁ := s) ((hG3 x₀).contDiffAt hO)
      ((hH3 x₀).contDiffAt hO)
    have hsc := (continuousAt_scalarCurvatureInChart_family hGp
      (hinvS s hs x₀ _ hz₀)).comp
        (x := extChartAt I x₀ x₀) (continuous_const.prodMk continuous_id).continuousAt
    have hGz : ContDiffAt ℝ 0 (fun z ↦ formInChart x₀ g₀ z + s • formInChart x₀ h z)
        (extChartAt I x₀ x₀) := by
      have h0 := (hGp.of_le (show (0 : ℕ∞ω) ≤ 2 by norm_num)).comp (extChartAt I x₀ x₀)
        ((contDiffAt_const (c := s)).prodMk contDiffAt_id)
      exact h0
    have hd : ContinuousAt (fun z ↦
        (Matrix.of fun i j ↦ (formInChart x₀ g₀ z + s • formInChart x₀ h z) (e i) (e j)).det)
        (extChartAt I x₀ x₀) := by
      rw [← continuousWithinAt_univ]
      exact (ContDiffWithinAt.matrix_det (n := 0) fun i j ↦ ((hGz.clm_apply
          contDiffAt_const).clm_apply contDiffAt_const |>.contDiffWithinAt)).continuousWithinAt
    exact (hsc.sub continuousAt_const).mul
      ((Real.continuous_sqrt.comp continuous_abs).continuousAt.comp hd)
  have hΦc (f : M → ℝ) (hf : Continuous f) (x₀ : M) :
      ContinuousAt (fun z ↦ f ((extChartAt I x₀).symm z)) (extChartAt I x₀ x₀) :=
    hf.continuousAt.comp (continuousAt_extChartAt_symm x₀)
  -- Off the compact set the integrands do not move.
  have hoff (s : ℝ) (hs : s ∈ S₀) (x : M) (hx : x ∉ K) (b : Fin (k + 1) → E) :
      ρ s x b = ρ 0 x b := by
    obtain ⟨r, -, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ)
      (mem_extChartAt_source x) b
    have hz := mem_extChartAt_target (I := I) x
    rw [hr (ρ s) (hρlaw s), hr (ρ 0) (hρlaw 0), hread s hs x _ hz, hread 0 h0S x _ hz,
      extChartAt_to_inv, hψK x hx, mul_zero, mul_zero]
    have hmem : (extChartAt I x).symm ⁻¹' Kᶜ ∈ 𝓝 (extChartAt I x x) :=
      (continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hK.isClosed.isOpen_compl.mem_nhds hx)
    have hH0 : ∀ᶠ w in 𝓝 (extChartAt I x x), formInChart x h w = 0 := by
      filter_upwards [hmem] with w hw
      simp only [formInChart, hhK _ hw, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
    have hc (c : ℝ) (w : E) (hw : formInChart x h w = 0) :
        formInChart x g₀ w + c • formInChart x h w = formInChart x g₀ w := by
      rw [hw]
      ext a b'
      simp
    have hFs (c : ℝ) : F x (c, extChartAt I x x) = F x (0, extChartAt I x x) := by
      simp only [hF_def]
      rw [scalarCurvatureInChart_congr (g₂ := formInChart x g₀) (hH0.mono fun w hw ↦ hc c w hw),
        scalarCurvatureInChart_congr (g₂ := formInChart x g₀) (hH0.mono fun w hw ↦ hc 0 w hw),
        hc c _ hH0.self_of_nhds, hc 0 _ hH0.self_of_nhds]
    rw [hFs s]
  -- The increments are integrable: compactly supported and chart-continuous.
  have hF1 (s : ℝ) (hs : s ∈ S₀) (x : M) : ContinuousAt (fun z ↦ (φ ((extChartAt I x).symm z) +
      s * ψ ((extChartAt I x).symm z)) * F x (s, z)) (extChartAt I x x) :=
    ((hΦc φ hφ.continuous x).add (continuousAt_const.mul (hΦc ψ hψ x))).mul
      (hFc s hs x)
  have hdlaw (s : ℝ) : ∀ x (L : E →L[ℝ] E) b, (ρ s - ρ 0) x (⇑L ∘ b) =
      |L.det| • (ρ s - ρ 0) x b := hlawsub (hρlaw s) (hρlaw 0)
  have hdint (s : ℝ) (hs : s ∈ S₀) : Manifold.DensityIntegrable I (ρ s - ρ 0) := by
    refine Manifold.densityIntegrable_of_continuousWithinAt I (hdlaw s) hK
      (fun x hx ↦ funext fun b ↦ by
        change ρ s x b - ρ 0 x b = 0
        rw [hoff s hs x hx b, sub_self]) fun x _ ↦ ?_
    refine ((hF1 s hs x).sub (hF1 0 h0S x)).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_
      (mem_range_self _)
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    change Manifold.chartDensity I (ρ s) x z - Manifold.chartDensity I (ρ 0) x z = _
    rw [hread s hs x z hz, hread 0 h0S x z hz]
    rfl
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (fun x b ↦ ρ s x b - ρ 0 x b) :=
    Filter.mem_of_superset hS₀ hdint
  -- The increments are `O(|s|)` near each point of the compact set, uniformly.
  have hloc : ∀ x₀ ∈ K, ∃ C : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C * |s| * vol x b := by
    intro x₀ _
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hd0 : (Matrix.of fun i j ↦ formInChart x₀ g₀ (extChartAt I x₀ x₀) (e i) (e j)).det ≠ 0 :=
      (ContinuousLinearMap.det_gram_ne_zero_iff e).2 (isInvertible_metricInChart (I := I) hz₀)
    have hdet : ContinuousAt (fun z ↦ (Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det)
        (extChartAt I x₀ x₀) := by
      rw [← continuousWithinAt_univ]
      exact (ContDiffWithinAt.matrix_det (n := 0) fun i j ↦ (((((hG3 x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz₀)).of_le (by norm_num)).clm_apply
          contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt).continuousWithinAt
    obtain ⟨C, hC⟩ := exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le
      (isOpen_extChartAt_target x₀) (hG3 x₀) (hH3 x₀) hz₀
      (isInvertible_metricInChart (I := I) hz₀) (2 * Λ) (hΦc φ hφ.continuous x₀) (hΦc ψ hψ x₀) e
    rw [nhds_prod_eq] at hC
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hC
    refine ⟨C, (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z},
      inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds hpb), ?_⟩
    filter_upwards [hpa, hS₀] with s hsa hs x hx b
    obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hx.1 b
    have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx.1
    have hb := hP hsa hx.2
    rw [hr (ρ s) (hρlaw s), hr (ρ 0) (hρlaw 0), hr vol (Manifold.volumeDensity_comp I g₀),
      hread s hs x₀ _ hz, hread 0 h0S x₀ _ hz, hvolread x₀ _ hz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * |_| ≤ r * (C * |s| * √|(Matrix.of fun i j ↦
          formInChart x₀ g₀ (extChartAt I x₀ x) (e i) (e j)).det|) :=
          mul_le_mul_of_nonneg_left hb hr0
      _ = _ := by ring
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  set ρ₀ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦ χ x * vol x b
  have hρ₀ : Manifold.DensityIntegrable I ρ₀ :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b, ‖ρ s x b - ρ 0 x b - (ρ 0 x b - ρ 0 x b)‖ ≤
      (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖ρ₀ x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀), hS₀] with s hs hsS x b
    have hv : 0 ≤ vol x b := Manifold.volumeDensity_nonneg I g₀ x b
    have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [sub_self, sub_zero, sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      have hρ₀x : ‖ρ₀ x b‖ = vol x b := by
        simp only [ρ₀, hχK hx, Pi.one_apply, one_mul, Real.norm_eq_abs, abs_of_nonneg hv]
      rw [hρ₀x]
      refine (hs x₀ hx₀t x hxV b).trans ?_
      have hCt : C x₀ ≤ ∑ x₀ ∈ t, |C x₀| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
          (fun _ _ ↦ abs_nonneg _) hx₀t)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (abs_nonneg _)) hv
    · rw [hoff s hsS x hx b, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  -- The pointwise derivative.
  have hsc (s : ℝ) (hs : s ∈ S₀) (x : M) :
      (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) =
        LinearMap.trace ℝ (TangentSpace I x) ((((flatEquiv (TangentSpace I x) :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (covs s).ricci x).toLinearMap := by
    rw [(gs s).scalarCurvature_eq_trace_inverse_comp_ricci, hs.1 x]
  have hcovs' (x : M) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ (flatEquiv (TangentSpace I z) :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
    filter_upwards [hS₀] with s hs
    refine Eventually.of_forall fun y ↦ ?_
    rw [show (fun z ↦ (flatEquiv (TangentSpace I z) :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) = fun z ↦ (gs s).metric z
      from funext fun z ↦ (hs.1 z).symm]
    let _ := (gs s).toPseudoInnerProductSpace
    have : IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
    exact ⟨congrFun hs.2.torsion y, hs.2.isMetricCompatible.homBundle_innerSL y⟩
  set ρ' : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦
    (ψ x * (cov.scalarCurvature x - 2 * Λ) + φ x * (-metricInner (h x) (cov.einsteinTensor x) +
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.laplacian (fun y ↦ metricTrace (h y)) x)) - Λ * φ x * metricTrace (h x)) * vol x b
    with hρ'_def
  have hρ'law : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b := hlaw _ g₀
  have hflat0' : (fun y ↦ (flatEquiv (TangentSpace I y) :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y) = g₀ := funext hflat0
  have hderiv (x : M) (b : Fin (k + 1) → E) : HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0 := by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    let eT : Basis (Fin (k + 1)) ℝ (TangentSpace I x) := e
    have he := hcov.hasDerivAt_scalarCurvature_mul_volumeDensity (covs := covs)
      (Eventually.of_forall fun y ↦ (hh y).of_le (by norm_num))
      (Eventually.of_forall fun y ↦ hsymm y) (hcovs' x) eT
    have hv := hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul eT (h x)
    set T : ℝ → ℝ := fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
        ((((flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
          s • h x).inverse) ∘L (covs s).ricci x).toLinearMap *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ (flatEquiv (TangentSpace I y) :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x eT with hT
    set W : ℝ → ℝ := fun s ↦ √|(Matrix.of fun i j ↦ ((flatEquiv (TangentSpace I x) :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) (eT i) (eT j)).det| with hW
    have hvole : √|(Matrix.of fun i j ↦ inner ℝ (eT i) (eT j) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det| = vol x eT := by
      simp only [hvol, hg₀]
      unfold Manifold.volumeDensity
      congr 3
      ext i j
      exact (PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) _ _).symm
    have hW0 : W 0 = vol x eT := by
      simp only [hW, hvol]
      rw [← hflat0']
      rfl
    have hT0 : T 0 = cov.scalarCurvature x * vol x eT := by
      simp only [hT]
      rw [← hsc 0 h0S x, hscal0, hflat0']
    have hev : (fun s ↦ ρ s x eT) =ᶠ[𝓝 (0 : ℝ)] fun s ↦
        (φ x + s * ψ x) * (T s - 2 * Λ * W s) := by
      filter_upwards [hS₀] with s hs
      change (φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (gs s).metric x eT = _
      rw [hsc s hs x, show (gs s).metric = fun y ↦ (flatEquiv (TangentSpace I y) :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y from funext hs.1]
      simp only [hT, hW]
      unfold Manifold.volumeDensity
      ring
    have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const (ψ x)).const_add (φ x)).mul
      (he.sub (hv.const_mul (2 * Λ)))).congr_of_eventuallyEq hev
    have hde : HasDerivAt (fun s ↦ ρ s x eT) (ρ' x eT) 0 := by
      refine hd.congr_deriv ?_
      simp only [hρ'_def, Pi.sub_apply]
      rw [hT0, hW0, hvole]
      ring
    have hb (s : ℝ) := Manifold.apply_eq_abs_det_smul_apply_finBasis I (hρlaw s) x b
    rw [funext hb, Manifold.apply_eq_abs_det_smul_apply_finBasis I hρ'law x b]
    simp only [smul_eq_mul]
    exact hde.const_mul _
  obtain ⟨hρ'i, hD⟩ := Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    (ρ := fun s x b ↦ ρ s x b - ρ 0 x b) hdlaw hρ'law hi hρ₀ hdom (N := ∅) (fun _ ↦ by simp)
    fun x _ b ↦ (hderiv x b).sub_const _
  -- Green's formula moves the divergences onto `φ`.
  have hh2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) := hh
  set Lφ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦ φ x *
    (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
      cov.laplacian (fun y ↦ metricTrace (h y)) x) * vol x b with hLφ
  set Rφ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦
    (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
      cov.laplacian φ x * metricTrace (h x)) * vol x b with hRφ
  have hLi : Manifold.DensityIntegrable I Lφ :=
    densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity hcov hK hhK hh2 hφ.continuous
  obtain ⟨hRi, hLR⟩ :=
    densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity
      (k := k) hcov hK hhK hh2 hφ
  set Q₁ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦
    ψ x * (cov.scalarCurvature x - 2 * Λ) * vol x b with hQ₁
  set Q₂ : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ := fun x b ↦
    metricInner (h x) (φ x • cov.einsteinTensor x +
      (((cov.laplacian φ x + Λ * φ x) • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
        cov.hessian (trivial I M ℝ) φ x)) * vol x b with hQ₂
  have hQ₁i : Manifold.DensityIntegrable I Q₁ :=
    Manifold.densityIntegrable_mul_volumeDensity I hK (fun x hx ↦ by rw [hψK x hx, zero_mul])
      (fun x _ ↦ (hψ.mul ((continuous_scalarCurvature_of_two hcov).sub
        continuous_const)).continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hLRi := Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hlaw _ g₀) (hlaw _ g₀)
    hLi hRi
  rw [hLR, sub_self] at hLRi
  have hρ'Q := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hρ'law
    (hlawsub (hlaw _ g₀) (hlaw _ g₀)) hρ'i hLRi.1
  rw [hLRi.2, sub_zero] at hρ'Q
  have hkey : ρ' - (Lφ - Rφ) = Q₁ - Q₂ := by
    funext x b
    simp only [Pi.sub_apply, hρ'_def, hLφ, hRφ, hQ₁, hQ₂]
    rw [metricInner_add_right, metricInner_sub_right, metricInner_smul_right,
      metricInner_smul_right, metricInner_innerSL]
    ring
  rw [hkey] at hρ'Q
  have hQ₂i := Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hlaw _ g₀)
    (hlawsub (hlaw _ g₀) (hlaw _ g₀)) hQ₁i hρ'Q.1
  rw [sub_sub_cancel] at hQ₂i
  have hQ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hlaw _ g₀) (hlaw _ g₀)
    hQ₁i hQ₂i.1
  rw [hρ0] at hD
  refine hD.congr_deriv ?_
  rw [← hρ'Q.2, hQ.2]

/-- **The first variation of the weighted Einstein–Hilbert action**, in every signature and with
no orientation of `M`: for a `C²` metric `g` on a smooth boundaryless manifold, a constant `Λ`, a
`C²` weight `φ` with `φ (scal - 2Λ) dvol_g` integrable, a symmetric `C²` field of forms `h` and a
continuous `ψ`, both vanishing off a compact set, and metrics `gₛ = g + s h` for `s` near `0` with
Levi-Civita connections `∇ˢ`,
`d/ds ∫ (φ + s ψ)(scal_{gₛ} - 2Λ) dvol_{gₛ} = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`, `G` the Einstein tensor: the
relative variation
(`hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two`) plus
the constant `∫ φ (scal - 2Λ) dvol_g`, the increments being integrable
(`Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity`). -/
theorem hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two
    (hcov : cov.IsLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : Continuous ψ)
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (hψK : ∀ x ∉ K, ψ x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x =
      (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection)
    (hint : Manifold.DensityIntegrable I (fun x b ↦ φ x * (cov.scalarCurvature x - 2 * Λ) *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b)) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x b ↦ (φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (gs s).metric x b))
      (Manifold.densityIntegral I (fun x b ↦ ψ x * (cov.scalarCurvature x - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) -
        Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (φ x • cov.einsteinTensor x +
            (((cov.laplacian φ x + Λ * φ x) • PseudoInnerProductSpace.innerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
              cov.hessian (trivial I M ℝ) φ x)) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b)) 0 := by
  refine ((hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two
    (k := k) hcov hh hφ hψ hK hhK hψK Λ gs hgs covs hcovs).add_const
    (Manifold.densityIntegral I (fun x b ↦ φ x * (cov.scalarCurvature x - 2 * Λ) *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b))
    ).congr_of_eventuallyEq ?_
  filter_upwards [hgs, hcovs] with s hs hcs
  have hgK (x : M) (hx : x ∉ K) : (gs s).metric x = PseudoInnerProductSpace.innerSL := by
    ext a b
    simp only [hs x, hhK x hx, add_apply, smul_apply, zero_apply, smul_zero, add_zero,
      coe_flatEquiv_apply]
    exact (real_innerSL_apply a b).symm
  have hi := Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity (k := k)
    (f := fun x ↦ φ x * (cov.scalarCurvature x - 2 * Λ))
    (f' := fun x ↦ (φ x + s * ψ x) *
      ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ))
    (g := fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (g' := (gs s).metric) hK
    (fun x hx ↦ by
      rw [hψK x hx, mul_zero, add_zero, hcov.scalarCurvature_eq_of_eventuallyEq
        ⟨(gs s).metric, (gs s).symm, (gs s).nondegenerate, (gs s).contMDiff.of_le one_le_two⟩
        hcs (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) hgK)])
    hgK
    (fun _ _ ↦ ((hφ.continuous.add (continuous_const.mul hψ)).mul
      ((letI := (gs s).toPseudoInnerProductSpace
        continuous_scalarCurvature_of_two hcs).sub continuous_const)).continuousAt)
    (fun _ _ ↦ (hφ.continuous.mul ((continuous_scalarCurvature_of_two hcov).sub
      continuous_const)).continuousAt)
    (fun x _ ↦ ((gs s).contMDiff x).of_le zero_le_two)
    fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  rw [← (Manifold.densityIntegrable_add_and_densityIntegral_add I
    (fun x L b ↦ by simp only [Manifold.volumeDensity_comp, smul_eq_mul]; ring)
    (fun x L b ↦ by simp only [Manifold.volumeDensity_comp, smul_eq_mul]; ring) hi hint).2]
  congr 1
  funext x b
  simp only [Pi.add_apply, sub_add_cancel]

end IntegralTwo

section Integral

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 3 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [Fact (finrank ℝ E = k + 1)] in
/-- **The scalar curvature of a `C³` metric is continuous**: it is the trace of the `C¹` Ricci
tensor of the `C²` Levi-Civita connection (`contMDiff_ricci`, `contMDiffOn_metricTrace`). -/
theorem continuous_scalarCurvature (hcov : cov.IsLeviCivitaConnection) :
    Continuous cov.scalarCurvature := by
  have : IsManifold I (2 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (2 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  have : ContMDiffCovariantDerivative cov 2 := hcov.contMDiffCovariantDerivative
  have hS : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ metricTrace (cov.ricci x)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ cov.contMDiff_ricci.contMDiffOn
  exact hS.continuous

/-- **The first variation of the weighted Einstein–Hilbert action**, in every signature and with
no orientation of `M`: for a `C³` metric `g` on a smooth boundaryless manifold, a constant `Λ`, a
`C²` weight `φ` with `φ (scal - 2Λ) dvol_g` integrable, a symmetric `C³` field of forms `h` and a
continuous `ψ`, both vanishing off a compact set, and metrics `gₛ = g + s h` for `s` near `0` with
Levi-Civita connections `∇ˢ`,
`d/ds ∫ (φ + s ψ)(scal_{gₛ} - 2Λ) dvol_{gₛ} = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`, `G` the Einstein tensor. The
pointwise variation is `ψ (scal - 2Λ) + φ (-⟨G, h⟩ + div div h - Δ tr_g h) - Λ φ tr_g h`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`, `hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`);
differentiation under the integral is dominated as for Hilbert's variation, and Green's formula
(`densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`) moves the
divergences onto `φ`. -/
theorem hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity
    (hcov : cov.IsLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3 (TB% h))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : Continuous ψ)
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (hψK : ∀ x ∉ K, ψ x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x =
      (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection)
    (hint : Manifold.DensityIntegrable I (fun x b ↦ φ x * (cov.scalarCurvature x - 2 * Λ) *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b)) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x b ↦ (φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (gs s).metric x b))
      (Manifold.densityIntegral I (fun x b ↦ ψ x * (cov.scalarCurvature x - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) -
        Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (φ x • cov.einsteinTensor x +
            (((cov.laplacian φ x + Λ * φ x) • PseudoInnerProductSpace.innerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
              cov.hessian (trivial I M ℝ) φ x)) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b)) 0 := by
  have : IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 3) (by norm_num)
  have h :=
    hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two hcov
      (hh.of_le (by norm_num)) hφ hψ hK hhK hψK Λ (fun s ↦ ⟨(gs s).metric, (gs s).symm,
      (gs s).nondegenerate, (gs s).contMDiff.of_le (by norm_num)⟩) hgs covs hcovs hint
  exact h

end Integral

end CovariantDerivative.IsLeviCivitaConnection
