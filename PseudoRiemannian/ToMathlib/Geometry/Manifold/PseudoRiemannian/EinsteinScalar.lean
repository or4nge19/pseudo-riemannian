/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ActionPrinciple
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy

/-!
# The Einstein–scalar system

The metric variation of the scalar-field action, in every dimension and signature, with no
integrability at infinity. This part supplies its analytic bricks.

* `ContDiffAt.exists_eventually_norm_comp_sub_le`: a `C¹` family evaluated along a convergent
  parameter has increments `O(|s|)`; no differentiability of the parameter is asked.
* `PseudoInnerProductSpace.hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram`: **the
  first variation of a scalar-field Lagrangian density** at a point,
  `d/ds (½ (g + s h)⁻¹(α, α) + c) √|det (g + s h)| = -½ ⟨h, α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g⟩ √|det g|`.
* `PseudoRiemannian.trace_inverse_comp_eq_trace_inChart`,
  `apply_inverse_apply_eq_trace_inChart`: `tr (B⁻¹ ∘ k)` and `α (B⁻¹ α)` in coordinates, for any
  field of forms `B`.
* `PseudoRiemannian.densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le`:
  **differentiation under the density integral from chart bounds** `O(|s|)` on the increments,
  on manifolds with corners and with no differentiability of the readouts in the coordinate.
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

/-! ### Increments along a continuous parameter -/

section Increment

variable {P X Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Increments of a `C¹` family along a convergent parameter are `O(|s|)`**: for `Ψ` jointly
`C¹` at `(0, q₀)` and `u` tending to `q₀` along `l`, `‖Ψ (s, u z) - Ψ (0, u z)‖ ≤ C |s|` for `s`
near `0` and `z` eventually along `l`. Nothing is asked of `u` beyond the limit. -/
theorem ContDiffAt.exists_eventually_norm_comp_sub_le {Ψ : ℝ × P → X} {u : Z → P}
    {l : Filter Z} {q₀ : P} (hΨ : ContDiffAt ℝ 1 Ψ (0, q₀)) (hu : Tendsto u l (𝓝 q₀)) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × Z in 𝓝 0 ×ˢ l, ‖Ψ (p.1, u p.2) - Ψ (0, u p.2)‖ ≤ C * |p.1| := by
  obtain ⟨L, t, ht, hL⟩ := hΨ.exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨L, ?_⟩
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (0 : ℝ) hε)
    (hu (Metric.ball_mem_nhds q₀ hε))] with p hp
  obtain ⟨hp1, hp2⟩ := mem_prod.1 hp
  have hm (s : ℝ) (hs : |s| < ε) : ((s, u p.2) : ℝ × P) ∈ t := hεt (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hs hp2)
  have hLd := hL.dist_le_mul _ (hm p.1 (by simpa using hp1)) _ (hm 0 (by simpa using hε))
  rw [dist_eq_norm, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
    max_eq_left (abs_nonneg _)] at hLd
  exact hLd

end Increment

namespace PseudoInnerProductSpace

/-! ### The scalar-field Lagrangian on a vector space -/

section Lagrangian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [PseudoInnerProductSpace ℝ V] in
/-- The trace of `B⁻¹ ∘ (α ⊗ α)` is `α (B⁻¹ α)`, for any form `B`. -/
theorem trace_inverse_comp_smulRight (B : V →L[ℝ] V →L[ℝ] ℝ) (α : V →L[ℝ] ℝ) :
    LinearMap.trace ℝ V ((B.inverse).comp (α.smulRight α)).toLinearMap = α (B.inverse α) := by
  have h : ((B.inverse).comp (α.smulRight α)).toLinearMap =
      α.toLinearMap.smulRight (B.inverse α) := by
    ext v
    simp
  rw [h, LinearMap.trace_smulRight]
  rfl

/-- **The first variation of a scalar-field Lagrangian density**, in every signature: in a basis,
`(½ (g + s h)⁻¹(α, α) + c) √|det (g + s h)|` has derivative `-½ ⟨h, T⟩_g √|det g|` at `s = 0`,
with `T = α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g`: the inverse metric varies by `-h(♯α, ♯α)`
(`hasDerivAt_trace_inverse_flatEquiv_add_smul_comp`) and the volume by `½ tr_g h`
(`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`). -/
theorem hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ V) (h : V →L[ℝ] V →L[ℝ] ℝ) (α : V →L[ℝ] ℝ) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2⁻¹ * α (((flatEquiv V : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse α) + c) *
        √|(Matrix.of fun i j ↦ ((flatEquiv V : V →L[ℝ] V →L[ℝ] ℝ) + s • h) (b i) (b j)).det|)
      (-(2⁻¹ * metricInner h (α.smulRight α - ((inner ℝ (sharpL V α) (sharpL V α) / 2 + c) •
          innerSL : V →L[ℝ] V →L[ℝ] ℝ)) *
        √|(Matrix.of fun i j ↦ inner ℝ (b i) (b j) : Matrix ι ι ℝ).det|)) 0 := by
  have hL := (hasDerivAt_trace_inverse_flatEquiv_add_smul_comp h (k := fun _ ↦ α.smulRight α)
    (k' := 0) fun v w ↦ hasDerivAt_const _ _).const_mul 2⁻¹ |>.add_const c
  have h0 : (fun s : ℝ ↦ 2⁻¹ * LinearMap.trace ℝ V
      ((((flatEquiv V : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse) ∘L α.smulRight α).toLinearMap + c) =
      fun s ↦ 2⁻¹ * α (((flatEquiv V : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse α) + c := by
    funext s
    rw [trace_inverse_comp_smulRight]
  rw [h0] at hL
  refine (hL.mul (hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul b h)).congr_deriv ?_
  rw [flatEquiv_add_zero_smul, inverse_flatEquiv, metricInner_sub_right, metricInner_smul_right,
    metricInner_innerSL, inner_sharpL_left]
  simp only [metricTrace, map_zero, ContinuousLinearMap.toLinearMap_zero, comp_zero,
    coe_flatEquiv_apply]
  ring

end Lagrangian

end PseudoInnerProductSpace

namespace PseudoRiemannian

/-! ### Inverse forms in a chart -/

section Readout

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {x₀ : M}

omit [FiniteDimensional ℝ E] in
/-- **A field of forms in a chart is its value conjugated by the frame**: on the chart source,
`B_c = (· ∘ Φ⁻¹) ∘ B ∘ Φ⁻¹` for the frame isomorphism `Φ : T_x M ≃ E` of the chart at `x₀`. -/
theorem formInChart_extChartAt_eq_comp
    (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    formInChart x₀ B (extChartAt I x₀ x) =
      ((((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
          (by simpa using hx)).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ) :
          (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ)) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] _) ∘L
        B x ∘L (((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
          (by simpa using hx)).symm : E →L[ℝ] TangentSpace I x) := by
  ext v w
  rw [formInChart_apply hx]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, Trivialization.symm_continuousLinearEquivAt_eq]

omit [FiniteDimensional ℝ E] in
/-- **The trace of a form against the inverse of another, in coordinates**:
`tr (B⁻¹ ∘ k) = tr (B_c⁻¹ ∘ k_c)` for any two fields of forms, `B` invertible or not (both inverses
are then the junk `0`). With `B` the metric it is `metricTrace_eq_trace_inChart`. -/
theorem trace_inverse_comp_eq_trace_inChart
    (B k : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    LinearMap.trace ℝ (TangentSpace I x) (((B x).inverse).comp (k x)).toLinearMap =
      LinearMap.trace ℝ E (((formInChart x₀ B (extChartAt I x₀ x)).inverse).comp
        (formInChart x₀ k (extChartAt I x₀ x))).toLinearMap := by
  rw [formInChart_extChartAt_eq_comp B hx, formInChart_extChartAt_eq_comp k hx,
    inverse_equiv_comp, inverse_comp_equiv]
  set Φ := (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
    (by simpa using hx)
  rw [← LinearMap.trace_conj' _ Φ.toLinearEquiv]
  congr 1
  ext v
  simp
  congr 1
  ext w
  simp

/-- **The inverse form on a covector, in coordinates**: `α (B⁻¹ α) = tr (B_c⁻¹ ∘ (α ⊗ α)_c)`, for
any field of forms `B` and covector field `α`. -/
theorem apply_inverse_apply_eq_trace_inChart
    (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    α x ((B x).inverse (α x)) =
      LinearMap.trace ℝ E (((formInChart x₀ B (extChartAt I x₀ x)).inverse).comp
        (formInChart x₀ (fun y ↦ (α y).smulRight (α y)) (extChartAt I x₀ x))).toLinearMap := by
  exact (trace_inverse_comp_smulRight (B x) (α x)).symm.trans
    (trace_inverse_comp_eq_trace_inChart B (fun y ↦ (α y).smulRight (α y)) hx)

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The readout of `g + s h` is `G + s h_c`, `G = metricInChart`. -/
theorem formInChart_flatEquiv_add_smul
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (s : ℝ) (z : E) :
    formInChart x₀ (fun y ↦ (flatEquiv (TangentSpace I y) :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) z =
      metricInChart I x₀ z + s • formInChart x₀ h z := by
  rw [formInChart_add, formInChart_smul (fun _ ↦ s), metricInChart_eq_formInChart]
  congr 2

end Readout

/-! ### The scalar-field density in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bilinear forms on the model space. -/
local notation "𝔅" => E →L[ℝ] E →L[ℝ] ℝ

/-- **The scalar-field density is `C¹` in the coefficients**: for `G₀` invertible,
`(s, G, H, K, c) ↦ (½ tr ((G + s H)⁻¹ ∘ K) + c) √|det (G + s H)|` is `C¹` at `(0, G₀, H₀, K₀, c₀)`:
inversion is smooth at invertible maps, and `|det|` is smooth away from `0`. -/
theorem contDiffAt_trace_inverse_add_smul_comp_mul_sqrt_abs_det {n : ℕ} (e : Basis (Fin n) ℝ E)
    {q₀ : 𝔅 × 𝔅 × 𝔅 × ℝ} (hinv : q₀.1.IsInvertible) :
    ContDiffAt ℝ 1 (fun p : ℝ × (𝔅 × 𝔅 × 𝔅 × ℝ) ↦
      (2⁻¹ * LinearMap.trace ℝ E (((p.2.1 + p.1 • p.2.2.1).inverse).comp p.2.2.2.1).toLinearMap +
        p.2.2.2.2) * √|(Matrix.of fun i j ↦ (p.2.1 + p.1 • p.2.2.1) (e i) (e j)).det|) (0, q₀) := by
  have hG : ContDiffAt ℝ 1 (fun p : ℝ × (𝔅 × 𝔅 × 𝔅 × ℝ) ↦ p.2.1 + p.1 • p.2.2.1) (0, q₀) :=
    contDiffAt_add_smul_family (G := fun q : 𝔅 × 𝔅 × 𝔅 × ℝ ↦ q.1)
      (Hf := fun q : 𝔅 × 𝔅 × 𝔅 × ℝ ↦ q.2.1) contDiffAt_fst (contDiffAt_fst.comp _ contDiffAt_snd)
  have h00 : q₀.1 + (0 : ℝ) • q₀.2.1 = q₀.1 := by
    ext v w
    simp
  have hinv0 : (q₀.1 + (0 : ℝ) • q₀.2.1).IsInvertible := by rwa [h00]
  have htr := (contDiffAt_trace_inverse_comp_family hG (A := fun p ↦ p.2.2.2.1)
    (by fun_prop) hinv0).1
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × (𝔅 × 𝔅 × 𝔅 × ℝ) ↦
      (Matrix.of fun i j ↦ (p.2.1 + p.1 • p.2.2.1) (e i) (e j)).det) (0, q₀) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦
      ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ (q₀.1 + (0 : ℝ) • q₀.2.1) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv0
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  exact ((htr.const_smul (2⁻¹ : ℝ)).add (contDiffAt_snd.snd.snd.snd)).mul h2

end Chart

/-! ### Differentiation under the density integral from chart bounds -/

section DensityFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- **Chart bounds on increments give volume bounds**: if the readouts in the chart at `x₀` of
densities `ρ s` with the `|det|` law have increments `O(|s|)` near `(0, φ x₀)` (within the model
range), then `‖ρ s - ρ 0‖ ≤ C |s| dvol_g` near `x₀` for `s` near `0`, `dvol_g` the volume density of
a continuous metric. -/
theorem exists_mem_nhds_norm_sub_le_mul_volumeDensity
    {ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b) {x₀ : M} {C : ℝ}
    (hC : ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (ρ p.1) x₀ p.2 - Manifold.chartDensity I (ρ 0) x₀ p.2‖ ≤
        C * |p.1|) :
    ∃ C' : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C' * |s| * dvol x b := by
  set D : E → ℝ := Manifold.chartDensity I dvol x₀ with hD
  have hD0 : 0 < D (extChartAt I x₀ x₀) := by
    rw [hD, chartDensity_volumeDensity_eq_formInChart _ (mem_extChartAt_target x₀)]
    exact Real.sqrt_pos.2 (abs_pos.2 ((ContinuousLinearMap.det_gram_ne_zero_iff _).2
      (isInvertible_metricInChart (I := I) (mem_extChartAt_target x₀))))
  have hDc : ContinuousAt (fun x ↦ D (extChartAt I x₀ x)) x₀ :=
    ((Manifold.continuousWithinAt_chartDensity_volumeDensity (n := n) I
      (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt).comp
      (continuousAt_extChartAt x₀).continuousWithinAt
      (fun x hx ↦ extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx))
      ).continuousAt (extChartAt_source_mem_nhds x₀)
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hC
  refine ⟨2 * C / D (extChartAt I x₀ x₀),
    ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z}) ∩
      {x | D (extChartAt I x₀ x₀) / 2 < D (extChartAt I x₀ x)},
    inter_mem (inter_mem (extChartAt_source_mem_nhds x₀)
      (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x₀) hpb))
      (hDc.eventually (eventually_gt_nhds (half_lt_self hD0))), ?_⟩
  filter_upwards [hpa] with s hs x hx b
  obtain ⟨⟨hxs, hxb⟩, hxD⟩ := hx
  rw [Set.mem_ofPred_eq] at hxD
  obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hxs b
  rw [hr (ρ s) (hρ s), hr (ρ 0) (hρ 0), hr dvol (Manifold.volumeDensity_comp I _),
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hr0]
  calc r * ‖Manifold.chartDensity I (ρ s) x₀ (extChartAt I x₀ x) -
        Manifold.chartDensity I (ρ 0) x₀ (extChartAt I x₀ x)‖
      ≤ r * (C * |s|) := mul_le_mul_of_nonneg_left (hP hs hxb) hr0
    _ ≤ r * (C * |s|) * (2 / D (extChartAt I x₀ x₀) * D (extChartAt I x₀ x)) :=
        le_mul_of_one_le_right (mul_nonneg hr0 ((norm_nonneg _).trans (hP hs hxb)))
          (by rw [div_mul_eq_mul_div, le_div_iff₀ hD0]; linarith)
    _ = 2 * C / D (extChartAt I x₀ x₀) * |s| * (r * D (extChartAt I x₀ x)) := by ring

/-- **Differentiation under the density integral from chart bounds**: densities `ρ s` with the
`|det|` law, equal to `ρ 0` off a compact `K`, with `ρ 0` integrable, chart-continuous at the
points of `K` for `s` near `0`, whose readouts in the chart at each `x₀ ∈ K` have increments
`O(|s|)` near `(0, φ x₀)` within the model range, and with pointwise derivative `ρ'`, have an
integrable `ρ'` and `d/ds ∫ ρ s = ∫ ρ'` at `s = 0`. A continuous metric supplies the dominating
density and compactness the uniform constant
(`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`). No differentiability of the
readouts in the chart coordinate is asked, and the manifold may have corners. -/
theorem densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le
    {ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b)
    {K : Set M} (hK : IsCompact K) (hoff : ∀ s, ∀ x ∉ K, ρ s x = ρ 0 x)
    (hi : Manifold.DensityIntegrable I (ρ 0))
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I) (extChartAt I x x))
    (hC : ∀ x₀ ∈ K, ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (ρ p.1) x₀ p.2 - Manifold.chartDensity I (ρ 0) x₀ p.2‖ ≤
        C * |p.1|)
    {ρ' : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ' : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b)
    (hderiv : ∀ x b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0) :
    Manifold.DensityIntegrable I ρ' ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s)) (Manifold.densityIntegral I ρ') 0 := by
  have hdlaw (s : ℝ) : ∀ x (L : E →L[ℝ] E) b, (ρ s - ρ 0) x (⇑L ∘ b) =
      |L.det| • (ρ s - ρ 0) x b := fun x L b ↦
    (congrArg₂ (· - ·) (hρ s x L b) (hρ 0 x L b)).trans (smul_sub _ _ _).symm
  -- Integrability near `0`: the increments are compactly supported and chart-continuous.
  have hi' : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (ρ s) := by
    filter_upwards [hc] with s hs
    rw [← add_sub_cancel (ρ 0) (ρ s)]
    exact (Manifold.densityIntegrable_add_and_densityIntegral_add I (hρ 0) (hdlaw s) hi
      (Manifold.densityIntegrable_of_continuousWithinAt I (hdlaw s) hK
        (fun x hx ↦ by rw [Pi.sub_apply, hoff s x hx, sub_self])
        fun x hx ↦ (hs x hx).sub (hc.self_of_nhds x hx))).1
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using fun x₀ hx₀ ↦
    exists_mem_nhds_norm_sub_le_mul_volumeDensity hρ (hC x₀ hx₀).choose_spec
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have hρ₀ : Manifold.DensityIntegrable I (fun x b ↦ χ x * dvol x b) :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hρ₀K : ∀ x ∈ K, ∀ b, ‖χ x * dvol x b‖ = dvol x b := fun x hx b ↦ by
    rw [hχK hx, Pi.one_apply, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Manifold.volumeDensity_nonneg I _ x b)]
  have hCt : ∀ x₀ ∈ t, C x₀ ≤ ∑ x₀ ∈ t, |C x₀| := fun x₀ hx₀ ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
      (fun _ _ ↦ abs_nonneg _) hx₀)
  have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b,
      ‖ρ s x b - ρ 0 x b‖ ≤ (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖χ x * dvol x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀)] with s hs x b
    rw [sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      rw [hρ₀K x hx b]
      exact (hs x₀ hx₀t x hxV b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCt x₀ hx₀t) (abs_nonneg _))
        (Manifold.volumeDensity_nonneg I _ x b))
    · rw [hoff s x hx, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  exact Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I hρ hρ' hi' hρ₀ hdom
    (N := ∅) (fun _ ↦ by simp) fun x _ b ↦ hderiv x b

end DensityFamily

end PseudoRiemannian
