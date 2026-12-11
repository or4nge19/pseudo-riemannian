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

A real scalar field `φ` with potential `V` on a pseudo-Riemannian manifold of any dimension and
signature has the relative action
`S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`,
for fields of forms `G` that agree with the metric `g` off a compact set. It asks nothing of `φ`,
`V` or `g` at infinity: no integrability hypothesis is needed. Its first variation in the metric is
`d/ds S_φ(g + s h) = ½ ∫ ⟨h, T⟩_g dvol_g`, with `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` the
stress tensor `scalarFieldStress` (Hilbert's `T^{ab} = (2/√|g|) δS/δg_{ab}`): the inverse metric
varies by `-h(♯dφ, ♯dφ)` and the volume by `½ tr_g h dvol_g`. So the scalar field is a matter
model of `IsLeviCivitaConnection.action_stationary_iff`, and stationarity of the total action in
the metric is Einstein's equation with the scalar source.

The coupled system `IsEinsteinScalarSolution` adds the Klein–Gordon equation `□φ = V'(φ)` as a
conjunct of its own, for a field of class `C²` at every point and a true derivative `V'(φ)` (the
equations read with junk derivatives are satisfied by a step field). Einstein's equation implies
it only where `dφ ≠ 0` (`tests/EinsteinScalar.lean`); on a dense such set it implies it
everywhere. A constant field is a solution exactly at a critical point `c` of `V`, where `V(c)` is
a cosmological constant; on de Sitter space this gives solutions with `Λ + κ V(c) = 3 / ℓ²`
(`PseudoRiemannian.isEinsteinScalarSolution_const_deSitter_four`).

## Main definitions

* `PseudoRiemannian.IsEinsteinScalarSolution I M Λ κ φ V`: **the Einstein–scalar system**,
  `G + Λ g = κ T_φ` for the metric, `φ` of class `C²`, and `V` with derivative `□φ` at `φ` for
  its Levi-Civita connection.

## Main statements

* `PseudoRiemannian.hasDerivAt_scalarFieldAction`: **the first variation of the scalar-field
  action** is `½ ∫ ⟨h, T_φ⟩ dvol_g`, for a `C¹` field with `V(φ)` continuous and a continuous
  metric, on manifolds with corners.
* `PseudoRiemannian.contMDiff_scalarFieldStress`: the stress tensor of a `C¹` field is continuous.
* `CovariantDerivative.IsLeviCivitaConnection.action_stationary_scalarField_iff`: **the action
  principle of the Einstein–scalar system in the metric**: `S_rel + 2κ S_φ` is stationary under
  every compactly supported variation of the metric exactly when `G + Λ g = κ T_φ`.
* `PseudoRiemannian.laplacian_eq_deriv_of_satisfiesEinstein_scalarFieldStress`: Einstein's
  equation gives Klein–Gordon where `dφ ≠ 0`; `isEinsteinScalarSolution_iff_of_dense`: **if
  `dφ ≠ 0` on a dense set, the Einstein–scalar system is Einstein's equation**.
* `PseudoRiemannian.satisfiesEinstein_scalarFieldStress_const_iff`,
  `isEinsteinScalarSolution_const`, `isEinsteinScalarSolution_const_iff`: a constant field is
  vacuum energy `V(c)`, and solves the system exactly at a critical point of `V`.
* Analytic bricks: `ContDiffAt.exists_eventually_norm_comp_sub_le` (increments of a `C¹` family
  along a convergent parameter are `O(|s|)`, with no differentiability of the parameter);
  `PseudoInnerProductSpace.hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram` (the
  pointwise variation in a basis); `PseudoRiemannian.trace_inverse_comp_eq_trace_inChart`,
  `apply_inverse_apply_eq_trace_inChart` (`tr (B⁻¹ ∘ k)` and `α (B⁻¹ α)` in coordinates, for any
  field of forms `B`, invertible or not);
  `densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le` (**differentiation
  under the density integral from chart bounds `O(|s|)` on the increments**, with no
  differentiability of the readouts in the coordinate and on manifolds with corners).

## Hypotheses

Of `hasDerivAt_scalarFieldAction` (every deletion fails to compile).
* `h` vanishing off a compact set: FORCED. On flat `ℝ` with `φ = (1 + x²)⁻¹`, `V(t) = |t|^{3/2}`
  and `h = x² dx²`, the potential part of the relative action is the relative weighted volume
  `∫ V(φ) (√(1 + s x²) - 1) dx`, `V(φ) ~ |x|⁻³`, which is at least of order `s log (1/s)` for small
  `s > 0` (the falsifier of `hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`), while the
  kinetic part is `O(s)`; so the action is not differentiable at `0`, while
  `⟨h, T⟩ = x² (½ φ'² - V(φ)) ~ -|x|⁻¹` is not integrable and the formula reads the junk `0`.
  Argued, not compiled.
* `φ` of class `C¹`, `V(φ)`, `h` and the metric continuous: ROUTE (the chart readouts of the
  integrand are continuous in the coordinate and `C¹` in `s`, which gives the domination; a
  measurable version would need a measurable readout of `(G + s h_c)⁻¹`).
* `T2Space M`, `IsManifold I 1 M`: ROUTE (signatures of the density integral and of
  `Manifold.densityIntegrable_of_continuousWithinAt`). No boundarylessness: the variation moves no
  derivative of `h`, so no boundary term appears.

Of `action_stationary_scalarField_iff`: `hcov` FORCED, the families and the class binders as in
`IsLeviCivitaConnection.action_stationary_iff`; `φ` of class `C¹` and `V(φ)` continuous: the
inputs of
`hasDerivAt_scalarFieldAction` and of the continuity of `T_φ` (whose continuity is FORCED there:
`φ = |x|` on flat `ℝ` gives `T = (½ - V(|x|)) dx²` off `0` and `-V(0) dx²` at `0`). No `κ ≠ 0`.

Of the readouts. `dφ ≠ 0`: FORCED, compiled (`tests/EinsteinScalar.lean`: flat space, `φ ≡ 0`,
`V(φ) = φ`). `κ ≠ 0`: FORCED (at `κ = 0` Einstein's equation does not see `T`: flat space with
`φ = x²` on `ℝ`, `V = 0`, has `□φ = 2 ≠ 0`; argued). The dense set in
`isEinsteinScalarSolution_iff_of_dense`: FORCED, compiled
(`EinsteinScalarTest.not_isEinsteinScalarSolution_iff_satisfiesEinstein`). `φ` of class `C²`, `V`
of class `C¹`, a `C²` Levi-Civita connection: ROUTE (the conservation identity
`IsMetricCompatible.divergenceBilin_scalarFieldStress` and contracted Bianchi). `Nonempty M` in
`isEinsteinScalarSolution_const_iff`: FORCED (on an empty manifold both equations hold while
`V'(c) = 0` may fail).

## References

* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)*, Göttinger Nachrichten (1915).
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984), Appendix E.1.
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973), §3.3.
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

/-! ### The scalar field -/

section ScalarField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Local notation for a covector field, seen as a section of `T*M`. -/
local notation "TC% " α => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)

/-- **The stress tensor of a `C¹` scalar field is continuous**, when `V(φ)` is continuous (for
instance for a continuous potential), for a continuous metric of any signature: `dφ ⊗ dφ` and
`⟪∇φ, ∇φ⟫` are continuous. -/
theorem contMDiff_scalarFieldStress {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) {V : ℝ → ℝ}
    (hV : Continuous fun x ↦ V (φ x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% scalarFieldStress I φ V) := by
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% mvfderiv I φ) :=
    fun x ↦ contMDiffAt_trivial (n := 0) (hφ x)
  have hf : ContMDiff I 𝓘(ℝ) 0
      (fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y) / 2 + V (φ y)) :=
    contMDiff_zero_iff.2 ((((hφ.gradient (n := 0)).inner_bundle
      (hφ.gradient (n := 0))).continuous.div_const 2).add hV)
  exact ContMDiff.sub_section (fun x ↦ (hα x).smulRight_bundle (hα x))
    (hf.smul_section (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)))

/-- **The inverse of a perturbed metric on a continuous covector field is continuous**, near
`s = 0`: for continuous `h` and `α`, `y ↦ α ((g + s h)⁻¹ α)` is continuous at `y` for `(s, y)` near
`(0, x₀)`. In the chart at `x₀` it is `tr ((G + s h_c)⁻¹ ∘ (α ⊗ α)_c)`, and `G + s h_c` stays
invertible. -/
theorem eventually_continuousAt_apply_inverse_flatEquiv_add_smul
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% α))
    (x₀ : M) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), ContinuousAt (fun y ↦ α y (((flatEquiv (TangentSpace I y) :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + p.1 • h y).inverse (α y))) p.2 := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have hG : ContinuousOn (metricInChart I x₀) (extChartAt I x₀).target :=
    (contDiffOn_metricInChart (n := 0) x₀).continuousOn
  have hH : ContinuousOn (formInChart x₀ h) (extChartAt I x₀).target :=
    (contDiffOn_formInChart (n := 0) hh.contMDiffOn).continuousOn
  have hK : ContinuousOn (formInChart x₀ fun y ↦ (α y).smulRight (α y))
      (extChartAt I x₀).target :=
    (contDiffOn_formInChart (n := 0) fun y _ ↦
      ((hα y).smulRight_bundle (hα y)).contMDiffWithinAt).continuousOn
  have hc (F : E → E →L[ℝ] E →L[ℝ] ℝ) (hF : ContinuousOn F (extChartAt I x₀).target) :
      ContinuousAt (fun y ↦ F (extChartAt I x₀ y)) x₀ :=
    ((hF _ (mem_extChartAt_target x₀)).comp (continuousAt_extChartAt x₀).continuousWithinAt
      (extChartAt I x₀).mapsTo).continuousAt (extChartAt_source_mem_nhds x₀)
  have hadd (s₁ : ℝ) (q₁ : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) :
      ContinuousAt (fun p : ℝ × ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) ↦
        p.2.1 + p.1 • p.2.2) (s₁, q₁) :=
    (contDiffAt_add_smul_family (n := 0)
      (G := fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) ↦ q.1) (Hf := fun q ↦ q.2)
      contDiffAt_fst contDiffAt_snd).continuousAt
  have hA := (hadd 0 (metricInChart I x₀ (extChartAt I x₀ x₀),
    formInChart x₀ h (extChartAt I x₀ x₀))).comp_of_eq (continuousAt_fst.prodMk
      (((hc _ hG).comp (x := ((0 : ℝ), x₀)) continuousAt_snd).prodMk
        ((hc _ hH).comp (x := ((0 : ℝ), x₀)) continuousAt_snd))) rfl
  dsimp only [Function.comp_def] at hA
  have hA0 : metricInChart I x₀ (extChartAt I x₀ x₀) +
      (0 : ℝ) • formInChart x₀ h (extChartAt I x₀ x₀) =
        metricInChart I x₀ (extChartAt I x₀ x₀) := by
    ext v w
    simp
  have hinv0 : (metricInChart I x₀ (extChartAt I x₀ x₀) +
      (0 : ℝ) • formInChart x₀ h (extChartAt I x₀ x₀)).IsInvertible := by
    rw [hA0]
    exact isInvertible_metricInChart (mem_extChartAt_target x₀)
  filter_upwards [hA.eventually hinv0.eventually_nhds_of_finiteDimensional,
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x₀)] with p hp hps
  have hz : extChartAt I x₀ p.2 ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hps
  have hGH := (hadd p.1 (metricInChart I x₀ (extChartAt I x₀ p.2),
    formInChart x₀ h (extChartAt I x₀ p.2))).comp_continuousWithinAt_of_eq
      (continuousWithinAt_const.prodMk ((hG _ hz).prodMk (hH _ hz))) rfl
  dsimp only [Function.comp_def] at hGH
  have hF : ContinuousWithinAt (fun z ↦ LinearMap.trace ℝ E
      (((metricInChart I x₀ z + p.1 • formInChart x₀ h z).inverse).comp
        (formInChart x₀ (fun y ↦ (α y).smulRight (α y)) z)).toLinearMap)
      (extChartAt I x₀).target (extChartAt I x₀ p.2) :=
    continuous_trace.continuousAt.comp_continuousWithinAt
      ((hp.continuousAt_inverse_of_finiteDimensional.comp_continuousWithinAt_of_eq hGH
        rfl).clm_comp (hK _ hz))
  refine ((hF.comp (continuousAt_extChartAt' hps).continuousWithinAt (extChartAt I x₀).mapsTo
    ).continuousAt (extChartAt_source_mem_nhds' hps)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds' hps] with y hy
  rw [Function.comp_apply, ← formInChart_flatEquiv_add_smul]
  exact (apply_inverse_apply_eq_trace_inChart _ α (by simpa using hy)).symm

variable {n : ℕ} [Fact (finrank ℝ E = n)]

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- **The scalar-field Lagrangian density in a chart**: on the chart target, the readout of
`(½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h}` is
`(½ tr ((G + s h_c)⁻¹ ∘ (α ⊗ α)_c) + c) √|det (G + s h_c)|` on the model basis. -/
theorem chartDensity_inverse_flatEquiv_add_smul_mul_volumeDensity
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (c : M → ℝ) (s : ℝ) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (fun x b ↦ (2⁻¹ * α x (((flatEquiv (TangentSpace I x) :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (α x)) + c x) *
        Manifold.volumeDensity (n := n) I (fun y ↦ (flatEquiv (TangentSpace I y) :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b) x₀ z =
      (2⁻¹ * LinearMap.trace ℝ E (((metricInChart I x₀ z + s • formInChart x₀ h z).inverse).comp
          (formInChart x₀ (fun y ↦ (α y).smulRight (α y)) z)).toLinearMap +
        c ((extChartAt I x₀).symm z)) *
        √|(Matrix.of fun i j ↦ (metricInChart I x₀ z + s • formInChart x₀ h z)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have h1 := apply_inverse_apply_eq_trace_inChart (fun y ↦ (flatEquiv (TangentSpace I y) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) α (x := (extChartAt I x₀).symm z)
    (by simpa using (extChartAt I x₀).map_target hz)
  rw [(extChartAt I x₀).right_inv hz, formInChart_flatEquiv_add_smul] at h1
  have h2 := chartDensity_volumeDensity_eq_formInChart (n := n) (fun y ↦
    (flatEquiv (TangentSpace I y) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) hz
  rw [formInChart_flatEquiv_add_smul] at h2
  unfold Manifold.chartDensity at h2 ⊢
  beta_reduce
  rw [h2, h1]

/-- **Chart increments of the scalar-field Lagrangian density are `O(|s|)`**: for continuous
`h`, `α`, `c` and a continuous metric, the readouts in the chart at `x₀` of
`(½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h}` move by at most `C |s|` near `(0, φ x₀)`. The readout
is a `C¹` function of `s` and of the continuous coefficients `(G, h_c, (α ⊗ α)_c, c)`
(`contDiffAt_trace_inverse_add_smul_comp_mul_sqrt_abs_det`). -/
theorem exists_eventually_norm_chartDensity_inverse_flatEquiv_add_smul_sub_le
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% α))
    {c : M → ℝ} (hc : Continuous c) (x₀ : M) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (fun x b ↦ (2⁻¹ * α x (((flatEquiv (TangentSpace I x) :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + p.1 • h x).inverse (α x)) + c x) *
          Manifold.volumeDensity (n := n) I (fun y ↦ (flatEquiv (TangentSpace I y) :
            TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + p.1 • h y) x b) x₀ p.2 -
        Manifold.chartDensity I (fun x b ↦ (2⁻¹ * α x (((flatEquiv (TangentSpace I x) :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + (0 : ℝ) • h x).inverse (α x)) + c x) *
          Manifold.volumeDensity (n := n) I (fun y ↦ (flatEquiv (TangentSpace I y) :
            TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y) x b) x₀ p.2‖ ≤
        C * |p.1| := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have ht : (extChartAt I x₀).target ∈ 𝓝[range I] (extChartAt I x₀ x₀) :=
    extChartAt_target_mem_nhdsWithin x₀
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hu : ContinuousWithinAt (fun z ↦ (metricInChart I x₀ z, formInChart x₀ h z,
      formInChart x₀ (fun y ↦ (α y).smulRight (α y)) z, c ((extChartAt I x₀).symm z)))
      (range I) (extChartAt I x₀ x₀) :=
    (((contDiffOn_metricInChart (n := 0) x₀).continuousOn _ hz₀).mono_of_mem_nhdsWithin ht).prodMk
      ((((contDiffOn_formInChart (n := 0) hh.contMDiffOn).continuousOn _ hz₀).mono_of_mem_nhdsWithin
        ht).prodMk ((((contDiffOn_formInChart (n := 0) fun y _ ↦
          ((hα y).smulRight_bundle (hα y)).contMDiffWithinAt).continuousOn _ hz₀
          ).mono_of_mem_nhdsWithin ht).prodMk
            (hc.continuousAt.comp (continuousAt_extChartAt_symm x₀)).continuousWithinAt))
  obtain ⟨C, hC⟩ := ContDiffAt.exists_eventually_norm_comp_sub_le
    (contDiffAt_trace_inverse_add_smul_comp_mul_sqrt_abs_det
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) (isInvertible_metricInChart hz₀)) hu
  refine ⟨C, ?_⟩
  filter_upwards [hC, prod_mem_prod univ_mem ht] with p hp hpt
  rw [chartDensity_inverse_flatEquiv_add_smul_mul_volumeDensity h α c _ hpt.2,
    chartDensity_inverse_flatEquiv_add_smul_mul_volumeDensity h α c _ hpt.2]
  exact hp

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))

omit [IsManifold I 1 M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- **The first variation of the scalar-field Lagrangian density at a point**, on every frame:
`d/ds (½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h} = -½ ⟨h, α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g⟩_g dvol_g` at
`s = 0` (`hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram` on the model basis, and
the `|det|` law). -/
theorem hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (c : M → ℝ) (x : M) (b : Fin n → E) :
    HasDerivAt (fun s : ℝ ↦ (2⁻¹ * α x (((flatEquiv (TangentSpace I x) :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (α x)) + c x) *
        Manifold.volumeDensity (n := n) I (fun y ↦ (flatEquiv (TangentSpace I y) :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b)
      (-(2⁻¹ * metricInner (h x) ((α x).smulRight (α x) -
          ((inner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) / 2 +
            c x) • PseudoInnerProductSpace.innerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) * dvol x b)) 0 := by
  let e : Basis (Fin n) ℝ (TangentSpace I x) := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hv (g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
      Manifold.volumeDensity (n := n) I g x b =
        |(LinearMap.toContinuousLinearMap
          ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)).det| *
          √|(Matrix.of fun i j ↦ g x (e i) (e j)).det| :=
    Manifold.apply_eq_abs_det_smul_apply_finBasis I (Manifold.volumeDensity_comp I g) x b
  have hgram : √|(Matrix.of fun i j ↦ inner ℝ (e i) (e j) : Matrix (Fin n) (Fin n) ℝ).det| =
      √|(Matrix.of fun i j ↦ (PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (e i) (e j)).det| := by
    congr 3
    ext i j
    exact (PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) _ _).symm
  refine (((hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram e (h x) (α x)
    (c x)).const_mul |(LinearMap.toContinuousLinearMap
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)).det|).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · rw [hv, ← hgram]
    ring
  · beta_reduce
    rw [hv]
    ring

omit [IsManifold I 1 M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- **The first variation of the scalar-field Lagrangian density at a point**, in terms of the
stress tensor: `d/ds (½ (g + s h)⁻¹(dφ, dφ) + V(φ)) dvol_{g + s h} = -½ ⟨h, T⟩_g dvol_g` at `s = 0`,
`T = scalarFieldStress I φ V`. -/
theorem hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity_scalarFieldStress
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (φ : M → ℝ) (V : ℝ → ℝ)
    (x : M) (b : Fin n → E) :
    HasDerivAt (fun s : ℝ ↦ (2⁻¹ * mvfderiv I φ x (((flatEquiv (TangentSpace I x) :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (mvfderiv I φ x)) +
          V (φ x)) * Manifold.volumeDensity (n := n) I (fun y ↦ (flatEquiv (TangentSpace I y) :
            TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b)
      (-(2⁻¹ * metricInner (h x) (scalarFieldStress I φ V x) * dvol x b)) 0 := by
  rw [scalarFieldStress, gradient]
  exact hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity h (mvfderiv I φ) (fun y ↦ V (φ y))
    x b

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- **The first variation of the scalar-field action**, in every dimension and signature, on
manifolds with corners, with no integrability at infinity: for a `C¹` field `φ`, a potential `V`
with `V(φ)` continuous (for instance a continuous potential), a continuous metric `g` and a
continuous field of forms `h` vanishing off a compact set, the relative action
`S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`
has `d/ds S_φ(g + s h) = ½ ∫ ⟨h, T⟩_g dvol_g` at `s = 0`, with `T = scalarFieldStress I φ V`, the
stress tensor `dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` (Hilbert's `T^{ab} = (2/√|g|) δS/δg_{ab}`). The
integrand moves only on the compact set, by `O(|s|) dvol_g`
(`exists_eventually_norm_chartDensity_inverse_flatEquiv_add_smul_sub_le`); differentiation under
the integral (`densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le`) reduces
it to the pointwise variation (`hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity`). -/
theorem hasDerivAt_scalarFieldAction {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) {V : ℝ → ℝ}
    (hV : Continuous fun x ↦ V (φ x)) {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x b ↦
        (2⁻¹ * mvfderiv I φ x (((flatEquiv (TangentSpace I x) :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (mvfderiv I φ x)) +
            V (φ x)) * Manifold.volumeDensity (n := n) I (fun x ↦ (flatEquiv (TangentSpace I x) :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) x b -
          (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b))
      (2⁻¹ * Manifold.densityIntegral I (fun x b ↦
        metricInner (h x) (scalarFieldStress I φ V x) * dvol x b)) 0 := by
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% mvfderiv I φ) :=
    fun x ↦ contMDiffAt_trivial (n := 0) (hφ x)
  have hbg : Continuous fun x ↦ 2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x) :=
    (continuous_const.mul ((hφ.gradient (n := 0)).inner_bundle
      (hφ.gradient (n := 0))).continuous).add hV
  have hsec (s : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (TB% fun y ↦ (flatEquiv (TangentSpace I y) :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) :=
    ((contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).add_section
      (hh.const_smul_section (a := s))).congr fun y ↦ by
        simp only [coe_flatEquiv, Pi.add_apply, Pi.smul_apply]
  have hgK : ∀ x ∉ K, ∀ s : ℝ, (flatEquiv (TangentSpace I x) :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x = flatEquiv (TangentSpace I x) :=
    fun x hx s ↦ by
      rw [hhK x hx]
      ext a d
      rw [add_apply, add_apply, smul_apply, zero_apply, smul_apply, zero_apply, smul_eq_mul,
        mul_zero, add_zero]
  set ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → ℝ := fun s x b ↦
    (2⁻¹ * mvfderiv I φ x (((flatEquiv (TangentSpace I x) :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (mvfderiv I φ x)) +
        V (φ x)) * Manifold.volumeDensity (n := n) I (fun x ↦ (flatEquiv (TangentSpace I x) :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) x b -
      (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b with hρ
  set ρ' : Π x : M, (Fin n → TangentSpace I x) → ℝ := fun x b ↦
    -(2⁻¹ * metricInner (h x) (scalarFieldStress I φ V x) * dvol x b) with hρ'
  have hlaw : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b := fun s x L b ↦ by
    simp only [hρ, Manifold.volumeDensity_comp, smul_eq_mul]
    ring
  have hoff : ∀ s, ∀ x ∉ K, ρ s x = ρ 0 x := fun s x hx ↦ funext fun b ↦ by
    simp only [hρ, Manifold.volumeDensity, hgK x hx]
  have hρ0 : ρ 0 = 0 := by
    funext x b
    simp only [hρ, flatEquiv_add_zero_smul, inverse_flatEquiv]
    simp only [coe_flatEquiv, gradient, inner_sharpL_left, sub_self, Pi.zero_apply]
  have hi : Manifold.DensityIntegrable I (ρ 0) := by
    rw [hρ0]
    exact Manifold.densityIntegrable_zero I
  have hq : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, ContinuousAt (fun y ↦ mvfderiv I φ y
      (((flatEquiv (TangentSpace I y) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) +
        s • h y).inverse (mvfderiv I φ y))) y :=
    hK.eventually_forall_of_forall_eventually fun x₀ _ ↦
      eventually_continuousAt_apply_inverse_flatEquiv_add_smul hh hα x₀
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I) (extChartAt I x x) :=
    hq.mono fun s hs x hx ↦
      (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I
        ((continuousAt_const.mul (hs x hx)).add hV.continuousAt) (hsec s x)).sub
        (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I hbg.continuousAt
          (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
  have hC : ∀ x₀ ∈ K, ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (ρ p.1) x₀ p.2 - Manifold.chartDensity I (ρ 0) x₀ p.2‖ ≤
        C * |p.1| := fun x₀ _ ↦
    (exists_eventually_norm_chartDensity_inverse_flatEquiv_add_smul_sub_le hh hα hV x₀).imp
      fun C hC ↦ hC.mono fun p hp ↦
        (le_of_eq (congrArg norm (sub_sub_sub_cancel_right _ _ _))).trans hp
  have hρ'law : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b := fun x L b ↦ by
    simp only [hρ', Manifold.volumeDensity_comp, smul_eq_mul]
    ring
  have hderiv : ∀ x (b : Fin n → E), HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0 := fun x b ↦
    (hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity_scalarFieldStress h φ V x
      b).sub_const _
  have hρ'e : ρ' = (-2⁻¹ : ℝ) • fun x b ↦
      metricInner (h x) (scalarFieldStress I φ V x) * dvol x b := by
    funext x b
    simp only [hρ', Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨-, hD⟩ := densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le
    hlaw hK hoff hi hc hC hρ'law hderiv
  refine hD.neg.congr_deriv ?_
  rw [hρ'e, Manifold.densityIntegral_const_smul I fun x L b ↦ by
    rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm], smul_eq_mul]
  ring

end ScalarField

end PseudoRiemannian

namespace CovariantDerivative.IsLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- **The action principle of the Einstein–scalar system in the metric**, in every dimension and
signature, at every coupling, with no integrability at infinity: for a `C²` metric `g` with
Levi-Civita connection `∇` on a smooth boundaryless manifold, a `C¹` field `φ` and a potential `V`
with `V(φ)` continuous, the total action
`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ S_φ(gₛ)`, with the relative scalar
action `S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`, is stationary
at `s = 0` along every family of `C²` metrics `gₛ = g + s h` with Levi-Civita connections, for
every symmetric `C²` field `h` vanishing off a compact set, exactly when `g` solves Einstein's
equation `G + Λ g = κ T` with the scalar stress tensor `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g`.
The matter variation is `hasDerivAt_scalarFieldAction`, `T` is continuous
(`contMDiff_scalarFieldStress`) and symmetric, and `action_stationary_iff` applies. -/
theorem action_stationary_scalarField_iff (hcov : cov.IsLeviCivitaConnection) (Λ κ : ℝ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) {V : ℝ → ℝ} (hV : Continuous fun x ↦ V (φ x)) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x =
          (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x b ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
                Manifold.volumeDensity (n := k + 1) I (gs s).metric x b -
              (cov.scalarCurvature x - 2 * Λ) * dvol x b) +
            2 * κ * -Manifold.densityIntegral I (fun x b ↦
              (2⁻¹ * mvfderiv I φ x (((gs s).metric x).inverse (mvfderiv I φ x)) + V (φ x)) *
                  Manifold.volumeDensity (n := k + 1) I (gs s).metric x b -
                (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b)) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) :=
  hcov.action_stationary_iff Λ κ (contMDiff_scalarFieldStress hφ hV)
    (fun _ a b ↦ scalarFieldStress_apply_comm a b)
    (fun G ↦ -Manifold.densityIntegral I fun x b ↦
      (2⁻¹ * mvfderiv I φ x ((G x).inverse (mvfderiv I φ x)) + V (φ x)) *
          Manifold.volumeDensity (n := k + 1) I G x b -
        (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b)
    fun _ hh _ _ hK hhK ↦ hasDerivAt_scalarFieldAction hφ hV (hh.of_le (by norm_num)) hK hhK

end CovariantDerivative.IsLeviCivitaConnection

namespace PseudoRiemannian

/-! ### The coupled Einstein–scalar system -/

section Coupled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 1]

variable (I M) in
/-- **The Einstein–scalar system**, classical solutions: the metric solves Einstein's equation
`G + Λ g = κ T` with the stress tensor `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` of the field `φ`, the
field is `C²` at every point, and `V` has derivative `□φ` at `φ` there: the Klein–Gordon
equation `□φ = V'(φ)` for the metric's Levi-Civita connection, with `V'(φ)` a true derivative
(the convention of `JT.IsSolutionOn`). Junk derivatives do not count: the step field
`1_{x > 0}` and the kink of `|·|` satisfy the equations read with `mvfderiv` and `deriv`, which
are `0` where they are not differentiable (`EinsteinScalarTest.step_not_isEinsteinScalarSolution`,
`abs_not_isEinsteinScalarSolution`). The field equation is a conjunct of its own: Einstein's
equation implies it only where `dφ ≠ 0`
(`laplacian_eq_deriv_of_satisfiesEinstein_scalarFieldStress`), and the flat metric with
`φ ≡ 0`, `V(φ) = φ` solves Einstein's equation at every coupling while `□φ = 0 ≠ 1 = V'(φ)`
(`EinsteinScalarTest.satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon`,
`tests/EinsteinScalar.lean`). -/
@[expose] def IsEinsteinScalarSolution (Λ κ : ℝ) (φ : M → ℝ) (V : ℝ → ℝ) : Prop :=
  PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) ∧
    ∀ x, ContMDiffAt I 𝓘(ℝ) 2 φ x ∧ HasDerivAt V ((leviCivitaConnection I M).laplacian φ x) (φ x)

omit [T2Space M] [IsManifold I 2 M] in
/-- **The stress tensor of a constant field is vacuum energy**: `T = -V(c) g`. -/
theorem scalarFieldStress_const (c : ℝ) (V : ℝ → ℝ) :
    scalarFieldStress I (fun _ : M ↦ c) V = fun x ↦ ((-V c) • PseudoInnerProductSpace.innerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  funext x
  ext u v
  rw [scalarFieldStress_apply, gradient_const, Pi.zero_apply,
    PseudoInnerProductSpace.inner_zero_left, mvfderiv_const, smul_apply, smul_apply,
    PseudoInnerProductSpace.innerSL_apply, smul_eq_mul, zero_apply, zero_apply]
  ring

/-- **Einstein's equation with the stress tensor of a constant field** `φ ≡ c` is the vacuum
equation with cosmological constant `Λ + κ V(c)`. -/
theorem satisfiesEinstein_scalarFieldStress_const_iff {Λ κ : ℝ} (c : ℝ) (V : ℝ → ℝ) :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I (fun _ ↦ c) V) ↔
      PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * V c) 1 0 := by
  rw [scalarFieldStress_const]
  exact satisfiesEinstein_smul_innerSL_iff.trans (by rw [mul_neg, sub_neg_eq_add])

/-- **A constant field at a critical point of the potential solves the Einstein–scalar system**
when the metric solves the vacuum equation with cosmological constant `Λ + κ V(c)`: `V` has
derivative `0` at `c`. -/
theorem isEinsteinScalarSolution_const {Λ κ c : ℝ} {V : ℝ → ℝ}
    (h : PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * V c) 1 0) (hc : HasDerivAt V 0 c) :
    IsEinsteinScalarSolution I M Λ κ (fun _ ↦ c) V :=
  ⟨(satisfiesEinstein_scalarFieldStress_const_iff c V).2 h, fun x ↦ ⟨contMDiffAt_const, by
    rw [laplacian_const, Pi.zero_apply]
    exact hc⟩⟩

/-- **A constant field solves the Einstein–scalar system exactly at a critical point of the
potential, where its potential is a cosmological constant**: `φ ≡ c` solves it iff
`G + (Λ + κ V(c)) g = 0` and `V` has derivative `0` at `c`. -/
theorem isEinsteinScalarSolution_const_iff [Nonempty M] {Λ κ : ℝ} (c : ℝ) (V : ℝ → ℝ) :
    IsEinsteinScalarSolution I M Λ κ (fun _ ↦ c) V ↔
      PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * V c) 1 0 ∧ HasDerivAt V 0 c := by
  rw [IsEinsteinScalarSolution, satisfiesEinstein_scalarFieldStress_const_iff, laplacian_const]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ (h (Classical.arbitrary M)).2, fun h _ ↦ ⟨contMDiffAt_const, h⟩⟩

end Coupled

section KleinGordon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 2]
  {Λ κ : ℝ} {φ : M → ℝ} {V : ℝ → ℝ}

/-- **Einstein's equation with a scalar source gives Klein–Gordon where `dφ ≠ 0`**, for the
metric: a solution of `G + Λ g = κ T_φ` with `κ ≠ 0` has `□φ = V'(φ)` at every point where `φ` is
`C²`, `V` is differentiable at `φ x` and `dφ ≠ 0` (conservation of `T_φ`,
`SatisfiesEinstein.kleinGordon_of_scalarFieldStress`). The hypothesis `dφ ≠ 0` is FORCED
(`tests/EinsteinScalar.lean`). -/
theorem laplacian_eq_deriv_of_satisfiesEinstein_scalarFieldStress
    (h : PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V)) (hκ : κ ≠ 0)
    {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x))
    (hdφ : mvfderiv I φ x ≠ 0) : (leviCivitaConnection I M).laplacian φ x = deriv V (φ x) :=
  SatisfiesEinstein.kleinGordon_of_scalarFieldStress (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) h hκ hφ hV hdφ

/-- **Where `dφ ≠ 0` on a dense set, the Einstein–scalar system is Einstein's equation**: for a
`C²` field and a `C¹` potential with `κ ≠ 0`, Klein–Gordon holds on the dense set
(`laplacian_eq_deriv_of_satisfiesEinstein_scalarFieldStress`) and both sides are continuous, so
it holds everywhere. -/
theorem isEinsteinScalarSolution_iff_of_dense (hκ : κ ≠ 0) (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hV : ContDiff ℝ 1 V) (hd : Dense {x | mvfderiv I φ x ≠ 0}) :
    IsEinsteinScalarSolution I M Λ κ φ V ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) := by
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (2 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  have : ContMDiffCovariantDerivative (leviCivitaConnection I M) 0 :=
    ContMDiffCovariantDerivative.of_le _ (n := 2) (by norm_num) (by norm_num)
  refine ⟨And.left, fun h ↦ ⟨h, fun x ↦ ⟨hφ x, ?_⟩⟩⟩
  rw [congrFun (Continuous.ext_on hd
    (contMDiff_zero_iff.1 ((leviCivitaConnection I M).contMDiff_laplacian
      (hφ.of_le (by norm_num))))
    ((hV.continuous_deriv le_rfl).comp hφ.continuous) fun x hx ↦
      laplacian_eq_deriv_of_satisfiesEinstein_scalarFieldStress h hκ (hφ x)
        ((hV.differentiable one_ne_zero) (φ x)) hx) x, Function.comp_apply]
  exact ((hV.differentiable one_ne_zero) (φ x)).hasDerivAt

end KleinGordon

end PseudoRiemannian
