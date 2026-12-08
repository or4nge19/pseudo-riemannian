/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian

/-!
# Green's formula for the linearized scalar curvature

The first variation of the scalar curvature along `g + s h` is
`δ scal = -⟨Ric, h⟩ + div div h - Δ tr_g h` (`IsLeviCivitaConnection.hasDerivAt_scalarCurvature`).
Its formal adjoint (Fischer–Marsden) moves the two derivatives of the divergence terms onto a
weight `φ`: `φ (div div h - Δ tr_g h) = ⟨h, Hess φ⟩ - (Δ φ) tr_g h + div J` for the explicit current
`J = φ (div h)♯ - (h(grad φ, ·))♯ - φ grad (tr_g h) + (tr_g h) grad φ`, so, by the divergence
theorem T3, `∫ φ (div div h - Δ tr_g h) dvol_g = ∫ ⟨h, Hess φ - (Δ φ) g⟩ dvol_g` for `h` vanishing
off a compact set. In every signature and with no orientation of `M`.

* `CovariantDerivative.divergence_eq_zero_of_isClosed`: the divergence vanishes off a closed set
  off which the field vanishes.
* `IsMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricInner_hessian`: the
  pointwise identity `div J = φ (div div h - Δ tr_g h) - (⟨h, Hess φ⟩ - (Δ φ) tr_g h)`, for any
  metric connection (two product rules, `divergence_smul` and
  `IsMetricCompatible.divergence_sharpL`, and `∇ (grad φ)♭ = Hess φ`).
* `densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`
  (namespace `IsLeviCivitaConnection`): **Green's formula**
  `∫ φ (div div h - Δ tr_g h) dvol_g = ∫ (⟨h, Hess φ⟩ - (Δ φ) tr_g h) dvol_g`, the right integrand
  being integrable; the left one is by
  `densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity`.

**Hypotheses** of the integral theorem: those of the divergence theorem T3 and of
`densityIntegral_divergence_sharpL_divergenceBilin_mul_volumeDensity_eq_zero`, with their verdicts
there (`I.Boundaryless`: ROUTE, FORCED in the closed theorem by the half-line). `h` of class `C²`
vanishing off a compact set makes `(div h)♯` and `grad (tr_g h)` of class `C¹` (FORCED there for
the double divergence). `φ` of class `C²`: ROUTE (it makes `grad φ`, hence `J`, of class `C¹`, and
`Hess φ` is the classical Hessian); no support condition on `φ`, since `J` vanishes with `h`.

## References

* A. E. Fischer, J. E. Marsden, *Deformations of the scalar curvature*, Duke Math. J. 42 (1975),
  519–547 (the formal adjoint `L*_g φ = Hess φ - (Δ φ) g - φ Ric`).
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), 1.174(e) and 4.C.
-/

open Bundle Set Filter Module PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

public section

namespace CovariantDerivative

omit [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- **The divergence vanishes off a closed set** off which the vector field vanishes: there the
field is the zero section near the point. -/
theorem divergence_eq_zero_of_isClosed [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {X : Π x : M, TangentSpace I x}
    {K : Set M} (hK : IsClosed K) (hXK : ∀ x ∉ K, X x = 0) {x : M} (hx : x ∉ K) :
    cov.divergence X x = 0 := by
  have h0 : X =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact hXK y hy
  have hd : MDiffAt (T% X) x := by
    refine (mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type _)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [hXK y hy]
    rfl
  rw [cov.divergence_congr_of_eventuallyEq hd (mdifferentiableAt_zeroSection ℝ _) h0]
  exact congrFun cov.divergence_zero x

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **The adjoint current of the linearized scalar curvature**, pointwise (Fischer–Marsden): for a
metric connection, a field of bilinear forms `h` and a function `φ`, the current
`J = φ (div h)♯ - (h(grad φ, ·))♯ - φ grad (tr_g h) + (tr_g h) grad φ` has
`div J = φ (div div h - Δ tr_g h) - (⟨h, Hess φ⟩ - (Δ φ) tr_g h)`, in every signature. The two
cross terms `(div h)(grad φ)` and `⟪grad φ, grad tr_g h⟫` cancel; `∇ (grad φ)♭ = Hess φ`
(`IsMetricCompatible.hessian_eq_inner_cov_gradient`). -/
theorem IsMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricInner_hessian
    (hcov : cov.IsMetricCompatible) {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {φ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hh : MDiffAt (TB% h) x)
    (hdh : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x)
    (htr : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) x) :
    cov.divergence ((φ • fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) -
        (fun y ↦ sharpL (TangentSpace I y) (h y (gradient I φ y))) -
        φ • gradient I (fun y ↦ metricTrace (h y)) +
        (fun y ↦ metricTrace (h y)) • gradient I φ) x =
      φ x * (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.laplacian (fun y ↦ metricTrace (h y)) x) -
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.laplacian φ x * metricTrace (h x)) := by
  have hφd : MDiffAt φ x := hφ.mdifferentiableAt two_ne_zero
  have htrd : MDiffAt (fun y ↦ metricTrace (h y)) x := htr.mdifferentiableAt two_ne_zero
  have hgφ : MDiffAt (T% (gradient I φ)) x := hφ.mdifferentiableAt_gradient
  have hgtr : MDiffAt (T% (gradient I (fun y ↦ metricTrace (h y)))) x :=
    htr.mdifferentiableAt_gradient
  have hJ₂ : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (h y (gradient I φ y))) x :=
    (hh.clm_bundle_apply hgφ).sharpL_bundle
  have hA : MDiffAt (T% (φ • fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y))) x :=
    hφd.smul_section hdh
  have hC : MDiffAt (T% (φ • gradient I (fun y ↦ metricTrace (h y)))) x := hφd.smul_section hgtr
  have hD : MDiffAt (T% ((fun y ↦ metricTrace (h y)) • gradient I φ)) x := htrd.smul_section hgφ
  have hHess : (innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L
      cov (gradient I φ) x = cov.hessian (trivial I M ℝ) φ x := by
    ext u v
    rw [hcov.hessian_eq_inner_cov_gradient hφ u v, ContinuousLinearMap.comp_apply,
      real_innerSL_apply]
  have hAB := mdifferentiableAt_sub_section hA hJ₂
  rw [cov.divergence_add (mdifferentiableAt_sub_section hAB hC) hD,
    cov.divergence_sub hAB hC, cov.divergence_sub hA hJ₂,
    cov.divergence_smul hdh hφd, hcov.divergence_sharpL hh hgφ, cov.divergence_smul hgtr hφd,
    cov.divergence_smul hgφ htrd, hHess, ← inner_gradient_left, ← inner_gradient_left,
    ← inner_gradient_left, inner_sharpL_right, PseudoInnerProductSpace.inner_comm
      (gradient I (fun y ↦ metricTrace (h y)) x)]
  simp only [laplacian]
  ring

end CovariantDerivative

namespace CovariantDerivative.IsLeviCivitaConnection

variable [I.Boundaryless] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {K : Set M} {φ : M → ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [I.Boundaryless] in
/-- **`φ (div div h - Δ tr_g h) dvol_g` is integrable** for `φ` continuous and `h` of class `C²`
vanishing off a compact set: the integrand is continuous and vanishes off the compact set
(`divergence_eq_zero_of_isClosed`). -/
theorem densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity
    (hcov : cov.IsLeviCivitaConnection) (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h)) (hφ : Continuous φ) :
    Manifold.DensityIntegrable I (fun x b ↦ φ x *
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.laplacian (fun y ↦ metricTrace (h y)) x) *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x b) := by
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  have htrK : ∀ x ∉ K, metricTrace (h x) = 0 := fun x hx ↦ by
    rw [hhK x hx, metricTrace, ContinuousLinearMap.comp_zero]
    simp
  have htr2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ hh.contMDiffOn
  have hV₁K : ∀ x ∉ K, sharpL (TangentSpace I x) (cov.divergenceBilin h x) = 0 := fun x hx ↦
    cov.sharpL_divergenceBilin_eq_zero_of_isClosed hK.isClosed hhK
      ((hh x).mdifferentiableAt (by norm_num)) hx
  have hV₂K : ∀ x ∉ K, gradient I (fun y ↦ metricTrace (h y)) x = 0 := fun _ hx ↦
    PseudoRiemannian.gradient_eq_zero_of_isClosed hK.isClosed htrK hx
  refine Manifold.densityIntegrable_mul_volumeDensity I hK (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  · rw [cov.divergence_eq_zero_of_isClosed hK.isClosed hV₁K hx,
      laplacian, cov.divergence_eq_zero_of_isClosed hK.isClosed hV₂K hx, sub_zero, mul_zero]
  · refine hφ.continuousAt.mul (ContinuousAt.sub ?_ ?_)
    · exact (cov.contMDiffAt_divergence (n := 0)
        (contMDiffAt_sharpL_divergenceBilin hcov hh x) (by simp)).continuousAt
    · exact (cov.contMDiffAt_divergence (n := 0) ((htr2 x).gradient (n := 1))
        (by simp)).continuousAt

/-- **Green's formula for the linearized scalar curvature** (Fischer–Marsden): for a Levi-Civita
connection of a `C²` metric, a field of bilinear forms `h` of class `C²` vanishing off a compact
set and `φ` of class `C²`, `⟨h, Hess φ⟩ - (Δ φ) tr_g h` is integrable against `dvol_g` and
`∫ φ (div div h - Δ tr_g h) dvol_g = ∫ (⟨h, Hess φ⟩ - (Δ φ) tr_g h) dvol_g`, in every signature.
The integrands differ by the divergence of the current `J`
(`IsMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricInner_hessian`), of
class `C¹` and vanishing off the compact set, which integrates to zero (the divergence theorem
T3). -/
theorem densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity
    (hcov : cov.IsLeviCivitaConnection) (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    Manifold.DensityIntegrable I (fun x b ↦
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.laplacian φ x * metricTrace (h x)) *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b) ∧
      Manifold.densityIntegral I (fun x b ↦ φ x *
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.laplacian (fun y ↦ metricTrace (h y)) x) *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b) =
      Manifold.densityIntegral I (fun x b ↦
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.laplacian φ x * metricTrace (h x)) *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b) := by
  have hlaw (f : M → ℝ) : ∀ x (L : E →L[ℝ] E) b, f x * Manifold.volumeDensity (n := k + 1) I
      (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (⇑L ∘ b) =
      |L.det| • (f x * Manifold.volumeDensity (n := k + 1) I
        (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  set vol : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ :=
    Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
  have htrK : ∀ x ∉ K, metricTrace (h x) = 0 := fun x hx ↦ by
    rw [hhK x hx, metricTrace, ContinuousLinearMap.comp_zero]
    simp
  have htr2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ hh.contMDiffOn
  set J : Π x : M, TangentSpace I x :=
    (φ • fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) -
      (fun y ↦ sharpL (TangentSpace I y) (h y (gradient I φ y))) -
      φ • gradient I (fun y ↦ metricTrace (h y)) +
      (fun y ↦ metricTrace (h y)) • gradient I φ with hJ_def
  -- `J` vanishes off `K` and is of class `C¹`.
  have hJK : ∀ x ∉ K, J x = 0 := fun x hx ↦ by
    have h1 := cov.sharpL_divergenceBilin_eq_zero_of_isClosed hK.isClosed hhK
      ((hh x).mdifferentiableAt (by norm_num)) hx
    have h2 := PseudoRiemannian.gradient_eq_zero_of_isClosed (I := I) hK.isClosed htrK hx
    have h3 : h x (gradient I φ x) = 0 := by rw [hhK x hx]; rfl
    simp only [hJ_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply', h1, h2, h3, htrK x hx,
      map_zero, smul_zero, zero_smul, sub_zero, add_zero]
  have hJ : ∀ x ∈ K, CMDiffAt 1 (T% J) x := fun x _ ↦ by
    have hφ1 : ContMDiffAt I 𝓘(ℝ) 1 φ x := (hφ x).of_le one_le_two
    have hgφ : CMDiffAt 1 (T% (gradient I φ)) x := (hφ x).gradient (n := 1)
    exact ((((hφ1.smul_section (contMDiffAt_sharpL_divergenceBilin hcov hh x)).sub_section
      ((((hh x).of_le one_le_two).clm_bundle_apply hgφ).sharpL_bundle)).sub_section
      (hφ1.smul_section ((htr2 x).gradient (n := 1)))).add_section
      (((htr2 x).of_le one_le_two).smul_section hgφ))
  have hdivJ (x : M) : cov.divergence J x =
      φ x * (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.laplacian (fun y ↦ metricTrace (h y)) x) -
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.laplacian φ x * metricTrace (h x)) :=
    hcov.isMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricInner_hessian
      (hφ x) ((hh x).mdifferentiableAt (by norm_num))
      ((contMDiffAt_sharpL_divergenceBilin hcov hh x).mdifferentiableAt one_ne_zero) (htr2 x)
  have hJi := hcov.densityIntegrable_divergence_mul_volumeDensity (k := k) hK hJK hJ
  have hJ0 := hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero (k := k) hK hJK hJ
  have hLi := densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity (k := k) hcov hK hhK
    hh hφ.continuous
  have h1 := Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hlaw _) (hlaw _) hLi hJi
  have hR : (fun x b ↦ φ x *
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.laplacian (fun y ↦ metricTrace (h y)) x) * vol x b) -
      (fun x b ↦ cov.divergence J x * vol x b) = fun x b ↦
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.laplacian φ x * metricTrace (h x)) * vol x b := by
    funext x b
    simp only [Pi.sub_apply, hdivJ]
    ring
  rw [hR, hJ0, sub_zero] at h1
  exact ⟨h1.1, h1.2.symm⟩

end CovariantDerivative.IsLeviCivitaConnection
