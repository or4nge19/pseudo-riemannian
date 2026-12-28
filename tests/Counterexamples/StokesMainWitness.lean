/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.StokesBoundaryWitness

/-!
# Falsifiers of the hypotheses of the Stokes formula on a manifold

Each theorem applies the Stokes formula
`DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space` to a datum
meeting every hypothesis but one and derives `False`, so it compiles both that the other hypotheses
hold and that the conclusion fails. The datum: the lower half-plane `A` of `ℝ²`, the
box `Kb = [0, 1] × [-1, 1]`, and the smooth twisted form `ηs = ± φ (x⁰) ψ (x¹) dx⁰` supported in
`Kb`. Along the honest parametrization `fL` of the axis every hypothesis holds, so the integral of
`dηs` over `A` is the boundary integral along `fL`, nonzero (`lhs_ηs_eq`, `rhs_fL_ne_zero`).

* `hodd`: the even form `ηe x _ = ηs x ζ₀` has the same `d` over `A` and the opposite boundary
  integral (`not_odd_ηe`);
* `hηK`: at `K = ∅` the remaining hypotheses are vacuous for the constant `fc5`, whose boundary
  integral is `0` (`not_eq_zero_of_notMem_empty`);
* `hfi`: the double cover `fd` of the axis segment doubles the boundary integral
  (`not_injOn_fd`);
* `hfr`: the map `fi`, `fL` on `t ≤ 2` and a parallel interior segment beyond, doubles it too; no
  vector is outward at its interior points, so its orientation is unconstrained there
  (`not_hfr_fi`);
* `hcov`: `fc5` misses `Kb` (`not_hcov_fc5`);
* `hout`: the inward-first `-ĩ` flips the sign (`not_hout_neg`).

In the integrability of the boundary density,
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space`, injectivity is
forced by `fp`, which covers the axis segment once in every period `3` and jumps off `Kb` in
between: its boundary density is periodic and nonzero (`not_injOn_fp`); `hfr` is forced by `fq`,
which runs once in every period along a segment inside `A` at a height of its own
(`not_hfr_fq`).

In the image theorem, `DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq`, continuity
of `invFunOn h P` is forced by a fold: `Pf = {x¹ < -1} ∪ {x¹ ≥ 0}` with its lower piece moved up
by `e₁` onto `{x¹ < 0}`, so that the image is the plane, where `dσg` integrates to `0`, while the
edge `{x¹ = 0}` of `Pf` lands inside it and carries a nonzero boundary integral, with no vector
outward from the image (`not_continuousWithinAt_invFunOn_fold`).
-/

@[expose] public section

open Bundle Set Filter MeasureTheory Module Function
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace DifferentialForm.MainHypothesesWitness

open DifferentialForm.BoundarySideWitness DifferentialForm.PolyhedronWitness
  DifferentialForm.BoundaryHypothesesWitness DifferentialForm.ImageHypothesesWitness

local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 1 + 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ℝ = 1) := ⟨by simp⟩

/-- The box `[0, 1] × [-1, 1]`. -/
def Kb : Set (Fin 2 → ℝ) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 1}

/-- The smooth coefficient `φ (x⁰) ψ (x¹)`. -/
def gs (x : Fin 2 → ℝ) : ℝ := φ (x 0) * ψ (x 1)

/-- The `1`-form `dx⁰`. -/
def dx0 : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.proj 0)

/-- The smooth twisted `1`-form `± φ (x⁰) ψ (x¹) dx⁰`. -/
def ηs (x : Fin 2 → ℝ) (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (ζ.frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs x) • dx0

theorem ηs_neg (x : Fin 2 → ℝ) (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    ηs x (-ζ) = -ηs x ζ := by
  ext v
  simp [ηs, Orientation.frameSign_neg]

theorem isClosed_Kb : IsClosed Kb :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage (continuous_apply 1))

theorem A_inter_Kb : A ∩ Kb = Ksq := by
  ext p
  simp only [A, Kb, Ksq, mem_inter_iff, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨h1, h0, h2, -⟩
    exact ⟨h0, h2, h1⟩
  · rintro ⟨h0, h2, h1⟩
    exact ⟨h1, h0, h2, h1.trans zero_le_one⟩

theorem isCompact_A_inter_Kb : IsCompact (A ∩ Kb) := by
  rw [A_inter_Kb]
  exact isCompact_Ksq

theorem mem_Kb_of_gs_ne_zero {x : Fin 2 → ℝ} (h : gs x ≠ 0) : x ∈ Kb := by
  have hφ : support φ = Metric.ball (1 / 2 : ℝ) (1 / 2) := φ.support_eq
  have hψ : support ψ = Metric.ball (0 : ℝ) 1 := ψ.support_eq
  have h0 : x 0 ∈ Metric.ball (1 / 2 : ℝ) (1 / 2) := hφ ▸ left_ne_zero_of_mul h
  have h2 : x 1 ∈ Metric.ball (0 : ℝ) 1 := hψ ▸ right_ne_zero_of_mul h
  rw [Real.ball_eq_Ioo] at h0 h2
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

theorem gs_of_notMem {x : Fin 2 → ℝ} (hx : x ∉ Kb) : gs x = 0 :=
  not_not.1 fun h ↦ hx (mem_Kb_of_gs_ne_zero h)

theorem ηs_of_notMem {x : Fin 2 → ℝ} (hx : x ∉ Kb) : ηs x = 0 := by
  funext ζ
  simp [ηs, gs_of_notMem hx]

theorem contDiff_gs : ContDiff ℝ 1 gs :=
  (φ.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).mul
    (ψ.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))

theorem det_tangentCoordChange (x y : Fin 2 → ℝ) :
    (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det = 1 := by
  simp [ContinuousLinearMap.det]

/-- A twisted form that is smooth at a fixed orientation is smooth in the sense of the Stokes
hypotheses: on the model space the preferred chart transitions are the identity. -/
theorem contMDiffAt_of_contDiff {η : (Fin 2 → ℝ) → Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)) →
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ} (x : Fin 2 → ℝ) (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)))
    (hη : ContDiff ℝ 1 fun y ↦ η y ζ) :
    ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y : Fin 2 → ℝ ↦
        TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ] Trivial (Fin 2 → ℝ) ℝ y) y (η y
          (if 0 < (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det then ζ else -ζ))) x := by
  have hread : (fun y ↦ (trivializationAt ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y : Fin 2 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ]
        Trivial (Fin 2 → ℝ) ℝ y) x ⟨y, η y
          (if 0 < (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det then ζ else -ζ)⟩).2) =
      fun y ↦ η y ζ := by
    funext y
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      det_tangentCoordChange, zero_lt_one, ↓reduceIte]
    exact inCoordinates_tangent_trivial_modelSpace x y _
  rw [← contMDiffWithinAt_univ]
  refine contMDiffWithinAt_section_iff.2 ?_
  rw [hread]
  exact hη.contDiffWithinAt.contMDiffWithinAt

theorem contDiff_ηs (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    ContDiff ℝ 1 fun y ↦ ηs y ζ :=
  ((contDiff_const.mul contDiff_gs).smul contDiff_const)

theorem polyhedralAt (x : Fin 2 → ℝ) : Manifold.IsLocallyPolyhedralAt 𝓘(ℝ, Fin 2 → ℝ) 1 A x :=
  let ⟨_, _, _, _, hx⟩ := polyhedral x
  Manifold.isLocallyPolyhedralAt_of_eventuallyEq hx

theorem regularBoundary_inter_Kb_subset :
    Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ Kb ⊆ range fL := fun x hx ↦
  K_subset_range_fL (regularBoundary_inter_Ksq_subset_K
    ⟨hx.1, by
      rw [← A_inter_Kb]
      exact ⟨Manifold.regularBoundary_subset 𝓘(ℝ, Fin 2 → ℝ) 1 A hx.1, hx.2⟩⟩)

theorem hcov_fL_Kb (x₀ : Fin 2 → ℝ) : Measure.hausdorffMeasure ((1 : ℕ) : ℝ)
    (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀ '' ((Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ Kb) \
      range fL ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).source)) = 0 := by
  rw [sdiff_eq_empty.2 regularBoundary_inter_Kb_subset]
  simp

/-- The boundary density of `ηs` along a map whose derivative is `fL`: `-gs (F y) |b 0|`. -/
theorem density_ηs {F : ℝ → Fin 2 → ℝ} {y : ℝ}
    (hF : HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ ηs x (ĩ y ξ₀)) y) y b =
      -(gs (F y) * |b 0|) := by
  have hζ : (-ζ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) = -1 := by
    rw [Orientation.frameSign_neg, ζ₀, Module.Basis.frameSign_orientation, Basis.det_self]
    simp
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ ηs x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * (((ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (F y)) *
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, proj_mfderiv_of_hasFDerivAt hF, ĩ_ξ₀, hζ, frameSign_fin_one ξ₀ b, frameSign_ξ₀,
    ← sign_mul_self (b 0)]
  ring

theorem gs_fL (y : ℝ) : gs (fL y) = φ y := by
  simp [gs, fL, ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)]

/-- The honest boundary integral of `ηs`, `-(∫ φ) |c|`, read on the model basis. -/
theorem rhs_fL_eq : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) =
    ∫ y, -(φ y * |finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|)
      ∂(finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar := by
  rw [Manifold.densityIntegral_modelSpace]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (density_ηs fL.hasFDerivAt _).trans (by rw [gs_fL]))

theorem rhs_fL_ne_zero : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) ≠ 0 := by
  rw [rhs_fL_eq, integral_neg, integral_mul_const]
  exact neg_ne_zero.2 (mul_ne_zero φ.integral_pos.ne' (abs_ne_zero.2 (Basis.ne_zero _ 0)))

theorem hbi_fL : Manifold.DensityIntegrable 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) :=
  DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space 𝓘(ℝ, Fin 2 → ℝ)
    (A := A) (K := Kb) ηs_neg (fun _ ↦ ηs_of_notMem) (fun x _ ↦ polyhedralAt x)
    isCompact_A_inter_Kb (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩)
    (f := fL) (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt) injective_fL.injOn
    (fun y _ ↦ axis_subset_regularBoundary (by simp [fL])) (ĩ := ĩ) (hout_fL_univ Kb)
    (fun _ ↦ ξ₀)

open Classical in
/-- **The honest instance**: every hypothesis holds for `ηs` and `fL`, so the integral of `dηs`
over `A` is the boundary integral along `fL`. -/
theorem lhs_ηs_eq : Manifold.densityIntegral 𝓘(ℝ, Fin 2 → ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, Fin 2 → ℝ) (fun _ ↦ ζ₀) fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv 𝓘(ℝ, Fin 2 → ℝ) ηs x ζ₀ else 0) =
    Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) :=
  DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) (Z := ∅) isClosed_Kb ηs_neg (fun _ ↦ ηs_of_notMem)
    (fun x _ _ ↦ polyhedralAt x) isCompact_A_inter_Kb (fun _ ↦ by simp)
    (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩) (f := fL)
    (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt) injective_fL.injOn
    (fun y _ ↦ axis_subset_regularBoundary (by simp [fL])) hcov_fL_Kb (ĩ := ĩ) (hout_fL_univ Kb)
    (fun _ ↦ ζ₀) (fun _ ↦ ξ₀) hbi_fL

/-- A constant map missing `Kb`. -/
theorem fc5_notMem_Kb (y : ℝ) : fc5 y ∉ Kb := fun h ↦ by
  have h1 := h.2.2
  norm_num [fc5] at h1

theorem rhs_fc5 (ĩ' : ℝ → Orientation ℝ ℝ (Fin 1) → Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 (fun x ↦ ηs x (ĩ' y ξ₀)) y) = 0 := by
  refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 (fun x ↦ ηs x (ĩ' y ξ₀)) y) y b =
      ξ₀.frameSign b * (((ĩ' y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fc5 y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, gs_of_notMem (fc5_notMem_Kb y), mul_zero, zero_mul, mul_zero]
  rfl

theorem hbi_fc5 (ĩ' : ℝ → Orientation ℝ ℝ (Fin 1) → Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    Manifold.DensityIntegrable 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5
        (fun x ↦ ηs x (ĩ' y ξ₀)) y) := by
  rw [rhs_fc5]
  exact Manifold.densityIntegrable_zero _

open Classical in
/-- **`η = 0` off `K` is forced in the Stokes formula**: at `K = ∅` every other hypothesis holds
for `ηs` and the constant `fc5`, vacuously, and the boundary integral is `0` while the integral of
`dηs` over `A` is not. -/
theorem not_eq_zero_of_notMem_empty : ¬ ∀ x ∉ (∅ : Set (Fin 2 → ℝ)), ηs x = 0 := fun h ↦ by
  have e := DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (I₀ := 𝓘(ℝ, ℝ)) (A := A) (K := ∅) (Z := ∅) isClosed_empty ηs_neg h
    (fun _ h ↦ h.2.elim)
    (by rw [inter_empty]; exact isCompact_empty) (fun _ ↦ by simp) (fun _ h ↦ h.2.elim)
    (f := fc5) (fun _ h ↦ h.elim) (by rw [preimage_empty]; exact injOn_empty _)
    (fun _ h ↦ h.elim) (fun _ ↦ by simp) (ĩ := ĩ) ⟨∅, fun _ ↦ by simp, fun _ h ↦ h.elim⟩
    (fun _ ↦ ζ₀) (fun _ ↦ ξ₀) (hbi_fc5 ĩ)
  beta_reduce at e
  rw [rhs_fc5, Manifold.densityIntegral_zero, lhs_ηs_eq] at e
  exact rhs_fL_ne_zero e

open Classical in
/-- **`hcov` is forced in the Stokes formula**: the constant `fc5` meets every other hypothesis,
vacuously, with boundary integral `0`. -/
theorem not_hcov_fc5 : ¬ ∀ x₀ : Fin 2 → ℝ, Measure.hausdorffMeasure ((1 : ℕ) : ℝ)
    (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀ '' ((Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ Kb) \
      range fc5 ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).source)) = 0 := fun h ↦ by
  have e := DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) (Z := ∅) isClosed_Kb ηs_neg (fun _ ↦ ηs_of_notMem)
    (fun x _ _ ↦ polyhedralAt x) isCompact_A_inter_Kb (fun _ ↦ by simp)
    (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩) (f := fc5)
    (fun y hy ↦ (fc5_notMem_Kb y hy).elim) (fun y hy ↦ (fc5_notMem_Kb y hy).elim)
    (fun y hy ↦ (fc5_notMem_Kb y hy).elim) h (ĩ := ĩ)
    ⟨∅, fun _ ↦ by simp, fun y hy ↦ (fc5_notMem_Kb y hy).elim⟩ (fun _ ↦ ζ₀) (fun _ ↦ ξ₀)
    (hbi_fc5 ĩ)
  beta_reduce at e
  rw [rhs_fc5, Manifold.densityIntegral_zero, lhs_ηs_eq] at e
  exact rhs_fL_ne_zero e

theorem orientedDensity_neg_ĩ : (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (-ĩ y ξ₀)) y) =
    -(DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) := by
  refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
  have k1 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (-ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * (((-ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fL y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  have k2 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * (((ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fL y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  refine k1.trans (Eq.trans ?_ (congrArg Neg.neg k2.symm))
  rw [Orientation.frameSign_neg]
  ring

theorem densityIntegral_neg_ĩ : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (-ĩ y ξ₀)) y) =
    -Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) :=
  (congrArg (Manifold.densityIntegral 𝓘(ℝ, ℝ)) orientedDensity_neg_ĩ).trans
    (Manifold.densityIntegral_neg _)

theorem hbi_neg : Manifold.DensityIntegrable 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (-ĩ y ξ₀)) y) := by
  rw [orientedDensity_neg_ĩ]
  exact hbi_fL.neg

open Classical in
/-- **The outward-first condition is forced in the Stokes formula**: the inward-first `-ĩ` meets
every other hypothesis and flips the sign of the boundary integral. -/
theorem not_hout_neg : ¬ ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fL y ∈ Kb → y ∉ N → ∀ ξ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) (fL y) + t • v ∉
        extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y)).source)) →
      ξ.frameSign w = (-ĩ y ξ).frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l)) := fun h ↦ by
  have e := DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) (Z := ∅) isClosed_Kb ηs_neg (fun _ ↦ ηs_of_notMem)
    (fun x _ _ ↦ polyhedralAt x) isCompact_A_inter_Kb (fun _ ↦ by simp)
    (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩) (f := fL)
    (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt) injective_fL.injOn
    (fun y _ ↦ axis_subset_regularBoundary (by simp [fL])) hcov_fL_Kb
    (ĩ := fun y ξ ↦ -ĩ y ξ) h (fun _ ↦ ζ₀) (fun _ ↦ ξ₀) hbi_neg
  beta_reduce at e
  rw [densityIntegral_neg_ĩ, lhs_ηs_eq] at e
  exact rhs_fL_ne_zero (by linarith)

/-- The orientation-free form `ηs x ζ₀`, even in the orientation. -/
def ηe (x : Fin 2 → ℝ) (_ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ηs x ζ₀

theorem twistedExtDeriv_ηe (x : Fin 2 → ℝ) (o : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    DifferentialForm.twistedExtDeriv 𝓘(ℝ, Fin 2 → ℝ) ηe x o =
      DifferentialForm.twistedExtDeriv 𝓘(ℝ, Fin 2 → ℝ) ηs x ζ₀ := by
  simp only [DifferentialForm.twistedExtDeriv, det_tangentCoordChange, zero_lt_one, ↓reduceIte]
  rfl

theorem orientedDensity_ηe : (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηe x (ĩ y ξ₀)) y) =
    -(DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) := by
  refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
  have k1 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηe x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * (((ζ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fL y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  have k2 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * (((ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fL y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  refine k1.trans (Eq.trans ?_ (congrArg Neg.neg k2.symm))
  rw [ĩ_ξ₀, Orientation.frameSign_neg]
  ring

theorem densityIntegral_ηe : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηe x (ĩ y ξ₀)) y) =
    -Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) :=
  (congrArg (Manifold.densityIntegral 𝓘(ℝ, ℝ)) orientedDensity_ηe).trans
    (Manifold.densityIntegral_neg _)

theorem hbi_ηe : Manifold.DensityIntegrable 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηe x (ĩ y ξ₀)) y) := by
  rw [orientedDensity_ηe]
  exact hbi_fL.neg

open Classical in
/-- **Oddness is forced in the Stokes formula**: the even form `ηe` meets every other hypothesis
and has the same `d` over `A` as `ηs`, while its boundary integral along `fL` is the opposite. -/
theorem not_odd_ηe : ¬ ∀ x o, ηe x (-o) = -ηe x o := fun h ↦ by
  have e := DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) (Z := ∅) isClosed_Kb h
    (fun x hx ↦ funext fun _ ↦ by rw [ηe, ηs_of_notMem hx]; rfl)
    (fun x _ _ ↦ polyhedralAt x) isCompact_A_inter_Kb (fun _ ↦ by simp)
    (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩) (f := fL)
    (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt) injective_fL.injOn
    (fun y _ ↦ axis_subset_regularBoundary (by simp [fL])) hcov_fL_Kb (ĩ := ĩ) (hout_fL_univ Kb)
    (fun _ ↦ ζ₀) (fun _ ↦ ξ₀) hbi_ηe
  beta_reduce at e
  simp only [twistedExtDeriv_ηe] at e
  rw [densityIntegral_ηe, lhs_ηs_eq] at e
  exact rhs_fL_ne_zero (by linarith)

/-! ### Two covers of the axis segment -/

/-- `fL` on `t ≤ 2` and the segment at height `-1/2` beyond: its jump at `2` lies off `Kb`. -/
def fi (t : ℝ) : Fin 2 → ℝ :=
  fL (t - if t ≤ 2 then 0 else 3) - (if t ≤ 2 then (0 : ℝ) else 2⁻¹) • (Pi.single 1 1 : Fin 2 → ℝ)

theorem fi_eventuallyEq {y : ℝ} (hy : y ≠ 2) : fi =ᶠ[𝓝 y]
    fun t ↦ fL (t - if y ≤ 2 then 0 else 3) -
      (if y ≤ 2 then (0 : ℝ) else 2⁻¹) • (Pi.single 1 1 : Fin 2 → ℝ) := by
  rcases hy.lt_or_gt with h | h
  · filter_upwards [eventually_lt_nhds h] with t ht
    simp [fi, ht.le, h.le]
  · filter_upwards [eventually_gt_nhds h] with t ht
    simp [fi, not_le.2 ht, not_le.2 h]

theorem hasFDerivAt_fi {y : ℝ} (hy : y ≠ 2) : HasFDerivAt fi (fL : ℝ →L[ℝ] Fin 2 → ℝ) y :=
  ((hasFDerivAt_fL_sub _ y).sub_const _).congr_of_eventuallyEq (fi_eventuallyEq hy)

theorem fi_zero (t : ℝ) : fi t 0 = t - if t ≤ 2 then 0 else 3 := by
  by_cases ht : t ≤ 2 <;> simp [fi, fL, ht]

theorem fi_one (t : ℝ) : fi t 1 = -(if t ≤ 2 then (0 : ℝ) else 2⁻¹) := by
  by_cases ht : t ≤ 2 <;> simp [fi, fL, ht]

theorem fd_zero (t : ℝ) : fd t 0 = t - if t ≤ 2 then 0 else 3 := by
  simp [fd, fL]

theorem fd_one (t : ℝ) : fd t 1 = 0 := by
  simp [fd, fL]

theorem φ_eq_zero {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) : φ t = 0 := by
  have hφ : support φ = Metric.ball (1 / 2 : ℝ) (1 / 2) := φ.support_eq
  refine not_not.1 fun h0 ↦ h ?_
  have h1 : t ∈ Metric.ball (1 / 2 : ℝ) (1 / 2) := hφ ▸ h0
  rw [Real.ball_eq_Ioo] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- `φ (t - c(t)) = φ t + φ (t - 3)` for the shift `c(t)` of the two covers. -/
theorem φ_shift (t : ℝ) : φ (t - if t ≤ 2 then 0 else 3) = φ t + φ (t - 3) := by
  by_cases ht : t ≤ 2
  · rw [ite_eq_left ht, sub_zero, φ_eq_zero (t := t - 3) (fun h ↦ by linarith [h.1]),
      add_zero]
  · rw [ite_eq_right ht, φ_eq_zero (t := t) (fun h ↦ ht (by linarith [h.2])), zero_add]

theorem gs_cover {F : ℝ → Fin 2 → ℝ} (h0 : ∀ t, F t 0 = t - if t ≤ 2 then 0 else 3)
    (h1 : ∀ t, F t 1 ∈ Metric.closedBall (0 : ℝ) 2⁻¹) (t : ℝ) :
    gs (F t) = φ t + φ (t - 3) := by
  rw [gs, h0, ψ.one_of_mem_closedBall (by simpa [ψ] using h1 t), mul_one, φ_shift]

/-- On the model line, the chart density at `0` is the reading on the model basis. -/
theorem chartDensity_line (ρ : Π x : ℝ, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1)) :
    Manifold.chartDensity (n := 1) 𝓘(ℝ, ℝ) ρ 0 =
      fun y ↦ ρ y (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)) := by
  funext y
  unfold Manifold.chartDensity Manifold.chartValue
  have h : ∀ p, p = y → ρ p (⇑(tangentCoordChange 𝓘(ℝ, ℝ) 0 p p) ∘
      ⇑(finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1))) =
        ρ y (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)) := by
    rintro p rfl
    exact congrArg ⇑(ρ _) (funext fun _ ↦ tcc_model 0 _ _)
  exact h _ (by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq])

/-- The single-chart partition of the model line. -/
theorem isChartPartition_line (S : Set ℝ) :
    Manifold.IsChartPartition 𝓘(ℝ, ℝ) {(0 : ℝ)} (fun _ ↦ univ) S :=
  ⟨countable_singleton 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    pairwiseDisjoint_singleton _ _, fun _ ↦ by simp⟩

/-- On the model line, a density is integrable exactly when its reading on the model basis is. -/
theorem densityIntegrable_line_iff
    {ρ : Π x : ℝ, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1)} :
    Manifold.DensityIntegrable 𝓘(ℝ, ℝ) ρ ↔
      Integrable (fun y ↦ ρ y (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)))
        (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar := by
  rw [Manifold.densityIntegrable_iff 𝓘(ℝ, ℝ) (isChartPartition_line _)]
  simp only [mem_singleton_iff, forall_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    preimage_univ, inter_univ, integrableOn_univ, chartDensity_line]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Summable.of_finite⟩⟩

/-- A two-sheeted cover with derivative `fL` off the jump at `2` and coefficient
`φ t + φ (t - 3)` has integrable boundary density, with twice the honest integral. -/
theorem rhs_cover {F : ℝ → Fin 2 → ℝ}
    (hF : ∀ y, y ≠ 2 → HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y)
    (hg : ∀ t, gs (F t) = φ t + φ (t - 3)) :
    Manifold.DensityIntegrable 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ ηs x (ĩ y ξ₀)) y) ∧
    Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ ηs x (ĩ y ξ₀)) y) =
    2 * Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηs x (ĩ y ξ₀)) y) := by
  have hdens (y : ℝ) (b : Fin 1 → ℝ) : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F
        (fun x ↦ ηs x (ĩ y ξ₀)) y) y b = -((φ y + φ (y - 3)) * |b 0|) := by
    by_cases hy : y = 2
    · subst hy
      have h2 : φ 2 + φ (2 - 3) = 0 := by
        rw [φ_eq_zero (fun h ↦ by linarith [h.2]), φ_eq_zero (fun h ↦ by linarith [h.1]),
          add_zero]
      have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
          DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ ηs x (ĩ y ξ₀)) y) 2 b =
          ξ₀.frameSign b * (((ĩ 2 ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (F 2)) *
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F 2 (b 0))) :=
        (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
      rw [key, hg 2, h2]
      ring
    · exact (density_ηs (hF y hy) b).trans (by rw [hg])
  have hφi : Integrable (fun y ↦ -(φ y * |finBasisOfFinrankEq ℝ ℝ
      (Fact.out : finrank ℝ ℝ = 1) 0|))
      (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar :=
    ((φ.continuous.mul continuous_const).neg).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.mul_right).neg)
  have hrd (y : ℝ) : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F
        (fun x ↦ ηs x (ĩ y ξ₀)) y) y (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)) =
      -(φ y * |finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|) +
        -(φ (y - 3) * |finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|) := by
    rw [hdens]
    ring
  refine ⟨?_, ?_⟩
  · exact densityIntegrable_line_iff.2
      ((hφi.add (hφi.comp_sub_right 3)).congr (ae_of_all _ fun y ↦ (hrd y).symm))
  · rw [Manifold.densityIntegral_modelSpace, rhs_fL_eq,
      integral_congr_ae (ae_of_all _ hrd), integral_add hφi (hφi.comp_sub_right 3),
      integral_sub_right_eq_self
        (fun y ↦ -(φ y * |finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|)) (3 : ℝ)]
    ring

theorem hf_of_eventuallyEq {F G : ℝ → Fin 2 → ℝ} {y : ℝ} (hG : ContDiff ℝ 1 G)
    (hF : F =ᶠ[𝓝 y] G) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 F y :=
  (hG.contMDiff y).congr_of_eventuallyEq hF

theorem ne_two_of_mem_Kb {F : ℝ → Fin 2 → ℝ} (h0 : ∀ t, F t 0 = t - if t ≤ 2 then 0 else 3)
    {y : ℝ} (hy : F y ∈ Kb) : y ≠ 2 := by
  rintro rfl
  have h := hy.1.2
  rw [h0] at h
  norm_num at h

theorem hout_cover {F : ℝ → Fin 2 → ℝ}
    (hF : ∀ y, y ≠ 2 → HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y)
    (h0 : ∀ t, F t 0 = t - if t ≤ 2 then 0 else 3) (h1 : ∀ t, F t 1 ≤ 0) :
    ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, F y ∈ Kb → y ∉ N → ∀ ξ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) (F y) (F y) + t • v ∉
        extChartAt 𝓘(ℝ, Fin 2 → ℝ) (F y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (F y)).source)) →
      ξ.frameSign w = (ĩ y ξ).frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (w l)) := by
  refine ⟨∅, fun _ ↦ by simp, fun y hyK _ ξ u w hu ↦ ?_⟩
  -- an outward vector exists only on the axis, where `F y = fL (y - c)`
  have hax : F y 1 = 0 := by
    by_contra hne
    have hlt : F y 1 < 0 := lt_of_le_of_ne (h1 y) hne
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      PartialEquiv.refl_source, inter_univ, image_id] at hu
    have ht : Tendsto (fun t : ℝ ↦ F y + t • u) (𝓝[>] 0) (𝓝 (F y)) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ F y + t • u).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), F y + t • u ∈ A :=
      ht.eventually (mem_of_superset ((isOpen_lt (continuous_apply 1) continuous_const).mem_nhds
        hlt) fun p (hp : p 1 < 0) ↦ (le_of_lt hp : p 1 ≤ 0))
    obtain ⟨t, h1, h2⟩ := (hu.self_of_nhds.and hA).exists
    exact h1 h2
  have hFy : F y = fL (y - if y ≤ 2 then 0 else 3) := by
    funext i
    fin_cases i
    · simp [h0, fL]
    · simp [hax, fL]
  exact outward_of_hasFDerivAt hFy (hF y (ne_two_of_mem_Kb h0 hyK)) ξ u w hu

theorem cover_preimage {F : ℝ → Fin 2 → ℝ} (h0 : ∀ t, F t 0 = t - if t ≤ 2 then 0 else 3)
    {y : ℝ} (hy : F y ∈ Kb) : y - (if y ≤ 2 then 0 else 3) ∈ Icc (0 : ℝ) 1 := by
  rw [← h0]
  exact hy.1

theorem Kb_axis_subset_range {F : ℝ → Fin 2 → ℝ} (hF : ∀ t, t ≤ 2 → F t = fL t) :
    Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ Kb ⊆ range F := fun x hx ↦ by
  obtain ⟨t, rfl⟩ := regularBoundary_inter_Kb_subset hx
  have ht : t ≤ 2 := by
    have h := hx.2.1.2
    simp only [fL, ContinuousLinearMap.single_apply, Pi.single_eq_same] at h
    linarith
  exact ⟨t, hF t ht⟩

open Classical in
/-- **Injectivity is forced in the Stokes formula**: the double cover `fd` of the axis segment
meets every other hypothesis and doubles the boundary integral. -/
theorem not_injOn_fd : ¬ InjOn fd (fd ⁻¹' Kb) := fun h ↦ by
  have hcov := rhs_cover (F := fd) (fun y hy ↦ hasFDerivAt_fd hy)
    (gs_cover fd_zero (fun t ↦ by simp [fd_one]))
  have e := DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) (Z := ∅) isClosed_Kb ηs_neg (fun _ ↦ ηs_of_notMem)
    (fun x _ _ ↦ polyhedralAt x) isCompact_A_inter_Kb (fun _ ↦ by simp)
    (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩) (f := fd)
    (fun y hy ↦ hf_of_eventuallyEq (fL.contDiff.comp (contDiff_id.sub contDiff_const))
      (fd_eventuallyEq (ne_two_of_mem_Kb fd_zero hy))) h
    (fun y _ ↦ axis_subset_regularBoundary (fd_one y))
    (fun _ ↦ by
      rw [sdiff_eq_empty.2 (Kb_axis_subset_range (F := fd) fun t ht ↦ by simp [fd, ht])]
      simp) (ĩ := ĩ) (hout_cover (fun y hy ↦ hasFDerivAt_fd hy) fd_zero (fun t ↦ (fd_one t).le))
    (fun _ ↦ ζ₀) (fun _ ↦ ξ₀) hcov.1
  beta_reduce at e
  rw [hcov.2, lhs_ηs_eq] at e
  exact rhs_fL_ne_zero (by linarith)

open Classical in
/-- **`hfr` is forced in the Stokes formula**: `fi`, which runs along the axis segment and then
along a parallel segment inside `A`, meets every other hypothesis (no vector is outward at the
interior points) and doubles the boundary integral. -/
theorem not_hfr_fi : ¬ ∀ y, fi y ∈ Kb → fi y ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A :=
    fun h ↦ by
  have h1 : ∀ t, fi t 1 ∈ Metric.closedBall (0 : ℝ) 2⁻¹ := fun t ↦ by
    rw [fi_one, Metric.mem_closedBall, dist_zero_right, norm_neg]
    split_ifs <;> norm_num
  have hcov := rhs_cover (F := fi) (fun y hy ↦ hasFDerivAt_fi hy) (gs_cover fi_zero h1)
  have e := DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) (Z := ∅) isClosed_Kb ηs_neg (fun _ ↦ ηs_of_notMem)
    (fun x _ _ ↦ polyhedralAt x) isCompact_A_inter_Kb (fun _ ↦ by simp)
    (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩) (f := fi)
    (fun y hy ↦ hf_of_eventuallyEq
      ((fL.contDiff.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
      (fi_eventuallyEq (ne_two_of_mem_Kb fi_zero hy)))
    (fun a ha b hb hab ↦ by
      have h0 := congrFun hab 0
      have h1' := congrFun hab 1
      rw [fi_zero, fi_zero] at h0
      rw [fi_one, fi_one] at h1'
      by_cases hA : a ≤ 2 <;> by_cases hB : b ≤ 2 <;>
        simp only [hA, hB, ite_true, ite_false] at h0 h1' <;> norm_num at h1' <;> linarith)
    h (fun _ ↦ by
      rw [sdiff_eq_empty.2 (Kb_axis_subset_range (F := fi) fun t ht ↦ by simp [fi, ht])]
      simp) (ĩ := ĩ)
    (hout_cover (fun y hy ↦ hasFDerivAt_fi hy) fi_zero (fun t ↦ by
      rw [fi_one]
      split_ifs <;> norm_num))
    (fun _ ↦ ζ₀) (fun _ ↦ ξ₀) hcov.1
  beta_reduce at e
  rw [hcov.2, lhs_ηs_eq] at e
  exact rhs_fL_ne_zero (by linarith)

/-! ### Integrability: a cover with infinitely many sheets -/

section Periodic

/-- The shift `3 ⌊(t + 1)/3⌋`, constant on each `[3n - 1, 3n + 2)`. -/
def per (t : ℝ) : ℝ := 3 * ⌊(t + 1) / 3⌋

theorem sub_per_mem (t : ℝ) : -1 ≤ t - per t ∧ t - per t < 2 := by
  have h1 := Int.floor_le ((t + 1) / 3)
  have h2 := Int.lt_floor_add_one ((t + 1) / 3)
  constructor <;> simp only [per] <;> linarith

theorem per_eventuallyEq {t : ℝ} (ht : -1 < t - per t) : per =ᶠ[𝓝 t] fun _ ↦ per t := by
  have h2 := Int.lt_floor_add_one ((t + 1) / 3)
  have hlo : (⌊(t + 1) / 3⌋ : ℝ) < (t + 1) / 3 := by
    simp only [per] at ht
    linarith
  have hc : Continuous fun x : ℝ ↦ (x + 1) / 3 := by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h2,
    continuousAt_const.eventually_lt hc.continuousAt hlo] with x hx1 hx2
  simp only [per]
  rw [Int.floor_eq_iff.2 ⟨hx2.le, hx1⟩]

/-- The cover of the axis segment by infinitely many sheets, one per period `3`. -/
def fp (t : ℝ) : Fin 2 → ℝ := fL (t - per t)

theorem fp_zero (t : ℝ) : fp t 0 = t - per t := by simp [fp, fL]

theorem fp_one (t : ℝ) : fp t 1 = 0 := by simp [fp, fL]

theorem gs_fp (t : ℝ) : gs (fp t) = φ (t - per t) := gs_fL _

theorem lt_of_fp_mem {y : ℝ} (hy : fp y ∈ Kb) : -1 < y - per y := by
  have h := hy.1.1
  rw [fp_zero] at h
  linarith

theorem hasFDerivAt_fp {y : ℝ} (hy : -1 < y - per y) :
    HasFDerivAt fp (fL : ℝ →L[ℝ] Fin 2 → ℝ) y :=
  (hasFDerivAt_fL_sub (per y) y).congr_of_eventuallyEq
    ((per_eventuallyEq hy).mono fun t ht ↦ by simp only [fp, ht])

theorem density_fp (y : ℝ) (b : Fin 1 → ℝ) : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
    (fun _ ↦ ξ₀) (fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fp
      (fun x ↦ ηs x (ĩ y ξ₀)) y) y b = -(φ (y - per y) * |b 0|) := by
  rcases (sub_per_mem y).1.eq_or_lt with h | h
  · have hφ : φ (y - per y) = 0 := by
      rw [← h]
      exact φ_eq_zero fun h' ↦ by linarith [h'.1]
    have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fp (fun x ↦ ηs x (ĩ y ξ₀)) y) y b =
        ξ₀.frameSign b * (((ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fp y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fp y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    rw [key, gs_fp, hφ]
    ring
  · exact (density_ηs (hasFDerivAt_fp h) b).trans (by rw [gs_fp])

theorem per_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ Ico (3 * (n : ℝ) - 1) (3 * n + 2)) :
    per t = 3 * n := by
  simp only [per]
  rw [Int.floor_eq_iff (z := (n : ℤ)) |>.2 ⟨by push_cast; linarith [ht.1],
    by push_cast; linarith [ht.2]⟩]
  push_cast
  ring

/-- A function that is `-φ (t - per t) |c|` on every period `[3n - 1, 3n + 2)`, `n ∈ ℕ`, is not
integrable: each period carries the integral of `φ`. -/
theorem not_integrable_of_eqOn (G : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hG : ∀ (n : ℕ), ∀ t ∈ Ico (3 * (n : ℝ) - 1) (3 * n + 2), G t = -(φ (t - per t) * |c|)) :
    ¬ Integrable G (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar := by
  intro hi
  have hint : Integrable (fun t ↦ φ t * |c|)
      (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar :=
    (φ.continuous.mul continuous_const).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hC : ∫⁻ t, ‖φ t * |c|‖ₑ ∂(finBasisOfFinrankEq ℝ ℝ
      (Fact.out : finrank ℝ ℝ = 1)).addHaar ≠ 0 := by
    intro h0
    have h1 : ∫ t, φ t * |c| ∂(finBasisOfFinrankEq ℝ ℝ
        (Fact.out : finrank ℝ ℝ = 1)).addHaar = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun t ↦ mul_nonneg φ.nonneg (abs_nonneg c)) hint]
      filter_upwards [(lintegral_eq_zero_iff' hint.aestronglyMeasurable.eNorm).1 h0] with t ht
      simpa using ht
    rw [integral_mul_const] at h1
    exact mul_ne_zero φ.integral_pos.ne' (abs_ne_zero.2 hc) h1
  have hI (n : ℕ) : ∫⁻ t in Ico (3 * (n : ℝ) - 1) (3 * n + 2), ‖G t‖ₑ
      ∂(finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar =
      ∫⁻ t, ‖φ t * |c|‖ₑ ∂(finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar := by
    rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ by rw [hG n t ht, per_of_mem ht]),
      ← lintegral_indicator measurableSet_Ico]
    have hsupp : (Ico (3 * (n : ℝ) - 1) (3 * n + 2)).indicator
        (fun t ↦ ‖-(φ (t - 3 * n) * |c|)‖ₑ) = fun t ↦ ‖φ (t + -(3 * n)) * |c|‖ₑ := by
      funext t
      rw [← sub_eq_add_neg]
      by_cases ht : t ∈ Ico (3 * (n : ℝ) - 1) (3 * n + 2)
      · rw [indicator_of_mem ht, eNorm_neg]
      · rw [indicator_of_notMem ht, φ_eq_zero (fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩),
          zero_mul, eNorm_zero]
    rw [hsupp, lintegral_add_right_eq_self (fun t ↦ ‖φ t * |c|‖ₑ) (-(3 * (n : ℝ)))]
  have hd : Pairwise (Disjoint on fun n : ℕ ↦ Ico (3 * (n : ℝ) - 1) (3 * n + 2)) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun t h1 h2 ↦ hmn ?_
    have a1 : ((m : ℤ) : ℝ) < (n : ℤ) + 1 := by
      push_cast
      linarith [h1.1, h2.2]
    have a2 : ((n : ℤ) : ℝ) < (m : ℤ) + 1 := by
      push_cast
      linarith [h2.1, h1.2]
    have b1 : (m : ℤ) < n + 1 := by exact_mod_cast a1
    have b2 : (n : ℤ) < m + 1 := by exact_mod_cast a2
    omega
  have hU := lintegral_iUnion (μ := (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar)
    (fun n : ℕ ↦ measurableSet_Ico (a := 3 * (n : ℝ) - 1) (b := 3 * n + 2)) hd
    fun t ↦ ‖G t‖ₑ
  simp only [hI, ENNReal.tsum_const_eq_top_of_ne_zero hC] at hU
  have h2 := setLIntegral_le_lintegral
    (μ := (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar)
    (⋃ n : ℕ, Ico (3 * (n : ℝ) - 1) (3 * n + 2)) fun t ↦ ‖G t‖ₑ
  rw [hU] at h2
  exact hi.2.ne (top_le_iff.1 h2)

/-- `t ↦ φ (t - per t)` is not integrable. -/
theorem not_integrable_φ_per (c : ℝ) (hc : c ≠ 0) :
    ¬ Integrable (fun t ↦ -(φ (t - per t) * |c|))
      (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar :=
  not_integrable_of_eqOn _ hc fun _ _ _ ↦ rfl

open Classical in
/-- **Injectivity is forced in the integrability of the boundary density**: `fp` covers the axis
segment once in every period `3`, jumping off `Kb` in between, and meets every other hypothesis of
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space` for `ηs`; its boundary
density is periodic, nonzero, hence not integrable. -/
theorem not_injOn_fp : ¬ InjOn fp (fp ⁻¹' Kb) := fun h ↦ by
  have hi := DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) ηs_neg (fun _ ↦ ηs_of_notMem) (fun x _ ↦ polyhedralAt x)
    isCompact_A_inter_Kb (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩)
    (f := fp) (fun y hy ↦ hf_of_eventuallyEq (G := fun t ↦ fL (t - per y))
      (fL.contDiff.comp (contDiff_id.sub contDiff_const))
      ((per_eventuallyEq (lt_of_fp_mem hy)).mono fun t ht ↦ by
        simp only [fp]
        rw [ht])) h
    (fun y _ ↦ axis_subset_regularBoundary (fp_one y)) (ĩ := ĩ)
    ⟨∅, fun _ ↦ by simp, fun y hy _ ξ u w hu ↦
      outward_of_hasFDerivAt (F := fp) (y' := y - per y) rfl (hasFDerivAt_fp (lt_of_fp_mem hy))
        ξ u w hu⟩ (fun _ ↦ ξ₀)
  refine not_integrable_φ_per _
    (Basis.ne_zero (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)) 0)
    ((densityIntegrable_line_iff.1 hi).congr
      (ae_of_all _ fun y ↦ ?_))
  exact density_fp y _

/-- The height `1/(⌊(t + 1)/3⌋ + 2)` of the interior pass in the period of `t`. -/
def hgt (t : ℝ) : ℝ := (⌊(t + 1) / 3⌋ + 2 : ℝ)⁻¹

/-- Interior passes, one per period beyond `-1/2`, at distinct heights; a far point before. -/
def fq (t : ℝ) : Fin 2 → ℝ :=
  if t < -2⁻¹ then ![-1, 0] else fL (t - per t) - hgt t • (Pi.single 1 1 : Fin 2 → ℝ)

theorem floor_nonneg_of {t : ℝ} (ht : ¬ t < -2⁻¹) : (0 : ℝ) ≤ ⌊(t + 1) / 3⌋ := by
  have h : (0 : ℤ) ≤ ⌊(t + 1) / 3⌋ := Int.floor_nonneg.2 (by linarith [not_lt.1 ht])
  exact_mod_cast h

theorem hgt_mem {t : ℝ} (ht : ¬ t < -2⁻¹) : 0 < hgt t ∧ hgt t ≤ 2⁻¹ := by
  have h := floor_nonneg_of ht
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  rw [hgt]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem fq_of_not_lt {t : ℝ} (ht : ¬ t < -2⁻¹) :
    fq t = fL (t - per t) - hgt t • (Pi.single 1 1 : Fin 2 → ℝ) :=
  ite_eq_right ht

theorem fq_mem_Kb {t : ℝ} (hK : fq t ∈ Kb) : ¬ t < -2⁻¹ ∧ 0 ≤ t - per t := by
  by_cases ht : t < -2⁻¹
  · have h := hK.1.1
    simp [fq, ht] at h
    norm_num at h
  · refine ⟨ht, ?_⟩
    have h := hK.1.1
    rw [fq_of_not_lt ht] at h
    simpa [fL] using h

theorem fq_eventuallyEq {y : ℝ} (hs : -1 < y - per y) (hy' : -2⁻¹ < y) :
    fq =ᶠ[𝓝 y] fun t ↦ fL (t - per y) - hgt y • (Pi.single 1 1 : Fin 2 → ℝ) := by
  filter_upwards [per_eventuallyEq hs, eventually_gt_nhds hy'] with t ht ht'
  have h1 : ¬ t < -2⁻¹ := not_lt.2 ht'.le
  have h2 : hgt t = hgt y := by
    simp only [hgt]
    congr 2
    simp only [per] at ht
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) ht)
  rw [fq_of_not_lt h1, ht, h2]

theorem gt_of_fq_mem {y : ℝ} (hK : fq y ∈ Kb) : -2⁻¹ < y := by
  obtain ⟨h1, h2⟩ := fq_mem_Kb hK
  rcases (not_lt.1 h1).eq_or_lt with h | h
  · subst h
    have : per (-2⁻¹) = 0 := by
      simp only [per]
      rw [Int.floor_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩]
      simp
    rw [this] at h2
    norm_num at h2
  · exact h

theorem hasFDerivAt_fq {y : ℝ} (hK : fq y ∈ Kb) : HasFDerivAt fq (fL : ℝ →L[ℝ] Fin 2 → ℝ) y :=
  ((hasFDerivAt_fL_sub (per y) y).sub_const _).congr_of_eventuallyEq
    (fq_eventuallyEq (by linarith [(fq_mem_Kb hK).2]) (gt_of_fq_mem hK))

theorem gs_fq (t : ℝ) : gs (fq t) = if t < -2⁻¹ then 0 else φ (t - per t) := by
  by_cases ht : t < -2⁻¹
  · rw [ite_eq_left ht]
    simp [fq, ht, gs, φ_eq_zero (fun h : (-1 : ℝ) ∈ Ioo 0 1 ↦ by linarith [h.1])]
  · rw [ite_eq_right ht, fq_of_not_lt ht, gs]
    have hh := hgt_mem ht
    have e0 : (fL (t - per t) - hgt t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = t - per t := by
      simp [fL]
    have e1 : (fL (t - per t) - hgt t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = -hgt t := by
      simp [fL]
    have hb : -hgt t ∈ Metric.closedBall (0 : ℝ) 2⁻¹ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos hh.1]
      exact hh.2
    rw [e0, e1, ψ.one_of_mem_closedBall (by simpa [ψ] using hb), mul_one]

/-- No vector is outward from `A` at a point of its interior. -/
theorem not_outward_A {x : Fin 2 → ℝ} (hx : x 1 < 0) (u : Fin 2 → ℝ) :
    ¬ ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) x x + t • v ∉
      extChartAt 𝓘(ℝ, Fin 2 → ℝ) x '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x).source) := fun h ↦ by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_source, inter_univ, image_id] at h
  have ht : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ x + t • u).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • u ∈ A :=
    ht.eventually (mem_of_superset ((isOpen_lt (continuous_apply 1) continuous_const).mem_nhds
      hx) fun p (hp : p 1 < 0) ↦ (le_of_lt hp : p 1 ≤ 0))
  obtain ⟨t, h1, h2⟩ := (h.self_of_nhds.and hA).exists
  exact h1 h2

theorem fq_one {t : ℝ} (ht : ¬ t < -2⁻¹) : fq t 1 = -hgt t := by
  rw [fq_of_not_lt ht]
  simp [fL]

theorem injOn_fq : InjOn fq (fq ⁻¹' Kb) := by
  intro a ha b hb hab
  have ha' := fq_mem_Kb ha
  have hb' := fq_mem_Kb hb
  have h1 := congrFun hab 1
  rw [fq_one ha'.1, fq_one hb'.1, neg_inj, hgt, hgt, inv_inj, add_left_inj] at h1
  have hp : per a = per b := by
    simp only [per]
    rw [h1]
  have h0 := congrFun hab 0
  rw [fq_of_not_lt ha'.1, fq_of_not_lt hb'.1] at h0
  simp [fL] at h0
  linarith

theorem density_fq (y : ℝ) (b : Fin 1 → ℝ) : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
    (fun _ ↦ ξ₀) (fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fq
      (fun x ↦ ηs x (ĩ y ξ₀)) y) y b = -(gs (fq y) * |b 0|) := by
  by_cases hK : fq y ∈ Kb
  · exact density_ηs (hasFDerivAt_fq hK) b
  · have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fq (fun x ↦ ηs x (ĩ y ξ₀)) y) y b =
        ξ₀.frameSign b * (((ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) * gs (fq y)) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fq y (b 0))) :=
  (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    rw [key, gs_of_notMem hK]
    ring

open Classical in
/-- **`hfr` is forced in the integrability of the boundary density**: `fq` runs, once in every
period `3` beyond `-1/2`, along a segment inside `A` at a height of its own, so it is injective, and
no vector is outward at its points; it meets every other hypothesis of
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space` for `ηs`, and its
boundary density is that of `fp` beyond `-1/2`, not integrable. -/
theorem not_hfr_fq : ¬ ∀ y, fq y ∈ Kb → fq y ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A :=
    fun h ↦ by
  have hi := DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space
    𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := Kb) ηs_neg (fun _ ↦ ηs_of_notMem) (fun x _ ↦ polyhedralAt x)
    isCompact_A_inter_Kb (fun x _ ↦ ⟨ζ₀, contMDiffAt_of_contDiff x ζ₀ (contDiff_ηs ζ₀)⟩)
    (f := fq) (fun y hy ↦ hf_of_eventuallyEq
      ((fL.contDiff.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
      (fq_eventuallyEq (by linarith [(fq_mem_Kb hy).2]) (gt_of_fq_mem hy)))
    injOn_fq h (ĩ := ĩ)
    ⟨∅, fun _ ↦ by simp, fun y hy _ ξ u w hu ↦ (not_outward_A (by
      rw [fq_one (fq_mem_Kb hy).1]
      linarith [(hgt_mem (fq_mem_Kb hy).1).1]) u hu).elim⟩ (fun _ ↦ ξ₀)
  refine not_integrable_of_eqOn (fun t ↦ -(gs (fq t) *
      |finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|))
    (Basis.ne_zero (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)) 0)
    (fun n t ht ↦ ?_)
    ((densityIntegrable_line_iff.1 hi).congr
      (ae_of_all _ fun y ↦ density_fq y _))
  rw [gs_fq]
  by_cases h1 : t < -2⁻¹
  · rw [ite_eq_left h1, per_of_mem ht]
    have hn : (n : ℝ) = 0 := by
      have : (n : ℝ) < 1 := by linarith [ht.1]
      have : n < 1 := by exact_mod_cast this
      simp [Nat.lt_one_iff.1 this]
    rw [hn, mul_zero, sub_zero, φ_eq_zero (fun h ↦ by linarith [h.1])]
  · rw [ite_eq_right h1]

end Periodic

/-! ### The image theorem: a fold -/

section Fold

/-- The fold domain `{x¹ < -1} ∪ {x¹ ≥ 0}`, polyhedral at each of its points. -/
def Pf : Set (Fin 2 → ℝ) := {p | p 1 < -1} ∪ {p | 0 ≤ p 1}

/-- The fold: the lower piece of `Pf` moves up by `e₁` onto `{x¹ < 0}`, the upper piece stays,
so that the image is the plane and the edge `{x¹ = 0}` of `Pf` lands inside it. -/
def fold (x : Fin 2 → ℝ) : Fin 2 → ℝ := if x 1 < -1 then x + Pi.single 1 1 else x

/-- The smooth `1`-form `φ (x⁰) ψ (x¹) dx⁰`, supported in `Kb`. -/
def σg (x : Fin 2 → ℝ) : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := gs x • dx0

theorem isCompact_Kb : IsCompact Kb := by
  have h : Kb = univ.pi ![Icc (0 : ℝ) 1, Icc (-1) 1] := by
    ext p
    simp [Kb, Fin.forall_fin_two]
  rw [h]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

theorem σg_of_notMem {x : Fin 2 → ℝ} (hx : x ∉ Kb) : σg x = 0 := by
  simp [σg, gs_of_notMem hx]

theorem contDiff_σg : ContDiff ℝ 1 σg :=
  contDiff_gs.smul contDiff_const

theorem mem_Pf_iff {z : Fin 2 → ℝ} (hz : -1 < z 1) : z ∈ Pf ↔ 0 ≤ z 1 :=
  ⟨fun h ↦ h.resolve_left (not_lt.2 hz.le), Or.inr⟩

theorem eventually_gt_neg_one {x : Fin 2 → ℝ} (hx : -1 < x 1) : ∀ᶠ z in 𝓝 x, -1 < z 1 :=
  continuousAt_const.eventually_lt (continuous_apply 1).continuousAt hx

theorem fold_eventuallyEq {x : Fin 2 → ℝ} (hx : x ∈ Pf) :
    fold =ᶠ[𝓝 x] fun z ↦ z + (if x 1 < -1 then Pi.single 1 1 else 0) := by
  rcases hx with hx | hx
  · have hx' : x 1 < -1 := hx
    filter_upwards [(continuous_apply 1).continuousAt.eventually_lt continuousAt_const hx']
      with z hz
    simp [fold, hz, hx']
  · have hx' : ¬ x 1 < -1 := not_lt.2 (le_trans (by norm_num) hx)
    filter_upwards [eventually_gt_neg_one (lt_of_lt_of_le (by norm_num) hx)] with z hz
    simp [fold, not_lt.2 hz.le, hx']

theorem hasFDerivAt_fold {x : Fin 2 → ℝ} (hx : x ∈ Pf) :
    HasFDerivAt fold (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x :=
  ((hasFDerivAt_id x).add_const _).congr_of_eventuallyEq (fold_eventuallyEq hx)

theorem contDiffOn_fold : ContDiffOn ℝ 1 fold Pf := fun _ hx ↦
  ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (fold_eventuallyEq hx)).contDiffWithinAt

theorem injOn_fold : InjOn fold Pf := by
  intro a ha b hb hab
  have h1 := congrFun hab 1
  by_cases hA : a 1 < -1 <;> by_cases hB : b 1 < -1 <;>
    simp only [fold, hA, hB, ite_true, ite_false, Pi.add_apply, Pi.single_eq_same] at hab h1
  · exact add_right_cancel hab
  · rcases hb with hb | hb
    · exact absurd hb hB
    · have hb' : 0 ≤ b 1 := hb
      exact absurd hA (not_lt.2 (by linarith))
  · rcases ha with ha | ha
    · exact absurd ha hA
    · have ha' : 0 ≤ a 1 := ha
      exact absurd hB (not_lt.2 (by linarith))
  · exact hab

theorem image_fold : fold '' Pf = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  by_cases hy : y 1 < 0
  · have h1 : (y - (Pi.single 1 1 : Fin 2 → ℝ)) 1 < -1 := by
      simp only [Pi.sub_apply, Pi.single_eq_same]
      linarith
    exact ⟨y - (Pi.single 1 1 : Fin 2 → ℝ), Or.inl h1,
      by simp only [fold, h1, ↓reduceIte, sub_add_cancel]⟩
  · have h1 : ¬ y 1 < -1 := fun h ↦ hy (h.trans (by norm_num))
    exact ⟨y, Or.inr (not_lt.1 hy), by simp only [fold, h1, ↓reduceIte]⟩

theorem fold_of_axis {x : Fin 2 → ℝ} (hx : x 1 = 0) : fold x = x := by
  simp [fold, hx]

theorem polyhedral_Pf (x : Fin 2 → ℝ) (hx : x ∈ Pf) : ∃ (a b : ℕ)
    (ℓ : Fin a → Fin b → (Fin 2 → ℝ) →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
    Pf =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j} := by
  rcases hx with hx | hx
  · refine ⟨1, 0, fun _ ↦ Fin.elim0, fun _ ↦ Fin.elim0, ?_⟩
    simp only [iInter_of_empty, iUnion_const]
    exact eventuallyEqSet_univ.2 (mem_of_superset
      ((isOpen_lt (continuous_apply 1) continuous_const).mem_nhds hx) subset_union_left)
  · refine ⟨1, 1, fun _ _ ↦ -ContinuousLinearMap.proj 1, fun _ _ ↦ 0, ?_⟩
    simp only [iInter_const, iUnion_const]
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [eventually_gt_neg_one (lt_of_lt_of_le (by norm_num) hx)] with z hz
    rw [mem_Pf_iff hz]
    simp

theorem axis_mem_regularBoundary_Pf {x : Fin 2 → ℝ} (hx : x 1 = 0) :
    x ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Pf := by
  refine Manifold.mem_regularBoundary_of_eventuallyEq_setOf_le
    (ℓ := -ContinuousLinearMap.proj 1) (c := 0)
    (fun h ↦ by simpa using congrArg (fun L ↦ L (Pi.single 1 1)) h) (by simp [hx]) ?_
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [eventually_gt_neg_one (by rw [hx]; norm_num)] with z hz
  rw [mem_Pf_iff hz]
  simp

theorem regularBoundary_Pf_axis {x : Fin 2 → ℝ}
    (hx : x ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Pf) : x 1 = 0 := by
  have hint := Manifold.notMem_interior_of_mem_regularBoundary hx
  rcases Manifold.regularBoundary_subset 𝓘(ℝ, Fin 2 → ℝ) 1 Pf hx with h | h
  · exact (hint (interior_maximal (t := {q : Fin 2 → ℝ | q 1 < -1}) subset_union_left
      (isOpen_lt (continuous_apply 1) continuous_const) h)).elim
  · have h' : 0 ≤ x 1 := h
    rcases h'.eq_or_lt with h0 | h0
    · exact h0.symm
    · exact (hint (interior_maximal (t := {q : Fin 2 → ℝ | 0 < q 1})
        (fun q (hq : 0 < q 1) ↦ Or.inr hq.le)
        (isOpen_lt continuous_const (continuous_apply 1)) h0)).elim

theorem hfr_fold (y : ℝ) (_ : fL y ∈ Kb) :
    fL y ∈ fold '' Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Pf :=
  ⟨fL y, axis_mem_regularBoundary_Pf (by simp [fL]), fold_of_axis (by simp [fL])⟩

theorem hcov_fold : Measure.hausdorffMeasure ((1 : ℕ) : ℝ)
    ((fold '' Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Pf ∩ Kb) \ range fL) = 0 := by
  rw [sdiff_eq_empty.2 ?_]
  · exact measure_empty
  rintro _ ⟨⟨x, hx, rfl⟩, -⟩
  have h0 := regularBoundary_Pf_axis hx
  refine ⟨x 0, ?_⟩
  rw [fold_of_axis h0]
  funext i
  fin_cases i <;> simp [fL, h0]

theorem hout_fold : ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fL y ∈ Kb → y ∉ N → ∀ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), fL y + t • v ∉ fold '' Pf) →
      ξ₀.frameSign w = ζ₀.frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l)) :=
  ⟨∅, fun _ ↦ by simp, fun y _ _ u w hu ↦ absurd hu (by
    rw [image_fold]
    simpa using (inferInstance : (𝓝[>] (0 : ℝ)).NeBot).ne)⟩

/-- The boundary density of `σg` along `fL`: `φ y |b 0|`. -/
theorem density_σg (y : ℝ) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σg) y b = φ y * |b 0| := by
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σg) y b =
      ξ₀.frameSign b * (gs (fL y) * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, proj_mfderiv_fL, gs_fL, frameSign_fin_one ξ₀ b, frameSign_ξ₀, ← sign_mul_self (b 0)]
  ring

theorem rhs_σg_ne_zero : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σg)) ≠ 0 := by
  rw [Manifold.densityIntegral_modelSpace,
    integral_congr_ae (ae_of_all _ fun y ↦ density_σg y _), integral_mul_const]
  exact mul_ne_zero φ.integral_pos.ne' (abs_ne_zero.2 (Basis.ne_zero _ 0))

theorem contMDiffAt_σg (x : Fin 2 → ℝ) :
    ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y : Fin 2 → ℝ ↦
        TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ] Trivial (Fin 2 → ℝ) ℝ y) y (σg y)) x :=
  contMDiffAt_of_contDiff (η := fun y _ ↦ σg y) x ζ₀ contDiff_σg

open Classical in
/-- Over the image of the fold, the plane, the integral of `dσg` is `0`: the polyhedral Stokes
formula for `P = univ`, whose regular boundary is empty. -/
theorem lhs_fold_eq_zero : Manifold.densityIntegral 𝓘(ℝ, Fin 2 → ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, Fin 2 → ℝ) (fun _ ↦ ζ₀)
      fun x ↦ if x ∈ fold '' Pf then DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σg x else 0) =
    0 := by
  rw [image_fold, DifferentialForm.densityIntegral_extDeriv_polyhedron_eq (I₀ := 𝓘(ℝ, ℝ)) (f := fc5)
    (o₀ := fun _ ↦ ξ₀) isCompact_Kb (fun _ _ ↦ ⟨1, 0, fun _ ↦ Fin.elim0, fun _ ↦ Fin.elim0, by
      simp only [iInter_of_empty, iUnion_const]
      exact eventuallyEqSet_univ.2 univ_mem⟩) (fun _ hx ↦ σg_of_notMem hx)
    (fun x _ ↦ (contMDiffAt_σg x).contMDiffWithinAt) ζ₀ (fun y hy ↦ (fc5_notMem_Kb y hy).elim)
    (fun y hy ↦ (fc5_notMem_Kb y hy).elim) (HereditarilyLindelofSpace.isLindelof _)
    (fun y hy ↦ (fc5_notMem_Kb y hy).elim)
    (by
      rw [Manifold.regularBoundary_univ_eq_empty (I := 𝓘(ℝ, Fin 2 → ℝ)) (n := 1) le_rfl]
      simp) ⟨∅, fun _ ↦ by simp, fun y hy ↦ (fc5_notMem_Kb y hy).elim⟩]
  have h0 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 σg) = 0 := by
    refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
    have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
        (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 σg) y b =
        ξ₀.frameSign b * (gs (fc5 y) * ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ ℝ) 0 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    rw [key, gs_of_notMem (fc5_notMem_Kb y), zero_mul, mul_zero]
    rfl
  rw [h0, Manifold.densityIntegral_zero]

open Classical in
/-- **Continuity of `invFunOn h P` at the points of `h '' P ∩ K` is forced in the image theorem**:
the fold meets every other hypothesis of
`DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq` (`C¹`, injective, derivative the
identity, image the plane, `R = univ`) for `σg`, `K = Kb` and `fL`, which parametrizes the image of
the edge of `Pf`, with no outward vector there since the image is the plane. The integral of
`dσg` over the plane is `0` (`lhs_fold_eq_zero`) while the boundary integral is not
(`rhs_σg_ne_zero`). -/
theorem not_continuousWithinAt_invFunOn_fold : ¬ ∀ y ∈ fold '' Pf ∩ Kb,
    ContinuousWithinAt (Function.invFunOn fold Pf) (fold '' Pf) y := fun hhe ↦ by
  have e := DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq (f := fL)
    (o₀ := fun _ ↦ ξ₀) (h := fold) (R := univ) (P := Pf) isCompact_Kb polyhedral_Pf convex_univ
    isClosed_univ contDiffOn_fold
    (fun y hy ↦ ⟨ContinuousLinearEquiv.refl ℝ _, (hasFDerivAt_fold hy).hasFDerivWithinAt⟩)
    injOn_fold hhe (mapsTo_univ _ _)
    (by
      rw [image_fold, univ_inter]
      exact isCompact_Kb) (fun _ hx ↦ σg_of_notMem hx)
    (fun x _ ↦ (contMDiffAt_σg x).contMDiffWithinAt) ζ₀
    (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt) injective_fL.injOn
    (HereditarilyLindelofSpace.isLindelof _) hfr_fold hcov_fold hout_fold
  rw [lhs_fold_eq_zero] at e
  exact rhs_σg_ne_zero e.symm

end Fold

end DifferentialForm.MainHypothesesWitness
