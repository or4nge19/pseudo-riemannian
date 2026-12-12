/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Covariance
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.IsometryRegularity

/-! # Regularity of local isometries, end to end

**The law computes.** The shear `σ (x, t) = (x, t + ⟪x, x⟫)` of `F × ℝ` is an isometry from
`σ^* η` to Minkowski space `η`. The transformation law in charts
(`fderiv_fderiv_writtenInExtChartAt_eq_christoffel`), with the Christoffel symbols
`Γ(v, w) = (0, ⟪v₁, w₁⟫ + ⟪w₁, v₁⟫)` of `σ^* η` (`CovarianceTest.christoffel_shearMetric`) and the
vanishing symbols of `η`, gives the second derivative `D²σ(v, w) = (0, ⟪v₁, w₁⟫ + ⟪w₁, v₁⟫)`.
General covariance applies to `σ` as a `C²` map (`satisfiesEinstein_mpullbackBilin_of_two`).

**Equal dimension is forced.** The curve `t ↦ (t, t², 0)` in `ℝ × ℝ × ℝ` with the form
`u₁v₁ + u₂v₃ + u₃v₂` pulls it back to the flat `dt²`: every hypothesis of
`fderiv_fderiv_apply_eq_christoffel` but equal dimension holds, the Christoffel symbols vanish on
both sides, and `D²F = (0, 2, 0) ≠ 0`. The normal direction `(0, 1, 0)` is null.

**Nondegeneracy of the pulled-back form is forced.** `t ↦ t² / 2` on `ℝ`, with `h = 1`, pulls back
to `t²`, degenerate at `0`, where `D²F = 1` and the right side of the law is `0`.

**Symmetry of `h` is forced.** The shear `(x, t) ↦ (x, t + x²)` of `ℝ²` pulls the constant
nondegenerate form `u₁v₁ + u₁v₂ - u₂v₁ + u₂v₂` back; the law fails at `(e₁, e₁)`. The form is
constant, so the defect is not a derivative of its antisymmetric part `ω`: it is
`½ (h(DF b, D²F(a, c)) - h(D²F(a, c), DF b))`, `ω` against `D²F`.
-/

public noncomputable section

open PseudoRiemannian CovariantDerivative ContinuousLinearMap Filter Module
open scoped Manifold ContDiff Topology

namespace IsometryRegularityTest

section Shear

open CovarianceTest

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **General covariance for a `C²` map**: `σ^* η` is vacuum, from Minkowski space, with the
shear taken only as a `C²` map. -/
theorem isEinsteinVacuum_shearMetric_of_two :
    letI := (shearMetric F).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ)).IsEinsteinVacuum 0 := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have h := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ)
    ).satisfiesEinstein_mpullbackBilin_of_two (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent ((shear F).contMDiff.of_le le_top) rfl
    (fun _ _ _ ↦ rfl) (isEinsteinVacuum_minkowski F)
  rwa [mpullbackBilin_zero] at h

omit [FiniteDimensional ℝ F] in
/-- The Christoffel symbols of Minkowski space vanish in every chart of `F × ℝ`. -/
theorem christoffel_metricInChart_minkowski (x₀ x : F × ℝ) :
    letI := tangentPseudoInnerProductSpace (F × ℝ)
    christoffel (metricInChart 𝓘(ℝ, F × ℝ) x₀) x = 0 := by
  let _ := tangentPseudoInnerProductSpace (F × ℝ)
  have h : metricInChart 𝓘(ℝ, F × ℝ) x₀ = fun _ ↦ metricInChart 𝓘(ℝ, F × ℝ) x₀ x₀ :=
    funext fun y ↦ ext fun u ↦ ext fun v ↦ by
      rw [metricInChart_model_space, metricInChart_model_space]
      rfl
  rw [h, christoffel_const]
  rfl

/-- **The second derivative of the shear from the transformation law**:
`D²σ(v, w) = (0, ⟪v₁, w₁⟫ + ⟪w₁, v₁⟫)`. -/
theorem fderiv_fderiv_shear (p v w : F × ℝ) :
    fderiv ℝ (fderiv ℝ (shear F)) p v w = (0, inner ℝ v.1 w.1 + inner ℝ w.1 v.1) := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have h := fderiv_fderiv_writtenInExtChartAt_eq_christoffel
    (instN := tangentPseudoInnerProductSpace (F × ℝ)) BoundarylessManifold.isInteriorPoint
    (((shear F).contMDiff p).of_le le_top) rfl (.of_forall fun _ _ _ ↦ rfl) v w
  simp only [writtenInExtChartAt_model_space, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq] at h
  rw [christoffel_metricInChart_minkowski, christoffel_shearMetric, fderiv_shear] at h
  simpa using h

/-- **The bootstrap on the shear**: `σ`, taken as a `C²` isometry from `σ^* η` to `η`, is `C⁴`
(`contMDiffAt_succ_of_isometry` at `n = 3`) and smooth (`contMDiffAt_infty_of_isometry`). -/
theorem contMDiffAt_shear_of_two (p : F × ℝ) :
    ContMDiffAt 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) ((3 : ℕ) + 1) (shear F) p ∧
      ContMDiffAt 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) ∞ (shear F) p := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  exact ⟨contMDiffAt_succ_of_isometry (n := 3) (instN := tangentPseudoInnerProductSpace (F × ℝ))
    BoundarylessManifold.isInteriorPoint (((shear F).contMDiff p).of_le le_top) rfl
    (.of_forall fun _ _ _ ↦ rfl), contMDiffAt_infty_of_isometry
    (instN := tangentPseudoInnerProductSpace (F × ℝ)) BoundarylessManifold.isInteriorPoint
    (((shear F).contMDiff p).of_le le_top) rfl (.of_forall fun _ _ _ ↦ rfl)⟩

end Shear

section Falsifiers

/-- The curve `t ↦ (t, t², 0)`. -/
@[expose] def nullCurve (t : ℝ) : ℝ × ℝ × ℝ := (t, t ^ 2, 0)

/-- The form `u₁v₁ + u₂v₃ + u₃v₂`. -/
@[expose] def nullForm : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (mul ℝ ℝ).bilinearComp (fst ℝ ℝ (ℝ × ℝ)) (fst ℝ ℝ (ℝ × ℝ)) +
    (mul ℝ ℝ).bilinearComp ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))
      ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) +
    (mul ℝ ℝ).bilinearComp ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))
      ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))

/-- `nullForm` evaluated. -/
theorem nullForm_apply (u v : ℝ × ℝ × ℝ) :
    nullForm u v = u.1 * v.1 + u.2.1 * v.2.2 + u.2.2 * v.2.1 := by
  simp [nullForm]

/-- The curve is smooth. -/
theorem contDiff_nullCurve : ContDiff ℝ 2 nullCurve :=
  contDiff_id.prodMk ((contDiff_id.pow 2).prodMk contDiff_const)

/-- The velocity of the curve, `(1, 2t, 0)`. -/
theorem deriv_nullCurve : deriv nullCurve = fun t ↦ (1, 2 * t, 0) := by
  funext t
  have h : HasDerivAt nullCurve ((1 : ℝ), ((2 : ℕ) : ℝ) * t ^ (2 - 1), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_pow 2 t).prodMk (hasDerivAt_const t (0 : ℝ)))
  rw [h.deriv]
  simp

/-- On the line, the second derivative at `(1, 1)` is `deriv (deriv f)`. -/
theorem fderiv_fderiv_one_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W}
    {x : ℝ} (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (fderiv ℝ f) x 1 1 = deriv (deriv f) x := by
  have h1 := DFunLike.congr_fun (fderiv_clm_apply h (differentiableAt_const (1 : ℝ))) 1
  simp only [fderiv_const_apply, comp_zero, zero_add, flip_apply] at h1
  exact h1.symm

/-- **Equal dimension is forced** in `fderiv_fderiv_apply_eq_christoffel`: all other hypotheses
hold for the null curve and the flat forms, and the law fails. -/
theorem nullCurve_falsifies_finrank :
    (∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ nullCurve y) ∧
      DifferentiableAt ℝ (fderiv ℝ nullCurve) 0 ∧
      DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ nullForm) (nullCurve 0) ∧
      (∀ a b, nullForm a b = nullForm b a) ∧
      (∀ y a b, mul ℝ ℝ a b = nullForm (fderiv ℝ nullCurve y a) (fderiv ℝ nullCurve y b)) ∧
      (mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).IsInvertible ∧
      finrank ℝ ℝ ≠ finrank ℝ (ℝ × ℝ × ℝ) ∧
      fderiv ℝ (fderiv ℝ nullCurve) 0 1 1 ≠
        fderiv ℝ nullCurve 0 (christoffel (fun _ ↦ mul ℝ ℝ) 0 1 1) -
          christoffel (fun _ ↦ nullForm) (nullCurve 0) (fderiv ℝ nullCurve 0 1)
            (fderiv ℝ nullCurve 0 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ nullCurve) 0 :=
    (contDiff_nullCurve.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0
  refine ⟨.of_forall fun y ↦ contDiff_nullCurve.differentiable (by norm_num) y, hd,
    differentiableAt_const _, fun a b ↦ by simp only [nullForm_apply]; ring,
    fun y a b ↦ ?_, isInvertible_of_nondegenerate fun v hv ↦ by simpa using hv 1,
    by simp, ?_⟩
  · simp [fderiv_eq_smul_deriv, deriv_nullCurve, nullForm_apply]
  · rw [fderiv_fderiv_one_one hd, deriv_nullCurve, christoffel_const, christoffel_const]
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (((hasDerivAt_id (0 : ℝ)).const_mul
      2).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).deriv
    simp only [id] at h
    rw [h]
    simp

/-- `t ↦ t² / 2`. -/
@[expose] def halfSquare (t : ℝ) : ℝ := t ^ 2 / 2

/-- The velocity of `t ↦ t² / 2` is `t`. -/
theorem deriv_halfSquare : deriv halfSquare = fun t ↦ t := by
  funext t
  have h : HasDerivAt halfSquare (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
    (hasDerivAt_pow 2 t).div_const 2
  rw [h.deriv]
  simp

/-- **Nondegeneracy of `g` is forced** in `fderiv_fderiv_apply_eq_christoffel`: `(t² / 2)^* 1` is
degenerate at `0`, and the law fails there. -/
theorem halfSquare_falsifies_nondegenerate :
    ¬ ((mul ℝ ℝ).bilinearComp (fderiv ℝ halfSquare 0) (fderiv ℝ halfSquare 0) :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ).IsInvertible ∧
      fderiv ℝ (fderiv ℝ halfSquare) 0 1 1 ≠
        fderiv ℝ halfSquare 0 (christoffel (fun y ↦ (mul ℝ ℝ).bilinearComp
          (fderiv ℝ halfSquare y) (fderiv ℝ halfSquare y)) 0 1 1) -
          christoffel (fun _ ↦ mul ℝ ℝ) (halfSquare 0) (fderiv ℝ halfSquare 0 1)
            (fderiv ℝ halfSquare 0 1) := by
  have h0 : fderiv ℝ halfSquare 0 = 0 := by
    ext
    simp [fderiv_eq_smul_deriv, deriv_halfSquare]
  have hC : ContDiff ℝ 2 halfSquare := (contDiff_id.pow 2).div_const 2
  have hd : DifferentiableAt ℝ (fderiv ℝ halfSquare) 0 :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := h.injective (a₁ := 1) (a₂ := 0) (by ext; simp [h0])
    norm_num at this
  · rw [fderiv_fderiv_one_one hd, deriv_halfSquare, h0, christoffel_const]
    simp

/-- The constant nondegenerate nonsymmetric form `u₁v₁ + u₁v₂ - u₂v₁ + u₂v₂` on `ℝ²`. -/
@[expose] def skewForm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (fst ℝ ℝ ℝ) + (mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (snd ℝ ℝ ℝ)
    - (mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (fst ℝ ℝ ℝ)
    + (mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (snd ℝ ℝ ℝ)

/-- `skewForm` evaluated. -/
theorem skewForm_apply (u v : ℝ × ℝ) :
    skewForm u v = u.1 * v.1 + u.1 * v.2 - u.2 * v.1 + u.2 * v.2 := by
  simp [skewForm]

/-- `skewForm` is nondegenerate. -/
theorem isInvertible_skewForm : skewForm.IsInvertible := by
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have h1 := hv (1, 0)
  have h2 := hv (0, 1)
  simp only [skewForm_apply] at h1 h2
  ext <;> simp <;> linarith

/-- The shear `(x, t) ↦ (x, t + x²)` of `ℝ²`. -/
@[expose] def realShear : ℝ × ℝ → ℝ × ℝ := ⇑(CovarianceTest.shear ℝ)

/-- The pullback of `skewForm` by `realShear`. -/
@[expose] def skewPullback (y : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  skewForm.bilinearComp (fderiv ℝ realShear y) (fderiv ℝ realShear y)

theorem contDiff_realShear : ContDiff ℝ ω realShear :=
  contMDiff_iff_contDiff.1 (CovarianceTest.shear ℝ).contMDiff

theorem fderiv_realShear_zero (v : ℝ × ℝ) : fderiv ℝ realShear 0 v = v := by
  rw [realShear, CovarianceTest.fderiv_shear]
  simp

theorem fderiv_fderiv_realShear (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ realShear) 0 v w = (0, v.1 * w.1 + w.1 * v.1) := by
  rw [realShear, fderiv_fderiv_shear]
  simp only [RCLike.inner_apply, conj_trivial]
  ring_nf

/-- **Symmetry of `h` is forced** in `fderiv_fderiv_apply_eq_christoffel`: `realShear` pulls the
constant nonsymmetric `skewForm` back to the nondegenerate `skewPullback`, every other hypothesis
holds, and the law fails at `(e₁, e₁)`. -/
theorem realShear_falsifies_symmetric :
    (∀ᶠ y in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ realShear y) ∧
      DifferentiableAt ℝ (fderiv ℝ realShear) 0 ∧
      DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ skewForm) (realShear 0) ∧
      (∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ∀ a b,
        skewPullback y a b = skewForm (fderiv ℝ realShear y a) (fderiv ℝ realShear y b)) ∧
      (skewPullback 0).IsInvertible ∧ finrank ℝ (ℝ × ℝ) = finrank ℝ (ℝ × ℝ) ∧
      ¬ (∀ a b, skewForm a b = skewForm b a) ∧
      ¬ (∀ a b : ℝ × ℝ, fderiv ℝ (fderiv ℝ realShear) 0 a b =
        fderiv ℝ realShear 0 (christoffel skewPullback 0 a b) -
          christoffel (fun _ ↦ skewForm) (realShear 0) (fderiv ℝ realShear 0 a)
            (fderiv ℝ realShear 0 b)) := by
  have hF : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ realShear y :=
    .of_forall fun y ↦ contDiff_realShear.differentiable (by simp) y
  have hF' : DifferentiableAt ℝ (fderiv ℝ realShear) 0 :=
    (contDiff_realShear.fderiv_right (m := 1) (by simp)).differentiable (by simp) 0
  have hh : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ skewForm) (realShear 0) :=
    differentiableAt_const _
  have hpull : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ∀ a b,
      skewPullback y a b = skewForm (fderiv ℝ realShear y a) (fderiv ℝ realShear y b) :=
    .of_forall fun y a b ↦ by simp [skewPullback]
  have hg0 : skewPullback 0 = skewForm :=
    ext fun a ↦ ext fun b ↦ by simp [skewPullback, fderiv_realShear_zero]
  have hg : (skewPullback 0).IsInvertible := hg0 ▸ isInvertible_skewForm
  refine ⟨hF, hF', hh, hpull, hg, rfl, fun hs ↦ ?_, fun hlaw ↦ ?_⟩
  · have h := hs (1, 0) (0, 1)
    simp only [skewForm_apply] at h
    norm_num at h
  · have hl := hlaw (1, 0) (1, 0)
    rw [christoffel_const, Pi.zero_apply, zero_apply, zero_apply, sub_zero, fderiv_realShear_zero,
      fderiv_fderiv_realShear] at hl
    have hk := apply_christoffel hg (1, 0) (1, 0) (1, 0)
    rw [← hl, fderiv_apply_eq_of_eventually_apply_eq hF.self_of_nhds hF' hh hpull] at hk
    simp only [fderiv_const_apply, fderiv_realShear_zero, fderiv_fderiv_realShear, hg0,
      skewForm_apply, zero_apply] at hk
    norm_num at hk

end Falsifiers

end IsometryRegularityTest
