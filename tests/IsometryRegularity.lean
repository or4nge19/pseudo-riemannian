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
    (leviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ)).IsEinsteinVacuum 0 := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have h := (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F × ℝ)
    ).satisfiesEinstein_mpullbackBilin_of_two (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isLeviCivitaConnection_trivialTangent ((shear F).contMDiff.of_le le_top) rfl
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

end Falsifiers

end IsometryRegularityTest
