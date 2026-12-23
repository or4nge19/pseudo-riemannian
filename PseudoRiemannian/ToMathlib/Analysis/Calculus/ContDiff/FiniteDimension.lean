/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.Multipliers

/-!
# The determinant of continuous endomorphisms is smooth

`ContinuousLinearMap.contDiff_det`: `f ↦ det f` is `C^n` on `E →L[𝕜] E`, `ω` included, the
smooth counterpart of Mathlib's `ContinuousLinearMap.continuous_det`. As there, `E` need not be
finite-dimensional: otherwise the determinant is the constant `1`.
-/

@[expose] public section

open Module

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The determinant is `C^n`** on continuous endomorphisms, `ω` included. -/
theorem ContinuousLinearMap.contDiff_det {n : WithTop ℕ∞} :
    ContDiff 𝕜 n fun f : E →L[𝕜] E ↦ f.det := by
  by_cases hE : Module.Finite 𝕜 E
  · set b := Module.finBasis 𝕜 E
    have h : (fun f : E →L[𝕜] E ↦ f.det) =
        fun f : E →L[𝕜] E ↦ (LinearMap.toMatrix b b (f : E →ₗ[𝕜] E)).det :=
      funext fun f ↦ (LinearMap.det_toMatrix b _).symm
    rw [h]
    refine contDiff_iff_contDiffAt.2 fun f ↦ ContDiffWithinAt.contDiffAt
      (ContDiffWithinAt.matrix_det fun i j ↦ ?_) Filter.univ_mem
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    exact ((LinearMap.toContinuousLinearMap (b.coord i)).comp
      (ContinuousLinearMap.apply 𝕜 E (b j))).contDiff.contDiffWithinAt
  · have h : (fun f : E →L[𝕜] E ↦ f.det) = fun _ ↦ 1 :=
      funext fun f ↦ LinearMap.det_eq_one_of_not_module_finite hE _
    rw [h]
    exact contDiff_const
