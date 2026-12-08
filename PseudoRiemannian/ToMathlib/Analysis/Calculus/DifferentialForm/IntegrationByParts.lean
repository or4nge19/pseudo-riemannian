/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The integral of an exact form over a finite-dimensional model vanishes

Model Stokes without boundary, in integrable form: on a finite-dimensional real normed space with
an additive Haar measure, a differentiable form `η` with `η` and every directional derivative
`D_w η` integrable has `∫ dη = 0` (`integral_extDeriv_apply_eq_zero_of_integrable`). This is
strictly stronger than the compactly supported `C¹` statement. The degree-zero engine is
`integral_fderiv_apply_eq_zero_of_integrable`, from Mathlib's
`integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`. Integrability of `dη` itself
(`integrable_extDeriv_apply`) asks only that every `D_w η` be integrable, over any nontrivially
normed field and any measure: `dη` is the alternation of `Dη` by definition, so no
differentiability enters.

Upstream target: `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean`, or a new
`DifferentialForm/IntegrationByParts.lean` beside it.
-/

@[expose] public section

open MeasureTheory

/-- `x ↦ dη x v` is integrable when every directional derivative `D_w η` is: `dη` is the
alternation of `Dη` (`extDeriv`), with no differentiability of `η`. -/
theorem integrable_extDeriv_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {μ : Measure E} {n : ℕ}
    {η : E → E [⋀^Fin n]→L[𝕜] F} (hd : ∀ w, Integrable (fun x ↦ fderiv 𝕜 η x w) μ)
    (v : Fin (n + 1) → E) : Integrable (fun x ↦ extDeriv η x v) μ := by
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp only [h, one_smul, neg_smul]
  · exact (ContinuousAlternatingMap.apply 𝕜 E F (i.removeNth v)).integrable_comp (hd (v i))
  · exact ((ContinuousAlternatingMap.apply 𝕜 E F (i.removeNth v)).integrable_comp (hd (v i))).neg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A differentiable integrable function whose derivative along `v` is integrable has
`∫ D_v g = 0`. -/
theorem integral_fderiv_apply_eq_zero_of_integrable {g : E → F} (hg : Differentiable ℝ g)
    (hi : Integrable g μ) (v : E) (hd : Integrable (fun x ↦ fderiv ℝ g x v) μ) :
    ∫ x, fderiv ℝ g x v ∂μ = 0 := by
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := fun _ ↦ (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hd) (by simpa using hi)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg x)

/-- **Model Stokes, integrable form**: strictly stronger than the compactly supported `C¹` P1:
differentiable `η` with `η` and every directional derivative `D_w η` integrable. -/
theorem integral_extDeriv_apply_eq_zero_of_integrable {n : ℕ}
    {η : E → E [⋀^Fin n]→L[ℝ] F} (hη : Differentiable ℝ η) (hi : Integrable η μ)
    (hd : ∀ w, Integrable (fun x ↦ fderiv ℝ η x w) μ) (v : Fin (n + 1) → E) :
    ∫ x, extDeriv η x v ∂μ = 0 := by
  have hfd : ∀ (i : Fin (n + 1)) x, fderiv ℝ (η · (i.removeNth v)) x =
      (ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).comp (fderiv ℝ η x) := fun i x ↦
    ((ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).hasFDerivAt.comp x
      (hη x).hasFDerivAt).fderiv
  have hI : ∀ i : Fin (n + 1), Integrable (fun x ↦ fderiv ℝ (η · (i.removeNth v)) x (v i)) μ :=
    fun i ↦ by
      simpa [hfd] using
        (ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).integrable_comp (hd (v i))
  have hg : ∀ i : Fin (n + 1), ∫ x, fderiv ℝ (η · (i.removeNth v)) x (v i) ∂μ = 0 := fun i ↦
    integral_fderiv_apply_eq_zero_of_integrable μ (g := (η · (i.removeNth v)))
      (((ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).differentiable).comp hη)
      ((ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).integrable_comp hi) (v i) (hI i)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), Integrable
      (fun x ↦ (-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (η · (i.removeNth v)) x (v i)) μ := fun i _ ↦
    (hI i).smul _
  simp_rw [extDeriv_apply (hη _), ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [integral_finsetSum _ hint]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_smul, hg i, smul_zero]
