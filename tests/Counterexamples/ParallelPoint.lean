/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Parallel
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

/-!
# An integrable transport coefficient without pointwise parallel transport

On the trivial real line bundle, add `1_{0} dx` to the trivial connection. Along the identity,
a parallel section has derivative zero off the origin. Its derivative at the origin must also
vanish by continuity of the section and extension of the zero derivative. But the parallel
equation there requires the derivative to be minus the initial value.

## Main statements

* `Counterexample.ParallelPoint.not_exists_isParallelOn` rules out replacing continuity of
  the connection by a locally integrable bound in the pointwise existence theorem.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set Filter
open scoped Manifold Topology

namespace Counterexample.ParallelPoint

local notation "V" => Bundle.Trivial ℝ ℝ

/-- The line connection with connection form supported at the origin. -/
@[expose] def pointConnection : CovariantDerivative 𝓘(ℝ) ℝ V :=
  (trivial 𝓘(ℝ) ℝ ℝ).addOneForm fun x ↦ if x = 0 then ContinuousLinearMap.mul ℝ ℝ else 0

/-- In every standard frame the coefficient is multiplication at zero and vanishes elsewhere. -/
theorem connectionCoeff_pointConnection (o t : ℝ) :
    pointConnection.connectionCoeff o (extChartAt 𝓘(ℝ) o t) =
      if t = 0 then ContinuousLinearMap.mul ℝ ℝ else 0 := by
  have ht : t ∈ (chartAt ℝ o).source := by simp
  have he : t ∈ (trivializationAt ℝ V o).baseSet := by
    simp [Trivial.fiberBundle_trivializationAt']
  ext
  rw [connectionCoeff_apply_eq_cov _ ht he]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.symmL_trivialization,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply,
    pointConnection, addOneForm, trivial_const, zero_add]
  by_cases h : t = 0 <;> simp [h]
  exact one_mul (1 : ℝ)

/-- Replacing only the `C⁰` connection hypothesis of
`CovariantDerivative.exists_isParallelOn` by local integrability of the product of the
connection and velocity norms fails. The curve is the identity on the entire real line. -/
theorem not_exists_isParallelOn :
    let γ : ℝ → ℝ := id
    let s : Set ℝ := univ
    s.OrdConnected ∧ ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ s ∧ (0 : ℝ) ∈ s ∧
      (∀ o ∈ s, IntegrableAtFilter (fun t ↦
        ‖pointConnection.connectionCoeff (γ o) (extChartAt 𝓘(ℝ) (γ o) (γ t))‖ *
          ‖(trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (γ o)).continuousLinearMapAt ℝ (γ t)
            (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) γ s t (1 : ℝ))‖) (𝓝[s] o) volume) ∧
      ¬∃ X : ℝ → ℝ, pointConnection.IsParallelOn γ s X ∧ X 0 = 1 := by
  refine ⟨ordConnected_univ, contMDiff_id.contMDiffOn, mem_univ _, fun o _ ↦ ?_, ?_⟩
  · apply integrableAtFilter_zero.congr
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    have hΓ : pointConnection.connectionCoeff o (extChartAt 𝓘(ℝ) o t) = 0 :=
      (connectionCoeff_pointConnection o t).trans (ite_eq_right ht)
    have hn : ‖pointConnection.connectionCoeff o (extChartAt 𝓘(ℝ) o t)‖ = 0 := by
      rw [hΓ]
      exact ContinuousLinearMap.opNorm_zero
    exact (mul_eq_zero_of_left hn _).symm
  rintro ⟨X, hX, h₀⟩
  have hd (t : ℝ) : HasDerivAt X (if t = 0 then -X t else 0) t := by
    have h := pointConnection.hasDerivWithinAt_readout_of_covDerivWithin_eq_zero
      (s := univ) (p := t) subset_rfl (mem_chart_source ℝ t)
      (FiberBundle.mem_baseSet_trivializationAt ℝ V t)
      mdifferentiableWithinAt_id (hX.1 t (mem_univ t)) (hX.2 t (mem_univ t))
    simp only [id_eq, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply,
      connectionCoeff_pointConnection, mfderivWithin_univ, mfderiv_id,
      TangentBundle.continuousLinearMapAt_model_space, hasDerivWithinAt_univ] at h
    refine h.congr_deriv ?_
    by_cases ht : t = 0
    · rw [ite_eq_left ht, ite_eq_left ht]
      exact congrArg Neg.neg (one_mul (X t))
    · rw [ite_eq_right ht, ite_eq_right ht, zero_apply, zero_apply, neg_zero]
  have hz : HasDerivAt X 0 0 :=
    hasDerivAt_of_hasDerivAt_of_ne (g := fun _ ↦ 0)
      (fun t ht ↦ by simpa [ht] using hd t) (hd 0).continuousAt continuousAt_const
  simpa [h₀] using hz.unique (hd 0)

end Counterexample.ParallelPoint
