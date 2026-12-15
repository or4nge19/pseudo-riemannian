/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Calculus.KillingField
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The angular one-form on the punctured plane

The form `Im (dz / z)` has symmetric derivative and local primitives. Its pullback
by the unit circle is `dt`, which excludes a single primitive on the punctured plane.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology Real

namespace Counterexample.KillingPotential

/-- The pairing `(w,v) ↦ Im(wv)` is real bilinear. -/
def imMul : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (imCLM.postcomp ℂ).comp (ContinuousLinearMap.mul ℝ ℂ)

/-- The angular form, considered only away from zero. -/
def angular (z : ℂ) : ℂ →L[ℝ] ℝ := imMul z⁻¹

/-- The angular form is closed at every nonzero point. -/
theorem angular_closed (z : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℝ angular z ∧
      ∀ u v, fderiv ℝ angular z u v = fderiv ℝ angular z v u := by
  have hd := imMul.hasFDerivAt.comp z (hasFDerivAt_inv' (𝕜 := ℝ) hz)
  refine ⟨hd.differentiableAt, fun u v ↦ ?_⟩
  have he : fderiv ℝ angular z = _ := hd.fderiv
  rw [he]
  exact congrArg Complex.im (by
    suffices -(z⁻¹ * u * z⁻¹) * v = -(z⁻¹ * v * z⁻¹) * u from this
    ring)

/-- Traversing the circle increases a putative potential by `2π`, even though
the initial and final points coincide. -/
theorem angular_not_exact :
    ¬ ∃ f : ℂ → ℝ, ∀ z ∈ ({0}ᶜ : Set ℂ), HasFDerivAt f (angular z) z := by
  rintro ⟨f, hf⟩
  let c := fun t : ℝ ↦ Complex.exp (t * I)
  have hc (t : ℝ) : HasDerivAt c (c t * I) t := by
    simpa [c] using ((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp
  have hd (t : ℝ) : HasDerivAt (fun u ↦ f (c u) - u) 0 t := by
    have hne : c t ≠ 0 := Complex.exp_ne_zero _
    have he : angular (c t) (c t * I) = 1 := by
      suffices (Complex.im ((c t)⁻¹ * (c t * I))) = 1 from this
      rw [inv_mul_cancel_left₀ hne, I_im]
    have h := (hf (c t) hne).comp_hasDerivAt t (hc t)
    rw [he] at h
    simpa using! h.sub (hasDerivAt_id' t)
  have h := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) 0 (2 * π)
  simp [c, Complex.exp_two_pi_mul_I] at h
  linarith [Real.pi_pos]

/-- Dropping only convexity in `Convex.exists_contDiffOn_two_of_fderiv_symmetric`
or `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric` fails. The form is `C¹`,
symmetric in its derivative and locally exact on the open punctured plane. -/
theorem convexity_required :
    let s := ({0}ᶜ : Set ℂ)
    IsOpen s ∧ ContDiffOn ℝ 1 angular s ∧ DifferentiableOn ℝ angular s ∧
      (∀ z ∈ s, ∀ u v, fderiv ℝ angular z u v = fderiv ℝ angular z v u) ∧
      (∀ z ∈ s, ∃ f : ℂ → ℝ, ∀ᶠ w in 𝓝 z, HasFDerivAt f (angular w) w) ∧
      ¬ Convex ℝ s ∧ ¬ ∃ f : ℂ → ℝ, ∀ z ∈ s, HasFDerivAt f (angular z) z := by
  let s := ({0}ᶜ : Set ℂ)
  have ho : IsOpen s := isClosed_singleton.isOpen_compl
  have hC : ContDiffOn ℝ 1 angular s := imMul.contDiff.comp_contDiffOn (contDiffOn_inv ℝ)
  have hd : DifferentiableOn ℝ angular s :=
    fun z hz ↦ (angular_closed z hz).1.differentiableWithinAt
  have hs : ∀ z ∈ s, ∀ u v, fderiv ℝ angular z u v = fderiv ℝ angular z v u :=
    fun z hz ↦ (angular_closed z hz).2
  exact ⟨ho, hC, hd, hs, ho.exists_locally_hasFDerivAt_of_symmetric hd hs,
    fun hc ↦ by
      obtain ⟨f, -, hf⟩ := hc.exists_contDiffOn_two_of_fderiv_symmetric ho hC hs
      exact angular_not_exact ⟨f, hf⟩,
    angular_not_exact⟩

end Counterexample.KillingPotential
