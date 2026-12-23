/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib.Analysis.Calculus.Deriv.Abs
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HodgeStar

/-!
# The hypotheses of the smoothness of the Hodge star are forced

`Bundle.contMDiffWithinAt_hodgeStar` covers every signature, twisted forms (orientations given
only near the point) and oriented bundles, for metrics of every class `C^n`. Each countermodel
below keeps all hypotheses but one.

* **Local constancy of the orientation.** On the trivial line bundle over `ℝ` with its Euclidean
  metric, the orientation that flips at `0` has a star of functions jumping at `0`: it is not even
  continuous there, while the constant orientation has a smooth star
  (`not_contMDiffAt_hodgeStar_flip`).
* **Nondegeneracy.** The forms `t dx²` on `ℝ` depend smoothly on `t`, but their volume density
  `√|t|` is not differentiable at the degenerate parameter `t = 0`
  (`not_differentiableAt_ofBilin_smul`).
* **The class of the metric.** The metric `(1 + |x|) dx²` on `ℝ` is continuous in `x`, but its
  volume form `√(1 + |x|) dx` is not `C^1` at `0` (`not_contDiffAt_volumeForm_kink`), and neither is
  the pairing `⟪dx, dx⟫ = (1 + |x|)⁻¹` (`not_contDiffAt_metricPairing_kink`).
* **The class of the pairing of the values and of the forms.** For `B x = |x| ·` the pairing of
  the constant `0`-forms `1` is `|x|` (`not_contDiffAt_metricPairing_abs`), and so is the pairing
  of the `0`-form `|x|` with `1` by the product (`not_contDiffAt_metricPairing_abs_form`).
-/

open Module Bundle Filter Set ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Counterexample.HodgeStarSmooth

/-- The star of the function `1` is a nonzero top form: it is the volume form. -/
theorem hodgeStar_constOfIsEmpty_one_ne_zero {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [TopologicalSpace E₀] [IsTopologicalAddGroup E₀] [ContinuousSMul ℝ E₀] [FiniteDimensional ℝ E₀]
    [PseudoInnerProductSpace ℝ E₀] {l : ℕ} (o : Orientation ℝ E₀ (Fin (finrank ℝ E₀)))
    (hl : l + 0 = finrank ℝ E₀) :
    hodgeStar (F := ℝ) o hl (constOfIsEmpty ℝ E₀ (Fin 0) 1) ≠ 0 := fun h ↦
  volumeForm_ne_zero o (ContinuousAlternatingMap.ext fun v ↦ by
    have h1 := congrArg (fun T : E₀ [⋀^Fin l]→L[ℝ] ℝ ↦ T (v ∘ (finCongr hl.symm).symm)) h
    simpa [hodgeStar_constOfIsEmpty, Function.comp_def] using h1)

/-! ### Local constancy of the orientation is forced -/

/-- The orientation of `ℝ` of its standard basis. -/
def o₁ : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
  (Module.finBasis ℝ ℝ).orientation

/-- The orientation of the trivial line bundle over `ℝ` that flips at `0`. -/
def flipOrientation (y : ℝ) : Orientation ℝ (Trivial ℝ ℝ y) (Fin (finrank ℝ ℝ)) :=
  if 0 ≤ y then o₁ else -o₁

theorem mem_baseSet (y : ℝ) : y ∈ (trivializationAt ℝ (Trivial ℝ ℝ) (0 : ℝ)).baseSet :=
  mem_univ y

/-- The star of functions of the Euclidean line, read in the trivialization at `0` with the
orientation `o₁`. -/
def starRead (y : ℝ) : (ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ [⋀^Fin (finrank ℝ ℝ)]→L[ℝ] ℝ :=
  letI := inducedEquiv ((trivializationAt ℝ (Trivial ℝ ℝ) (0 : ℝ)).continuousLinearEquivAt ℝ y
    (mem_baseSet y)).symm
  hodgeStar ((trivializationAt ℝ (Trivial ℝ ℝ) (0 : ℝ)).mapOrientation (Fin (finrank ℝ ℝ))
    (mem_baseSet y) o₁) (Nat.add_zero (finrank ℝ ℝ))

/-- **Local constancy of the orientation is forced** in `Bundle.contMDiffAt_hodgeStar`: on the
trivial line bundle over `ℝ`, the star of functions for the orientation flipping at `0` is not
continuous at `0`. -/
theorem not_contMDiffAt_hodgeStar_flip :
    ¬ ContMDiffAt 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, (ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (ℝ [⋀^Fin (finrank ℝ ℝ)]→L[ℝ] ℝ))) 0
      (fun y ↦ TotalSpace.mk' ((ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (ℝ [⋀^Fin (finrank ℝ ℝ)]→L[ℝ] ℝ))
        (E := fun y : ℝ ↦ (Trivial ℝ ℝ y [⋀^Fin 0]→L[ℝ] Trivial ℝ ℝ y) →L[ℝ]
          (Trivial ℝ ℝ y [⋀^Fin (finrank ℝ ℝ)]→L[ℝ] Trivial ℝ ℝ y)) y
        (hodgeStar (F := Trivial ℝ ℝ y) (Orientation.reindex ℝ (Trivial ℝ ℝ y)
            (finCongr (VectorBundle.finrank_eq ℝ ℝ (Trivial ℝ ℝ) y).symm) (flipOrientation y))
          ((Nat.add_zero _).trans (VectorBundle.finrank_eq ℝ ℝ (Trivial ℝ ℝ) y).symm))) 0 := by
  intro h
  have hflip (y : ℝ) : (letI := inducedEquiv ((trivializationAt ℝ (Trivial ℝ ℝ)
      (0 : ℝ)).continuousLinearEquivAt ℝ y (mem_baseSet y)).symm
      (hodgeStar ((trivializationAt ℝ (Trivial ℝ ℝ) (0 : ℝ)).mapOrientation (Fin (finrank ℝ ℝ))
        (mem_baseSet y) (flipOrientation y)) (Nat.add_zero (finrank ℝ ℝ)) :
          (ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ [⋀^Fin (finrank ℝ ℝ)]→L[ℝ] ℝ)) =
      if 0 ≤ y then starRead y else -starRead y := by
    by_cases hy : 0 ≤ y
    · rw [flipOrientation, ite_eq_left hy, ite_eq_left hy]
      rfl
    · rw [flipOrientation, ite_eq_right hy, ite_eq_right hy, Trivialization.mapOrientation_neg]
      exact (letI := inducedEquiv ((trivializationAt ℝ (Trivial ℝ ℝ)
        (0 : ℝ)).continuousLinearEquivAt ℝ y (mem_baseSet y)).symm; hodgeStar_neg_orientation _ _)
  obtain ⟨v, hv⟩ : ∃ v, starRead 0 (constOfIsEmpty ℝ ℝ (Fin 0) 1) v ≠ 0 := by
    by_contra! hv
    exact (letI := inducedEquiv ((trivializationAt ℝ (Trivial ℝ ℝ)
      (0 : ℝ)).continuousLinearEquivAt ℝ 0 (mem_baseSet 0)).symm;
        hodgeStar_constOfIsEmpty_one_ne_zero _ _)
        (ContinuousAlternatingMap.ext hv)
  have hev : Continuous fun T : (ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ [⋀^Fin (finrank ℝ ℝ)]→L[ℝ] ℝ ↦
      T (constOfIsEmpty ℝ ℝ (Fin 0) 1) v :=
    (continuous_eval_const v).comp (continuous_eval_const _)
  have hc : ContinuousAt (fun y ↦ if 0 ≤ y then starRead y (constOfIsEmpty ℝ ℝ (Fin 0) 1) v
      else -starRead y (constOfIsEmpty ℝ ℝ (Fin 0) 1) v) 0 :=
    (hev.continuousAt.comp ((contMDiffAt_hom_bundle _).1 h).2.continuousAt).congr
      (Eventually.of_forall fun y ↦ (congrArg (fun T ↦ T (constOfIsEmpty ℝ ℝ (Fin 0) 1) v)
        ((ContinuousLinearMap.inCoordinates_hodgeStar (mem_baseSet y) (mem_baseSet y)
          (flipOrientation y) (Nat.add_zero _)).trans (hflip y))).trans
          (by dsimp only; split_ifs <;> rfl))
  have hd : ContinuousAt (fun y ↦ starRead y (constOfIsEmpty ℝ ℝ (Fin 0) 1) v) 0 :=
    (hev.continuousAt.comp ((contMDiffAt_hom_bundle _).1 (Bundle.contMDiffAt_hodgeStar
      (IB := 𝓘(ℝ, ℝ)) (n := 0) (F := ℝ) (E := Trivial ℝ ℝ) (V := ℝ) (𝒱 := Trivial ℝ ℝ)
      (fun _ ↦ o₁) (x₀ := 0) (Eventually.of_forall fun _ _ ↦ rfl)
      (Nat.add_zero _))).2.continuousAt).congr (Eventually.of_forall fun y ↦
        congrArg (fun T ↦ T (constOfIsEmpty ℝ ℝ (Fin 0) 1) v)
          (ContinuousLinearMap.inCoordinates_hodgeStar (mem_baseSet y) (mem_baseSet y) o₁
            (Nat.add_zero _)))
  have h0 := tendsto_nhds_unique ((hc.add hd).tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' (eventually_nhdsWithin_of_forall
      fun y (hy : y ∈ Set.Iio 0) ↦ by simp [not_le.2 hy]))
  have h0' : starRead 0 (constOfIsEmpty ℝ ℝ (Fin 0) 1) v +
      starRead 0 (constOfIsEmpty ℝ ℝ (Fin 0) 1) v = 0 := by
    simpa using h0
  exact hv (by linarith)

/-! ### Nondegeneracy is forced -/

/-- The coefficient of the forms `t dx²` is analytic in `t`. -/
example : ContDiff ℝ ω fun t : ℝ ↦ (t • LinearMap.mul ℝ ℝ) 1 1 := by
  have h : (fun t : ℝ ↦ (t • LinearMap.mul ℝ ℝ) 1 1) = id := funext fun t ↦ by simp
  rw [h]
  exact contDiff_id

/-- **Nondegeneracy is forced**: the volume density `√|t|` of `t dx²` is not differentiable at the
degenerate parameter `t = 0`. -/
theorem not_differentiableAt_ofBilin_smul :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ Module.Density.ofBilin (ι := Fin 1) (t • LinearMap.mul ℝ ℝ) ![1]) 0 := by
  have : Nonempty (Basis (Fin 1) ℝ ℝ) := ⟨Module.Basis.singleton (Fin 1) ℝ⟩
  have hf : (fun t : ℝ ↦ Module.Density.ofBilin (ι := Fin 1) (t • LinearMap.mul ℝ ℝ) ![1]) =
      fun t ↦ √|t| :=
    funext fun t ↦ by simp [Module.Density.ofBilin_apply, Matrix.det_unique]
  rw [hf]
  exact fun h ↦ not_differentiableAt_abs_zero ((h.pow 2).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (Real.sq_sqrt (abs_nonneg t)).symm))

/-! ### The class of the metric is forced -/

instance (x : ℝ) : NeZero (1 + |x|) :=
  ⟨by positivity⟩

/-- The metric `(1 + |x|) dx²` on `ℝ`, continuous in `x` and not `C^1` at `0`. -/
abbrev kink (x : ℝ) : PseudoInnerProductSpace ℝ ℝ :=
  rescale (1 + |x|)

/-- The coefficient `1 + |x|` of the metric `(1 + |x|) dx²` is continuous. -/
example : Continuous fun x : ℝ ↦ (letI := kink x; pseudoInner ℝ (1 : ℝ) 1) := by
  have h : Continuous fun x : ℝ ↦ (1 + |x|) * pseudoInner ℝ (1 : ℝ) 1 := by fun_prop
  exact h

/-- **The class of the metric is forced**: the volume form `√(1 + |x|) dx` of the continuous metric
`(1 + |x|) dx²` is not `C^1` at `0`. -/
theorem not_contDiffAt_volumeForm_kink :
    ¬ ContDiffAt ℝ 1 (fun x : ℝ ↦ letI := kink x; volumeForm o₁) 0 := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v, volumeForm o₁ v ≠ 0 := by
    by_contra! hv
    exact volumeForm_ne_zero o₁ (ContinuousAlternatingMap.ext hv)
  have hf : (⇑(ContinuousAlternatingMap.apply ℝ ℝ ℝ v) ∘
      fun x : ℝ ↦ letI := kink x; volumeForm o₁) = fun x ↦ √(1 + |x|) * volumeForm o₁ v :=
    funext fun x ↦ by
      simp [kink, volumeForm_rescale, Module.finrank_self, abs_of_nonneg
        (by positivity : (0 : ℝ) ≤ 1 + |x|)]
  have h1 := ((ContinuousAlternatingMap.apply ℝ ℝ ℝ v).contDiff.contDiffAt.comp 0
    h).differentiableAt one_ne_zero
  rw [hf] at h1
  refine not_differentiableAt_abs_zero ((((h1.div_const (volumeForm o₁ v)).pow 2).sub_const
    1).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_))
  simp only [Pi.pow_apply]
  rw [mul_div_cancel_right₀ _ hv, Real.sq_sqrt (by positivity), add_sub_cancel_left]

/-- The covector `dx = ⟪1, ·⟫` of the Euclidean line. -/
abbrev dx : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) (1 : ℝ))

/-- **The class of the metric is forced for the pairing**: for the continuous metric
`(1 + |x|) dx²`, the pairing `⟪dx, dx⟫ = (1 + |x|)⁻¹` is not `C^1` at `0`. -/
theorem not_contDiffAt_metricPairing_kink :
    ¬ ContDiffAt ℝ 1
      (fun x : ℝ ↦ letI := kink x; metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1 dx dx) 0 := by
  intro h
  have hf : (fun x : ℝ ↦ letI := kink x; metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1 dx dx) =
      fun x ↦ (1 + |x|)⁻¹ := funext fun x ↦ by
    rw [metricPairing_rescale, metricPairing_ofSubsingleton_pseudoInnerSL, pow_one, smul_eq_mul,
      pseudoInner_eq_inner, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
  rw [hf] at h
  have h1 : DifferentiableAt ℝ (fun x : ℝ ↦ ((1 + |x|)⁻¹)⁻¹) 0 :=
    (h.differentiableAt one_ne_zero).inv (by norm_num)
  have h2 : DifferentiableAt ℝ (fun x : ℝ ↦ 1 + |x|) 0 :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (inv_inv _).symm)
  exact not_differentiableAt_abs_zero ((h2.sub_const 1).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (add_sub_cancel_left 1 |x|).symm))

/-- **The class of the pairing of the values is forced**: for `B x = |x| ·` on `ℝ`, the pairing of
the constant `0`-forms `1` is `|x|`, not `C^1` at `0`. -/
theorem not_contDiffAt_metricPairing_abs :
    ¬ ContDiffAt ℝ 1 (fun x : ℝ ↦ metricPairing (|x| • ContinuousLinearMap.mul ℝ ℝ) 0
      (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ)) (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ))) 0 := by
  intro h
  refine not_differentiableAt_abs_zero ((h.differentiableAt one_ne_zero).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_))
  simp

/-- **The class of the forms is forced**: the pairing of the `0`-form `|x|` with the constant
`0`-form `1` by the product is `|x|`, not `C^1` at `0`. -/
theorem not_contDiffAt_metricPairing_abs_form :
    ¬ ContDiffAt ℝ 1 (fun x : ℝ ↦ metricPairing (ContinuousLinearMap.mul ℝ ℝ) 0
      (constOfIsEmpty ℝ ℝ (Fin 0) |x|) (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ))) 0 := by
  intro h
  refine not_differentiableAt_abs_zero ((h.differentiableAt one_ne_zero).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_))
  simp

end Counterexample.HodgeStarSmooth
