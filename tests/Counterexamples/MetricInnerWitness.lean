/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positivity of the induced scalar product needs a definite metric

The positivity statements of the induced scalar product, `metricNormSq_nonneg`,
`metricNormSq_eq_zero_iff`, `metricNormSq_pos` and `tensorInner_self_nonneg`, assume a positive
definite metric. On the Minkowski plane `ℝ^{1,1}`, `ℝ × ℝ` with
`⟪(a, b), (a', b')⟫ = a a' - b b'` (`PseudoInnerProductSpace.prodDiff`), each conclusion fails:

* a symmetric bilinear form has negative square (`exists_symm_metricNormSq_neg_minkowski`), so
  `metricNormSq_nonneg` fails (`not_forall_metricNormSq_nonneg`);
* the square `ℓ ⊗ ℓ` of the null covector `ℓ = (1, 1)♭` is nonzero with zero square
  (`null_square_ne_zero`, `metricNormSq_null_square`), so `metricNormSq_eq_zero_iff` and
  `metricNormSq_pos` fail;
* the covector `(0, 1)♭`, a `1`-tensor, has square `-1` (`tensorInner_timelike`), so
  `tensorInner_self_nonneg` fails.

The general statement is `PseudoInnerProductSpace.exists_symm_metricNormSq_neg_iff`.

The twisted pairing `h_{ab} k^{ba} = tr (h♯ ∘ k♯)`, which `metricInner` replaced, fails positivity
already in the Euclidean plane: on the antisymmetric `dx ⊗ dy - dy ⊗ dx` it is `-2`
(`trace_sharpL_comp_sharpL_area`), while its induced square is `2` (`metricNormSq_area`).
-/

@[expose] public section

open PseudoInnerProductSpace

namespace MetricInnerWitness

section Minkowski

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- In `ℝ^{1,1}` some symmetric form has negative square. -/
theorem exists_symm_metricNormSq_neg_minkowski :
    ∃ h : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, (∀ a b, h a b = h b a) ∧ metricNormSq h < 0 :=
  exists_symm_metricNormSq_neg (by rw [index_prodDiff]; simp) (by rw [coindex_prodDiff]; simp)

/-- Positivity of `metricNormSq_nonneg` fails without a definite metric. -/
theorem not_forall_metricNormSq_nonneg :
    ¬ ∀ h : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, 0 ≤ metricNormSq h := fun hall ↦ by
  obtain ⟨h, -, hneg⟩ := exists_symm_metricNormSq_neg_minkowski
  exact (hall h).not_gt hneg

/-- The null covector `ℓ = (1, 1)♭`, `ℓ(a, b) = a - b`. -/
noncomputable def ℓ : ℝ × ℝ →L[ℝ] ℝ :=
  PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) ((1, 1) : ℝ × ℝ)

theorem ℓ_apply (v : ℝ × ℝ) : ℓ v = v.1 - v.2 := by
  simp [ℓ, prodDiff_pseudoInner]

/-- The square of `ℓ ⊗ ℓ` vanishes: `⟨ℓ ⊗ ℓ, ℓ ⊗ ℓ⟩ = g⁻¹(ℓ, ℓ)² = ⟪(1, 1), (1, 1)⟫² = 0`. -/
theorem metricNormSq_null_square : metricNormSq (ℓ.smulRight ℓ) = 0 := by
  rw [metricNormSq, metricInner_smulRight_smulRight, dualPseudoInnerSL_eq_pseudoInner_sharpL, ℓ,
    sharpL_pseudoInnerSL, prodDiff_pseudoInner]
  simp

theorem null_square_ne_zero : ℓ.smulRight ℓ ≠ 0 := fun h0 ↦ by
  have := congrArg (fun B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ ↦ B (1, 0) (1, 0)) h0
  simp [ℓ_apply] at this

/-- The zero-square criterion `metricNormSq_eq_zero_iff` fails without a definite metric. -/
theorem not_metricNormSq_eq_zero_iff :
    ¬ ∀ h : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, metricNormSq h = 0 ↔ h = 0 := fun hall ↦
  null_square_ne_zero ((hall _).1 metricNormSq_null_square)

/-- The time covector `(0, 1)♭` as a `1`-tensor. -/
noncomputable def timeTensor : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ :=
  MultilinearMap.ofSubsingleton (RingHom.id ℝ) (ℝ × ℝ) ℝ (0 : Fin 1)
    (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) ((0, 1) : ℝ × ℝ)).toLinearMap

/-- The square of the `1`-tensor `(0, 1)♭` is `⟪(0, 1), (0, 1)⟫ = -1`. -/
theorem tensorInner_timelike : tensorInner timeTensor timeTensor = -1 := by
  rw [tensorInner_one_eq_dualPseudoInnerSL
    (α := PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) ((0, 1) : ℝ × ℝ))
    (β := PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) ((0, 1) : ℝ × ℝ))
    (fun _ ↦ rfl) (fun _ ↦ rfl),
    dualPseudoInnerSL_eq_pseudoInner_sharpL, sharpL_pseudoInnerSL, prodDiff_pseudoInner]
  simp

/-- `tensorInner_self_nonneg` fails without a definite metric. -/
theorem not_tensorInner_self_nonneg : ¬ 0 ≤ tensorInner timeTensor timeTensor := by
  rw [tensorInner_timelike]
  norm_num

end Minkowski

section Euclidean

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate covectors `dx`, `dy` of the Euclidean plane. -/
noncomputable def dx : 𝔼 →L[ℝ] ℝ :=
  PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (EuclideanSpace.single 0 1)

noncomputable def dy : 𝔼 →L[ℝ] ℝ :=
  PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (EuclideanSpace.single 1 1)

/-- The antisymmetric area form `dx ⊗ dy - dy ⊗ dx`. -/
noncomputable def area : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := dx.smulRight dy - dy.smulRight dx

/-- The induced square of the area form is `2`. -/
theorem metricNormSq_area : metricNormSq area = 2 := by
  have h00 :
      pseudoInner ℝ (EuclideanSpace.single 0 (1 : ℝ) : 𝔼) (EuclideanSpace.single 0 1) = 1 := by
    rw [pseudoInner_eq_inner, EuclideanSpace.inner_single_left]
    simp
  have h01 :
      pseudoInner ℝ (EuclideanSpace.single 0 (1 : ℝ) : 𝔼) (EuclideanSpace.single 1 1) = 0 := by
    rw [pseudoInner_eq_inner, EuclideanSpace.inner_single_left]
    simp
  have h10 :
      pseudoInner ℝ (EuclideanSpace.single 1 (1 : ℝ) : 𝔼) (EuclideanSpace.single 0 1) = 0 := by
    rw [pseudoInner_eq_inner, EuclideanSpace.inner_single_left]
    simp
  have h11 :
      pseudoInner ℝ (EuclideanSpace.single 1 (1 : ℝ) : 𝔼) (EuclideanSpace.single 1 1) = 1 := by
    rw [pseudoInner_eq_inner, EuclideanSpace.inner_single_left]
    simp
  simp only [metricNormSq, area, metricInner_sub_left, metricInner_sub_right,
    metricInner_smulRight_smulRight, dualPseudoInnerSL_eq_pseudoInner_sharpL, dx, dy,
    sharpL_pseudoInnerSL, h00, h01, h10, h11]
  norm_num

/-- The twisted pairing `tr (h♯ ∘ h♯)` of the area form is `-2 < 0` in the Euclidean plane. -/
theorem trace_sharpL_comp_sharpL_area :
    LinearMap.trace ℝ 𝔼 (((sharpL 𝔼).comp area).comp ((sharpL 𝔼).comp area)).toLinearMap = -2 := by
  rw [← metricInner_eq_trace_sharpL_of_transpose area (k := -area) fun a b ↦ by
      simp only [area, neg_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_eq_mul]
      ring,
    metricInner_neg_right, ← metricNormSq, metricNormSq_area]

end Euclidean

end MetricInnerWitness
