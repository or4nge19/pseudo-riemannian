/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import PseudoRiemannian.ToMathlib.Analysis.Distribution.SchwartzSpace.Codifferential

/-!
# The sign, the weights and the normalization of the codifferential are forced

Four countermodels on the line and on the Minkowski plane.

* **Normalization.** The frame formula `δω = -∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ} ω`, `εᵢ = ⟪bᵢ, bᵢ⟫`, of
  `codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one` needs `|εᵢ| = 1`: on the line the orthogonal
  frame `b₀ = 2` gives `-16` for the one-form `x dx`, whose codifferential is `-1`
  (`codifferential_ne_sum_of_not_normalized`). The orthogonal formula with weights `εᵢ⁻¹` is the
  general one (`codifferential_eq_sum_of_isOrthoᵢ`).
* **Weights.** On the Minkowski plane `ℝ^{1,1}` the Euclidean frame formula, weights `1`, is not
  the codifferential: for `x¹ dx¹` it gives `-1` and `δ` gives `1`
  (`codifferential_minkowski_ne_euclidean`).
* **Sign.** With `+` in front, `δ` is not the formal adjoint of `d`: for a bump function `α` on the
  line, `∫ ⟪dα, dα⟫ > 0`, while adjointness with the opposite sign would force it to vanish
  (`not_integral_metricPairing_extDeriv_eq_neg_codifferential`).
* **The index in `δ = ±⋆d⋆`.** The sign `(-1)^(m(n+2)+1+s)` of
  `codifferential_eq_hodgeStar_extDeriv_hodgeStar` needs the index `s`: on `ℝ^{1,1}` the Riemannian
  sign `(-1)^(m(n+2)+1)` fails on `x¹ dx¹`, for every orientation
  (`codifferential_ne_hodgeStar_extDeriv_hodgeStar_of_riemannianSign`).
-/

@[expose] public section

open MeasureTheory Module PseudoInnerProductSpace ContinuousAlternatingMap SchwartzMap

noncomputable section

namespace Counterexample.Codifferential

/-- The covector `dx` on the line, as a one-form. -/
def dx : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

/-- The one-form `x dx` on the line. -/
def lineForm (x : ℝ) : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  x • dx

theorem fderiv_lineForm (x v : ℝ) : fderiv ℝ lineForm x v = v • dx := by
  have h : HasFDerivAt lineForm ((ContinuousLinearMap.id ℝ ℝ).smulRight dx) x :=
    (hasFDerivAt_id x).smul_const dx
  rw [h.fderiv]
  rfl

theorem curryLeft_fderiv_lineForm_apply (x u v : ℝ) (w : Fin 0 → ℝ) :
    (fderiv ℝ lineForm x u).curryLeft v w = u * v := by
  rw [fderiv_lineForm]
  simp [dx]

/-- The orthogonal frame `b₀ = 2` of the line. -/
def frame : Basis (Fin 1) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).unitsSMul fun _ ↦ Units.mk0 2 two_ne_zero

theorem frame_apply (i : Fin 1) : frame i = 2 := by
  simp [frame, Basis.unitsSMul_apply]

/-- **The normalization `|εᵢ| = 1` is forced.** The frame `b₀ = 2` is orthogonal with
`⟪b₀, b₀⟫ = 4`, and `-∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ}` of `x dx` is `-16`, not `δ(x dx) = -1`. -/
theorem codifferential_ne_sum_of_not_normalized :
    metricForm.IsOrthoᵢ frame ∧ |pseudoInner ℝ (frame 0) (frame 0)| ≠ 1 ∧
      codifferential lineForm 0 ≠ -∑ i, pseudoInner ℝ (frame i) (frame i) •
        (fderiv ℝ lineForm 0 (frame i)).curryLeft (frame i) := by
  have h4 : pseudoInner ℝ (2 : ℝ) 2 = 4 := by
    rw [pseudoInner_eq_inner, RCLike.inner_apply, conj_trivial]
    norm_num
  refine ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    by rw [frame_apply, h4]; norm_num, fun h ↦ ?_⟩
  have hL : codifferential lineForm 0 0 = -1 := by
    rw [codifferential_eq_sum_orthonormalBasis (OrthonormalBasis.singleton (Fin 1) ℝ),
      Fintype.sum_unique, OrthonormalBasis.singleton_apply, ContinuousAlternatingMap.neg_apply,
      curryLeft_fderiv_lineForm_apply, one_mul]
  have hR : (-∑ i, pseudoInner ℝ (frame i) (frame i) •
      (fderiv ℝ lineForm 0 (frame i)).curryLeft (frame i)) 0 = -16 := by
    rw [Fintype.sum_unique, frame_apply, h4, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, curryLeft_fderiv_lineForm_apply, smul_eq_mul]
    norm_num
  have hδ := DFunLike.congr_fun h 0
  rw [hL, hR] at hδ
  norm_num at hδ

section Minkowski

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal

/-- The spatial coordinate covector `dx¹` of the Minkowski plane `ℝ^{1,1}`. -/
def dx₁ : (Fin 1 ⊕ Fin 1 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ _ ℝ (0 : Fin 1) (ContinuousLinearMap.proj (Sum.inr 0))

/-- The one-form `x¹ dx¹` on the Minkowski plane. -/
def planeForm (x : Fin 1 ⊕ Fin 1 → ℝ) : (Fin 1 ⊕ Fin 1 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  x (Sum.inr 0) • dx₁

theorem fderiv_planeForm (x v : Fin 1 ⊕ Fin 1 → ℝ) :
    fderiv ℝ planeForm x v = v (Sum.inr 0) • dx₁ := by
  have h : HasFDerivAt planeForm
      ((ContinuousLinearMap.proj (Sum.inr 0) : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] ℝ).smulRight dx₁) x :=
    (hasFDerivAt_apply (Sum.inr 0) x).smul_const dx₁
  rw [h.fderiv]
  rfl

/-- **The signs `εᵢ` are forced.** On `ℝ^{1,1}` the Euclidean frame formula `-∑_μ ι_{e_μ} ∂_μ ω`,
the weights of lgt's Euclidean codifferential, gives `-1` on `x¹ dx¹`, whose codifferential is
`1`. -/
theorem codifferential_minkowski_ne_euclidean :
    codifferential planeForm 0 ≠ -∑ μ, (fderiv ℝ planeForm 0 (Pi.single μ 1)).curryLeft
      (Pi.single μ 1) := by
  intro h
  have hδ := congrArg (fun η : (Fin 1 ⊕ Fin 1 → ℝ) [⋀^Fin 0]→L[ℝ] ℝ ↦ η 0) h
  rw [codifferential_minkowski] at hδ
  simp [fderiv_planeForm, Fintype.sum_sum_type, dx₁] at hδ
  norm_num at hδ

theorem finrank_plane : finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ) = 2 := by
  simp

/-- **The index in the sign of `δ = ±⋆d⋆` is forced.** On the Minkowski plane `ℝ^{1,1}`, of index
`1`, the Riemannian sign `(-1)^(m(n+2)+1)` fails on `x¹ dx¹` for every orientation: with it,
`δ = -⋆d⋆` and `δ = ⋆d⋆` would force `δ(x¹ dx¹) = 0`, while it is `1`. -/
theorem codifferential_ne_hodgeStar_extDeriv_hodgeStar_of_riemannianSign
    (o : Orientation ℝ (Fin 1 ⊕ Fin 1 → ℝ) (Fin (finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ)))) :
    codifferential planeForm 0 ≠ (-1 : ℝ) ^ (finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ) * (0 + 2) + 1) •
      hodgeStar o (l := 0) (by rw [finrank_plane])
        (extDeriv (fun y ↦ hodgeStar o (l := 1) (by rw [finrank_plane]) (planeForm y)) 0) := by
  intro h
  have hδ := codifferential_eq_hodgeStar_extDeriv_hodgeStar o (p := 1)
    (by rw [finrank_plane]) planeForm 0
  have hc₁ : (-1 : ℝ) ^ (finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ) * (0 + 2) + 1) = -1 := by
    rw [finrank_plane]
    norm_num
  have hc₂ : (-1 : ℝ) ^ (finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ) * (0 + 2) + 1 +
      index (Fin 1 ⊕ Fin 1 → ℝ)) = 1 := by
    rw [finrank_plane, index_ofIndefiniteDiagonal]
    norm_num
  rw [hc₁] at h
  replace h := h.trans (neg_one_smul ℝ _)
  rw [hc₂, one_smul] at hδ
  have h2 : (2 : ℝ) • codifferential planeForm 0 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    rw [hδ, neg_add_cancel]
  have hval := congrArg (fun η : (Fin 1 ⊕ Fin 1 → ℝ) [⋀^Fin 0]→L[ℝ] ℝ ↦ η 0)
    ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  rw [codifferential_minkowski] at hval
  simp [fderiv_planeForm, dx₁] at hval

end Minkowski

/-! ### The sign -/

/-- A bump function on the line, equal to `1` on `[-1, 1]` and supported in `[-2, 2]`. -/
def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump function as a Schwartz `0`-form. -/
def bumpForm : 𝓢(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ) :=
  HasCompactSupport.toSchwartzMap (f := fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (bump x))
    (bump.hasCompactSupport.comp_left (g := constOfIsEmpty ℝ ℝ (Fin 0)) (by ext; simp))
    ((constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).toContinuousLinearEquiv.contDiff.comp bump.contDiff)

theorem dualBasis_singleton (i : Fin 1) :
    metricForm.dualBasis toBilinForm_nondegenerate (Basis.singleton (Fin 1) ℝ) i = 1 := by
  rw [dualBasis_of_inner_eq_zero _ fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    Basis.singleton_apply, pseudoInner_eq_inner]
  norm_num

/-- On the line, `⟪dα, dα⟫ = α'²` for a `0`-form `α`. -/
theorem metricPairing_extDeriv_bumpForm (x : ℝ) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1 (extDeriv (⇑bumpForm) x)
      (extDeriv (⇑bumpForm) x) = fderiv ℝ bump x 1 * fderiv ℝ bump x 1 := by
  have hd : extDeriv (⇑bumpForm) x = ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (fderiv ℝ bump x) :=
    extDeriv_constOfIsEmpty (𝕜 := ℝ) (fun x ↦ bump x) x
  rw [hd, metricPairing_succ_eq_sum _ (Basis.singleton (Fin 1) ℝ)]
  simp [dualBasis_singleton]

/-- **The sign is forced.** With `+` in front of the frame sum, i.e. `-δ`, the codifferential is not
the formal adjoint of `d`. -/
theorem not_integral_metricPairing_extDeriv_eq_neg_codifferential :
    ¬ ∀ (α : 𝓢(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ)) (β : 𝓢(ℝ, ℝ [⋀^Fin 1]→L[ℝ] ℝ)),
      ∫ x, metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1 (extDeriv (⇑α) x) (β x) =
        ∫ x, metricPairing (ContinuousLinearMap.mul ℝ ℝ) 0 (α x) (-codifferential (⇑β) x) := by
  intro h
  set β := extDerivCLM ℝ bumpForm
  have hβ : ⇑β = extDeriv ⇑bumpForm := funext (extDerivCLM_apply bumpForm)
  have h₁ := integral_metricPairing_extDeriv_eq (μ := volume) (ContinuousLinearMap.mul ℝ ℝ)
    bumpForm β
  have h₂ := h bumpForm β
  simp only [map_neg, integral_neg] at h₂
  have hzero : ∫ x, metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1 (extDeriv (⇑bumpForm) x)
      (β x) = 0 := by linarith
  simp only [hβ, metricPairing_extDeriv_bumpForm] at hzero
  have hc : ContinuousOn bump (Set.Icc 0 3) := (bump.contDiff (n := 1)).continuous.continuousOn
  have hdiff : DifferentiableOn ℝ bump (Set.Ioo 0 3) :=
    (bump.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableOn
  obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope bump (by norm_num : (0 : ℝ) < 3) hc hdiff
  have h0 : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  have h3 : bump 3 = 0 := bump.zero_of_le_dist (by norm_num [bump])
  rw [h0, h3] at hcd
  have hcont : Continuous fun x ↦ fderiv ℝ bump x 1 * fderiv ℝ bump x 1 := by
    have h := (bump.contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact (h.clm_apply continuous_const).mul (h.clm_apply continuous_const)
  have hpos := hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) (x := c)
    ((bump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) 1).mul_right)
    (fun x ↦ mul_self_nonneg _) (by
      rw [fderiv_apply_one_eq_deriv, hcd]
      norm_num)
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

end Counterexample.Codifferential
