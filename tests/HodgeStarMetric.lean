/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar
import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Orientation

/-!
# The metric volume and the Hodge star under a change of metric and under maps

Two diagonal metrics `∑ᵢ wᵢ dxᵢ²` and `∑ᵢ w₀ᵢ dxᵢ²` on the plane differ by `R = diag (w / w₀)`
and `S = diag (w₀ / w)`. For `-a dt² + b dx²` against `-dt² + dx²` this gives `vol = √(a b) vol₀`
and `⋆dt = √(a b) ⋆₀(a⁻¹ dt)`; for the Euclidean plane against the Minkowski plane `det R = -1`,
and the absolute value absorbs the sign: `vol = vol₀` and `⋆dt = -⋆₀ dt`. Naturality needs an
isometry: on the line, `2 • id` does not carry the volume form to itself.
-/

open Module Matrix PseudoInnerProductSpace ContinuousAlternatingMap

noncomputable section

namespace HodgeStarMetricTest

theorem isSymm_diag (w : Fin 2 → ℝ) : (toBilin' (diagonal w)).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by
    rw [toBilin'_apply', toBilin'_apply', dotProduct_mulVec, ← vecMul_transpose,
      diagonal_transpose, dotProduct_comm]

/-- The diagonal metric `∑ᵢ wᵢ dxᵢ²` on the plane, for nonzero weights. -/
abbrev diag (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) : PseudoInnerProductSpace ℝ (Fin 2 → ℝ) :=
  ofBilinForm (toBilin' (diagonal w)) ⟨LinearMap.BilinForm.isSymm_def.mp (isSymm_diag w)⟩
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hw i)).1

theorem pseudoInner_diag (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (v u : Fin 2 → ℝ) :
    (letI := diag w hw; pseudoInner ℝ v u) = w 0 * v 0 * u 0 + w 1 * v 1 * u 1 :=
  (toBilin'_apply' (diagonal w) v u).trans (by
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    ring)

/-- The diagonal operator `diag r`. -/
abbrev dop (r : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap (toLin' (diagonal r))

theorem dop_apply (r v : Fin 2 → ℝ) (i : Fin 2) : dop r v i = r i * v i := by
  simp [mulVec_diagonal]

/-- **Two diagonal metrics**: `⋆_w = √|det R| ⋆_{w₀} ∘ S^*` with `R = diag (w / w₀)`,
`S = diag (w₀ / w)`. -/
theorem hodgeStar_diag (w w₀ : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (hw₀ : ∀ i, w₀ i ≠ 0)
    (o : Orientation ℝ (Fin 2 → ℝ) (Fin (finrank ℝ (Fin 2 → ℝ)))) {k l : ℕ}
    (hkl : l + k = finrank ℝ (Fin 2 → ℝ)) :
    (letI := diag w hw; (hodgeStar o hkl : ((Fin 2 → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      √|(dop (w / w₀)).det| • ((letI := diag w₀ hw₀; hodgeStar o hkl) ∘L
        compContinuousLinearMapCLM (dop (w₀ / w))) :=
  hodgeStar_eq_sqrt_abs_det_smul_comp _ _ o hkl
    (fun v u ↦ by simp only [pseudoInner_diag, dop_apply, Pi.div_apply]; field_simp [hw₀])
    (fun v u ↦ by simp only [pseudoInner_diag, dop_apply, Pi.div_apply]; field_simp [hw])

theorem det_dop (r : Fin 2 → ℝ) : (dop r).det = r 0 * r 1 := by
  simp [ContinuousLinearMap.det, LinearMap.det_toLin', Fin.prod_univ_two]

/-- The covector `dt` of the plane. -/
abbrev dt : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.proj 0)

theorem dt_comp_dop (r : Fin 2 → ℝ) : dt.compContinuousLinearMap (dop r) = r 0 • dt := by
  ext v
  simp [mulVec_diagonal]

section Plane

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  (o : Orientation ℝ (Fin 2 → ℝ) (Fin (finrank ℝ (Fin 2 → ℝ))))

/-- The weights of `-a dt² + b dx²`. -/
abbrev wab (a b : ℝ) : Fin 2 → ℝ := ![-a, b]

include ha hb in
theorem wab_ne_zero : ∀ i, wab a b i ≠ 0 := by
  intro i
  fin_cases i <;> simp [ha.ne', hb.ne']

include ha hb in
/-- **Signature `(1, 1)`, degree `1`**: for `-a dt² + b dx²` against `-dt² + dx²`,
`⋆dt = √(a b) ⋆₀(a⁻¹ dt)`. -/
theorem hodgeStar_dt_wab (hkl : 1 + 1 = finrank ℝ (Fin 2 → ℝ)) :
    (letI := diag (wab a b) (wab_ne_zero ha hb); hodgeStar o hkl dt) =
      √(a * b) • (letI := diag (wab 1 1) (wab_ne_zero one_pos one_pos); hodgeStar o hkl)
        (a⁻¹ • dt) := by
  rw [hodgeStar_diag _ _ _ (wab_ne_zero one_pos one_pos) o hkl, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, compContinuousLinearMapCLM_apply, dt_comp_dop, det_dop]
  simp [abs_of_pos (mul_pos ha hb)]

include ha hb in
/-- **Signature `(1, 1)`**: `vol = √(a b) vol₀` for `-a dt² + b dx²` against `-dt² + dx²`. -/
theorem volumeForm_wab :
    (letI := diag (wab a b) (wab_ne_zero ha hb); volumeForm o) =
      √(a * b) • (letI := diag (wab 1 1) (wab_ne_zero one_pos one_pos); volumeForm o) := by
  rw [volumeForm_eq_sqrt_abs_det_smul (diag (wab a b) (wab_ne_zero ha hb))
    (diag (wab 1 1) (wab_ne_zero one_pos one_pos)) o (R := dop (wab a b / wab 1 1))
    fun v u ↦ by simp only [pseudoInner_diag, dop_apply, Pi.div_apply]; field_simp, det_dop]
  simp [abs_of_pos (mul_pos ha hb)]

end Plane

/-- **`det R < 0`**: the Euclidean plane `dt² + dx²` against the Minkowski plane `-dt² + dx²`,
`R = diag (-1, 1)`. The volume forms agree and `⋆dt = -⋆₀ dt`. -/
theorem euclidean_minkowski (o : Orientation ℝ (Fin 2 → ℝ) (Fin (finrank ℝ (Fin 2 → ℝ))))
    (hkl : 1 + 1 = finrank ℝ (Fin 2 → ℝ)) :
    (dop (![1, 1] / wab 1 1)).det < 0 ∧
      (letI := diag ![1, 1] (by simp [Fin.forall_fin_two]); volumeForm o) =
        (letI := diag (wab 1 1) (wab_ne_zero one_pos one_pos); volumeForm o) ∧
      (letI := diag ![1, 1] (by simp [Fin.forall_fin_two]); hodgeStar o hkl dt) =
        -(letI := diag (wab 1 1) (wab_ne_zero one_pos one_pos); hodgeStar o hkl dt) := by
  refine ⟨by rw [det_dop]; simp, ?_, ?_⟩
  · rw [volumeForm_eq_sqrt_abs_det_smul (diag ![1, 1] (by simp [Fin.forall_fin_two]))
      (diag (wab 1 1) (wab_ne_zero one_pos one_pos)) o (R := dop (![1, 1] / wab 1 1))
      fun v u ↦ by simp only [pseudoInner_diag, dop_apply, Pi.div_apply]; simp, det_dop]
    simp
  · rw [hodgeStar_diag _ _ _ (wab_ne_zero one_pos one_pos) o hkl, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, compContinuousLinearMapCLM_apply, dt_comp_dop, det_dop]
    simp
    module

/-- **Naturality needs an isometry.** On the line, `e = 2 • id` is no isometry, and the volume of
the transported orientation is not the volume read through `e⁻¹`: on a pseudo-orthonormal basis
the two sides have absolute values `1` and `1 / 2`. -/
theorem not_volumeForm_map_two_smul (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    letI e := (LinearEquiv.smulOfNeZero ℝ ℝ 2 two_ne_zero).toContinuousLinearEquiv
    ¬ ∀ x, volumeForm (Orientation.reindex ℝ ℝ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) x =
      volumeForm o (e.symm ∘ x ∘ finCongr e.toLinearEquiv.finrank_eq) := by
  intro h
  obtain ⟨b, hb, hbn⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := ℝ)
  have h1 := congrArg abs (h b)
  have hx : (fun i ↦ (2 : ℝ)⁻¹ • b i) = (LinearEquiv.smulOfNeZero ℝ ℝ 2
      two_ne_zero).toContinuousLinearEquiv.symm ∘ b ∘ finCongr rfl :=
    funext fun i ↦ by simp [Units.smul_def]
  rw [abs_volumeForm_apply_of_isOrthoᵢ _ hb hbn, ← hx, ContinuousAlternatingMap.map_smul_univ,
    Finset.prod_const, smul_eq_mul, abs_mul, abs_volumeForm_apply_of_isOrthoᵢ _ hb hbn,
    Finset.card_univ, Fintype.card_fin, Module.finrank_self] at h1
  norm_num at h1

/-! ### The transport of orientations along `id` and along a composite -/

section Functoriality

variable {E₁ E₂ E₃ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [PseudoInnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [PseudoInnerProductSpace ℝ E₂] [NormedAddCommGroup E₃]
  [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] [PseudoInnerProductSpace ℝ E₃]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

/-- Along `refl` the transported orientation is `o`, so `hodgeStar_map` at `refl` is an
identity. -/
example (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) :
    Orientation.reindex ℝ E₁ (finCongr (ContinuousLinearEquiv.refl ℝ E₁).toLinearEquiv.finrank_eq)
      (Orientation.map _ (ContinuousLinearEquiv.refl ℝ E₁).toLinearEquiv o) = o :=
  Orientation.reindex_finCongr_map_refl o

/-- **`hodgeStar_map` composes**: along `e₁.trans e₂` the star is `hodgeStar_map e₂` after
`hodgeStar_map e₁`, through `Orientation.reindex_finCongr_map_trans`. -/
example (e₁ : E₁ ≃L[ℝ] E₂) (e₂ : E₂ ≃L[ℝ] E₃)
    (he₁ : ∀ v w, pseudoInner ℝ (e₁ v) (e₁ w) = pseudoInner ℝ v w)
    (he₂ : ∀ v w, pseudoInner ℝ (e₂ v) (e₂ w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁)
    (β : E₃ [⋀^Fin k]→L[ℝ] F) :
    hodgeStar (Orientation.reindex ℝ E₃ (finCongr (e₁.trans e₂).toLinearEquiv.finrank_eq)
        (Orientation.map _ (e₁.trans e₂).toLinearEquiv o))
        (hkl.trans (e₁.trans e₂).toLinearEquiv.finrank_eq) β =
      ((hodgeStar o hkl ((β.compContinuousLinearMap (e₂ : E₂ →L[ℝ] E₃)).compContinuousLinearMap
        (e₁ : E₁ →L[ℝ] E₂))).compContinuousLinearMap
          (e₁.symm : E₂ →L[ℝ] E₁)).compContinuousLinearMap (e₂.symm : E₃ →L[ℝ] E₂) := by
  rw [ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.reindex_finCongr_map_trans,
    hodgeStar_map e₂ he₂ _ (hkl.trans e₁.toLinearEquiv.finrank_eq), hodgeStar_map e₁ he₁]

end Functoriality

/-! ### Guards: released names and statements -/

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
  volumeForm o

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) [NeZero c]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {k l : ℕ} (hkl : l + k = finrank ℝ E) :
    (letI := rescale (V := E) c; volumeForm o) = √|c| ^ finrank ℝ E • volumeForm o ∧
    (letI := rescale (V := E) c;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) =
        (√|c| ^ finrank ℝ E * (c ^ k)⁻¹) • hodgeStar o hkl :=
  ⟨volumeForm_rescale c o, hodgeStar_rescale c o hkl⟩

example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (c : R) (n : ℕ) :
    (c • B).exteriorPower n = c ^ n • B.exteriorPower n :=
  LinearMap.BilinForm.exteriorPower_smul B c n

end HodgeStarMetricTest
