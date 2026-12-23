/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Basic
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Rescale
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Map

/-!
# The metric volume and the Hodge star of two metrics on one space

If `g(v, w) = g₀(R v, w)` and `g(S v, w) = g₀(v, w)`, that is `R = ♯₀ ∘ ♭_g` and `S = R⁻¹`, then
`vol_g = √|det R| vol_{g₀}` and `⋆_g β = √|det R| ⋆_{g₀}(β ∘ S)` for one orientation
(`volumeForm_eq_sqrt_abs_det_smul`, `hodgeStar_eq_sqrt_abs_det_smul_comp`). The sign of `det R`
is that of `(-1)^(s - s₀)` and does not enter. The rescaled metric `c g` is the case `R = c`,
`S = c⁻¹` (`volumeForm_rescale`, `hodgeStar_rescale`), and in dimension `2 k` the star of
`k`-forms is conformally invariant (`hodgeStar_rescale_middle`), for every `c ≠ 0` when `k` is
even. For `g = c g₀` the pairing of `n`-forms is `⟪α, β⟫_g = c⁻ⁿ ⟪α, β⟫_{g₀}`
(`metricPairing_eq_inv_pow_smul`, `metricPairing_rescale`). The space is a finite-dimensional real
topological vector space and the values any real
topological vector space.

## References

* N. Bourbaki, *Algèbre*, Chapitre III, §11, no. 11, Proposition 13 (the star of a transformed
  form, up to the determinant).
-/

@[expose] public section

noncomputable section

open Module exteriorPower

/-! ### Two metrics on one space -/

section TwoMetrics

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {k l : ℕ}

namespace PseudoInnerProductSpace

/-- **The volume of `g` against `g₀`**: if `g(v, w) = g₀(R v, w)`, then `vol_g = √|det R| vol_{g₀}`
for one orientation, in every pair of signatures. -/
theorem volumeForm_eq_sqrt_abs_det_smul (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {R : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w)) :
    (letI := g; volumeForm o) = √|R.det| • (letI := g₀; volumeForm o) := by
  have : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨Module.finBasis ℝ E⟩
  have hB : (letI := g; (metricForm : LinearMap.BilinForm ℝ E)) =
      (letI := g₀; (metricForm : LinearMap.BilinForm ℝ E)).compl₁₂ (R : E →ₗ[ℝ] E)
        LinearMap.id :=
    LinearMap.ext₂ fun v w ↦ hR v w
  have hd (b : Basis (Fin (finrank ℝ E)) ℝ E) :
      (letI := g; Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) b =
        √|R.det| * (letI := g₀;
          Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) b := by
    rw [Module.Density.ofBilin_apply, Module.Density.ofBilin_apply,
      ← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
    have hM (B : LinearMap.BilinForm ℝ E) :
        (Matrix.of fun i j ↦ B (b i) (b j)) = LinearMap.toMatrix₂ b b B := by
      ext i j
      rw [LinearMap.toMatrix₂_apply, Matrix.of_apply]
    rw [hM, hM, hB, LinearMap.toMatrix₂_compl₁₂ b b b b, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.toMatrix_id, Matrix.det_one,
      mul_one]
  have hD : (letI := g; Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) =
      √|R.det| •
        (letI := g₀; Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) := by
    refine Module.Density.ext fun b ↦ ?_
    rw [Module.Density.apply_eq_abs_det_smul _ (Module.finBasis ℝ E) b,
      Module.Density.smul_apply,
      Module.Density.apply_eq_abs_det_smul (letI := g₀; Module.Density.ofBilin _)
        (Module.finBasis ℝ E) b, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((Module.Density.orientationEquiv (W := ℝ) o).injective ?_)
  rw [ContinuousAlternatingMap.toAlternatingMap_smul, map_smul,
    Module.Density.orientationEquiv_apply, Module.Density.orientationEquiv_apply,
    (letI := g; ofOrientation_volumeForm o), (letI := g₀; ofOrientation_volumeForm o), hD]

/-- The linearized volumes of two metrics compare as their volume forms. -/
theorem volumeEquiv_eq_sqrt_abs_det_smul (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {R : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w)) :
    ((letI := g; volumeEquiv o) : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) =
      √|R.det| • ((letI := g₀; volumeEquiv o) : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    LinearEquiv.coe_coe, LinearMap.smul_apply, LinearEquiv.coe_coe,
    (letI := g; volumeEquiv_ιMulti o v), (letI := g₀; volumeEquiv_ιMulti o v),
    volumeForm_eq_sqrt_abs_det_smul g g₀ o hR, ContinuousAlternatingMap.smul_apply]

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

/-- **The star of `g` on multivectors against `g₀`**: if `g(v, w) = g₀(R v, w)` and
`g(S v, w) = g₀(v, w)`, then `★_g x = √|det R| ⋀ᵏ S (★_{g₀} x)`. -/
theorem hodgeStarMultivector_eq_sqrt_abs_det_smul_map (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) {R S : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w))
    (hS : ∀ v w, (letI := g; pseudoInner ℝ (S v) w) = (letI := g₀; pseudoInner ℝ v w))
    (x : ⋀[ℝ]^l E) :
    (letI := g; hodgeStarMultivector E o hkl x) =
      √|R.det| • exteriorPower.map k (S : E →ₗ[ℝ] E)
        (letI := g₀; hodgeStarMultivector E o hkl x) := by
  have hw : wedgePairing (letI := g; volumeEquiv o) hkl =
      √|R.det| • wedgePairing (letI := g₀; volumeEquiv o) hkl := by
    rw [wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E),
      wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E), smul_smul]
    congr 1
    exact LinearMap.congr_fun (volumeEquiv_eq_sqrt_abs_det_smul g g₀ o hR) _
  have hSk (u : ⋀[ℝ]^k E) : (letI := g; metricForm (V := E)).exteriorPower k
      (exteriorPower.map k (S : E →ₗ[ℝ] E) u) =
        (letI := g₀; metricForm (V := E)).exteriorPower k u :=
    LinearMap.ext fun y ↦ by
      simpa only [exteriorPower.map_id, LinearMap.id_apply] using
        LinearMap.BilinForm.exteriorPower_map_apply_map (T := LinearMap.id) (fun v w ↦ hS v w) k u y
  apply ((letI := g; metricForm (V := E)).bijective_exteriorPower k
    (letI := g; bijective_metricForm)).injective
  rw [map_smul, hSk, exteriorPower_hodgeStar_eq_wedgePairing (letI := g₀; metricForm (V := E))
    (letI := g₀; bijective_metricForm), ← LinearMap.smul_apply, ← hw]
  exact exteriorPower_hodgeStar_eq_wedgePairing (letI := g; metricForm (V := E))
    (letI := g; bijective_metricForm) (letI := g; volumeEquiv o) hkl x

/-- **The star of `g` against `g₀`**: if `g(v, w) = g₀(R v, w)` and `g(S v, w) = g₀(v, w)`, that
is `R = ♯₀ ∘ ♭_g` and `S = R⁻¹`, then `⋆_g β = √|det R| ⋆_{g₀}(β ∘ S)` for one orientation, in
every pair of signatures. -/
theorem hodgeStar_eq_sqrt_abs_det_smul_comp (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) {R S : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w))
    (hS : ∀ v w, (letI := g; pseudoInner ℝ (S v) w) = (letI := g₀; pseudoInner ℝ v w)) :
    (letI := g; (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) =
      √|R.det| • ((letI := g₀; hodgeStar o hkl) ∘L compContinuousLinearMapCLM S) := by
  ext β w
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    compContinuousLinearMapCLM_apply, (letI := g; hodgeStar_apply o hkl β w),
    (letI := g₀; hodgeStar_apply o hkl _ w),
    hodgeStarMultivector_eq_sqrt_abs_det_smul_map g g₀ o hkl hR hS, map_smul, smul_comm]
  congr 2
  exact (alternatingMapLinearEquiv_compLinearMap β.toAlternatingMap (S : E →ₗ[ℝ] E) _).symm

omit [IsTopologicalAddGroup E] in
/-- **The pairing of `g` against `g₀`** for proportional metrics: if `g = c g₀`, then
`⟪α, β⟫_g = c⁻ⁿ ⟪α, β⟫_{g₀}` on `n`-forms, for every `c` and values paired by any `B`. -/
theorem metricPairing_eq_inv_pow_smul {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [AddCommGroup H]
    [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    (g g₀ : PseudoInnerProductSpace ℝ E) {c : ℝ}
    (hc : ∀ v w : E, (letI := g; pseudoInner ℝ v w) = c * (letI := g₀; pseudoInner ℝ v w))
    (B : F →L[ℝ] G →L[ℝ] H) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    (letI := g; metricPairing B n α β) = (c ^ n)⁻¹ • (letI := g₀; metricPairing B n α β) := by
  obtain ⟨b, hb⟩ := (letI := g₀; exists_basis_inner_eq_zero (V := E))
  rw [(letI := g; metricPairing_eq_sum_of_isOrthoᵢ B (b := b) (LinearMap.isOrthoᵢ_def.2
      fun i j hij ↦ (metricForm_apply _ _).trans ((hc _ _).trans (by rw [hb i j hij, mul_zero])))
      n α β),
    (letI := g₀; metricPairing_eq_sum_of_isOrthoᵢ B (b := b) (LinearMap.isOrthoᵢ_def.2
      fun i j hij ↦ (metricForm_apply _ _).trans (hb i j hij)) n α β), Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul]
  congr 1
  simp only [hc, mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

end ContinuousAlternatingMap

/-! ### The rescaled metric: the case `R = c`, `S = c⁻¹` -/

namespace PseudoInnerProductSpace

variable [PseudoInnerProductSpace ℝ E]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] in
/-- The rescaled metric, as a bilinear form, is the scaled metric. -/
theorem metricForm_rescale (c : ℝ) [NeZero c] :
    (letI := rescale (V := E) c; (metricForm : LinearMap.BilinForm ℝ E)) = c • metricForm :=
  LinearMap.ext₂ fun _ _ => rfl

/-- **The metric volume of `c g` is `√|c| ^ m` times that of `g`**, for the same orientation and
every `c ≠ 0`. -/
theorem volumeForm_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    (letI := rescale (V := E) c; volumeForm o) = √|c| ^ finrank ℝ E • volumeForm o := by
  have hdet : √|(c • ContinuousLinearMap.id ℝ E).det| = √|c| ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.sqrt_eq_iff_mul_self_eq
        (pow_nonneg (abs_nonneg c) _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
      Real.mul_self_sqrt (abs_nonneg c)]
  rw [volumeForm_eq_sqrt_abs_det_smul (rescale c) inferInstance o (R := c • .id ℝ E)
    fun v w ↦ by simp, hdet]

/-- The linearized volume of `c g` is `√|c| ^ m` times that of `g`. -/
theorem volumeEquiv_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ((letI := rescale (V := E) c; volumeEquiv o) : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) =
      √|c| ^ finrank ℝ E • (volumeEquiv o : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    volumeEquiv_ιMulti, volumeForm_rescale, ContinuousAlternatingMap.smul_apply]

/-- **The Hodge star of `c g` on multivectors** is `√|c| ^ m / c ^ k` times that of `g`, from
`⋀^l E` to `⋀^k E`, for every `c ≠ 0` and the same orientation. -/
theorem hodgeStarMultivector_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {k l : ℕ} (hkl : l + k = finrank ℝ E) (x : ⋀[ℝ]^l E) :
    (letI := rescale (V := E) c; ContinuousAlternatingMap.hodgeStarMultivector E o hkl x) =
      (√|c| ^ finrank ℝ E * (c ^ k)⁻¹) •
        ContinuousAlternatingMap.hodgeStarMultivector E o hkl x := by
  have hdet : √|(c • ContinuousLinearMap.id ℝ E).det| = √|c| ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.sqrt_eq_iff_mul_self_eq
        (pow_nonneg (abs_nonneg c) _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
      Real.mul_self_sqrt (abs_nonneg c)]
  rw [ContinuousAlternatingMap.hodgeStarMultivector_eq_sqrt_abs_det_smul_map (rescale c)
    inferInstance o hkl (R := c • .id ℝ E) (S := c⁻¹ • .id ℝ E)
    (fun v w ↦ by simp)
    (fun v w ↦ by simp [NeZero.ne c]), hdet,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    exteriorPower.map_smul_eq_pow_smul,
    exteriorPower.map_id, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, inv_pow]

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

variable [PseudoInnerProductSpace ℝ E]

/-- **The Hodge star of `c g`** is `√|c| ^ m / c ^ k` times that of `g` on `k`-forms, for every
`c ≠ 0` and the same orientation. -/
theorem hodgeStar_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {k l : ℕ} (hkl : l + k = finrank ℝ E) :
    (letI := rescale (V := E) c;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) =
        (√|c| ^ finrank ℝ E * (c ^ k)⁻¹) • hodgeStar o hkl := by
  have hdet : √|(c • ContinuousLinearMap.id ℝ E).det| = √|c| ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.sqrt_eq_iff_mul_self_eq
        (pow_nonneg (abs_nonneg c) _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
      Real.mul_self_sqrt (abs_nonneg c)]
  rw [hodgeStar_eq_sqrt_abs_det_smul_comp (rescale c) inferInstance o hkl (R := c • .id ℝ E)
    (S := c⁻¹ • .id ℝ E) (fun v w ↦ by simp)
    (fun v w ↦ by simp [NeZero.ne c]), hdet, mul_smul]
  congr 1
  refine ContinuousLinearMap.ext fun β ↦ ?_
  rw [ContinuousLinearMap.comp_apply, compContinuousLinearMapCLM_apply,
    _root_.smul_apply, ← map_smul, ← inv_pow]
  congr 1
  ext v
  rw [compContinuousLinearMap_apply, smul_apply]
  exact (β.map_smul_univ (fun _ ↦ c⁻¹) v).trans (by simp)

/-- **Conformal invariance of the star in the middle degree**: `⋆_{c g} = ⋆_g` on `k`-forms in
dimension `2 k`, for `c > 0`, or for every `c ≠ 0` when `k` is even: the factor
`√|c| ^ (2 k) / c ^ k = |c| ^ k / c ^ k` of `hodgeStar_rescale` is then `1`; for `c < 0` and `k`
odd it is `-1`. -/
theorem hodgeStar_rescale_middle (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {k : ℕ} (hkk : k + k = finrank ℝ E) (hc : 0 < c ∨ Even k) :
    (letI := rescale (V := E) c;
      (hodgeStar o hkk : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F)) = hodgeStar o hkk := by
  have hck : |c| ^ k = c ^ k := by
    rcases hc with hc | hc
    · rw [abs_of_pos hc]
    · exact hc.pow_abs c
  have hs : √|c| ^ finrank ℝ E * (c ^ k)⁻¹ = 1 := by
    rw [← hkk, ← two_mul, pow_mul, Real.sq_sqrt (abs_nonneg c), hck,
      mul_inv_cancel₀ (pow_ne_zero k (NeZero.ne c))]
  rw [hodgeStar_rescale, hs, one_smul]

/-- **Conformal invariance of the star on two-forms in dimension four**, for every `c ≠ 0`. -/
theorem hodgeStar_rescale_two (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : 2 + 2 = finrank ℝ E) :
    (letI := rescale (V := E) c;
      (hodgeStar o hkl : (E [⋀^Fin 2]→L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] F)) = hodgeStar o hkl :=
  hodgeStar_rescale_middle c o hkl (Or.inr even_two)

omit [IsTopologicalAddGroup E] in
/-- **The pairing of `c g`** is `c⁻ⁿ` times that of `g` on `n`-forms, for every `c ≠ 0`. -/
theorem metricPairing_rescale {G H : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] (c : ℝ) [NeZero c]
    (B : F →L[ℝ] G →L[ℝ] H) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    (letI := rescale (V := E) c; metricPairing B n α β) = (c ^ n)⁻¹ • metricPairing B n α β :=
  metricPairing_eq_inv_pow_smul (rescale c) inferInstance (fun _ _ ↦ rfl) B n α β

end ContinuousAlternatingMap

end TwoMetrics
