/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Basic
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Map

/-!
# Naturality of the metric volume and of the Hodge star

A linear isometric equivalence `e : E₁ ≃L[ℝ] E₂`, `⟪e v, e w⟫ = ⟪v, w⟫`, carries the volume and
the star of `o` to those of the transported orientation (`volumeForm_map`,
`hodgeStarMultivector_map`, `hodgeStar_map`, in the shape of Mathlib's
`Orientation.volumeForm_map`); reversing the orientation reverses the star (`hodgeStar_map_of_eq_neg`). The transported
orientation is functorial (`Orientation.reindex_finCongr_map_refl`,
`Orientation.reindex_finCongr_map_trans`), so the statements compose along `refl` and `trans`.
The spaces are finite-dimensional real topological vector spaces and the values any real
topological vector space.

## Main statements

* `PseudoInnerProductSpace.volumeForm_map`, `ContinuousAlternatingMap.hodgeStarMultivector_map`,
  `ContinuousAlternatingMap.hodgeStar_map`: naturality under linear isometric equivalences.
* `ContinuousAlternatingMap.hodgeStar_map_of_eq_neg`: an isometry reversing the orientations
  reverses the star.

## References

* N. Bourbaki, *Algèbre*, Chapitre III, §11, no. 11, Proposition 13 and formulas (79)–(80)
  (naturality up to the determinant).
-/

@[expose] public section

noncomputable section

open Module exteriorPower

/-! ### Naturality under linear isometric equivalences -/

section Naturality

variable {E₁ E₂ F : Type*} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] [FiniteDimensional ℝ E₁]
  [PseudoInnerProductSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
  [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂] [FiniteDimensional ℝ E₂]
  [PseudoInnerProductSpace ℝ E₂] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {k l : ℕ}

namespace PseudoInnerProductSpace

/-- **Naturality of the metric volume form**: under a linear isometric equivalence `e`, the volume
of the transported orientation is the volume of `o` read through `e⁻¹` (after Mathlib's
`Orientation.volumeForm_map`). -/
theorem volumeForm_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (x : Fin (finrank ℝ E₂) → E₂) :
    volumeForm (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) x =
      volumeForm o (e.symm ∘ x ∘ finCongr e.toLinearEquiv.finrank_eq) := by
  obtain ⟨b, hb, hbn⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E₁)
  set h := e.toLinearEquiv.finrank_eq
  set b' := (b.map e.toLinearEquiv).reindex (finCongr h)
  have hb'i (i) : b' i = e (b (Fin.cast h.symm i)) := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    rfl
  have hb' : (metricForm (V := E₂)).IsOrthoᵢ b' := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [hb'i, hb'i, metricForm_apply, he, ← metricForm_apply]
    exact LinearMap.isOrthoᵢ_def.1 hb _ _ fun hc ↦ hij (Fin.cast_injective _ hc)
  have hbn' (i) : |pseudoInner ℝ (b' i) (b' i)| = 1 := by rw [hb'i, he]; exact hbn _
  have hor (o' : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (ho : o' = b.orientation) :
      Orientation.reindex ℝ E₂ (finCongr h) (Orientation.map _ e.toLinearEquiv o') =
        b'.orientation := by
    rw [ho, Module.Basis.orientation_reindex, Module.Basis.orientation_map]
  set g : E₁ [⋀^Fin (finrank ℝ E₁)]→ₗ[ℝ] ℝ := ((volumeForm (Orientation.reindex ℝ E₂ (finCongr h)
    (Orientation.map _ e.toLinearEquiv o))).toAlternatingMap.compLinearMap
      (e : E₁ →ₗ[ℝ] E₂)).domDomCongr (finCongr h.symm)
  have hg (v) : g v = volumeForm (Orientation.reindex ℝ E₂ (finCongr h)
      (Orientation.map _ e.toLinearEquiv o)) (e ∘ v ∘ Fin.cast h.symm) := rfl
  have hgb : g b = (volumeForm o).toAlternatingMap b := by
    rw [hg, ContinuousAlternatingMap.coe_toAlternatingMap,
      (funext fun i ↦ (hb'i i).symm : ⇑e ∘ ⇑b ∘ Fin.cast h.symm = ⇑b')]
    rcases o.eq_or_eq_neg b.orientation (by simp) with ho | ho
    · rw [hor o ho, volumeForm_apply_of_isOrthoᵢ _ hb' hbn' rfl,
        volumeForm_apply_of_isOrthoᵢ o hb hbn ho.symm]
    · rw [ho, Orientation.map_neg, Orientation.reindex_neg, hor _ rfl, volumeForm_neg,
        ContinuousAlternatingMap.neg_apply, volumeForm_apply_of_isOrthoᵢ _ hb' hbn' rfl,
        volumeForm_neg, ContinuousAlternatingMap.neg_apply,
        volumeForm_apply_of_isOrthoᵢ _ hb hbn rfl]
  have hfg : g = (volumeForm o).toAlternatingMap := by
    rw [AlternatingMap.eq_smul_basis_det b g, AlternatingMap.eq_smul_basis_det b
      (volumeForm o).toAlternatingMap, hgb]
  rw [← ContinuousAlternatingMap.coe_toAlternatingMap (volumeForm o), ← hfg, hg]
  exact congrArg _ (funext fun i ↦ by simp)

/-- **Naturality of the wedge pairing of the metric volume** under a linear isometric
equivalence `e`. -/
theorem wedgePairing_volumeEquiv_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁) (x : ⋀[ℝ]^l E₁)
    (y : ⋀[ℝ]^k E₁) :
    wedgePairing (volumeEquiv (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o))) (hkl.trans e.toLinearEquiv.finrank_eq)
        (exteriorPower.map l (e : E₁ →ₗ[ℝ] E₂) x) (exteriorPower.map k (e : E₁ →ₗ[ℝ] E₂) y) =
      wedgePairing (volumeEquiv o) hkl x y := by
  set h := e.toLinearEquiv.finrank_eq
  have hL : ((hkl.trans h) ▸ (volumeEquiv (Orientation.reindex ℝ E₂ (finCongr h)
      (Orientation.map _ e.toLinearEquiv o)) : ⋀[ℝ]^(finrank ℝ E₂) E₂ →ₗ[ℝ] ℝ)) ∘ₗ
        exteriorPower.map (l + k) (e : E₁ →ₗ[ℝ] E₂) =
      hkl ▸ (volumeEquiv o : ⋀[ℝ]^(finrank ℝ E₁) E₁ →ₗ[ℝ] ℝ) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      apply_eqRec_of_coe_eq (hkl.trans h) _ (coe_ιMulti_cast (hkl.trans h) _),
      apply_eqRec_of_coe_eq hkl _ (coe_ιMulti_cast hkl _)]
    simp only [LinearEquiv.coe_coe, volumeEquiv_ιMulti]
    rw [volumeForm_map e he o]
    exact congrArg _ (funext fun i ↦ by simp [Fin.cast_cast])
  simp only [wedgePairing, LinearMap.compr₂_apply]
  rw [← exteriorPower.map_wedge]
  exact LinearMap.congr_fun hL _

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

/-- **Naturality of the Hodge star on multivectors** under a linear isometric equivalence `e`:
`★_{e_* o} ∘ ⋀ e = ⋀ e ∘ ★_o`. -/
theorem hodgeStarMultivector_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁) (x : ⋀[ℝ]^l E₁) :
    hodgeStarMultivector E₂ (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) (hkl.trans e.toLinearEquiv.finrank_eq)
        (exteriorPower.map l (e : E₁ →ₗ[ℝ] E₂) x) =
      exteriorPower.map k (e : E₁ →ₗ[ℝ] E₂) (hodgeStarMultivector E₁ o hkl x) := by
  have hB (v w : E₁) : metricForm (V := E₂) (e v) (e w) = metricForm (V := E₁) v w := by
    rw [metricForm_apply, metricForm_apply]
    exact he v w
  apply ((metricForm (V := E₂)).bijective_exteriorPower k bijective_metricForm).injective
  refine LinearMap.ext fun y₂ ↦ ?_
  obtain ⟨y, rfl⟩ := exteriorPower.map_surjective (n := k) e.toLinearEquiv.surjective y₂
  rw [LinearMap.BilinForm.exteriorPower_map_apply_map hB k, hodgeStarMultivector,
    hodgeStarMultivector, exteriorPower_hodgeStar_eq_wedgePairing,
    exteriorPower_hodgeStar_eq_wedgePairing]
  exact wedgePairing_volumeEquiv_map e he o hkl x y

/-- **Naturality of the Hodge star** under a linear isometric equivalence `e`: the star of the
transported orientation is the star of `o` conjugated by `e` (after Mathlib's
`Orientation.volumeForm_map`). -/
theorem hodgeStar_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁)
    (β : E₂ [⋀^Fin k]→L[ℝ] F) :
    hodgeStar (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) (hkl.trans e.toLinearEquiv.finrank_eq) β =
      (hodgeStar o hkl (β.compContinuousLinearMap (e : E₁ →L[ℝ] E₂))).compContinuousLinearMap
        (e.symm : E₂ →L[ℝ] E₁) := by
  ext w
  rw [compContinuousLinearMap_apply, hodgeStar_apply, hodgeStar_apply]
  congr 1
  have hw : ιMulti ℝ l w = exteriorPower.map l (e : E₁ →ₗ[ℝ] E₂) (ιMulti ℝ l (e.symm ∘ w)) := by
    rw [exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext fun i ↦ (e.apply_symm_apply (w i)).symm)
  rw [hw, hodgeStarMultivector_map e he o hkl, ← alternatingMapLinearEquiv_compLinearMap]
  rfl

/-- **An isometry that reverses the orientation reverses the star**: if `e` carries `o` to
`-o₂`, then `⋆_{o₂} β = -(⋆_o (β ∘ e)) ∘ e⁻¹` (`hodgeStar_neg_orientation`). -/
theorem hodgeStar_map_of_eq_neg (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    {o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))} {o₂ : Orientation ℝ E₂ (Fin (finrank ℝ E₂))}
    (ho : Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
      (Orientation.map _ e.toLinearEquiv o) = -o₂) (hkl : l + k = finrank ℝ E₁)
    (β : E₂ [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o₂ (hkl.trans e.toLinearEquiv.finrank_eq) β =
      -(hodgeStar o hkl (β.compContinuousLinearMap (e : E₁ →L[ℝ] E₂))).compContinuousLinearMap
        (e.symm : E₂ →L[ℝ] E₁) := by
  rw [← neg_neg o₂, ← ho, hodgeStar_neg_orientation, _root_.neg_apply,
    hodgeStar_map e he o hkl]

end ContinuousAlternatingMap

end Naturality
