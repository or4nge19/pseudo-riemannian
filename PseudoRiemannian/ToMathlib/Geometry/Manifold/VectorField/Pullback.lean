/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Chart representatives of vector fields

The inverse-chart pullback is the tangent trivialization readout, so its differentiability
requires no completeness of the model space. The readout identities are adapted from
`Noether/FromMathlib/Geometry/Manifold/VectorField/Pullback.lean` at
`ab084e0d12e8c6be0377295f61d60416e26bc43a`; local elaboration options are unnecessary here.
-/

public section

open Bundle Set Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On the chart target, Mathlib's pullback representative of a vector field is its readout
through the preferred tangent trivialization: the inverse of the derivative of the inverse chart
is the trivialization. -/
theorem mpullbackWithin_extChartAt_symm_apply (X : Π y : M, TangentSpace I y) {x₀ y : M}
    (hy : y ∈ (chartAt H x₀).source) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I)
        (extChartAt I x₀ y) =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 y (X y) := by
  have hyT : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  have hy' : y ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hy
  have hinv : (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I)
      (extChartAt I x₀ y)).inverse =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 y := by
    rw [← TangentBundle.symmL_trivializationAt hy]
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext v
    · exact (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hyT v
    · exact (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_symmL hyT v
  change ((mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I)
    (extChartAt I x₀ y) : E →L[𝕜] E).inverse)
    (X ((extChartAt I x₀).symm (extChartAt I x₀ y))) = _
  rw [(extChartAt I x₀).left_inv hy']
  exact DFunLike.congr_fun hinv (X y)

/-- The tangent trivialization readout of a vector field, as a map on the model space, is the
`writtenInExtChartAt` form used by `contMDiffAt_section`. -/
theorem mpullbackWithin_extChartAt_symm_eqOn (X : Π y : M, TangentSpace I y) (x₀ : M) :
    EqOn (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I))
      (fun z ↦ (trivializationAt E (TangentSpace I) x₀
        ⟨(extChartAt I x₀).symm z, X ((extChartAt I x₀).symm z)⟩).2)
      (extChartAt I x₀).target := by
  intro z hz
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source (I := I)] using (extChartAt I x₀).map_target hz
  have hyT : (extChartAt I x₀).symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  conv_lhs => rw [show z = extChartAt I x₀ ((extChartAt I x₀).symm z) from
    ((extChartAt I x₀).right_inv hz).symm]
  rw [mpullbackWithin_extChartAt_symm_apply I X hy]
  exact Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hyT _

/-- The inverse-chart pullback of a differentiable vector field is differentiable in the
model range. The inverse derivative is the tangent trivialization, even for incomplete models. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_vectorField
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I))
      (range I) (extChartAt I x x) := by
  have hsec := (mdifferentiableAt_section I X).mp hX
  have hw := hsec.mdifferentiableWithinAt (s := univ)
    |>.differentiableWithinAt_comp_extChartAt_symm
  simp only [preimage_univ, univ_inter] at hw
  refine hw.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  exact ((mpullbackWithin_extChartAt_symm_eqOn I X x).eventuallyEq_of_mem
    (extChartAt_target_mem_nhdsWithin x))
