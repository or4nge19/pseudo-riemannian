/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential

/-!
# Computing the exponential in a global chart

A solution of the spray equation in the model, up to both endpoints, gives membership in
the actual exponential domain and computes the library exponential. The chart may have boundary.
-/

@[expose] public section

open Set Manifold Bundle CovariantDerivative
open scoped Manifold

namespace Counterexample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] [T2Space H] {I : ModelWithCorners ℝ E H}

/-- Read off the exponential from a solution of the coordinate spray equation on `[0,1]`. -/
theorem expAt_of_hasDerivWithinAt
    (cov : CovariantDerivative I E (TangentSpace I : H → Type _))
    [ContMDiffCovariantDerivative cov 1] {p : H} {v : TangentSpace I p}
    (c : ℝ → TangentBundle I H) (h0 : c 0 = ⟨p, v⟩)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u ↦ (I (c u).proj, ((c u).2 : E)))
      (cov.geodesicSpray (c t) : E × E) (Icc 0 1) t) :
    v ∈ cov.expDomainAt p ∧ cov.expAt p v = (c 1).proj := by
  have hc : IsMIntegralCurveOn c cov.geodesicSpray (Icc 0 1) := by
    intro t ht
    have h := hd t ht
    refine ⟨?_, ?_⟩
    · have hcont := h.continuousWithinAt
      have hbase := I.continuous_symm.continuousAt.comp_continuousWithinAt hcont.fst
      simp only [Function.comp_def, ModelWithCorners.left_inv] at hbase
      have hm := (tangentBundleModelSpaceHomeomorph I).symm.continuous
      exact hm.continuousAt.comp_continuousWithinAt (hbase.prodMk_nhds hcont.snd)
    · have he : writtenInExtChartAt 𝓘(ℝ) I.tangent t c =
          fun u ↦ (I (c u).proj, ((c u).2 : E)) := by
        funext u
        simp only [writtenInExtChartAt, extChartAt_coe, tangentBundle_model_space_coe_chartAt,
          extChartAt_coe_symm, chartAt_self_eq, modelWithCornersSelf_coe_symm]
        rfl
      rw [he]
      simp only [mfld_simps]
      exact h.hasFDerivWithinAt
  have : T2Space (TangentBundle I H) := FiberBundle.t2Space_totalSpace
  have h := eqOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) h0 hc
  exact ⟨h.1 (right_mem_Icc.mpr zero_le_one),
    congrArg TotalSpace.proj (h.2 (right_mem_Icc.mpr zero_le_one))⟩

end Counterexample
