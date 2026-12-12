/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.DimOne
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Maximal

/-!
# The positive tangent cone is forced in tangency to the boundary

`Manifold.IsTangentToBoundary` asks `v` and `-v` to lie in the positive tangent cone
`posTangentConeAt` of the model range. Mathlib's symmetric cone `tangentConeAt ℝ` would not do:
at the end point of `[0, ∞)` it is all of `ℝ` (`tangentConeAt_Ici_zero`), so the field `∂ₓ`,
which has no integral curve in `[0, ∞)` through `0` backward in time, would count as tangent; and
its flow domain is not open. The positive cone at that point is `[0, ∞)` and excludes `-1`
(`neg_one_notMem_posTangentConeAt_Ici_zero`).

## Main statements

* `Counterexample.BoundaryTangency.tangentConeAt_Ici_zero`: the symmetric cone is everything.
* `Counterexample.BoundaryTangency.neg_one_notMem_posTangentConeAt_Ici_zero`: the positive cone
  excludes the outward direction.
-/

@[expose] public section

open Set Filter Topology

namespace Counterexample.BoundaryTangency

/-- The symmetric tangent cone of `[0, ∞)` at `0` is all of `ℝ`. -/
theorem tangentConeAt_Ici_zero : tangentConeAt ℝ (Ici (0 : ℝ)) 0 = univ := by
  refine tangentConeAt_eq_univ (accPt_principal_iff_nhdsWithin.2 ?_)
  rw [Ici_sdiff_left]
  infer_instance

/-- The positive tangent cone of `[0, ∞)` at `0` excludes `-1`. -/
theorem neg_one_notMem_posTangentConeAt_Ici_zero :
    (-1 : ℝ) ∉ posTangentConeAt (Ici (0 : ℝ)) 0 := by
  intro h
  rcases exists_fun_of_mem_tangentConeAt h with ⟨ι, l, hl, c, d, -, hds, hcd⟩
  have hnonneg : ∀ᶠ n in l, (0 : ℝ) ≤ c n • d n := hds.mono fun n hn ↦ by
    rw [NNReal.smul_def, smul_eq_mul]
    exact mul_nonneg (c n).2 (by simpa using hn)
  have := ge_of_tendsto hcd hnonneg
  norm_num at this

end Counterexample.BoundaryTangency
