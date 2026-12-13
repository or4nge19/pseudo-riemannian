/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.FutureCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The future causal cone is self-dual only in coindex one

In the Euclidean plane, of coindex `2`, every nonzero vector is causal, and with `t = (1, 0)` the
future causal vectors `(1, 2)` and `(1, -2)` pair to `-3`. So the future causal vectors do not lie
in the dual of their cone, and the coindex hypothesis of the self-duality
`PseudoInnerProductSpace.dual_closedFutureCone` (and of the convexity of the future cones) is
forced. One half of self-duality,
`PseudoInnerProductSpace.inner_self_nonneg_of_forall_inner_nonneg`, holds in every signature.

## Main statements

* `Counterexample.FutureCone.coindex_eq_two`: the Euclidean plane has coindex `2`.
* `Counterexample.FutureCone.exists_isFutureCausal_pseudoInner_neg`: two future causal vectors
  pairing negatively.
-/

@[expose] public section

open PseudoInnerProductSpace Module

namespace Counterexample.FutureCone

/-- The Euclidean plane has coindex `2`. -/
theorem coindex_eq_two : coindex (EuclideanSpace ℝ (Fin 2)) = 2 := by
  have h := coindex_add_index_eq_finrank (EuclideanSpace ℝ (Fin 2))
  rwa [index_eq_zero_of_innerProductSpace, add_zero, finrank_euclideanSpace_fin] at h

/-- **In the Euclidean plane two future causal vectors pair negatively**: `(1, 2)` and
`(1, -2)`, future-directed for `t = (1, 0)`, pair to `-3`. -/
theorem exists_isFutureCausal_pseudoInner_neg :
    ∃ v w : EuclideanSpace ℝ (Fin 2), IsFutureCausal (EuclideanSpace.single 0 1) v ∧
      IsFutureCausal (EuclideanSpace.single 0 1) w ∧ pseudoInner ℝ v w < 0 := by
  refine ⟨!₂[1, 2], !₂[1, -2], ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

end Counterexample.FutureCone
