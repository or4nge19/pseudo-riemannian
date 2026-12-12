/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Causal

/-! # The causal relations of the zero field

The causal relations take the field `T` as data and do not require it to be timelike. On
Minkowski space `ℝ × F` with the constant timelike field `(1, 0)`, `p ≤ p + (1, 0)`
(`causalRel_vectorSpace_iff`). With the zero field the same two points are unrelated, no two
distinct points are, and `≪` is empty (`causalRel_zero_iff`, `not_chronoRel_zero`).
-/

public section

open PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold

namespace CausalZeroFieldTest

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- The time direction `(1, 0)` of Minkowski space is future causal relative to itself. -/
theorem isFutureCausal_time : IsFutureCausal ((1, 0) : ℝ × F) (1, 0) := by
  simp [IsFutureCausal, IsCausal]

/-- **The zero field is not a time orientation**: on Minkowski space the time direction relates
`p` to `p + (1, 0)`, the zero field does not, and for the zero field `≪` is empty. -/
theorem causalRel_time_and_not_causalRel_zero [FiniteDimensional ℝ F] (p : ℝ × F) :
    CausalRel 𝓘(ℝ, ℝ × F) (fun _ ↦ ((1, 0) : ℝ × F)) p (p + (1, 0)) ∧
      ¬ CausalRel 𝓘(ℝ, ℝ × F) 0 p (p + (1, 0)) ∧
      ∀ q, ¬ ChronoRel 𝓘(ℝ, ℝ × F) 0 p q := by
  refine ⟨(causalRel_vectorSpace_iff ?_ ?_).2 (.inr ?_), fun h ↦ ?_, fun _ ↦ not_chronoRel_zero⟩
  · rw [coindex_prodDiff, Module.finrank_self]
  · simp [IsTimelike]
  · rw [add_sub_cancel_left]
    exact isFutureCausal_time F
  · simpa using causalRel_zero_iff.1 h

end CausalZeroFieldTest
