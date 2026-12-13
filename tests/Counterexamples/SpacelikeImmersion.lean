/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TrappedSurface

/-!
# A constant map is not a spacelike immersion

Every vector `dι u` of a constant map is zero, hence spacelike in the weak sense
(`⟪v, v⟫ < 0 ∨ v = 0`), but the constant map is no immersion. The strict negativity
`u ≠ 0 → ⟪dι u, dι u⟫ < 0` in `PseudoRiemannian.IsSpacelikeImmersion` is what excludes it, so the
weak pointwise condition cannot replace it.

## Main statements

* `Counterexample.SpacelikeImmersion.not_isSpacelikeImmersion_const`: a constant map from the real
  line is not a spacelike immersion, in every regularity class.
-/

@[expose] public section

open PseudoRiemannian
open scoped Manifold ContDiff

namespace Counterexample.SpacelikeImmersion

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

attribute [local instance] tangentPseudoInnerProductSpace

/-- A constant map from the real line is not a spacelike immersion: its differential vanishes. -/
theorem not_isSpacelikeImmersion_const {r : ℕ∞ω} (w : W) :
    ¬ IsSpacelikeImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, W) r (fun _ : ℝ ↦ w) := by
  intro hi
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, W) (fun _ : ℝ ↦ w) 0 (1 : ℝ) = 0 := by
    rw [mfderiv_const]
  have h := hi.pseudoInner_mfderiv_neg (p := (0 : ℝ)) (u := (1 : ℝ)) (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [h1, pseudoInner_zero_left] at h
  exact lt_irrefl _ h

end Counterexample.SpacelikeImmersion
