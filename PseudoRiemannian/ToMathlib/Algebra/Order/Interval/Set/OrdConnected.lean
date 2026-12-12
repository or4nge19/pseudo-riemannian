/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Order-connected sets under affine maps

The preimage of an order-connected set under an affine map `t ↦ a * t + b` of a linearly ordered
ring is order-connected, for every `a`: the map is monotone for `0 ≤ a` and antitone for `a ≤ 0`.
On `ℝ` these are the intervals, and the affine maps are the changes of parameter of curves.

## Main statements

* `Set.OrdConnected.preimage_mul_add`: affine preimages of order-connected sets.
-/

@[expose] public section

/-- The preimage of an order-connected set under an affine map is order-connected. -/
theorem Set.OrdConnected.preimage_mul_add {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    {s : Set 𝕜} (hs : s.OrdConnected) (a b : 𝕜) : ((fun t ↦ a * t + b) ⁻¹' s).OrdConnected := by
  rcases le_total 0 a with ha | ha
  · exact hs.preimage_mono fun _ _ h ↦ by gcongr
  · exact hs.preimage_anti fun _ _ h ↦ add_le_add_left (mul_le_mul_of_nonpos_left h ha) b

end
