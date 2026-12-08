/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Instances.Sign
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The sign is locally constant off zero

Mathlib's `Topology/Instances/Sign.lean` gives `SignType` the discrete topology and proves
`continuousAt_sign_of_ne_zero` and `IsPreconnected.sign_eq_of_continuousOn`, under `OrderTopology`.
This file owns two consequences (Stokes L7, where the sign of `det dh` orients the image of a
polyhedron):

* `continuousAt_sign_cast_of_ne_zero`: the sign read in any space carrying `0`, `1`, `-1` is
  continuous away from `0` (the cast from the discrete `SignType` is continuous).
* `IsPreconnected.sign_eq_of_continuousOn_of_orderClosedTopology`: a continuous function without
  zeros on a preconnected set has constant sign under `OrderClosedTopology` alone (the intermediate
  value theorem). Mathlib's `IsPreconnected.sign_eq_of_continuousOn` is its `OrderTopology` case;
  the upstream target is to weaken that lemma's hypothesis to this one.
-/

@[expose] public section

open Set

variable {α : Type*} [LinearOrder α] [Zero α] [TopologicalSpace α]

/-- **The sign read in any space is continuous away from `0`**: `SignType` is discrete. -/
theorem continuousAt_sign_cast_of_ne_zero [OrderTopology α] {β : Type*} [Zero β] [One β] [Neg β]
    [TopologicalSpace β] {a : α} (h : a ≠ 0) :
    ContinuousAt (fun s : α ↦ (SignType.sign s : β)) a :=
  ContinuousAt.comp (g := fun s : SignType ↦ (s : β)) continuous_of_discreteTopology.continuousAt
    (continuousAt_sign_of_ne_zero h)

/-- **A continuous function without zeros on a preconnected set has constant sign** (the
intermediate value theorem), in an order-closed topology. -/
theorem IsPreconnected.sign_eq_of_continuousOn_of_orderClosedTopology [OrderClosedTopology α]
    {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → α} (hs : IsPreconnected s)
    (hg : ContinuousOn g s) (h0 : ∀ x ∈ s, g x ≠ 0) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (g x) = SignType.sign (g y) := by
  rcases (h0 x hx).lt_or_gt with hxn | hxp <;> rcases (h0 y hy).lt_or_gt with hyn | hyp
  · rw [sign_neg hxn, sign_neg hyn]
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hx hy hg ⟨hxn.le, hyp.le⟩
    exact absurd hz0 (h0 z hz)
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hx hg ⟨hyn.le, hxp.le⟩
    exact absurd hz0 (h0 z hz)
  · rw [sign_pos hxp, sign_pos hyp]

theorem IsPreconnected.sign_eq_of_continuousOn [OrderClosedTopology α]
    {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → α} (hs : IsPreconnected s)
    (hg : ContinuousOn g s) (h0 : ∀ x ∈ s, g x ≠ 0) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (g x) = SignType.sign (g y) :=
  hs.sign_eq_of_continuousOn_of_orderClosedTopology hg h0 hx hy
