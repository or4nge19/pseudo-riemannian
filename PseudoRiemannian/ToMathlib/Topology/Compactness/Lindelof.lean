/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Compactness.Lindelof

/-!
# Lindelöf sets through a map injective and open at their points

`IsLindelof.of_injOn_of_image_mem_nhds`: a set `W` on which a map `g` into a second-countable
space is injective, with `g` carrying every neighbourhood within `W` of a point of `W` onto a
neighbourhood of its image, is Lindelöf. No continuity of `g` and no openness of `W` is asked: an
open cover of `W` is read on the hereditarily Lindelöf image. Consumed by Stokes S2 (the sheets of
a boundary parametrization over a compact `A ∩ K` form a Lindelöf set with no countability asked
of the parameter space).

Upstream target: `Mathlib/Topology/Compactness/Lindelof.lean`, beside
`Topology.IsInducing.isLindelof_iff`.
-/

@[expose] public section

open Set Filter
open scoped Topology

/-- **An injective map that is open at the points of a set, into a second-countable space, makes
the set Lindelöf**: images of neighbourhoods within `W` are neighbourhoods, so an open cover of
`W` is read on the hereditarily Lindelöf image. -/
theorem IsLindelof.of_injOn_of_image_mem_nhds {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] {W : Set X} {g : X → Y} (hi : InjOn g W)
    (ho : ∀ x ∈ W, ∀ V ∈ 𝓝 x, g '' (V ∩ W) ∈ 𝓝 (g x)) : IsLindelof W := by
  refine isLindelof_of_countable_subcover fun U hUo hWU ↦ ?_
  choose i hi' using fun x : W ↦ mem_iUnion.1 (hWU x.2)
  obtain ⟨r, hr, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (g '' W)).elim_countable_subcover
    (fun x : W ↦ interior (g '' (U (i x) ∩ W))) (fun _ ↦ isOpen_interior)
    fun _ ⟨x, hx, hxy⟩ ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxy ▸ mem_interior_iff_mem_nhds.2
      (ho x hx _ ((hUo _).mem_nhds (hi' ⟨x, hx⟩)))⟩
  refine ⟨i '' r, hr.image _, fun w hw ↦ ?_⟩
  obtain ⟨x, hxr, hx⟩ := mem_iUnion₂.1 (hcov ⟨w, hw, rfl⟩)
  obtain ⟨w', ⟨hw'U, hw'W⟩, hw'⟩ := interior_subset hx
  exact mem_iUnion₂.2 ⟨i x, mem_image_of_mem _ hxr, hi hw'W hw hw' ▸ hw'U⟩
