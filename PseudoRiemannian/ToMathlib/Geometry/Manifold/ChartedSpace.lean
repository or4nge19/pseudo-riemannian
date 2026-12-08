/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Countability and local compactness of product model spaces; second countable Lindelöf sets;
Hausdorff neighbourhoods from chart-subordinate weights

`ModelProd H H'` is a `def` for `H × H'`, so instance search does not reach the product instances
through it: `ModelProd.secondCountableTopology` and `ModelProd.locallyCompactSpace` restate them,
what `ChartedSpace.secondCountable_of_countable_cover` and `ChartedSpace.locallyCompactSpace` ask
of the model of a fibred manifold.

`ChartedSpace.secondCountable_of_subset_isLindelof`: over a second countable model, every subset
of a Lindelöf set (a compact one, say) is second countable, the set form of Mathlib's
`ChartedSpace.secondCountable_of_countable_cover`: countably many chart domains cover the
Lindelöf set, and each is homeomorphic to a subset of the model
(`OpenPartialHomeomorph.secondCountableTopology_source`). Consumed by Stokes (the boundary
points of a compact `A ∩ K`). Octo (2026-10-18, Mathlib scope, k = 10, "subset of a charted space
over a second countable model that is Lindelof is second countable"):
`SecondCountableTopology.toHereditarilyLindelof` (`Topology/Compactness/Lindelof:739`, the
converse), `ChartedSpace.secondCountable_of_countable_cover` (`ChartedSpace:223`, the whole
space), `TopologicalSpace.Subtype.secondCountableTopology` (`Topology/Bases:875`); none for a
subset.

`exists_isOpen_t2Space_of_sum_eq_one`: weights `ρ i` (any codomain with `0 ≠ 1`, no continuity)
with closed supports in the domains of partial homeomorphisms into a Hausdorff space, locally
finite at the points of `S` and summing (`∑ᶠ`) to `1` near each of them, make an open
neighbourhood of `S` Hausdorff: two non-separated points share a support, which lies in one
Hausdorff chart domain. Stokes on a Hausdorff open `U ⊇ A ∩ K` reads AutoFormalizer's partitions
of unity through it (`PartitionOfUnity.exists_isOpen_t2Space`). Local finiteness is forced: on
the line with two origins `0, 0'`, the indicators of `{0}`, `{0'}`, `[1, ∞)`, `(-∞, -1]` and of
`[1/(n+1), 1/n)`, `(-1/n, -1/(n+1)]` have closed supports in one of the two standard charts and sum
to `1` everywhere, while no Hausdorff open set contains both origins. Octo (2026-10-21, Mathlib
scope, k = 10, "a partition of unity subordinate to chart domains gives a Hausdorff open
neighbourhood"): `SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source`
(`Geometry/Manifold/PartitionOfUnity:574`), `PartitionOfUnity.exists_finset_nhds_support_subset`
(`Topology/PartitionOfUnity:298`), existence and support results only.
-/

@[expose] public section

instance ModelProd.secondCountableTopology {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [SecondCountableTopology H] [SecondCountableTopology H'] :
    SecondCountableTopology (ModelProd H H') :=
  inferInstanceAs (SecondCountableTopology (H × H'))

instance ModelProd.locallyCompactSpace {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [LocallyCompactSpace H] [LocallyCompactSpace H'] : LocallyCompactSpace (ModelProd H H') :=
  inferInstanceAs (LocallyCompactSpace (H × H'))

/-- **A subset of a Lindelöf set of a charted space over a second countable model is second
countable**: countably many chart domains cover the Lindelöf set, each homeomorphic to a subset of
the model. -/
theorem ChartedSpace.secondCountable_of_subset_isLindelof (H : Type*) [TopologicalSpace H]
    [SecondCountableTopology H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S T : Set M}
    (hS : IsLindelof S) (hT : T ⊆ S) : SecondCountableTopology T := by
  obtain ⟨t, ht, -, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (chartAt H x).source)
    fun x _ ↦ chart_source_mem_nhds H x
  have : Countable t := ht.to_subtype
  have : ∀ x : M, SecondCountableTopology (chartAt H x).source :=
    fun x ↦ (chartAt H x).secondCountableTopology_source
  have : ∀ i : t, SecondCountableTopology (((↑) : T → M) ⁻¹' (chartAt H (i : M)).source) :=
    fun i ↦ ((Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).codRestrict
      (chartAt H (i : M)).source fun z ↦ z.2).secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t ↦ ((↑) : T → M) ⁻¹' (chartAt H (i : M)).source)
    (fun i ↦ (chartAt H (i : M)).open_source.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 (hSt (hT z.2))
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hz⟩)

open Filter Topology in
/-- **Weights supported in Hausdorff chart domains make a Hausdorff neighbourhood**: weights
`ρ i` with closed supports in the domains of partial homeomorphisms into a Hausdorff space,
locally finite at the points of `S` and summing to `1` near each of them, make an open set
`U ⊇ S` Hausdorff; `hlf` is `fun x _ ↦ h x` for `h : LocallyFinite fun i ↦ tsupport (ρ i)`. Two
non-separated points of `U` lie in one support, hence in one chart. -/
theorem exists_isOpen_t2Space_of_sum_eq_one {H M : Type*} [TopologicalSpace H] [T2Space H]
    [TopologicalSpace M] {ι R : Type*} [AddCommMonoid R] [One R] [NeZero (1 : R)]
    {c : ι → OpenPartialHomeomorph M H} {ρ : ι → M → R}
    (hρ : ∀ i, tsupport (ρ i) ⊆ (c i).source) {S : Set M}
    (hlf : ∀ x ∈ S, ∃ t ∈ 𝓝 x, {i | (tsupport (ρ i) ∩ t).Nonempty}.Finite)
    (h1 : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∑ᶠ i, ρ i y = 1) :
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ T2Space U := by
  refine ⟨{x | ∀ᶠ y in 𝓝 x, ∑ᶠ i, ρ i y = 1 ∧
      ∃ t ∈ 𝓝 y, {i | (tsupport (ρ i) ∩ t).Nonempty}.Finite}, isOpen_setOfPred_eventually_nhds,
    fun x hx ↦ (h1 x hx).and (by
      obtain ⟨t, ht, hfin⟩ := hlf x hx
      exact (eventually_eventually_nhds.2 ht).mono fun y hy ↦ ⟨t, hy, hfin⟩),
    t2Space_iff_disjoint_nhds.2 fun a b hab ↦ ?_⟩
  beta_reduce
  rw [nhds_subtype, nhds_subtype]
  refine Filter.disjoint_comap ?_
  by_contra hnd
  apply hab
  obtain ⟨t, ht, hfin⟩ := a.2.self_of_nhds.2
  obtain ⟨i, hai, hbi⟩ : ∃ i, (a : M) ∈ tsupport (ρ i) ∧ (b : M) ∈ tsupport (ρ i) := by
    by_contra hno
    obtain ⟨y, hy1, hyt, hy0⟩ := NeBot.nonempty_of_mem ⟨fun h ↦ hnd (disjoint_iff.2 h)⟩
      ((Filter.Eventually.filter_mono inf_le_left (a.2.mono fun _ h ↦ h.1)).and
        ((Filter.Eventually.filter_mono inf_le_left ht).and
          (hfin.eventually_all.2 fun i _ ↦ (em ((a : M) ∈ tsupport (ρ i))).elim
            (fun hai ↦ Filter.Eventually.filter_mono inf_le_right
              (notMem_tsupport_iff_eventuallyEq.1 fun hbi ↦ hno ⟨i, hai, hbi⟩))
            fun hai ↦ Filter.Eventually.filter_mono inf_le_left
              (notMem_tsupport_iff_eventuallyEq.1 hai))))
    refine zero_ne_one ((finsum_congr fun i ↦ ?_).trans finsum_zero |>.symm.trans hy1)
    by_cases hi : (tsupport (ρ i) ∩ t).Nonempty
    · exact hy0 i hi
    · exact image_eq_zero_of_notMem_tsupport fun hyi ↦ hi ⟨y, hyi, hyt⟩
  refine Subtype.ext ((c i).injOn (hρ i hai) (hρ i hbi) ?_)
  by_contra hne
  exact hnd (((c i).continuousAt (hρ i hai)).tendsto.disjoint (disjoint_nhds_nhds.2 hne)
    ((c i).continuousAt (hρ i hbi)).tendsto)
