/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityNaturality
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Inclusion
public import PseudoRiemannian.ToMathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Locality of the density integral

The density integral of a density `ρ` on `M` only sees the support of `ρ`. This file computes it
on an open subset containing the support, and through countably many charts of the maximal atlas.

## Main statements

* `Manifold.zeroExtendDensity` extends a density by zero from an open submanifold.
  `Manifold.densityIntegral_zeroExtendDensity` identifies the ambient and submanifold integrals.
* `Manifold.densityIntegrable_subtype_iff`, `Manifold.densityIntegral_subtype`: a density
  supported in an open `U` has the same integrability and the same integral on the manifold `U`
  (`TopologicalSpace.Opens.instChartedSpace`) as on `M`, the manifold form of
  `MeasureTheory.integral_subtype`.
  `DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype` is
  the statement for top forms against an orientation.
* `Manifold.densityIntegrable_iff_and_hasSum_densityIntegral_ite`: countable additivity. For sets
  measurable in every chart, meeting pairwise and leaving the support in sets Haar-null in every
  chart, a density is integrable iff its restrictions are, with summable integrals of norms, and
  its integral is the sum of theirs.
* `Manifold.densityIntegrable_iff_and_hasSum_of_mem_maximalAtlas`: the same, each piece inside the
  source of a chart `e i` of the maximal atlas and read there on the chart frames of any basis `b`,
  against `b.addHaar`. `Manifold.densityIntegrable_ite_iff_and_eq_setIntegral_of_mem_maximalAtlas`
  is one piece, `Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas` one chart.
  `Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas` reads a density through finitely
  many charts and weights, and `DifferentialForm.densityIntegral_orientedDensity_eq_sum_setIntegral`
  an oriented top form on positively oriented charts.
* `Manifold.DensityIntegrable.ite`: an integrable density restricted to a set measurable in every
  chart is integrable.
* `Manifold.DensityIntegrable.subtype`: an integrable density restricts to every open subset;
  `Manifold.DensityIntegrable.exists_subtype_dominating`: a density dominated by an integrable one
  is dominated on `U` by an integrable density on `U`.

## Implementation notes

The integral is read on a chosen chart partition, and is independent of the choice. A chart
partition of `U` is carried to `M` by the inclusion (`Manifold.IsChartPartition.image_subtypeVal`);
conversely the pieces of a chart partition of `M` inside `U` are Lindelöf and are re-cut by
countably many charts of `U` (`Manifold.IsChartPartition.exists_subtype`). No separation or
countability is asked of `M` or `U`. A piece in one chart is read through naturality along the
inverse chart, a partial diffeomorphism (`Manifold.densityIntegrable_comp_partialDiffeomorph_iff`).
Countable additivity cuts the pieces of a chart partition of the support by the sets, and exchanges
the two sums (`MeasureTheory.integrableOn_iff_and_hasSum_setIntegral_of_ae_sdiff_eq_zero`). A
dominating density on `M` is restricted to `U` before it is read on `U`
(`Manifold.DensityIntegrable.ite`).

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.4.
-/

@[expose] public section

open Set Filter Module
open TopologicalSpace (Opens)
open scoped Manifold Topology

noncomputable section

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {U : Opens M}

open MeasureTheory

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reading of a set in the chart of an open subset at `x` is the reading of its image in the
ambient chart at `x`. -/
theorem TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage (x : U) {P : Set U}
    (hP : P ⊆ (extChartAt I x).source) :
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P =
      (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (Subtype.val '' P) := by
  ext z
  refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun hz ↦ ?_⟩
  · rw [extChartAt_target] at hz ⊢
    exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hz.1.1, hz.1.2⟩
  · rw [mem_preimage, ← TopologicalSpace.Opens.val_extChartAt_symm x hz.1]
    exact mem_image_of_mem _ hz.2
  · obtain ⟨p, hp, hpz⟩ := hz.2
    have hz' : z = extChartAt I x p := by
      rw [← (extChartAt I (x : M)).right_inv hz.1, ← hpz]
      rfl
    rw [hz']
    exact ⟨(extChartAt I x).map_source (hP hp), by
      rw [mem_preimage, (extChartAt I x).left_inv (hP hp)]; exact hp⟩

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The chart density of the restriction of a density to an open subset is the ambient chart
density, on the chart target of the subset. -/
theorem Manifold.chartDensity_subtype [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : U) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    Manifold.chartDensity I (fun y : U ↦ ρ y) x z = Manifold.chartDensity I ρ x z := by
  unfold Manifold.chartDensity Manifold.chartValue
  dsimp only
  rw [TopologicalSpace.Opens.tangentCoordChange_subtype_val (x := x) (z := (extChartAt I x).symm z)
      _ ((extChartAt_source I x) ▸ (extChartAt I x).map_target hz),
    TopologicalSpace.Opens.val_extChartAt_symm x hz]
  rfl

/-- **A chart partition of an open subset is one of the manifold**: centres and pieces carried by
the inclusion. -/
theorem Manifold.IsChartPartition.image_subtypeVal [IsManifold I 1 M] {s : Set U} {P : U → Set U}
    {A : Set U} (hP : Manifold.IsChartPartition I s P A) :
    Manifold.IsChartPartition I (Subtype.val '' s)
      (Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) fun _ ↦ ∅) (Subtype.val '' A) := by
  have hext : ∀ x : U, Function.extend Subtype.val (fun x ↦ Subtype.val '' P x)
      (fun _ ↦ (∅ : Set M)) (x : M) = Subtype.val '' P x :=
    fun x ↦ Subtype.val_injective.extend_apply _ _ x
  refine ⟨hP.1.image _, ?_, ?_, ?_, fun x₀ ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hext, ← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x (hP.2.2.1 x hx)]
    exact hP.2.1 x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hext]
    rintro _ ⟨p, hp, rfl⟩
    have h := hP.2.2.1 x hx hp
    rw [extChartAt_source, Opens.chartAt_source_eq] at h
    rw [extChartAt_source]
    exact h
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    simp only [Function.onFun, hext]
    exact (disjoint_image_iff Subtype.val_injective).2
      (hP.2.2.2.1 hx hx' fun h ↦ hne (congrArg _ h))
  · refine measure_mono_null (inter_subset_inter_right _ (preimage_mono
      (t := Subtype.val '' (A \ ⋃ x ∈ s, P x)) ?_)) ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, hU⟩
      refine ⟨a, ⟨ha, fun h ↦ hU ?_⟩, rfl⟩
      obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨x, mem_image_of_mem _ hx, by rw [hext]; exact mem_image_of_mem _ hax⟩
    refine Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds I
      fun y hy ↦ ?_
    obtain ⟨⟨u, hu, rfl⟩, -⟩ := hy
    refine ⟨(extChartAt I (u : M)).source ∩ U, inter_mem (extChartAt_source_mem_nhds _)
      (U.isOpen.mem_nhds u.2), Manifold.addHaar_extChartAt_target_inter_eq_zero I
        (inter_subset_left.trans inter_subset_left) ?_ x₀⟩
    refine measure_mono_null ?_ (measure_mono_null (inter_subset_inter_right _
      (preimage_mono (inter_subset_left (t := (extChartAt I u).source)))) (hP.2.2.2.2 u))
    rw [TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage u
      (inter_subset_right : (A \ ⋃ x ∈ s, P x) ∩ (extChartAt I u).source ⊆ _)]
    refine inter_subset_inter_right _ (preimage_mono ?_)
    rintro _ ⟨⟨hz, -⟩, ⟨a, ha, rfl⟩⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [extChartAt_source, Opens.chartAt_source_eq]
    rw [extChartAt_source] at hz
    exact hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reading of a preimage in the chart of `U` at `u` is the ambient reading of the set cut by
the chart domain and by `U`. -/
theorem TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage_preimage (u : U)
    (B : Set M) :
    (extChartAt I u).target ∩ (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' B) =
      (extChartAt I (u : M)).target ∩
        (extChartAt I (u : M)).symm ⁻¹' (B ∩ (extChartAt I (u : M)).source ∩ U) := by
  calc (extChartAt I u).target ∩ (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' B)
      = (extChartAt I u).target ∩
          (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' B ∩ (extChartAt I u).source) := by
        ext z
        exact ⟨fun h ↦ ⟨h.1, h.2, (extChartAt I u).map_target h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
    _ = (extChartAt I (u : M)).target ∩ (extChartAt I (u : M)).symm ⁻¹'
          (Subtype.val '' (Subtype.val ⁻¹' B ∩ (extChartAt I u).source)) :=
        TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage u inter_subset_right
    _ = _ := by
        rw [extChartAt_source, extChartAt_source, Opens.chartAt_source_eq, ← preimage_inter,
          image_preimage_eq_inter_range, Subtype.range_coe_subtype]
        rfl

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ W] in
/-- On a piece inside the chart of `U` at `x`, measurable there, the chart density of the
restriction is integrable iff the ambient chart density is integrable on the image of the piece. -/
theorem Manifold.integrableOn_chartDensity_subtype_iff [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    [MeasurableSpace E] (μ : Measure E)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : U)
    {P : Set U} (hP : P ⊆ (extChartAt I x).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P)) :
    IntegrableOn (Manifold.chartDensity I (fun y : U ↦ ρ y) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P) μ ↔
      IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (Subtype.val '' P)) μ := by
  rw [← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x hP]
  exact integrableOn_congr_fun (fun z hz ↦ Manifold.chartDensity_subtype ρ x hz.1) hm

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a piece inside the chart of `U` at `x`, measurable there, the chart integral of the
restriction is the ambient chart integral over the image of the piece. -/
theorem Manifold.setIntegral_chartDensity_subtype [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    [MeasurableSpace E] (μ : Measure E)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : U)
    {P : Set U} (hP : P ⊆ (extChartAt I x).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P)) :
    ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P,
        Manifold.chartDensity I (fun y : U ↦ ρ y) x z ∂μ =
      ∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (Subtype.val '' P),
        Manifold.chartDensity I ρ x z ∂μ := by
  rw [← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x hP]
  exact setIntegral_congr_fun hm fun z hz ↦ Manifold.chartDensity_subtype ρ x hz.1

/-- **Chart partitions of an open subset from those of the manifold**: the part in `U` of a set
covered by a chart partition of `M` has a chart partition of `U`. Countably many charts of `U`
cover the Lindelöf chart domains of the partition inside `U`. -/
theorem Manifold.IsChartPartition.exists_subtype [IsManifold I 1 M] {s : Set M} {P : M → Set M}
    {A : Set M} (hP : Manifold.IsChartPartition I s P A) :
    ∃ t : Set U, ∃ Q : U → Set U, Manifold.IsChartPartition I t Q (Subtype.val ⁻¹' A) := by
  obtain ⟨t, ht, htK, hKt⟩ := (hP.1.isLindelof_biUnion fun x _ ↦ Manifold.isLindelof_of_subset I
    (Manifold.isLindelof_extChartAt_source I x)
    (inter_subset_left : (extChartAt I x).source ∩ U ⊆ _)).elim_nhds_subcover
    (fun y ↦ (extChartAt I y).source) fun y _ ↦ extChartAt_source_mem_nhds y
  have hS : (Subtype.val ⁻¹' (⋃ x ∈ s, P x) : Set U) ⊆
      ⋃ u ∈ (Subtype.val ⁻¹' t : Set U), (extChartAt I u).source := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hKt (mem_iUnion₂.2 ⟨x, hx, hP.2.2.1 x hx hzx, z.2⟩))
    obtain ⟨x', -, -, hyU⟩ := mem_iUnion₂.1 (htK y hy)
    refine mem_iUnion₂.2 ⟨⟨y, hyU⟩, hy, ?_⟩
    rw [extChartAt_source, Opens.chartAt_source_eq]
    rw [extChartAt_source] at hzy
    exact hzy
  have hm : ∀ u ∈ (Subtype.val ⁻¹' t : Set U), MeasurableSet ((extChartAt I u).target ∩
      (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' ⋃ x ∈ s, P x)) := fun u _ ↦ by
    rw [TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage_preimage, preimage_inter,
      inter_inter_distrib_left]
    refine MeasurableSet.inter ?_ (U.isOpen.measurableSet_extChartAt_target_inter I u)
    rw [preimage_inter, inter_inter_distrib_left, preimage_iUnion₂, inter_iUnion₂]
    exact (MeasurableSet.biUnion hP.1 fun x hx ↦ Manifold.measurableSet_extChartAt_target_inter I
      (hP.2.2.1 x hx) (hP.2.1 x hx) u).inter
      ((isOpen_extChartAt_source (u : M)).measurableSet_extChartAt_target_inter I u)
  obtain ⟨Q, hQ, -⟩ := Manifold.exists_isChartPartition I (ht.preimage Subtype.val_injective) hS hm
  refine ⟨Subtype.val ⁻¹' t, Q, hQ.mono I (N := Subtype.val ⁻¹' (A \ ⋃ x ∈ s, P x))
    (fun z hz ↦ (em ((z : M) ∈ ⋃ x ∈ s, P x)).elim Or.inl fun h ↦ Or.inr ⟨hz, h⟩)
    fun u ↦ ?_⟩
  rw [TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage_preimage]
  exact measure_mono_null (inter_subset_inter_right _ (preimage_mono
    (inter_subset_left.trans inter_subset_left))) (hP.2.2.2.2 u)

/-- **Pieces over an open subset**: for a chart partition of the support of the restriction of `ρ`
to `U`, the pieces are integrable with summable norms iff their images in `M` are, and then the
two sums of chart integrals agree. -/
theorem Manifold.integrableOn_and_tsum_chartDensity_subtype [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (μ : Measure E)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    {s : Set U} {P : U → Set U} (hP : Manifold.IsChartPartition I s P {x : U | ρ x ≠ 0}) :
    (((∀ x ∈ s, IntegrableOn (Manifold.chartDensity I (fun y : U ↦ ρ y) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) μ) ∧
      Summable fun x : s ↦ ∫ z in (extChartAt I (x : U)).target ∩
        (extChartAt I (x : U)).symm ⁻¹' P x, ‖Manifold.chartDensity I (fun y : U ↦ ρ y) x z‖ ∂μ) ↔
      ((∀ y ∈ Subtype.val '' s, IntegrableOn (Manifold.chartDensity I ρ y)
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹'
          Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) y) μ) ∧
      Summable fun y : Subtype.val '' s ↦ ∫ z in (extChartAt I (y : M)).target ∩
        (extChartAt I (y : M)).symm ⁻¹'
          Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) y,
        ‖Manifold.chartDensity I ρ y z‖ ∂μ)) ∧
      ∑' y : Subtype.val '' s, ∫ z in (extChartAt I (y : M)).target ∩
        (extChartAt I (y : M)).symm ⁻¹'
          Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) y,
        Manifold.chartDensity I ρ y z ∂μ =
      ∑' x : s, ∫ z in (extChartAt I (x : U)).target ∩ (extChartAt I (x : U)).symm ⁻¹' P x,
        Manifold.chartDensity I (fun y : U ↦ ρ y) x z ∂μ := by
  have hext : ∀ x : U, Function.extend Subtype.val (fun x ↦ Subtype.val '' P x)
      (fun _ ↦ (∅ : Set M)) (x : M) = Subtype.val '' P x :=
    fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hI : ∀ x ∈ s, (IntegrableOn (Manifold.chartDensity I (fun y : U ↦ ρ y) x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) μ ↔
        IntegrableOn (Manifold.chartDensity I ρ x) ((extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹'
            Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) x) μ) :=
    fun x hx ↦ by
      rw [hext]
      exact Manifold.integrableOn_chartDensity_subtype_iff μ ρ x (hP.2.2.1 x hx) (hP.2.1 x hx)
  have hN : ∀ x ∈ s, ∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹'
      Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) (x : M),
        ‖Manifold.chartDensity I ρ x z‖ ∂μ = ∫ z in (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹' P x, ‖Manifold.chartDensity I (fun y : U ↦ ρ y) x z‖ ∂μ :=
    fun x hx ↦ by
      rw [hext, ← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x (hP.2.2.1 x hx)]
      exact setIntegral_congr_fun (hP.2.1 x hx) fun z hz ↦
        congrArg norm (Manifold.chartDensity_subtype ρ x hz.1).symm
  have hE : ∀ x ∈ s, ∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹'
      Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) (x : M),
        Manifold.chartDensity I ρ x z ∂μ = ∫ z in (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹' P x, Manifold.chartDensity I (fun y : U ↦ ρ y) x z ∂μ :=
    fun x hx ↦ by
      rw [hext]
      exact (Manifold.setIntegral_chartDensity_subtype μ ρ x (hP.2.2.1 x hx) (hP.2.1 x hx)).symm
  refine ⟨and_congr ⟨fun h y hy ↦ ?_, fun h x hx ↦ (hI x hx).2 (h x (mem_image_of_mem _ hx))⟩ ?_,
    (tsum_image (fun p : M ↦ ∫ z in (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹'
      Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) p,
        Manifold.chartDensity I ρ p z ∂μ) Subtype.val_injective.injOn).trans
      (tsum_congr fun x ↦ hE x x.2)⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    exact (hI x hx).1 (h x hx)
  · rw [← (Equiv.Set.imageOfInjOn Subtype.val s Subtype.val_injective.injOn).summable_iff]
    exact summable_congr fun x ↦ (hN x x.2).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The support of the restriction of a section to an open subset containing its support, carried
by the inclusion, is its support. -/
theorem Manifold.image_subtypeVal_support {Y : M → Type*} [∀ x, Zero (Y x)] {ρ : Π x, Y x}
    (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Subtype.val '' {x : U | ρ x ≠ 0} = {x | ρ x ≠ 0} :=
  Subset.antisymm (image_subset_iff.2 fun _ hx ↦ hx) fun x hx ↦ ⟨⟨x, hρU x hx⟩, hx, rfl⟩

/-- **Integrability over an open subset**: a density supported in an open `U` is integrable on the
manifold `U` iff it is integrable on `M`. -/
theorem Manifold.densityIntegrable_subtype_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Manifold.DensityIntegrable I (fun x : U ↦ ρ x) ↔ Manifold.DensityIntegrable I ρ := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := (Manifold.densityIntegrable_iff_exists_chartDensity I).1 hi
    obtain ⟨hint', hsum'⟩ := ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hP).1.1
      ⟨hint, hsum⟩)
    exact (Manifold.densityIntegrable_iff_exists_chartDensity I).2
      ⟨(_, _), (Manifold.image_subtypeVal_support hρU) ▸ hP.image_subtypeVal, hint', hsum'⟩
  · obtain ⟨t, Q, hQ⟩ := ((Manifold.densityIntegrable_iff_exists_isChartPartition I).1
      hi).choose_spec.1.exists_subtype (U := U)
    exact (Manifold.densityIntegrable_iff_exists_chartDensity I).2
      ⟨(t, Q), hQ, ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hQ).1.2
      ((Manifold.densityIntegrable_iff I
        ((Manifold.image_subtypeVal_support hρU) ▸ hQ.image_subtypeVal)).1 hi)).1,
      ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hQ).1.2
      ((Manifold.densityIntegrable_iff I
        ((Manifold.image_subtypeVal_support hρU) ▸ hQ.image_subtypeVal)).1 hi)).2⟩

/-- **The density integral over an open subset**: a density supported in an open `U` has the same
integral on the manifold `U` as on `M`. -/
theorem Manifold.densityIntegral_subtype [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Manifold.densityIntegral I (fun x : U ↦ ρ x) = Manifold.densityIntegral I ρ := by
  by_cases hi : Manifold.DensityIntegrable I (fun x : U ↦ ρ x)
  · obtain ⟨⟨s, P⟩, hP, -⟩ := (Manifold.densityIntegrable_iff_exists_isChartPartition I).1 hi
    rw [Manifold.densityIntegral_eq_tsum I ((Manifold.densityIntegrable_subtype_iff hρU).1 hi)
      ((Manifold.image_subtypeVal_support hρU) ▸ hP.image_subtypeVal),
      (Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hP).2,
      Manifold.densityIntegral_eq_tsum I (ρ := fun x : U ↦ ρ x) hi hP]
  · rw [Manifold.densityIntegral_of_not_densityIntegrable I hi,
      Manifold.densityIntegral_of_not_densityIntegrable I
        ((Manifold.densityIntegrable_subtype_iff hρU).not.1 hi)]

section ZeroExtension

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- Extend a density on an open submanifold by zero in every fibre outside it. -/
def Manifold.zeroExtendDensity (I : ModelWithCorners ℝ E H) (U : Opens M)
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) F (Fin n)) (x : M) :
    Module.AbsDensity ℝ (TangentSpace I x) F (Fin n) :=
  if hx : x ∈ U then ρ ⟨x, hx⟩ else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The extension agrees with the given density on the open submanifold. -/
@[simp]
theorem Manifold.zeroExtendDensity_apply_coe
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) F (Fin n)) (x : U) :
    Manifold.zeroExtendDensity I U ρ x = ρ x := by
  unfold Manifold.zeroExtendDensity
  exact dite_eq_left x.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The extension vanishes outside the open submanifold. -/
@[simp]
theorem Manifold.zeroExtendDensity_of_notMem
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) F (Fin n)) {x : M} (hx : x ∉ U) :
    Manifold.zeroExtendDensity I U ρ x = 0 := by
  unfold Manifold.zeroExtendDensity
  exact dite_eq_right hx

variable [IsManifold I 1 M] [Fact (finrank ℝ E = n)]

/-- Extension by zero preserves and reflects integrability. -/
@[simp]
theorem Manifold.densityIntegrable_zeroExtendDensity_iff
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.DensityIntegrable I (Manifold.zeroExtendDensity I U ρ) ↔
      Manifold.DensityIntegrable I ρ := by
  rw [← Manifold.densityIntegrable_subtype_iff (U := U) (ρ := Manifold.zeroExtendDensity I U ρ)
    (fun _ h ↦ of_not_not fun hx ↦ h (Manifold.zeroExtendDensity_of_notMem ρ hx))]
  simp only [Manifold.zeroExtendDensity_apply_coe]

/-- The integral of the extension by zero is the integral on the open submanifold,
including when the integral is defined to be zero for lack of integrability. -/
@[simp]
theorem Manifold.densityIntegral_zeroExtendDensity
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I (Manifold.zeroExtendDensity I U ρ) =
      Manifold.densityIntegral I ρ := by
  rw [← Manifold.densityIntegral_subtype (U := U) (ρ := Manifold.zeroExtendDensity I U ρ)
    (fun _ h ↦ of_not_not fun hx ↦ h (Manifold.zeroExtendDensity_of_notMem ρ hx))]
  simp only [Manifold.zeroExtendDensity_apply_coe]

end ZeroExtension

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- Extending an oriented density from an open set by zero amounts to cutting down the
form. Only the values of the pointwise orientations on the open set have to agree. -/
theorem DifferentialForm.zeroExtendDensity_orientedDensity
    (o : U → Orientation ℝ E (Fin n)) (ω : M → Orientation ℝ E (Fin n))
    (hω : ∀ x : U, ω x = o x)
    (τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Manifold.zeroExtendDensity I U
      (DifferentialForm.orientedDensity I o (fun x : U ↦ τ x)) =
        DifferentialForm.orientedDensity I ω (fun x ↦ if x ∈ U then τ x else 0) := by
  funext x
  by_cases hx : x ∈ U
  · refine (Manifold.zeroExtendDensity_apply_coe _ (⟨x, hx⟩ : U)).trans ?_
    rw [DifferentialForm.orientedDensity_eq_ofOrientation, ite_eq_left hx]
    exact congrArg (fun ξ : Orientation ℝ E (Fin n) ↦
      Module.Density.ofOrientation ξ (τ x).toAlternatingMap) (hω ⟨x, hx⟩).symm
  · rw [Manifold.zeroExtendDensity_of_notMem _ hx,
      DifferentialForm.orientedDensity_eq_ofOrientation, ite_eq_right hx]
    exact (Module.Density.ofOrientation_zero (ω x)).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a form vanishing off the open set, extending the oriented density recovers the
ambient density for every extension of the pointwise orientations. -/
theorem DifferentialForm.zeroExtendDensity_orientedDensity_of_eq_zero
    (o : U → Orientation ℝ E (Fin n)) (ω : M → Orientation ℝ E (Fin n))
    (hω : ∀ x : U, ω x = o x)
    (τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x)
    (hτ : ∀ x ∉ U, τ x = 0) :
    Manifold.zeroExtendDensity I U
      (DifferentialForm.orientedDensity I o (fun x : U ↦ τ x)) =
        DifferentialForm.orientedDensity I ω τ := by
  classical
  rw [DifferentialForm.zeroExtendDensity_orientedDensity o ω hω τ]
  exact congrArg (DifferentialForm.orientedDensity I ω)
    (funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx, hτ])

end Opens

section MaximalAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

open MeasureTheory Function

/-- A set inside the source of a chart `e` of the maximal atlas, measurable in `e`, is measurable
in every chart. -/
theorem Manifold.measurableSet_extChartAt_target_inter_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {P : Set M}
    (hP : P ⊆ e.source) (hm : MeasurableSet ((e.extend I).target ∩ (e.extend I).symm ⁻¹' P))
    (x : M) : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P) := by
  have h : MeasurableSet ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (e.source ∩ e ⁻¹' (e.target ∩ e.symm ⁻¹' P))) :=
    Manifold.measurableSet_extChartAt_target_inter_source_inter_preimage (y := chartAt H x x)
      ({ toPartialEquiv := e.toPartialEquiv, open_source := e.open_source
         open_target := e.open_target, contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
         contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he } :
        PartialDiffeomorph I I M H 1)
      (by simp [chartAt_self_eq]) (by
        convert hm using 1
        ext z
        simp only [extChartAt_target, extChartAt_coe_symm, chartAt_self_eq, e.extend_target,
          e.extend_coe_symm, mem_inter_iff, mem_preimage, comp_apply]
        simp
        tauto) x
  rwa [e.source_inter_preimage_target_inter, e.source_inter_preimage_inv_preimage,
    inter_eq_right.2 hP] at h

open Classical in
/-- **A piece in one chart of the maximal atlas**: for `P` inside the source of a chart `e` of
the maximal atlas and measurable in `e`, the restriction of `ρ` to `P` is integrable iff the
values of `ρ` on the chart frames of a basis `b` are integrable on the reading of `P` against
`b.addHaar`, and its integral is theirs. -/
theorem Manifold.densityIntegrable_ite_iff_and_eq_setIntegral_of_mem_maximalAtlas
    [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {P : Set M}
    (hP : P ⊆ e.source) (hm : MeasurableSet ((e.extend I).target ∩ (e.extend I).symm ⁻¹' P))
    (b : Module.Basis (Fin n) ℝ E) :
    (Manifold.DensityIntegrable I (fun x ↦ if x ∈ P then ρ x else 0) ↔
      IntegrableOn (fun y ↦ ρ ((e.extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I ((e.extend I).symm y) ∘ (e.extend I).symm) (range I) y) ∘
          ⇑b)) ((e.extend I).target ∩ (e.extend I).symm ⁻¹' P) b.addHaar) ∧
    Manifold.densityIntegral I (fun x ↦ if x ∈ P then ρ x else 0) =
      ∫ y in (e.extend I).target ∩ (e.extend I).symm ⁻¹' P, ρ ((e.extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I ((e.extend I).symm y) ∘ (e.extend I).symm) (range I) y) ∘
          ⇑b) ∂b.addHaar := by
  -- read on the model through the inverse chart, a partial diffeomorphism
  set Φ : PartialDiffeomorph I I H M 1 :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }
  set σ : Π z : H, Module.AbsDensity ℝ (TangentSpace I z) W (Fin n) := fun z ↦
    if z ∈ Φ.source then ((if Φ z ∈ P then ρ (Φ z) else 0)).comap (mfderiv I I Φ z).toLinearMap
    else 0
  have hs : {x | (if x ∈ P then ρ x else 0) ≠ 0} ⊆ Φ.target := fun x hx ↦
    hP (of_not_not fun h ↦ hx (ite_eq_right h))
  have hr : MeasurableSet (range I) := I.isClosed_range.measurableSet
  have hTr : (e.extend I).target ∩ (e.extend I).symm ⁻¹' P ⊆ range I :=
    inter_subset_left.trans e.extend_target_subset_range
  have h0 : ∀ y ∈ range I \ ((e.extend I).target ∩ (e.extend I).symm ⁻¹' P),
      σ (I.symm y) b = 0 := fun y hy ↦ by
    by_cases h : I.symm y ∈ Φ.source
    · have hyP : Φ (I.symm y) ∉ P := fun h' ↦ hy.2 ⟨by rw [e.extend_target]; exact ⟨h, hy.1⟩, h'⟩
      exact (DFunLike.congr_fun (ite_eq_left h) _).trans ((Module.Density.comap_apply _ _ _).trans
        ((DFunLike.congr_fun (ite_eq_right hyP) _).trans (Module.Density.zero_apply _)))
    · exact (DFunLike.congr_fun (ite_eq_right h) _).trans (Module.Density.zero_apply _)
  have hT : ∀ y ∈ (e.extend I).target ∩ (e.extend I).symm ⁻¹' P, σ (I.symm y) b =
      ρ ((e.extend I).symm y) (⇑(fderivWithin ℝ (extChartAt I ((e.extend I).symm y) ∘
        (e.extend I).symm) (range I) y) ∘ ⇑b) := fun y hy ↦ by
    have hy1 := hy.1
    rw [e.extend_target] at hy1
    refine ((DFunLike.congr_fun (ite_eq_left hy1.1) _).trans
      ((Module.Density.comap_apply _ _ _).trans (DFunLike.congr_fun (ite_eq_left hy.2) _))).trans ?_
    rw [ContinuousLinearMap.coe_coe, (Φ.mdifferentiableAt one_ne_zero hy1.1).mfderiv,
      extChartAt_self_apply, I.right_inv hy1.2]
    rfl
  have hc : Manifold.chartDensity I σ (I.symm 0) = fun y ↦
      σ (I.symm y) (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := funext fun y ↦ by
    unfold Manifold.chartDensity Manifold.chartValue
    exact congrArg ⇑(σ (I.symm y)) (funext fun i ↦
      tangentCoordChange_self (I := I) (mem_extChartAt_source (I.symm y)))
  have htr : (extChartAt I (I.symm 0)).target = range I := by simp [chartAt_self_eq]
  refine ⟨?_, ?_⟩
  · have hρP : (fun y ↦ if y ∈ Φ.target then (if y ∈ P then ρ y else 0) else 0) =
        fun x ↦ if x ∈ P then ρ x else 0 := funext fun y ↦ by
      by_cases hy : y ∈ Φ.target
      · exact ite_eq_left hy
      · rw [ite_eq_right hy]; exact (of_not_not fun h ↦ hy (hs h)).symm
    have h1 := Manifold.densityIntegrable_comp_partialDiffeomorph_iff one_ne_zero Φ
      (ρ := fun x ↦ if x ∈ P then ρ x else 0)
    rw [hρP] at h1
    rw [← h1, Manifold.densityIntegrable_iff I (s := {I.symm 0}) (P := fun _ ↦ univ)
      ⟨countable_singleton _, fun z _ ↦ by simpa [chartAt_self_eq] using hr,
        fun z _ ↦ by simp [chartAt_self_eq], pairwiseDisjoint_singleton _ _, fun z ↦ by simp⟩,
      and_iff_left Summable.of_finite]
    simp only [forall_mem_singleton, preimage_univ, inter_univ, htr]
    rw [hc]
    exact (Module.Basis.integrableOn_addHaar_iff_of_abs_det (ρ := fun y ↦ σ (I.symm y)) b
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) _).trans
      ⟨fun h ↦ (h.mono_set hTr).congr_fun hT hm,
        fun h ↦ (h.congr_fun (fun y hy ↦ (hT y hy).symm) hm).of_forall_sdiff_eq_zero hr h0⟩
  · rw [← Manifold.densityIntegral_comp_partialDiffeomorph_of_subset one_ne_zero Φ hs,
      Manifold.densityIntegral_eq_setIntegral I (x₀ := I.symm 0)
        fun z _ ↦ by simp [chartAt_self_eq], htr, hc]
    exact (Module.Basis.setIntegral_addHaar_eq_of_abs_det (ρ := fun y ↦ σ (I.symm y)) b
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) _).trans
      ((setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hr hTr h0).trans
        (setIntegral_congr_fun hm hT))

/-- **The density integral in one chart of the maximal atlas**: a density supported in the source
of a chart `e` of the maximal atlas integrates over the chart target as its value on the chart
frame of any basis `b`, against `b.addHaar`. -/
theorem Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (hs : {x | ρ x ≠ 0} ⊆ e.source) (b : Module.Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∫ y in (e.extend I).target,
      ρ ((e.extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I ((e.extend I).symm y) ∘ (e.extend I).symm) (range I) y) ∘
          ⇑b) ∂b.addHaar := by
  classical
  have ht : (e.extend I).target ∩ (e.extend I).symm ⁻¹' e.source = (e.extend I).target :=
    inter_eq_left.2 fun y hy ↦ by
      rw [mem_preimage, ← e.extend_source (I := I)]
      exact (e.extend I).map_target hy
  have h := (Manifold.densityIntegrable_ite_iff_and_eq_setIntegral_of_mem_maximalAtlas I ρ he
    subset_rfl (by
      rw [ht, e.extend_target]
      exact (e.open_target.preimage I.continuous_symm).measurableSet.inter
        I.isClosed_range.measurableSet) b).2
  have hρ : (fun x ↦ if x ∈ e.source then ρ x else 0) = ρ := funext fun x ↦ by
    by_cases hx : x ∈ e.source
    · exact ite_eq_left hx
    · rw [ite_eq_right hx]; exact (of_not_not fun h ↦ hx (hs h)).symm
  rwa [ht, hρ] at h

open Classical in
/-- **Countable additivity of the density integral**: for sets `V i` measurable in every chart,
pairwise meeting in sets Haar-null in every chart and covering the support of `ρ` up to such a
set, `ρ` is integrable iff its restrictions to the `V i` are, with summable integrals of norms,
and its integral is then the sum of theirs. -/
theorem Manifold.densityIntegrable_iff_and_hasSum_densityIntegral_ite [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ι : Type*} [Countable ι] {V : ι → Set M}
    (hV : ∀ i x, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V i))
    (hd : Pairwise fun i j ↦ ∀ x,
      Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (V i ∩ V j)) = 0)
    (hcov : ∀ x, Measure.addHaar ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' ({x | ρ x ≠ 0} \ ⋃ i, V i)) = 0) :
    (Manifold.DensityIntegrable I ρ ↔
      (∀ i, Manifold.DensityIntegrable I fun x ↦ if x ∈ V i then ρ x else 0) ∧
        Summable fun i ↦
          Manifold.densityIntegral I fun x ↦ if x ∈ V i then (ρ x).normDensity else 0) ∧
      (Manifold.DensityIntegrable I ρ → HasSum
        (fun i ↦ Manifold.densityIntegral I fun x ↦ if x ∈ V i then ρ x else 0)
        (Manifold.densityIntegral I ρ)) := by
  by_cases hB : (∀ i, Manifold.DensityIntegrable I fun x ↦ if x ∈ V i then ρ x else 0) ∨
    Manifold.DensityIntegrable I ρ
  swap
  · exact ⟨iff_of_false (not_or.1 hB).2 fun h ↦ (not_or.1 hB).1 h.1,
      fun h ↦ absurd h (not_or.1 hB).2⟩
  -- a chart partition of the support: from the restrictions, cut again into one piece per centre
  obtain ⟨s, R, hR⟩ : ∃ s R, Manifold.IsChartPartition I s R {x | ρ x ≠ 0} := by
    rcases hB.imp (fun h i ↦ (Manifold.densityIntegrable_iff_exists_isChartPartition I).1 (h i))
      (Manifold.densityIntegrable_iff_exists_isChartPartition I).1 with hB | ⟨⟨s, R⟩, hR, -⟩
    swap
    · exact ⟨s, R, hR⟩
    obtain ⟨R, hR, -⟩ := Manifold.exists_isChartPartition I
      (countable_iUnion fun i ↦ (hB i).choose_spec.1.1)
      (S := ⋃ i, ⋃ x ∈ (hB i).choose.1, (hB i).choose.2 x) (fun z hz ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hi
        exact mem_iUnion₂.2 ⟨x, mem_iUnion.2 ⟨i, hx⟩, (hB i).choose_spec.1.2.2.1 x hx hzx⟩)
      fun x _ ↦ by
        rw [preimage_iUnion, inter_iUnion]
        refine MeasurableSet.iUnion fun i ↦ ?_
        rw [preimage_iUnion₂, inter_iUnion₂]
        exact MeasurableSet.biUnion (hB i).choose_spec.1.1 fun y hy ↦
          Manifold.measurableSet_extChartAt_target_inter I ((hB i).choose_spec.1.2.2.1 y hy)
            ((hB i).choose_spec.1.2.1 y hy) x
    refine ⟨_, R, hR.mono I (N := ({x | ρ x ≠ 0} \ ⋃ i, V i) ∪ ⋃ i,
      ({x | (if x ∈ V i then ρ x else 0) ≠ 0} \ ⋃ x ∈ (hB i).choose.1, (hB i).choose.2 x))
      (fun z hz ↦ ?_) fun x ↦ ?_⟩
    · by_cases hzV : z ∈ ⋃ i, V i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hzV
        by_cases hzR : z ∈ ⋃ x ∈ (hB i).choose.1, (hB i).choose.2 x
        · exact Or.inl (mem_iUnion.2 ⟨i, hzR⟩)
        · exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, fun h ↦ hz ((ite_eq_left hi).symm.trans h), hzR⟩))
      · exact Or.inr (Or.inl ⟨hz, hzV⟩)
    · rw [preimage_union, inter_union_distrib_left, preimage_iUnion, inter_iUnion]
      exact measure_union_null (hcov x)
        (measure_iUnion_null fun i ↦ (hB i).choose_spec.1.2.2.2.2 x)
  have : Countable s := hR.1.to_subtype
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  set g := Manifold.chartDensity I ρ
  set A : M → Set E := fun x ↦ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' R x
  set B : M → ι → Set E := fun x i ↦
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (R x ∩ V i)
  set ρi : ι → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n) :=
    fun i x ↦ if x ∈ V i then ρ x else 0
  set νi : ι → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) :=
    fun i x ↦ if x ∈ V i then (ρ x).normDensity else 0
  have hB : ∀ x ∈ s, ∀ i, MeasurableSet ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (R x ∩ V i)) := fun x hx i ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (hR.2.1 x hx).inter (hV i x)
  -- the pieces `R x ∩ V i` cut the restrictions of `ρ` and of its norm to `V i`
  have hRi : ∀ i, ({x | ρ x ≠ 0} ∩ V i) \ ⋃ x ∈ s, (R x ∩ V i) ⊆ {x | ρ x ≠ 0} \ ⋃ x ∈ s, R x :=
    fun i z hz ↦ ⟨hz.1.1, fun h ↦
      hz.2 ((iUnion₂_inter (fun x (_ : x ∈ s) ↦ R x) (V i)).subset ⟨h, hz.1.2⟩)⟩
  have hPi : ∀ i, Manifold.IsChartPartition I s (fun x ↦ R x ∩ V i) ({x | ρ x ≠ 0} ∩ V i) :=
    fun i ↦ ⟨hR.1, fun x hx ↦ hB x hx i, fun x hx ↦ inter_subset_left.trans (hR.2.2.1 x hx),
      hR.2.2.2.1.mono fun _ ↦ inter_subset_left, fun x₀ ↦
        measure_mono_null (inter_subset_inter_right _ (preimage_mono (hRi i))) (hR.2.2.2.2 x₀)⟩
  have hρi : ∀ i, Manifold.IsChartPartition I s (fun x ↦ R x ∩ V i) {x | ρi i x ≠ 0} ∧
      Manifold.IsChartPartition I s (fun x ↦ R x ∩ V i) {x | νi i x ≠ 0} := fun i ↦
    ⟨(hPi i).mono I (N := ∅) (fun x hx ↦ Or.inl (by
        by_cases h : x ∈ V i
        · exact ⟨fun h0 ↦ hx ((ite_eq_left h).trans h0), h⟩
        · exact absurd (ite_eq_right h) hx)) fun _ ↦ by simp,
      (hPi i).mono I (N := ∅) (fun x hx ↦ Or.inl (by
        by_cases h : x ∈ V i
        · exact ⟨fun h0 ↦ hx ((ite_eq_left h).trans (by rw [h0, Module.Density.normDensity_zero])),
            h⟩
        · exact absurd (ite_eq_right h) hx)) fun _ ↦ by simp⟩
  have hread : ∀ i x y, (extChartAt I x).symm y ∈ V i →
      Manifold.chartDensity I (ρi i) x y = g x y ∧ Manifold.chartDensity I (νi i) x y = ‖g x y‖ :=
    fun i x y hy ↦ ⟨DFunLike.congr_fun (ite_eq_left hy) _, DFunLike.congr_fun (ite_eq_left hy) _⟩
  have hI : ∀ i, Manifold.DensityIntegrable I (ρi i) ↔ (∀ x ∈ s, IntegrableOn (g x) (B x i) μ) ∧
      Summable fun x : s ↦ ∫ y in B x i, ‖g x y‖ ∂μ :=
    fun i ↦ (Manifold.densityIntegrable_iff I (hρi i).1).trans (and_congr
      (forall₂_congr fun x hx ↦ integrableOn_congr_fun (fun y hy ↦ (hread i x y hy.2.2).1)
        (hB x hx i))
      (summable_congr fun x ↦ setIntegral_congr_fun (hB x x.2 i) fun y hy ↦
        congrArg norm (hread i x y hy.2.2).1))
  have hE : ∀ i, Manifold.DensityIntegrable I (ρi i) →
      Manifold.densityIntegral I (ρi i) = ∑' x : s, ∫ y in B x i, g x y ∂μ ∧
        Manifold.densityIntegral I (νi i) = ∑' x : s, ∫ y in B x i, ‖g x y‖ ∂μ :=
    fun i hi ↦ ⟨(Manifold.densityIntegral_eq_tsum I hi (hρi i).1).trans (tsum_congr fun x ↦
        setIntegral_congr_fun (hB x x.2 i) fun y hy ↦ (hread i x y hy.2.2).1),
      (Manifold.densityIntegral_eq_tsum I ((Manifold.densityIntegrable_iff I (hρi i).2).2
        ⟨fun x hx ↦ IntegrableOn.congr_fun (((hI i).1 hi).1 x hx).norm
          (fun y hy ↦ (hread i x y hy.2.2).2.symm) (hB x hx i),
        ((hI i).1 hi).2.congr fun x ↦ setIntegral_congr_fun (hB x x.2 i) fun y hy ↦
          ((congrArg norm (hread i x y hy.2.2).2).trans (norm_norm _)).symm⟩)
        (hρi i).2).trans (tsum_congr fun x ↦ setIntegral_congr_fun (hB x x.2 i) fun y hy ↦
          (hread i x y hy.2.2).2)⟩
  -- in the chart at a centre `x`, the piece `R x` is cut by the `V i`
  have h0 : ∀ x ∈ s, ∀ᵐ y ∂μ, y ∈ A x \ ⋃ i, B x i → g x y = 0 := fun x _ ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hcov x))] with y hy hyA
    by_contra hne
    refine hy ⟨hyA.1.1, fun h0 ↦ hne ((DFunLike.congr_fun h0 _).trans
      (Module.Density.zero_apply _)), fun hU ↦ hyA.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hU
    exact mem_iUnion.2 ⟨i, hyA.1.1, hyA.1.2, hi⟩
  have hd' : ∀ x, Pairwise (AEDisjoint μ on B x) := fun x i j hij ↦ measure_mono_null
    (fun y (hy : y ∈ B x i ∩ B x j) ↦ (⟨hy.1.1, hy.1.2.2, hy.2.2.2⟩ : y ∈
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (V i ∩ V j)))
    (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hd hij x))
  have hC := fun x (hx : x ∈ s) ↦ integrableOn_iff_and_hasSum_setIntegral_of_ae_sdiff_eq_zero
    (f := g x) (t := A x) (s := B x) (hR.2.1 x hx).nullMeasurableSet
    (fun i ↦ (hB x hx i).nullMeasurableSet)
    (fun i ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)) (hd' x) (h0 x hx)
  have hCn := fun x (hx : x ∈ s) ↦ (integrableOn_iff_and_hasSum_setIntegral_of_ae_sdiff_eq_zero
    (f := fun y ↦ ‖g x y‖) (t := A x) (s := B x) (hR.2.1 x hx).nullMeasurableSet
    (fun i ↦ (hB x hx i).nullMeasurableSet)
    (fun i ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)) (hd' x)
    ((h0 x hx).mono fun y h hy ↦ norm_eq_zero.2 (h hy))).2
  -- both sides are the summability of one family of integrals of norms over `ι × s`
  set a : ι × s → ℝ := fun p ↦ ∫ y in B p.2 p.1, ‖g p.2 y‖ ∂μ
  have ha : ∀ p, 0 ≤ a p := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have key : ((∀ x ∈ s, IntegrableOn (g x) (A x) μ) ∧
      Summable fun x : s ↦ ∫ y in A x, ‖g x y‖ ∂μ) ↔
      (∀ x ∈ s, ∀ i, IntegrableOn (g x) (B x i) μ) ∧ Summable a := by
    rw [← (Equiv.prodComm s ι).summable_iff,
      summable_prod_of_nonneg (f := a ∘ (Equiv.prodComm s ι)) fun _ ↦ ha _]
    refine ⟨fun ⟨hint, hsum⟩ ↦ ⟨fun x hx ↦ ((hC x hx).1.1 (hint x hx)).1,
      fun x ↦ ((hC x x.2).1.1 (hint x x.2)).2,
        hsum.congr fun x ↦ (hCn x x.2 (hint x x.2).norm).tsum_eq.symm⟩, fun ⟨hint, h1, h2⟩ ↦ ?_⟩
    have hint' : ∀ x ∈ s, IntegrableOn (g x) (A x) μ :=
      fun x hx ↦ (hC x hx).1.2 ⟨hint x hx, h1 ⟨x, hx⟩⟩
    exact ⟨hint', h2.congr fun x ↦ (hCn x x.2 (hint' x x.2).norm).tsum_eq⟩
  have key' : ((∀ i, Manifold.DensityIntegrable I (ρi i)) ∧
      Summable fun i ↦ Manifold.densityIntegral I (νi i)) ↔
      (∀ x ∈ s, ∀ i, IntegrableOn (g x) (B x i) μ) ∧ Summable a := by
    rw [summable_prod_of_nonneg (f := a) ha]
    refine ⟨fun ⟨hρi, hsum⟩ ↦ ⟨fun x hx i ↦ ((hI i).1 (hρi i)).1 x hx,
      fun i ↦ ((hI i).1 (hρi i)).2, hsum.congr fun i ↦ (hE i (hρi i)).2⟩,
      fun ⟨hint, h1, h2⟩ ↦ ?_⟩
    have hρi : ∀ i, Manifold.DensityIntegrable I (ρi i) :=
      fun i ↦ (hI i).2 ⟨fun x hx ↦ hint x hx i, h1 i⟩
    exact ⟨hρi, h2.congr fun i ↦ ((hE i (hρi i)).2).symm⟩
  rw [Manifold.densityIntegrable_iff I hR]
  refine ⟨key.trans key'.symm, fun hi ↦ ?_⟩
  obtain ⟨hρi, -⟩ := key'.2 (key.1 hi)
  by_cases hW : CompleteSpace W
  swap
  · simp only [Manifold.densityIntegral_of_not_completeSpace I hW]
    exact hasSum_zero
  have hF : Summable fun p : ι × s ↦ ∫ y in B p.2 p.1, g p.2 y ∂μ :=
    (key.1 hi).2.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  have h3 := ((Equiv.prodComm s ι).hasSum_iff.2 hF.hasSum).prod_fiberwise fun x ↦
    (hC x x.2).2 (hi.1 x x.2)
  rw [Manifold.densityIntegral_eq_tsum I ((Manifold.densityIntegrable_iff I hR).2 hi) hR]
  refine (congrArg (HasSum _) h3.tsum_eq).mpr (hF.hasSum.prod_fiberwise fun i ↦ ?_)
  rw [(hE i (hρi i)).1]
  exact (hF.prod_factor i).hasSum

/-- **The density integral through a countable family of charts of the maximal atlas**: for
pieces `P i` inside the sources of charts `e i` of the maximal atlas, measurable in them, meeting
pairwise in sets Haar-null in every chart and covering the support of `ρ` up to such a set, `ρ`
is integrable iff its values on the chart frames of a basis `b` are integrable on the readings of
the pieces against `b.addHaar`, with summable integrals of norms; its integral is then the sum of
their integrals (Bourbaki, *Variétés* 10.4.3). -/
theorem Manifold.densityIntegrable_iff_and_hasSum_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ι : Type*} [Countable ι] {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M) {P : ι → Set M}
    (hP : ∀ i, P i ⊆ (e i).source)
    (hm : ∀ i, MeasurableSet (((e i).extend I).target ∩ ((e i).extend I).symm ⁻¹' P i))
    (hd : Pairwise fun i j ↦ ∀ x,
      Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (P i ∩ P j)) = 0)
    (hcov : ∀ x, Measure.addHaar ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' ({x | ρ x ≠ 0} \ ⋃ i, P i)) = 0)
    (b : Module.Basis (Fin n) ℝ E) :
    (Manifold.DensityIntegrable I ρ ↔
      (∀ i, IntegrableOn (fun y ↦ ρ (((e i).extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
          (range I) y) ∘ ⇑b)) (((e i).extend I).target ∩ ((e i).extend I).symm ⁻¹' P i)
            b.addHaar) ∧
        Summable fun i ↦ ∫ y in ((e i).extend I).target ∩ ((e i).extend I).symm ⁻¹' P i,
          ‖ρ (((e i).extend I).symm y)
            (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
              (range I) y) ∘ ⇑b)‖ ∂b.addHaar) ∧
      (Manifold.DensityIntegrable I ρ → HasSum (fun i ↦
        ∫ y in ((e i).extend I).target ∩ ((e i).extend I).symm ⁻¹' P i,
          ρ (((e i).extend I).symm y)
            (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
              (range I) y) ∘ ⇑b) ∂b.addHaar) (Manifold.densityIntegral I ρ)) := by
  have hA := Manifold.densityIntegrable_iff_and_hasSum_densityIntegral_ite I (ρ := ρ)
    (fun i ↦ Manifold.measurableSet_extChartAt_target_inter_of_mem_maximalAtlas I (he i) (hP i)
      (hm i)) hd hcov
  have hB := fun i ↦ Manifold.densityIntegrable_ite_iff_and_eq_setIntegral_of_mem_maximalAtlas I
    ρ (he i) (hP i) (hm i) b
  have hN := fun i ↦ (Manifold.densityIntegrable_ite_iff_and_eq_setIntegral_of_mem_maximalAtlas I
    (fun x ↦ (ρ x).normDensity) (he i) (hP i) (hm i) b).2
  refine ⟨hA.1.trans (and_congr (forall_congr' fun i ↦ (hB i).1)
    (Iff.of_eq (congrArg Summable (funext hN)))), fun hi ↦ ?_⟩
  rw [← funext fun i ↦ (hB i).2]
  exact hA.2 hi

/-- **The density integral through finitely many charts**: weights supported in the chart
sources, summing to `1` where the density is nonzero and with integrable pieces, split the
integral into chart integrals against any basis. -/
theorem Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ι : Type*} (s : Finset ι) {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I 1 M) {χ : ι → M → ℝ}
    (hχ : ∀ i ∈ s, support (χ i) ⊆ (e i).source) (h1 : ∀ x, ρ x ≠ 0 → ∑ i ∈ s, χ i x = 1)
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I fun x ↦ χ i x • ρ x)
    (b : Module.Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∑ i ∈ s, ∫ y in ((e i).extend I).target,
      χ i (((e i).extend I).symm y) • ρ (((e i).extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
          (range I) y) ∘ ⇑b) ∂b.addHaar :=
  calc Manifold.densityIntegral I ρ =
        Manifold.densityIntegral I (fun x ↦ ∑ i ∈ s, χ i x • ρ x) :=
      congrArg (Manifold.densityIntegral I) (funext fun x ↦ by
        by_cases h : ρ x = 0
        · simp [h]
        · rw [← Finset.sum_smul, h1 x h, one_smul])
    _ = ∑ i ∈ s, Manifold.densityIntegral I (fun x ↦ χ i x • ρ x) :=
      (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I s hi).2
    _ = _ := Finset.sum_congr rfl fun i hi ↦
      Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas I (he i hi)
        (fun x hx ↦ hχ i hi (mem_support.2 fun h0 ↦ hx (by simp [h0]))) b

/-- **The integral of an oriented top form through charts**: on charts positive for `o` where
the weight is nonzero, the chart integrands carry no frame sign. -/
theorem DifferentialForm.densityIntegral_orientedDensity_eq_sum_setIntegral [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    {o : M → Orientation ℝ E (Fin n)} {ι : Type*} (s : Finset ι)
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I 1 M)
    {χ : ι → M → ℝ} (hχ : ∀ i ∈ s, support (χ i) ⊆ (e i).source)
    (h1 : ∀ x, σ x ≠ 0 → ∑ i ∈ s, χ i x = 1)
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I
      (DifferentialForm.orientedDensity I o fun x ↦ χ i x • σ x))
    (b : Module.Basis (Fin n) ℝ E)
    (ho : ∀ i ∈ s, ∀ y ∈ ((e i).extend I).target, χ i (((e i).extend I).symm y) ≠ 0 →
      (o (((e i).extend I).symm y)).frameSign
        (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
          (range I) y) ∘ ⇑b) = 1) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o σ) =
      ∑ i ∈ s, ∫ y in ((e i).extend I).target,
        χ i (((e i).extend I).symm y) • σ (((e i).extend I).symm y)
          (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
            (range I) y) ∘ ⇑b) ∂b.addHaar := by
  rw [Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas I
    (ρ := DifferentialForm.orientedDensity I o σ) s he hχ
    (fun x hx ↦ h1 x fun h0 ↦ hx (Module.Density.ext fun v ↦ by simp [h0]))
    (fun i hi' ↦ (congrArg (Manifold.DensityIntegrable I) (funext fun x ↦
      Module.Density.ext fun v ↦ by
        rw [DifferentialForm.orientedDensity_apply, Module.Density.smul_apply,
          DifferentialForm.orientedDensity_apply, ContinuousAlternatingMap.smul_apply]
        exact smul_comm ((o x).frameSign v) (χ i x) (σ x v))).mp (hi i hi'))
    b]
  refine Finset.sum_congr rfl fun i hi' ↦ setIntegral_congr_fun (by
    rw [(e i).extend_target]
    exact ((e i).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosed_range.measurableSet) fun y hy ↦ ?_
  by_cases h0 : χ i (((e i).extend I).symm y) = 0
  · rw [h0, zero_smul, zero_smul]
  · exact congrArg (χ i _ • ·) ((DifferentialForm.orientedDensity_apply _ _ _ _ _).trans
      ((congrArg (· • _) (ho i hi' y hy h0)).trans (one_smul ℝ _)))

end MaximalAtlas

section Domination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

open MeasureTheory Function

/-- **The integral of a top form over an open subset**: a form `τ` on `U` agreeing with a top
form `σ` vanishing off `U` has the same integrability and integral against the restricted
orientation. -/
theorem DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype
    (U : TopologicalSpace.Opens M) (o : M → Orientation ℝ E (Fin n))
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    {τ : Π x : U, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial U W x}
    (hτ : ∀ x : U, τ x = σ x) (hσ : ∀ x ∉ U, σ x = 0) :
    (Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I (fun x : U ↦ o x) τ) ↔
      Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I o σ)) ∧
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I (fun x : U ↦ o x) τ) =
      Manifold.densityIntegral I (DifferentialForm.orientedDensity I o σ) := by
  obtain rfl : τ = fun x ↦ (σ x : TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial U W x) :=
    funext hτ
  have hU : ∀ x, DifferentialForm.orientedDensity I o σ x ≠ 0 → x ∈ U := fun x ↦
    Not.imp_symm fun hx ↦ Module.Density.ext fun b ↦ by simp [hσ x hx]
  exact ⟨Manifold.densityIntegrable_subtype_iff (ρ := DifferentialForm.orientedDensity I o σ) hU,
    Manifold.densityIntegral_subtype (ρ := DifferentialForm.orientedDensity I o σ) hU⟩

open Classical in
/-- **Restriction to a chart-measurable set**: an integrable density restricted to a set `V`
measurable in every chart is integrable, on the chart partition of the density. -/
theorem Manifold.DensityIntegrable.ite
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ₀) {V : Set M}
    (hV : ∀ x, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)) :
    Manifold.DensityIntegrable I (fun x ↦ if x ∈ V then ρ₀ x else 0) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := (Manifold.densityIntegrable_iff_exists_chartDensity I).1 hi
  have hread : ∀ c z, Manifold.chartDensity I (fun x ↦ if x ∈ V then ρ₀ x else 0) c z =
      if (extChartAt I c).symm z ∈ V then Manifold.chartDensity I ρ₀ c z else 0 :=
    fun c z ↦ by
      by_cases hz : (extChartAt I c).symm z ∈ V
      · rw [ite_eq_left hz]
        exact DFunLike.congr_fun (ite_eq_left hz) _
      · rw [ite_eq_right hz]
        exact (DFunLike.congr_fun (ite_eq_right hz) _).trans (Module.Density.zero_apply _)
  have hint' : ∀ c ∈ s, IntegrableOn
      (Manifold.chartDensity I (fun x ↦ if x ∈ V then ρ₀ x else 0) c)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun c hc ↦
    ((hint c hc).indicator (hV c)).congr_fun (fun z hz ↦ by
        rw [hread c z, indicator_apply]
        by_cases hzV : (extChartAt I c).symm z ∈ V
        · rw [ite_eq_left hzV, ite_eq_left ⟨hz.1, hzV⟩]
        · rw [ite_eq_right hzV, ite_eq_right fun h ↦ hzV h.2]) (hP.2.1 c hc)
  exact (Manifold.densityIntegrable_iff_exists_chartDensity I).2
    ⟨(s, P), hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (by simp only [h0, ite_self]))
        (N := ∅) (fun _ ↦ by simp), hint',
      Summable.of_nonneg_of_le (fun c ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun c ↦ setIntegral_mono_on (hint' c c.2).norm (hint c c.2).norm (hP.2.1 c c.2)
          fun z _ ↦ by
            rw [hread c z]
            split_ifs
            exacts [le_rfl, by simp]) hsum⟩

/-- **An integrable density restricts to an integrable density on every open subset.** -/
theorem Manifold.DensityIntegrable.subtype
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ₀) (U : TopologicalSpace.Opens M) :
    Manifold.DensityIntegrable I (fun x : U ↦ ρ₀ x) := by
  classical
  exact (congrArg (Manifold.DensityIntegrable I)
    (funext fun x : U ↦ ite_eq_left (t := ρ₀ x) (e := 0) x.2)).mp
      ((Manifold.densityIntegrable_subtype_iff (ρ := fun x ↦ if x ∈ U then ρ₀ x else 0)
        fun x h ↦ of_not_not fun hx ↦ h (ite_eq_right hx)).2
          (hi.ite I (IsOpen.measurableSet_extChartAt_target_inter I U.isOpen)))

/-- **A dominated density restricts with a dominating integrable density on an open subset**: the
restriction of the dominating density (`Manifold.DensityIntegrable.subtype`). -/
theorem Manifold.DensityIntegrable.exists_subtype_dominating
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ₀)
    (U : TopologicalSpace.Opens M) {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {σ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W' (Fin n)} {C : ℝ}
    (hdom : ∀ x b, ‖σ x b‖ ≤ C * ‖ρ₀ x b‖) :
    ∃ ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      Manifold.DensityIntegrable I ρ ∧ ∀ (x : U) b, ‖σ x b‖ ≤ C * ‖ρ x b‖ :=
  ⟨fun x ↦ ρ₀ x, hi.subtype I U, fun x ↦ hdom x⟩

end Domination
