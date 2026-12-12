/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityNaturality
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Inclusion

/-!
# Locality of the density integral

The density integral of a density `ρ` on `M` only sees the support of `ρ`. This file computes it
on an open subset containing the support, and in a single chart of the maximal atlas.

## Main statements

* `Manifold.densityIntegrable_subtype_iff`, `Manifold.densityIntegral_subtype`: a density with the
  `|det|` law supported in an open `U` has the same integrability and the same integral on the
  manifold `U` (`TopologicalSpace.Opens.instChartedSpace`) as on `M`, the manifold form of
  `MeasureTheory.integral_subtype`.
  `DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype` is
  the statement for top forms against an orientation.
* `Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas`: a density supported in the source
  of a chart `e` of the maximal atlas integrates over `(e.extend I).target` as its value on the
  chart frame of any basis `b`, against `b.addHaar`.
  `Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas` does the same through finitely
  many charts and weights, and `DifferentialForm.densityIntegral_orientedDensity_eq_sum_setIntegral`
  for an oriented top form on positively oriented charts.
* `Manifold.DensityIntegrable.exists_subtype_dominating`: a density dominated by an integrable one
  is dominated on `U` by an integrable density on `U`.

## Implementation notes

The integral is read on a chosen chart partition, and is independent of the choice under the
`|det|` law, which is why the statements ask for it. A chart partition of `U` is carried to `M` by
the inclusion (`Manifold.IsChartPartition.image_subtypeVal`); conversely the pieces of a chart
partition of `M` inside `U` are Lindelöf and are re-cut by countably many charts of `U`
(`Manifold.IsChartPartition.exists_subtype`). No separation or countability is asked of `M` or
`U`. The single-chart formula is naturality along the inverse chart, a partial diffeomorphism
(`Manifold.densityIntegral_comp_partialDiffeomorph_of_subset`). A dominating density need not obey
the `|det|` law, and `Manifold.DensityIntegrable.exists_abs_det_dominating` first replaces it by
one that does.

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
theorem Manifold.chartDensity_subtype [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x : U) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    Manifold.chartDensity I (fun y : U ↦ ρ y) x z = Manifold.chartDensity I ρ x z := by
  unfold Manifold.chartDensity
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
theorem Manifold.integrableOn_chartDensity_subtype_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    [MeasurableSpace E] (μ : Measure E) (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x : U)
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
    [MeasurableSpace E] (μ : Measure E) (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x : U)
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
    [Fact (finrank ℝ E = n)] (μ : Measure E) (ρ : Π x : M, (Fin n → TangentSpace I x) → W)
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ W] in
/-- The support of the restriction of a density to an open subset containing its support, carried
by the inclusion, is its support. -/
theorem Manifold.image_subtypeVal_support {m : ℕ} {ρ : Π x : M, (Fin m → TangentSpace I x) → W}
    (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Subtype.val '' {x : U | ρ x ≠ 0} = {x | ρ x ≠ 0} :=
  Subset.antisymm (image_subset_iff.2 fun _ hx ↦ hx) fun x hx ↦ ⟨⟨x, hρU x hx⟩, hx, rfl⟩

/-- **Integrability over an open subset**: a density with the `|det|` law supported in an open `U`
is integrable on the manifold `U` iff it is integrable on `M`. -/
theorem Manifold.densityIntegrable_subtype_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Manifold.DensityIntegrable I (fun x : U ↦ ρ x) ↔ Manifold.DensityIntegrable I ρ := by
  refine ⟨fun ⟨⟨s, P⟩, hP, hint, hsum⟩ ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨hint', hsum'⟩ := ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hP).1.1
      ⟨hint, hsum⟩)
    exact ⟨(_, _), (Manifold.image_subtypeVal_support hρU) ▸ hP.image_subtypeVal, hint', hsum'⟩
  · obtain ⟨t, Q, hQ⟩ := hi.choose_spec.1.exists_subtype (U := U)
    exact ⟨(t, Q), hQ, ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hQ).1.2
      ((Manifold.densityIntegrable_iff I hρ
        ((Manifold.image_subtypeVal_support hρU) ▸ hQ.image_subtypeVal)).1 hi)).1,
      ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hQ).1.2
      ((Manifold.densityIntegrable_iff I hρ
        ((Manifold.image_subtypeVal_support hρU) ▸ hQ.image_subtypeVal)).1 hi)).2⟩

/-- **The density integral over an open subset**: a density with the `|det|` law supported in an
open `U` has the same integral on the manifold `U` as on `M`. -/
theorem Manifold.densityIntegral_subtype [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Manifold.densityIntegral I (fun x : U ↦ ρ x) = Manifold.densityIntegral I ρ := by
  by_cases hi : Manifold.DensityIntegrable I (fun x : U ↦ ρ x)
  · rw [Manifold.densityIntegral_eq_tsum I hρ ((Manifold.densityIntegrable_subtype_iff hρ hρU).1 hi)
      ((Manifold.image_subtypeVal_support hρU) ▸ hi.choose_spec.1.image_subtypeVal),
      (Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hi.choose_spec.1).2,
      Manifold.densityIntegral_eq_tsum I (ρ := fun x : U ↦ ρ x) (fun x ↦ hρ x) hi
        hi.choose_spec.1]
  · unfold Manifold.densityIntegral
    rw [dite_eq_right hi, dite_eq_right ((Manifold.densityIntegrable_subtype_iff hρ hρU).not.1 hi)]

end Opens

section MaximalAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

open MeasureTheory Function

/-- **The density integral in one chart of the maximal atlas**: a density with the `|det|` law
supported in the source of a chart `e` of the maximal atlas integrates over the chart target as
its value on the chart frame of any basis `b`, against `b.addHaar`. -/
theorem Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (hs : {x | ρ x ≠ 0} ⊆ e.source) (b : Module.Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∫ y in (e.extend I).target,
      ρ ((e.extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I ((e.extend I).symm y) ∘ (e.extend I).symm) (range I) y) ∘
          ⇑b) ∂b.addHaar := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · rw [Manifold.densityIntegral_of_isEmpty, e.extend_target_eq_image_source,
      eq_empty_of_isEmpty e.source, image_empty, Measure.restrict_empty, integral_zero_measure]
  set Φ : PartialDiffeomorph I I H M 1 :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }
  set σ : Π z : H, (Fin n → TangentSpace I z) → W :=
    fun z v ↦ if z ∈ Φ.source then ρ (Φ z) (⇑(mfderiv I I Φ z) ∘ v) else 0
  calc Manifold.densityIntegral I ρ = Manifold.densityIntegral I σ :=
        (Manifold.densityIntegral_comp_partialDiffeomorph_of_subset one_ne_zero Φ hρ hs).symm
    _ = ∫ y in (extChartAt I (chartAt H x x)).target,
          Manifold.chartDensity I σ (chartAt H x x) y
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
        Manifold.densityIntegral_eq_setIntegral I
          (Manifold.comp_partialDiffeomorph_abs_det_smul one_ne_zero Φ hρ) fun z _ ↦ by
            simp [chartAt_self_eq]
    _ = ∫ y in range I, σ (I.symm y) (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
        rw [(by simp [chartAt_self_eq] : (extChartAt I (chartAt H x x)).target = range I)]
        refine setIntegral_congr_fun I.isClosed_range.measurableSet fun y _ ↦ ?_
        unfold Manifold.chartDensity
        exact congrArg (σ (I.symm y)) (funext fun i ↦
          tangentCoordChange_self (I := I) (mem_extChartAt_source (I.symm y)))
    _ = ∫ y in (e.extend I).target, σ (I.symm y)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero I.isClosed_range.measurableSet
          (f := fun y ↦ σ (I.symm y) (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))
          e.extend_target_subset_range fun y hy ↦ ite_eq_right fun h ↦ hy.2 (by
            rw [e.extend_target]
            exact ⟨h, hy.1⟩))
    _ = ∫ y in (e.extend I).target, σ (I.symm y) b ∂b.addHaar :=
        (Module.Basis.setIntegral_addHaar_eq_of_abs_det (ρ := fun y v ↦ σ (I.symm y) v)
          (fun y ↦ Manifold.comp_partialDiffeomorph_abs_det_smul one_ne_zero Φ hρ (I.symm y))
          _ b _).symm
    _ = _ := by
        refine setIntegral_congr_fun (by
          rw [e.extend_target]
          exact (e.open_target.preimage I.continuous_symm).measurableSet.inter
            I.isClosed_range.measurableSet) fun y hy ↦ ?_
        rw [e.extend_target] at hy
        refine (ite_eq_left hy.1).trans ?_
        rw [(Φ.mdifferentiableAt one_ne_zero hy.1).mfderiv, extChartAt_self_apply,
          I.right_inv hy.2]
        rfl

/-- **The density integral through finitely many charts**: weights supported in the chart
sources, summing to `1` where the density is nonzero and with integrable pieces, split the
integral into chart integrals against any basis. -/
theorem Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    {ι : Type*} (s : Finset ι) {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I 1 M) {χ : ι → M → ℝ}
    (hχ : ∀ i ∈ s, support (χ i) ⊆ (e i).source) (h1 : ∀ x, ρ x ≠ 0 → ∑ i ∈ s, χ i x = 1)
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I fun x b ↦ χ i x • ρ x b)
    (b : Module.Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∑ i ∈ s, ∫ y in ((e i).extend I).target,
      χ i (((e i).extend I).symm y) • ρ (((e i).extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
          (range I) y) ∘ ⇑b) ∂b.addHaar :=
  calc Manifold.densityIntegral I ρ =
        Manifold.densityIntegral I (fun x b ↦ ∑ i ∈ s, χ i x • ρ x b) :=
      congrArg (Manifold.densityIntegral I) (funext₂ fun x v ↦ by
        by_cases h : ρ x = 0
        · simp [h]
        · rw [← Finset.sum_smul, h1 x h, one_smul])
    _ = ∑ i ∈ s, Manifold.densityIntegral I (fun x b ↦ χ i x • ρ x b) :=
      (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I s
        (fun i x L v ↦ by rw [hρ, smul_comm]) hi).2
    _ = _ := Finset.sum_congr rfl fun i hi ↦
      Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas I
        (fun x L v ↦ by rw [hρ, smul_comm]) (he i hi)
        (fun x hx ↦ hχ i hi (mem_support.2 fun h0 ↦ hx (funext fun v ↦ by simp [h0]))) b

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
    (DifferentialForm.orientedDensity_comp I o σ) s he hχ
    (fun x hx ↦ h1 x fun h0 ↦ hx (funext fun v ↦ by
      simp [DifferentialForm.orientedDensity, h0]))
    (fun i hi' ↦ (congrArg (Manifold.DensityIntegrable I) (funext₂ fun x v ↦
      smul_comm ((o x).frameSign v) (χ i x) (σ x v))).mp (hi i hi')) b]
  refine Finset.sum_congr rfl fun i hi' ↦ setIntegral_congr_fun (by
    rw [(e i).extend_target]
    exact ((e i).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosed_range.measurableSet) fun y hy ↦ ?_
  by_cases h0 : χ i (((e i).extend I).symm y) = 0
  · rw [h0, zero_smul, zero_smul]
  · exact congrArg (χ i _ • ·) ((congrArg (· • _) (ho i hi' y hy h0)).trans (one_smul ℝ _))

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
    Not.imp_symm fun hx ↦ funext fun b ↦ by simp [DifferentialForm.orientedDensity, hσ x hx]
  exact ⟨Manifold.densityIntegrable_subtype_iff (ρ := DifferentialForm.orientedDensity I o σ)
      (DifferentialForm.orientedDensity_comp I o σ) hU,
    Manifold.densityIntegral_subtype (ρ := DifferentialForm.orientedDensity I o σ)
      (DifferentialForm.orientedDensity_comp I o σ) hU⟩

/-- **A dominating integrable density can be taken with the `|det|` law**, vanishing off a set `V`
measurable in every chart: it dominates on `V` every density with the `|det|` law that the given
one dominates. On each piece of a chart partition of the given density it reads it on the chart
frame and carries it to every frame by `|det|`. -/
theorem Manifold.DensityIntegrable.exists_abs_det_dominating
    {ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W} (hi : Manifold.DensityIntegrable I ρ₀)
    {V : Set M} (hV : ∀ x, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V))
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {σ : Π x : M, (Fin n → TangentSpace I x) → W'}
    (hσ : ∀ x (L : E →L[ℝ] E) b, σ x (⇑L ∘ b) = |L.det| • σ x b) {C : ℝ}
    (hdom : ∀ x b, ‖σ x b‖ ≤ C * ‖ρ₀ x b‖) :
    ∃ ρ : Π x : M, (Fin n → TangentSpace I x) → W,
      (∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) ∧
      Manifold.DensityIntegrable I ρ ∧ (∀ x ∉ V, ρ x = 0) ∧
      ∀ x ∈ V, ∀ b, ‖σ x b‖ ≤ C * ‖ρ x b‖ := by
  classical
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  choose F hF using (fun x ↦ by
      by_cases h : ∃ c ∈ s, x ∈ P c
      · obtain ⟨c, hc, hxc⟩ := h
        obtain ⟨Φ, hΦ⟩ := Manifold.isInvertible_tangentCoordChange I
          ⟨hP.2.2.1 c hc hxc, mem_extChartAt_source (I := I) x⟩
        refine ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).map Φ.toLinearEquiv,
          fun c' hc' hxc' ↦ funext fun i ↦ ?_⟩
        rw [← hP.2.2.2.1.elim_set hc hc' x hxc hxc', ← hΦ]
        rfl
      · exact ⟨finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n),
          fun c hc hxc ↦ absurd ⟨c, hc, hxc⟩ h⟩ :
    ∀ x : M, ∃ F : Module.Basis (Fin n) ℝ E, ∀ c ∈ s, x ∈ P c →
      (⇑(tangentCoordChange I c x x) ∘ ⇑(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n)) : Fin n → TangentSpace I x) = ⇑F)
  have hρ : ∀ x (L : E →L[ℝ] E) (b : Fin n → E),
      (if x ∈ V then |(F x).det (⇑L ∘ b)| • ρ₀ x (F x) else 0) =
        |L.det| • (if x ∈ V then |(F x).det b| • ρ₀ x (F x) else 0) := fun x L b ↦ by
    by_cases hx : x ∈ V
    · simp only [ite_eq_left hx, ← mul_smul, ← abs_mul]
      exact congrArg (fun r ↦ |r| • ρ₀ x (F x)) ((F x).det_comp (L : E →ₗ[ℝ] E) b)
    · simp only [ite_eq_right hx, smul_zero]
  have hread : ∀ c ∈ s, ∀ z ∈ (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c,
      Manifold.chartDensity I (fun x b ↦ if x ∈ V then |(F x).det b| • ρ₀ x (F x) else 0) c z =
        if (extChartAt I c).symm z ∈ V then Manifold.chartDensity I ρ₀ c z else 0 :=
    fun c hc z hz ↦ by
      simp only [Manifold.chartDensity, hF _ c hc hz.2, Module.Basis.det_self, abs_one,
        one_smul]
  have hint' : ∀ c ∈ s, IntegrableOn
      (Manifold.chartDensity I (fun x b ↦ if x ∈ V then |(F x).det b| • ρ₀ x (F x) else 0) c)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun c hc ↦
    ((hint c hc).indicator (hV c)).congr_fun (fun z hz ↦ by
        rw [hread c hc z hz, indicator_apply]
        by_cases hzV : (extChartAt I c).symm z ∈ V
        · rw [ite_eq_left hzV, ite_eq_left ⟨hz.1, hzV⟩]
        · rw [ite_eq_right hzV, ite_eq_right fun h ↦ hzV h.2]) (hP.2.1 c hc)
  refine ⟨fun x b ↦ if x ∈ V then |(F x).det b| • ρ₀ x (F x) else 0, hρ,
    ⟨(s, P), hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (funext fun b ↦ by
        beta_reduce
        split_ifs
        exacts [(congrArg (fun g ↦ |(F x).det b| • g (F x)) h0).trans (smul_zero _), rfl]))
      (N := ∅) (fun _ ↦ by simp), hint',
      Summable.of_nonneg_of_le (fun c ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun c ↦ setIntegral_mono_on (hint' c c.2).norm (hint c c.2).norm (hP.2.1 c c.2)
          fun z hz ↦ by
            rw [hread c c.2 z hz]
            split_ifs
            exacts [le_rfl, by simp]) hsum⟩,
    fun x hx ↦ funext fun b ↦ ite_eq_right hx, fun x hx b ↦ ?_⟩
  obtain ⟨L, rfl⟩ : ∃ L : E →L[ℝ] E, ⇑L ∘ ⇑(F x) = b :=
    ⟨LinearMap.toContinuousLinearMap ((F x).constr ℝ b), funext fun i ↦
      (F x).constr_basis ℝ b i⟩
  calc ‖σ x (⇑L ∘ ⇑(F x))‖ = ‖|L.det| • σ x (F x)‖ := congrArg norm (hσ x L (F x))
    _ ≤ |L.det| * (C * ‖ρ₀ x (F x)‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left (hdom x _) (abs_nonneg _)
    _ = C * ‖|L.det| • ρ₀ x (F x)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_abs, mul_left_comm]
    _ = C * ‖if x ∈ V then |(F x).det (⇑L ∘ ⇑(F x))| • ρ₀ x (F x) else 0‖ :=
      congrArg (fun w ↦ C * ‖w‖) ((hρ x L (F x)).trans (by
        rw [ite_eq_left hx, Module.Basis.det_self, abs_one, one_smul])).symm

/-- **A dominated density restricts with a dominating integrable density on an open subset**,
for a dominating density without the `|det|` law. -/
theorem Manifold.DensityIntegrable.exists_subtype_dominating
    {ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W} (hi : Manifold.DensityIntegrable I ρ₀)
    (U : TopologicalSpace.Opens M) {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {σ : Π x : M, (Fin n → TangentSpace I x) → W'}
    (hσ : ∀ x (L : E →L[ℝ] E) b, σ x (⇑L ∘ b) = |L.det| • σ x b) {C : ℝ}
    (hdom : ∀ x b, ‖σ x b‖ ≤ C * ‖ρ₀ x b‖) :
    ∃ ρ : Π x : U, (Fin n → TangentSpace I x) → W, Manifold.DensityIntegrable I ρ ∧
      ∀ (x : U) b, ‖σ x b‖ ≤ C * ‖ρ x b‖ := by
  obtain ⟨ρ, hρ, hiρ, h0, hd⟩ := hi.exists_abs_det_dominating I
    (IsOpen.measurableSet_extChartAt_target_inter I U.isOpen) hσ hdom
  exact ⟨fun x ↦ ρ x, (Manifold.densityIntegrable_subtype_iff hρ fun x ↦
    Not.imp_symm (h0 x)).2 hiρ, fun x ↦ hd x x.2⟩

end Domination
