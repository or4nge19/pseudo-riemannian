/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.ContMDiffTransitions.LocalDiffeomorph
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Defs
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.ChartReading
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Inclusion
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
-- `Diffeomorph.toPartialDiffeomorph` (`univ` source and target) has no exposed body or API
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The measure of a density

A density `ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι` on a real manifold carries a
positive measure (Bourbaki, *Variétés* 10.1.6), `Manifold.densityMeasure`: the supremum of its
chart measures, the images of `‖ρ (b)‖ₑ · b.addHaar` read in the charts on the chart frames of the
bases `b` of the model. Its integral `Manifold.densityIntegral` integrates the direction
`Module.Density.unit` of `ρ` against that measure (10.4.3, the polar decomposition). The
definitions are in `PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Defs`; this
file proves what pins them down and moves them across charts and maps.

## Main statements

* `Manifold.chartMeasure_eq`, `Manifold.chartMeasure_restrict_eq`: a chart measure does not depend
  on the basis, and two of them agree on the common chart domain.
* `Manifold.restrict_densityMeasure`: in every chart the measure is the chart measure, on every
  manifold; `Manifold.eq_densityMeasure`: it is the only such measure on a Lindelöf manifold;
  `Manifold.eq_restrict_densityMeasure`: locally, on a Lindelöf part.
* `Manifold.densityMeasure_eq_zero_iff`, `Manifold.isLocallyFiniteMeasure_densityMeasure`: zero
  exactly for a density vanishing almost everywhere in the charts, if it is measurable there;
  locally finite for a density continuous at the chart centres.
* `Manifold.map_restrict_densityMeasure`: naturality under every partial diffeomorphism of class
  `m ≠ 0`; `Manifold.map_densityMeasure_diffeomorph`, `Manifold.map_subtypeVal_densityMeasure`,
  `Manifold.map_symm_densityMeasure_of_mem_maximalAtlas` for diffeomorphisms, open subsets and the
  charts of the maximal atlas.
* `Manifold.exists_countable_ae_mem_biUnion_source`: a finite density measure lives on countably
  many chart domains, whatever the atlas.
* `Manifold.densityIntegrable_iff_chartMeasurable`, `Manifold.densityIntegral_eq_integral_unit`,
  `Manifold.densityIntegral_eq_tsum_chartValue`: integrability is measurability in the charts and
  a finite measure; the integral is the integral of the direction, and every chart partition of
  the support and every basis of the model compute it.
* `Manifold.densityMeasure_smulRight`, `Manifold.densityIntegrable_smulRight_iff`,
  `Manifold.densityIntegral_smulRight`: for a real density `σ` measurable in the charts, the
  measure of `f • σ` is `‖f‖ₑ` times the measure of `σ`, `f • σ` is integrable exactly when `f` is
  integrable for that measure, and for `σ ≥ 0` the integral of `f • σ` is `∫ f`; for `σ` of finite
  measure no measurability of `f` is asked
  (`Manifold.densityIntegral_smulRight_of_isFiniteMeasure`).
  `Manifold.exists_eq_smulRight` writes every density vanishing where `σ` does as `f • σ`.
* `Manifold.withDensityᵥ_unit_univ`, `Manifold.variation_withDensityᵥ_unit`: the vector measure
  of an integrable density (10.4.3), its direction with density with respect to its measure, has
  mass the integral and total variation the measure.

## Implementation notes

The file is over `ℝ`: chart measures are moved between charts and across maps by Mathlib's change
of variables `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`, which is real.
Bourbaki states 10.1.6 over every locally compact field; the general case needs that change of
variables over a locally compact field. The supremum is taken in the complete lattice of measures,
so `M` need not be Hausdorff or second countable, the model may have corners, and the frames may be
indexed by any finite type `ι`; when the model has no basis indexed by `ι` the measure is `0`. No
statement here asks separation or completeness of `W`, and only uniqueness asks a Lindelöf
manifold: the integral against the measure is the sum of chart integrals over every countable
chart partition of the support on every manifold (`Manifold.densityIntegral_eq_tsum_chartValue`),
because a finite density measure lives on countably many chart domains.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.6, 10.4.3.
-/

@[expose] public section

open Set MeasureTheory Module Function
open scoped Manifold ENNReal Topology

noncomputable section

namespace MeasureTheory.Measure

variable {α ι : Type*} {_ : MeasurableSpace α}

/-- Measures `μ i`, each carried by a measurable set `S i`, that agree on the overlaps are the
restrictions of their supremum. No countability is asked. -/
theorem restrict_iSup_eq_of_restrict_eq {μ : ι → Measure α} {S : ι → Set α}
    (hS : ∀ i, MeasurableSet (S i)) (hμ : ∀ i, (μ i).restrict (S i) = μ i)
    (h : ∀ i j, (μ i).restrict (S j) = (μ j).restrict (S i)) (j : ι) :
    (⨆ i, μ i).restrict (S j) = μ j := by
  refine le_antisymm ?_ ((hμ j).symm.le.trans (restrict_mono subset_rfl (le_iSup μ j)))
  have hle : (⨆ i, μ i) ≤ μ j + (⨆ i, μ i).restrict (S j)ᶜ := iSup_le fun i ↦
    (restrict_add_restrict_compl (μ := μ i) (hS j)).symm.le.trans
      (add_le_add ((h i j).trans_le restrict_le_self) (restrict_mono subset_rfl (le_iSup μ i)))
  refine (restrict_mono subset_rfl hle).trans_eq ?_
  rw [restrict_add, hμ j, restrict_restrict (hS j), inter_compl_self, restrict_empty, add_zero]

/-- Restriction to a measurable set commutes with suprema of measures. -/
theorem restrict_iSup {μ : ι → Measure α} {s : Set α} (hs : MeasurableSet s) :
    (⨆ i, μ i).restrict s = ⨆ i, (μ i).restrict s := by
  refine le_antisymm ?_ (iSup_le fun i ↦ restrict_mono subset_rfl (le_iSup μ i))
  have hle : (⨆ i, μ i) ≤ (⨆ i, (μ i).restrict s) + (⨆ i, μ i).restrict sᶜ := iSup_le fun i ↦
    (restrict_add_restrict_compl (μ := μ i) hs).symm.le.trans
      (add_le_add (le_iSup (fun i ↦ (μ i).restrict s) i) (restrict_mono subset_rfl (le_iSup μ i)))
  refine (restrict_mono subset_rfl hle).trans ?_
  rw [restrict_add, restrict_restrict hs, inter_compl_self, restrict_empty, add_zero]
  exact restrict_le_self

/-- A supremum of measures vanishes on a measurable set exactly when each of them does. -/
theorem iSup_apply_eq_zero_iff {μ : ι → Measure α} {s : Set α} (hs : MeasurableSet s) :
    (⨆ i, μ i) s = 0 ↔ ∀ i, μ i s = 0 := by
  refine ⟨fun h i ↦ nonpos_iff_eq_zero.1 ((le_iff'.1 (le_iSup μ i) s).trans_eq h), fun h ↦ ?_⟩
  have hle : (⨆ i, μ i) ≤ (⨆ i, μ i).restrict sᶜ := iSup_le fun i ↦
    (restrict_eq_self_of_ae_mem (s := sᶜ) (μ := μ i)
      (ae_iff.2 (by simp only [mem_compl_iff, not_not, ofPred_mem_eq]; exact h i))).symm.le.trans
      (restrict_mono subset_rfl (le_iSup μ i))
  refine nonpos_iff_eq_zero.1 ((le_iff'.1 hle s).trans_eq ?_)
  rw [restrict_apply hs, inter_compl_self, measure_empty]

/-- **A finite supremum of measures carried by measurable sets is carried by countably many of
them.** -/
theorem exists_countable_ae_mem_biUnion_of_iSup {μ : ι → Measure α} {S : ι → Set α}
    (hS : ∀ i, MeasurableSet (S i)) (hμ : ∀ i, (μ i).restrict (S i) = μ i)
    (hfin : (⨆ i, μ i) univ ≠ ∞) :
    ∃ t : Set ι, t.Countable ∧ ∀ᵐ x ∂(⨆ i, μ i), x ∈ ⋃ i ∈ t, S i := by
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sSup
    (S := (fun t : Set ι ↦ (⨆ i, μ i) (⋃ i ∈ t, S i)) '' {t | t.Countable})
    ⟨_, ∅, countable_empty, rfl⟩ (OrderTop.bddAbove _)
  choose t ht htu using hmem
  have hTc : (⋃ n, t n).Countable := countable_iUnion ht
  have hVm : MeasurableSet (⋃ i ∈ ⋃ n, t n, S i) := MeasurableSet.biUnion hTc fun i _ ↦ hS i
  have hVne : (⨆ i, μ i) (⋃ i ∈ ⋃ n, t n, S i) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  have hmax : ∀ t' : Set ι, t'.Countable →
      (⨆ i, μ i) (⋃ i ∈ t', S i) ≤ (⨆ i, μ i) (⋃ i ∈ ⋃ n, t n, S i) := fun t' ht' ↦
    (le_csSup (s := (fun t : Set ι ↦ (⨆ i, μ i) (⋃ i ∈ t, S i)) '' {t | t.Countable})
      (OrderTop.bddAbove _) ⟨t', ht', rfl⟩).trans (le_of_tendsto' hu fun n ↦ by
      rw [← htu n]
      exact measure_mono (biUnion_subset_biUnion_left (subset_iUnion t n)))
  have hnull : ∀ j, (⨆ i, μ i) (S j \ ⋃ i ∈ ⋃ n, t n, S i) = 0 := fun j ↦ by
    have h := hmax (insert j (⋃ n, t n)) (hTc.insert j)
    rw [biUnion_insert, union_comm, ← union_sdiff_self,
      measure_union disjoint_sdiff_right ((hS j).diff hVm)] at h
    exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hVne (by rwa [add_zero]))
  have hle : (⨆ i, μ i) ≤ (⨆ i, μ i).restrict (⋃ i ∈ ⋃ n, t n, S i) :=
    iSup_le fun j ↦ le_iff.2 fun A hA ↦
      calc μ j A = μ j (A ∩ S j) := by rw [← restrict_apply hA, hμ j]
        _ ≤ μ j (A ∩ (⋃ i ∈ ⋃ n, t n, S i) ∪ S j \ ⋃ i ∈ ⋃ n, t n, S i) :=
          measure_mono fun x hx ↦ by
            by_cases h : x ∈ ⋃ i ∈ ⋃ n, t n, S i
            exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨hx.2, h⟩]
        _ ≤ μ j (A ∩ ⋃ i ∈ ⋃ n, t n, S i) + μ j (S j \ ⋃ i ∈ ⋃ n, t n, S i) :=
          measure_union_le _ _
        _ ≤ (⨆ i, μ i) (A ∩ ⋃ i ∈ ⋃ n, t n, S i) +
            (⨆ i, μ i) (S j \ ⋃ i ∈ ⋃ n, t n, S i) :=
          add_le_add (le_iff'.1 (le_iSup μ j) _) (le_iff'.1 (le_iSup μ j) _)
        _ = (⨆ i, μ i).restrict (⋃ i ∈ ⋃ n, t n, S i) A := by
          rw [hnull j, add_zero, restrict_apply hA]
  have h0 : (⨆ i, μ i) (⋃ i ∈ ⋃ n, t n, S i)ᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((le_iff'.1 hle _).trans_eq (by
      rw [restrict_apply hVm.compl, compl_inter_self, measure_empty]))
  exact ⟨⋃ n, t n, hTc, mem_ae_iff.2 h0⟩

end MeasureTheory.Measure

namespace MeasureTheory

variable {α : Type*} {_ : MeasurableSpace α}

/-- `MeasureTheory.Measure.withDensity` is monotone in the measure. -/
theorem withDensity_mono_measure {μ ν : Measure α} (h : μ ≤ ν) (f : α → ℝ≥0∞) :
    μ.withDensity f ≤ ν.withDensity f :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl

/-- `MeasureTheory.aestronglyMeasurable_withDensity_iff` for the norm of a real function of any
sign, almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_withDensity_eNorm_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {s : α → ℝ} (hs : AEStronglyMeasurable s μ) {g : α → F} :
    AEStronglyMeasurable g (μ.withDensity fun x ↦ ‖s x‖ₑ) ↔
      AEStronglyMeasurable (fun x ↦ s x • g x) μ := by
  have ht := hs.stronglyMeasurable_mk.measurable
  have hw : μ.withDensity (fun x ↦ ‖s x‖ₑ) = μ.withDensity fun x ↦ ‖hs.mk s x‖ₑ :=
    withDensity_congr_ae (hs.ae_eq_mk.mono fun x hx ↦ by simp only [hx])
  rw [hw]
  refine (aestronglyMeasurable_withDensity_iff ht.nnNorm).trans ⟨fun h ↦
    ((ht.mul ht.norm.inv).aestronglyMeasurable.smul h).congr ?_, fun h ↦ ?_⟩
  · filter_upwards [hs.ae_eq_mk] with x hx
    by_cases h0 : hs.mk s x = 0
    · simp [hx, h0]
    · simp only [Pi.smul_apply', Pi.mul_apply, Pi.inv_apply]
      rw [smul_smul, coe_nnNorm, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one, hx]
  have h' : AEStronglyMeasurable (fun x ↦ hs.mk s x • g x) μ :=
    h.congr (hs.ae_eq_mk.mono fun x hx ↦ by simp only [hx])
  refine ((ht.norm.mul ht.inv).aestronglyMeasurable.smul h').congr (ae_of_all _ fun x ↦ ?_)
  by_cases h0 : hs.mk s x = 0
  · simp [h0]
  · simp only [Pi.smul_apply', Pi.mul_apply, Pi.inv_apply]
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ h0, mul_one, coe_nnNorm]

end MeasureTheory

/-- A function continuous on a measurable set `s` pulls a measurable set back to a measurable
part of `s`. -/
theorem ContinuousOn.measurableSet_inter_preimage {β γ : Type*} [TopologicalSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [TopologicalSpace γ] [MeasurableSpace γ]
    [BorelSpace γ] {f : β → γ} {s : Set β} {t : Set γ} (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have h := hs.subtype_image (hf.domRestrict.measurable ht)
  rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The target of a chart is measurable in the model. -/
theorem measurableSet_extChartAt_target (x : M) : MeasurableSet (extChartAt I x).target := by
  simpa only [preimage_univ, inter_univ] using isOpen_univ.measurableSet_extChartAt_target_inter I x

/-- The reading in a chart of a measurable set is measurable in the model. -/
theorem measurableSet_extChartAt_target_inter_preimage_of_measurableSet [MeasurableSpace M]
    [BorelSpace M] (x : M) {A : Set M} (hA : MeasurableSet A) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) :=
  (continuousOn_extChartAt_symm x).measurableSet_inter_preimage
    (measurableSet_extChartAt_target I x) hA

/-- A set inside a chart domain whose reading in the chart is measurable is measurable. -/
theorem measurableSet_of_subset_source [MeasurableSpace M] [BorelSpace M] {x : M} {B : Set M}
    (hB : B ⊆ (extChartAt I x).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' B)) :
    MeasurableSet B := by
  have h : B = (extChartAt I x).source ∩ extChartAt I x ⁻¹'
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' B) := by
    ext p
    refine ⟨fun hp ↦ ⟨hB hp, (extChartAt I x).map_source (hB hp), ?_⟩, fun ⟨hs, _, hp⟩ ↦ ?_⟩
    · rw [mem_preimage, (extChartAt I x).left_inv (hB hp)]
      exact hp
    · rwa [mem_preimage, (extChartAt I x).left_inv hs] at hp
  rw [h]
  exact (continuousOn_extChartAt x).measurableSet_inter_preimage
    (isOpen_extChartAt_source x).measurableSet hm

/-- The inverse of a chart carries a measure on its target to a measure on the chart domain, for
which the chart is almost everywhere measurable and brings it back. -/
theorem map_map_extChartAt_symm [MeasurableSpace M] [BorelSpace M] {x : M} {μ : Measure E}
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target) :
    (∀ᵐ p ∂μ.map (extChartAt I x).symm, p ∈ (extChartAt I x).source) ∧
      AEMeasurable (extChartAt I x) (μ.map (extChartAt I x).symm) ∧
        (μ.map (extChartAt I x).symm).map (extChartAt I x) = μ := by
  have hsymm : AEMeasurable (extChartAt I x).symm μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact (continuousOn_extChartAt_symm x).aemeasurable (measurableSet_extChartAt_target I x)
  have hsrc : ∀ᵐ p ∂μ.map (extChartAt I x).symm, p ∈ (extChartAt I x).source :=
    (ae_map_iff hsymm (isOpen_extChartAt_source x).measurableSet).2
      (hμ.mono fun _ hy ↦ (extChartAt I x).map_target hy)
  have hext : AEMeasurable (extChartAt I x) (μ.map (extChartAt I x).symm) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hsrc]
    exact (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  refine ⟨hsrc, hext, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hext hsymm, Measure.map_congr
    (f := extChartAt I x ∘ (extChartAt I x).symm) (g := id)
    (hμ.mono fun _ hy ↦ (extChartAt I x).right_inv hy), Measure.map_id]

/-- A function on `M` whose reading in the chart at `x` is almost everywhere strongly measurable,
for a measure carried by the target, is almost everywhere strongly measurable for the image of
that measure. -/
theorem aestronglyMeasurable_map_extChartAt_symm [MeasurableSpace M] [BorelSpace M]
    {F : Type*} [TopologicalSpace F] {x : M} {μ : Measure E}
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target) {f : M → F}
    (hf : AEStronglyMeasurable (f ∘ (extChartAt I x).symm) μ) :
    AEStronglyMeasurable f (μ.map (extChartAt I x).symm) := by
  obtain ⟨hsrc, hext, hmap⟩ := map_map_extChartAt_symm I hμ
  have hf' : AEStronglyMeasurable (f ∘ (extChartAt I x).symm)
      ((μ.map (extChartAt I x).symm).map (extChartAt I x)) := by
    rwa [hmap]
  refine (hf'.comp_aemeasurable hext).congr ?_
  filter_upwards [hsrc] with p hp
  rw [comp_apply, comp_apply, (extChartAt I x).left_inv hp]

/-- A property of the points named by the chart at `x`, almost everywhere for a measure carried by
the target, holds almost everywhere for the image of that measure. -/
theorem ae_map_extChartAt_symm [MeasurableSpace M] [BorelSpace M] {x : M} {μ : Measure E}
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target) {p : M → Prop}
    (h : ∀ᵐ y ∂μ, p ((extChartAt I x).symm y)) : ∀ᵐ z ∂μ.map (extChartAt I x).symm, p z := by
  obtain ⟨hsrc, hext, hmap⟩ := map_map_extChartAt_symm I hμ
  filter_upwards [hsrc, ae_of_ae_map hext (by rwa [hmap])] with z hz hp
  rwa [(extChartAt I x).left_inv hz] at hp

variable [IsManifold I 1 M] {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W]

variable {I}

section Measure

variable [MeasurableSpace M] [Module ℝ W] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}

theorem chartMeasure_le_densityMeasure (x₀ : M) (b : Basis ι ℝ E) :
    chartMeasure I ρ x₀ b ≤ densityMeasure I ρ :=
  le_iSup₂ (f := fun x₀ b ↦ chartMeasure I ρ x₀ b) x₀ b

theorem densityMeasure_le_iff {μ : Measure M} :
    densityMeasure I ρ ≤ μ ↔ ∀ (x₀ : M) (b : Basis ι ℝ E), chartMeasure I ρ x₀ b ≤ μ :=
  iSup₂_le_iff

omit [IsManifold I 1 M] in
theorem aemeasurable_extChartAt_symm [BorelSpace M] (x₀ : M) (b : Basis ι ℝ E) (g : E → ℝ≥0∞) :
    AEMeasurable (extChartAt I x₀).symm
      ((b.addHaar.restrict (extChartAt I x₀).target).withDensity g) :=
  ((continuousOn_extChartAt_symm x₀).aemeasurable
    (measurableSet_extChartAt_target I x₀)).mono_ac (withDensity_absolutelyContinuous _ _)

/-- A chart measure lives on the domain of its chart. -/
theorem restrict_chartMeasure_source [BorelSpace M] (x₀ : M) (b : Basis ι ℝ E) :
    (chartMeasure I ρ x₀ b).restrict (extChartAt I x₀).source = chartMeasure I ρ x₀ b := by
  refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff (p := (· ∈ (extChartAt I x₀).source))
    (aemeasurable_extChartAt_symm x₀ b _) (isOpen_extChartAt_source x₀).measurableSet).2 ?_)
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target I x₀)] with y hy
  exact (extChartAt I x₀).map_target hy

/-- A chart measure on a measurable set `A`: the integral of `‖ρ (b)‖ₑ` over the reading of `A`
in the chart. -/
theorem chartMeasure_apply [BorelSpace M] (x₀ : M) (b : Basis ι ℝ E) {A : Set M}
    (hA : MeasurableSet A) :
    chartMeasure I ρ x₀ b A = ∫⁻ y in (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' A,
      ‖chartValue I ρ x₀ b y‖ₑ ∂b.addHaar := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  rw [chartMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_extChartAt_symm x₀ b _) hA,
    withDensity_apply', Measure.restrict_restrict' (measurableSet_extChartAt_target I x₀),
    inter_comm]

/-- A density measurable in the chart at `x₀` has chart measure `0` exactly when it vanishes almost
everywhere in that chart. -/
theorem chartMeasure_eq_zero_iff [BorelSpace M] {x₀ : M} {b : Basis ι ℝ E}
    (hρ : AEStronglyMeasurable (chartValue I ρ x₀ b)
      (b.addHaar.restrict (extChartAt I x₀).target)) :
    chartMeasure I ρ x₀ b = 0 ↔
      chartValue I ρ x₀ b =ᵐ[b.addHaar.restrict (extChartAt I x₀).target] 0 := by
  rw [chartMeasure, Measure.map_eq_zero_iff (aemeasurable_extChartAt_symm x₀ b _),
    withDensity_eq_zero_iff hρ.eNorm]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun y ↦ eNorm_eq_zero)

/-- **A density measurable in the charts has measure `0` exactly when it vanishes almost
everywhere in every chart.** Without measurability the measure can vanish for a density that does
not: `MeasureTheory.Measure.withDensity` takes a lower integral. -/
theorem densityMeasure_eq_zero_iff [BorelSpace M] (hρ : ChartMeasurable I ρ) :
    densityMeasure I ρ = 0 ↔ ∀ (x₀ : M) (b : Basis ι ℝ E),
      chartValue I ρ x₀ b =ᵐ[b.addHaar.restrict (extChartAt I x₀).target] 0 :=
  ⟨fun h x₀ b ↦ (chartMeasure_eq_zero_iff (hρ x₀ b)).1
      (le_antisymm (h ▸ chartMeasure_le_densityMeasure x₀ b) (Measure.zero_le _)),
    fun h ↦ le_antisymm (densityMeasure_le_iff.2 fun x₀ b ↦
      ((chartMeasure_eq_zero_iff (hρ x₀ b)).2 (h x₀ b)).le) (Measure.zero_le _)⟩

/-- Densities that agree on a measurable set have chart measures that agree there. -/
theorem restrict_chartMeasure_congr [BorelSpace M]
    {ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {O : Set M}
    (hO : MeasurableSet O) (h : ∀ x ∈ O, ρ x = ρ' x) (x₀ : M) (b : Basis ι ℝ E) :
    (chartMeasure I ρ x₀ b).restrict O = (chartMeasure I ρ' x₀ b).restrict O := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, chartMeasure_apply x₀ b (hA.inter hO),
    chartMeasure_apply x₀ b (hA.inter hO)]
  refine setLIntegral_congr_fun
    (measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x₀ (hA.inter hO))
    fun y hy ↦ ?_
  rw [chartValue, chartValue, h _ hy.2.2]

/-- **Locality**: densities that agree on a measurable set have measures that agree there. -/
theorem restrict_densityMeasure_congr [BorelSpace M]
    {ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {O : Set M}
    (hO : MeasurableSet O) (h : ∀ x ∈ O, ρ x = ρ' x) :
    (densityMeasure I ρ).restrict O = (densityMeasure I ρ').restrict O := by
  simp only [densityMeasure, Measure.restrict_iSup hO, restrict_chartMeasure_congr hO h]

/-- **Integrability of a density** for any Borel structure on `M`: measurability in the charts
and a finite measure. -/
theorem densityIntegrable_iff_chartMeasurable [BorelSpace M] :
    DensityIntegrable I ρ ↔ ChartMeasurable I ρ ∧ IsFiniteMeasure (densityMeasure I ρ) := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  exact Iff.rfl

/-- The measure of a density vanishes on a measurable set exactly when every chart measure does. -/
theorem densityMeasure_apply_eq_zero_iff {Z : Set M} (hZ : MeasurableSet Z) :
    densityMeasure I ρ Z = 0 ↔ ∀ (x₀ : M) (b : Basis ι ℝ E), chartMeasure I ρ x₀ b Z = 0 := by
  simp only [densityMeasure, Measure.iSup_apply_eq_zero_iff hZ]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] in
/-- A density whose reading on the chart frame of a basis vanishes at a point of the target
vanishes at the point the chart names. -/
theorem eq_zero_of_chartValue_eq_zero {x : M} {y : E} (hy : y ∈ (extChartAt I x).target)
    (b : Basis ι ℝ E) (h : chartValue I ρ x b y = 0) : ρ ((extChartAt I x).symm y) = 0 := by
  classical
  obtain ⟨e, he⟩ := Manifold.isInvertible_tangentCoordChange I
    ⟨(extChartAt I x).map_target hy, mem_extChartAt_source ((extChartAt I x).symm y)⟩
  have hF : ⇑(b.map e.toLinearEquiv) = ⇑(tangentCoordChange I x ((extChartAt I x).symm y)
      ((extChartAt I x).symm y)) ∘ ⇑b := funext fun i ↦ by
    rw [Basis.map_apply, comp_apply, ← he]
    rfl
  exact (Module.Density.eq_zero_iff_apply_basis_eq_zero (b.map e.toLinearEquiv)).2
    (by rw [hF]; exact h)

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [MeasurableSpace M] in
/-- The zero density reads `0` in every chart. -/
theorem chartValue_zero (x₀ : M) (b : ι → E) :
    chartValue I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) x₀ b = 0 :=
  funext fun _ ↦ Module.Density.zero_apply _

/-- The zero density has chart measures `0`. -/
theorem chartMeasure_zero (x₀ : M) (b : Basis ι ℝ E) :
    chartMeasure I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) x₀ b = 0 := by
  simp only [chartMeasure, chartValue_zero, Pi.zero_apply, eNorm_zero, ← Pi.zero_def,
    withDensity_zero, Measure.map_zero]

/-- The zero density has measure `0`. -/
theorem densityMeasure_zero :
    densityMeasure I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) = 0 :=
  le_antisymm (densityMeasure_le_iff.2 fun x₀ b ↦ (chartMeasure_zero x₀ b).le)
    (Measure.zero_le _)

omit [MeasurableSpace M] in
/-- The zero density is measurable in the charts. -/
theorem chartMeasurable_zero :
    ChartMeasurable I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) := fun x₀ b ↦ by
  rw [chartValue_zero]
  exact aestronglyMeasurable_const

/-- Densities that agree off a set that is Haar-null in every chart have the same chart
measures. -/
theorem chartMeasure_congr [FiniteDimensional ℝ E]
    {ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) (x₀ : M) (b : Basis ι ℝ E) :
    chartMeasure I ρ x₀ b = chartMeasure I ρ' x₀ b := by
  refine congrArg (Measure.map _) (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target I x₀),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (Measure.absolutelyContinuous_isAddHaarMeasure b.addHaar Measure.addHaar (hN x₀)))]
    with y hy hyN
  rw [chartValue, chartValue, h _ fun hn ↦ hyN ⟨hy, hn⟩]

/-- Densities that agree off a set that is Haar-null in every chart have the same measure. -/
theorem densityMeasure_congr [FiniteDimensional ℝ E]
    {ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) : densityMeasure I ρ = densityMeasure I ρ' := by
  simp only [densityMeasure, chartMeasure_congr hN h]

omit [MeasurableSpace M] in
/-- Measurability in the charts does not see a set that is Haar-null in every chart. -/
theorem ChartMeasurable.congr [FiniteDimensional ℝ E]
    {ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hρ : ChartMeasurable I ρ)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) : ChartMeasurable I ρ' := fun x₀ b ↦ by
  refine (hρ x₀ b).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target I x₀),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (Measure.absolutelyContinuous_isAddHaarMeasure b.addHaar Measure.addHaar (hN x₀)))]
    with y hy hyN
  rw [chartValue, chartValue, h _ fun hn ↦ hyN ⟨hy, hn⟩]

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [MeasurableSpace M] in
/-- The negative of a density reads as the negative in every chart. -/
theorem chartValue_neg (x₀ : M) (b : ι → E) :
    chartValue I (-ρ) x₀ b = -chartValue I ρ x₀ b :=
  funext fun _ ↦ Module.Density.neg_apply _ _

/-- A density and its negative have the same chart measures. -/
theorem chartMeasure_neg (x₀ : M) (b : Basis ι ℝ E) :
    chartMeasure I (-ρ) x₀ b = chartMeasure I ρ x₀ b := by
  simp only [chartMeasure, chartValue_neg, Pi.neg_apply, eNorm_neg]

/-- A density and its negative have the same measure. -/
theorem densityMeasure_neg : densityMeasure I (-ρ) = densityMeasure I ρ := by
  simp only [densityMeasure, chartMeasure_neg]

omit [MeasurableSpace M] in
/-- The negative of a density measurable in the charts is measurable in the charts. -/
theorem ChartMeasurable.neg (hρ : ChartMeasurable I ρ) : ChartMeasurable I (-ρ) := fun x₀ b ↦ by
  rw [chartValue_neg]
  exact (hρ x₀ b).neg

/-- A density bounded by a multiple `C` of another has at most `C` times its measure. -/
theorem densityMeasure_le_smul_of_norm_le [BorelSpace M]
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {C : ℝ}
    (hdom : ∀ x b, ‖ρ x b‖ ≤ C * ‖ρ₀ x b‖) :
    densityMeasure I ρ ≤ C.toNNReal • densityMeasure I ρ₀ := by
  refine densityMeasure_le_iff.2 fun x₀ b ↦ ?_
  have hpt : ∀ y, ‖chartValue I ρ x₀ b y‖ₑ ≤ (C.toNNReal : ℝ≥0∞) * ‖chartValue I ρ₀ x₀ b y‖ₑ :=
    fun y ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_mul
        C.toNNReal.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal ((hdom _ _).trans (mul_le_mul_of_nonneg_right
        (Real.le_coe_toNNReal C) (norm_nonneg _)))
  calc chartMeasure I ρ x₀ b
      ≤ ((b.addHaar.restrict (extChartAt I x₀).target).withDensity
          ((C.toNNReal : ℝ≥0∞) • fun y ↦ ‖chartValue I ρ₀ x₀ b y‖ₑ)).map (extChartAt I x₀).symm :=
        Measure.map_mono_of_aemeasurable (withDensity_mono (Filter.Eventually.of_forall hpt))
          (aemeasurable_extChartAt_symm x₀ b _)
    _ = C.toNNReal • chartMeasure I ρ₀ x₀ b := by
        rw [withDensity_smul' _ _ ENNReal.coe_ne_top, Measure.map_smul, chartMeasure,
          ENNReal.smul_def]
        exact aemeasurable_extChartAt_symm x₀ b _
    _ ≤ C.toNNReal • densityMeasure I ρ₀ :=
        Measure.le_iff'.2 fun s ↦ by
          simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
          gcongr
          exact chartMeasure_le_densityMeasure (ρ := ρ₀) x₀ b

/-- When the model has no basis indexed by `ι`, every density of that degree has measure `0`. -/
theorem densityMeasure_of_isEmpty_basis [IsEmpty (Basis ι ℝ E)] : densityMeasure I ρ = 0 :=
  le_antisymm (densityMeasure_le_iff.2 fun _ b ↦ isEmptyElim b) (Measure.zero_le _)

end Measure

section Overlap

variable [MeasurableSpace M] [BorelSpace M] [NormedSpace ℝ W]
  {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- At a point of both chart domains, the reading at `x₁` times `|det|` of the transition from
`x₀` to `x₁` is the reading at `x₀`. -/
theorem abs_det_smul_chartValue {x₀ x₁ z : M}
    (hz : z ∈ (extChartAt I x₀).source ∩ (extChartAt I x₁).source) (b : ι → E) :
    |(tangentCoordChange I x₀ x₁ z).det| • chartValue I ρ x₁ b (extChartAt I x₁ z) =
      chartValue I ρ x₀ b (extChartAt I x₀ z) := by
  have key : ⇑((tangentCoordChange I x₁ z z).comp
        ((tangentCoordChange I x₀ x₁ z).comp (tangentCoordChange I z x₁ z))) ∘
      (⇑(tangentCoordChange I x₁ z z) ∘ b) = ⇑(tangentCoordChange I x₀ z z) ∘ b := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hz.2, mem_extChartAt_source z⟩, hz.2⟩,
      tangentCoordChange_self hz.2,
      tangentCoordChange_comp ⟨⟨hz.1, hz.2⟩, mem_extChartAt_source z⟩]
  unfold chartValue
  rw [(extChartAt I x₀).left_inv hz.1, (extChartAt I x₁).left_inv hz.2,
    ← Manifold.det_tangentCoordChange_conj I hz.2]
  exact ((ρ z).map_comp_continuousLinearMap _ _).symm.trans (congrArg (ρ z) key)

/-- **Two chart measures agree on the common chart domain**
(`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`). -/
theorem chartMeasure_restrict_eq (x₀ x₁ : M) (b : Basis ι ℝ E) :
    (chartMeasure I ρ x₀ b).restrict (extChartAt I x₁).source =
      (chartMeasure I ρ x₁ b).restrict (extChartAt I x₀).source := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  ext A hA
  obtain ⟨B, hB⟩ : ∃ B, B = A ∩ ((extChartAt I x₀).source ∩ (extChartAt I x₁).source) :=
    ⟨_, rfl⟩
  have h₀ : (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (A ∩ (extChartAt I x₁).source) =
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' B := by
    ext y
    simp only [hB, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hy, hA, h1⟩ ↦ ⟨hy, hA, (extChartAt I x₀).map_target hy, h1⟩,
      fun ⟨hy, hA, _, h1⟩ ↦ ⟨hy, hA, h1⟩⟩
  have h₁ : (extChartAt I x₁).target ∩ (extChartAt I x₁).symm ⁻¹' (A ∩ (extChartAt I x₀).source) =
      (extChartAt I x₁).target ∩ (extChartAt I x₁).symm ⁻¹' B := by
    ext y
    simp only [hB, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hy, hA, h0⟩ ↦ ⟨hy, hA, h0, (extChartAt I x₁).map_target hy⟩,
      fun ⟨hy, hA, h0, _⟩ ↦ ⟨hy, hA, h0⟩⟩
  have hBm : MeasurableSet B :=
    hB ▸ hA.inter ((isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source x₁)).measurableSet
  have hs := measurableSet_extChartAt_target_inter_preimage_of_measurableSet (I := I) x₀ hBm
  have hBs : B ⊆ (extChartAt I x₁).source := hB ▸ fun _ h ↦ h.2.2
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    chartMeasure_apply x₀ b (hA.inter (isOpen_extChartAt_source x₁).measurableSet),
    chartMeasure_apply x₁ b (hA.inter (isOpen_extChartAt_source x₀).measurableSet), h₀, h₁,
    ← Manifold.image_extChartAt_comp_symm I (a := x₀) (b := x₁) (hB ▸ inter_subset_right),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul b.addHaar hs
      (fun y (hy : y ∈ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' B) ↦
        (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I ⟨hy.1, hBs hy.2⟩).mono
          fun _ hw ↦ extChartAt_target_subset_range x₀ hw.1)
      ((Manifold.injOn_extChartAt_comp_symm I x₀ x₁).mono
        fun y (hy : y ∈ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' B) ↦
          (⟨hy.1, hBs hy.2⟩ : y ∈ (extChartAt I x₀).target ∩
            (extChartAt I x₀).symm ⁻¹' (extChartAt I x₁).source))]
  refine setLIntegral_congr_fun hs fun y hy ↦ ?_
  have hz : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source ∩ (extChartAt I x₁).source :=
    ⟨(extChartAt I x₀).map_target hy.1, hBs hy.2⟩
  have h := abs_det_smul_chartValue (ρ := ρ) hz b
  rw [(extChartAt I x₀).right_inv hy.1] at h
  rw [← h, eNorm_smul, Real.eNorm_eq_ofReal (abs_nonneg _)]
  rfl

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The `|det|` law on a chart frame: at a point `z` of the chart at `x₀`, composing the frame with
a linear map `L` of the model multiplies the value by `|det L|`. -/
theorem apply_tangentCoordChange_comp {x₀ z : M} (hz : z ∈ (extChartAt I x₀).source)
    (L : E →L[ℝ] E) (b : ι → E) :
    ρ z (⇑(tangentCoordChange I x₀ z z) ∘ (⇑L ∘ b)) =
      |L.det| • ρ z (⇑(tangentCoordChange I x₀ z z) ∘ b) := by
  have key : ⇑((tangentCoordChange I x₀ z z).comp (L.comp (tangentCoordChange I z x₀ z))) ∘
      (⇑(tangentCoordChange I x₀ z z) ∘ b) = ⇑(tangentCoordChange I x₀ z z) ∘ (⇑L ∘ b) := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hz, mem_extChartAt_source z⟩, hz⟩, tangentCoordChange_self hz]
  exact (congrArg (ρ z) key.symm).trans (((ρ z).map_comp_continuousLinearMap _ _).trans
    (congrArg (fun c : ℝ ↦ |c| • ρ z (⇑(tangentCoordChange I x₀ z z) ∘ b))
      (Manifold.det_tangentCoordChange_conj I hz L)))

omit [BorelSpace M] in
/-- **A chart measure does not depend on the basis**: changing `b` rescales the reading and the
Haar measure by reciprocal factors. -/
theorem chartMeasure_eq (x₀ : M) (b b' : Basis ι ℝ E) :
    chartMeasure I ρ x₀ b' = chartMeasure I ρ x₀ b := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  classical
  set L : E ≃L[ℝ] E := (b.equiv b' (Equiv.refl _)).toContinuousLinearEquiv
  have he' : ⇑b' = ⇑(L : E →L[ℝ] E) ∘ ⇑b := funext fun i ↦ by simp [L]
  have hdet : (L : E →L[ℝ] E).det ≠ 0 := by
    rw [ContinuousLinearMap.det]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : b'.addHaar = ENNReal.ofReal |((L : E →L[ℝ] E).det)⁻¹| • b.addHaar := by
    rw [← Measure.map_linearMap_addHaar_eq_smul_addHaar b.addHaar hdet]
    refine Eq.trans ?_ (Basis.map_addHaar b L).symm
    congr 1
    exact Basis.eq_of_apply_eq fun i ↦ by simp [L]
  unfold chartMeasure
  rw [hmap, Measure.restrict_smul, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target I x₀)] with y hy
  have h := apply_tangentCoordChange_comp (ρ := ρ) ((extChartAt I x₀).map_target hy)
    (L : E →L[ℝ] E) b
  rw [Pi.smul_apply, smul_eq_mul, chartValue, chartValue, he', h, eNorm_smul,
    Real.eNorm_eq_ofReal (abs_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_inv, inv_mul_cancel₀ (abs_ne_zero.2 hdet), ENNReal.ofReal_one, one_mul]

/-- **In every chart the measure of a density is its chart measure**, on every manifold: no
countability, no Hausdorff condition. -/
theorem restrict_densityMeasure (x₀ : M) (b : Basis ι ℝ E) :
    (densityMeasure I ρ).restrict (extChartAt I x₀).source = chartMeasure I ρ x₀ b := by
  have h := MeasureTheory.Measure.restrict_iSup_eq_of_restrict_eq
    (μ := fun p : M × Basis ι ℝ E ↦ chartMeasure I ρ p.1 p.2)
    (S := fun p ↦ (extChartAt I p.1).source)
    (fun p ↦ (isOpen_extChartAt_source p.1).measurableSet)
    (fun p ↦ restrict_chartMeasure_source p.1 p.2)
    (fun p q ↦ by
      rw [chartMeasure_eq p.1 q.2 p.2]
      exact chartMeasure_restrict_eq p.1 q.1 q.2) (x₀, b)
  rwa [iSup_prod] at h

/-- **Uniqueness** (Bourbaki, *Variétés* 10.1.6): on a Lindelöf manifold, a measure that is the
chart measure of `ρ` on every chart domain is the measure of `ρ`, once the model has a basis
indexed by `ι`. -/
theorem eq_densityMeasure [LindelofSpace M] {μ : Measure M} (hn : Nonempty (Basis ι ℝ E))
    (h : ∀ (x₀ : M) (b : Basis ι ℝ E),
      μ.restrict (extChartAt I x₀).source = chartMeasure I ρ x₀ b) :
    μ = densityMeasure I ρ := by
  obtain ⟨r, hr, hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : M ↦ (extChartAt I x).source) (fun x ↦ isOpen_extChartAt_source x)
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  refine (Measure.ext_iff_of_biUnion_eq_univ hr (univ_subset_iff.1 hcov)).2 fun x _ ↦ ?_
  rw [h x hn.some, restrict_densityMeasure x hn.some]

/-- The measure of a density on a measurable set inside a chart domain is the integral of the
norm of its reading in that chart, against the Haar measure of any basis. -/
theorem densityMeasure_apply_of_subset {x₀ : M} (b : Basis ι ℝ E) {A : Set M}
    (hA : MeasurableSet A) (hAs : A ⊆ (extChartAt I x₀).source) :
    densityMeasure I ρ A = ∫⁻ y in (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' A,
      ‖chartValue I ρ x₀ b y‖ₑ ∂b.addHaar := by
  rw [← Measure.restrict_eq_self (densityMeasure I ρ) hAs, restrict_densityMeasure x₀ b,
    chartMeasure_apply x₀ b hA]

/-- **Local determination**: a measure carried by a Lindelöf measurable set `L` that agrees, on
every chart domain, with the chart measure of `ρ` restricted to `L` is the measure of `ρ`
restricted to `L`. -/
theorem eq_restrict_densityMeasure {μ : Measure M} {L : Set M} (hL : IsLindelof L)
    (hLm : MeasurableSet L) (hμ : ∀ᵐ x ∂μ, x ∈ L) (b : Basis ι ℝ E)
    (h : ∀ x₀ : M, μ.restrict (extChartAt I x₀).source = (chartMeasure I ρ x₀ b).restrict L) :
    μ = (densityMeasure I ρ).restrict L := by
  obtain ⟨s, hs, hsub⟩ := hL.elim_countable_subcover (fun x : M ↦ (extChartAt I x).source)
    (fun x ↦ isOpen_extChartAt_source x) fun x _ ↦ mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  have hV : ∀ ν : Measure M, (∀ᵐ x ∂ν, x ∈ L) →
      ν.restrict (⋃ x ∈ s, (extChartAt I x).source) = ν := fun ν hν ↦
    Measure.restrict_eq_self_of_ae_mem (hν.mono fun _ hx ↦ hsub hx)
  rw [← hV μ hμ, ← hV _ (ae_restrict_mem hLm)]
  refine (Measure.restrict_biUnion_congr hs).2 fun x _ ↦ ?_
  rw [h x, Measure.restrict_comm (isOpen_extChartAt_source x).measurableSet,
    restrict_densityMeasure x b]

/-- **A density continuous at the centres of the charts has a locally finite measure**; in
particular a continuous density has finite measure on compact sets. -/
theorem isLocallyFiniteMeasure_densityMeasure (b : Basis ι ℝ E)
    (hc : ∀ x₀ : M, ContinuousWithinAt (chartValue I ρ x₀ b) (extChartAt I x₀).target
      (extChartAt I x₀ x₀)) :
    IsLocallyFiniteMeasure (densityMeasure I ρ) := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc x).norm.eventually
    (gt_mem_nhds (lt_add_one ‖chartValue I ρ x b (extChartAt I x x)‖)))
  have hA : IsOpen
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  refine ⟨_, Filter.inter_mem (extChartAt_source_mem_nhds (I := I) x)
    ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), ?_⟩
  rw [densityMeasure_apply_of_subset b hA.measurableSet inter_subset_left]
  have hsub : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r) ⊆
      Metric.ball (extChartAt I x x) r ∩ (extChartAt I x).target := fun y hy ↦
    ⟨by simpa only [mem_preimage, (extChartAt I x).right_inv hy.1] using hy.2.2, hy.1⟩
  refine (setLIntegral_mono' (measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x
    hA.measurableSet) (g := fun _ ↦ ENNReal.ofReal (‖chartValue I ρ x b (extChartAt I x x)‖ + 1))
    fun y hy ↦ ?_).trans_lt ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (hball (hsub hy)))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (hsub.trans inter_subset_left)).trans_lt measure_ball_lt_top)

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace E']
  [BorelSpace E'] in
/-- For `p` in the chart at `y` and a linear map `K` from the model `E` into the tangent space at
`p`, the density on the frame `K ∘ b` is its reading at `y` on `b' = T ∘ b` times `|det|` of `K`
read in the chart and carried back by `T`. -/
theorem abs_det_smul_chartValue_eq {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι}
    {b : ι → E} {b' : ι → E'} (T : E ≃L[ℝ] E') (hT : ∀ i, T (b i) = b' i) {y p : N}
    (hp : p ∈ (extChartAt J y).source) (K : E →L[ℝ] E') :
    |((T.symm : E' →L[ℝ] E).comp ((tangentCoordChange J p y p).comp K)).det| •
        chartValue J ρ y b' (extChartAt J y p) = ρ p (⇑K ∘ b) := by
  have key : ⇑((tangentCoordChange J y p p).comp (((T : E →L[ℝ] E').comp
      (((T.symm : E' →L[ℝ] E).comp ((tangentCoordChange J p y p).comp K)).comp
        (T.symm : E' →L[ℝ] E))).comp (tangentCoordChange J p y p))) ∘
      (⇑(tangentCoordChange J y p p) ∘ b') = ⇑K ∘ b := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source _⟩, hp⟩, tangentCoordChange_self hp,
      ← hT, T.symm_apply_apply, T.apply_symm_apply,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hp⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  unfold chartValue
  rw [(extChartAt J y).left_inv hp]
  exact (congrArg (fun r : ℝ ↦ |r| • ρ p _) ((Manifold.det_tangentCoordChange_conj J hp _).trans
    (LinearMap.det_conj _ T.toLinearEquiv))).symm.trans
      (((ρ p).map_comp_continuousLinearMap _ _).symm.trans (congrArg (ρ p) key))

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Change of variables for chart readings**, with lower integrals and no measurability of the
density: for `f` differentiable and injective on `A`, inside the chart at `x` and the preimage of
the chart at `y`, the reading at `y` over `f '' A` integrates as the reading of the pullback at
`x` over `A`. -/
theorem setLIntegral_chartValue_comp {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι}
    {f : M → N} {x : M} {y : N} {A : Set M}
    (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A)
    (b : Basis ι ℝ E) (b' : Basis ι ℝ E') :
    ∫⁻ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A),
        ‖chartValue J ρ y b' v‖ₑ ∂b'.addHaar =
      ∫⁻ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
        ‖chartValue I (fun x ↦ (ρ (f x)).comap (mfderiv I J f x).toLinearMap) x b z‖ₑ
          ∂b.addHaar := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : FiniteDimensional ℝ E' := Module.Finite.of_basis b'
  classical
  obtain ⟨T, hT⟩ : ∃ T : E ≃L[ℝ] E', ∀ i, T (b i) = b' i :=
    ⟨(b.equiv b' (Equiv.refl _)).toContinuousLinearEquiv, fun i ↦ by simp⟩
  have hd : ∀ z ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
      HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
          ((mfderiv I J f ((extChartAt I x).symm z)).comp
            (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) z := fun z hz ↦
    (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2) (hA hz.2).2).mono
      fun _ hw ↦ extChartAt_target_subset_range x hw.1
  rw [← (Basis.measurePreserving_addHaar b b' T hT).setLIntegral_comp_preimage_emb
    T.toHomeomorph.measurableEmbedding, ← T.image_symm_eq_preimage,
    ← Manifold.image_extChartAt_comp_comp_symm I J f hA, ← image_comp T.symm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hm
      (fun z hz ↦ T.symm.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz))
      fun _ h₁ _ h₂ h ↦ Manifold.injOn_extChartAt_comp_comp_symm I J hinj x
        (fun _ ha ↦ (hA ha).2) h₁ h₂ (T.symm.injective h)]
  refine setLIntegral_congr_fun hm fun z hz ↦ ?_
  have : Nonempty (Basis ι ℝ (TangentSpace I ((extChartAt I x).symm z))) := ⟨b⟩
  have h := abs_det_smul_chartValue_eq (ρ := ρ) T hT (hA hz.2).2
    ((mfderiv I J f ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))
  simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [← Real.eNorm_eq_ofReal (abs_nonneg _), ← eNorm_smul, h, chartValue,
    Module.Density.comap_apply]
  rfl

section PartialDiffeomorph

variable [MeasurableSpace N] [BorelSpace N] {m : WithTop ℕ∞}

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J 1 N] [NormedSpace ℝ W] [MeasurableSpace N] in
/-- A partial diffeomorphism is almost everywhere measurable for every measure restricted to its
source. -/
theorem _root_.PartialDiffeomorph.aemeasurable_restrict (Φ : PartialDiffeomorph I J M N m)
    [MeasurableSpace N] [BorelSpace N] (μ : Measure M) : AEMeasurable Φ (μ.restrict Φ.source) :=
  Φ.contMDiffOn.continuousOn.aemeasurable Φ.open_source.measurableSet

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J 1 N] [NormedSpace ℝ W] [MeasurableSpace M] in
/-- The inverse of a partial diffeomorphism is almost everywhere measurable for every measure
restricted to its target. -/
theorem _root_.PartialDiffeomorph.aemeasurable_symm_restrict (Φ : PartialDiffeomorph I J M N m)
    [MeasurableSpace M] [BorelSpace M] (ν : Measure N) :
    AEMeasurable Φ.symm (ν.restrict Φ.target) :=
  Φ.symm.contMDiffOn.continuousOn.aemeasurable Φ.open_target.measurableSet

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J 1 N] in
/-- A measure on `N` restricted to the target of `Φ` and carried back by `Φ⁻¹` is carried by the
source, where `Φ` is almost everywhere measurable. -/
theorem _root_.PartialDiffeomorph.aemeasurable_map_symm_restrict
    (Φ : PartialDiffeomorph I J M N m) (ν : Measure N) :
    AEMeasurable Φ ((ν.restrict Φ.target).map Φ.symm) := by
  have hmt : ∀ q ∈ Φ.target, Φ.symm q ∈ Φ.source := fun _ hq ↦ Φ.map_target hq
  have hc : ∀ᵐ p ∂(ν.restrict Φ.target).map Φ.symm, p ∈ Φ.source :=
    (ae_map_iff (Φ.aemeasurable_symm_restrict ν) Φ.open_source.measurableSet).2
      ((ae_restrict_mem Φ.open_target.measurableSet).mono hmt)
  rw [← Measure.restrict_eq_self_of_ae_mem hc]
  exact Φ.aemeasurable_restrict _

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J 1 N] in
/-- Carrying a measure on the target back by `Φ⁻¹` and forth by `Φ` returns it. -/
theorem _root_.PartialDiffeomorph.map_map_symm_restrict (Φ : PartialDiffeomorph I J M N m)
    (ν : Measure N) : ((ν.restrict Φ.target).map Φ.symm).map Φ = ν.restrict Φ.target := by
  have hid : (⇑Φ ∘ ⇑Φ.symm) =ᵐ[ν.restrict Φ.target] id :=
    (ae_restrict_mem Φ.open_target.measurableSet).mono fun _ hq ↦ Φ.right_inv hq
  rw [AEMeasurable.map_map_of_aemeasurable (Φ.aemeasurable_map_symm_restrict ν)
    (Φ.aemeasurable_symm_restrict ν), Measure.map_congr hid, Measure.map_id]

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J 1 N] [MeasurableSpace N] [BorelSpace N] in
/-- Pulling a density back along `Φ` and then along `Φ⁻¹` returns it on the target. -/
theorem comap_comap_symm (hm : m ≠ 0) (Φ : PartialDiffeomorph I J M N m)
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι) {y : N} (hy : y ∈ Φ.target) :
    ((ρ (Φ (Φ.symm y))).comap (mfderiv I J Φ (Φ.symm y)).toLinearMap).comap
      (mfderiv J I Φ.symm y).toLinearMap = ρ y := by
  classical
  rcases isEmpty_or_nonempty (Basis ι ℝ (TangentSpace J y)) with h | h
  · exact Subsingleton.elim _ _
  have : Nonempty (Basis ι ℝ (TangentSpace I (Φ.symm y))) :=
    ⟨h.some.map ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ.symm
      hy).mfderivToContinuousLinearEquiv hm).toLinearEquiv⟩
  refine Module.Density.ext fun b ↦ ?_
  rw [Module.Density.comap_apply, Module.Density.comap_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, ← comp_assoc, ← ContinuousLinearMap.coe_comp, ← mfderiv_comp y
      (Φ.mdifferentiableAt hm (x := Φ.symm y) (Φ.map_target hy))
      (Φ.symm.mdifferentiableAt hm hy),
    (Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hy) fun z hz ↦ Φ.right_inv hz :
      ⇑Φ ∘ ⇑Φ.symm =ᶠ[𝓝 y] id).mfderiv_eq, mfderiv_id]
  exact congrArg (fun p ↦ ρ p b) (Φ.right_inv hy)

/-- **Chart measures are natural**: across a partial diffeomorphism `Φ`, the chart measure of `ρ`
at `y`, restricted to the target and carried back by `Φ⁻¹`, is on every chart domain of `M` the
chart measure of the pullback of `ρ`, restricted to the part of the source that `Φ` maps into the
chart at `y`. -/
theorem restrict_map_symm_chartMeasure (hm : m ≠ 0) (Φ : PartialDiffeomorph I J M N m)
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι) (x : M) (y : N)
    (b : Basis ι ℝ E) (b' : Basis ι ℝ E') :
    (((chartMeasure J ρ y b').restrict Φ.target).map Φ.symm).restrict (extChartAt I x).source =
      (chartMeasure I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x b).restrict
        (Φ.source ∩ Φ ⁻¹' (extChartAt J y).source) := by
  have hT : MeasurableSet Φ.target := Φ.open_target.measurableSet
  have hL : IsOpen (Φ.source ∩ Φ ⁻¹' (extChartAt J y).source) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source (isOpen_extChartAt_source y)
  have hli : ∀ p ∈ Φ.source, Φ.symm (Φ p) = p := fun _ hp ↦ Φ.left_inv hp
  have hri : ∀ q ∈ Φ.target, Φ (Φ.symm q) = q := fun _ hq ↦ Φ.right_inv hq
  have hms : ∀ p ∈ Φ.source, Φ p ∈ Φ.target := fun _ hp ↦ Φ.map_source hp
  have hmt : ∀ q ∈ Φ.target, Φ.symm q ∈ Φ.source := fun _ hq ↦ Φ.map_target hq
  ext A hA
  have hAx : MeasurableSet (A ∩ (extChartAt I x).source) :=
    hA.inter (isOpen_extChartAt_source x).measurableSet
  obtain ⟨D, hD⟩ : ∃ D, D = A ∩ ((extChartAt I x).source ∩
      (Φ.source ∩ Φ ⁻¹' (extChartAt J y).source)) := ⟨_, rfl⟩
  have hDs : D ⊆ (extChartAt I x).source ∩ Φ ⁻¹' (extChartAt J y).source :=
    hD ▸ fun _ h ↦ ⟨h.2.1, h.2.2.2⟩
  have hDS : D ⊆ Φ.source := hD ▸ fun _ h ↦ h.2.2.1
  have hDm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' D) :=
    measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x
      (hD ▸ hA.inter ((isOpen_extChartAt_source x).inter hL).measurableSet)
  have h₁ : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      (A ∩ (Φ.source ∩ Φ ⁻¹' (extChartAt J y).source)) =
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' D := by
    ext z
    simp only [hD, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hz, ha, hl⟩ ↦ ⟨hz, ha, (extChartAt I x).map_target hz, hl⟩,
      fun ⟨hz, ha, _, hl⟩ ↦ ⟨hz, ha, hl⟩⟩
  have h₂ : (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹'
      (Φ.symm ⁻¹' (A ∩ (extChartAt I x).source) ∩ Φ.target) =
      (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (Φ '' D) := by
    ext v
    refine ⟨fun ⟨hv, ⟨ha, hx⟩, ht⟩ ↦ ⟨hv, Φ.symm ((extChartAt J y).symm v), ?_, hri _ ht⟩,
      fun ⟨hv, p, hp, hpv⟩ ↦ ⟨hv, ?_, ?_⟩⟩
    · rw [hD]
      refine ⟨ha, hx, hmt _ ht, ?_⟩
      rw [mem_preimage, hri _ ht]
      exact (extChartAt J y).map_target hv
    · rw [hD] at hp
      rw [mem_preimage, ← hpv, hli _ hp.2.2.1]
      exact ⟨hp.1, hp.2.1⟩
    · rw [← hpv]
      exact hms _ (hDS hp)
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    Measure.map_apply_of_aemeasurable (Φ.aemeasurable_symm_restrict _) hAx,
    Measure.restrict_apply' hT,
    chartMeasure_apply y b' (by
      rw [inter_comm]
      exact Φ.symm.contMDiffOn.continuousOn.measurableSet_inter_preimage hT hAx),
    chartMeasure_apply x b (hA.inter hL.measurableSet), h₁, h₂]
  exact setLIntegral_chartValue_comp hDs hDm (fun _ ha ↦ Φ.mdifferentiableAt hm (hDS ha))
    (Φ.injOn.mono hDS) b b'

/-- Across a partial diffeomorphism `Φ` of class `m ≠ 0`, the measure of `ρ` on the target is at
most the image of the measure of its pullback on the source (equality is
`Manifold.map_restrict_densityMeasure`). -/
theorem restrict_densityMeasure_le_map (hm : m ≠ 0) (Φ : PartialDiffeomorph I J M N m)
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι) :
    (densityMeasure J ρ).restrict Φ.target ≤
      ((densityMeasure I fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap).restrict
        Φ.source).map Φ := by
  have hT : MeasurableSet Φ.target := Φ.open_target.measurableSet
  have hS : MeasurableSet Φ.source := Φ.open_source.measurableSet
  have hli : ∀ p ∈ Φ.source, Φ.symm (Φ p) = p := fun _ hp ↦ Φ.left_inv hp
  have hri : ∀ q ∈ Φ.target, Φ (Φ.symm q) = q := fun _ hq ↦ Φ.right_inv hq
  have hms : ∀ p ∈ Φ.source, Φ p ∈ Φ.target := fun _ hp ↦ Φ.map_source hp
  have hmt : ∀ q ∈ Φ.target, Φ.symm q ∈ Φ.source := fun _ hq ↦ Φ.map_target hq
  rw [densityMeasure, Measure.restrict_iSup hT]
  refine iSup_le fun y ↦ ?_
  rw [Measure.restrict_iSup hT]
  refine iSup_le fun b' ↦ ?_
  rcases Φ.target.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · rw [h0, Measure.restrict_empty]
    exact Measure.zero_le _
  obtain ⟨b⟩ : Nonempty (Basis ι ℝ E) := ⟨b'.map ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
    Φ.symm hq).mfderivToContinuousLinearEquiv hm).toLinearEquiv⟩
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : FiniteDimensional ℝ E' := Module.Finite.of_basis b'
  have hL : IsOpen (Φ.source ∩ Φ ⁻¹' (extChartAt J y).source) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source (isOpen_extChartAt_source y)
  have hLind : IsLindelof (Φ.source ∩ Φ ⁻¹' (extChartAt J y).source) :=
    Manifold.isLindelof_of_subset I (((Manifold.isLindelof_of_subset J
      (Manifold.isLindelof_extChartAt_source J y) inter_subset_right).image_of_continuousOn
        (Φ.symm.contMDiffOn.continuousOn.mono inter_subset_left)))
      fun p hp ↦ ⟨Φ p, ⟨hms p hp.1, hp.2⟩, hli p hp.1⟩
  have hU : ∀ᵐ v ∂chartMeasure J ρ y b', v ∈ (extChartAt J y).source := by
    rw [← restrict_chartMeasure_source y b']
    exact ae_restrict_mem (isOpen_extChartAt_source y).measurableSet
  have hc : ∀ᵐ p ∂((chartMeasure J ρ y b').restrict Φ.target).map Φ.symm,
      p ∈ Φ.source ∩ Φ ⁻¹' (extChartAt J y).source := by
    refine (ae_map_iff (Φ.aemeasurable_symm_restrict _) hL.measurableSet).2 ?_
    filter_upwards [ae_restrict_mem hT, ae_restrict_of_ae hU] with v hvT hvU
    refine ⟨hmt v hvT, ?_⟩
    rw [mem_preimage, hri v hvT]
    exact hvU
  have hK := eq_restrict_densityMeasure hLind hL.measurableSet hc b
    fun x ↦ restrict_map_symm_chartMeasure hm Φ ρ x y b b'
  rw [chartMeasure_eq y b' b', ← Φ.map_map_symm_restrict, hK, ← inter_comm (Φ ⁻¹' _),
    ← Measure.restrict_restrict' hS,
    ← Measure.restrict_map_of_aemeasurable (Φ.aemeasurable_restrict _)
      (isOpen_extChartAt_source y).measurableSet]
  exact Measure.restrict_le_self

/-- **The measure of a density is natural** under partial diffeomorphisms of any class `m ≠ 0`:
`Φ` carries the measure of the pullback of `ρ`, restricted to the source, to the measure of `ρ`
restricted to the target. No separation or countability is assumed (Bourbaki, *Variétés*
10.4.3, for the measure). -/
theorem map_restrict_densityMeasure (hm : m ≠ 0) (Φ : PartialDiffeomorph I J M N m)
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι) :
    ((densityMeasure I fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap).restrict
        Φ.source).map Φ = (densityMeasure J ρ).restrict Φ.target := by
  refine le_antisymm ?_ (restrict_densityMeasure_le_map hm Φ ρ)
  have h : (densityMeasure I fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap).restrict
      Φ.source ≤ ((densityMeasure J fun y ↦ ((ρ (Φ (Φ.symm y))).comap
        (mfderiv I J Φ (Φ.symm y)).toLinearMap).comap (mfderiv J I Φ.symm y).toLinearMap).restrict
          Φ.target).map Φ.symm :=
    restrict_densityMeasure_le_map hm Φ.symm _
  rw [restrict_densityMeasure_congr Φ.open_target.measurableSet
    fun y hy ↦ comap_comap_symm hm Φ ρ hy] at h
  exact (Measure.map_mono_of_aemeasurable h (Φ.aemeasurable_map_symm_restrict _)).trans_eq
    (Φ.map_map_symm_restrict _)

/-- **The measure of a density is invariant under diffeomorphisms** of any class `m ≠ 0`. -/
theorem map_densityMeasure_diffeomorph (hm : m ≠ 0) (Φ : Diffeomorph I J M N m)
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W ι) :
    (densityMeasure I fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap).map Φ =
      densityMeasure J ρ := by
  have h : ((densityMeasure I fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap).restrict
      univ).map Φ = (densityMeasure J ρ).restrict univ :=
    map_restrict_densityMeasure hm Φ.toPartialDiffeomorph ρ
  rwa [Measure.restrict_univ, Measure.restrict_univ] at h

/-- **Restriction to the charts of the maximal atlas**: on the source of a chart `e` of the maximal
atlas, the measure of `ρ` is the image under `e⁻¹` of the measure, on the model, of the density
that `ρ` induces there. -/
theorem map_symm_densityMeasure_of_mem_maximalAtlas [MeasurableSpace H] [BorelSpace H]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) :
    ((densityMeasure I fun h : H ↦ (ρ (e.symm h)).comap (mfderiv I I e.symm h).toLinearMap).restrict
        e.target).map e.symm = (densityMeasure I ρ).restrict e.source :=
  map_restrict_densityMeasure one_ne_zero (e.toPartialDiffeomorph he).symm ρ

end PartialDiffeomorph

omit [MeasurableSpace E'] [BorelSpace E'] [IsManifold J 1 N] in
open scoped ContDiff in
/-- **Restriction to an open subset**: the measure of a density on an open subset `U`, for the
restricted charts, is the measure of the density restricted to `U`. -/
theorem map_subtypeVal_densityMeasure (U : TopologicalSpace.Opens M)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) :
    (densityMeasure I fun x : U ↦ ρ x).map Subtype.val = (densityMeasure I ρ).restrict U := by
  classical
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀, hu₀⟩⟩
  · have h0 : (U : Set M) = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ hU.elim ⟨x, hx⟩
    rw [h0, Measure.restrict_empty]
    exact (congrArg (Measure.map Subtype.val) (Measure.eq_zero_of_isEmpty _)).trans
      (Measure.map_zero _)
  let Φ : PartialDiffeomorph I I U M ∞ :=
    { toFun := Subtype.val
      invFun := fun x ↦ if h : x ∈ U then ⟨x, h⟩ else ⟨u₀, hu₀⟩
      source := univ
      target := U
      map_source' := fun x _ ↦ x.2
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun x _ ↦ dite_eq_left x.2
      right_inv' := fun x hx ↦ congrArg Subtype.val (dite_eq_left hx)
      open_source := isOpen_univ
      open_target := U.isOpen
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := fun x hx ↦ ((ContMDiffAt.subtypeVal_comp_iff U
        (fun x ↦ if h : x ∈ U then (⟨x, h⟩ : U) else ⟨u₀, hu₀⟩) x).1
        (contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem (U.isOpen.mem_nhds hx)
          fun y hy ↦ congrArg Subtype.val (dite_eq_left hy)))).contMDiffWithinAt }
  have hρ : (fun x : U ↦ (ρ (Φ x)).comap (mfderiv I I Φ x).toLinearMap) = fun x : U ↦ ρ x := by
    funext x
    have hd : mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E :=
      (mfderiv_comp_subtypeVal id x).trans mfderiv_id
    rw [hd, ContinuousLinearMap.coe_id]
    exact Module.Density.comap_id _
  have h := map_restrict_densityMeasure (by simp) Φ ρ
  rw [hρ] at h
  rwa [Measure.restrict_univ] at h

end Naturality

end Overlap

section Comparison

variable [MeasurableSpace M] [BorelSpace M] [NormedSpace ℝ W]

/-- **A finite density measure lives on countably many chart domains**, whatever the size of the
atlas. -/
theorem exists_countable_ae_mem_biUnion_source
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    [IsFiniteMeasure (densityMeasure I ρ)] :
    ∃ t : Set M, t.Countable ∧
      ∀ᵐ x ∂densityMeasure I ρ, x ∈ ⋃ x ∈ t, (extChartAt I x).source := by
  have hν : densityMeasure I ρ = ⨆ p : M × Basis ι ℝ E, chartMeasure I ρ p.1 p.2 :=
    (iSup_prod (f := fun p : M × Basis ι ℝ E ↦ chartMeasure I ρ p.1 p.2)).symm
  obtain ⟨t, ht, hae⟩ := Measure.exists_countable_ae_mem_biUnion_of_iSup
    (μ := fun p : M × Basis ι ℝ E ↦ chartMeasure I ρ p.1 p.2)
    (S := fun p ↦ (extChartAt I p.1).source) (fun p ↦ (isOpen_extChartAt_source p.1).measurableSet)
    (fun p ↦ restrict_chartMeasure_source p.1 p.2)
    (by rw [← hν]; exact measure_ne_top (densityMeasure I ρ) univ)
  refine ⟨Prod.fst '' t, ht.image _, ?_⟩
  rw [hν]
  filter_upwards [hae] with x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨p.1, mem_image_of_mem _ hp, hxp⟩


/-- On a density of finite measure, a property almost everywhere for every chart measure holds
almost everywhere. -/
theorem ae_densityMeasure_of_forall {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    [IsFiniteMeasure (densityMeasure I ρ)] {p : M → Prop}
    (h : ∀ x₀ b, ∀ᵐ z ∂chartMeasure I ρ x₀ b, p z) : ∀ᵐ z ∂densityMeasure I ρ, p z := by
  rcases isEmpty_or_nonempty (Basis ι ℝ E) with hb | ⟨⟨b⟩⟩
  · simp [densityMeasure_of_isEmpty_basis]
  obtain ⟨t, ht, hae⟩ := exists_countable_ae_mem_biUnion_source (I := I) (ρ := ρ)
  rw [← Measure.restrict_eq_self_of_ae_mem hae, ae_restrict_biUnion_iff _ ht]
  exact fun x _ ↦ restrict_densityMeasure (ρ := ρ) x b ▸ h x b


/-- On a density of finite measure, a function almost everywhere strongly measurable for every
chart measure is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_densityMeasure_of_forall
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    [IsFiniteMeasure (densityMeasure I ρ)] {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] {g : M → F}
    (h : ∀ x₀ b, AEStronglyMeasurable g (chartMeasure I ρ x₀ b)) :
    AEStronglyMeasurable g (densityMeasure I ρ) := by
  rcases isEmpty_or_nonempty (Basis ι ℝ E) with hb | ⟨⟨b⟩⟩
  · rw [densityMeasure_of_isEmpty_basis]
    exact aestronglyMeasurable_zero_measure g
  obtain ⟨t, ht, hae⟩ := exists_countable_ae_mem_biUnion_source (I := I) (ρ := ρ)
  have : Countable t := ht.to_subtype
  rw [← Measure.restrict_eq_self_of_ae_mem hae, biUnion_eq_iUnion,
    aestronglyMeasurable_iUnion_iff]
  exact fun x ↦ restrict_densityMeasure (ρ := ρ) (x : M) b ▸ h x b

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- On the target of a chart, the direction of a density is its normalized reading on the chart
frame of any basis. -/
theorem unit_extChartAt_symm {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {x : M}
    {y : E} (hy : y ∈ (extChartAt I x).target) (b : Basis ι ℝ E) :
    (ρ ((extChartAt I x).symm y)).unit = ‖chartValue I ρ x b y‖⁻¹ • chartValue I ρ x b y := by
  by_cases h : chartValue I ρ x b y = 0
  · rw [h, eq_zero_of_chartValue_eq_zero hy b h, Module.Density.unit_zero, smul_zero]
  · exact (ρ _).unit_eq h

omit [MeasurableSpace M] [BorelSpace M] in
/-- Measurability in the charts can be read on one basis. -/
theorem chartMeasurable_of_basis {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (b₀ : Basis ι ℝ E) (h : ∀ x₀ : M, AEStronglyMeasurable (chartValue I ρ x₀ b₀)
      (b₀.addHaar.restrict (extChartAt I x₀).target)) :
    ChartMeasurable I ρ := fun x₀ b ↦ by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b₀
  classical
  set L : E ≃L[ℝ] E := (b₀.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hb : ⇑b = ⇑(L : E →L[ℝ] E) ∘ ⇑b₀ := funext fun i ↦ by simp [L]
  refine (((h x₀).const_smul |(L : E →L[ℝ] E).det|).mono_ac
    ((Measure.absolutelyContinuous_isAddHaarMeasure b.addHaar b₀.addHaar).restrict _)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target I x₀)] with y hy
  rw [Pi.smul_apply, chartValue, chartValue, hb]
  exact (apply_tangentCoordChange_comp ((extChartAt I x₀).map_target hy) _ _).symm

/-- On a measurable part `A` of a chart domain, the measure of a density is the image of the norm
of its chart reading times the Haar measure of any basis, on the reading of `A`. -/
theorem restrict_densityMeasure_of_subset
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {x : M} (b : Basis ι ℝ E)
    {A : Set M} (hA : MeasurableSet A) (hAs : A ⊆ (extChartAt I x).source) :
    (densityMeasure I ρ).restrict A = ((b.addHaar.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' A)).withDensity fun y ↦ ‖chartValue I ρ x b y‖ₑ).map
        (extChartAt I x).symm := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  rw [← Measure.restrict_restrict_of_subset hAs, restrict_densityMeasure x b, chartMeasure,
    Measure.restrict_map_of_aemeasurable (aemeasurable_extChartAt_symm x b _) hA,
    restrict_withDensity', Measure.restrict_restrict' (measurableSet_extChartAt_target I x),
    inter_comm ((extChartAt I x).symm ⁻¹' A)]

/-- A density measurable in the charts with finite measure has integrable readings on the target of
every chart, on the frames of every basis. -/
theorem integrableOn_chartValue_target {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (hm : ChartMeasurable I ρ) [IsFiniteMeasure (densityMeasure I ρ)] (x : M) (b : Basis ι ℝ E) :
    IntegrableOn (chartValue I ρ x b) (extChartAt I x).target b.addHaar := by
  refine ⟨hm x b, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  have h := chartMeasure_apply (ρ := ρ) x b MeasurableSet.univ
  rw [preimage_univ, inter_univ] at h
  rw [← h]
  exact (Measure.le_iff'.1 (chartMeasure_le_densityMeasure x b) univ).trans_lt (measure_lt_top _ _)

/-- For a density measurable in the charts with finite measure, the norms of its readings over the
pieces of every chart partition of its support have summable integrals, on the frames of every
basis. -/
theorem summable_setIntegral_norm_chartValue [FiniteDimensional ℝ E]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hm : ChartMeasurable I ρ)
    [IsFiniteMeasure (densityMeasure I ρ)] {s : Set M} {P : M → Set M}
    (hP : IsChartPartition I s P {x | ρ x ≠ 0}) (b : Basis ι ℝ E) :
    Summable fun x : s ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, ‖chartValue I ρ x b y‖ ∂b.addHaar := by
  have hPm : ∀ x ∈ s, MeasurableSet (P x) := fun x hx ↦
    measurableSet_of_subset_source I (hP.2.2.1 x hx) (hP.2.1 x hx)
  have hsum : ∑' x : s, densityMeasure I ρ (P x) ≠ ∞ := by
    rw [← measure_biUnion hP.1 hP.2.2.2.1 hPm]
    exact measure_ne_top _ _
  refine (ENNReal.summable_toReal hsum).congr fun x ↦ ?_
  rw [densityMeasure_apply_of_subset b (hPm x x.2) (hP.2.2.1 x x.2)]
  exact (integral_norm_eq_lintegral_eNorm ((hm x b).mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl))).symm

/-- The direction of a density measurable in the charts is almost everywhere strongly measurable
for its measure on every measurable part of a chart domain. -/
theorem aestronglyMeasurable_unit {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (hm : ChartMeasurable I ρ) {x : M} (b : Basis ι ℝ E) {A : Set M} (hA : MeasurableSet A)
    (hAs : A ⊆ (extChartAt I x).source) :
    AEStronglyMeasurable (fun p ↦ (ρ p).unit) ((densityMeasure I ρ).restrict A) := by
  have hS := measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x hA
  have hμ : ∀ᵐ y ∂(b.addHaar.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' A)).withDensity fun y ↦ ‖chartValue I ρ x b y‖ₑ,
        y ∈ (extChartAt I x).target :=
    (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem hS).mono fun _ hy ↦ hy.1)
  rw [restrict_densityMeasure_of_subset b hA hAs]
  refine aestronglyMeasurable_map_extChartAt_symm I hμ ?_
  have hcv := ((hm x b).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mono_ac
    (withDensity_absolutelyContinuous (b.addHaar.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' A)) fun y ↦ ‖chartValue I ρ x b y‖ₑ)
  refine (hcv.norm.aemeasurable.inv.aestronglyMeasurable.smul hcv).congr ?_
  filter_upwards [hμ] with y hy
  exact (unit_extChartAt_symm hy b).symm


/-- The direction of a density measurable in the charts with finite measure is integrable for its
measure. -/
theorem integrable_unit {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (hm : ChartMeasurable I ρ) [IsFiniteMeasure (densityMeasure I ρ)] :
    Integrable (fun x ↦ (ρ x).unit) (densityMeasure I ρ) :=
  Integrable.of_bound (aestronglyMeasurable_densityMeasure_of_forall fun x b ↦
    restrict_densityMeasure (ρ := ρ) x b ▸ aestronglyMeasurable_unit hm b
      (isOpen_extChartAt_source x).measurableSet subset_rfl) 1
    (ae_of_all _ fun x ↦ (ρ x).norm_unit_le)

/-- The density measure of the pieces of a chart partition of the support carries it. -/
theorem IsChartPartition.densityMeasure_compl_eq_zero [FiniteDimensional ℝ E]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} {s : Set M} {P : M → Set M}
    (hP : IsChartPartition I s P {x | ρ x ≠ 0}) :
    densityMeasure I ρ (⋃ x ∈ s, P x)ᶜ = 0 := by
  have hVm : MeasurableSet (⋃ x ∈ s, P x) := MeasurableSet.biUnion hP.1 fun x hx ↦
    measurableSet_of_subset_source I (hP.2.2.1 x hx) (hP.2.1 x hx)
  refine (densityMeasure_apply_eq_zero_iff hVm.compl).2 fun x₀ b ↦ ?_
  rw [chartMeasure_apply x₀ b hVm.compl]
  refine (setLIntegral_congr_fun_ae
    (measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x₀ hVm.compl) ?_).trans
      lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (Measure.absolutelyContinuous_isAddHaarMeasure b.addHaar Measure.addHaar
      (hP.2.2.2.2 x₀))] with y hy hyV
  have h0 : ρ ((extChartAt I x₀).symm y) = 0 := by
    by_contra hne
    exact hy ⟨hyV.1, hne, hyV.2⟩
  rw [chartValue, h0, Module.Density.zero_apply, eNorm_zero]

/-- **The integral of the direction against the measure is the sum of the chart integrals** over
any chart partition of the support, on the chart frames of any basis (Bourbaki, *Variétés*
10.4.3, the polar decomposition). No separation, countability or completeness is asked. -/
theorem integral_unit_eq_tsum [FiniteDimensional ℝ E]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hm : ChartMeasurable I ρ)
    [IsFiniteMeasure (densityMeasure I ρ)] {s : Set M} {P : M → Set M}
    (hP : IsChartPartition I s P {x | ρ x ≠ 0}) (b : Basis ι ℝ E) :
    ∫ x, (ρ x).unit ∂densityMeasure I ρ = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, chartValue I ρ x b y ∂b.addHaar := by
  have hPm : ∀ x ∈ s, MeasurableSet (P x) := fun x hx ↦
    measurableSet_of_subset_source I (hP.2.2.1 x hx) (hP.2.1 x hx)
  have : Countable s := hP.1.to_subtype
  have hae : ∀ᵐ x ∂densityMeasure I ρ, x ∈ ⋃ x : s, P x := by
    rw [← biUnion_eq_iUnion s fun x _ ↦ P x]
    exact mem_ae_iff.2 hP.densityMeasure_compl_eq_zero
  rw [← Measure.restrict_eq_self_of_ae_mem hae, integral_iUnion (ι := s) (s := fun x : s ↦ P x)
    (fun x ↦ hPm x x.2)
    (fun x y hxy ↦ hP.2.2.2.1 x.2 y.2 fun h ↦ hxy (Subtype.ext h))
    (integrable_unit hm).integrableOn]
  refine tsum_congr fun x ↦ ?_
  have hS := measurableSet_extChartAt_target_inter_preimage_of_measurableSet I (x : M)
    (hPm x x.2)
  have hsymm : AEMeasurable (extChartAt I (x : M)).symm ((b.addHaar.restrict
      ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x)).withDensity
        fun y ↦ ‖chartValue I ρ x b y‖ₑ) :=
    (((continuousOn_extChartAt_symm (x : M)).mono inter_subset_left).aemeasurable hS).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hu := aestronglyMeasurable_unit hm b (hPm x x.2) (hP.2.2.1 x x.2)
  rw [restrict_densityMeasure_of_subset b (hPm x x.2) (hP.2.2.1 x x.2)] at hu ⊢
  rw [integral_map hsymm hu, integral_withDensity_eq_integral_toReal_smul₀
    ((hm x b).eNorm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  refine setIntegral_congr_fun hS fun y _ ↦ ?_
  rw [toReal_eNorm]
  exact (ρ _).unit_smul_normDensity _

/-- **The integral of an integrable density is the integral of its direction against its
measure**, for any Borel structure on `M`. -/
theorem densityIntegral_eq_integral_unit
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hi : DensityIntegrable I ρ) :
    densityIntegral I ρ = ∫ x, (ρ x).unit ∂densityMeasure I ρ := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  exact ite_eq_left hi

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Every chart partition of the support and every basis of the model compute the integral** of
an integrable density, as the sum of its chart integrals. No separation, countability or
completeness is asked. -/
theorem densityIntegral_eq_tsum_chartValue [FiniteDimensional ℝ E]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hi : DensityIntegrable I ρ)
    {s : Set M} {P : M → Set M} (hP : IsChartPartition I s P {x | ρ x ≠ 0}) (b : Basis ι ℝ E) :
    densityIntegral I ρ = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, chartValue I ρ x b y ∂b.addHaar := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm, hf⟩ := densityIntegrable_iff_chartMeasurable.1 hi
  rw [densityIntegral_eq_integral_unit hi, integral_unit_eq_tsum hm hP b]

end Comparison

section SMulRight

variable [MeasurableSpace M] [BorelSpace M] [NormedSpace ℝ W]
  {σ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ ι} {f : M → W}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise norm of a density measurable in the charts is measurable in the charts. -/
theorem ChartMeasurable.normDensity {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (hρ : ChartMeasurable I ρ) : ChartMeasurable I fun x ↦ (ρ x).normDensity :=
  fun x₀ b ↦ (hρ x₀ b).norm

omit [BorelSpace M] in
/-- A density and its pointwise norm have the same measure. -/
@[simp]
theorem densityMeasure_normDensity {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} :
    densityMeasure I (fun x ↦ (ρ x).normDensity) = densityMeasure I ρ := by
  simp only [densityMeasure, chartMeasure, chartValue, Module.Density.normDensity_apply,
    eNorm_norm]

/-- The measure of a sum of densities is at most the sum of their measures, if one of them is
measurable in the charts. -/
theorem densityMeasure_add_le {ρ₁ ρ₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (h₁ : ChartMeasurable I ρ₁) :
    densityMeasure I (ρ₁ + ρ₂) ≤ densityMeasure I ρ₁ + densityMeasure I ρ₂ := by
  refine densityMeasure_le_iff.2 fun x₀ b ↦ Measure.le_iff.2 fun A hA ↦ ?_
  have hadd : ∀ y, chartValue I (ρ₁ + ρ₂) x₀ b y =
      chartValue I ρ₁ x₀ b y + chartValue I ρ₂ x₀ b y := fun _ ↦ rfl
  rw [add_apply, chartMeasure_apply x₀ b hA]
  calc ∫⁻ y in (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' A,
        ‖chartValue I (ρ₁ + ρ₂) x₀ b y‖ₑ ∂b.addHaar
      ≤ ∫⁻ y in (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' A,
        ‖chartValue I ρ₁ x₀ b y‖ₑ + ‖chartValue I ρ₂ x₀ b y‖ₑ ∂b.addHaar :=
        lintegral_mono fun y ↦ by
          rw [hadd]
          exact eNorm_add_le _ _
    _ = chartMeasure I ρ₁ x₀ b A + chartMeasure I ρ₂ x₀ b A := by
        rw [lintegral_add_left' ((h₁ x₀ b).eNorm.mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl)), chartMeasure_apply x₀ b hA,
          chartMeasure_apply x₀ b hA]
    _ ≤ _ := add_le_add (Measure.le_iff'.1 (chartMeasure_le_densityMeasure x₀ b) A)
        (Measure.le_iff'.1 (chartMeasure_le_densityMeasure x₀ b) A)

/-- **A density of finite measure lives where it does not vanish**, if it is measurable in the
charts. -/
theorem ae_densityMeasure_ne_zero {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (hm : ChartMeasurable I ρ) [IsFiniteMeasure (densityMeasure I ρ)] :
    ∀ᵐ x ∂densityMeasure I ρ, ρ x ≠ 0 :=
  ae_densityMeasure_of_forall fun x b ↦ ae_map_extChartAt_symm I
    ((withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target I x)))
    ((ae_withDensity_iff' (hm x b).eNorm).2 (ae_of_all _ fun y hy h0 ↦ hy (by
      rw [chartValue, h0, Module.Density.zero_apply, eNorm_zero])))

/-- A set Haar-null in every chart is null for a density of finite measure. -/
theorem ae_densityMeasure_notMem [FiniteDimensional ℝ E]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    [IsFiniteMeasure (densityMeasure I ρ)] {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0) :
    ∀ᵐ x ∂densityMeasure I ρ, x ∉ N :=
  ae_densityMeasure_of_forall fun x₀ b ↦ ae_map_extChartAt_symm I
    ((withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target I x₀)))
    ((withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_iff' (measurableSet_extChartAt_target I x₀)).2
        ((measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
          b.addHaar Measure.addHaar (hN x₀))).mono fun _ hy hyT h ↦ hy ⟨hyT, h⟩)))

/-- The direction of an integrable density is integrable for its measure. -/
theorem DensityIntegrable.integrable_unit
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hi : DensityIntegrable I ρ) :
    Integrable (fun x ↦ (ρ x).unit) (densityMeasure I ρ) :=
  have := (densityIntegrable_iff_chartMeasurable.1 hi).2
  Manifold.integrable_unit (densityIntegrable_iff_chartMeasurable.1 hi).1

/-- **The vector measure of an integrable density** (Bourbaki, *Variétés* 10.4.3), its direction
with density with respect to its measure, has total mass the integral of the density. -/
theorem withDensityᵥ_unit_univ {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι}
    (hi : DensityIntegrable I ρ) :
    (densityMeasure I ρ).withDensityᵥ (fun x ↦ (ρ x).unit) univ = densityIntegral I ρ := by
  rw [withDensityᵥ_apply hi.integrable_unit MeasurableSet.univ, setIntegral_univ,
    densityIntegral_eq_integral_unit hi]

/-- The total variation of the vector measure of an integrable density is its measure. -/
theorem variation_withDensityᵥ_unit [CompleteSpace W]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hi : DensityIntegrable I ρ) :
    ((densityMeasure I ρ).withDensityᵥ fun x ↦ (ρ x).unit).variation = densityMeasure I ρ := by
  obtain ⟨hm, hf⟩ := densityIntegrable_iff_chartMeasurable.1 hi
  have h1 : (fun x ↦ ‖(ρ x).unit‖ₑ) =ᵐ[densityMeasure I ρ] 1 :=
    (ae_densityMeasure_ne_zero hm).mono fun x hx ↦ by
      dsimp only
      rw [← ofReal_norm, Module.Density.norm_unit hx, ENNReal.ofReal_one, Pi.one_apply]
  rw [Measure.variation_withDensityᵥ hi.integrable_unit, withDensity_congr_ae h1, withDensity_one]

/-- `f • σ` is measurable in the chart at `x₀` on the frames of `b` exactly when `f` is almost
everywhere strongly measurable for the chart measure of `σ`. -/
theorem aestronglyMeasurable_chartValue_smulRight_iff {x₀ : M} {b : Basis ι ℝ E}
    (hσ : AEStronglyMeasurable (chartValue I σ x₀ b)
      (b.addHaar.restrict (extChartAt I x₀).target)) :
    AEStronglyMeasurable (chartValue I (fun x ↦ (σ x).smulRight (f x)) x₀ b)
        (b.addHaar.restrict (extChartAt I x₀).target) ↔
      AEStronglyMeasurable f (chartMeasure I σ x₀ b) :=
  (aestronglyMeasurable_withDensity_eNorm_iff hσ (g := f ∘ (extChartAt I x₀).symm)).symm.trans
    ⟨aestronglyMeasurable_map_extChartAt_symm I ((withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target I x₀))),
    fun h ↦ h.comp_aemeasurable (aemeasurable_extChartAt_symm x₀ b _)⟩

/-- The chart measure of `f • σ` is `‖f‖ₑ` times the chart measure of `σ`. -/
theorem chartMeasure_smulRight {x₀ : M} {b : Basis ι ℝ E}
    (hσ : AEStronglyMeasurable (chartValue I σ x₀ b)
      (b.addHaar.restrict (extChartAt I x₀).target))
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) (chartMeasure I σ x₀ b)) :
    chartMeasure I (fun x ↦ (σ x).smulRight (f x)) x₀ b =
      (chartMeasure I σ x₀ b).withDensity fun x ↦ ‖f x‖ₑ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hφ := aemeasurable_extChartAt_symm (I := I) x₀ b fun y ↦ ‖chartValue I σ x₀ b y‖ₑ
  ext A hA
  have hfA := hf.restrict (s := A)
  rw [chartMeasure, Measure.restrict_map_of_aemeasurable hφ hA] at hfA
  rw [chartMeasure_apply x₀ b hA, withDensity_apply _ hA, chartMeasure,
    Measure.restrict_map_of_aemeasurable hφ hA, lintegral_map' hfA hφ.restrict]
  have hg : AEMeasurable (fun y ↦ ‖f ((extChartAt I x₀).symm y)‖ₑ) _ :=
    hfA.comp_aemeasurable hφ.restrict
  rw [restrict_withDensity', Measure.restrict_restrict' (measurableSet_extChartAt_target I x₀)]
    at hg ⊢
  rw [lintegral_withDensity_eq_lintegral_mul₀' (hσ.eNorm.mono_measure
    (Measure.restrict_mono inter_subset_right le_rfl)) hg, inter_comm (extChartAt I x₀).target]
  exact lintegral_congr fun y ↦ eNorm_smul _ _

/-- **The measure of `f • σ` is `‖f‖ₑ` times the measure of `σ`**, for a real density `σ`
measurable in the charts, of any sign, and `‖f‖ₑ` almost everywhere measurable for that measure.
No separation or countability of `M` is asked. -/
theorem densityMeasure_smulRight (hσ : ChartMeasurable I σ)
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) (densityMeasure I σ)) :
    densityMeasure I (fun x ↦ (σ x).smulRight (f x)) =
      (densityMeasure I σ).withDensity fun x ↦ ‖f x‖ₑ := by
  obtain ⟨g, hg, hgt, hfg⟩ : ∃ g : M → ℝ≥0∞, Measurable g ∧ (∀ x, g x ≠ ∞) ∧
      (fun x ↦ ‖f x‖ₑ) =ᵐ[densityMeasure I σ] g :=
    ⟨fun x ↦ (hf.mk _ x).toNNReal, hf.measurable_mk.ennreal_toNNReal.coe_nnreal_ennreal,
      fun _ ↦ ENNReal.coe_ne_top, hf.ae_eq_mk.mono fun x hx ↦ by
        simp only [← hx]
        exact (ENNReal.coe_toNNReal eNorm_ne_top).symm⟩
  have hY : MeasurableSet {x | g x ≠ 0} := (hg (measurableSet_singleton 0)).compl
  have hgY : g * g⁻¹ = {x | g x ≠ 0}.indicator 1 ∧ g⁻¹ * g = {x | g x ≠ 0}.indicator 1 := by
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;> by_cases hx : g x = 0 <;>
      simp [hx, ENNReal.mul_inv_cancel, ENNReal.inv_mul_cancel, hgt x]
  have hac := fun x₀ b ↦ Measure.absolutelyContinuous_of_le
    (chartMeasure_le_densityMeasure (ρ := σ) x₀ b)
  have hchart : ∀ x₀ b, chartMeasure I (fun x ↦ (σ x).smulRight (f x)) x₀ b =
      (chartMeasure I σ x₀ b).withDensity g := fun x₀ b ↦ by
    rw [chartMeasure_smulRight (hσ x₀ b) (hf.mono_ac (hac x₀ b)),
      withDensity_congr_ae ((hac x₀ b).ae_eq hfg)]
  rw [withDensity_congr_ae hfg]
  refine le_antisymm (densityMeasure_le_iff.2 fun x₀ b ↦ (hchart x₀ b).trans_le
    (withDensity_mono_measure (chartMeasure_le_densityMeasure x₀ b) g)) ?_
  have hle : (densityMeasure I σ).restrict {x | g x ≠ 0} ≤
      (densityMeasure I fun x ↦ (σ x).smulRight (f x)).withDensity g⁻¹ := by
    have h : (densityMeasure I σ).restrict {x | g x ≠ 0} =
        ⨆ (x₀ : M) (b : Basis ι ℝ E), (chartMeasure I σ x₀ b).restrict {x | g x ≠ 0} := by
      simp only [densityMeasure, Measure.restrict_iSup hY]
    refine h.trans_le (iSup₂_le fun x₀ b ↦ ?_)
    rw [← withDensity_indicator_one hY, ← hgY.1, withDensity_mul₀ hg.aemeasurable
      hg.inv.aemeasurable, ← hchart]
    exact withDensity_mono_measure (chartMeasure_le_densityMeasure x₀ b) _
  calc (densityMeasure I σ).withDensity g
      = ((densityMeasure I σ).restrict {x | g x ≠ 0}).withDensity g := by
        rw [← withDensity_indicator hY, (Set.indicator_eq_self (s := {x | g x ≠ 0})).2 fun _ h ↦ h]
    _ ≤ ((densityMeasure I fun x ↦ (σ x).smulRight (f x)).withDensity g⁻¹).withDensity g :=
        withDensity_mono_measure hle g
    _ = (densityMeasure I fun x ↦ (σ x).smulRight (f x)).restrict {x | g x ≠ 0} := by
        rw [← withDensity_mul₀ hg.inv.aemeasurable hg.aemeasurable, hgY.2,
          withDensity_indicator_one hY]
    _ ≤ _ := Measure.restrict_le_self

/-- **`f • σ` is integrable exactly when `f` is integrable for the measure of `σ`**, for a real
density `σ` measurable in the charts, of any sign, and `f` almost everywhere strongly measurable
for that measure. -/
theorem densityIntegrable_smulRight_iff (hσ : ChartMeasurable I σ)
    (hf : AEStronglyMeasurable f (densityMeasure I σ)) :
    DensityIntegrable I (fun x ↦ (σ x).smulRight (f x)) ↔ Integrable f (densityMeasure I σ) := by
  rw [densityIntegrable_iff_chartMeasurable, densityMeasure_smulRight hσ hf.eNorm,
    isFiniteMeasure_withDensity_iff]
  exact ⟨fun h ↦ ⟨hf, hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h.2)⟩, fun h ↦
    ⟨fun x₀ b ↦ (aestronglyMeasurable_chartValue_smulRight_iff (hσ x₀ b)).2 (hf.mono_ac
      (Measure.absolutelyContinuous_of_le (chartMeasure_le_densityMeasure x₀ b))),
      (hasFiniteIntegral_iff_eNorm.1 h.hasFiniteIntegral).ne⟩⟩

/-- **The integral of `f • σ` is the integral of `f` against the measure of `σ`**, for a
nonnegative real density `σ` measurable in the charts and `f` almost everywhere strongly
measurable for that measure (Bourbaki, *Variétés* 10.1.6). -/
theorem densityIntegral_smulRight (hσ₀ : ∀ x b, 0 ≤ σ x b) (hσ : ChartMeasurable I σ)
    (hf : AEStronglyMeasurable f (densityMeasure I σ)) :
    densityIntegral I (fun x ↦ (σ x).smulRight (f x)) = ∫ x, f x ∂densityMeasure I σ := by
  by_cases hi : Integrable f (densityMeasure I σ)
  swap
  · rw [integral_undef hi]
    exact ite_eq_right ((densityIntegrable_smulRight_iff hσ hf).not.2 hi)
  have hd := (densityIntegrable_smulRight_iff hσ hf).2 hi
  obtain ⟨hm, hfin⟩ := densityIntegrable_iff_chartMeasurable.1 hd
  have hne := ae_densityMeasure_ne_zero hm
  rw [densityMeasure_smulRight hσ hf.eNorm, ae_withDensity_iff' hf.eNorm] at hne
  rw [densityIntegral_eq_integral_unit hd, densityMeasure_smulRight hσ hf.eNorm,
    integral_withDensity_eq_integral_toReal_smul₀ hf.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (hne.mono fun x hx ↦ ?_)
  dsimp only
  rw [toReal_eNorm]
  by_cases h0 : f x = 0
  · rw [h0, norm_zero, zero_smul]
  have hσx : σ x ≠ 0 := fun h ↦ hx (eNorm_ne_zero.2 h0) (by rw [h, Module.Density.zero_smulRight])
  rw [Module.Density.unit_smulRight_of_nonneg (hσ₀ x) hσx, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

/-- For a real density `σ` of finite measure, measurable in the charts, `f` is almost everywhere
strongly measurable for the measure of `σ` once `f • σ` is measurable in the charts. -/
theorem aestronglyMeasurable_of_chartMeasurable_smulRight [IsFiniteMeasure (densityMeasure I σ)]
    (hσ : ChartMeasurable I σ) (h : ChartMeasurable I fun x ↦ (σ x).smulRight (f x)) :
    AEStronglyMeasurable f (densityMeasure I σ) :=
  aestronglyMeasurable_densityMeasure_of_forall fun x₀ b ↦
    (aestronglyMeasurable_chartValue_smulRight_iff (hσ x₀ b)).1 (h x₀ b)

/-- **`Manifold.densityIntegrable_smulRight_iff` with no measurability asked of `f`**, for `σ` of
finite measure. -/
theorem densityIntegrable_smulRight_iff_of_isFiniteMeasure
    [IsFiniteMeasure (densityMeasure I σ)] (hσ : ChartMeasurable I σ) :
    DensityIntegrable I (fun x ↦ (σ x).smulRight (f x)) ↔ Integrable f (densityMeasure I σ) :=
  ⟨fun h ↦ (densityIntegrable_smulRight_iff hσ (aestronglyMeasurable_of_chartMeasurable_smulRight
    hσ (densityIntegrable_iff_chartMeasurable.1 h).1)).1 h,
    fun h ↦ (densityIntegrable_smulRight_iff hσ h.1).2 h⟩

/-- **`Manifold.densityIntegral_smulRight` with no measurability asked of `f`**, for `σ` of finite
measure. -/
theorem densityIntegral_smulRight_of_isFiniteMeasure [IsFiniteMeasure (densityMeasure I σ)]
    (hσ₀ : ∀ x b, 0 ≤ σ x b) (hσ : ChartMeasurable I σ) :
    densityIntegral I (fun x ↦ (σ x).smulRight (f x)) = ∫ x, f x ∂densityMeasure I σ := by
  by_cases h : DensityIntegrable I (fun x ↦ (σ x).smulRight (f x))
  · exact densityIntegral_smulRight hσ₀ hσ ((densityIntegrable_smulRight_iff_of_isFiniteMeasure
      hσ).1 h).1
  · rw [integral_undef ((densityIntegrable_smulRight_iff_of_isFiniteMeasure hσ).not.1 h)]
    exact ite_eq_right h

/-- **A density vanishing where a real density `σ` does is `f • σ`**, for an `f` vanishing where
`σ` does and, when the measure of `σ` is finite and both are measurable in the charts, almost
everywhere strongly measurable for that measure. -/
theorem exists_eq_smulRight [IsFiniteMeasure (densityMeasure I σ)] (hσ : ChartMeasurable I σ)
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι} (hρ : ChartMeasurable I ρ)
    (h : ∀ x, σ x = 0 → ρ x = 0) :
    ∃ f : M → W, AEStronglyMeasurable f (densityMeasure I σ) ∧ (∀ x, σ x = 0 → f x = 0) ∧
      ρ = fun x ↦ (σ x).smulRight (f x) := by
  have key : ∀ x, ∃ w : W, (σ x = 0 → w = 0) ∧ ρ x = (σ x).smulRight w := fun x ↦ by
    by_cases hx : σ x = 0
    · exact ⟨0, fun _ ↦ rfl, by rw [h x hx, Module.Density.smulRight_zero]⟩
    obtain ⟨b, hb⟩ := Module.Density.exists_apply_ne_zero hx
    exact ⟨_, fun h ↦ absurd h hx, Module.Density.eq_smulRight_inv_smul (σ x) (ρ x) hb⟩
  choose f hf0 hf using key
  have hρf : ρ = fun x ↦ (σ x).smulRight (f x) := funext hf
  exact ⟨f, aestronglyMeasurable_of_chartMeasurable_smulRight hσ (hρf ▸ hρ), hf0, hρf⟩

end SMulRight

end Manifold
