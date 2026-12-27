/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Density

/-!
# The measure of a density

A density `ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι` on a real manifold carries a
positive measure (Bourbaki, *Variétés* 10.1.6): in the chart at `x₀`, read on the chart frame of a
basis `b` of the model, it is the image of `‖ρ (b)‖ · b.addHaar`. This file defines it as the
supremum of these chart measures, with no partition and no choice of chart or basis.

## Main definitions

* `Manifold.chartValue I ρ x₀ b`: `ρ` read in the chart at `x₀` on the chart frame of `b`.
* `Manifold.chartMeasure I ρ x₀ b`: the image in `M` of `‖chartValue I ρ x₀ b‖ₑ · b.addHaar` on
  the target of the chart.
* `Manifold.densityMeasure I ρ`: the supremum of the chart measures.
* `Manifold.ChartMeasurable I ρ`: every chart reading is almost everywhere strongly measurable.

## Main statements

* `MeasureTheory.Measure.restrict_iSup_eq_of_restrict_eq`: measures carried by measurable sets and
  agreeing on the overlaps are the restrictions of their supremum; no countability.
* `Manifold.chartMeasure_restrict_eq`: two chart measures agree on the common chart domain.
* `Manifold.restrict_densityMeasure`: on every chart domain the measure of `ρ` is its chart
  measure, for every manifold, without countability.

## Implementation notes

The file is over `ℝ`: a chart measure is moved between charts by Mathlib's change of variables
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`, which is real. Bourbaki states
10.1.6 over every locally compact field; the general case needs that change of variables over a
locally compact field. The supremum is taken in the complete lattice of measures, so `M` need not
be Hausdorff or second countable, the model may have corners, and the frames may be indexed by any
finite type `ι`. When the model has no basis indexed by `ι` the supremum is empty and the measure
is `0`.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.6.
-/

@[expose] public section

open Set MeasureTheory Module Function
open scoped Manifold ENNReal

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

end MeasureTheory.Measure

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
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) := by
  have h := (measurableSet_extChartAt_target I x).subtype_image
    ((continuousOn_extChartAt_symm x).domRestrict.measurable hA)
  rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h

variable [IsManifold I 1 M] {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W]

/-- A density read in the chart at `x₀` on the chart frame of a family `b` of vectors of the
model: at `y`, its value on the image of `b` in the tangent space at the point `y` names. -/
def chartValue [Module ℝ W] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) (x₀ : M)
    (b : ι → E) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ b)

/-- The measure of a density on the domain of the chart at `x₀`: the image of `‖ρ (b)‖ₑ` times
the Haar measure of the basis `b` on the target of the chart. It does not depend on `b`. -/
def chartMeasure [Module ℝ W] [MeasurableSpace M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι)
    (x₀ : M) (b : Basis ι ℝ E) : Measure M :=
  ((b.addHaar.restrict (extChartAt I x₀).target).withDensity
    fun y ↦ ‖chartValue I ρ x₀ b y‖ₑ).map (extChartAt I x₀).symm

/-- **The measure of a density** (Bourbaki, *Variétés* 10.1.6): the supremum of its chart
measures, over every chart of the atlas and every basis of the model. For a real density `ρ ≥ 0`
it is Bourbaki's measure of `ρ`; in general that of `‖ρ‖`. -/
def densityMeasure [Module ℝ W] [MeasurableSpace M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) : Measure M :=
  ⨆ (x₀ : M) (b : Basis ι ℝ E), chartMeasure I ρ x₀ b

/-- A density is *measurable in the charts* when every chart reading is almost everywhere strongly
measurable on the target of its chart. As for `MeasureTheory.Integrable`, this belongs to
integrability: `MeasureTheory.Measure.withDensity` takes a lower integral, so two densities of
measure zero can have a sum of positive measure. -/
def ChartMeasurable [Module ℝ W] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) : Prop :=
  ∀ (x₀ : M) (b : Basis ι ℝ E),
    AEStronglyMeasurable (chartValue I ρ x₀ b) (b.addHaar.restrict (extChartAt I x₀).target)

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

end Overlap

end Manifold
