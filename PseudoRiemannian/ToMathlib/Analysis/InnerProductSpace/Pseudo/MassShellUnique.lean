/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MassShellMeasure
public import PseudoRiemannian.ToMathlib.MeasureTheory.Measure.Haar.Orbit

/-!
# Uniqueness of the Lorentz-invariant measure on a mass shell

## Main statements

* `exists_eq_smul_massShellMeasure` classifies σ-finite invariant measures on a single sheet.
  The null-coordinate boosts enter through transitivity along each null ray.
* `exists_eq_smul_massShellMeasure_iff` characterizes all invariant measures finite on compact
  subsets of the sheet. For the punctured light cone this extends the dimension-three result
  to every spacetime dimension at least three, without light-front coordinates.
* `exists_pos_smul_massShellMeasure` gives a strictly positive finite scale for nonzero measures.

We use the existing proper orthochronous group via its inverse image in the units of the
continuous endomorphism algebra. It is closed there, hence admits Haar measure. This avoids
choosing a measure on a stabilizer, which can be noncompact for null momentum.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal

namespace PseudoInnerProductSpace

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoInnerProductSpace ℝ E] {t : E}

/-- The proper orthochronous group is closed in the units of the endomorphism algebra.
Within the isometry group the weak and strict time inequalities coincide. -/
theorem isClosed_properOrthochronousGroup (hE : coindex E = 1) (ht : IsTimelike t) :
    IsClosed {g : (E →L[ℝ] E)ˣ |
      (ContinuousLinearEquiv.unitsEquiv ℝ E g).toLinearEquiv ∈ properOrthochronousGroup t} := by
  have := finiteDimensional_of_coindex_eq_one hE
  let f := (ContinuousLinearEquiv.toLinearEquivMonoidHom (R := ℝ) (V := E)).comp
    (ContinuousLinearEquiv.unitsEquiv ℝ E).toMonoidHom
  have he : {g | f g ∈ properOrthochronousGroup t} =
      {g | ∀ x y, pseudoInner ℝ (f g x) (f g y) = pseudoInner ℝ x y} ∩
      ({g | (g.val).det = 1} ∩ {g | 0 ≤ pseudoInner ℝ (f g t) t}) := by
    ext g
    simp only [mem_inter_iff, mem_ofPred_eq, mem_properOrthochronousGroup_iff hE ht]
    have hd : LinearEquiv.det (f g) = 1 ↔ g.val.det = 1 := by
      rw [Units.ext_iff, LinearEquiv.coe_det, Units.val_one]
      rfl
    rw [hd]
    refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.le⟩, fun h ↦ ⟨h.1, h.2.1, ?_⟩⟩
    have hu : IsTimelike (f g t) := by rw [IsTimelike, h.1]; exact ht
    exact lt_of_le_of_ne h.2.2 (hu.inner_ne_zero hE ht.isCausal).symm
  have hc (x : E) : Continuous fun g ↦ f g x :=
    (Units.continuous_val : Continuous (Units.val : (E →L[ℝ] E)ˣ → _)).clm_apply continuous_const
  refine he.symm ▸ IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ((hc x).pseudoInner (hc y)) continuous_const
  · exact isClosed_eq (ContinuousLinearMap.continuous_det.comp Units.continuous_val)
      continuous_const
  · exact isClosed_le continuous_const ((hc t).pseudoInner continuous_const)

/-- Invariance under the proper orthochronous group determines a σ-finite measure carried by
one orbit up to scale, including when a stabilizer is noncompact. -/
theorem exists_eq_smul_of_properOrthochronousGroup [MeasurableSpace E] [BorelSpace E]
    (hE : coindex E = 1) (ht : IsTimelike t) {s : Set E} {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (hn : ν ≠ 0)
    (hs : ∀ p ∈ s, ∀ q ∈ s, ∃ L ∈ properOrthochronousGroup t, L p = q)
    (hμ : ∀ᵐ p ∂μ, p ∈ s) (hν : ∀ᵐ p ∂ν, p ∈ s)
    (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ)
    (hj : ∀ L ∈ properOrthochronousGroup t, ν.map L = ν) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • ν := by
  have := finiteDimensional_of_coindex_eq_one hE
  let f := (ContinuousLinearEquiv.toLinearEquivMonoidHom (R := ℝ) (V := E)).comp
    (ContinuousLinearEquiv.unitsEquiv ℝ E).toMonoidHom
  let H := (properOrthochronousGroup t).comap f
  have hc : IsClosed (H : Set (E →L[ℝ] E)ˣ) := isClosed_properOrthochronousGroup hE ht
  have : LocallyCompactSpace (E →L[ℝ] E) := .of_finiteDimensional_of_complete ℝ _
  have : SecondCountableTopology (E →L[ℝ] E)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : LocallyCompactSpace H := hc.locallyCompactSpace
  have : SecondCountableTopology H :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : MeasurableMul₂ H := ⟨continuous_mul.measurable⟩
  have : MeasurableInv H := ⟨continuous_inv.measurable⟩
  let act : MulAction H E := MulAction.compHom E (f.comp H.subtype)
  have hact : @MeasurableSMul₂ H E act.toSMul _ _ := by
    have he : Continuous fun z : H × E ↦ z.1.val.val z.2 :=
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
        continuous_snd
    exact ⟨he.measurable⟩
  refine @Measure.exists_eq_smul_of_transitive H E _ _ _ _ _ act hact
    Measure.haar _ _ _ s μ ν _ _ hn ?_ hμ hν
    (fun g ↦ hi (f g.val) g.property) (fun g ↦ hj (f g.val) g.property)
  intro p hp q hq
  obtain ⟨L, hL, he⟩ := hs p hp q hq
  exact ⟨⟨L.toContinuousLinearEquiv.toUnit, hL⟩, he⟩

end Group

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] [MeasurableSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [BorelSpace E] [T2Space E] {t : E} {m : ℝ} {μ : Measure E}

omit [BorelSpace E] in
/-- Local finiteness on the shell itself suffices for σ-finiteness in the ambient space.
The punctured cone is locally closed. -/
theorem sigmaFinite_of_ae_mem_massShell [FiniteDimensional ℝ E]
    (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m)
    (hf : ∀ K, IsCompact K → K ⊆ massShell t m → μ K < ∞) : SigmaFinite μ := by
  have : LocallyCompactSpace E := .of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.secondCountableTopology
  have hs : IsLocallyClosed (massShell t m) :=
    (isClosed_eq (continuous_id.pseudoInner continuous_id) continuous_const).isLocallyClosed.inter
      (isOpen_lt continuous_const (continuous_pseudoInner_left t)).isLocallyClosed
  have : LocallyCompactSpace (massShell t m) := hs.locallyCompactSpace
  obtain ⟨K, hK, he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace (massShell t m))
  refine ⟨⟨⟨fun n ↦ K n ∪ (massShell t m)ᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : K n ⊆ massShell t m := (subset_iUnion K n).trans_eq he
    have hz : μ (massShell t m)ᶜ = 0 := hμ
    exact lt_of_le_of_lt (measure_union_le _ _) (by rw [hz, add_zero]; exact hf _ (hK n) hsub)
  · rw [← iUnion_union, he, union_compl_self]

/-- Every shell measure is σ-finite, including the punctured cone in dimension two. -/
theorem sigmaFinite_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    SigmaFinite (massShellMeasure hE ht m) := by
  have := finiteDimensional_of_coindex_eq_one hE
  refine sigmaFinite_of_ae_mem_massShell (ae_mem_massShell hE ht m) fun K hK hs ↦
    massShellMeasure_lt_top_of_isCompact hE ht hK (.inr ?_)
  exact fun hz ↦ (IsFutureCausal.of_mem_massShell (hs hz)).ne_zero rfl

/-- **Uniqueness for σ-finite measures** carried by one future shell. The dimension condition
is precisely the transitivity range of the proper orthochronous group. -/
theorem exists_eq_smul_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) [SigmaFinite μ] (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m)
    (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • massShellMeasure hE ht m := by
  by_cases hn : μ = 0
  · exact ⟨0, ENNReal.zero_ne_top, by rw [hn, zero_smul]⟩
  have : NeZero μ := ⟨hn⟩
  have hne := (massShellMeasure_ne_zero_iff hE ht m).2 hμ.exists
  have := finiteDimensional_of_coindex_eq_one hE
  have := sigmaFinite_massShellMeasure hE ht m
  have : IsNormableSpace ℝ E := isNormableSpace_of_finiteDimensional
  let := IsNormableSpace.toSeminormedAddCommGroup ℝ E
  let := IsNormableSpace.toNormedSpace ℝ E
  let : NormedAddCommGroup E := NormedAddCommGroup.ofSeparation fun x hx ↦
    (Metric.inseparable_iff.2 (by rwa [dist_zero_right] : dist x 0 = 0)).eq
  exact exists_eq_smul_of_properOrthochronousGroup hE ht hne
    (fun _ hp _ hq ↦ exists_mem_properOrthochronousGroup_apply_eq_of_ne hE ht horb hp hq)
    hμ (ae_mem_massShell hE ht m) hi (fun _ hL ↦ map_massShellMeasure hE ht hL m)

/-- Nonzero invariant measures have strictly positive finite scale. -/
theorem exists_pos_smul_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) [SigmaFinite μ] (hn : μ ≠ 0)
    (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m) (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ μ = c • massShellMeasure hE ht m := by
  obtain ⟨c, hc, he⟩ := exists_eq_smul_massShellMeasure hE ht horb hμ hi
  exact ⟨c, pos_iff_ne_zero.2 fun h ↦ hn (by simpa [h] using he), hc.lt_top, he⟩

/-- **Characterization by support, finiteness on compact subsets of the orbit, and invariance.**
This includes the zero measure and, in spacetime dimension at least three, mass zero. -/
theorem exists_eq_smul_massShellMeasure_iff (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) :
    (∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • massShellMeasure hE ht m) ↔
      μ (massShell t m)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ massShell t m → μ K < ∞) ∧
      ∀ L ∈ properOrthochronousGroup t, μ.map L = μ := by
  have := finiteDimensional_of_coindex_eq_one hE
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Measure.ae_smul_measure (ae_mem_massShell hE ht m) c, fun K hK hs ↦ ?_, fun L hL ↦ ?_⟩
    · rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (massShellMeasure_lt_top_of_isCompact hE ht hK
        (.inr fun hz ↦ (IsFutureCausal.of_mem_massShell (hs hz)).ne_zero rfl))
    · have h : Measurable L := L.continuous_of_finiteDimensional.measurable
      rw [Measure.map_smul c h.aemeasurable, map_massShellMeasure hE ht hL m]
  · rintro ⟨hμ, hf, hi⟩
    have hs : ∀ᵐ p ∂μ, p ∈ massShell t m := hμ
    have := sigmaFinite_of_ae_mem_massShell hs hf
    exact exists_eq_smul_massShellMeasure hE ht horb hs hi

/-- **Radon uniqueness with a unique normalization.** For a nonzero invariant Radon measure
supported on a massive future sheet, the proportionality constant is positive and finite.
The zero measure would force zero scale. -/
theorem existsUnique_pos_smul_massShellMeasure_of_regular (hE : coindex E = 1)
    (ht : IsTimelike t) (hm : m ≠ 0) [μ.Regular] (hn : μ ≠ 0)
    (hs : μ.support ⊆ massShell t m) (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃! c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ μ = c • massShellMeasure hE ht m := by
  have := finiteDimensional_of_coindex_eq_one hE
  have hμ : ∀ᵐ p ∂μ, p ∈ massShell t m :=
    Filter.mem_of_superset Measure.support_mem_ae_of_regular hs
  have := sigmaFinite_of_ae_mem_massShell hμ fun _ hK _ ↦ hK.measure_lt_top
  obtain ⟨c, hc⟩ := exists_pos_smul_massShellMeasure hE ht (.inl hm) hn hμ hi
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  have := sigmaFinite_massShellMeasure hE ht m
  have : NeZero (massShellMeasure hE ht m) := ⟨massShellMeasure_ne_zero hE ht hm⟩
  have he := hd.2.2.symm.trans hc.2.2
  rw [← withDensity_const, ← withDensity_const] at he
  exact ((withDensity_eq_iff_of_sigmaFinite measurable_const.aemeasurable
    measurable_const.aemeasurable).1 he).exists.choose_spec

end PseudoInnerProductSpace
