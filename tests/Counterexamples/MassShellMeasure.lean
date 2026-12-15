/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MassShellUnique
public import tests.Counterexamples.DoubleCone

/-!
# Counterexamples for the mass-shell measure statements

## Main statements

* `not_map_volume_massShellPoint` exhibits a proper boost which fails to preserve spatial
  Lebesgue measure on the unit hyperbola.
* `one_null_ray_not_proportional` restricts the invariant cone measure to one null ray.
* `two_sheets_not_proportional` exhibits two invariant nonzero Radon measures with distinct
  relative weights on the two sheets in spacetime dimension one.
-/

@[expose] public section

open MeasureTheory PseudoInnerProductSpace Set Module
open scoped ENNReal

namespace Counterexample.MassShellMeasure

section Boost

attribute [local instance] prodDiff

/-- Only the weighting in `map_massShellAction` is removed. The mass is positive, the spatial
measure is Lebesgue, and the same proper orthochronous isometry preserves the weighted measure.
At the image of the rest vector the energy is `5/4`, so the Jacobian at rest is not one. -/
theorem not_map_volume_massShellPoint :
    let γ := massShellPoint (X := ℝ) 1
    ∃ L ∈ properOrthochronousGroup ((1, 0) : ℝ × ℝ),
      ((volume.withDensity (massShellDensity 1)).map γ).map L =
        (volume.withDensity (massShellDensity 1)).map γ ∧
      (volume.map γ).map L ≠ volume.map γ := by
  let γ := massShellPoint (X := ℝ) 1
  have ht : IsTimelike ((1, 0) : ℝ × ℝ) := by simp [IsTimelike]
  have hE : coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff, finrank_self]
  have hp : ((1, 0) : ℝ × ℝ) ∈ massShell (1, 0) 1 := by simp
  have hq : ((5 / 4, 3 / 4) : ℝ × ℝ) ∈ massShell (1, 0) 1 := by
    norm_num [Real.inner_apply]
  obtain ⟨L, hL, hrest⟩ :=
    exists_mem_properOrthochronousGroup_apply_eq hE ht one_ne_zero hp hq
  have hb : BijOn L (massShell (1, 0) 1) (massShell (1, 0) 1) := by
    refine ⟨mapsTo_massShell hE ht hL _, L.injective.injOn, fun p h ↦ ?_⟩
    exact ⟨L.symm p, mapsTo_massShell hE ht (inv_mem hL) _ h, L.apply_symm_apply p⟩
  have hiso := properOrthochronousGroup_le_isometryGroup _ hL
  let f := massShellAction 1 L
  have hg : Measurable γ := (continuous_massShellPoint 1).measurable
  have hf : Continuous f := continuous_massShellAction 1 L
  have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hx (x : ℝ) := massShellEnergy_pos one_ne_zero x
  have he : L ∘ γ = γ ∘ f :=
    funext fun x ↦ (massShellPoint_action hb.mapsTo (hx x)).1.symm
  refine ⟨L, hL, ?_, ?_⟩
  · rw [Measure.map_map hl hg, he, ← Measure.map_map hg hf.measurable]
    exact congrArg (Measure.map γ) (map_massShellAction volume hiso hb)
  intro h
  have hvol := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map hl hg, Measure.map_map measurable_snd (hl.comp hg),
    Measure.map_map measurable_snd hg] at hvol
  have hv : (volume : Measure ℝ).map f = volume :=
    hvol.trans (Measure.map_id (μ := (volume : Measure ℝ)))
  have hb' : BijOn f univ univ := by
    have hu : {x : ℝ | 0 < massShellEnergy 1 x} = univ := eq_univ_of_forall hx
    simpa only [hu] using bijOn_massShellAction hb
  let d := fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|
  have hd : (volume.withDensity d).map f = (volume : Measure ℝ) := by
    have hj := map_withDensity_abs_det_fderiv_eq_addHaar volume
      MeasurableSet.univ.nullMeasurableSet
      (fun x _ ↦ (differentiableAt_massShellAction L (hx x)).hasFDerivAt.hasFDerivWithinAt)
      hb'.injOn
    rw [hb'.image_eq, Measure.restrict_univ] at hj
    exact hj
  have hde : d = fun x ↦ ENNReal.ofReal |(L (γ x)).1 / massShellEnergy 1 x| := by
    funext x
    unfold d f
    rw [det_fderiv_massShellAction hiso (hx x), abs_mul, abs_det_of_mem_isometryGroup hiso,
      one_mul]
  have hdc : Continuous d := by
    rw [hde]
    have hc : Continuous L := L.continuous_of_finiteDimensional
    refine ENNReal.continuous_ofReal.comp ?_
    exact ((hc.comp (continuous_massShellPoint 1)).fst.div (continuous_massShellEnergy 1)
      (fun x ↦ (hx x).ne')).abs
  have hd1 : volume.withDensity d = (volume : Measure ℝ).withDensity 1 := by
    rw [withDensity_one]
    exact (hf.measurableEmbedding (injOn_univ.mp hb'.injOn)).map_injective (hd.trans hv.symm)
  have heq := (withDensity_eq_iff_of_sigmaFinite hdc.measurable.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable).1 hd1
  have hzero := congrFun (Measure.eq_of_ae_eq heq hdc continuous_const) 0
  have hg0 : γ 0 = (1, 0) := by simp [γ, massShellPoint, massShellEnergy]
  simp only [hde, hg0, hrest] at hzero
  norm_num [massShellEnergy, ENNReal.ofReal_eq_one] at hzero

/-- Only the transitivity range `m ≠ 0 ∨ finrank ℝ E ≠ 2` of
`exists_pos_smul_massShellMeasure` fails. Restriction to one null ray gives a nonzero
σ-finite invariant measure carried by the future cone, vanishing on the other ray. -/
theorem one_null_ray_not_proportional :
    ∃ (hE : coindex (ℝ × ℝ) = 1) (ht : IsTimelike ((1, 0) : ℝ × ℝ)) (μ : Measure (ℝ × ℝ)),
      SigmaFinite μ ∧ μ ≠ 0 ∧ (∀ᵐ p ∂μ, p ∈ massShell (1, 0) 0) ∧
      (∀ L ∈ properOrthochronousGroup (1, 0), μ.map L = μ) ∧
      ¬ ∃ c : ℝ≥0∞, μ = c • massShellMeasure hE ht 0 := by
  have ht : IsTimelike ((1, 0) : ℝ × ℝ) := by simp [IsTimelike]
  have hE : coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff, finrank_self]
  have hd : finrank ℝ (ℝ × ℝ) = 2 := by simp
  let ν := massShellMeasure hE ht 0
  let S := {p : ℝ × ℝ | 0 < p.2}
  have hs : IsOpen S := isOpen_lt continuous_const continuous_snd
  have hν : ∀ᵐ p ∂ν, p ∈ massShell (1, 0) 0 := ae_mem_massShell hE ht 0
  have : SigmaFinite ν := sigmaFinite_massShellMeasure hE ht 0
  have hpos (p : ℝ × ℝ) (hp : p ∈ massShell (1, 0) 0) (U : Set (ℝ × ℝ))
      (ho : IsOpen U) (hu : p ∈ U) : 0 < ν U := by
    have h : p ∈ ν.support := by
      rw [support_massShellMeasure]
      exact subset_closure hp
    exact (Measure.mem_support_iff_forall _).1 h U (ho.mem_nhds hu)
  have hp := hpos (1, 1) (by simp) S hs (by simp [S])
  have hn := hpos (1, -1) (by simp) {p | p.2 < 0}
    (isOpen_lt continuous_snd continuous_const) (by simp)
  have hnc : 0 < ν Sᶜ := by
    refine hn.trans_le (measure_mono ?_)
    intro p h
    simp only [mem_ofPred_eq] at h
    simpa [S] using h.le
  have hne : ν.restrict S ≠ 0 := Measure.restrict_eq_zero.not.2 hp.ne'
  refine ⟨hE, ht, ν.restrict S, inferInstance, hne, ae_restrict_of_ae hν, ?_, ?_⟩
  · intro L hL
    have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
    have he : L ⁻¹' S =ᵐ[ν] S := by
      filter_upwards [hν] with p hp'
      have hq := mapsTo_massShell hE ht hL 0 hp'
      have hr := (exists_mem_properOrthochronousGroup_apply_eq_iff_sameRay hE ht hd hp' hq).1
        ⟨L, hL, rfl⟩
      obtain ⟨c, hc, hcp⟩ := hr.exists_pos_left (IsFutureCausal.of_mem_massShell hp').ne_zero
        (IsFutureCausal.of_mem_massShell hq).ne_zero
      have hiff : 0 < (L p).2 ↔ 0 < p.2 := by
        rw [← hcp, Prod.smul_snd, smul_eq_mul, mul_pos_iff_of_pos_left hc]
      exact hiff
    calc
      _ = (ν.restrict (L ⁻¹' S)).map L := congrArg (Measure.map L)
        (Measure.restrict_congr_set he.symm)
      _ = _ := by
        rw [← Measure.restrict_map hl hs.measurableSet, map_massShellMeasure hE ht hL]
  · rintro ⟨c, hc⟩
    have h0 : c ≠ 0 := fun h ↦ hne (by simpa [h] using hc)
    have hzero : (ν.restrict S) Sᶜ = 0 := by
      rw [Measure.restrict_apply hs.measurableSet.compl, compl_inter_self, measure_empty]
    rw [hc, smul_apply, smul_eq_mul] at hzero
    exact mul_ne_zero h0 hnc.ne' hzero

/-- Only invariance in `exists_pos_smul_massShellMeasure` fails. The nonzero finite atom at
rest is carried by the future unit hyperbola and a proper boost moves it. -/
theorem rest_atom_not_proportional :
    ∃ (hE : coindex (ℝ × ℝ) = 1) (ht : IsTimelike ((1, 0) : ℝ × ℝ)) (μ : Measure (ℝ × ℝ)),
      SigmaFinite μ ∧ μ ≠ 0 ∧ (∀ᵐ p ∂μ, p ∈ massShell (1, 0) 1) ∧
      ¬ ∃ c : ℝ≥0∞, μ = c • massShellMeasure hE ht 1 := by
  have ht : IsTimelike ((1, 0) : ℝ × ℝ) := by simp [IsTimelike]
  have hE : coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff, finrank_self]
  have hp : ((1, 0) : ℝ × ℝ) ∈ massShell (1, 0) 1 := by simp
  have hq : ((5 / 4, 3 / 4) : ℝ × ℝ) ∈ massShell (1, 0) 1 := by
    norm_num [Real.inner_apply]
  obtain ⟨L, hL, he⟩ :=
    exists_mem_properOrthochronousGroup_apply_eq hE ht one_ne_zero hp hq
  have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
  let μ := Measure.dirac ((1, 0) : ℝ × ℝ)
  refine ⟨hE, ht, μ, inferInstance, NeZero.ne _, by simp [μ], ?_⟩
  rintro ⟨c, hc⟩
  have hi : μ.map L = μ := by
    rw [hc, Measure.map_smul c hl.aemeasurable, map_massShellMeasure hE ht hL]
  rw [Measure.map_dirac' hl, he] at hi
  have h := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν {(1, 0)}) hi
  norm_num [μ, Prod.ext_iff] at h

end Boost

open Counterexample.DoubleCone

/-- At mass one the full quadric in dimension one consists of the two time directions. -/
theorem unit_quadric_real :
    {p : ℝ | pseudoInner ℝ p p = (1 : ℝ) ^ 2} = {1, -1} := by
  ext p
  simp only [mem_ofPred_eq, pseudoInner_eq_inner, Real.inner_apply, ← sq,
    sq_eq_sq_iff_eq_or_eq_neg, mem_insert_iff, mem_singleton_iff]

/-- Every proper orthochronous isometry of the timelike line fixes the two sheets separately. -/
theorem fixes_one {L : ℝ ≃ₗ[ℝ] ℝ} (h : L ∈ properOrthochronousGroup 1) : L 1 = 1 := by
  have hp : (1 : ℝ) ∈ massShell 1 1 := by simp
  have hm := mapsTo_massShell coindex_real isTimelike_one h 1 hp
  have hq : L 1 ∈ ({1, -1} : Set ℝ) := unit_quadric_real ▸ hm.1
  rcases hq with he | he
  · exact he
  have hn : L 1 = -1 := he
  norm_num [hn] at hm

/-- Only concentration on the future sheet in `exists_pos_smul_massShellMeasure` is dropped.
Both measures are nonzero, Radon, invariant and concentrated on the full mass-one quadric.
They give weights `(1,1)` and `(1,2)` to its two points. -/
theorem two_sheets_not_proportional :
    ∃ μ ν : Measure ℝ, μ ≠ 0 ∧ ν ≠ 0 ∧ μ.Regular ∧ ν.Regular ∧
      (∀ᵐ p ∂μ, pseudoInner ℝ p p = (1 : ℝ) ^ 2) ∧
      (∀ᵐ p ∂ν, pseudoInner ℝ p p = (1 : ℝ) ^ 2) ∧
      (∀ L ∈ properOrthochronousGroup (1 : ℝ), μ.map L = μ ∧ ν.map L = ν) ∧
      ¬ ∃ c : ℝ≥0∞, ν = c • μ := by
  let μ := Measure.dirac (1 : ℝ) + Measure.dirac (-1)
  let ν := μ + Measure.dirac (-1)
  have hp : μ {1} = 1 := by norm_num [μ]
  have hn : μ {-1} = 1 := by norm_num [μ]
  have hp' : ν {1} = 1 := by norm_num [ν, hp]
  have hn' : ν {-1} = 2 := by norm_num [ν, hn]
  refine ⟨μ, ν, fun h ↦ ?_, fun h ↦ ?_, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · simp [h] at hp
  · simp [h] at hp'
  · simp [μ, ae_add_measure_iff]
  · simp [ν, μ, ae_add_measure_iff]
  · intro L hL
    have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
    simp only [ν, μ, Measure.map_add _ _ hl, Measure.map_dirac' hl, map_neg, fixes_one hL,
      and_self]
  rintro ⟨c, hc⟩
  rw [hc, smul_apply, hp, smul_eq_mul, mul_one] at hp'
  rw [hc, smul_apply, hn, smul_eq_mul, mul_one, hp'] at hn'
  norm_num at hn'

/-- Only the nonzero hypothesis of `exists_pos_smul_massShellMeasure` fails.
The zero measure is invariant, σ-finite and concentrated on the future mass-one sheet. -/
theorem zero_not_pos_smul :
    SigmaFinite (0 : Measure ℝ) ∧ (∀ᵐ p ∂(0 : Measure ℝ), p ∈ massShell 1 1) ∧
      (∀ L ∈ properOrthochronousGroup (1 : ℝ), (0 : Measure ℝ).map L = 0) ∧
      ¬ ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
        (0 : Measure ℝ) = c • massShellMeasure coindex_real isTimelike_one 1 := by
  refine ⟨inferInstance, by simp, fun _ _ ↦ by simp, ?_⟩
  rintro ⟨c, hc, -, he⟩
  exact (Measure.ennreal_smul_eq_zero.mp he.symm).elim hc.ne'
    (massShellMeasure_ne_zero coindex_real isTimelike_one one_ne_zero)

/-- Only time orientation in `map_massShellMeasure_of_mem_isometryGroup` fails.
Reflection is a linear isometry and exchanges the two time directions. -/
theorem reflection_not_invariant :
    ∃ L ∈ isometryGroup ℝ, ¬ 0 < pseudoInner ℝ (L 1) 1 ∧
      (massShellMeasure coindex_real isTimelike_one 1).map L ≠
        massShellMeasure coindex_real isTimelike_one 1 := by
  let μ := massShellMeasure coindex_real isTimelike_one 1
  let L : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.neg ℝ
  refine ⟨L, neg_mem_isometryGroup, by norm_num [L], ?_⟩
  intro hi
  have : NeZero μ := ⟨massShellMeasure_ne_zero coindex_real isTimelike_one one_ne_zero⟩
  have ha : ∀ᵐ x ∂μ, x ∈ massShell 1 1 := ae_mem_massShell coindex_real isTimelike_one 1
  have hb : ∀ᵐ x ∂μ.map L, x ∈ massShell 1 1 := by rw [hi]; exact ha
  have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
  obtain ⟨x, hx, hx'⟩ := (ha.and ((ae_map_iff hl.aemeasurable
    (measurableSet_massShell 1 1)).1 hb)).exists
  have hp : 0 < pseudoInner ℝ x 1 := hx.2
  have hn : 0 < pseudoInner ℝ (-x) 1 := hx'.2
  rw [pseudoInner_neg_left] at hn
  exact (neg_pos.mp hn).not_ge hp.le

/-- Only σ-finiteness in `exists_pos_smul_massShellMeasure` fails. Infinite mass at the
future point gives an invariant measure which admits no finite normalization. -/
theorem infinite_atom_not_proportional :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ (∀ᵐ p ∂μ, p ∈ massShell 1 1) ∧
      (∀ L ∈ properOrthochronousGroup (1 : ℝ), μ.map L = μ) ∧
      ¬ ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • massShellMeasure coindex_real isTimelike_one 1 := by
  let μ : Measure ℝ := (∞ : ℝ≥0∞) • Measure.dirac 1
  have hμ : μ {1} = ∞ := by simp [μ]
  refine ⟨μ, fun h ↦ ?_, Measure.ae_smul_measure (by simp) ∞, ?_, ?_⟩
  · simp [h] at hμ
  · intro L hL
    have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
    rw [Measure.map_smul _ hl.aemeasurable, Measure.map_dirac' hl, fixes_one hL]
  rintro ⟨c, hc, he⟩
  have := sigmaFinite_massShellMeasure coindex_real isTimelike_one 1
  rw [he, smul_apply, smul_eq_mul] at hμ
  exact (ENNReal.mul_lt_top hc.lt_top measure_singleton_lt_top).ne hμ

end Counterexample.MassShellMeasure
