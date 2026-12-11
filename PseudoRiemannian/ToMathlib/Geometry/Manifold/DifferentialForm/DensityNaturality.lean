/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Density
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Pullback
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity
-- `Diffeomorph.toPartialDiffeomorph` (`univ` source and target) has no exposed body or API
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Naturality of the density integral along partial diffeomorphisms

A partial diffeomorphism `Φ : M ⇀ N` (Mathlib's `PartialDiffeomorph`, of any class `m ≠ 0`)
carries the integral of a density `ρ` on `N` over `Φ.target` to the integral of its pullback
`x b ↦ ρ (Φ x) (dΦ x ∘ b)` over `Φ.source`: the invariance of the measure defined by a twisted
form under diffeomorphisms (Bourbaki, *Variétés* 10.4), in local form. Bourbaki defines that
measure on a Hausdorff manifold (10.4.3); here no separation, countability or orientation is
assumed.

## Main statements

* `Manifold.densityIntegrable_comp_partialDiffeomorph_iff`,
  `Manifold.densityIntegral_comp_partialDiffeomorph`: integrability and the integral are preserved;
  `Manifold.densityIntegral_comp_partialDiffeomorph_of_subset` for a density supported in
  `Φ.target`, and `Manifold.densityIntegral_comp_diffeomorph_of_ne_zero` for a diffeomorphism.
* `Manifold.densityIntegral_volumeDensity_comp_partialDiffeomorph`: isometries preserve the volume
  integral, in any signature.
* `Manifold.densityIntegral_abs_image_eq`, `Manifold.densityIntegral_abs_image_eq_of_diffeomorph`:
  a (partial) diffeomorphism preserving a top form `σ` preserves the integrals of `|σ|`;
  `Manifold.exists_densityIntegral_abs_flow_image_eq` does so locally for a family `φ t`, such as a
  local flow, that preserves `σ` and satisfies `φ (t₀ - t) ∘ φ (t₀ + t) = id` near a point.

## Implementation notes

`Manifold.densityIntegrable_and_densityIntegral_comp_partialDiffeomorph` matches a chart partition
of the support of `ρ` in `Φ.target` with one of the pulled-back support, piece by piece across
`Φ`; chart-measurability pulls back by the Lusin–Souslin theorem across `Φ⁻¹`. The `|det|` law
cannot be dropped (`ρ x b = (b 0)²` on `ℝ` is not preserved by `x ↦ 2 x`), nor can `m ≠ 0` (the
homeomorphism `x ↦ x + c x`, `c` the Cantor function, has derivative `1` almost everywhere and maps
`[0, 1]` onto `[0, 2]`).

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.4.
-/

@[expose] public section

open Set MeasureTheory Module Function Filter
open scoped Manifold Topology ContDiff

noncomputable section

section Naturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
  [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J 1 N]
  [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)] in
open Classical in
/-- The pullback of a density along a partial diffeomorphism of class `m ≠ 0`, restricted to its
source, obeys the `|det|` law. -/
theorem Manifold.comp_partialDiffeomorph_abs_det_smul {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) (x : M) (L : E →L[ℝ] E)
    (b : Fin n → E) :
    (if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ ⇑L ∘ b) else 0) =
      |L.det| • (if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) := by
  by_cases hx : x ∈ Φ.source
  · rw [ite_eq_left hx, ite_eq_left hx]
    obtain ⟨e, he⟩ : ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace J (Φ x),
        (e : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) = mfderiv I J Φ x :=
      ⟨_, (Φ.isLocalDiffeomorphAt I J m hx).mfderivToContinuousLinearEquiv_coe hm⟩
    rw [← he]
    refine (congrArg (ρ (Φ x)) (funext fun i ↦ ?_)).trans
      ((hρ (Φ x) ((e : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)).comp
        (L.comp (e.symm : TangentSpace J (Φ x) →L[ℝ] TangentSpace I x)))
          (⇑(e : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) ∘ b)).trans
        (congrArg (fun r : ℝ ↦ |r| • _) (LinearMap.det_conj _ e.toLinearEquiv)))
    exact congrArg e (congrArg L (e.symm_apply_apply (b i)).symm)
  · rw [ite_eq_right hx, ite_eq_right hx, smul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
  [NormedSpace ℝ W] [IsManifold I 1 M] [IsManifold J 1 N] in
open Classical in
/-- Pulling back along `Φ`, restricted to the source, and then along `Φ⁻¹`, restricted to the
target, returns the density restricted to the target. -/
theorem Manifold.comp_partialDiffeomorph_symm_comp {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m) (ρ : Π y : N, (Fin n → TangentSpace J y) → W) :
    (fun y b ↦ if y ∈ Φ.target then (if Φ.symm y ∈ Φ.source then
        ρ (Φ (Φ.symm y)) (⇑(mfderiv I J Φ (Φ.symm y)) ∘ ⇑(mfderiv J I Φ.symm y) ∘ b) else 0)
          else 0) =
      fun y b ↦ if y ∈ Φ.target then ρ y b else 0 := by
  funext y b
  by_cases hy : y ∈ Φ.target
  · rw [ite_eq_left hy, ite_eq_left hy]
    refine (ite_eq_left (Φ.map_target hy)).trans ?_
    rw [← comp_assoc, ← ContinuousLinearMap.coe_comp, ← mfderiv_comp y
        (Φ.mdifferentiableAt hm (x := Φ.symm y) (Φ.map_target hy))
        (Φ.symm.mdifferentiableAt hm hy),
      (eventuallyEq_of_mem (Φ.open_target.mem_nhds hy) fun z hz ↦ Φ.right_inv hz :
        ⇑Φ ∘ ⇑Φ.symm =ᶠ[𝓝 y] id).mfderiv_eq, mfderiv_id]
    exact congrArg (fun p ↦ ρ p b) (Φ.right_inv hy)
  · rw [ite_eq_right hy, ite_eq_right hy]

omit [IsManifold I 1 M] [IsManifold J 1 N] [FiniteDimensional ℝ E] in
/-- **Measurability pulls back along a partial diffeomorphism** (Lusin–Souslin across `Φ⁻¹`): for
`B` inside the chart at `y` and measurable in that chart, the part of its preimage in the source is
measurable in every chart of `M`. -/
theorem Manifold.measurableSet_extChartAt_target_inter_source_inter_preimage {m : ℕ∞ω}
    (Φ : PartialDiffeomorph I J M N m) {y : N} {B : Set N} (hB : B ⊆ (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' B)) (x : M) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Φ.source ∩ Φ ⁻¹' B)) := by
  rw [(Subset.antisymm (fun z ⟨hz, hzs, hzB⟩ ↦ ⟨hz, Φ _, ⟨hzB, Φ.map_source hzs,
      (congrArg (· ∈ (extChartAt I x).source) (Φ.left_inv hzs)).mpr
        ((extChartAt I x).map_target hz)⟩, Φ.left_inv hzs⟩)
      (fun z ⟨hz, w, ⟨hwB, hwt, _⟩, hwz⟩ ↦ ⟨hz, hwz ▸ Φ.map_target hwt,
        hwz ▸ (congrArg (· ∈ B) (Φ.right_inv hwt)).mpr hwB⟩) :
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Φ.source ∩ Φ ⁻¹' B) =
        (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
          (Φ.symm '' (B ∩ (Φ.target ∩ Φ.symm ⁻¹' (extChartAt I x).source))))]
  refine Manifold.measurableSet_extChartAt_target_inter_image J I (fun _ hw ↦ ⟨hB hw.1, hw.2.2⟩)
    ?_ (Φ.symm.contMDiffOn.continuousOn.mono fun _ hw ↦ hw.2.1)
    (Φ.symm.injOn.mono fun _ hw ↦ hw.2.1)
  rw [preimage_inter, inter_inter_distrib_left]
  exact hm.inter ((Φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_target
    (isOpen_extChartAt_source x)).measurableSet_extChartAt_target_inter J y)

/-- **Chart-null sets pull back along a partial diffeomorphism**: a set Haar-null in every chart
of `N` has the part of its preimage in the source Haar-null in every chart of `M`. -/
theorem Manifold.addHaar_extChartAt_target_inter_source_inter_preimage_eq_zero {m : ℕ∞ω}
    (hm : m ≠ 0) (hEE' : finrank ℝ E = finrank ℝ E') (Φ : PartialDiffeomorph I J M N m)
    {Z : Set N}
    (hZ : ∀ y, Measure.addHaar ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' Z) = 0)
    (x : M) :
    Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Φ.source ∩ Φ ⁻¹' Z)) =
      0 := by
  refine Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds I
    fun w hw ↦ ⟨Φ.source ∩ Φ ⁻¹' (extChartAt J (Φ w)).source,
      (Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
        (isOpen_extChartAt_source _)).mem_nhds ⟨hw.1.1, mem_extChartAt_source _⟩,
      measure_mono_null ?_ (Manifold.addHaar_extChartAt_target_inter_image_eq_zero J I hEE'.symm
          (f := Φ.symm) (x := Φ w) (y := x)
          (A := Z ∩ (extChartAt J (Φ w)).source ∩ (Φ.target ∩ Φ.symm ⁻¹' (extChartAt I x).source))
          (fun _ ha ↦ ⟨ha.1.2, ha.2.2⟩) (fun _ ha ↦ Φ.symm.mdifferentiableAt hm ha.2.1)
          (measure_mono_null (inter_subset_inter_right _ (preimage_mono fun _ ha ↦ ha.1.1))
            (hZ (Φ w))))⟩
  rintro z ⟨hz, ⟨hps, hpc⟩, -, hpZ⟩
  exact ⟨hz, Φ ((extChartAt I x).symm z), ⟨⟨hpZ, hpc⟩, Φ.map_source hps,
    (congrArg (· ∈ (extChartAt I x).source) (Φ.left_inv hps)).mpr
      ((extChartAt I x).map_target hz)⟩, Φ.left_inv hps⟩

open Classical in
/-- **Transport along a partial diffeomorphism**: if `ρ` restricted to `Φ.target` is integrable,
so is its pullback restricted to `Φ.source`, with the same integral. A chart partition of the first
support is matched, piece by piece across `Φ`, with one of the second. -/
theorem Manifold.densityIntegrable_and_densityIntegral_comp_partialDiffeomorph {m : ℕ∞ω}
    (hm : m ≠ 0) (Φ : PartialDiffeomorph I J M N m) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b)
    (hi : Manifold.DensityIntegrable J (fun y b ↦ if y ∈ Φ.target then ρ y b else 0)) :
    Manifold.DensityIntegrable I (fun x b ↦
        if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) ∧
      Manifold.densityIntegral I (fun x b ↦
          if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) =
        Manifold.densityIntegral J (fun y b ↦ if y ∈ Φ.target then ρ y b else 0) := by
  obtain ⟨⟨t, P⟩, hP, -⟩ := id hi
  dsimp only at hP
  obtain ⟨s, hs, -, hsc⟩ := ((hP.1.isLindelof_biUnion fun y _ ↦ Manifold.isLindelof_of_subset J
    (Manifold.isLindelof_extChartAt_source J y)
      (inter_subset_left : (extChartAt J y).source ∩ Φ.target ⊆ _)).image_of_continuousOn
        (Φ.symm.contMDiffOn.continuousOn.mono (iUnion₂_subset fun _ _ ↦
          inter_subset_right))).elim_nhds_subcover (fun x ↦ (extChartAt I x).source)
            fun x _ ↦ extChartAt_source_mem_nhds x
  obtain ⟨Q, hQ, hQU⟩ := Manifold.exists_isChartPartition I hs
    (S := Φ.source ∩ Φ ⁻¹' ⋃ y ∈ t, P y)
    (fun x hx ↦ (mem_iUnion₂.1 hx.2).elim fun y ⟨hy, hxy⟩ ↦ hsc ⟨Φ x,
      mem_iUnion₂.2 ⟨y, hy, hP.2.2.1 y hy hxy, Φ.map_source hx.1⟩, Φ.left_inv hx.1⟩)
    fun x _ ↦ by
      rw [preimage_iUnion₂, inter_iUnion₂, preimage_iUnion₂, inter_iUnion₂]
      exact MeasurableSet.biUnion hP.1 fun y hy ↦
        Manifold.measurableSet_extChartAt_target_inter_source_inter_preimage Φ (hP.2.2.1 y hy)
          (hP.2.1 y hy) x
  have : Countable s := hs.to_subtype
  have : Countable t := hP.1.to_subtype
  have hQs : ∀ x ∈ s, Q x ⊆ Φ.source ∩ Φ ⁻¹' ⋃ y ∈ t, P y := fun x hx ↦
    (subset_biUnion_of_mem (u := Q) hx).trans hQU.le
  have hBsub : ∀ x ∈ s, ∀ y ∈ t, Q x ∩ Φ ⁻¹' P y ⊆
      (extChartAt I x).source ∩ Φ ⁻¹' (extChartAt J y).source :=
    fun x hx y hy _ hz ↦ ⟨hQ.2.2.1 x hx hz.1, hP.2.2.1 y hy hz.2⟩
  have hQm : ∀ x ∈ s, ∀ y ∈ t, MeasurableSet ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y)) := fun x hx y hy ↦ by
    rw [← inter_eq_left.2 fun _ hz ↦ (hQs x hx hz).1, inter_assoc, preimage_inter,
      inter_inter_distrib_left]
    exact (hQ.2.1 x hx).inter (Manifold.measurableSet_extChartAt_target_inter_source_inter_preimage
      Φ (hP.2.2.1 y hy) (hP.2.1 y hy) x)
  have hRm : ∀ x ∈ s, ∀ y ∈ t, MeasurableSet ((extChartAt J y).target ∩
      (extChartAt J y).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y))) := fun x hx y hy ↦
    Manifold.measurableSet_extChartAt_target_inter_image I J (hBsub x hx y hy) (hQm x hx y hy)
      (Φ.contMDiffOn.continuousOn.mono fun _ hz ↦ (hQs x hx hz.1).1)
      (Φ.injOn.mono fun _ hz ↦ (hQs x hx hz.1).1)
  have hc : ∀ (x₀ : M) (z : E), (extChartAt I x₀).symm z ∈ Φ.source →
      Manifold.chartDensity I (fun x b ↦
        if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) x₀ z =
      Manifold.chartDensity I (fun x b ↦ (fun y b ↦ if y ∈ Φ.target then ρ y b else 0) (Φ x)
        (⇑(mfderiv I J Φ x) ∘ b)) x₀ z :=
    fun _ _ hz ↦ (ite_eq_left hz).trans (ite_eq_left (Φ.map_source hz)).symm
  have hσ : ∀ y (L : E' →L[ℝ] E') b, (if y ∈ Φ.target then ρ y (⇑L ∘ b) else 0) =
      |L.det| • (if y ∈ Φ.target then ρ y b else 0) := fun y L b ↦ by
    split_ifs
    exacts [hρ y L b, (smul_zero _).symm]
  refine Manifold.densityIntegrable_and_densityIntegral_eq_of_matched I J
    (ρ := fun x b ↦ if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0)
    (σ := fun y b ↦ if y ∈ Φ.target then ρ y b else 0)
    (Q := fun x y ↦ Q x ∩ Φ ⁻¹' P y) (R := fun x y ↦ Φ '' (Q x ∩ Φ ⁻¹' P y))
    (Manifold.comp_partialDiffeomorph_abs_det_smul hm Φ hρ) hσ
    ⟨hs, fun x hx ↦ ?_, fun x hx ↦ iUnion_subset fun _ ↦ inter_subset_left.trans (hQ.2.2.1 x hx),
      hQ.2.2.2.1.mono fun _ ↦ iUnion_subset fun _ ↦ inter_subset_left, fun x₀ ↦ ?_⟩
    ⟨hP.1, fun y hy ↦ ?_, fun y hy ↦ iUnion_subset fun _ ↦ image_subset_iff.2 fun _ hz ↦
      hP.2.2.1 y hy hz.2, hP.2.2.2.1.mono fun _ ↦ iUnion_subset fun _ ↦
        image_subset_iff.2 fun _ hz ↦ hz.2, fun y₀ ↦ ?_⟩
    hQm hRm
    (fun _ _ y y' hyy' ↦ ((hP.2.2.2.1 y.2 y'.2 (Subtype.coe_injective.ne hyy')).preimage
      Φ).mono inter_subset_right inter_subset_right)
    (fun _ _ x x' hxx' ↦ ((hQ.2.2.2.1 x.2 x'.2 (Subtype.coe_injective.ne hxx')).mono
      inter_subset_left inter_subset_left).image Φ.injOn (fun _ hz ↦ (hQs x x.2 hz.1).1)
        fun _ hz ↦ (hQs x' x'.2 hz.1).1)
    (fun x hx y hy h ↦ ((Manifold.integrableOn_chartDensity_comp_iff I J
      (ρ := fun y b ↦ if y ∈ Φ.target then ρ y b else 0) hσ (hBsub x hx y hy)
      (hQm x hx y hy) (fun _ ha ↦ Φ.mdifferentiableAt hm (hQs x hx ha.1).1)
        (Φ.injOn.mono fun _ hz ↦ (hQs x hx hz.1).1)).1 h).congr_fun
          (fun z hz ↦ (hc x z (hQs x hx hz.2.1).1).symm) (hQm x hx y hy))
    (fun x hx y hy ↦ (setIntegral_congr_fun (hQm x hx y hy) fun z hz ↦
      congrArg norm (hc x z (hQs x hx hz.2.1).1)).trans
        (Manifold.setIntegral_chartDensity_comp I J
          (ρ := fun y b ↦ ‖(if y ∈ Φ.target then ρ y b else 0)‖)
          (fun y L b ↦ by rw [hσ, norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul])
          (hBsub x hx y hy) (hQm x hx y hy)
          (fun _ ha ↦ Φ.mdifferentiableAt hm (hQs x hx ha.1).1)
          (Φ.injOn.mono fun _ hz ↦ (hQs x hx hz.1).1)).symm)
    (fun x hx y hy ↦ (setIntegral_congr_fun (hQm x hx y hy) fun z hz ↦
      hc x z (hQs x hx hz.2.1).1).trans
        (Manifold.setIntegral_chartDensity_comp I J
          (ρ := fun y b ↦ if y ∈ Φ.target then ρ y b else 0) hσ (hBsub x hx y hy) (hQm x hx y hy)
          (fun _ ha ↦ Φ.mdifferentiableAt hm (hQs x hx ha.1).1)
          (Φ.injOn.mono fun _ hz ↦ (hQs x hx hz.1).1)).symm)
    hi
  · rw [preimage_iUnion, inter_iUnion]
    exact MeasurableSet.iUnion fun y ↦ hQm x hx y y.2
  · refine measure_mono_null (inter_subset_inter_right _ (preimage_mono fun x hx ↦ ?_))
      (Manifold.addHaar_extChartAt_target_inter_source_inter_preimage_eq_zero hm
        ((Fact.out : finrank ℝ E = n).trans (Fact.out : finrank ℝ E' = n).symm) Φ
          hP.2.2.2.2 x₀)
    obtain ⟨hx0, hxQ⟩ := hx
    obtain hxs : x ∈ Φ.source := of_not_not fun hxs ↦ hx0 (funext fun b ↦ ite_eq_right hxs)
    refine ⟨hxs, fun h0 ↦ hx0 (funext fun b ↦ (ite_eq_left hxs).trans ((ite_eq_left
      (Φ.map_source hxs)).symm.trans (congrFun h0 (⇑(mfderiv I J Φ x) ∘ b)))), fun hxP ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxP
    obtain ⟨x', hx', hxx'⟩ := mem_iUnion₂.1 (hQU.ge ⟨hxs, hxP⟩)
    exact hxQ (mem_iUnion₂.2 ⟨x', hx', mem_iUnion.2 ⟨⟨y, hy⟩, hxx', hxy⟩⟩)
  · rw [preimage_iUnion, inter_iUnion]
    exact MeasurableSet.iUnion fun x ↦ hRm x x.2 y hy
  · refine measure_mono_null (inter_subset_inter_right _ (preimage_mono ?_)) (hP.2.2.2.2 y₀)
    rintro v ⟨hv0, hvR⟩
    refine ⟨hv0, fun hvP ↦ hvR ?_⟩
    obtain hvt : v ∈ Φ.target := of_not_not fun hvt ↦ hv0 (funext fun b ↦ ite_eq_right hvt)
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.1 hvP
    obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.1 (hQU.ge ⟨Φ.map_target hvt,
      (congrArg (· ∈ ⋃ y ∈ t, P y) (Φ.right_inv hvt)).mpr hvP⟩)
    exact mem_iUnion₂.2 ⟨y, hy, mem_iUnion.2 ⟨⟨x, hx⟩, Φ.symm v,
      ⟨hvx, (congrArg (· ∈ P y) (Φ.right_inv hvt)).mpr hvy⟩, Φ.right_inv hvt⟩⟩

open Classical in
/-- **Integrability along a partial diffeomorphism**: the pullback of `ρ` over the source is
integrable exactly when `ρ` over the target is. -/
theorem Manifold.densityIntegrable_comp_partialDiffeomorph_iff {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) :
    Manifold.DensityIntegrable I (fun x b ↦
        if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) ↔
      Manifold.DensityIntegrable J (fun y b ↦ if y ∈ Φ.target then ρ y b else 0) := by
  refine ⟨fun h ↦ (congrArg (Manifold.DensityIntegrable J)
    (Manifold.comp_partialDiffeomorph_symm_comp hm Φ ρ)).mp
      (Manifold.densityIntegrable_and_densityIntegral_comp_partialDiffeomorph hm Φ.symm
        (ρ := fun x b ↦ if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0)
        (Manifold.comp_partialDiffeomorph_abs_det_smul hm Φ hρ)
        ((congrArg (Manifold.DensityIntegrable I) (funext₂ fun x b ↦
          if hx : x ∈ Φ.source then ite_eq_left hx else (ite_eq_right hx).trans
            (ite_eq_right hx).symm)).mpr
            h)).1, fun h ↦
    (Manifold.densityIntegrable_and_densityIntegral_comp_partialDiffeomorph hm Φ hρ h).1⟩

open Classical in
/-- **Naturality along a partial diffeomorphism**: the integral of the pullback of `ρ` over the
source is the integral of `ρ` over the target. -/
theorem Manifold.densityIntegral_comp_partialDiffeomorph {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) :
    Manifold.densityIntegral I (fun x b ↦
        if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) =
      Manifold.densityIntegral J (fun y b ↦ if y ∈ Φ.target then ρ y b else 0) := by
  by_cases hi : Manifold.DensityIntegrable J (fun y b ↦ if y ∈ Φ.target then ρ y b else 0)
  · exact (Manifold.densityIntegrable_and_densityIntegral_comp_partialDiffeomorph hm Φ hρ hi).2
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun h ↦ hi
        ((Manifold.densityIntegrable_comp_partialDiffeomorph_iff hm Φ hρ).1 h)]

open Classical in
/-- **A density supported in the target** integrates as its pullback over the source. -/
theorem Manifold.densityIntegral_comp_partialDiffeomorph_of_subset {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b)
    (hs : {y | ρ y ≠ 0} ⊆ Φ.target) :
    Manifold.densityIntegral I (fun x b ↦
        if x ∈ Φ.source then ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) else 0) =
      Manifold.densityIntegral J ρ := by
  rw [Manifold.densityIntegral_comp_partialDiffeomorph hm Φ hρ]
  congr 1
  funext y b
  by_cases hy : y ∈ Φ.target
  · rw [ite_eq_left hy]
  · rw [ite_eq_right hy, (not_not.1 fun h ↦ hy (hs h) : ρ y = 0), Pi.zero_apply]

/-- **Naturality along a diffeomorphism of any class `m ≠ 0`**: the corollary at
`source = target = univ`. -/
theorem Manifold.densityIntegral_comp_diffeomorph_of_ne_zero {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : Diffeomorph I J M N m) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) :
    Manifold.densityIntegral I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) =
      Manifold.densityIntegral J ρ := by
  refine (congrArg (Manifold.densityIntegral I) (funext fun x ↦ funext fun b ↦ ?_)).trans
    (Manifold.densityIntegral_comp_partialDiffeomorph_of_subset hm Φ.toPartialDiffeomorph hρ
      fun y _ ↦ mem_univ y)
  exact (ite_eq_left (mem_univ x)).symm

open Classical in
/-- **Isometries preserve the volume integral**: along a partial diffeomorphism carrying `g` to
`g'` on its source, the integral of `f ∘ Φ` against the volume density of `g` over the source is
the integral of `f` against that of `g'` over the target, in any signature. -/
theorem Manifold.densityIntegral_volumeDensity_comp_partialDiffeomorph {m : ℕ∞ω} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m)
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {g' : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (hΦ : ∀ x ∈ Φ.source, ∀ u w : TangentSpace I x,
      g' (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x w) = g x u w) (f : N → W) :
    Manifold.densityIntegral I (fun x b ↦
        if x ∈ Φ.source then Manifold.volumeDensity (n := n) I g x b • f (Φ x) else 0) =
      Manifold.densityIntegral J (fun y b ↦
        if y ∈ Φ.target then Manifold.volumeDensity (n := n) J g' y b • f y else 0) := by
  rw [← Manifold.densityIntegral_comp_partialDiffeomorph hm Φ
    (ρ := fun y b ↦ Manifold.volumeDensity (n := n) J g' y b • f y)
    (Manifold.smul_density_comp J (Manifold.volumeDensity_comp J g') f)]
  congr 1
  funext x b
  by_cases hx : x ∈ Φ.source
  · rw [ite_eq_left hx, ite_eq_left hx,
      Manifold.volumeDensity_pullback I J g' (mfderiv I J Φ) g (hΦ x hx)]
  · rw [ite_eq_right hx, ite_eq_right hx]

end Naturality

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

open Classical in
/-- **An invariant top form has an invariant density**: if a partial diffeomorphism `Φ` pulls
`σ` back to itself on its source, the integral of `|σ|` over `Φ '' A` is that over `A`, for every
`A ⊆ Φ.source`. -/
theorem Manifold.densityIntegral_abs_image_eq {n : ℕ} [Fact (finrank ℝ E = n)] {m : ℕ∞ω}
    (hm : m ≠ 0) (Φ : PartialDiffeomorph I I M M m)
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M ℝ x}
    (hσ : ∀ x ∈ Φ.source, DifferentialForm.pullback I I Φ σ x = σ x) {A : Set M}
    (hA : A ⊆ Φ.source) :
    Manifold.densityIntegral I (fun y b ↦ if y ∈ Φ '' A then |(σ y b : ℝ)| else 0) =
      Manifold.densityIntegral I (fun x b ↦ if x ∈ A then |(σ x b : ℝ)| else 0) := by
  refine (Manifold.densityIntegral_comp_partialDiffeomorph_of_subset hm Φ
    (ρ := fun y b ↦ if y ∈ Φ '' A then |(σ y b : ℝ)| else 0) (fun y L b ↦ ?_)
      fun y hy ↦ ?_).symm.trans (congrArg (Manifold.densityIntegral I) (funext₂ fun x b ↦ ?_))
  · by_cases hy : y ∈ Φ '' A
    · rw [ite_eq_left hy, ite_eq_left hy]
      exact (congrArg (fun r : ℝ ↦ |r|) (ContinuousAlternatingMap.apply_comp_eq_det_smul
        (E := E) (W := ℝ) (σ y) L b)).trans (abs_mul _ _)
    · rw [ite_eq_right hy, ite_eq_right hy, smul_zero]
  · by_cases hy' : y ∈ Φ '' A
    · obtain ⟨z, hz, rfl⟩ := hy'
      exact Φ.map_source (hA hz)
    · exact absurd (funext fun b ↦ ite_eq_right hy') hy
  · by_cases hx : x ∈ A
    · rw [ite_eq_left (hA hx), ite_eq_left (mem_image_of_mem Φ hx), ite_eq_left hx]
      exact congrArg (fun r : ℝ ↦ |r|) (DFunLike.congr_fun (hσ x (hA hx)) b)
    · rw [ite_eq_right hx]
      by_cases hxs : x ∈ Φ.source
      · rw [ite_eq_left hxs, ite_eq_right fun ⟨z, hz, hzx⟩ ↦
          hx (Φ.toPartialEquiv.injOn (hA hz) hxs hzx ▸ hz)]
      · rw [ite_eq_right hxs]

open Classical in
/-- **A self-inverting family preserving a top form preserves its density.** Let `φ` be jointly
`C¹` on `(t₀ - ε, t₀ + ε) × u`, `u ∈ 𝓝 x₀`, with `φ t₀ x₀ = x₀`, the inverse law
`φ (t₀ - t) (φ (t₀ + t) x) = x` near `(0, x₀)`, and `φ_t^* σ = σ` near `(t₀, x₀)`. Then there are
`0 < η ≤ ε` and a neighbourhood `W ⊆ u` of `x₀` with `∫_{φ (t₀ + t) '' A} |σ| = ∫_A |σ|` for
`|t| < η` and every `A ⊆ W`. -/
theorem Manifold.exists_densityIntegral_abs_flow_image_eq {n : ℕ} [Fact (finrank ℝ E = n)]
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M ℝ x} {φ : ℝ → M → M}
    {u : Set M} {x₀ : M} {t₀ ε : ℝ} (hε : 0 < ε) (hu : u ∈ 𝓝 x₀)
    (hφ : ContMDiffOn (𝓘(ℝ).prod I) I 1 (uncurry φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ u))
    (hφ₀ : φ t₀ x₀ = x₀)
    (hinv : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), φ (t₀ - p.1) (φ (t₀ + p.1) p.2) = p.2)
    (hσ : ∀ᶠ q : ℝ × M in 𝓝 (t₀, x₀), DifferentialForm.pullback I I (φ q.1) σ q.2 = σ q.2) :
    ∃ η > 0, η ≤ ε ∧ ∃ W ∈ 𝓝 x₀, W ⊆ u ∧ ∀ t ∈ Ioo (-η) η, ∀ A ⊆ W,
      Manifold.densityIntegral I (fun y b ↦ if y ∈ φ (t₀ + t) '' A then |(σ y b : ℝ)| else 0) =
        Manifold.densityIntegral I (fun x b ↦ if x ∈ A then |(σ x b : ℝ)| else 0) := by
  have hshift : Tendsto (fun p : ℝ × M ↦ (t₀ + p.1, p.2)) (𝓝 (0, x₀)) (𝓝 (t₀, x₀)) := by
    simpa using ((continuous_const.add continuous_fst).prodMk continuous_snd).tendsto
      ((0 : ℝ), x₀)
  have hneg : Tendsto (fun p : ℝ × M ↦ (-p.1, p.2)) (𝓝 (0, x₀)) (𝓝 (0, x₀)) := by
    simpa using (continuous_fst.neg.prodMk continuous_snd).tendsto ((0 : ℝ), x₀)
  obtain ⟨T, hT, W, hW, hTW⟩ := mem_nhds_prod_iff.mp
    (((continuous_fst.tendsto ((0 : ℝ), x₀)).eventually_mem
      (Ioo_mem_nhds (neg_neg_of_pos hε) hε)).and
      (((continuous_snd.tendsto ((0 : ℝ), x₀)).eventually_mem hu).and
        (hinv.and ((hneg.eventually hinv).and (hshift.eventually hσ)))))
  have hc : ContinuousAt (uncurry φ) (t₀, x₀) := hφ.continuousOn.continuousAt
    (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) hu)
  obtain ⟨T₂, hT₂, W₂, hW₂, hTW₂⟩ := mem_nhds_prod_iff.mp
    (((continuous_fst.tendsto ((0 : ℝ), x₀)).eventually_mem hT).and
      (((continuous_snd.tendsto ((0 : ℝ), x₀)).eventually_mem (interior_mem_nhds.mpr hW)).and
        ((hc.tendsto.comp hshift).eventually_mem (by
          rw [uncurry_apply_pair, hφ₀]
          exact interior_mem_nhds.mpr hW : interior W ∈ 𝓝 (uncurry φ (t₀, x₀))))))
  obtain ⟨η, hη, hηT⟩ := Metric.mem_nhds_iff.mp hT₂
  refine ⟨η, hη, le_of_not_gt fun hεη ↦ (lt_irrefl ε ((hTW (mk_mem_prod (hTW₂ (mk_mem_prod
      (hηT (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_pos hε]; exact hεη)))
      (mem_of_mem_nhds hW₂))).1 (mem_of_mem_nhds hW))).1.2)),
    W₂, hW₂, fun x hx ↦ (hTW (mk_mem_prod (mem_of_mem_nhds hT)
      (interior_subset (hTW₂ (mk_mem_prod (mem_of_mem_nhds hT₂) hx)).2.1))).2.1,
    fun t ht A hA ↦ ?_⟩
  have ht₂ : t ∈ T₂ := hηT (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht))
  have htT : t ∈ T := (hTW₂ (mk_mem_prod ht₂ (mem_of_mem_nhds hW₂))).1
  have htε : t ∈ Ioo (-ε) ε := (hTW (mk_mem_prod htT (mem_of_mem_nhds hW))).1
  have hP : ∀ x ∈ interior W, x ∈ u ∧ φ (t₀ - t) (φ (t₀ + t) x) = x ∧
      φ (t₀ + t) (φ (t₀ - t) x) = x ∧ DifferentialForm.pullback I I (φ (t₀ + t)) σ x = σ x :=
    fun x hx ↦ (fun h ↦ ⟨h.2.1, h.2.2.1, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using
      h.2.2.2.1, h.2.2.2.2⟩) (hTW (mk_mem_prod htT (interior_subset hx)))
  have hs : ∀ s ∈ Ioo (-ε) ε, ContMDiffOn I I 1 (φ (t₀ + s)) (interior W) := fun s hs' ↦
    hφ.comp ((contMDiff_const (c := t₀ + s)).prodMk contMDiff_id).contMDiffOn fun x hx ↦
      mk_mem_prod (⟨by linarith [hs'.1], by linarith [hs'.2]⟩ : t₀ + s ∈ Ioo (t₀ - ε) (t₀ + ε))
        (hP x hx).1
  have hb : ContMDiffOn I I 1 (φ (t₀ - t)) (interior W) := by
    simpa only [← sub_eq_add_neg] using
      hs (-t) ⟨by linarith [htε.2], by linarith [htε.1]⟩
  let Φ : PartialDiffeomorph I I M M 1 :=
    { toFun := φ (t₀ + t)
      invFun := φ (t₀ - t)
      source := interior W ∩ φ (t₀ + t) ⁻¹' interior W
      target := interior W ∩ φ (t₀ - t) ⁻¹' interior W
      map_source' := fun x hx ↦ ⟨hx.2, by rw [mem_preimage, (hP x hx.1).2.1]; exact hx.1⟩
      map_target' := fun x hx ↦ ⟨hx.2, by rw [mem_preimage, (hP x hx.1).2.2.1]; exact hx.1⟩
      left_inv' := fun x hx ↦ (hP x hx.1).2.1
      right_inv' := fun x hx ↦ (hP x hx.1).2.2.1
      open_source := (hs t htε).continuousOn.isOpen_inter_preimage isOpen_interior
        isOpen_interior
      open_target := hb.continuousOn.isOpen_inter_preimage isOpen_interior isOpen_interior
      contMDiffOn_toFun := (hs t htε).mono inter_subset_left
      contMDiffOn_invFun := hb.mono inter_subset_left }
  exact Manifold.densityIntegral_abs_image_eq one_ne_zero Φ (fun x hx ↦ (hP x hx.1).2.2.2)
    fun x hx ↦ ⟨(hTW₂ (mk_mem_prod ht₂ (hA hx))).2.1, (hTW₂ (mk_mem_prod ht₂ (hA hx))).2.2⟩

open Classical in
/-- **An invariant top form has an invariant density, globally**: if a diffeomorphism `Φ` of any
class `m ≠ 0` pulls `σ` back to itself, then `∫_{Φ '' A} |σ| = ∫_A |σ|` for every `A`. -/
theorem Manifold.densityIntegral_abs_image_eq_of_diffeomorph {n : ℕ} [Fact (finrank ℝ E = n)]
    {m : ℕ∞ω} (hm : m ≠ 0) (Φ : M ≃ₘ^m⟮I, I⟯ M)
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M ℝ x}
    (hσ : ∀ x, DifferentialForm.pullback I I Φ σ x = σ x) (A : Set M) :
    Manifold.densityIntegral I (fun y b ↦ if y ∈ Φ '' A then |(σ y b : ℝ)| else 0) =
      Manifold.densityIntegral I (fun x b ↦ if x ∈ A then |(σ x b : ℝ)| else 0) :=
  Manifold.densityIntegral_abs_image_eq hm Φ.toPartialDiffeomorph (fun x _ ↦ hσ x)
    (subset_univ A)

end Invariant
