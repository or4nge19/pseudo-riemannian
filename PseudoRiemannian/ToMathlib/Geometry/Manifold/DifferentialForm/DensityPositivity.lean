/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Density

/-!
# Positivity and integrability of the density integral

Order properties of the ONE density integral (`Density.lean`) for real densities, and local
integrability of chart-continuous densities (Bourbaki, *Variétés* 10.1.3, 10.1.5, 10.1.6: chart-null
is *localement négligeable*, a continuous top form is *localement de module intégrable*, its
module is a positive measure). This file owns:

* Signs: `Manifold.DensityIntegrable.neg`, `Manifold.densityIntegrable_neg_iff`,
  `Manifold.densityIntegral_neg`, `Manifold.densityIntegrable_sub_and_densityIntegral_sub`.
* Order: `Manifold.densityIntegral_nonneg`, `Manifold.densityIntegral_mono`, and strict
  positivity `Manifold.densityIntegral_pos_iff` (`0 < ∫ ρ` iff the support of `ρ` is not
  chart-null).
* The chart density sees the whole density (`Manifold.chartDensity_eq_zero_iff`); a chart density
  vanishing a.e. on a piece makes the support chart-null there
  (`Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero`); a chart-null
  support misses every point of chart continuity, corners included
  (`Manifold.eq_zero_of_continuousWithinAt_chartDensity`), whence `Manifold.densityIntegral_pos`.
* Chart continuity at the centre is chart-free
  (`Manifold.continuousWithinAt_chartDensity_of_mem_source`); a density vanishing off a closed set
  and continuous at the centres of the charts of its points is integrable near every point
  (`Manifold.exists_integrableOn_chartDensity_of_continuousWithinAt`), and integrable when the
  set is compact (`Manifold.densityIntegrable_of_continuousWithinAt`).
* The point mass on `ℝ` (`Manifold.exists_densityIntegral_smul_eq_zero_of_ne_zero`): integrable,
  nonzero at `0`, integral `0` against every function.

**Hypotheses.**
* `W = ℝ` in the order statements: positivity is an order statement; a positive cone in `W` is a
  different statement, not owed.
* `densityIntegral_nonneg`: the `|det|` law and integrability are CUT (chart integrals of
  nonnegative functions; off integrability the integral is `0`).
* `densityIntegral_mono`: integrability of both is FORCED (`ρ₂ = dx` on `ℝ`, not integrable,
  `ρ₁ = φ dx` with `0 ≤ φ ≤ 1`, `∫ φ > 0`; and `ρ₁ = -dx`, `ρ₂ = -φ dx`). The laws are ROUTE: they
  make the integral independent of the chosen chart partition (`densityIntegral_eq_tsum`).
* `densityIntegral_pos_iff`: the law is FORCED (`ρ x b = 0` on chart frames and `1` on the others:
  every chart integral is `0`, the support is everything); integrability is FORCED (`dx` on `ℝ`:
  its integral is the junk `0`).
* `eq_zero_of_continuousWithinAt_chartDensity`, `densityIntegral_pos`: continuity at the point is
  FORCED (the compiled point mass `exists_densityIntegral_smul_eq_zero_of_ne_zero`); the law is
  FORCED (`ρ x₀ b = 1` on the frames other than the chart frame at one point `x₀`, `0` elsewhere:
  chart-null support, chart density `0`, `ρ x₀ ≠ 0`). No integrability and any `W`.
* `densityIntegrable_of_continuousWithinAt`: `T2Space M` is ROUTE (it makes the compact `K`
  closed; the local lemma asks only a closed set); the law is ROUTE (it carries continuity at the
  centre of one chart into another).
-/

@[expose] public section

open Set MeasureTheory Module Function Filter Metric
open scoped Manifold Topology

noncomputable section

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

/-! ### Signs -/

omit [NormedSpace ℝ W] in
/-- The negative of an integrable density is integrable: the same chart partition serves. -/
theorem Manifold.DensityIntegrable.neg {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hi : Manifold.DensityIntegrable I ρ) : Manifold.DensityIntegrable I (-ρ) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  exact ⟨(s, P), hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (neg_eq_zero.2 h))
      (fun _ ↦ by simp), fun x hx ↦ (hint x hx).neg,
    hsum.congr fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦
      (norm_neg (Manifold.chartDensity I ρ x y)).symm)⟩

omit [NormedSpace ℝ W] in
/-- A density is integrable exactly when its negative is. -/
theorem Manifold.densityIntegrable_neg_iff {ρ : Π x : M, (Fin n → TangentSpace I x) → W} :
    Manifold.DensityIntegrable I (-ρ) ↔ Manifold.DensityIntegrable I ρ :=
  ⟨fun h ↦ neg_neg ρ ▸ h.neg, fun h ↦ h.neg⟩

/-- The integral of the negative of a density with the `|det|` law is the negative integral. -/
theorem Manifold.densityIntegral_neg {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) :
    Manifold.densityIntegral I (-ρ) = -Manifold.densityIntegral I ρ := by
  by_cases hi : Manifold.DensityIntegrable I ρ
  · obtain ⟨⟨s, P⟩, hP, -, -⟩ := id hi
    rw [Manifold.densityIntegral_eq_tsum I (fun x L b ↦
        (congrArg Neg.neg (hρ x L b)).trans (smul_neg _ _).symm) hi.neg
        (hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (neg_eq_zero.2 h)) (fun _ ↦ by simp)),
      Manifold.densityIntegral_eq_tsum I hρ hi hP, ← tsum_neg]
    exact tsum_congr fun x ↦ integral_neg _
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun h ↦ hi ((Manifold.densityIntegrable_neg_iff I).1 h), neg_zero]

/-- **Subtractivity of the density integral**: the difference of two integrable densities with
the `|det|` law is integrable, with the difference of the integrals. -/
theorem Manifold.densityIntegrable_sub_and_densityIntegral_sub
    {ρ₁ ρ₂ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ₁ : ∀ x (L : E →L[ℝ] E) b, ρ₁ x (⇑L ∘ b) = |L.det| • ρ₁ x b)
    (hρ₂ : ∀ x (L : E →L[ℝ] E) b, ρ₂ x (⇑L ∘ b) = |L.det| • ρ₂ x b)
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂) :
    Manifold.DensityIntegrable I (ρ₁ - ρ₂) ∧
      Manifold.densityIntegral I (ρ₁ - ρ₂) =
        Manifold.densityIntegral I ρ₁ - Manifold.densityIntegral I ρ₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← Manifold.densityIntegral_neg I hρ₂]
  exact Manifold.densityIntegrable_add_and_densityIntegral_add I hρ₁
    (fun x L b ↦ (congrArg Neg.neg (hρ₂ x L b)).trans (smul_neg _ _).symm) h₁ h₂.neg

/-! ### Order -/

/-- **Nonnegativity**: a nonnegative density has nonnegative integral; no `|det|` law and no
integrability are asked. -/
theorem Manifold.densityIntegral_nonneg {ρ : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ : ∀ x b, 0 ≤ ρ x b) : 0 ≤ Manifold.densityIntegral I ρ := by
  unfold Manifold.densityIntegral
  split_ifs
  · exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ hρ _ _
  · exact le_rfl

/-- **Monotonicity** of the density integral on integrable densities with the `|det|` law. -/
theorem Manifold.densityIntegral_mono {ρ₁ ρ₂ : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ₁ : ∀ x (L : E →L[ℝ] E) b, ρ₁ x (⇑L ∘ b) = |L.det| • ρ₁ x b)
    (hρ₂ : ∀ x (L : E →L[ℝ] E) b, ρ₂ x (⇑L ∘ b) = |L.det| • ρ₂ x b)
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂)
    (h : ∀ x b, ρ₁ x b ≤ ρ₂ x b) :
    Manifold.densityIntegral I ρ₁ ≤ Manifold.densityIntegral I ρ₂ := by
  rw [← sub_nonneg, ← (Manifold.densityIntegrable_sub_and_densityIntegral_sub I hρ₂ hρ₁ h₂ h₁).2]
  exact Manifold.densityIntegral_nonneg I fun x b ↦ sub_nonneg.2 (h x b)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The chart density sees the whole density**: for a density with the `|det|` law, the chart
density at a point of the chart target vanishes exactly when the density vanishes there. -/
theorem Manifold.chartDensity_eq_zero_iff {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x : M} {w : E}
    (hw : w ∈ (extChartAt I x).target) :
    Manifold.chartDensity I ρ x w = 0 ↔ ρ ((extChartAt I x).symm w) = 0 := by
  refine ⟨fun h ↦ funext fun b ↦ ?_, fun h ↦ by
    unfold Manifold.chartDensity
    rw [h, Pi.zero_apply]⟩
  unfold Manifold.chartDensity at h
  rw [hρ, smul_eq_zero] at h
  rw [Pi.zero_apply]
  calc ρ ((extChartAt I x).symm w) b
      = ρ ((extChartAt I x).symm w) (⇑(LinearMap.toContinuousLinearMap
          ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ (b : Fin n → E))) ∘
          ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))) := by
        congr 1
        funext i
        exact (Module.Basis.constr_basis _ ℝ _ i).symm
    _ = |(LinearMap.toContinuousLinearMap ((finBasisOfFinrankEq ℝ E
          (Fact.out : finrank ℝ E = n)).constr ℝ (b : Fin n → E))).det| •
          ρ ((extChartAt I x).symm w) (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) :=
        hρ _ _ _
    _ = 0 := by
      rw [h.resolve_left (abs_ne_zero.2 (Manifold.det_tangentCoordChange_ne_zero I
        ⟨(extChartAt I x).map_target hw, mem_extChartAt_source _⟩)), smul_zero]

/-- **A chart density vanishing a.e. on a piece makes the support chart-null there**: for a
density with the `|det|` law and `A` measurable in the chart at `x`, if the chart density vanishes
almost everywhere on the reading of `A`, the support of `ρ` in `A` is Haar-null in that chart. -/
theorem Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x : M} {A : Set M}
    (hA : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (h : Manifold.chartDensity I ρ x =ᵐ[μ.restrict
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)] 0) :
    Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (A ∩ {y | ρ y ≠ 0})) =
      0 := by
  apply Measure.absolutelyContinuous_isAddHaarMeasure Measure.addHaar μ
  exact measure_mono_null (t := {w | w ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A ∧
      Manifold.chartDensity I ρ x w ≠ 0})
    (fun _ hw ↦ ⟨⟨hw.1, hw.2.1⟩, fun h0 ↦ hw.2.2 ((Manifold.chartDensity_eq_zero_iff I hρ hw.1).1
      h0)⟩)
    (measure_eq_zero_iff_ae_notMem.2 (((ae_restrict_iff' hA).1 h).mono fun _ hw hw' ↦
      hw'.2 (hw hw'.1)))

/-- **Strict positivity**: an integrable nonnegative density with the `|det|` law has positive
integral exactly when its support is not chart-null. -/
theorem Manifold.densityIntegral_pos_iff {ρ : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hi : Manifold.DensityIntegrable I ρ) (h0 : ∀ x b, 0 ≤ ρ x b) :
    0 < Manifold.densityIntegral I ρ ↔ ∃ x₀ : M,
      Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' {x | ρ x ≠ 0}) ≠
        0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  · by_contra hn
    simp only [not_exists, ne_eq, not_not] at hn
    rw [Manifold.densityIntegral_congr I hρ (ρ' := 0) hn fun x hx ↦ not_not.1 hx,
      Manifold.densityIntegral_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := id hi
  rw [Manifold.densityIntegral_eq_tsum I hρ hi hP]
  refine (tsum_nonneg fun x ↦ integral_nonneg fun _ ↦ h0 _ _).lt_of_ne fun h ↦ hx₀ ?_
  have h0P := (hasSum_zero_iff_of_nonneg fun x ↦ integral_nonneg fun _ ↦ h0 _ _).1
    ((hsum.congr fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦
      Real.norm_of_nonneg (h0 _ _))).hasSum_iff.2 h.symm)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null
    ((measure_biUnion_null_iff hP.1).2 fun x hx ↦ Manifold.addHaar_extChartAt_target_inter_eq_zero
      I (inter_subset_left.trans (hP.2.2.1 x hx))
      (Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero I _ hρ
        (hP.2.1 x hx) ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ h0 _ _)
          (hint x hx)).1 (congrFun h0P ⟨x, hx⟩))) x₀) (hP.2.2.2.2 x₀))
  by_cases hzP : (extChartAt I x₀).symm z ∈ ⋃ x ∈ s, P x
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzP
    exact Or.inl (mem_iUnion₂.2 ⟨x, hx, hz.1, hzx, hz.2⟩)
  · exact Or.inr ⟨hz.1, hz.2, hzP⟩

/-- **A chart-null support misses every point of continuity**: a density with the `|det|` law,
whose support is Haar-null in the chart at `x` and whose chart density is continuous at the
centre within the model range, vanishes at `x` (boundary points included: the model range is the
closure of its interior). -/
theorem Manifold.eq_zero_of_continuousWithinAt_chartDensity
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x : M}
    (h0 : Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' {y | ρ y ≠ 0}) =
      0)
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x)) :
    ρ x = 0 := by
  refine (extChartAt I x).left_inv (mem_extChartAt_source x) ▸
    (Manifold.chartDensity_eq_zero_iff I hρ (mem_extChartAt_target x)).1 (by_contra fun hne ↦ ?_)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc.tendsto.eventually_ne hne).and (extChartAt_target_mem_nhdsWithin x))
  obtain ⟨w, hw⟩ := mem_closure_iff.1 (I.range_subset_closure_interior
    (extChartAt_target_subset_range x (mem_extChartAt_target x))) _ isOpen_ball
    (mem_ball_self hε)
  refine (isOpen_ball.inter isOpen_interior).measure_ne_zero Measure.addHaar ⟨w, hw⟩
    (measure_mono_null (fun v hv ↦ ?_) h0)
  obtain ⟨hv₁, hv₂⟩ := hεs ⟨hv.1, interior_subset hv.2⟩
  exact ⟨hv₂, fun h ↦ hv₁ ((Manifold.chartDensity_eq_zero_iff I hρ hv₂).2 h)⟩

/-- **Strict positivity at a point of continuity**: an integrable nonnegative density with the
`|det|` law, nonzero at `x` and with chart density continuous at `x`, has positive integral. -/
theorem Manifold.densityIntegral_pos {ρ : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hi : Manifold.DensityIntegrable I ρ) (h0 : ∀ x b, 0 ≤ ρ x b) {x : M} (hx : ρ x ≠ 0)
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x)) :
    0 < Manifold.densityIntegral I ρ :=
  (Manifold.densityIntegral_pos_iff I hρ hi h0).2
    ⟨x, fun hn ↦ hx (Manifold.eq_zero_of_continuousWithinAt_chartDensity I hρ hn hc)⟩

/-! ### Integrability of chart-continuous densities -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Chart continuity at the centre is chart-free**: for a density with the `|det|` law, a chart
density continuous at the centre of the chart at `y` is continuous at `y` in the chart at every `x`
whose domain contains `y`, within the model range. -/
theorem Manifold.continuousWithinAt_chartDensity_of_mem_source
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x y : M}
    (hy : y ∈ (extChartAt I x).source)
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ y) (range I) (extChartAt I y y)) :
    ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x y) := by
  have hs : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x y) :=
    ((continuousOn_extChartAt_symm x).continuousWithinAt ((extChartAt I x).map_source hy)
      ).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' hy)
  refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (ContinuousWithinAt.smul
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp_continuousWithinAt
      (((continuousOn_tangentCoordChange (I := I) x y).continuousAt (inter_mem
        (extChartAt_source_mem_nhds' hy) (extChartAt_source_mem_nhds (I := I) y)
          )).comp_continuousWithinAt_of_eq hs ((extChartAt I x).left_inv hy)))
    (hc.comp_of_eq ((continuousAt_extChartAt (I := I) y).comp_continuousWithinAt_of_eq hs
      ((extChartAt I x).left_inv hy)) (fun w _ ↦ ⟨chartAt H y ((extChartAt I x).symm w),
        (congrFun (extChartAt_coe (I := I) y) _).symm⟩)
      (congrArg (extChartAt I y) ((extChartAt I x).left_inv hy)))) ?_
    (extChartAt_target_subset_range x ((extChartAt I x).map_source hy))
  filter_upwards [extChartAt_target_mem_nhdsWithin' hy, mem_nhdsWithin_of_mem_nhds
    (extChartAt_preimage_mem_nhds' hy (extChartAt_source_mem_nhds (I := I) y))] with w hw hw'
  exact ((Manifold.abs_det_smul_chartDensity I hρ (a := x) (b := y)
    ⟨(extChartAt I x).map_target hw, hw'⟩).trans
      (congrArg (Manifold.chartDensity I ρ x) ((extChartAt I x).right_inv hw))).symm

/-- **Chart-continuous densities are locally integrable** (Bourbaki, *Variétés* 10.1.5): a density
with the `|det|` law vanishing off a closed `K`, whose chart density at each point of `K` is
continuous at the centre within the model range, has chart density integrable near every point:
continuous on the compact chart reading of `K` in a closed ball, and zero off it. -/
theorem Manifold.exists_integrableOn_chartDensity_of_continuousWithinAt
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {K : Set M}
    (hK : IsClosed K) (hρK : ∀ x ∉ K, ρ x = 0)
    (hc : ∀ x ∈ K, ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I)
      (extChartAt I x x)) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  have hD : closedBall (extChartAt I x x) (ε / 2) ∩ range I ⊆ (extChartAt I x).target :=
    fun w hw ↦ hεs ⟨closedBall_subset_ball (half_lt_self hε) hw.1, hw.2⟩
  have hC : IsClosed (closedBall (extChartAt I x x) (ε / 2) ∩ range I ∩
      (extChartAt I x).symm ⁻¹' K) :=
    ((continuousOn_extChartAt_symm x).mono hD).preimage_isClosed_of_isClosed
      (isClosed_closedBall.inter I.isClosed_range) hK
  refine ⟨_, isOpen_extChartAt_preimage' x isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self (half_pos hε)⟩, inter_subset_left,
    (((integrable_indicator_iff (f := Manifold.chartDensity I ρ x) hC.measurableSet).2
      (ContinuousOn.integrableOn_compact
      (((isCompact_closedBall _ _).inter_right I.isClosed_range).of_isClosed_subset hC
        inter_subset_left) fun w hw ↦ ?_)).integrableOn.congr_fun (fun w hw ↦ ?_)
      ((isOpen_extChartAt_preimage' x isOpen_ball).measurableSet_extChartAt_target_inter I x))⟩
  · simpa only [(extChartAt I x).right_inv (hD hw.1)] using
      (Manifold.continuousWithinAt_chartDensity_of_mem_source I hρ
        ((extChartAt I x).map_target (hD hw.1)) (hc _ hw.2)).mono fun _ hv ↦ by exact hv.1.2
  by_cases hK' : (extChartAt I x).symm w ∈ K
  · rw [indicator_of_mem]
    exact ⟨⟨ball_subset_closedBall ((extChartAt I x).right_inv hw.1 ▸ hw.2.2),
      extChartAt_target_subset_range x hw.1⟩, hK'⟩
  · rw [indicator_of_notMem fun h ↦ by exact hK' h.2]
    exact ((Manifold.chartDensity_eq_zero_iff I hρ hw.1).2 (hρK _ hK')).symm

/-- **Compactly supported chart-continuous densities are integrable**: a density with the
`|det|` law vanishing off a compact `K`, whose chart density at each point of `K` is continuous
at the centre within the model range. -/
theorem Manifold.densityIntegrable_of_continuousWithinAt [T2Space M]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {K : Set M}
    (hK : IsCompact K) (hρK : ∀ x ∉ K, ρ x = 0)
    (hc : ∀ x ∈ K, ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I)
      (extChartAt I x x)) :
    Manifold.DensityIntegrable I ρ := by
  choose V hVo hxV hVs hVi using
    Manifold.exists_integrableOn_chartDensity_of_continuousWithinAt I hρ hK.isClosed hρK hc
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover V fun x _ ↦ (hVo x).mem_nhds (hxV x)
  obtain ⟨P, hP, -, hPV⟩ := Manifold.exists_isChartPartition_of_subset I (t := (t : Set M))
    t.countable_toSet (fun x _ ↦ hVo x) (fun x _ ↦ hVs x) subset_rfl
    fun x _ ↦ (isOpen_biUnion fun y _ ↦ hVo y).measurableSet_extChartAt_target_inter I x
  exact ⟨((t : Set M), P), hP.mono I (N := ∅)
      (fun x hx ↦ Or.inl (hcov (by_contra fun h ↦ hx (hρK x h)))) (fun _ ↦ by simp),
    fun x hx ↦ (hVi x).mono_set (inter_subset_inter_right _ (preimage_mono (hPV x hx))),
    Summable.of_finite⟩

end Positivity

/-! ### Witness: a point mass (continuity forced in `densityIntegral_pos`) -/

/-- **A point mass integrates to zero**: on `ℝ`, `ρ x b = |det b|` at `x = 0` and `0` elsewhere
obeys the `|det|` law, is nonnegative and integrable, is nonzero at `0`, and has integral `0`
against every function. Continuity at the point is forced in `Manifold.densityIntegral_pos` and
in the pointwise fundamental lemma. -/
theorem Manifold.exists_densityIntegral_smul_eq_zero_of_ne_zero [Fact (finrank ℝ ℝ = 1)] :
    ∃ ρ : Π x : ℝ, (Fin 1 → TangentSpace 𝓘(ℝ, ℝ) x) → ℝ,
      (∀ x (L : ℝ →L[ℝ] ℝ) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) ∧ (∀ x b, 0 ≤ ρ x b) ∧
        Manifold.DensityIntegrable 𝓘(ℝ, ℝ) ρ ∧ ρ 0 ≠ 0 ∧
          ∀ h : ℝ → ℝ, Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x b ↦ h x • ρ x b) = 0 := by
  set e : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  set ρ : Π x : ℝ, (Fin 1 → TangentSpace 𝓘(ℝ, ℝ) x) → ℝ :=
    fun x b ↦ if x = 0 then |e.det b| else 0 with hρdef
  have hN : ∀ x₀ : ℝ, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x₀).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x₀).symm ⁻¹' ({0} : Set ℝ)) = 0 := fun x₀ ↦ by
    rw [extChartAt_model_space_eq_id]
    simp
  have hρ : ∀ x (L : ℝ →L[ℝ] ℝ) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b := fun x L b ↦ by
    by_cases hx : x = 0
    · simp only [hρdef]
      rw [ite_eq_left hx, ite_eq_left hx, smul_eq_mul, ← abs_mul]
      exact congrArg abs (e.det_comp (L : ℝ →ₗ[ℝ] ℝ) b)
    · simp [hρdef, hx]
  have hz : ∀ x ∉ ({0} : Set ℝ), ρ x = 0 := fun x hx ↦ funext fun b ↦ by
    simp [hρdef, Set.mem_singleton_iff.not.1 hx]
  refine ⟨ρ, hρ, fun x b ↦ ?_, ?_, ?_, fun h ↦ ?_⟩
  · by_cases hx : x = 0 <;> simp [hρdef, hx]
  · exact (Manifold.densityIntegrable_zero 𝓘(ℝ, ℝ)).congr 𝓘(ℝ, ℝ) hN fun x hx ↦ (hz x hx).symm
  · intro h0
    have h1 := congrFun h0 ⇑e
    simp [hρdef, e.det_self] at h1
    exact one_ne_zero h1
  · have hl : ∀ x (L : ℝ →L[ℝ] ℝ) b, h x • ρ x (⇑L ∘ b) = |L.det| • (h x • ρ x b) :=
      fun x L b ↦ by rw [hρ x L b, smul_comm]
    rw [Manifold.densityIntegral_congr 𝓘(ℝ, ℝ) (ρ := fun x b ↦ h x • ρ x b) (ρ' := 0) hl hN
      fun x hx ↦ funext fun b ↦ by simp [hz x hx]]
    exact Manifold.densityIntegral_zero 𝓘(ℝ, ℝ)
