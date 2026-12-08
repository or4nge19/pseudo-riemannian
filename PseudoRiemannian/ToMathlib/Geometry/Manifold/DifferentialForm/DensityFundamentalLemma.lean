/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.BumpFunction
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityPositivity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity

/-!
# The fundamental lemma of the calculus of variations, integral form

A density whose integral against every compactly supported `C^r` test function vanishes has a
chart-null support (du Bois-Reymond; Bourbaki, *Variétés* 10.1: chart-null is *localement
négligeable*). The route is one chart per point and no measure on `M`: a test function `ψ` of
the model, supported in the interior of the chart target, read through the chart and extended
by zero (`contMDiff_indicator_comp_extChartAt`), integrates against `ρ` as `ψ` against the chart
density (locality, `Manifold.densityIntegral_eq_setIntegral`); Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` kills the chart density a.e. on that
interior, and the rest of the target lies in the frontier of the convex model range, Haar-null
(`Convex.addHaar_frontier`). Corners included. This file owns:

* `Manifold.chartDensity_smul`: the chart density of `h • ρ`.
* `Manifold.densityIntegral_indicator_comp_extChartAt_smul`: a test function read in one chart
  integrates against `ρ` as against the chart density.
* `Manifold.locallyIntegrableOn_chartDensity_interior`: integrable test pairings make every chart
  density locally integrable on the interior of the chart target.
* `Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero` (the integral form),
  `Manifold.eq_zero_of_densityIntegral_smul_eq_zero` (at a point of chart continuity),
  `Manifold.eq_zero_of_forall_densityIntegral_smul_eq_zero` (chart-continuous densities, no
  integrability), `Manifold.eq_zero_of_forall_densityIntegral_smul_smul_eq_zero` (the shape
  `∫ h f dμ = 0`) and `Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero`
  (`μ` the volume density of a field of bilinear forms, any signature).

**Hypotheses.**
* `CompleteSpace W`: FORCED (`Manifold.densityIntegral_of_not_completeSpace`: every integral is
  `0`, while a bump density in an incomplete normed space is integrable and nonzero).
* Integrability of the test pairings `hi`: FORCED (a Bernstein set `B ⊆ ℝ`, `ρ = 1_B dx`: every
  `h • ρ` with `h ≠ 0` is non-measurable, so every integral is the junk `0`; `B` is not null).
* `r ≤ ∞`: FORCED (`r = ω`: the only compactly supported analytic function on `ℝ` is `0`, and
  `ρ = dx` passes).
* The `|det|` law: FORCED (`ρ x b = 0` on chart frames and `1` on the others: every chart integral
  is `0`, the support is everything).
* `T2Space M` in the integral and the pointwise forms: FORCED; the design file stated both
  without it, and both are false there. Falsifier: glue to `ℝ` copies `ℝ_k`, `k ≥ 1`, of the line
  along `ℝ \ C_k`, `C_k` closed nowhere dense with `⋃ C_k` of full measure (fat Cantor sets);
  `ρ = |dx|` on `ℝ`, `-|dx|` at the twin in `ℝ_k` of each point of `C_k \ ⋃_{j<k} C_j`, `0` at the
  other twins. A test function agrees with its twin on the dense `ℝ \ C_k`, hence everywhere, so
  `∫ h ρ = ∫ h - ∫_{⋃ C_k} h = 0`, every `h • ρ` integrable; yet the support is not chart-null
  and the chart density at `0 ∈ ℝ` is the constant `1`. The line with two origins does not
  falsify it (its non-separated locus is chart-null); the exact boundary is not pursued.
* Continuity at the point (pointwise form): FORCED (the compiled point mass
  `Manifold.exists_densityIntegral_smul_eq_zero_of_ne_zero`).
* `T2Space M` in the continuous forms: ROUTE (the integrability criterion
  `Manifold.densityIntegrable_of_continuousWithinAt` and the integral form); the falsifier above
  is not chart-continuous at the twins.
* `IsManifold I r M`: ROUTE/definition (the test class; `IsManifold I 1 M` for `chartDensity`).
-/

@[expose] public section

open Set MeasureTheory Module Function Bundle Filter Metric
open scoped Manifold Topology ContDiff

noncomputable section

section FundamentalLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
  [Fact (finrank ℝ E = n)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The chart density of `h • ρ` is `h`, read through the chart, times the chart density of
`ρ`. -/
theorem Manifold.chartDensity_smul (h : M → ℝ) (ρ : Π x : M, (Fin n → TangentSpace I x) → W)
    (x₀ : M) (y : E) :
    Manifold.chartDensity I (fun x b ↦ h x • ρ x b) x₀ y =
      h ((extChartAt I x₀).symm y) • Manifold.chartDensity I ρ x₀ y :=
  rfl

/-- **A test function read in one chart**: for `ψ` supported in the chart target at `x₀`, the
density `ψ ∘ φ • ρ` (extended by zero off the chart) integrates as `ψ` against the chart
density. No integrability is assumed: off it both sides vanish. -/
theorem Manifold.densityIntegral_indicator_comp_extChartAt_smul
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x₀ : M} {ψ : E → ℝ}
    (hψ : support ψ ⊆ (extChartAt I x₀).target) :
    Manifold.densityIntegral I (fun x b ↦
        (extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀) x • ρ x b) =
      ∫ y, ψ y • Manifold.chartDensity I ρ x₀ y
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  rw [Manifold.densityIntegral_eq_setIntegral I (x₀ := x₀)
      (fun y L b ↦ by rw [hρ y L b, smul_comm])
      fun x hx ↦ by_contra fun hs ↦ hx (funext fun b ↦ by
        rw [indicator_of_notMem hs, zero_smul, Pi.zero_apply])]
  refine (setIntegral_congr_fun ((inter_eq_left
    (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
      (fun _ hy ↦ (extChartAt I x₀).map_target hy) ▸
    (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀)
      fun y hy ↦ ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_)
  · rw [Manifold.chartDensity_smul, indicator_of_mem ((extChartAt I x₀).map_target hy),
      comp_apply, (extChartAt I x₀).right_inv hy]
  · rw [notMem_support.1 fun h ↦ hy (hψ h), zero_smul]

/-- **Integrable test pairings make chart densities locally integrable**: on a Hausdorff manifold
of class `C^r`, `r ≤ ∞`, if `h • ρ` is integrable for every compactly supported `C^r` function
`h`, the chart density at every `x₀` is locally integrable on the interior of the chart target. -/
theorem Manifold.locallyIntegrableOn_chartDensity_interior [T2Space M] {r : ℕ∞ω} (hr : r ≤ ∞)
    [IsManifold I r M] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hi : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.DensityIntegrable I fun x b ↦ h x • ρ x b) (x₀ : M) :
    LocallyIntegrableOn (Manifold.chartDensity I ρ x₀) (interior (extChartAt I x₀).target)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  intro z hz
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  let ψ : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target := fun y hy ↦
    interior_subset (hδs (closedBall_subset_ball (half_lt_self hδ) (ψ.tsupport_eq ▸ hy.1)))
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi _
    (contMDiff_indicator_comp_extChartAt ((ψ.contDiff (n := ⊤)).of_le hr) ψ.hasCompactSupport
      hψt) (hasCompactSupport_indicator_comp_extChartAt ψ.hasCompactSupport hψt)
  refine ⟨ball z (δ / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by positivity)),
    ((Manifold.integrableOn_chartDensity_target I _ (fun y L b ↦ by rw [hρ y L b, smul_comm])
      hP hint hsum x₀).mono_set fun y hy ↦ interior_subset (hδs (ball_subset_ball
        (by linarith) hy))).congr_fun (fun y hy ↦ ?_) measurableSet_ball⟩
  rw [Manifold.chartDensity_smul, indicator_of_mem ((extChartAt I x₀).map_target
      (interior_subset (hδs (ball_subset_ball (by linarith) hy)))), comp_apply,
    (extChartAt I x₀).right_inv (interior_subset (hδs (ball_subset_ball (by linarith) hy))),
    ψ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

variable [CompleteSpace W]

/-- **The fundamental lemma of the calculus of variations, integral form** (du Bois-Reymond), on
a Hausdorff manifold with corners: a locally integrable density with the `|det|` law (`h • ρ`
integrable for every `C^r` test function `h`) whose integral against every test function
vanishes has a chart-null support. Test functions of any class `r ≤ ∞` the manifold carries. -/
theorem Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero [T2Space M] {r : ℕ∞ω}
    (hr : r ≤ ∞) [IsManifold I r M] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hi : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.DensityIntegrable I fun x b ↦ h x • ρ x b)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x b ↦ h x • ρ x b) = 0) (x₀ : M) :
    Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' {x | ρ x ≠ 0}) =
      0 := by
  have hT : MeasurableSet ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' univ) := by
    rw [preimage_univ, inter_univ]
    exact (inter_eq_left (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
      (fun _ hy ↦ (extChartAt I x₀).map_target hy) ▸
      (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀
  simpa only [univ_inter] using
    Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero I _ hρ hT
    ((ae_restrict_iff' hT).2 (by
      filter_upwards [isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (Manifold.locallyIntegrableOn_chartDensity_interior I hr hρ hi x₀)
        fun g hg hgc hgs ↦ (Manifold.densityIntegral_indicator_comp_extChartAt_smul I hρ
          ((subset_tsupport g).trans (hgs.trans interior_subset))).symm.trans
          (h0 _ (contMDiff_indicator_comp_extChartAt (hg.of_le hr) hgc
            fun y hy ↦ interior_subset (hgs hy.1))
            (hasCompactSupport_indicator_comp_extChartAt hgc
              fun y hy ↦ interior_subset (hgs hy.1))),
        measure_eq_zero_iff_ae_notMem.1 (I.convex_range.addHaar_frontier
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)] with y hy hfr hyT
      refine hy ?_
      rw [extChartAt_target, interior_inter,
        ((chartAt H x₀).open_target.preimage I.continuous_symm).interior_eq]
      exact ⟨((extChartAt_target I x₀).subset hyT.1).1, by_contra fun h ↦
        hfr ⟨subset_closure (extChartAt_target_subset_range x₀ hyT.1), h⟩⟩))

/-- **The fundamental lemma at a point of continuity**: under the hypotheses of the integral form,
`ρ` vanishes wherever its chart density is continuous at the centre. -/
theorem Manifold.eq_zero_of_densityIntegral_smul_eq_zero [T2Space M] {r : ℕ∞ω} (hr : r ≤ ∞)
    [IsManifold I r M] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hi : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.DensityIntegrable I fun x b ↦ h x • ρ x b)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x b ↦ h x • ρ x b) = 0) {x : M}
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x)) :
    ρ x = 0 :=
  Manifold.eq_zero_of_continuousWithinAt_chartDensity I hρ
    (Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero I hr hρ hi h0 x) hc

/-- **The fundamental lemma for a chart-continuous density**: no integrability hypothesis, the
test pairings being compactly supported and continuous (`densityIntegrable_of_continuousWithinAt`).
-/
theorem Manifold.eq_zero_of_forall_densityIntegral_smul_eq_zero [T2Space M] {r : ℕ∞ω}
    (hr : r ≤ ∞) [IsManifold I r M] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hc : ∀ x, ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x))
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x b ↦ h x • ρ x b) = 0) :
    ρ = 0 := by
  funext x
  refine Manifold.eq_zero_of_densityIntegral_smul_eq_zero I hr hρ (fun h hh hhc ↦ ?_) h0 (hc x)
  refine Manifold.densityIntegrable_of_continuousWithinAt I (K := tsupport h)
    (fun y L b ↦ by rw [hρ y L b, smul_comm]) hhc
    (fun y hy ↦ funext fun b ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) fun y _ ↦ ?_
  exact (hh.continuous.continuousAt.comp_continuousWithinAt
    (((continuousOn_extChartAt_symm y).continuousWithinAt
      (mem_extChartAt_target y)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin y))).smul (hc y)

/-- **The fundamental lemma against a density** (the shape `∫ h f dμ = 0`): for `μ` real with the
`|det|` law and chart-continuous, and `f` continuous, `∫ h f dμ = 0` for every test function `h`
forces `f x = 0` wherever `μ x ≠ 0`. -/
theorem Manifold.eq_zero_of_forall_densityIntegral_smul_smul_eq_zero [T2Space M] {r : ℕ∞ω}
    (hr : r ≤ ∞) [IsManifold I r M] {μ : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hμ : ∀ x (L : E →L[ℝ] E) b, μ x (⇑L ∘ b) = |L.det| • μ x b)
    (hμc : ∀ x, ContinuousWithinAt (Manifold.chartDensity I μ x) (range I) (extChartAt I x x))
    {f : M → W} (hf : Continuous f)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x b ↦ (h x * μ x b) • f x) = 0) {x : M}
    (hx : μ x ≠ 0) : f x = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, μ x b ≠ 0 := not_forall.1 fun h ↦ hx (funext h)
  exact (smul_eq_zero.1 (congrFun (congrFun (Manifold.eq_zero_of_forall_densityIntegral_smul_eq_zero
    I hr (ρ := fun x b ↦ μ x b • f x) (Manifold.smul_density_comp I hμ f)
    (fun y ↦ (hμc y).smul (hf.continuousAt.comp_continuousWithinAt
      (((continuousOn_extChartAt_symm y).continuousWithinAt
        (mem_extChartAt_target y)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin y))))
    fun h hh hhc ↦ by simpa only [mul_smul] using h0 h hh hhc) x) b)).resolve_left hb

/-- **The fundamental lemma against the volume density of `g`** (any signature): `g`
continuous, `f` continuous, `∫ h f dμ_g = 0` for every test function `h`; then `f` vanishes
wherever `g` is nondegenerate. -/
theorem Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero [T2Space M]
    {r : ℕ∞ω} (hr : r ≤ ∞) [IsManifold I r M]
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)))
    {f : M → W} (hf : Continuous f)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I
        (fun x b ↦ (h x * Manifold.volumeDensity (n := n) I g x b) • f x) = 0)
    {x : M} (hnd : ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0) : f x = 0 :=
  Manifold.eq_zero_of_forall_densityIntegral_smul_smul_eq_zero I hr
    (Manifold.volumeDensity_comp I g)
    (fun y ↦ Manifold.continuousWithinAt_chartDensity_volumeDensity I (hg y)) hf h0
    fun h ↦ (Manifold.volumeDensity_ne_zero_iff I g x _).2
      ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).linearIndependent, hnd⟩
        (congrFun h _)

end FundamentalLemma
