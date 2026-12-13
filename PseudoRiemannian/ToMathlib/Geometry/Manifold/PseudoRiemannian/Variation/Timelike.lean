/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Null
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.NullChart
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Variation

/-!
# Timelike variations from derivatives of the signed squared speed

On a closed chart interval, the chart velocity and the second transverse derivative of
the squared speed are continuous at the central slice. The strict sign then persists uniformly.
`exists_timelike_variation_of_indexFormIntegrand_pos` applies this on each regular arc
and joins the variations with identical endpoint curves at the breaks.
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M} {a b : ℝ} {p : M}

/-- A future causal central arc with stationary zero squared speed and positive
second transverse derivative deforms to future timelike arcs on a common parameter
neighbourhood. Only the coordinate position, velocity and their first two transverse
derivatives must be jointly continuous at the central slice. -/
theorem eventually_isTimelikeCurveOn_of_chart
    (hab : a < b) {X U W : ℝ → ℝ → E × E}
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      (X r t).1 ∈ interior (extChartAt I p).target ∧
      HasDerivAt (fun u ↦ X u t) (U r t) r ∧ HasDerivAt (fun u ↦ U u t) (W r t) r)
    (hx : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (fun t ↦ (X r t).1) (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun z ↦ (X r z).1) (X r t).2 (Icc a b) t)
    (hreg : ∀ F ∈ ({X, U, W} : Set (ℝ → ℝ → E × E)),
      ∀ t ∈ Icc a b, ContinuousWithinAt (Function.uncurry F) (univ ×ˢ Icc a b) (0, t)) :
    let Y := fun r t ↦ (extChartAt I p).symm (X r t).1
    let f := fun t r ↦ metricInChart I p (X r t).1 (X r t).2 (X r t).2
    (∀ t ∈ Icc a b, (velocityWithin I (Y 0) (Icc a b) t).2 ∈ o.coneStructure.cone (Y 0 t)) →
    (∀ t ∈ Icc a b, f t 0 = 0 ∧ deriv (f t) 0 = 0 ∧ 0 < deriv (deriv (f t)) 0) →
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (Y r) (Icc a b) := by
  intro Y f hv hp
  let s := Icc a b
  let φ := extChartAt I p
  let e := trivializationAt E (TangentSpace I) p
  let V := fun r t ↦ velocityWithin I (Y r) s t
  let G := fun z : E × E ↦ metricInChart I p z.1 z.2 z.2
  have hc : ∀ᶠ r in 𝓝 (0 : ℝ), ContMDiffOn 𝓘(ℝ) I 1 (Y r) s ∧
      ∀ t ∈ s, V r t ∈ e.source ∧ e (V r t) = (Y r t, (X r t).2) ∧
        pseudoInner ℝ (V r t).2 (V r t).2 = f t r := by
    filter_upwards [hnear, hx] with r hr hx'
    have hm : MapsTo (fun t ↦ (X r t).1) s φ.target :=
      fun t ht ↦ interior_subset (s := φ.target) (a := (X r t).1) (hr t ht).1
    have hy : ContMDiffOn 𝓘(ℝ) I 1 (Y r) s :=
      (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).comp
        (contMDiffOn_iff_contDiffOn.mpr hx'.1) hm
    refine ⟨hy, fun t ht ↦ ?_⟩
    have hs : Y r t ∈ (chartAt H p).source := by
      simpa only [Y, φ, extChartAt_source] using φ.map_target (hm ht)
    have he : Y r t ∈ e.baseSet := by simpa [e] using hs
    have heq : EqOn (φ ∘ Y r) (fun u ↦ (X r u).1) s :=
      fun u hu ↦ φ.right_inv (hm hu)
    have hu := uniqueDiffOn_Icc hab t ht
    have hd : e.continuousLinearMapAt ℝ (Y r t) (V r t).2 = (X r t).2 := by
      rw [continuousLinearMapAt_velocityWithin hs ((hy t ht).mdifferentiableWithinAt one_ne_zero)
        hu, derivWithin_congr heq (heq ht), (hx'.2 t ht).derivWithin hu]
    refine ⟨e.mem_source.mpr he, Prod.ext (e.coe_fst (e.mem_source.mpr he)) ?_, ?_⟩
    · exact (e.continuousLinearMapAt_apply_of_mem ℝ he (V r t).2).symm.trans hd
    · refine (inner_eq_metricInChart hs (V r t).2 (V r t).2).trans ?_
      unfold f
      have he' : extChartAt I p (Y r t) = (X r t).1 := heq ht
      rw [hd, he']
  have hg {z : E × E} (hz : z.1 ∈ interior φ.target) : ContDiffAt ℝ 2 G z := by
    have h := (contDiffOn_metricInChart_of_contMDiffVectorBundle (I := I) (n := 2) p).contDiffAt
      (mem_interior_iff_mem_nhds.mp hz)
    exact ((h.comp z contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  let B (r t : ℝ) := fderiv ℝ (fderiv ℝ G) (X r t) (U r t) (U r t) +
    fderiv ℝ G (X r t) (W r t)
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ s,
      HasDerivAt (fun u ↦ pseudoInner ℝ (V u t).2 (V u t).2) (deriv (f t) r) r ∧
      HasDerivAt (deriv (f t)) (B r t) r := by
    filter_upwards [hnear.eventually_nhds, hc.eventually_nhds] with r hr hr' t ht
    have hG := hg (z := X r t) (hr.self_of_nhds t ht).1
    have hX' := hr.mono fun u h ↦ (h t ht).2.1
    have hF : DifferentiableAt ℝ (G ∘ (fun u ↦ X u t)) r :=
      (hG.differentiableAt two_ne_zero).comp (f := fun u ↦ X u t) r
        hX'.self_of_nhds.differentiableAt
    exact ⟨hF.hasDerivAt.congr_of_eventuallyEq (hr'.mono fun _ h ↦ (h.2 t ht).2.2),
      hG.hasDerivAt_deriv_comp (x := fun u ↦ X u t) (v := fun u ↦ U u t) hX'
        (hr.self_of_nhds t ht).2.2⟩
  refine eventually_isTimelikeCurveOn_of_second_deriv_pos (g := fun r t ↦ deriv (f t) r)
    (h := B) (hc.filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.1) hv ?_ hd
    (fun t ht ↦ ⟨(hc.self_of_nhds.2 t ht).2.2.trans (hp t ht).1, (hp t ht).2.1⟩) ?_ ?_
  · intro t ht
    have hZ := hreg X (by simp) t ht
    have hY : ContinuousWithinAt (Function.uncurry Y) (univ ×ˢ s) (0, t) :=
      (continuousAt_extChartAt_symm'' (interior_subset (hnear.self_of_nhds t ht).1))
        |>.comp_continuousWithinAt
        (f := fun z : ℝ × ℝ ↦ (X z.1 z.2).1) (x := (0, t)) hZ.fst
    have he : (Y 0 t, (X 0 t).2) ∈ e.target := by
      rw [← (hc.self_of_nhds.2 t ht).2.1]
      exact e.toOpenPartialHomeomorph.map_source (hc.self_of_nhds.2 t ht).1
    refine ((e.toOpenPartialHomeomorph.continuousAt_symm he).comp_continuousWithinAt
      (f := fun z : ℝ × ℝ ↦ (Y z.1 z.2, (X z.1 z.2).2)) (x := (0, t))
      (hY.prodMk hZ.snd)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [continuous_fst.continuousWithinAt.eventually hc, self_mem_nhdsWithin]
        with z hz hz'
      have h := hz.2 z.2 hz'.2
      exact ((congrArg e.toOpenPartialHomeomorph.symm h.2.1.symm).trans
        (e.toOpenPartialHomeomorph.left_inv h.1)).symm
    · exact ((congrArg e.toOpenPartialHomeomorph.symm (hc.self_of_nhds.2 t ht).2.1.symm).trans
        (e.toOpenPartialHomeomorph.left_inv (hc.self_of_nhds.2 t ht).1)).symm
  · intro t ht
    have hZ := hreg X (by simp) t ht
    have hU := hreg U (by simp) t ht
    have hW := hreg W (by simp) t ht
    have hG := (hg (z := X 0 t) (hnear.self_of_nhds t ht).1).fderiv_right (m := 1) (by norm_num)
    have hG' := hG.fderiv_right (m := 0) le_rfl
    exact (((hG'.continuousAt.comp_continuousWithinAt (f := Function.uncurry X)
      (x := (0, t)) hZ).clm_apply hU).clm_apply hU).add
      ((hG.continuousAt.comp_continuousWithinAt (f := Function.uncurry X)
      (x := (0, t)) hZ).clm_apply hW)
  · intro t ht
    rw [← (hd.self_of_nhds t ht).2.deriv]
    exact (hp t ht).2.2

end PseudoRiemannian.TimeOrientation

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M} {a b : ℝ}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {γ : ℝ → M} {V A : ∀ t, TangentSpace I (γ t)} {L R : ℝ → M}

/-- A piecewise future null curve admits a timelike variation with prescribed endpoint
curves if its signed squared speed is stationary and its corrected index density is positive
on every regular arc. Both one-sided velocities at a break are tested. -/
theorem exists_timelike_variation_of_indexFormIntegrand_pos
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hA : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) a b)
    (hpos : ∀ c d, a ≤ c → c < d → d ≤ b →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc c d) →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc c d) →
      ∀ t ∈ Icc c d, let T := (velocityWithin I γ (Icc c d) t).2
        T ∈ o.coneStructure.cone (γ t) ∧ pseudoInner ℝ T T = 0 ∧
        pseudoInner ℝ (cov.covDerivWithin γ (Icc c d) V t) T = 0 ∧
        0 < cov.indexFormIntegrand γ (Icc c d) V V t +
          pseudoInner ℝ (cov.covDerivWithin γ (Icc c d) A t) T)
    (hL : ContMDiffAt 𝓘(ℝ) I 2 L 0) (hR : ContMDiffAt 𝓘(ℝ) I 2 R 0)
    (hlv : velocity I L 0 = ⟨γ a, V a⟩) (hrv : velocity I R 0 = ⟨γ b, V b⟩)
    (hla : (⟨L 0, cov.accelerationWithin L univ 0⟩ : TangentBundle I M) = ⟨γ a, A a⟩)
    (hra : (⟨R 0, cov.accelerationWithin R univ 0⟩ : TangentBundle I M) = ⟨γ b, A b⟩) :
    ∃ Y : ℝ → ℝ → M,
      (∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Y r t) 0 ∧
        velocity I (fun r ↦ Y r t) 0 = ⟨γ t, V t⟩ ∧
        (⟨Y 0 t, cov.accelerationWithin (fun r ↦ Y r t) univ 0⟩ : TangentBundle I M) =
          ⟨γ t, A t⟩) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℝ), Y r a = L r ∧ Y r b = R r ∧
        o.coneStructure.IsTimelikeCurveOn (Y r) (Icc a b) := by
  refine cov.exists_variation_of_forall_chart hab hint hV hA (l := 𝓝[≠] 0)
    (P := fun x y f ↦ o.coneStructure.IsTimelikeCurveOn f (Icc x y))
    (fun _ _ _ _ _ _ _ _ _ _ hf hg he he' ↦ (hf.congr he).union_Icc (hg.congr he')) ?_
    L R ⟨hL, hlv, hla⟩ ⟨hR, hrv, hra⟩
  intro c d hc cd hd p hp hv ha f g hf hg
  have hu := uniqueDiffOn_Icc cd
  obtain ⟨X, U, W, hY, hnear, hzero, hreg⟩ := cov.exists_variation_in_chart
    hu isCompact_Icc (left_mem_Icc.mpr cd.le) (right_mem_Icc.mpr cd.le)
    cd.ne hp hv ha hf.1 hg.1 hf.2.1 hg.2.1 hf.2.2 hg.2.2
  let Y := fun r t ↦ (extChartAt I p).symm (X r t).1
  refine ⟨Y, hY, ?_⟩
  have hpt := hpos c d hc cd hd hv ha
  have hder := hnear.mono fun _ h ↦ h.2.2.2
  have ht : ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (Y r) (Icc c d) := by
    refine eventually_isTimelikeCurveOn_of_chart (X := X) (U := U) (W := W) (p := p) cd hder
      (Eventually.of_forall (hreg X (by simp)).1) (fun F hF ↦ (hreg F hF).2) ?_ ?_
    · have he (t : ℝ) (ht : t ∈ Icc c d) : Y 0 t = γ t :=
        congrArg TotalSpace.proj (hY t ht).2.1
      intro t ht
      have hv₀ := velocityWithin_congr_of_mem (I := I) he ht
      exact (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ o.coneStructure.cone z.proj)
        hv₀).mpr (hpt t ht).1
    · intro t ht
      obtain ⟨hchart, hint'⟩ := hp t ht
      obtain ⟨-, hnull, hstat, hstrict⟩ := hpt t ht
      have hV' := (hv t ht).mdifferentiableWithinAt one_ne_zero
      have hA' := (ha t ht).mdifferentiableWithinAt one_ne_zero
      have hx : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun u ↦ X u t) (U r t) r :=
        hder.mono fun r hr ↦ (hr t ht).2.1
      have hw := (hder.self_of_nhds t ht).2.2
      rw [(hzero t).2.2] at hw
      obtain ⟨h₁, h₂⟩ := hcov.hasDerivAt_sq_speed_of_variation hchart hint' (hu t ht) hV' hA'
        hx (hzero t).1 (hzero t).2.1 hw
      refine ⟨?_, h₁.deriv.trans (by rw [hstat, mul_zero]), ?_⟩
      · have hγ := (Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt.mp
          hV').1
        have hn := (inner_eq_metricInChart hchart (velocityWithin I γ (Icc c d) t).2
          (velocityWithin I γ (Icc c d) t).2).symm.trans hnull
        rw [continuousLinearMapAt_velocityWithin hchart hγ (hu t ht)] at hn
        simp only [(hzero t).1]
        exact hn
      · rw [h₂.deriv]
        exact mul_pos zero_lt_two hstrict
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, ht] with r hr h
  exact ⟨hr.1, hr.2.1, h⟩

end PseudoRiemannian.TimeOrientation
