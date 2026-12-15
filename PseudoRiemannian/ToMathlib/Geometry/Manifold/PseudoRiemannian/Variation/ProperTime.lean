/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Horismos
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeSeparation

/-!
# Strict proper time comparison by a transverse variation

For a causal geodesic, the accelerated variation with positive corrected
index density increases the squared speed on both sides of every break.
A positive index direction therefore contradicts maximality in all causal types.
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

/-- A pointwise strict lower bound on squared speed in the open interval gives
a strict comparison of proper times. Endpoint derivatives are unnecessary. -/
theorem PseudoRiemannian.lt_lorentzianLength_of_lt_sq_speed
    [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hab : a < b) (hc : IsLocallyLipschitzCurveOn I γ (Icc a b))
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t ∈ Ioo a b, d < pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2) :
    (b - a) * √d < lorentzianLength I γ a b := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hab.le
    intervalIntegrable_const
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      hc.integrableOn_sqrt_inner_velocity) ?_ ?_
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.sqrt_le_sqrt (h t ht).le
  · have hn : volume.restrict (Ioc a b) (Ioo a b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self,
        Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    exact fun hz ↦ hn (measure_mono_null (fun t ht ↦ Real.sqrt_lt_sqrt hd (h t ht)) hz)

namespace PseudoRiemannian.TimeOrientation

variable [IsManifold I 1 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {o : TimeOrientation I M}

/-- Stationary squared speeds of common value `d` increase uniformly when their
second variations are positive. The resulting curves are future timelike. -/
theorem eventually_lt_sq_speed_of_second_deriv_pos {d : ℝ} (hd : 0 ≤ d)
    {X : ℝ → ℝ → M} {g h : ℝ → ℝ → ℝ}
    (hc : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ContMDiffOn 𝓘(ℝ) I 1 (X r) (Icc a b))
    (hv : ∀ t ∈ Icc a b, (velocityWithin I (X 0) (Icc a b) t).2 ∈
      o.coneStructure.cone (X 0 t))
    (ht : ∀ t ∈ Icc a b, ContinuousWithinAt
      (fun z : ℝ × ℝ ↦ velocityWithin I (X z.1) (Icc a b) z.2)
      (univ ×ˢ Icc a b) (0, t))
    (hder : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      HasDerivAt (fun x ↦ let v := velocityWithin I (X x) (Icc a b) t
                          pseudoInner ℝ v.2 v.2) (g r t) r ∧
        HasDerivAt (fun x ↦ g x t) (h r t) r)
    (hzero : ∀ t ∈ Icc a b,
      let v := velocityWithin I (X 0) (Icc a b) t
      pseudoInner ℝ v.2 v.2 = d ∧ g 0 t = 0)
    (hcont : ∀ t ∈ Icc a b, ContinuousWithinAt
      (Function.uncurry h) (univ ×ˢ Icc a b) (0, t))
    (hpos : ∀ t ∈ Icc a b, 0 < h 0 t) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (X r) (Icc a b) ∧
      ∀ t ∈ Icc a b, let v := velocityWithin I (X r) (Icc a b) t
        d < pseudoInner ℝ v.2 v.2 := by
  let V (r t : ℝ) := velocityWithin I (X r) (Icc a b) t
  let f (r t : ℝ) := pseudoInner ℝ (V r t).2 (V r t).2
  have hp := isCompact_Icc.eventually_pos_of_second_deriv_pos (f := fun r t ↦ f r t - d)
    (g := g) (h := h)
    (hder.mono fun r hr t ht ↦ ⟨(hr t ht).1.sub_const d, (hr t ht).2⟩)
    (fun t ht ↦ ⟨sub_eq_zero.mpr (hzero t ht).1, (hzero t ht).2⟩) hcont hpos
  have he := (isCompact_Icc (a := a) (b := b)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun r t ↦ t ∈ Icc a b → 0 < f r t → (V r t).2 ∈ o.timecone (X r t))
    fun t htm ↦ by
      have hnear := (ht t htm).eventually
        (eventually_mem_timecone_of_mem_cone (v := V 0 t) (hv t htm))
      filter_upwards [eventually_nhdsWithin_iff.mp hnear] with z hz hzK
      exact hz ⟨mem_univ _, hzK⟩
  filter_upwards [hc, hp, he.filter_mono nhdsWithin_le_nhds] with r hr hpr her
  refine ⟨?_, fun t ht ↦ sub_pos.mp (hpr t ht)⟩
  refine IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hr le_rfl fun _ _ _ hs t htm ↦ ?_
  exact o.timecone_subset_timelike _ (her t (hs htm) (hs htm) (hd.trans_lt
    (sub_pos.mp (hpr t (hs htm)))))

end PseudoRiemannian.TimeOrientation

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M} {a b : ℝ} {p : M}

/-- Coordinate criterion for strict proper time gain on a common parameter interval. -/
theorem eventually_lt_length_of_chart {d : ℝ} (hd₀ : 0 ≤ d)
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
    (∀ t ∈ Icc a b, f t 0 = d ∧ deriv (f t) 0 = 0 ∧ 0 < deriv (deriv (f t)) 0) →
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (Y r) (Icc a b) ∧
      (b - a) * √d < lorentzianLength I (Y r) a b := by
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
  suffices hh : ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (Y r) s ∧
      ∀ t ∈ s, d < pseudoInner ℝ (V r t).2 (V r t).2 by
    have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := 2) zero_le
    filter_upwards [hh] with r hr
    have := finiteDimensional_of_isLorentzian (I := I) p
    refine ⟨hr.1, lt_lorentzianLength_of_lt_sq_speed hab
      hr.1.isCausalCurveOn.isLocallyLipschitzCurveOn hd₀ ?_⟩
    intro t ht
    exact (congrArg (fun z : TangentBundle I M ↦ d < pseudoInner ℝ z.2 z.2)
      (velocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))).mp
      (hr.2 t (Ioo_subset_Icc_self ht))
  refine eventually_lt_sq_speed_of_second_deriv_pos hd₀ (g := fun r t ↦ deriv (f t) r)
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

/-- A causal broken curve with stationary constant squared speed and positive
corrected index density admits a variation of strictly greater proper time. -/
theorem exists_longer_variation_of_indexFormIntegrand_pos {m : ℝ} (hm : 0 ≤ m)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hA : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) a b)
    (hpos : ∀ c d, a ≤ c → c < d → d ≤ b →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc c d) →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc c d) →
      ∀ t ∈ Icc c d, let T := (velocityWithin I γ (Icc c d) t).2
        T ∈ o.coneStructure.cone (γ t) ∧ pseudoInner ℝ T T = m ∧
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
        o.coneStructure.IsTimelikeCurveOn (Y r) (Icc a b) ∧
        (b - a) * √m < lorentzianLength I (Y r) a b := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 2) zero_le
  refine cov.exists_variation_of_forall_chart hab hint hV hA (l := 𝓝[≠] 0)
    (P := fun x y f ↦ o.coneStructure.IsTimelikeCurveOn f (Icc x y) ∧
      (y - x) * √m < lorentzianLength I f x y)
    (fun x y z _ hxy hyz _ f g h hf hg he he' ↦ by
      have hh := (hf.1.congr he).union_Icc (hg.1.congr he')
      refine ⟨hh, ?_⟩
      rw [← hh.isCausalCurveOn.isLocallyLipschitzCurveOn.lorentzianLength_add hxy.le hyz.le,
        ← lorentzianLength_congr hxy.le he, ← lorentzianLength_congr hyz.le he']
      linarith only [hf.2, hg.2]) ?_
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
  have ht : ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (Y r) (Icc c d) ∧
      (d - c) * √m < lorentzianLength I (Y r) c d := by
    refine eventually_lt_length_of_chart hm (X := X) (U := U) (W := W) (p := p) cd hder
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

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {o : TimeOrientation I M} {p : N} {k : TangentSpace I (ι p)}
  {γ : ℝ → M} {b : ℝ}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "S" => Icc 0 b
local notation "C" => TimeOrientation.coneStructure o
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ S t)

/-- A transverse index direction above the acceleration pairing increases proper
time, with the initial endpoint moving on a prescribed curve. -/
theorem exists_longer_variation_of_inner_acceleration_lt_indexForm
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    {L : ℝ → M} (hL : ContMDiffAt 𝓘(ℝ) I 2 L 0) {w : TangentSpace I (L 0)}
    (hw : w ∈ (C).cone (L 0))
    (h0 : velocityWithin I γ S 0 = ⟨L 0, w⟩)
    (V : ∀ t, TangentSpace I (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : velocity I L 0 = ⟨γ 0, V 0⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ S, pseudoInner ℝ (V t) (T t) = 0)
    (hpos : pseudoInner ℝ (cov.accelerationWithin L univ 0) w < cov.indexForm γ 0 b V V) :
    ∃ X : ℝ → ℝ → M,
      (∀ t ∈ S, X 0 t = γ t ∧
        velocity I (fun r ↦ X r t) 0 = ⟨γ t, V t⟩) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℝ),
        X r 0 = L r ∧ X r b = γ b ∧ (C).IsTimelikeCurveOn (X r) S ∧
          b * √(pseudoInner ℝ w w) < lorentzianLength I (X r) 0 b := by
  obtain ⟨_, -, hcw⟩ := o.mem_coneStructure_cone.mp hw
  have hw' : w ≠ 0 := by
    rintro rfl
    exact (C).blunt _ hw
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hm := hcov.isPseudoMetricCompatible
  have hne : T 0 ≠ 0 :=
    (congrArg (fun z : TangentBundle I M ↦ z.2 ≠ 0) h0).mpr hw'
  have hf : T 0 ∈ (C).cone (γ 0) :=
    (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ (C).cone z.proj) h0).mpr hw
  have hb := lt_of_velocityWithin_Icc_eq h0 hw'
  have hstart := left_mem_Icc.mpr hb.le
  let K : ∀ t, TangentSpace I (γ t) := T
  have hK : cov.IsParallelOn γ S K := hg.isParallelOn_velocityWithin
  have hn (t : ℝ) (ht : t ∈ S) : pseudoInner ℝ (K t) (K t) = pseudoInner ℝ w w := by
    rw [hm.inner_eq_of_isParallelOn ordConnected_Icc hK hK hstart ht]
    exact pseudoInner_eq_of_tangentBundle_eq h0 h0
  have hfuture (t : ℝ) (ht : t ∈ S) : K t ∈ (C).cone (γ t) := by
    obtain ⟨Z, -, hZ⟩ := hK.exists_inner_eq_one hm ordConnected_Icc
      (hg.contMDiffOn_one (uniqueDiffOn_Icc hb)) hstart hne
    refine (o.mem_cone_iff_of_isPreconnected
      (X := velocityWithin I γ S) isPreconnected_Icc hK.1.continuousOn ?_ hstart ht).mp hf
    intro u hu
    refine ⟨hcw.1.1.trans_eq (hn u hu).symm, ?_⟩
    have hu' := hZ u hu
    intro he
    have hku : K u = 0 := he
    rw [hku, pseudoInner_zero_right] at hu'
    exact zero_ne_one hu'
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : TangentSpace I (γ 0),
      (⟨γ 0, A₀⟩ : TangentBundle I M) = ⟨L 0, cov.accelerationWithin L univ 0⟩ :=
    ⟨_, TotalSpace.mk_cast (congrArg TotalSpace.proj h0).symm _⟩
  have hstrict : 0 < (cov.indexForm γ 0 b V V - pseudoInner ℝ A₀ (K 0)) / b := by
    apply div_pos (sub_pos.mpr _) hb
    exact (pseudoInner_eq_of_tangentBundle_eq hA₀ h0).trans_lt hpos
  obtain ⟨A, hA, ha, hb', he⟩ :=
    hg.exists_accelerationField_of_isPiecewiseContMDiffOn hm hb hne A₀ hV
  have hv : velocity I (fun _ : ℝ ↦ γ b) 0 = ⟨γ b, V b⟩ := by
    rw [hvb]
    simp only [velocity, mfderiv_const]; rfl
  have hα : (⟨L 0, cov.accelerationWithin L univ 0⟩ : TangentBundle I M) =
      ⟨γ 0, A 0⟩ := by rw [ha]; exact hA₀.symm
  have hβ : (⟨γ b, cov.accelerationWithin (fun _ ↦ γ b) univ 0⟩ : TangentBundle I M) =
      ⟨γ b, A b⟩ := by
    rw [hb']
    exact TotalSpace.mk_inj.mpr ((isGeodesicOn_iff_accelerationWithin_eq_zero.mp
      (isGeodesicOn_const (cov := cov) (γ b))).2 0 (mem_univ _))
  have hpairs : ∀ x y, 0 ≤ x → x < y → y ≤ b →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc x y) →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc x y) →
      ∀ t ∈ Icc x y, let w := (velocityWithin I γ (Icc x y) t).2
        w ∈ (C).cone (γ t) ∧ pseudoInner ℝ w w = pseudoInner ℝ (K 0) (K 0) ∧
        pseudoInner ℝ (cov.covDerivWithin γ (Icc x y) V t) w = 0 ∧
        0 < cov.indexFormIntegrand γ (Icc x y) V V t +
          pseudoInner ℝ (cov.covDerivWithin γ (Icc x y) A t) w := by
    intro x y hx hxy hy hV' hA' t ht
    have hu := uniqueDiffOn_Icc hxy
    have hsub := Icc_subset_Icc hx hy
    let K' : ∀ t, TangentSpace I (γ t) := fun t ↦ (velocityWithin I γ (Icc x y) t).2
    have hk' : cov.IsParallelOn γ (Icc x y) K' :=
      (hg.mono hsub hu).isParallelOn_velocityWithin
    have hke (z : ℝ) (hz : z ∈ Icc x y) : K' z = K z :=
      TotalSpace.mk_inj.mp (velocityWithin_subset hsub (hu z hz)
        (hg.mdifferentiableWithinAt (hsub hz)))
    have ht' := hsub ht
    have hh (W : ∀ t, TangentSpace I (γ t))
        (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (Icc x y)) :
        derivWithin (fun u ↦ pseudoInner ℝ (W u) (K u)) (Icc x y) t =
          pseudoInner ℝ (cov.covDerivWithin γ (Icc x y) W t) (K' t) := by
      have hw : EqOn (fun u ↦ pseudoInner ℝ (W u) (K u))
          (fun u ↦ pseudoInner ℝ (W u) (K' u)) (Icc x y) :=
        fun z hz ↦ congrArg (pseudoInner ℝ (W z)) (hke z hz).symm
      rw [derivWithin_congr hw (hw ht), hm.derivWithin_inner_covDerivWithin (hu t ht)
        ((hW t ht).mdifferentiableWithinAt one_ne_zero) (hk'.1 t ht), hk'.2 t ht,
        pseudoInner_zero_right, add_zero]
    refine ⟨(congrArg (fun w ↦ w ∈ (C).cone (γ t)) (hke t ht)).mpr
      (hfuture t ht'), ?_, ?_, ?_⟩
    · exact (pseudoInner_eq_of_tangentBundle_eq
        (velocityWithin_subset hsub (hu t ht) (hg.mdifferentiableWithinAt ht'))
        (velocityWithin_subset hsub (hu t ht) (hg.mdifferentiableWithinAt ht'))).trans
          ((hn t ht').trans (hn 0 hstart).symm)
    · have hhV := hh V hV'
      have hz : EqOn (fun u ↦ pseudoInner ℝ (V u) (K u)) (fun _ ↦ 0) (Icc x y) :=
        fun z hz ↦ hperp z (hsub hz)
      rw [derivWithin_congr hz (hz ht), derivWithin_fun_const] at hhV
      exact hhV.symm
    · have hhA := hh A hA'
      have hdq := ((he x y hx hxy hy hV').2 t ht).derivWithin (hu t ht)
      rw [← hhA, hdq, add_sub_cancel]
      exact hstrict
  obtain ⟨X, hX, he'⟩ := TimeOrientation.exists_longer_variation_of_indexFormIntegrand_pos
    (o := o) (hcw.1.1.trans_eq (hn 0 hstart).symm) hcov hb hint hV hA hpairs hL contMDiffAt_const
    hv0 hv hα hβ
  exact ⟨X, fun t ht ↦ ⟨congrArg TotalSpace.proj (hX t ht).2.1, (hX t ht).2.1⟩,
    by simpa only [sub_zero, hn 0 hstart] using he'⟩

end PseudoRiemannian
