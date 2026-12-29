/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Manifold
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Openness
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalDisplacement
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Smooth conformality of chronological order isomorphisms

The chronological relation is the one defined using timelike curves.
The sign of the squared interval is reversed to match the convention in
`PseudoRiemannian.ChronologicalIso` that timelike squares are negative.
-/

@[expose] public section

open Bundle Set Filter Manifold Module
open scoped Manifold ContDiff Topology

universe u

namespace Manifold.ConeStructure

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {C : ConeStructure I M} {p : M}

omit [I.Boundaryless] in
/-- A curve with a future timelike initial derivative enters the strict future. -/
theorem eventually_chronoLT_of_chart_deriv {c : ℝ → M} {v : E} (h0 : c 0 = p)
    (hc : ContinuousAt c 0) (hd : HasDerivAt (extChartAt I p ∘ c) v 0)
    (hv : v ∈ C.timelike.cone p) : ∀ᶠ t in 𝓝[>] (0 : ℝ), C.ChronoLT p (c t) := by
  obtain ⟨U,hU,ε,hε,hu⟩ := C.exists_nhds_chronoLT hv
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds v hε),self_mem_nhdsWithin,
    (hc.eventually_mem (by rw [h0]; exact hU)).filter_mono nhdsWithin_le_nhds] with t hd ht hc
  apply hu p (mem_of_mem_nhds hU) _ hc t ht
  simpa only [Metric.mem_ball, slope_def_module, sub_zero, Function.comp_apply, h0] using hd

/-- A short straight segment in the chart reaches the chronological future. -/
theorem exists_chronoLT_mem (ht : ∃ v, v ∈ C.timelike.cone p) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, C.ChronoLT p q := by
  obtain ⟨w,hv⟩ := ht
  let v : E := w
  obtain ⟨U,hU,ε,hε,hu⟩ := C.exists_nhds_chronoLT hv
  let φ := extChartAt I p
  let l (t : ℝ) := φ p + t • v
  have hl : Tendsto l (𝓝[>] 0) (𝓝 (φ p)) := by
    have hc : Continuous l := by unfold l; fun_prop
    exact (hc.tendsto' 0 _ (by simp [l])).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (φ.symm ∘ l) (𝓝[>] 0) (𝓝 p) :=
    by simpa only [φ, extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) p).tendsto.comp hl
  obtain ⟨t,⟨ht,he⟩,hUV⟩ := ((eventually_mem_nhdsWithin.and
    (hl.eventually (extChartAt_target_mem_nhds (I := I) p))).and
    (hq.eventually (inter_mem hU hV))).exists
  refine ⟨_,hUV.2,hu p (mem_of_mem_nhds hU) _ hUV.1 t ht ?_⟩
  change dist (t⁻¹ • (φ (φ.symm (l t)) - φ p)) v < ε
  rw [φ.right_inv he, show l t = φ p + t • v from rfl, add_sub_cancel_left,
    inv_smul_smul₀ (ne_of_gt ht), dist_self]
  exact hε

/-- Strong causality gives precisely the basis needed for order reconstruction. -/
theorem IsStronglyCausalOn.diamondBasis (h : C.IsStronglyCausalOn univ)
    (ht : ∀ p, ∃ v, v ∈ C.timelike.cone p) : PseudoRiemannian.ChronologicalIso.DiamondBasis C.ChronoLT where
  nhds a p b ha hb := by
    filter_upwards [(C.isOpen_chronoFuture {a}).mem_nhds (x := p) ⟨a,rfl,ha⟩,
      (C.isOpen_chronoPast {b}).mem_nhds (x := p) ⟨b,rfl,hb⟩] with x hx hy
    exact ⟨C.mem_chronoFuture_singleton.mp hx,C.mem_chronoPast_singleton.mp hy⟩
  basis p U hU := by
    obtain ⟨V,hV,-,sub⟩ := isStronglyCausalAt_iff_causalLE.mp (h p (mem_univ _)) _ hU
    obtain ⟨w,hw⟩ := ht p
    have hv : -w ∈ C.reverse.timelike.cone p := by
      rw [C.reverse_timelike]
      change - -w ∈ C.timelike.cone p
      rwa [neg_neg]
    obtain ⟨a,ha,ha'⟩ := exists_chronoLT_mem ⟨_,hv⟩ hV
    obtain ⟨b,hb,hb'⟩ := exists_chronoLT_mem (ht p) hV
    exact ⟨a,b,C.reverse_chronoLT_iff.mp ha',hb',fun x hx hy =>
      sub _ ha _ _ hb hx.causalLE hy.causalLE⟩

end Manifold.ConeStructure

open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace PseudoRiemannian.ChronologicalIso

namespace CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

section Chronology

variable [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {o : TimeOrientation I M} {V : Set M} {p q : M}
  [ContMDiffCovariantDerivative cov 1]

omit [I.Boundaryless] in
/-- The displacement has the same square in either direction. -/
theorem IsConvexOpen.radialQuadric_swap (hV : cov.IsConvexOpen V)
    (hc : cov.IsPseudoLeviCivitaConnection) (hp : p ∈ V) (hq : q ∈ V) :
    cov.radialQuadric p (cov.normalDomain p V) q = cov.radialQuadric q (cov.normalDomain q V) p := by
  have hU := hV.isNormalDomain_normalDomain hp
  have hm := hV.mem_image_normalDomain hp hq
  have hg := hU.pseudoInner_gradient_radialQuadric hc hm
  rw [hU.gradient_radialQuadric hc hm, real_pseudoInner_smul_left, pseudoInner_smul_right] at hg
  have e := congrArg (fun z : TangentBundle I M => pseudoInner ℝ z.2 z.2) (hV.displacement_swap hp hq)
  change cov.radialQuadric q (cov.normalDomain q V) p =
    pseudoInner ℝ (-cov.radialField p (cov.normalDomain p V) q) (-cov.radialField p (cov.normalDomain p V) q) at e
  rw [e, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
  linarith

variable [IsLorentzian I M]

omit [I.Boundaryless] in
/-- If the endpoints are close enough, chronology implies timelike displacement.
Move the starting point slightly into the radial timelike future while keeping
it in the open past of the endpoint. The remaining curve stays in the normal
neighborhood by strong causality. -/
theorem IsConvexOpen.eventually_logAt_mem_timecone (hV : cov.IsConvexOpen V)
    (hc : cov.IsPseudoLeviCivitaConnection) (hp : p ∈ V) (hs : o.coneStructure.IsStronglyCausalAt p) :
    ∀ᶠ z in 𝓝 (p,p), o.coneStructure.ChronoLT z.1 z.2 →
      cov.logAt z.1 (cov.normalDomain z.1 V) z.2 ∈ o.timecone z.1 := by
  obtain ⟨U,hU,sub,stay⟩ := hs _ (hV.isOpen.mem_nhds hp)
  filter_upwards [prod_mem_nhds (interior_mem_nhds.mpr hU) hU] with ⟨x,y⟩ hxy
  intro h
  have hx : x ∈ V := sub (interior_subset hxy.1)
  have hN := hV.isNormalDomain_normalDomain hx
  obtain ⟨v,hv⟩ := o.nonempty_timecone x
  let w : E := v
  have hz : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous (fun t : ℝ => t • w) by fun_prop).tendsto' 0 _ (zero_smul ℝ w)).mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun t : ℝ => cov.expAt x (t • w)) (𝓝[>] 0) (𝓝 x) := by
    have e := (hN.mdifferentiableAt hN.zero_mem).continuousAt.tendsto.comp hz
    rw [expAt_eq_exp, exp_zero] at e
    exact e
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), cov.expAt x (t • w) ∈ U ∧
      o.coneStructure.ChronoLT (cov.expAt x (t • w)) y := by
    filter_upwards [he.eventually (mem_interior_iff_mem_nhds.mp hxy.1),
      he.eventually ((o.coneStructure.isOpen_chronoPast {y}).mem_nhds (x := x) ⟨y,rfl,h⟩)] with t ht ht'
    exact ⟨ht,o.coneStructure.mem_chronoPast_singleton.mp ht'⟩
  obtain ⟨t,⟨ht,ht'⟩,hx',γ,hγ,h0,h1⟩ := ((eventually_mem_nhdsWithin.and
    (hz.eventually (hN.isOpen.mem_nhds hN.zero_mem))).and hh).exists
  have hstart : cov.logAt x (cov.normalDomain x V) (γ 0) ∈ o.timecone x := by
    rw [h0]
    refine (congrArg (· ∈ o.timecone x) (hN.logAt_expAt (v := t • v) ht')).mpr ?_
    rw [o.timecone_eq_of_mem hv]
    exact (o.isTimelike_of_mem_timecone hv).isFutureTimelike_self.smul ht
  have hstay : MapsTo γ (Icc 0 1) (cov.expAt x '' cov.normalDomain x V) := by
    rw [hV.image_normalDomain hx]
    exact stay γ hγ.isCausalCurveOn (h0.symm ▸ hx') (h1.symm ▸ hxy.2)
  have hf := (hN.logAt_mem_timecone_of_isCausalCurveOn hc hγ.isCausalCurveOn hstay hstart).1
  exact h1 ▸ hf 1 (right_mem_Icc.mpr zero_le_one)

omit [I.Boundaryless] in
/-- Positive radial square is exactly unoriented timelike separation locally. -/
theorem IsConvexOpen.eventually_pos_radialQuadric_iff (hV : cov.IsConvexOpen V)
    (hc : cov.IsPseudoLeviCivitaConnection) (hp : p ∈ V) (hs : o.coneStructure.IsStronglyCausalAt p) :
    ∀ᶠ z in 𝓝 (p,p), 0 < cov.radialQuadric z.1 (cov.normalDomain z.1 V) z.2 ↔
      o.coneStructure.ChronoLT z.1 z.2 ∨ o.coneStructure.ChronoLT z.2 z.1 := by
  have h := hV.eventually_logAt_mem_timecone hc hp hs
  filter_upwards [prod_mem_nhds (hV.isOpen.mem_nhds hp) (hV.isOpen.mem_nhds hp),h,
    (continuous_swap.tendsto (p,p)).eventually h] with ⟨x,y⟩ hxy h₁ h₂
  constructor
  · intro ht
    have hv : IsTimelike (cov.logAt x (cov.normalDomain x V) y) := ht
    obtain ⟨a,ha⟩ := o.nonempty_timecone x
    have he := (hV.isNormalDomain_normalDomain hxy.1)
    have hy := hV.mem_image_normalDomain hxy.1 hxy.2
    rcases hv.isCausal.isFutureCausal_or_neg (coindex_eq_one x) (o.isTimelike_of_mem_timecone ha) with hf|hb
    · left
      apply he.chronoLT_of_logAt_mem_timecone hc.isPseudoMetricCompatible hy
      rw [o.timecone_eq_of_mem ha]
      exact ⟨hv,hf.2⟩
    · right
      apply o.coneStructure.reverse_chronoLT_iff.mp
      rw [← o.coneStructure_neg]
      apply he.chronoLT_of_logAt_mem_timecone hc.isPseudoMetricCompatible hy
      rw [o.mem_neg_timecone,o.timecone_eq_of_mem ha]
      exact ⟨isTimelike_neg_iff.mpr hv,hb.2⟩
  · rintro (hx|hy)
    · exact o.isTimelike_of_mem_timecone (h₁ hx)
    · rw [hV.radialQuadric_swap hc hxy.1 hxy.2]
      exact o.isTimelike_of_mem_timecone (h₂ hy)

end Chronology

variable [IsManifold I ∞ M] [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {o : TimeOrientation I M} {V : Set M} {p q : M}

/-- The quadratic form in the negative timelike convention. -/
noncomputable def negSquare (I : ModelWithCorners ℝ E H)
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] (p : M) (v : E) : ℝ :=
  -pseudoInner ℝ (show TangentSpace I p from v) (show TangentSpace I p from v)

/-- A smooth Lorentzian metric and strong causality supply all the local
interval data. The first variable is the endpoint of the radial geodesic. -/
theorem IsPseudoLeviCivitaConnection.hasIntervals [ContMDiffCovariantDerivative cov ∞]
    (hc : cov.IsPseudoLeviCivitaConnection) (hs : o.coneStructure.IsStronglyCausalOn univ) :
    HasIntervals I o.coneStructure.ChronoLT (negSquare I) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold I (∞ + 2) M := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, ← add_assoc]
    simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  have : ContMDiffCovariantDerivative cov 1 :=
    ContMDiffCovariantDerivative.of_le cov (n := ∞) (by simp) (by simp)
  intro p
  obtain ⟨V,-,hp,hV⟩ := cov.exists_isConvexOpen_subset (p := p)
    BoundarylessManifold.isInteriorPoint univ_mem
  let φ := extChartAt I p
  let a := φ p
  let F (x y : M) := cov.radialQuadric x (cov.normalDomain x V) y
  let σ (x y : E) := -F (φ.symm y) (φ.symm x)
  have ha : φ.symm a = p := extChartAt_to_inv p
  have hi : ContMDiffAt 𝓘(ℝ,E) I ∞ φ.symm a :=
    (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (extChartAt_target_mem_nhds p)
  have hφ : Tendsto φ.symm (𝓝 a) (𝓝 p) := ha ▸ hi.continuousAt.tendsto
  have hh : ∀ᶠ x in 𝓝 a, φ.symm x ∈ V := hφ.eventually (hV.isOpen.mem_nhds hp)
  have sm : ContDiffAt ℝ ∞ (Function.uncurry σ) (a,a) := by
    have hd : ContMDiffAt (I.prod I) I.tangent ∞ (cov.displacement V) (p,p) :=
      (hV.contMDiffOn_displacement (n := ⊤) (by simp)).contMDiffAt
        ((hV.isOpen.prod hV.isOpen).mem_nhds ⟨hp,hp⟩)
    have hF : ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (Function.uncurry F) (p,p) :=
      ContMDiffAt.pseudoInner_bundle (b := Prod.fst)
        (v := fun z : M × M => cov.logAt z.1 (cov.normalDomain z.1 V) z.2)
        (w := fun z : M × M => cov.logAt z.1 (cov.normalDomain z.1 V) z.2) hd hd
    have hc' : ContMDiffAt 𝓘(ℝ,E × E) (I.prod I) ∞
        (fun z : E × E => (φ.symm z.2,φ.symm z.1)) (a,a) :=
      (hi.comp (a,a) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)).prodMk
        (hi.comp (a,a) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst))
    exact (contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (g := Function.uncurry F) (a,a)
      (by change ContMDiffAt _ _ _ _ (φ.symm a,φ.symm a); rw [ha]; exact hF) hc')).neg
  refine ⟨σ, WorldFunction.of_curves sm ?_ ?_ ?_ ?_ ?_⟩
  · filter_upwards [hh] with x hx
    exact neg_eq_zero.mpr (hV.isNormalDomain_normalDomain hx).radialQuadric_self
  · filter_upwards [hh.prod_nhds hh] with z hz
    exact congrArg Neg.neg (hV.radialQuadric_swap hc hz.2 hz.1)
  · obtain ⟨v,hv⟩ := o.nonempty_timecone p
    have ht := o.isTimelike_of_mem_timecone hv
    refine ⟨v, neg_neg_of_pos ht, fun w hw he => ?_⟩
    let u : TangentSpace I p := w
    change -pseudoInner ℝ (v+u) (v+u) = -pseudoInner ℝ (v-u) (v-u) at he
    simp only [pseudoInner_add_left, pseudoInner_add_right, pseudoInner_sub_left,
      pseudoInner_sub_right, real_pseudoInner_comm v u] at he
    exact neg_pos.mpr (inner_self_neg_of_inner_eq_zero (coindex_eq_one p) ht
      (v := u) (by linarith) hw)
  · intro v
    have hN := hV.isNormalDomain_normalDomain hp
    let exp (w : E) := cov.exp ⟨p,w⟩
    let l (t : ℝ) := t • v
    have hl : HasDerivAt l v 0 := by simpa [l] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have h0 : l 0 = 0 := zero_smul ℝ v
    have e0 : exp 0 = p := cov.exp_zero p
    have he : ContMDiffAt 𝓘(ℝ,E) I ∞ exp 0 := hN.contMDiffAt (n := ⊤) hN.zero_mem
    have hx : ContDiffAt ℝ ∞ (φ ∘ exp) 0 := contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (g := φ) 0 (by rw [e0]; exact contMDiffAt_extChartAt) he)
    refine ⟨(φ ∘ exp) ∘ l, ContDiffAt.comp (g := φ ∘ exp) 0 (by rw [h0]; exact hx.of_le (by simp))
      (show ContDiffAt ℝ 2 l 0 by unfold l; fun_prop), by simp only [Function.comp_apply,h0,e0,φ], ?_, ?_⟩
    · have hd : HasFDerivAt (φ ∘ exp) (ContinuousLinearMap.id ℝ E) (l 0) :=
        h0.symm ▸ cov.hasFDerivAt_extChartAt_exp (hV.isInteriorPoint hp)
      exact hd.comp_hasDerivAt 0 hl
    · have ht : Tendsto l (𝓝[>] 0) (𝓝 0) := by
        simpa only [h0] using hl.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have et : Tendsto (exp ∘ l) (𝓝[>] 0) (𝓝 p) := by
        simpa only [e0] using he.continuousAt.tendsto.comp ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually (hN.isOpen.mem_nhds hN.zero_mem),
        et.eventually (extChartAt_source_mem_nhds (I := I) p), self_mem_nhdsWithin] with t hu ht' ht0
      change negSquare I p v = -F (φ.symm a) (φ.symm (φ (exp (l t)))) / t ^ 2
      rw [ha,φ.left_inv (show exp (l t) ∈ φ.source from ht')]
      change -pseudoInner ℝ (show TangentSpace I p from v) (show TangentSpace I p from v) =
        -cov.radialQuadric p (cov.normalDomain p V) (cov.expAt p (t • (show TangentSpace I p from v))) / t ^ 2
      rw [hN.radialQuadric_expAt (v := t • (show TangentSpace I p from v)) hu,
        real_pseudoInner_smul_left,pseudoInner_smul_right]
      have ht0' : t ≠ 0 := ne_of_gt ht0
      field_simp
  · have ht : Tendsto (fun z : E × E => (φ.symm z.2,φ.symm z.1)) (𝓝 (a,a)) (𝓝 (p,p)) :=
      (hφ.comp continuousAt_snd.tendsto).prodMk_nhds (hφ.comp continuousAt_fst.tendsto)
    filter_upwards [ht.eventually (hV.eventually_pos_radialQuadric_iff hc hp (hs p (mem_univ p)))] with z hz
    exact neg_lt_zero.trans (hz.trans or_comm)

end CovariantDerivative

namespace PseudoRiemannian.TimeOrientation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}

theorem hasIntervals (hs : o.coneStructure.IsStronglyCausalOn univ) :
    HasIntervals I o.coneStructure.ChronoLT (negSquare I) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection_infty I M
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := M) I).hasIntervals hs

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem diamondBasis (hs : o.coneStructure.IsStronglyCausalOn univ) :
    DiamondBasis o.coneStructure.ChronoLT := by
  refine hs.diamondBasis fun p => ?_
  obtain ⟨v,hv⟩ := o.nonempty_timecone p
  exact ⟨v,o.timecone_subset_timelike p hv⟩

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
  [IsContMDiffPseudoRiemannianBundle J ∞ E' (TangentSpace J : N → Type _)]
  [IsLorentzian J N] {o' : TimeOrientation J N}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsLorentzian I M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] [IsLorentzian J N] in
/-- Evaluate on a local timelike section to recover the factor smoothly. -/
theorem contMDiff_factor (o : TimeOrientation I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    {Ω : M → ℝ} (hΩ : ∀ x (v : TangentSpace I x),
      pseudoInner ℝ (mfderiv I J f x v) (mfderiv I J f x v) = Ω x * pseudoInner ℝ v v) :
    ContMDiff I 𝓘(ℝ) ∞ Ω := by
  intro p
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨U,hU,s,hs,ht⟩ := o.exists_contMDiffOn_mem_timecone ⊤ p
  let r (x : M) := mfderiv I J f x (s x)
  have h₁ : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => pseudoInner ℝ (s x) (s x)) p :=
    ContMDiffAt.pseudoInner_bundle (b := id) (v := s) (w := s) (hs.contMDiffAt hU) (hs.contMDiffAt hU)
  have hr : ContMDiffAt I J.tangent ∞ (fun x => (⟨f x, r x⟩ : TangentBundle J N)) p :=
    (hf.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp p (hs.contMDiffAt hU)
  have h₂ : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => pseudoInner ℝ (r x) (r x)) p :=
    ContMDiffAt.pseudoInner_bundle (b := f) (v := r) (w := r) hr hr
  have hne (x : M) (hx : x ∈ U) : pseudoInner ℝ (s x) (s x) ≠ 0 :=
    ne_of_gt (o.isTimelike_of_mem_timecone (ht x hx))
  refine (h₂.div₀ h₁ (hne p (mem_of_mem_nhds hU))).congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  exact ((div_eq_iff (hne x hx)).mpr (hΩ x (s x))).symm

/-- **Hawking–King–McCarthy–Malament**, strongly causal case. In equal
spacetime dimensions at least three a chronological order isomorphism is
a smooth diffeomorphism pulling the target metric back to a smooth positive
multiple of the source metric. -/
theorem hkmm (hs : o.coneStructure.IsStronglyCausalOn univ) (ht : o'.coneStructure.IsStronglyCausalOn univ)
    (hn : 3 ≤ finrank ℝ E) (he : finrank ℝ E' = finrank ℝ E) (f : M ≃ N)
    (h : ∀ x y, o.coneStructure.ChronoLT x y ↔ o'.coneStructure.ChronoLT (f x) (f y)) :
    ContMDiff I J ∞ f ∧ ContMDiff J I ∞ f.symm ∧
    ∃ Ω : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Ω ∧ (∀ x, 0 < Ω x) ∧
      ∀ x (v w : TangentSpace I x), pseudoInner ℝ (mfderiv I J f x v) (mfderiv I J f x w) =
        Ω x * pseudoInner ℝ v w := by
  obtain ⟨hf,hg,Ω,pos,eq⟩ := PseudoRiemannian.ChronologicalIso.hkmm (hasIntervals hs) (hasIntervals ht)
    (diamondBasis hs) (diamondBasis ht) hn he f h
  have sq (x : M) (v : TangentSpace I x) : pseudoInner ℝ (mfderiv I J f x v) (mfderiv I J f x v) =
      Ω x * pseudoInner ℝ v v := by
    simpa only [negSquare, mul_neg, neg_inj] using eq x v
  refine ⟨hf,hg,Ω,contMDiff_factor o hf sq,pos,fun x v w => ?_⟩
  have e := sq x (v+w)
  simp only [map_add,pseudoInner_add_left,pseudoInner_add_right,real_pseudoInner_comm v w,
    real_pseudoInner_comm (mfderiv I J f x v) (mfderiv I J f x w),sq] at e
  linarith

/-- A chronological isomorphism also preserves the chosen time orientation. -/
theorem hkmm_timecone (hs : o.coneStructure.IsStronglyCausalOn univ)
    (ht : o'.coneStructure.IsStronglyCausalOn univ)
    (hn : 3 ≤ finrank ℝ E) (he : finrank ℝ E' = finrank ℝ E) (f : M ≃ N)
    (h : ∀ x y, o.coneStructure.ChronoLT x y ↔ o'.coneStructure.ChronoLT (f x) (f y))
    (p : M) (v : TangentSpace I p) (hv : v ∈ o.timecone p) :
    mfderiv I J f p v ∈ o'.timecone (f p) := by
  obtain ⟨hf,-,Ω,-,pos,eq⟩ := hkmm hs ht hn he f h
  let w := mfderiv I J f p v
  have hw : IsTimelike w :=
    (mul_pos (pos p) (show 0 < pseudoInner ℝ v v from o.isTimelike_of_mem_timecone hv)).trans_eq
      (eq p v v).symm
  obtain ⟨a,ha⟩ := o'.nonempty_timecone (f p)
  rcases hw.isCausal.isFutureCausal_or_neg (coindex_eq_one (f p)) (o'.isTimelike_of_mem_timecone ha)
    with hpos|hneg
  · rw [o'.timecone_eq_of_mem ha]
    exact ⟨hw,hpos.2⟩
  have hback : w ∈ o'.coneStructure.reverse.timelike.cone (f p) := by
    rw [← o'.coneStructure_neg]
    apply (-o').timecone_subset_timelike
    rw [o'.mem_neg_timecone,o'.timecone_eq_of_mem ha]
    exact ⟨isTimelike_neg_iff.mpr hw,hneg.2⟩
  let φ := extChartAt I p
  let z : E := v
  let l (t : ℝ) := φ p + t • z
  let c := φ.symm ∘ l
  have hl : HasDerivAt l z 0 := by
    simpa only [l,one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add (φ p)
  have h0 : l 0 = φ p := by simp [l]
  have e0 : c 0 = p := by simp only [c,Function.comp_apply,h0,φ,extChartAt_to_inv]
  have hc : ContinuousAt c 0 :=
    ContinuousAt.comp (g := φ.symm) (by rw [h0]; exact continuousAt_extChartAt_symm p) hl.continuousAt
  have hd : HasDerivAt (φ ∘ c) z 0 := hl.congr_of_eventuallyEq (by
    filter_upwards [hl.continuousAt.eventually_mem (by rw [h0]; exact extChartAt_target_mem_nhds p)]
      with t ht using φ.right_inv ht)
  have hd' : HasDerivAt (extChartAt J (f p) ∘ (f ∘ c)) (show E' from w) 0 := by
    have e := ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [I.range_eq_univ,hasFDerivWithinAt_univ] at e
    exact HasFDerivAt.comp_hasDerivAt (l := extChartAt J (f p) ∘ f ∘ φ.symm) 0
      (by rw [h0]; exact e) hl
  have h₁ := o.coneStructure.eventually_chronoLT_of_chart_deriv e0 hc hd (o.timecone_subset_timelike _ hv)
  have h₂ := o'.coneStructure.reverse.eventually_chronoLT_of_chart_deriv (c := f ∘ c)
    (congrArg f e0) (hf.continuous.continuousAt.comp hc) hd' hback
  obtain ⟨t,h₁,h₂⟩ := (h₁.and h₂).exists
  exact (ht.isChronological _ (((h _ _).mp h₁).trans (o'.coneStructure.reverse_chronoLT_iff.mp h₂))).elim

end PseudoRiemannian.TimeOrientation
