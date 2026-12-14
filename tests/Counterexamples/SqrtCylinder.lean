/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CauchyHyperbolic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Map
public import tests.Counterexamples.Cauchy

/-!
# A continuous cone structure with Cauchy slices and a closed causal curve

On the cylinder `ℝ × (ℝ / ℤ)`, use the cones `x' ≥ 0`, `t' ≥ √|t| x'`, omitting zero.
All timelike curves lift through the covering projection to the corresponding plane
of `Counterexample.Cauchy`. Thus each time slice is Cauchy. The spatial line at zero
time projects to a closed causal curve.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold Topology ContDiff

noncomputable section

namespace Counterexample.SqrtCylinder

local notation "P" => ℝ × ℝ
local notation "X" => ℝ × AddCircle (1 : ℝ)
local notation "I" => 𝓘(ℝ, P)

/-- The covering projection in time-first coordinates. -/
def proj : P →+ X where
  toFun p := (p.1, p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Each spatial coordinate has a real representative. -/
theorem surjective_proj : Function.Surjective proj := by
  rintro ⟨t, x⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(t, y), rfl⟩

/-- The product projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj := by
  rintro ⟨t, x⟩
  obtain ⟨e, he, heq⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) x
  refine ⟨(OpenPartialHomeomorph.refl ℝ).prod e, ⟨trivial, he⟩, ?_⟩
  exact funext fun p ↦ Prod.ext rfl (congrFun heq p.2)

/-- Use the atlas pushed forward by the local homeomorphism. -/
local instance charts : ChartedSpace P X :=
  isLocalHomeomorph_proj.chartedSpace surjective_proj

/-- All inverse charts are the same projection. -/
theorem symm_eq_proj {e : OpenPartialHomeomorph X P} (he : e ∈ atlas P X) :
    ⇑e.symm = proj := by
  obtain ⟨y, rfl⟩ := he
  simp [chartAt_self_eq]

/-- Every change of sheet is locally a translation. -/
theorem chart_translation {e : OpenPartialHomeomorph X P} (he : e ∈ atlas P X)
    {z : P} (hz : proj z ∈ e.source) :
    ∃ a : P, (e ∘ proj) =ᶠ[𝓝 z] fun w ↦ w + a := by
  let a := e (proj z) - z
  have heq (w : P) (hw : proj w ∈ e.source) : proj (e (proj w)) = proj w := by
    rw [← congrFun (symm_eq_proj he) (e (proj w))]
    exact e.left_inv hw
  have h : ContinuousAt (fun w ↦ e (proj w) - w) z :=
    ((e.continuousAt hz).comp isLocalHomeomorph_proj.continuous.continuousAt).sub continuousAt_id
  let U := isLocalHomeomorph_proj.localInverseAt a
  have ha : a ∈ U.target := isLocalHomeomorph_proj.self_mem_localInverseAt_target
  refine ⟨a, ?_⟩
  filter_upwards [h.preimage_mem_nhds (U.open_target.mem_nhds ha),
    isLocalHomeomorph_proj.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hz)] with w hw hw'
  have he' : e (proj w) - w = a := by
    apply isLocalHomeomorph_proj.injOn_localInverseAt_target hw ha
    rw [map_sub, heq w hw', sub_self, map_sub, heq z hz, sub_self]
  exact sub_eq_iff_eq_add'.1 he'

/-- The cylinder has the smooth structure of the translation quotient. -/
local instance smooth : IsManifold I ∞ X := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' z hz ↦ ?_
  have hz' : e.symm z ∈ e'.source := hz.1.2
  rw [symm_eq_proj he] at hz'
  obtain ⟨a, ha⟩ := chart_translation he' hz'
  have hd : ContDiffAt ℝ ∞ (fun w : P ↦ w + a) z := by fun_prop
  have ht : ContDiffAt ℝ ∞ (e' ∘ e.symm) z := by
    rw [symm_eq_proj he]
    exact hd.congr_of_eventuallyEq ha
  exact ht.contDiffWithinAt

/-- In extended coordinates the inverse chart is still the projection. -/
theorem ext_symm (x : X) : ⇑(extChartAt I x).symm = proj := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  exact symm_eq_proj (chart_mem_atlas P x)

/-- Every branch of the covering has identity derivative. -/
theorem chart_deriv {x : X} {z : P} (hz : proj z ∈ (chartAt P x).source) :
    fderiv ℝ (extChartAt I x ∘ proj) z = ContinuousLinearMap.id ℝ P := by
  obtain ⟨a, ha⟩ := chart_translation (chart_mem_atlas P x) hz
  have h : HasFDerivAt (fun w : P ↦ w + a) (ContinuousLinearMap.id ℝ P) z :=
    (hasFDerivAt_id z).add_const a
  exact (h.congr_of_eventuallyEq ha).fderiv

/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff I I ∞ proj := by
  intro z
  obtain ⟨a, ha⟩ := chart_translation (chart_mem_atlas P (proj z)) (mem_chart_source P _)
  refine contMDiffAt_iff_target.2 ⟨isLocalHomeomorph_proj.continuous.continuousAt, ?_⟩
  exact (contMDiffAt_iff_contDiffAt.2 (by fun_prop :
    ContDiffAt ℝ ∞ (fun w : P ↦ w + a) z)).congr_of_eventuallyEq ha

/-- The projection sends velocities to the identical coordinate pair. -/
theorem mfderiv_proj (z : P) : mfderiv I I proj z = ContinuousLinearMap.id ℝ P := by
  have hd := (contMDiff_proj z).mdifferentiableAt (by simp)
  have he := mfderiv_comp z (mdifferentiableAt_extChartAt («I» := I)
    (mem_chart_source P (proj z))) hd
  rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv, chart_deriv (mem_chart_source P _)] at he
  exact he.symm

/-- In translation charts the coordinate velocity is globally continuous. -/
theorem continuous_velocity : Continuous (fun w : TangentBundle I X ↦ (w.2 : P)) := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  let e := trivializationAt P (TangentSpace I) v.1
  have hv : v ∈ e.source := e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  refine (continuous_snd.continuousAt.comp (e.toOpenPartialHomeomorph.continuousAt hv)).congr ?_
  filter_upwards [e.open_source.mem_nhds hv] with w hw
  have hw' : w.1 ∈ (chartAt P v.1).source := e.mem_source.1 hw
  have he : tangentCoordChange I w.1 v.1 w.1 = ContinuousLinearMap.id ℝ P := by
    rw [tangentCoordChange_def, ext_symm, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    apply chart_deriv
    rw [← ext_symm w.1, (extChartAt I w.1).left_inv (mem_extChartAt_source _)]
    exact hw'
  exact congrArg (fun L : P →L[ℝ] P ↦ L (w.2 : P)) he

/-- The spatially periodic square-root cones, with time in the first factor. -/
def sqrtCylinder : ConeStructure I X where
  cone p := Cauchy.sqrtCone p.1
  blunt _ := Cauchy.sqrtCone_blunt _

/-- Both bundle conditions pull back along the map forgetting the spatial base point. -/
theorem isContinuous : sqrtCylinder.IsContinuous := by
  let f : TangentBundle I X → TangentBundle I P := fun v ↦ ⟨(v.1.1, 0), v.2⟩
  have hc : Continuous (fun v : TangentBundle I X ↦ v.1) := FiberBundle.continuous_proj _ _
  have hf : Continuous f :=
    (tangentBundleModelSpaceHomeomorph I).symm.continuous.comp
      (((continuous_fst.comp hc).prodMk continuous_const).prodMk continuous_velocity)
  have ho : IsOpen sqrtCylinder.interiorTotalSet :=
    Cauchy.sqrtPlane_isContinuous.isOpen_interiorTotalSet.preimage hf
  refine ⟨⟨IsClosed.preimage hf Cauchy.sqrtPlane_isContinuous.isClosedConeBundle, ?_⟩, ho⟩
  intro p
  rw [sqrtCylinder.timelike_cone_eq_interior ho]
  have h := Cauchy.sqrtPlane_isContinuous.nonempty_timelike (p.1, 0)
  rw [Cauchy.sqrtPlane_isContinuous.timelike_cone_eq_interior] at h
  exact h

/-- A continuous curve on any nonempty interval lifts continuously to the plane. -/
theorem exists_lift {γ : ℝ → X} {s : Set ℝ} (hγ : ContinuousOn γ s) (hs : s.OrdConnected)
    (hne : s.Nonempty) : ∃ δ : ℝ → P, ContinuousOn δ s ∧ EqOn (proj ∘ δ) γ s := by
  classical
  have hc : Convex ℝ s := convex_iff_ordConnected.2 hs
  have := hc.contractibleSpace hne
  have := hc.locallyPathConnectedSpace
  let f : C(s, AddCircle (1 : ℝ)) := ⟨_, (continuous_snd.comp_continuousOn hγ).domRestrict⟩
  obtain ⟨a⟩ := hne.coe_sort
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (f a)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f a x hx
  let δ (t : ℝ) : P := ((γ t).1, if ht : t ∈ s then F ⟨t, ht⟩ else 0)
  refine ⟨δ, continuousOn_iff_continuous_domRestrict.2 ?_, ?_⟩
  · convert (continuous_fst.comp_continuousOn hγ).domRestrict.prodMk F.continuous using 1
    funext t
    simp [δ]
  · intro t ht
    dsimp [δ]
    rw [dite_eq_left ht]
    exact Prod.ext rfl (congrFun hF ⟨t, ht⟩)

/-- Lifting preserves piecewise smoothness and both one-sided timelike velocities. -/
theorem isTimelikeCurveOn_lift {δ : ℝ → P} {s : Set ℝ} (hδ : ContinuousOn δ s)
    (h : sqrtCylinder.IsTimelikeCurveOn (proj ∘ δ) s) :
    Cauchy.sqrtPlane.IsTimelikeCurveOn δ s := by
  refine ⟨IsPiecewiseConeCurveOn.ordConnected h, ?_, ?_⟩
  · intro a b hab
    obtain ⟨-, S, hS⟩ := IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn h a b hab
    refine ⟨hδ.mono hab, S, fun c d hac hdb hbreak t ht ↦ ?_⟩
    let x := proj (δ t)
    obtain ⟨v, hv⟩ := chart_translation (chart_mem_atlas P x) (mem_chart_source P x)
    have hchart := (contMDiffAt_extChartAt («I» := I) (x := x)).comp_contMDiffWithinAt t
      (hS c d hac hdb hbreak t ht)
    have hd : ContMDiff I I 1 (fun z : P ↦ z - v) :=
      (contDiff_id.sub contDiff_const).contMDiff
    refine ((hd _).comp_contMDiffWithinAt t hchart).congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [((hδ.mono ((Icc_subset_Icc hac hdb).trans hab)) t ht).eventually hv]
      with u hu
    exact (eq_sub_iff_add_eq.2 hu.symm)
  · intro c d hcd hsub hseg t ht
    have hproj : ContMDiff I I 1 proj := contMDiff_proj.of_le (by simp)
    have hv := IsPiecewiseConeCurveOn.velocityWithin_mem h c d hcd hsub
      (hproj.comp_contMDiffOn hseg) t ht
    rw [velocityWithin_comp_left ((hproj _).mdifferentiableAt one_ne_zero)
      ((hseg t ht).mdifferentiableWithinAt one_ne_zero) (uniqueDiffOn_Icc hcd _ ht),
      mfderiv_proj] at hv
    rw [Cauchy.sqrtPlane_isContinuous.timelike_cone_eq_interior]
    exact sqrtCylinder.timelike_cone_subset_interior _ hv

/-- Each level of the real coordinate meets every inextendible timelike curve exactly once. -/
theorem isCauchyHypersurface_slice (c : ℝ) :
    sqrtCylinder.IsCauchyHypersurface {p | p.1 = c} := by
  intro γ s h hp hf
  obtain ⟨δ, hδ, he⟩ := exists_lift h.continuousOn (IsPiecewiseConeCurveOn.ordConnected h)
    (hf.nonempty univ_nonempty)
  have hl := isTimelikeCurveOn_lift hδ (h.congr he.symm)
  have hc := isLocalHomeomorph_proj.continuous
  have hp' : IsPastInextendibleOn δ s := fun p _ hlim ↦
    hp (proj p) trivial ((hc.continuousAt.tendsto.comp hlim).congr
      (fun t ↦ he t.2))
  have hf' : IsFutureInextendibleOn δ s := fun p _ hlim ↦
    hf (proj p) trivial ((hc.continuousAt.tendsto.comp hlim).congr
      (fun t ↦ he t.2))
  obtain ⟨u, ⟨hu, huc⟩, huniq⟩ := Cauchy.isCauchyHypersurface_slice c δ s hl hp' hf'
  have ht (t : ℝ) (h : t ∈ s) : (δ t).1 = (γ t).1 := congrArg Prod.fst (he h)
  exact ⟨u, ⟨hu, (ht u hu).symm.trans huc⟩,
    fun t h ↦ huniq t ⟨h.1, (ht t h.1).trans h.2⟩⟩

/-- The spatial circle at time zero is a closed future-directed causal curve. -/
theorem not_isCausal : ¬ sqrtCylinder.IsCausal := by
  have h := Cauchy.isCausalCurveOn_line.causalPrec_of_lt (mem_univ 0) (mem_univ 1) zero_lt_one
  have hp := h.map (C' := sqrtCylinder) (contMDiff_proj.of_le (by simp)) fun x v hv ↦ by
    rw [mfderiv_proj]
    exact hv
  have he : proj (Cauchy.line 1) = proj (Cauchy.line 0) :=
    Prod.ext rfl (AddCircle.coe_period (1 : ℝ))
  rw [he] at hp
  exact fun hc ↦ hc _ hp

/-- Global hyperbolicity fails even for these continuous cones. -/
theorem not_isGloballyHyperbolic : ¬ sqrtCylinder.IsGloballyHyperbolic :=
  fun h ↦ not_isCausal h.isCausal

/-- Isolates causal plainness in `IsCauchyHypersurface.isGloballyHyperbolic` even among
continuous cone structures on boundaryless manifolds. -/
theorem not_isCausallyPlain : ¬ sqrtCylinder.IsCausallyPlain := fun hP ↦
  not_isGloballyHyperbolic
    ((isCauchyHypersurface_slice 0).isGloballyHyperbolic isContinuous.toIsProper hP)

end Counterexample.SqrtCylinder
