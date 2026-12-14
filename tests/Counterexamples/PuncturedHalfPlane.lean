/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Map
public import tests.Counterexamples.CauchyHyperbolic

/-!
# A punctured half-plane with a Cauchy slice

Keep Minkowski's half-plane `t ≥ 0` including its spacelike boundary, and delete `(1,0)`.
A past-inextendible causal curve must tend to the puncture. Hence if it is also
future-inextendible it crosses `t = 2` exactly once. A diamond about the puncture fails
compactness. Boundary points have no chronological past.
-/

@[expose] public section

open Set Filter Topology Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold Topology

noncomputable section

namespace Counterexample.PuncturedHalfPlane

local notation "P" => ℝ × ℝ
local notation "H" => (Subtype fun x : P ↦ 0 ≤ Prod.fst x)
local notation "𝓟" => 𝓘(ℝ, P)

/-- The closed half-space in time-first coordinates, using the product norm. -/
def model : ModelWithCorners ℝ P H :=
  ModelWithCorners.ofConvexRange
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨(max 0 x.1, x.2), le_max_left (0 : ℝ) x.1⟩
      source := univ
      target := {x : P | 0 ≤ x.1}
      map_source' := fun x _ ↦ x.2
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun x _ ↦ Subtype.ext (Prod.ext (max_eq_right x.2) rfl)
      right_inv' := fun _ hx ↦ Prod.ext (max_eq_right hx) rfl }
    rfl (fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
    continuous_subtype_val
    (((continuous_const.max continuous_fst).prodMk continuous_snd).subtype_mk _)
    ⟨(1, 0), mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (by simp : (1, 0) ∈ {x : P | 0 < x.1})) fun _ h ↦ le_of_lt h)⟩

/-- The relatively open complement of the puncture in the closed half-plane. -/
def U : TopologicalSpace.Opens H :=
  ⟨{x | x.val ≠ (1, 0)}, isClosed_singleton.isOpen_compl.preimage continuous_subtype_val⟩

/-- Inclusion into the full plane. -/
def val (x : U) : P := x.val.val

/-- The chart is globally defined. -/
theorem contMDiff_val : ContMDiff model 𝓟 1 val := fun x ↦
  contMDiffAt_extChartAt (I := model) (x := x)

/-- In this chart, the differential is the identity even at the boundary. -/
theorem mfderiv_val (x : U) : mfderiv model 𝓟 val x = ContinuousLinearMap.id ℝ P :=
  mfderiv_extChartAt_self (I := model) (x := x)

/-- The restriction of Minkowski's cones. -/
def cones : ConeStructure model U where
  cone _ := minkowskiCone
  blunt _ := minkowskiCone_blunt

/-- Both bundle conditions are inverse images under the tangent map of inclusion. -/
theorem isContinuous : cones.IsContinuous := by
  have hc := contMDiff_val.continuous_tangentMap le_rfl
  have ht (w : TangentBundle model U) :
      tangentMap model 𝓟 val w = ⟨val w.1, w.2⟩ := by
    simp only [tangentMap, mfderiv_val]
    rfl
  have ho : IsOpen cones.interiorTotalSet := by
    have he : cones.interiorTotalSet = tangentMap model 𝓟 val ⁻¹' minkowski.interiorTotalSet := by
      ext w
      rw [mem_preimage, ht]
      rfl
    rw [he]
    exact minkowski_isContinuous.isOpen_interiorTotalSet.preimage hc
  refine ⟨⟨?_, ?_⟩, ho⟩
  · have he : cones.totalSet ∪ {w : TangentBundle model U | w.2 = 0} =
        tangentMap model 𝓟 val ⁻¹' (minkowski.totalSet ∪ {w : TangentBundle 𝓟 P | w.2 = 0}) := by
      ext w
      rw [mem_preimage, ht]
      rfl
    rw [IsClosedConeBundle, he]
    exact IsClosed.preimage hc minkowski_isContinuous.isClosedConeBundle
  · intro p
    rw [cones.timelike_cone_eq_interior ho]
    exact ⟨(1, 0), mem_interior_minkowskiCone (by norm_num)⟩

/-- Every causal curve projects to a Minkowski causal curve. -/
theorem causal_val {γ : ℝ → U} {s : Set ℝ} (h : cones.IsCausalCurveOn γ s) :
    minkowski.IsCausalCurveOn (val ∘ γ) s :=
  h.map contMDiff_val fun x v hv ↦ by rw [mfderiv_val]; exact hv

/-- Time increases strictly even at the boundary. -/
theorem fst_lt {γ : ℝ → U} {s : Set ℝ} (h : cones.IsCausalCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : (val (γ a)).1 < (val (γ b)).1 :=
  CauchyHyperbolic.fst_lt minkowskiCone_blunt (fun _ hv ↦ hv.1) (causal_val h) ha hb hab

/-- The only possible finite endpoint of an inextendible curve is the puncture. -/
theorem eq_hole_of_tendsto {s : Set ℝ} {γ : ℝ → U} {l : Filter s} [l.NeBot]
    (hi : ∀ p ∈ (univ : Set U), ¬ Tendsto (fun t : s ↦ γ t) l (𝓝 p)) {x : P}
    (hx : Tendsto (fun t : s ↦ val (γ t)) l (𝓝 x)) : x = (1, 0) := by
  by_contra h
  have hn : 0 ≤ x.1 := ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp hx)
    (Eventually.of_forall fun t ↦ (γ t).val.property)
  exact hi ⟨⟨x, hn⟩, h⟩ trivial (tendsto_subtype_rng.2 (tendsto_subtype_rng.2 hx))

/-- The boundary is included, so the past endpoint can only be the deleted event. -/
theorem tendsto_hole {γ : ℝ → U} {s : Set ℝ} (h : cones.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) :
    Tendsto (fun t : s ↦ val (γ t)) atBot (𝓝 (1, 0)) := by
  have := (hp.nonempty ⟨γ 0, trivial⟩).coe_sort
  have he : ¬ IsPastInextendibleOn (val ∘ γ) s := by
    intro hi
    obtain ⟨t, -, ht⟩ := CauchyHyperbolic.exists_fst_lt minkowskiCone_blunt
      (fun _ hv ↦ hv.1) (causal_val h) hi 0
    exact ht.not_ge (γ t).val.property
  unfold IsPastInextendibleOn IsPastInextendibleIn at he
  push Not at he
  obtain ⟨x, -, hx⟩ := he
  rwa [← eq_hole_of_tendsto hp hx]

/-- Every time slice is acausal. -/
theorem isAcausal_slice (c : ℝ) : cones.IsAcausal {x | (val x).1 = c} := by
  rintro p hp q hq ⟨γ, hγ, rfl, rfl⟩
  exact (fst_lt hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_lt_one).ne (hp.trans hq.symm)

/-- Every inextendible causal curve crosses each level above the puncture exactly once. -/
theorem forall_existsUnique_slice {c : ℝ} (hc : 1 < c) :
    ∀ γ : ℝ → U, ∀ s : Set ℝ, cones.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ {x | (val x).1 = c} := by
  intro γ s h hp hf
  have := (hp.nonempty ⟨γ 0, trivial⟩).coe_sort
  have hlim : Tendsto (fun t : s ↦ (val (γ t)).1) atBot (𝓝 1) :=
    continuous_fst.continuousAt.tendsto.comp (tendsto_hole h hp)
  obtain ⟨a, ha⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  have hm : StrictMono fun t : s ↦ (val (γ t)).1 := fun u v huv ↦ fst_lt h u.2 v.2 huv
  have hi : IsFutureInextendibleOn (val ∘ γ) s := by
    intro x _ hx
    have he := eq_hole_of_tendsto hf hx
    subst x
    have ht : Tendsto (fun t : s ↦ (val (γ t)).1) atTop (𝓝 1) :=
      continuous_fst.continuousAt.tendsto.comp hx
    have heq (u : s) : (val (γ u)).1 = 1 :=
      le_antisymm (ge_of_tendsto ht ((eventually_ge_atTop u).mono fun _ hv ↦ hm.monotone hv))
        (le_of_tendsto hlim ((eventually_le_atBot u).mono fun _ hv ↦ hm.monotone hv))
    exact hf (γ a) trivial (tendsto_const_nhds.congr fun u ↦
      congrArg (fun v : s ↦ γ v) (hm.injective ((heq a).trans (heq u).symm)))
  obtain ⟨b, hb, hcb⟩ := CauchyHyperbolic.exists_lt_fst minkowskiCone_blunt
    (fun _ hv ↦ hv.1) (causal_val h) hi c
  have hab : (a : ℝ) ≤ b := not_lt.1 fun hba ↦
    (fst_lt h hb a.2 hba).not_gt (lt_trans ha hcb)
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hab (continuous_fst.comp_continuousOn
    ((causal_val h).continuousOn.mono (h.ordConnected.out a.2 hb))) ⟨le_of_lt ha, hcb.le⟩
  exact (isAcausal_slice c).existsUnique h ⟨t, h.ordConnected.out a.2 hb ht, htc⟩

/-- In particular, these slices are Cauchy for timelike curves. -/
theorem isCauchyHypersurface_slice {c : ℝ} (hc : 1 < c) :
    cones.IsCauchyHypersurface {x | (val x).1 = c} :=
  fun γ s h ↦ forall_existsUnique_slice hc γ s h.isCausalCurveOn

/-- Every point of the boundary has empty chronological past. -/
theorem chronoPast_eq_empty {p : U} (hp : (val p).1 = 0) : cones.chronoPast {p} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun q hq ↦ ?_
  obtain ⟨γ, hγ, rfl, rfl⟩ := (cones.mem_chronoPast_singleton.1 hq).causalPrec
  have ht := fst_lt hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [hp] at ht
  exact ht.not_ge (γ 0).val.property

/-- A timelike chord missing the puncture lifts to a timelike segment, including when
its initial endpoint is on the boundary. -/
theorem chronoLT_of_segment {p q : U}
    (ht : |(val q).2 - (val p).2| < (val q).1 - (val p).1)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, val p + t • (val q - val p) ≠ (1, 0)) :
    cones.ChronoLT p q := by
  let f (t : ℝ) := val p + t • (val q - val p)
  let e := extChartAt model p
  let γ := e.symm ∘ f
  have hr : MapsTo f (Icc 0 1) e.target := by
    intro t ht'
    have h₀ : 0 ≤ (f t).1 := add_nonneg p.val.property
      (mul_nonneg ht'.1 ((abs_nonneg _).trans ht.le))
    have hmem (x : U) : x ∈ (extChartAt model p).source := by
      rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
      exact trivial
    exact e.map_source (hmem ⟨⟨f t, h₀⟩, hs t ht'⟩)
  have he : EqOn (val ∘ γ) f (Icc 0 1) := fun _ h ↦ e.right_inv (hr h)
  have hd : ContMDiff 𝓘(ℝ) 𝓟 1 f :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hc : ContMDiffOn 𝓘(ℝ) model 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm (I := model) p).comp hd.contMDiffOn hr
  have h := chronoLT_of_contMDiffOn (C := cones) zero_lt_one hc fun t ht' ↦ by
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht'
    have hv := velocityWithin_comp_left
      ((contMDiff_val (γ t)).mdifferentiableAt one_ne_zero)
      ((hc t ht').mdifferentiableWithinAt one_ne_zero) hu
    have hder : HasDerivAt f (val q - val p) t := by
      simpa [f] using ((hasDerivAt_id t).smul_const (val q - val p)).const_add (val p)
    rw [velocityWithin_congr_of_mem (fun _ hu ↦ he hu) ht', velocityWithin_model_space,
      hder.hasDerivWithinAt.derivWithin hu, mfderiv_val] at hv
    have hv' : val q - val p = ((velocityWithin model γ (Icc 0 1) t).2 : P) := hv
    have hm := mem_interior_minkowskiCone (v := val q - val p) ht
    rw [hv'] at hm
    exact (Set.ext_iff.1 (isContinuous.timelike_cone_eq_interior (γ t)) _).2 hm
  have h0 : γ 0 = p := Subtype.ext (Subtype.ext
    ((he (left_mem_Icc.2 zero_le_one)).trans (by simp [f, val])))
  have h1 : γ 1 = q := Subtype.ext (Subtype.ext
    ((he (right_mem_Icc.2 zero_le_one)).trans (by simp [f, val])))
  rwa [h0, h1] at h

/-- All points have a chronological future. -/
theorem chronoFuture_nonempty (p : U) : (cones.chronoFuture {p}).Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_singleton.isOpen_compl (val p)
    (p.property : val p ∈ ({(1, 0)} : Set P)ᶜ)
  let y := val p + (r / 2, (0 : ℝ))
  have hy : y ∈ Metric.ball (val p) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), norm_zero, max_eq_left (half_pos hr).le]
    exact half_lt_self hr
  let q : U := ⟨⟨y, add_nonneg p.val.property (half_pos hr).le⟩, hball hy⟩
  refine ⟨q, cones.mem_chronoFuture_singleton.2 (chronoLT_of_segment ?_ ?_)⟩
  · simp [val, q, y, hr]
  · intro t ht
    apply hball
    rw [add_comm, ← AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module]
    exact (convex_ball (val p) r) (Metric.mem_ball_self hr) hy
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)

/-- The diamond straddling the puncture contains a sequence approaching it. -/
theorem not_isGloballyHyperbolic : ¬ cones.IsGloballyHyperbolic := by
  intro h
  let p : U := ⟨⟨(0, 0), le_rfl⟩, (by norm_num : ((0, 0) : P) ≠ (1, 0))⟩
  let q : U := ⟨⟨(2, 0), by norm_num⟩, (by norm_num : ((2, 0) : P) ≠ (1, 0))⟩
  have hK := ((h.isCompact_diamond p q).image contMDiff_val.continuous).isClosed
  have hm : ∀ᶠ u in 𝓝[>] (0 : ℝ), ((1, u) : P) ∈ val '' cones.diamond p q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with u hu hu'
    have hu₀ : 0 < u := hu
    have hu₁ : u < 1 := hu'
    let z : U := ⟨⟨(1, u), zero_le_one⟩, (by simp [hu₀.ne'] : ((1, u) : P) ≠ (1, 0))⟩
    refine ⟨z, cones.mem_diamond.2 ⟨(chronoLT_of_segment ?_ ?_).causalLE,
      (chronoLT_of_segment ?_ ?_).causalLE⟩, rfl⟩
    · simpa [val, z, p, abs_of_pos hu₀]
    · intro t _ he
      simp [val, p, z] at he
      exact hu₀.ne' (by simpa [he.1] using he.2)
    · norm_num [val, q, z, abs_of_pos hu₀]
      linarith
    · intro t _ he
      norm_num [val, q, z] at he
      have ht : t = 0 := by linarith [he.1]
      exact hu₀.ne' (by simpa [ht] using he.2)
  obtain ⟨x, -, hx⟩ := hK.mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)) hm
  exact x.property hx

/-- Moving a spatial endpoint towards the other makes the chord strictly timelike
without moving its time coordinate off the boundary. -/
theorem mem_closure_of_spatial {S : Set U} {p : U} {y d : ℝ} (hd : 0 < d)
    (h : |(val p).2 - y| ≤ d) {V : Set P} (hV : V ∈ 𝓝 (val p))
    (hS : ∀ z ∈ V, z.1 = (val p).1 → |z.2 - y| < d → z ∈ val '' S) :
    p ∈ closure S := by
  have he : Topology.IsEmbedding val := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  rw [he.closure_eq_preimage_closure_image, mem_preimage]
  let f (u : ℝ) := ((val p).1, y + (1 - u) * ((val p).2 - y))
  have hf : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (val p)) := by
    have h₀ : f 0 = val p := by simp [f]
    rw [← h₀]
    exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hlim hV, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with u hu hu₀ hu₁
  refine hS _ hu rfl ?_
  dsimp [f]
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.2 (le_of_lt hu₁))]
  exact (mul_le_mul_of_nonneg_left h (sub_nonneg.2 (le_of_lt hu₁))).trans_lt
    (mul_lt_of_lt_one_left hd (sub_lt_self _ hu₀))

/-- The two endpoint approximations in a convex neighbourhood missing the puncture. -/
theorem mem_closure_of_convex {V : Set P} (ho : IsOpen V) (hc : Convex ℝ V)
    (hV : V ⊆ {(1, 0)}ᶜ) {γ : ℝ → U} (h : cones.IsCausalCurveOn γ (Icc 0 1))
    (ha : val (γ 0) ∈ V) (hb : val (γ 1) ∈ V) :
    γ 1 ∈ closure (cones.chronoFuture {γ 0}) ∧ γ 0 ∈ closure (cones.chronoPast {γ 1}) := by
  have hseg {p q : U} (hp : val p ∈ V) (hq : val q ∈ V)
      (ht : |(val q).2 - (val p).2| < (val q).1 - (val p).1) : cones.ChronoLT p q := by
    refine chronoLT_of_segment ht fun t ht ↦ hV ?_
    rw [add_comm, ← AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module]
    exact hc hp hq (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  have ht := sub_pos.2 (fst_lt h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_lt_one)
  have hn := LimitCurve.norm_sub_le_of_isCausalCurveOn minkowskiCone_blunt
    (fun _ hv ↦ hv.1) zero_le_one (causal_val h)
  have hs : |(val (γ 1)).2 - (val (γ 0)).2| ≤ (val (γ 1)).1 - (val (γ 0)).1 := by
    rw [Prod.norm_def] at hn
    exact (le_max_right _ _).trans hn
  constructor
  · refine mem_closure_of_spatial ht hs (ho.mem_nhds hb) fun z hz he hl ↦ ?_
    let q : U := ⟨⟨z, he.symm ▸ (γ 1).val.property⟩, hV hz⟩
    exact ⟨q, cones.mem_chronoFuture_singleton.2 (hseg ha hz (by
      rw [← he] at hl
      exact hl)), rfl⟩
  · rw [abs_sub_comm] at hs
    refine mem_closure_of_spatial ht hs (ho.mem_nhds ha) fun z hz he hl ↦ ?_
    let p : U := ⟨⟨z, he.symm ▸ (γ 0).val.property⟩, hV hz⟩
    exact ⟨p, cones.mem_chronoPast_singleton.2 (hseg hz hb (by
      rw [← he, abs_sub_comm] at hl
      exact hl)), rfl⟩

/-- The half-plane is causally plain even at its boundary. -/
theorem isCausallyPlain : cones.IsCausallyPlain := by
  rw [isCausallyPlain_iff_forall_nhds]
  constructor <;> intro p <;>
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_singleton.isOpen_compl (val p)
      (p.property : val p ∈ ({(1, 0)} : Set P)ᶜ) <;>
    refine ⟨val ⁻¹' Metric.ball (val p) r,
      contMDiff_val.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
      fun γ hγ he hm ↦ ?_⟩ <;>
    have h := mem_closure_of_convex Metric.isOpen_ball (convex_ball _ _) hball hγ
      (hm (left_mem_Icc.2 zero_le_one)) (hm (right_mem_Icc.2 zero_le_one))
  · rw [← he]; exact h.1
  · rw [← he]; exact h.2

/-- Isolates availability of chronological pasts in the strict causal criterion
`isGloballyHyperbolic_of_forall_existsUnique`, with futures everywhere. -/
theorem not_forall_chronoPast_nonempty : ¬ ∀ p : U, (cones.chronoPast {p}).Nonempty := fun h ↦
  not_isGloballyHyperbolic (isGloballyHyperbolic_of_forall_existsUnique
    isContinuous.isClosedConeBundle (fun p ↦ ⟨h p, chronoFuture_nonempty p⟩)
    (forall_existsUnique_slice one_lt_two))

/-- Isolates availability of chronological pasts in
`IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty`, with futures everywhere. -/
theorem not_forall_chronoPast_nonempty_of_cauchy :
    ¬ ∀ p : U, (cones.chronoPast {p}).Nonempty := fun h ↦
  not_isGloballyHyperbolic ((isCauchyHypersurface_slice one_lt_two).isGloballyHyperbolic_of_nonempty
    isContinuous.isClosedConeBundle (fun p ↦ ⟨h p, chronoFuture_nonempty p⟩) isCausallyPlain)

/-- After time reversal, chronological pasts exist everywhere. -/
theorem reverse_chronoPast_nonempty (p : U) : (cones.reverse.chronoPast {p}).Nonempty := by
  rw [reverse_chronoPast]
  exact chronoFuture_nonempty p

/-- The same slices meet every inextendible causal curve for the reversed cones. -/
theorem reverse_forall_existsUnique_slice {c : ℝ} (hc : 1 < c) :
    ∀ γ : ℝ → U, ∀ s : Set ℝ, cones.reverse.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ {x | (val x).1 = c} := by
  intro γ s h hp hf
  have h' := h.comp_neg
  rw [reverse_reverse] at h'
  obtain ⟨t, ⟨hts, ht⟩, -⟩ := forall_existsUnique_slice hc _ _ h'
    (isPastInextendibleIn_comp_neg_iff.2 hf) (isFutureInextendibleIn_comp_neg_iff.2 hp)
  exact (isAcausal_slice c).reverse.existsUnique h ⟨-t, hts, ht⟩

/-- Isolates availability of chronological futures in the strict causal criterion
`isGloballyHyperbolic_of_forall_existsUnique`, with pasts everywhere. -/
theorem not_forall_reverse_chronoFuture_nonempty_of_strict :
    ¬ ∀ p : U, (cones.reverse.chronoFuture {p}).Nonempty := fun h ↦
  not_isGloballyHyperbolic ((isGloballyHyperbolic_reverse_iff cones).1
    (isGloballyHyperbolic_of_forall_existsUnique isContinuous.isClosedConeBundle.reverse
      (fun p ↦ ⟨reverse_chronoPast_nonempty p, h p⟩)
      (reverse_forall_existsUnique_slice one_lt_two)))

/-- Isolates availability of chronological futures in
`IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty`, with pasts everywhere. -/
theorem not_forall_reverse_chronoFuture_nonempty :
    ¬ ∀ p : U, (cones.reverse.chronoFuture {p}).Nonempty := fun h ↦
  not_isGloballyHyperbolic ((isGloballyHyperbolic_reverse_iff cones).1
    ((isCauchyHypersurface_slice one_lt_two).reverse.isGloballyHyperbolic_of_nonempty
      isContinuous.isClosedConeBundle.reverse (fun p ↦ ⟨reverse_chronoPast_nonempty p, h p⟩)
      isCausallyPlain.reverse))

end Counterexample.PuncturedHalfPlane
