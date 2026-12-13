/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.Cauchy
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Inclusion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A null line outside the closure of the chronological future

For every exponent strictly between zero and one the continuous Lorentzian metric
`(dt - |t|^α dx) dx` admits a causal line through the origin along which time stands still.
On the positive time half-plane the differential of `t^(1-α)/(1-α) - x` is nonnegative on
the future cones. Its continuous extension separates that line from the chronological future.

## Main statements

* `not_isCausallyPlain` isolates local Lipschitz regularity in metric plainness.
* `not_lipschitzOnWith` detects the singularity in the spatial component at the origin.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold Topology NNReal

noncomputable section

namespace Counterexample

/-- In dimension two, one vector of each sign suffices for Lorentz signature. -/
theorem coindex_eq_one_of_two_signs {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 2)
    {u v : E} (hu : 0 < pseudoInner ℝ u u) (hv : pseudoInner ℝ v v < 0) :
    PseudoInnerProductSpace.coindex E = 1 := by
  have hp := one_le_coindex_of_pos (fun h ↦ by simp [h] at hu) hu
  have hn := one_le_index_of_neg (fun h ↦ by simp [h] at hv) hv
  have he := (coindex_add_index_eq_finrank E).trans hd
  omega

namespace HolderBubble

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

/-- The polarized form of `(dt - |t|^α dx) dx`. -/
def form (α : ℝ) (p : P) : P →L[ℝ] P →L[ℝ] ℝ :=
  let t := ContinuousLinearMap.fst ℝ ℝ ℝ
  let x := ContinuousLinearMap.snd ℝ ℝ ℝ
  (2 : ℝ)⁻¹ • (t.smulRight x + x.smulRight t) - |p.1| ^ α • x.smulRight x

/-- The two components of the form in the standard chart. -/
theorem form_apply (α : ℝ) (p a b : P) :
    form α p a b = (a.1 * b.2 + a.2 * b.1) / 2 - |p.1| ^ α * a.2 * b.2 := by
  simp [form]
  ring

/-- The mixed coefficient makes the form nondegenerate even at zero time. -/
abbrev metric (α : ℝ) (p : P) : PseudoInnerProductSpace ℝ (TangentSpace I p) :=
  ({
    pseudoInnerSL := form α p
    pseudoInner_conj_symm a b := by
      rw [conj_trivial]
      suffices form α p b a = form α p a b from this
      rw [form_apply, form_apply]
      ring
    pseudoInner_nondegenerate a ha := by
      have h : form α p a (1, 0) = 0 := ha _
      have k : form α p a (0, 1) = 0 := ha _
      rw [form_apply] at h k
      have h₂ : (a : P).2 = 0 := by linarith
      rw [h₂] at k
      have h₁ : a.1 = 0 := by linarith
      exact Prod.ext h₁ h₂ } : PseudoInnerProductSpace ℝ P)

/-- The time-orienting field has square one, and subtracting twice `∂ₜ` gives square minus one. -/
theorem lorentzian (α : ℝ) : letI := metric α; IsLorentzian I P := by
  let _ := metric α
  constructor
  intro p
  refine coindex_eq_one_of_two_signs (E := TangentSpace I p)
    (u := (1 + |p.1| ^ α, 1)) (v := (|p.1| ^ α - 1, 1)) ?_ ?_ ?_
  · exact (by simp [Module.finrank_prod] : Module.finrank ℝ (ℝ × ℝ) = 2)
  · suffices 0 < form α p (1 + |p.1| ^ α, 1) (1 + |p.1| ^ α, 1) from this
    rw [form_apply]
    linarith
  · suffices form α p (|p.1| ^ α - 1, 1) (|p.1| ^ α - 1, 1) < 0 from this
    rw [form_apply]
    linarith

variable {α : ℝ} (hα : 0 < α)

include hα in
/-- The metric extends continuously across the null line. -/
theorem continuous_metric :
    letI := metric α
    IsContMDiffPseudoRiemannianBundle I 0 P (TangentSpace I : P → Type _) := by
  let _ := metric α
  refine isContMDiffPseudoRiemannianBundle_zero_of_continuousWithinAt fun p ↦ ?_
  rw [metricInChart_eq_of_inner_eq (g := form α) (fun _ _ _ ↦ rfl)]
  suffices Continuous (form α) from this.continuousWithinAt
  have hc : Continuous fun p : P ↦ |p.1| ^ α :=
    continuous_fst.abs.rpow_const fun _ ↦ Or.inr hα.le
  have hl {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : F) :
      Continuous (fun p : P ↦ A - |p.1| ^ α • B) := continuous_const.sub (hc.smul continuous_const)
  let t := ContinuousLinearMap.fst ℝ ℝ ℝ
  let x := ContinuousLinearMap.snd ℝ ℝ ℝ
  exact hl ((2 : ℝ)⁻¹ • (t.smulRight x + x.smulRight t)) (x.smulRight x)

/-- Choose the component containing `(1 + |t|^α, 1)`. -/
def timeOrientation (hα : 0 < α) : letI := metric α; TimeOrientation I P :=
  let _ := metric α
  TimeOrientation.ofField (fun p ↦ (1 + |p.1| ^ α, 1))
    ((tangentBundleModelSpaceHomeomorph I).symm.continuous.comp
      (continuous_id.prodMk ((continuous_const.add
        (continuous_fst.abs.rpow_const fun _ ↦ Or.inr hα.le)).prodMk continuous_const)))
    fun p ↦ by
      suffices 0 < form α p (1 + |p.1| ^ α, 1) (1 + |p.1| ^ α, 1) from this
      rw [form_apply]
      linarith

local notation "C" => @TimeOrientation.coneStructure P _ _ P _ I P _ _ _
  (metric α) (timeOrientation hα) (lorentzian α)

/-- The cone is the quadrant in the two null coordinates of the velocity. -/
theorem mem_cone {p v : P} :
    v ∈ (C).cone p ↔ 0 ≤ v.2 ∧ |p.1| ^ α * v.2 ≤ v.1 ∧ v ≠ 0 := by
  let _ := metric α
  let _ := lorentzian α
  have he : v ∈ (C).cone p ↔
      (0 ≤ form α p v v ∧ v ≠ 0) ∧ 0 < form α p v (1 + |p.1| ^ α, 1) :=
    (timeOrientation hα).mem_coneStructure_cone_iff
      (t := (1 + |p.1| ^ α, 1)) (v := v) (x := p) (by
        suffices 0 < form α p (1 + |p.1| ^ α, 1) (1 + |p.1| ^ α, 1) from ⟨this, this⟩
        rw [form_apply]
        linarith)
  rw [he, form_apply, form_apply]
  constructor
  · rintro ⟨⟨hs, hn⟩, ht⟩
    have h : 0 ≤ v.2 * (v.1 - |p.1| ^ α * v.2) := by linarith
    rcases mul_nonneg_iff.mp h with h | h
    · exact ⟨h.1, sub_nonneg.mp h.2, hn⟩
    · linarith [h.1, h.2]
  · rintro ⟨hx, ht, hn⟩
    refine ⟨⟨by linarith [mul_nonneg hx (sub_nonneg.mpr ht)], hn⟩, ?_⟩
    rcases hx.eq_or_lt with hx | hx
    · have h : v.1 ≠ 0 := fun h ↦ hn (Prod.ext h hx.symm)
      rw [← hx, mul_zero] at ht
      rw [← hx]
      linarith [ht.lt_of_ne h.symm]
    · linarith

/-- At exponent one half this is precisely the cone structure of the Cauchy example. -/
theorem coneStructure_half :
    letI := metric (1 / 2)
    letI := lorentzian (1 / 2)
    (timeOrientation (α := 1 / 2) (by norm_num)).coneStructure = Cauchy.sqrtPlane := by
  ext p v
  exact (mem_cone (α := 1 / 2) (by norm_num) (p := p) (v := v)).trans
    (by rw [← Real.sqrt_eq_rpow]; exact Cauchy.mem_sqrtCone.symm)

/-- Strict increase in time on a timelike segment, including at the null line. -/
theorem strictMonoOn_fst {γ : ℝ → P} (hγ : (C).IsTimelikeCurveOn γ (Icc 0 1)) :
    StrictMonoOn (fun s ↦ (γ s).1) (Icc 0 1) := by
  have hsub : (C).timelike ≤ ConeStructure.const Cauchy.future Cauchy.future_blunt := by
    refine ConeStructure.le_def.2 fun p v hv ↦ Cauchy.fst_pos_of_mem_interior
      (t := 0) (interior_mono ?_ ((C).timelike_cone_subset_interior p hv))
    intro w hw
    obtain ⟨hx, ht, hn⟩ := (mem_cone hα).1 hw
    exact Cauchy.mem_sqrtCone.2 ⟨hx, by simpa using
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α) hx).trans ht, hn⟩
  intro a ha b hb hab
  exact LimitCurve.lt_of_isCausalCurveOn Cauchy.future_blunt (l := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun _ hv ↦ hv) hab (((hγ.mono (Icc_subset_Icc ha.1 hb.2)
      ordConnected_Icc).isCausalCurveOn_timelike).mono_cone hsub)

/-- The antiderivative of the reciprocal slope, measured relative to space. -/
def barrier (α : ℝ) (p : P) : ℝ := p.1 ^ (1 - α) / (1 - α) - p.2

/-- On the positive time half-plane the differential is nonnegative on the future cones. -/
theorem barrier_mono {γ : ℝ → P} {s : Set ℝ} (h₁ : α < 1)
    (hγ : (C).IsCausalCurveOn γ s) (hpos : ∀ t ∈ s, 0 < (γ t).1) :
    MonotoneOn (barrier α ∘ γ) s := by
  let U : TopologicalSpace.Opens P := ⟨{p | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩
  let δ : ℝ → U := fun t ↦
    if h : 0 < (γ t).1 then ⟨γ t, h⟩ else ⟨(1, 0), (zero_lt_one : (0 : ℝ) < 1)⟩
  have he : EqOn γ (fun t ↦ (δ t : P)) s := fun t ht ↦ by simp [δ, hpos t ht]
  have hc : ((C).restrict U).IsCausalCurveOn δ s :=
    IsCausalCurveOn.of_subtypeVal (hγ.congr he)
  have hd : ContMDiff I 𝓘(ℝ) 1 (barrier α ∘ (Subtype.val : U → P)) := by
    intro x
    have hx : 0 < (x : P).1 := x.2
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
      (((contDiffAt_fst.rpow_const_of_ne hx.ne').div_const _).sub contDiffAt_snd))
  have hm := hc.monotoneOn_comp hd (ContinuousLinearMap.id ℝ ℝ) (by
    intro x v hv
    have hx : 0 < (x : P).1 := x.2
    have h := ((mem_cone hα (p := x) (v := v)).1 hv).2.1
    rw [abs_of_pos hx] at h
    have hd₁ : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α) / (1 - α))
        (((x : P).1 ^ α)⁻¹) (x : P).1 := by
      refine ((Real.hasDerivAt_rpow_const (p := 1 - α) (.inl hx.ne')).div_const
        (1 - α)).congr_deriv ?_
      rw [sub_right_comm, sub_self, zero_sub, Real.rpow_neg hx.le]
      field_simp [sub_pos.mpr h₁]
    have hd₂ := (hd₁.comp_hasFDerivAt (x : P) (hasFDerivAt_fst (𝕜 := ℝ))).sub
      (hasFDerivAt_snd (𝕜 := ℝ))
    have heq : mvfderiv I (barrier α ∘ (Subtype.val : U → P)) x v =
        ((x : P).1 ^ α)⁻¹ * (v : P).1 - (v : P).2 := by
      unfold mvfderiv
      rw [mfderiv_comp_subtypeVal, mfderiv_eq_fderiv]
      exact DFunLike.congr_fun hd₂.fderiv (v : P)
    rw [ContinuousLinearMap.id_apply, heq, sub_nonneg,
      le_inv_mul_iff₀ (Real.rpow_pos_of_pos hx _)]
    exact h)
  intro a ha b hb hab
  rw [Function.comp_apply, Function.comp_apply, he ha, he hb]
  exact hm ha hb hab

/-- The chronological future of the origin lies on the nonnegative side of the barrier. -/
theorem barrier_nonneg (h₁ : α < 1) {q : P} (hq : q ∈ (C).chronoFuture {0}) :
    0 ≤ barrier α q := by
  obtain ⟨γ, hγ, h0, rfl⟩ := (C).mem_chronoFuture_singleton.1 hq
  have ht := strictMonoOn_fst hα hγ
  have hc : Continuous (barrier α) :=
    ((continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr h₁.le)).div_const _).sub
      continuous_snd
  have hlim : Tendsto (barrier α ∘ γ) (𝓝[>] 0) (𝓝 (barrier α (γ 0))) :=
    (hc.continuousAt.comp_continuousWithinAt
      (hγ.continuousOn 0 (left_mem_Icc.mpr zero_le_one))).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  rw [h0] at hlim
  have hb : barrier α 0 = 0 := by simp [barrier, Real.zero_rpow (sub_pos.mpr h₁).ne']
  rw [hb] at hlim
  refine le_of_tendsto hlim ?_
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (γ t).1 := fun t ht' ↦ by
    simpa [h0] using ht (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self ht') ht'.1
  have hm := barrier_mono hα h₁ (hγ.isCausalCurveOn.mono Ioc_subset_Icc_self
    ordConnected_Ioc) hpos
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht'
  exact hm ht' (right_mem_Ioc.mpr zero_lt_one) ht'.2

/-- The line used in the square-root example is null for every positive exponent. -/
theorem causalPrec_line : (C).CausalPrec 0 (0, 1) := by
  refine ⟨Cauchy.line, ?_, rfl, rfl⟩
  have hc := Cauchy.isCausalCurveOn_line
  refine ((C).isCausalCurveOn_iff.2 ⟨hc.ordConnected, hc.isLocallyLipschitzCurveOn, ?_⟩).mono
    (subset_univ _) ordConnected_Icc
  filter_upwards [hc.ae_velocity_mem] with t ht
  refine ⟨ht.1, (mem_cone hα).2 ?_⟩
  rw [velocity_model_space, (Cauchy.hasDerivAt_line t).deriv]
  suffices 0 ≤ (1 : ℝ) ∧ |(Cauchy.line t).1| ^ α * 1 ≤ 0 ∧ ((0, 1) : P) ≠ 0 from this
  simp [Cauchy.line, Real.zero_rpow hα.ne']

/-- Local Lipschitz regularity in
`TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz` cannot be replaced by
continuity, even on the boundaryless plane. -/
theorem not_isCausallyPlain (h₁ : α < 1) : ¬ (C).IsCausallyPlain := by
  intro hp
  have hc : Continuous (barrier α) :=
    ((continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr h₁.le)).div_const _).sub
      continuous_snd
  have h : (0, 1) ∈ {p | 0 ≤ barrier α p} :=
    closure_minimal (fun _ ↦ barrier_nonneg hα h₁) (isClosed_le continuous_const hc)
      (hp.mem_closure_chronoFuture (causalPrec_line hα))
  norm_num [barrier, Real.zero_rpow (sub_pos.mpr h₁).ne'] at h

include hα in
/-- The chart-Lipschitz hypothesis fails at the origin itself. Evaluation on the spatial
unit vector would bound `t^(α-1)` from above near zero. -/
theorem not_lipschitzOnWith (h₁ : α < 1) :
    letI := metric α
    ¬ ∃ K, ∃ U ∈ 𝓝 (extChartAt I (0 : P) 0), LipschitzOnWith K (metricInChart I (0 : P)) U := by
  let _ := metric α
  rintro ⟨K, U, hU, hK⟩
  rw [metricInChart_eq_of_inner_eq (g := form α) (fun _ _ _ ↦ rfl)] at hK
  have hlim : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0 : P)) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds
  have h0 : U ∈ 𝓝 (0 : P) := by simpa using hU
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, htU, hgt⟩ := (hpos.and
    ((hlim.eventually h0).and ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h₁)).eventually
      (eventually_gt_atTop (K : ℝ))))).exists
  have ht' : 0 < t := ht
  rw [Real.rpow_sub ht', Real.rpow_one, lt_div_iff₀ ht'] at hgt
  have h := hK.abs_apply_apply_sub_le htU (mem_of_mem_nhds h0) (0, 1) (0, 1)
  simp [form_apply, Prod.norm_def, abs_of_pos ht', Real.zero_rpow hα.ne',
    abs_of_pos (Real.rpow_pos_of_pos ht' α), max_eq_left ht'.le] at h
  exact hgt.not_ge h

end HolderBubble

end Counterexample
