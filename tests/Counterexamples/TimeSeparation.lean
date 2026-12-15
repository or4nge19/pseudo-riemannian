/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CauchyHyperbolic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.MaximalCausalCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeSeparationComparison
public import tests.Counterexamples.HolderBubble

/-!
# Time separation on open subspacetimes of the Minkowski plane

Deleting a point prevents attainment for a timelike pair. Removing a closed spatial
half-line instead creates a jump at an endpoint pair. Both metrics are flat on
open subsets, with the standard time orientation.
-/

@[expose] public section

noncomputable section

open Set Filter Manifold Manifold.ConeStructure PseudoRiemannian TimeOrientation
open PseudoInnerProductSpace TopologicalSpace
open scoped Manifold Topology ContDiff ENNReal

namespace Counterexample

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

namespace HolderBubble

/-- Isolates causal plainness in `timeSeparation_pos_iff`. For every Hölder exponent
strictly between zero and one there are points of positive separation which are
not chronologically related. -/
theorem exists_timeSeparation_pos_not_chronoLT {α : ℝ} (hα : 0 < α) (h₁ : α < 1) :
    letI := metric α
    letI := lorentzian α
    ∃ p q, 0 < (timeOrientation hα).timeSeparation p q ∧
      ¬ (timeOrientation hα).coneStructure.ChronoLT p q := by
  let _ := metric α
  let _ := lorentzian α
  have := continuous_metric hα
  by_contra! h
  apply not_isCausallyPlain hα h₁
  exact (timeOrientation hα).isCausallyPlain_iff_timeSeparation_pos.2
    fun p q ↦ ⟨h p q, (timeOrientation hα).timeSeparation_pos_of_chronoLT⟩

/-- Both coordinates are monotone on the square-root plane. A future ray below
a fixed point would therefore have a future endpoint. -/
theorem sqrtPlane_isGloballyHyperbolic : Cauchy.sqrtPlane.IsGloballyHyperbolic := by
  apply isGloballyHyperbolic_of_no_inextendible_pair
    Cauchy.sqrtPlane_isContinuous.isClosedConeBundle
  intro γ δ hc hi _ _
  have hsub : closure {z : P × P | Cauchy.sqrtPlane.CausalLE z.1 z.2} ⊆
      {z : P × P | z.1 ≤ z.2} := by
    refine closure_minimal ?_ (isClosed_le continuous_fst continuous_snd)
    rintro ⟨p, q⟩ hpq
    have hh : Cauchy.sqrtPlane.CausalLE p q := hpq
    rcases Cauchy.sqrtPlane.causalLE_iff.1 hh with rfl | ⟨c, h, rfl, rfl⟩
    · exact (le_rfl : p ≤ p)
    · exact ⟨Cauchy.fst_le h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        zero_le_one, Cauchy.snd_le h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        zero_le_one⟩
  by_contra! h
  have hb : ∀ t : Ici (0 : ℝ), γ t ≤ δ 0 := fun t ↦
    hsub (h t t.2 0 (mem_Iic.2 le_rfl))
  have ht : Monotone fun t : Ici (0 : ℝ) ↦ (γ t).1 :=
    fun u v huv ↦ Cauchy.fst_le hc u.2 v.2 huv
  have hx : Monotone fun t : Ici (0 : ℝ) ↦ (γ t).2 :=
    fun u v huv ↦ Cauchy.snd_le hc u.2 v.2 huv
  have h₁ := tendsto_atTop_ciSup ht ⟨(δ 0).1, by rintro _ ⟨t, rfl⟩; exact (hb t).1⟩
  have h₂ := tendsto_atTop_ciSup hx ⟨(δ 0).2, by rintro _ ⟨t, rfl⟩; exact (hb t).2⟩
  exact hi _ (mem_univ _) (h₁.prodMk_nhds h₂)

/-- Isolates causal plainness in `lowerSemicontinuous_timeSeparation` and
`continuous_timeSeparation`, even with global hyperbolicity. Moving the initial
point to positive time prevents access to a whole neighbourhood in the bubble. -/
theorem bubble_discontinuous :
    letI := metric (1 / 2)
    letI := lorentzian (1 / 2)
    let o := timeOrientation (α := 1 / 2) (by norm_num)
    o.coneStructure.IsGloballyHyperbolic ∧ ¬ o.coneStructure.IsCausallyPlain ∧
      ¬ LowerSemicontinuous (fun z : P × P ↦ o.timeSeparation z.1 z.2) ∧
      ¬ Continuous (fun z : P × P ↦ o.timeSeparation z.1 z.2) := by
  let _ := metric (1 / 2)
  let _ := lorentzian (1 / 2)
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have := continuous_metric ha
  let o := timeOrientation ha
  have he : o.coneStructure = Cauchy.sqrtPlane := coneStructure_half
  suffices hn : ¬ LowerSemicontinuous (fun z : P × P ↦ o.timeSeparation z.1 z.2) from
    ⟨he.symm ▸ sqrtPlane_isGloballyHyperbolic, not_isCausallyPlain ha h₁, hn,
      fun h ↦ hn h.lowerSemicontinuous⟩
  let B := barrier (1 / 2)
  have hb : Continuous B :=
    ((continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr h₁.le)).div_const _).sub
      continuous_snd
  have hp := o.coneStructure.mem_closure_chronoFuture_self
    (x := (0, 1)) BoundarylessManifold.isInteriorPoint
    (o.isContinuous_coneStructure.nonempty_timelike _)
  have hn : B (0, 1) < 0 := by norm_num [B, barrier, Real.zero_rpow (sub_pos.2 h₁).ne']
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 hp _
    ((isOpen_lt hb continuous_const).mem_nhds hn)
  have hneg : B q < 0 := hq
  have htim := o.coneStructure.mem_chronoFuture_singleton.1 hq'
  have hl : 0 < o.timeSeparation 0 q := (o.timeSeparation_pos_of_chronoLT htim).trans_le
    (le_add_self.trans (o.add_timeSeparation_le (causalPrec_line ha).causalLE htim.causalLE))
  intro h
  have ht : Tendsto (fun ε : ℝ ↦ ((ε, (0 : ℝ)), q)) (𝓝[>] 0) (𝓝 (0, q)) :=
    (((continuous_id.prodMk continuous_const).prodMk continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨ε, hε, hpos⟩ := ((ht.eventually (h (0, q) 0 hl)).and self_mem_nhdsWithin).exists
  obtain ⟨γ, hg, ha', hb', -⟩ := o.lt_timeSeparation_iff.1 hε
  have hc : Cauchy.sqrtPlane.IsCausalCurveOn γ (Icc 0 1) := he ▸ hg
  have hfst : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).1 := fun t htm ↦
    lt_of_lt_of_le (by rw [ha']; exact hpos)
      (Cauchy.fst_le hc (left_mem_Icc.2 zero_le_one) htm htm.1)
  have hm := barrier_mono ha h₁ hg hfst (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [Function.comp_apply, ha', hb'] at hm
  exact hneg.not_ge (le_trans (by
    simp only [barrier, sub_zero]
    exact div_nonneg (Real.rpow_nonneg (le_of_lt hpos) _) (sub_nonneg.2 h₁.le)) hm)

end HolderBubble

namespace TimeSeparation

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace
  isLorentzian_prodDiff

local notation "T" => ((1, 0) : P)

/-- Unit positive time direction. -/
theorem timelike : IsTimelike T := by
  norm_num [IsTimelike, prodDiff_pseudoInner]

/-- Signature of the plane. -/
theorem signature : PseudoInnerProductSpace.coindex P = 1 := by
  rw [coindex_prodDiff]
  simp

/-- The constant Minkowski form restricted to the open set. -/
local instance metric {U : Opens P} (x : U) : PseudoInnerProductSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ P)

/-- Restriction leaves the signature unchanged. -/
local instance lorentzian (U : Opens P) : IsLorentzian I U := ⟨fun _ ↦ signature⟩

/-- The components are constant on the open set. -/
local instance regular (U : Opens P) (n : ℕ∞ω) :
    IsContMDiffPseudoRiemannianBundle I n P (TangentSpace I : U → Type _) :=
  (Opens.isContMDiffPseudoRiemannianBundle_iff_contDiffOn
    (g := fun _ ↦ pseudoInnerSL (𝕜 := ℝ) (E := P)) (fun _ _ _ ↦ rfl)).2
    contDiffOn_const

/-- Time increases in the first coordinate. -/
def orientation (U : Opens P) : TimeOrientation I U :=
  ofField (fun _ ↦ T) (by
    refine continuous_iff_continuousAt.2 fun x ↦
      (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, ?_⟩
    exact (continuousAt_const (y := T)).congr (Eventually.of_forall fun y ↦
      (U.trivializationAt_snd x y T).symm)) (fun _ ↦ timelike)

variable {U : Opens P} {p q : U} {a b : ℝ} {γ : ℝ → U}

/-- The differential of the open inclusion preserves the future cone. -/
theorem future_val (x : U) (v : TangentSpace I x) (hv : v ∈ (orientation U).coneStructure.cone x) :
    IsFutureCausal T (mvfderiv I (Subtype.val : U → P) x v) := by
  unfold mvfderiv
  rw [Opens.mfderiv_val]
  exact mem_coneStructure_ofField_cone.1 hv

/-- No arc in the domain is longer than its chord in the full plane. -/
theorem chord (hab : a ≤ b) (h : (orientation U).coneStructure.IsCausalCurveOn γ (Icc a b)) :
    lorentzianLength I γ a b ≤
      √(((γ b).val.1 - (γ a).val.1) ^ 2 - ((γ b).val.2 - (γ a).val.2) ^ 2) := by
  have he := (orientation U).lorentzianLength_le_sqrt_inner_sub signature timelike
    contMDiff_subtype_val future_val (fun x v _ ↦ by
      unfold mvfderiv
      rw [Opens.mfderiv_val]
      exact le_rfl) hab h
  simpa only [prodDiff_pseudoInner, Real.inner_apply, Prod.fst_sub, Prod.snd_sub, sq] using he

/-- A causal chord staying in the domain is a competitor with its ambient proper time. -/
theorem line (hpq : IsFutureCausal T (q.val - p.val))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, p.val + t • (q.val - p.val) ∈ U) :
    (orientation U).coneStructure.CausalPrec p q ∧
    ENNReal.ofReal (√((q.val.1 - p.val.1) ^ 2 - (q.val.2 - p.val.2) ^ 2)) ≤
      (orientation U).timeSeparation p q := by
  let z := fun t : ℝ ↦ p.val + t • (q.val - p.val)
  let γ : ℝ → U := fun t ↦ ⟨z (projIcc 0 1 zero_le_one t),
    hm _ (projIcc 0 1 zero_le_one t).2⟩
  have he : EqOn z (Subtype.val ∘ γ) (Icc 0 1) := by
    intro t ht
    simp [γ, projIcc_of_mem _ ht]
  have h₀ : γ 0 = p := Subtype.ext ((he (left_mem_Icc.2 zero_le_one)).symm.trans (by simp [z]))
  have h₁ : γ 1 = q := Subtype.ext ((he (right_mem_Icc.2 zero_le_one)).symm.trans (by simp [z]))
  let o := ofField («I» := I) (fun _ ↦ T) (continuous_mk_const T) (fun _ ↦ timelike)
  have hc : o.coneStructure.IsCausalCurveOn (fun t ↦ (γ t : P)) (Icc 0 1) :=
    (isCausalCurveOn_lineMap signature timelike hpq).congr he
  have hγ : (orientation U).coneStructure.IsCausalCurveOn γ (Icc 0 1) :=
    IsCausalCurveOn.of_subtypeVal (γ := γ) hc
  refine ⟨⟨γ, hγ, h₀, h₁⟩, ?_⟩
  have hl := (orientation U).lorentzianLength_le_timeSeparation zero_le_one hγ
  rw [h₀, h₁] at hl
  have hv : ∀ t, (velocity I (Subtype.val ∘ γ) t).2 = (velocity I γ t).2 := by
    intro t
    exact congrArg (fun D : TangentSpace 𝓘(ℝ) t →L[ℝ] P ↦
      D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
      (mfderiv_subtypeVal_comp (I' := I) (𝕜 := ℝ) («I» := 𝓘(ℝ)) γ t)
  have hlen : lorentzianLength I (Subtype.val ∘ γ) 0 1 = lorentzianLength I γ 0 1 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact congrArg (fun w : P ↦ √(pseudoInner ℝ w w)) (hv t)
  rw [← hlen, ← lorentzianLength_congr zero_le_one he] at hl
  simpa only [z, lorentzianLength_lineMap, prodDiff_pseudoInner, Real.inner_apply,
    Prod.fst_sub, Prod.snd_sub, sq] using hl

/-- Removing the origin leaves the vertical pair at times minus one and one. -/
def punctured : Opens P := ⟨{(0 : P)}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The lower endpoint on the punctured time axis. -/
def past : punctured := ⟨(-1, 0), by simp [punctured, Prod.ext_iff]⟩

/-- The upper endpoint on the punctured time axis. -/
def future : punctured := ⟨(1, 0), by simp [punctured, Prod.ext_iff]⟩

/-- A positive spatial detour at time zero. -/
def detour {ε : ℝ} (h : 0 < ε) : punctured :=
  ⟨(0, ε), by simp [punctured, Prod.ext_iff, h.ne']⟩

/-- The two straight legs have total proper time tending to two. -/
theorem detour_bound {ε : ℝ} (h : 0 < ε) (h' : ε < 1) :
    (orientation punctured).coneStructure.CausalPrec past future ∧
    ENNReal.ofReal (√(1 - ε ^ 2) + √(1 - ε ^ 2)) ≤
      (orientation punctured).timeSeparation past future := by
  obtain ⟨h₁, hl⟩ := line (p := past) (q := detour h) (by
    norm_num [IsFutureCausal, PseudoInnerProductSpace.IsCausal, prodDiff_pseudoInner,
      Real.inner_apply, past, detour, Prod.ext_iff, abs_of_pos h]
    nlinarith) (by
    intro t _
    simp [past, detour, punctured, Prod.ext_iff, h.ne']
    grind)
  obtain ⟨h₂, hr⟩ := line (p := detour h) (q := future) (by
    norm_num [IsFutureCausal, PseudoInnerProductSpace.IsCausal, prodDiff_pseudoInner,
      Real.inner_apply, future, detour, Prod.ext_iff, abs_of_pos h]
    nlinarith) (by
    intro t _
    simp [future, detour, punctured, Prod.ext_iff]
    grind)
  have he := (add_le_add hl hr).trans
    ((orientation punctured).add_timeSeparation_le h₁.causalLE h₂.causalLE)
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ⟨h₁.trans h₂, by simpa [past, future, detour] using he⟩

/-- Every competitor passes through a point spatially displaced from the hole,
so both halves have proper time strictly below one. -/
theorem length_lt_two {δ : ℝ → punctured} (hab : a ≤ b)
    (h : (orientation punctured).coneStructure.IsCausalCurveOn δ (Icc a b))
    (ha : δ a = past) (hb : δ b = future) : lorentzianLength I δ a b < 2 := by
  have hc : ContinuousOn (fun t ↦ (δ t).val.1) (Icc a b) :=
    (continuous_fst.comp continuous_subtype_val).comp_continuousOn h.continuousOn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hc
    (by norm_num [ha, hb, past, future] : (0 : ℝ) ∈ Icc (δ a).val.1 (δ b).val.1)
  have hn : (δ t).val.2 ≠ 0 := fun hz ↦ (δ t).2 (Prod.ext he hz)
  have hs : √(1 - (δ t).val.2 ^ 2) < 1 :=
    (Real.sqrt_lt' one_pos).2 (by nlinarith [sq_pos_of_ne_zero hn])
  have hl := chord ht.1 (h.mono (Icc_subset_Icc_right ht.2) ordConnected_Icc)
  have hr := chord ht.2 (h.mono (Icc_subset_Icc_left ht.1) ordConnected_Icc)
  norm_num [ha, hb, past, future, he] at hl hr
  rw [← h.isLocallyLipschitzCurveOn.lorentzianLength_add ht.1 ht.2]
  linarith

/-- The missing straight segment still determines the exact separation. -/
theorem punctured_timeSeparation :
    (orientation punctured).timeSeparation past future = ENNReal.ofReal 2 := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨δ, h, ha, hb, rfl⟩
    exact ENNReal.ofReal_le_ofReal (length_lt_two zero_le_one h ha hb).le
  have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (√(1 - ε ^ 2) + √(1 - ε ^ 2))) := by
    exact ENNReal.continuous_ofReal.comp (by fun_prop : Continuous
      (fun ε : ℝ ↦ √(1 - ε ^ 2) + √(1 - ε ^ 2)))
  refine le_of_tendsto ((hc.tendsto' 0 _ (by norm_num)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact (detour_bound hε.1 hε.2).2

/-- Isolates global hyperbolicity in `exists_isCausalCurveOn_timeSeparation`.
The punctured Minkowski plane admits no maximizing causal arc for this timelike pair. -/
theorem not_attained :
    ¬ (orientation punctured).coneStructure.IsGloballyHyperbolic ∧
    (orientation punctured).coneStructure.ChronoLT past future ∧
    (orientation punctured).coneStructure.CausalLE past future ∧
    ¬ ∃ (δ : ℝ → punctured) (b : ℝ), 0 ≤ b ∧
      (orientation punctured).coneStructure.IsCausalCurveOn δ (Icc 0 b) ∧
      δ 0 = past ∧ δ b = future ∧ ENNReal.ofReal (lorentzianLength I δ 0 b) =
        (orientation punctured).timeSeparation past future := by
  have ht : (orientation punctured).coneStructure.ChronoLT past future :=
    ((orientation punctured).timeSeparation_pos_iff
      (orientation punctured).isCausallyPlain_coneStructure).mp
      ((ENNReal.ofReal_pos.mpr two_pos).trans_eq punctured_timeSeparation.symm)
  have h := ht.causalLE
  suffices hn : ¬ ∃ (δ : ℝ → punctured) (b : ℝ), 0 ≤ b ∧
      (orientation punctured).coneStructure.IsCausalCurveOn δ (Icc 0 b) ∧
      δ 0 = past ∧ δ b = future ∧ ENNReal.ofReal (lorentzianLength I δ 0 b) =
        (orientation punctured).timeSeparation past future from
    ⟨fun hG ↦ hn ((orientation punctured).exists_isCausalCurveOn_timeSeparation hG h), ht, h, hn⟩
  rintro ⟨δ, b, hb, hc, h₀, h₁, he⟩
  rw [punctured_timeSeparation] at he
  exact ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 (length_lt_two hb hc h₀ h₁)).ne he

/-- Remove the closed negative spatial half-line at time zero. -/
def slit : Opens P :=
  ⟨{z | z.1 = 0 ∧ z.2 ≤ 0}ᶜ, ((isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_snd continuous_const)).isOpen_compl⟩

/-- The moving initial point. At parameter zero its future cone grazes the cut. -/
def start (ε : ℝ) : slit := ⟨(-1, -1 + ε), fun h ↦ neg_ne_zero.mpr one_ne_zero h.1⟩

/-- The fixed final point. -/
def stop : slit := ⟨(2, 0), fun h ↦ two_ne_zero h.1⟩

/-- From the grazing initial point no causal arc can cross the cut. -/
theorem slit_zero : (orientation slit).timeSeparation (start 0) stop = 0 := by
  apply timeSeparation_eq_zero
  rintro ⟨δ, hc, h₀, h₁⟩
  have ht : ContinuousOn (fun t ↦ (δ t).val.1) (Icc 0 1) :=
    (continuous_fst.comp continuous_subtype_val).comp_continuousOn hc.continuousOn
  obtain ⟨t, h, he⟩ := intermediate_value_Icc zero_le_one ht
    (by norm_num [h₀, h₁, start, stop] : (0 : ℝ) ∈ Icc (δ 0).val.1 (δ 1).val.1)
  have hp : 0 < (δ t).val.2 := lt_of_not_ge fun hn ↦ (δ t).2 ⟨he, hn⟩
  have hle := hc.causalLE_of_le (left_mem_Icc.2 zero_le_one) h h.1
  rcases hle.eq_or_isFutureCausal_sub signature timelike contMDiff_subtype_val future_val with
    hd | hd
  · have := congrArg Prod.fst hd
    norm_num [h₀, he, start] at this
  · have hn := hd.1.1
    norm_num [prodDiff_pseudoInner, Real.inner_apply, h₀, start, he] at hn
    nlinarith

/-- Perturbing the first endpoint permits a null crossing followed by a segment
with at least one unit of proper time. -/
theorem slit_one {ε : ℝ} (h : 0 < ε) (h' : ε < 1) :
    1 ≤ (orientation slit).timeSeparation (start ε) stop := by
  let m : slit := ⟨(0, ε), fun hn ↦ h.not_ge hn.2⟩
  obtain ⟨h₁, -⟩ := line (p := start ε) (q := m) (by
    norm_num [IsFutureCausal, PseudoInnerProductSpace.IsCausal, prodDiff_pseudoInner,
      Real.inner_apply, start, m, Prod.ext_iff]) (by
    intro t _
    rintro ⟨ht, he⟩
    norm_num [start, m] at ht he
    nlinarith)
  obtain ⟨h₂, hl⟩ := line (p := m) (q := stop) (by
    norm_num [IsFutureCausal, PseudoInnerProductSpace.IsCausal, prodDiff_pseudoInner,
      Real.inner_apply, stop, m, Prod.ext_iff]
    nlinarith) (by
    intro t _
    rintro ⟨ht, he⟩
    norm_num [stop, m] at ht he
    grind)
  refine le_trans ?_ (hl.trans (le_add_self.trans
    ((orientation slit).add_timeSeparation_le h₁.causalLE h₂.causalLE)))
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  dsimp [m, stop]
  nlinarith

/-- Isolates global hyperbolicity in `continuous_timeSeparation` and
`upperSemicontinuous_timeSeparation`. The slit plane is causally plain. -/
theorem slit_discontinuous :
    (orientation slit).coneStructure.IsCausallyPlain ∧
    ¬ (orientation slit).coneStructure.IsGloballyHyperbolic ∧
    ¬ UpperSemicontinuous (fun z : slit × slit ↦ (orientation slit).timeSeparation z.1 z.2) ∧
    ¬ Continuous (fun z : slit × slit ↦ (orientation slit).timeSeparation z.1 z.2) := by
  have hn : ¬ UpperSemicontinuous
      (fun z : slit × slit ↦ (orientation slit).timeSeparation z.1 z.2) := by
    intro hc
    have hs : Continuous start :=
      (continuous_const.prodMk (continuous_const.add continuous_id)).subtype_mk _
    have ht : Tendsto (fun ε ↦ (start ε, stop)) (𝓝[>] 0) (𝓝 (start 0, stop)) :=
      ((hs.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    have he := ht.eventually (hc (start 0, stop) 1 (slit_zero.trans_lt zero_lt_one))
    obtain ⟨ε, hlt, hε⟩ := (he.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact hlt.not_ge (slit_one hε.1 hε.2)
  exact ⟨(orientation slit).isCausallyPlain_coneStructure,
    fun h ↦ hn ((orientation slit).upperSemicontinuous_timeSeparation h), hn,
    fun h ↦ hn h.upperSemicontinuous⟩

end TimeSeparation
end Counterexample
