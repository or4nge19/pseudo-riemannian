/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.LimitCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy

/-!
# The hypotheses of the Cauchy theory are forced

Each falsifier gives a datum meeting every hypothesis of a theorem of
`PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy` but one, on which the conclusion
fails; where the remaining hypothesis is a property of the datum, the theorem is applied and the
property refuted.

**Inextendible timelike curves through every point** (`hext`). Without causal vectors there is no
inextendible timelike curve and every set is a Cauchy hypersurface: on the line, `(0, 1)` is not
closed (`IsCauchyHypersurface.isClosed`), `∅` has complement `ℝ` while its chronological past and
future are empty (`compl_eq`), and `{0}` is not the frontier of its empty chronological future
(`frontier_chronoFuture`). On the plane with Minkowski's cone over the strip `0 < t < 1` and the
empty cone off it, causal curves stay over `t ≤ 1` and have future endpoints, so every set is a
Cauchy hypersurface and satisfies the strict causal criterion, among them two chronologically
related points (`isAchronal`, `isAcausal_of_forall_existsUnique`).

**Causal plainness.** On the plane (time first) take the cones `x' ≥ 0`, `t' ≥ √|t| x'`: a
continuous cone structure (`sqrtPlane_isContinuous`), not Lipschitz at `t = 0`, where the cone is the
closed quadrant.
Timelike curves have `t' > 0`, and the time function `2 sign(t) √|t|` grows along them at least as
fast as `x`, so an inextendible timelike curve meets every time slice exactly once: every slice is a
Cauchy hypersurface. Every point has a nonempty chronological past and future, and the plane is
metrizable. The spatial line `t = 0` is an inextendible causal curve that never enters the
chronological future of the slice `t = 1` and never meets it, so crossing
(`IsCauchyHypersurface.eventually_mem_chronoFuture`) and O'Neill's Lemma 14.29
(`IsCauchyHypersurface.exists_mem_of_isCausalCurveOn`) fail: the plane is not causally plain. This
is a cone-structure form of Chruściel–Grant's bubbling metric (arXiv:1111.0400, Example 1.11).

## Main statements

* `Counterexample.Cauchy.bot_isCauchyHypersurface_Ioo`, `bot_compl_empty_ne`, `bot_frontier_ne`,
  `strip_not_isAchronal`, `strip_forall_existsUnique`, `strip_not_isAcausal`: `hext` is forced.
* `Counterexample.Cauchy.sqrtPlane_isContinuous`, `isCauchyHypersurface_slice`, `isCausalCurveOn_line`,
  `chronoPast_chronoFuture_nonempty`, `not_eventually_mem_chronoFuture`, `not_exists_mem_slice`,
  `not_isCausallyPlain`: causal plainness is forced.
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Manifold.ConeStructure
open scoped Manifold Topology NNReal

noncomputable section

namespace Counterexample.Cauchy

/-! ### Without inextendible timelike curves every set is a Cauchy hypersurface -/

/-- Without causal vectors the open interval `(0, 1)` of the line is a Cauchy hypersurface, and it
is not closed. -/
theorem bot_isCauchyHypersurface_Ioo :
    (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).IsCauchyHypersurface (Ioo 0 1) ∧ ¬ IsClosed (Ioo (0 : ℝ) 1) :=
  ⟨isCauchyHypersurface_bot _, fun h ↦ by
    have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    rw [h.closure_eq] at h0
    exact lt_irrefl _ h0.1⟩

/-- Without causal vectors the empty set is a Cauchy hypersurface whose complement is not the union
of its chronological past and future. -/
theorem bot_compl_empty_ne :
    (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).IsCauchyHypersurface ∅ ∧
      (∅ : Set ℝ)ᶜ ≠ (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).chronoPast ∅ ∪
        (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).chronoFuture ∅ :=
  ⟨isCauchyHypersurface_bot _, by simp [chronoPast_empty, chronoFuture_empty]⟩

/-- Without causal vectors the point `0` is a Cauchy hypersurface that is not the frontier of its
chronological future. -/
theorem bot_frontier_ne :
    (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).IsCauchyHypersurface {0} ∧
      frontier ((⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).chronoFuture {0}) ≠ {0} := by
  refine ⟨isCauchyHypersurface_bot _, ?_⟩
  have h : (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).chronoFuture {0} = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ ↦ not_chronoLT_bot h
  rw [h, frontier_empty]
  exact (singleton_nonempty 0).ne_empty.symm

/-! ### The `√|t|` plane -/

/-- The cone `x' ≥ 0`, `t' ≥ √|t| x'` at time `t` (time first), without `0`. At `t = 0` it is the
closed quadrant, which contains the spatial direction. -/
def sqrtCone (t : ℝ) : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 ≤ v.2 ∧ √|t| * v.2 ≤ v.1 ∧ v ≠ 0}
  smul_mem' c hc v := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa using mul_nonneg hc.le h1, ?_, smul_ne_zero hc.ne' h3⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [Real.sqrt_nonneg |t|]
  add_mem' v := by
    rintro ⟨hv1, hv2, hv3⟩ w ⟨hw1, hw2, hw3⟩
    refine ⟨by simp only [Prod.snd_add]; linarith, by
      simp only [Prod.fst_add, Prod.snd_add]; nlinarith, fun h ↦ hv3 ?_⟩
    have h1 : v.1 + w.1 = 0 := by simpa using congrArg Prod.fst h
    have h2 : v.2 + w.2 = 0 := by simpa using congrArg Prod.snd h
    have hv2' : v.2 = 0 := by linarith
    have hw2' : w.2 = 0 := by linarith
    rw [hv2', mul_zero] at hv2
    rw [hw2', mul_zero] at hw2
    exact Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simpa using hv2')

theorem mem_sqrtCone {t : ℝ} {v : ℝ × ℝ} : v ∈ sqrtCone t ↔ 0 ≤ v.2 ∧ √|t| * v.2 ≤ v.1 ∧ v ≠ 0 :=
  Iff.rfl

theorem sqrtCone_blunt (t : ℝ) : (sqrtCone t).Blunt := fun h ↦ (mem_sqrtCone.1 h).2.2 rfl

/-- The `√|t|` cone structure of the plane: a continuous cone field, not Lipschitz at `t = 0`. -/
def sqrtPlane : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone p := sqrtCone p.1
  blunt p := sqrtCone_blunt p.1

/-- The closed quadrant without `0`. -/
def quadrant : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ 0}
  smul_mem' c hc v := by
    rintro ⟨h1, h2, h3⟩
    exact ⟨by simpa using mul_nonneg hc.le h1, by simpa using mul_nonneg hc.le h2,
      smul_ne_zero hc.ne' h3⟩
  add_mem' v := by
    rintro ⟨hv1, hv2, hv3⟩ w ⟨hw1, hw2, hw3⟩
    refine ⟨by simp only [Prod.fst_add]; linarith, by simp only [Prod.snd_add]; linarith,
      fun h ↦ hv3 (Prod.ext ?_ ?_)⟩
    · have h1 : v.1 + w.1 = 0 := by simpa using congrArg Prod.fst h
      simp only [Prod.fst_zero]
      linarith
    · have h2 : v.2 + w.2 = 0 := by simpa using congrArg Prod.snd h
      simp only [Prod.snd_zero]
      linarith

theorem mem_quadrant {v : ℝ × ℝ} : v ∈ quadrant ↔ 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ 0 := Iff.rfl

theorem quadrant_blunt : quadrant.Blunt := fun h ↦ (mem_quadrant.1 h).2.2 rfl

/-- The open half-plane `t' > 0`. -/
def future : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 < v.1}
  smul_mem' c hc v hv := by
    simp only [mem_ofPred_eq, Prod.smul_fst, smul_eq_mul] at hv ⊢
    exact mul_pos hc hv
  add_mem' v hv w hw := by
    simp only [mem_ofPred_eq, Prod.fst_add] at hv hw ⊢
    exact add_pos hv hw

theorem mem_future {v : ℝ × ℝ} : v ∈ future ↔ 0 < v.1 := Iff.rfl

theorem future_blunt : future.Blunt := fun h ↦ lt_irrefl (0 : ℝ) (mem_future.1 h)

theorem sqrtPlane_le_quadrant : sqrtPlane ≤ ConeStructure.const quadrant quadrant_blunt :=
  ConeStructure.le_def.2 fun _ _ hv ↦
    ⟨(mul_nonneg (Real.sqrt_nonneg _) hv.1).trans hv.2.1, hv.1, hv.2.2⟩

/-- A vector interior to a cone of `sqrtPlane` has positive time component. -/
theorem fst_pos_of_mem_interior {t : ℝ} {v : ℝ × ℝ} (hv : v ∈ interior (sqrtCone t : Set (ℝ × ℝ))) :
    0 < v.1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
  have hw : ((v.1 - ε / 2, v.2) : ℝ × ℝ) ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_sub_cancel_left, abs_neg, sub_self, abs_zero]
    rw [abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]
    exact half_lt_self hε
  have h := hball hw
  linarith [h.2.1, mul_nonneg (Real.sqrt_nonneg |t|) h.1]

/-- The timelike cones of `sqrtPlane` lie in the open half-plane `t' > 0`. -/
theorem timelike_le_future : sqrtPlane.timelike ≤ ConeStructure.const future future_blunt :=
  ConeStructure.le_def.2 fun p _ hv ↦
    fst_pos_of_mem_interior (sqrtPlane.timelike_cone_subset_interior p hv)

/-- Time strictly increases along a timelike curve. -/
theorem fst_lt {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : sqrtPlane.IsTimelikeCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : (γ a).1 < (γ b).1 :=
  LimitCurve.lt_of_isCausalCurveOn future_blunt (l := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun _ hv ↦ hv) hab (((hγ.mono ((IsPiecewiseConeCurveOn.ordConnected hγ).out ha hb)
      ordConnected_Icc).isCausalCurveOn_timelike).mono_cone timelike_le_future)

/-- Space does not decrease along a causal curve. -/
theorem snd_le {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : sqrtPlane.IsCausalCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) : (γ a).2 ≤ (γ b).2 := by
  have h := LimitCurve.mul_norm_sub_le_of_isCausalCurveOn quadrant_blunt le_rfl
    (l := ContinuousLinearMap.snd ℝ ℝ ℝ) (fun v hv ↦ by simpa using hv.2.1) hab
    ((hγ.mono (hγ.ordConnected.out ha hb) ordConnected_Icc).mono_cone sqrtPlane_le_quadrant)
  simpa using h

theorem fst_lt_of_chronoLT {p q : ℝ × ℝ} (h : sqrtPlane.ChronoLT p q) : p.1 < q.1 := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact fst_lt hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

/-! #### The time function `2 sign(t) √|t|` -/

/-- The time function `2 sign(t) √|t|`: its derivative `1 / √|t|` bounds the slope `x' / t'` of
the cones. -/
def sqrtTime (t : ℝ) : ℝ := if 0 ≤ t then 2 * √t else -(2 * √(-t))

theorem continuous_sqrtTime : Continuous sqrtTime :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun t ht ↦ by
    simp [← ht]

theorem monotone_sqrtTime : Monotone sqrtTime := by
  intro x y hxy
  unfold sqrtTime
  split_ifs with hx hy hy
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) zero_le_two
  · exact absurd (hx.trans hxy) hy
  · linarith [Real.sqrt_nonneg (-x), Real.sqrt_nonneg y]
  · exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg hxy)) zero_le_two)

theorem hasDerivAt_sqrtTime {t : ℝ} (ht : t ≠ 0) : HasDerivAt sqrtTime (1 / √|t|) t := by
  rcases ht.lt_or_gt with ht | ht
  · have h := (((Real.hasDerivAt_sqrt (neg_ne_zero.2 ht.ne)).comp t (hasDerivAt_neg t)).const_mul
      2).neg
    have he : sqrtTime =ᶠ[𝓝 t] fun u ↦ -(2 * √(-u)) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp [sqrtTime, not_le.2 hu]
    refine (h.congr_of_eventuallyEq he).congr_deriv ?_
    rw [abs_of_neg ht]
    have : 0 < √(-t) := Real.sqrt_pos.2 (neg_pos.2 ht)
    field_simp
  · have h := (Real.hasDerivAt_sqrt ht.ne').const_mul 2
    have he : sqrtTime =ᶠ[𝓝 t] fun u ↦ 2 * √u := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      simp [sqrtTime, hu.le]
    refine (h.congr_of_eventuallyEq he).congr_deriv ?_
    rw [abs_of_pos ht]
    have : 0 < √t := Real.sqrt_pos.2 ht
    field_simp

/-- On a convex set of times bounded away from `0`, the time function is Lipschitz. -/
theorem lipschitzOnWith_sqrtTime {J : Set ℝ} (hJ : Convex ℝ J) {δ : ℝ} (hδ : 0 < δ)
    (hJδ : ∀ t ∈ J, δ ≤ |t|) : LipschitzOnWith (Real.toNNReal (1 / √δ)) sqrtTime J := by
  refine hJ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun t ↦ 1 / √|t|)
    (fun t ht ↦ (hasDerivAt_sqrtTime
      (abs_pos.1 (hδ.trans_le (hJδ t ht)))).hasDerivWithinAt) fun t ht ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity),
    abs_of_nonneg (by positivity)]
  gcongr
  exact hJδ t ht

/-- Along a causal curve on `[a, b]` with times in a convex set bounded away from `0`, the time
function grows at least as fast as space. -/
theorem sqrtTime_sub_le_of_mapsTo {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : sqrtPlane.IsCausalCurveOn γ (Icc a b)) {J : Set ℝ} (hJ : Convex ℝ J) {δ : ℝ}
    (hδ : 0 < δ) (hJδ : ∀ t ∈ J, δ ≤ |t|) (hmaps : ∀ u ∈ Icc a b, (γ u).1 ∈ J) :
    sqrtTime (γ a).1 - (γ a).2 ≤ sqrtTime (γ b).1 - (γ b).2 := by
  obtain ⟨L, hL⟩ := (isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.1
    hγ.isLocallyLipschitzCurveOn).exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab] at hL
  have hT : LipschitzOnWith _ (fun u ↦ sqrtTime (γ u).1) (uIcc a b) :=
    (lipschitzOnWith_sqrtTime hJ hδ hJδ).comp (LipschitzWith.prod_fst.comp_lipschitzOnWith hL)
      fun u hu ↦ hmaps u (by rwa [uIcc_of_le hab] at hu)
  have hac : AbsolutelyContinuousOnInterval (fun u ↦ sqrtTime (γ u).1 - (γ u).2) a b :=
    hT.absolutelyContinuousOnInterval.sub
      (LipschitzWith.prod_snd.comp_lipschitzOnWith hL).absolutelyContinuousOnInterval
  have hnonneg : 0 ≤ ∫ t in a..b, deriv (fun u ↦ sqrtTime (γ u).1 - (γ u).2) t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    filter_upwards [hγ.ae_velocity_mem, ae_restrict_mem measurableSet_Icc] with t ⟨hmd, hv⟩ htI
    have hd : HasDerivAt γ (deriv γ t) t :=
      (mdifferentiableAt_iff_differentiableAt.1 hmd).hasDerivAt
    rw [velocity_model_space] at hv
    have hv' : deriv γ t ∈ sqrtCone (γ t).1 := hv
    have hT0 : (γ t).1 ≠ 0 := abs_pos.1 (hδ.trans_le (hJδ _ (hmaps t htI)))
    have hT' := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd
    have hX' := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd
    have hΦ₀ := ((hasDerivAt_sqrtTime hT0).comp t hT').sub hX'
    have hΦ : HasDerivAt (fun u ↦ sqrtTime (γ u).1 - (γ u).2)
        (1 / √|(γ t).1| * (deriv γ t).1 - (deriv γ t).2) t := hΦ₀
    rw [Pi.zero_apply, hΦ.deriv, sub_nonneg, one_div, ← div_eq_inv_mul,
      le_div_iff₀ (Real.sqrt_pos.2 (abs_pos.2 hT0)), mul_comm]
    exact hv'.2.1
  rw [hac.integral_deriv_eq_sub] at hnonneg
  linarith

/-- Along a timelike curve the time function grows at least as fast as space, across `t = 0`
too: each side is a limit of pieces bounded away from `0`. -/
theorem sqrtTime_sub_le {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : sqrtPlane.IsTimelikeCurveOn γ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    sqrtTime (γ a).1 - (γ a).2 ≤ sqrtTime (γ b).1 - (γ b).2 := by
  have hs : s.OrdConnected := IsPiecewiseConeCurveOn.ordConnected hγ
  have hΦ : ∀ c ∈ s, ContinuousWithinAt (fun u ↦ sqrtTime (γ u).1 - (γ u).2) s c := fun c hc ↦
    ((continuous_sqrtTime.comp continuous_fst).continuousAt.comp_continuousWithinAt
      (hγ.continuousOn c hc)).sub (continuous_snd.continuousAt.comp_continuousWithinAt
      (hγ.continuousOn c hc))
  -- the side `t ≥ 0`
  have hpos : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → 0 ≤ (γ a).1 →
      sqrtTime (γ a).1 - (γ a).2 ≤ sqrtTime (γ b).1 - (γ b).2 := by
    intro a ha b hb hab h0
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    have hlim : Tendsto (fun u ↦ sqrtTime (γ u).1 - (γ u).2) (𝓝[>] a)
        (𝓝 (sqrtTime (γ a).1 - (γ a).2)) :=
      ((hΦ a ha).mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsGT hab)
        (Ioc_subset_Icc_self.trans (hs.out ha hb)))).tendsto
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hab] with a' ha'
    have ha's : a' ∈ s := hs.out ha hb (Ioc_subset_Icc_self ha')
    have hδ : 0 < (γ a').1 := h0.trans_lt (fst_lt hγ ha ha's ha'.1)
    refine sqrtTime_sub_le_of_mapsTo ha'.2 (hγ.isCausalCurveOn.mono (hs.out ha's hb)
      ordConnected_Icc) (convex_Ici (γ a').1) hδ (fun t ht ↦ ht.trans (le_abs_self t))
      fun u hu ↦ ?_
    rcases hu.1.eq_or_lt with rfl | hu'
    · exact le_rfl
    · exact (fst_lt hγ ha's (hs.out ha's hb hu) hu').le
  -- the side `t ≤ 0`
  have hneg : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → (γ b).1 ≤ 0 →
      sqrtTime (γ a).1 - (γ a).2 ≤ sqrtTime (γ b).1 - (γ b).2 := by
    intro a ha b hb hab h0
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    have hlim : Tendsto (fun u ↦ sqrtTime (γ u).1 - (γ u).2) (𝓝[<] b)
        (𝓝 (sqrtTime (γ b).1 - (γ b).2)) :=
      ((hΦ b hb).mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsLT hab)
        (Ico_subset_Icc_self.trans (hs.out ha hb)))).tendsto
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT hab] with b' hb'
    have hb's : b' ∈ s := hs.out ha hb (Ico_subset_Icc_self hb')
    have hδ : 0 < -(γ b').1 := neg_pos.2 ((fst_lt hγ hb's hb hb'.2).trans_le h0)
    refine sqrtTime_sub_le_of_mapsTo hb'.1 (hγ.isCausalCurveOn.mono (hs.out ha hb's)
      ordConnected_Icc) (convex_Iic (γ b').1) hδ (fun t ht ↦ (neg_le_neg ht).trans
      (neg_le_abs t)) fun u hu ↦ ?_
    rcases hu.2.eq_or_lt with rfl | hu'
    · exact le_rfl
    · exact (fst_lt hγ (hs.out ha hb's hu) hb's hu').le
  rcases le_total 0 (γ a).1 with h0 | h0
  · exact hpos a ha b hb hab h0
  rcases le_total (γ b).1 0 with h1 | h1
  · exact hneg a ha b hb hab h1
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc hab ((continuous_fst.comp_continuousOn
    (hγ.continuousOn.mono (hs.out ha hb)))) ⟨h0, h1⟩
  have hms : m ∈ s := hs.out ha hb hm
  exact (hneg a ha m hms hm.1 hm0.le).trans (hpos m hms b hb hm.2 hm0.ge)

/-- A future inextendible timelike curve reaches every time: otherwise its time is bounded and
increasing, its space increasing and bounded by the time function, and it has a future
endpoint. -/
theorem exists_lt_fst {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : sqrtPlane.IsTimelikeCurveOn γ s)
    (hi : IsFutureInextendibleOn γ s) (c : ℝ) : ∃ t ∈ s, c < (γ t).1 := by
  by_contra hc
  push Not at hc
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have hTm : Monotone fun u : s ↦ (γ u).1 := fun u v huv ↦
    (Subtype.coe_le_coe.2 huv).eq_or_lt.elim (fun h ↦ (congrArg (fun x : ℝ ↦ (γ x).1) h).le)
      fun h ↦ (fst_lt hγ u.2 v.2 h).le
  have hXm : Monotone fun u : s ↦ (γ u).2 := fun u v huv ↦
    snd_le hγ.isCausalCurveOn u.2 v.2 (Subtype.coe_le_coe.2 huv)
  have hT := tendsto_atTop_ciSup hTm ⟨c, by rintro _ ⟨u, rfl⟩; exact hc u u.2⟩
  have hXb : BddAbove (range fun u : s ↦ (γ u).2) := by
    refine ⟨max (γ t₀).2 ((γ t₀).2 + sqrtTime c - sqrtTime (γ t₀).1), ?_⟩
    rintro _ ⟨u, rfl⟩
    rcases le_total (u : ℝ) t₀ with h | h
    · exact le_max_of_le_left (snd_le hγ.isCausalCurveOn u.2 ht₀ h)
    · have h₁ := sqrtTime_sub_le hγ ht₀ u.2 h
      have h₂ := monotone_sqrtTime (hc u u.2)
      exact le_max_of_le_right (by linarith)
  exact hi _ (mem_univ _) ((hT.prodMk_nhds (tendsto_atTop_ciSup hXm hXb)))

/-- A past inextendible timelike curve comes from every time. -/
theorem exists_fst_lt {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : sqrtPlane.IsTimelikeCurveOn γ s)
    (hi : IsPastInextendibleOn γ s) (c : ℝ) : ∃ t ∈ s, (γ t).1 < c := by
  by_contra hc
  push Not at hc
  obtain ⟨t₀, ht₀⟩ := IsPastInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have hTm : Monotone fun u : s ↦ (γ u).1 := fun u v huv ↦
    (Subtype.coe_le_coe.2 huv).eq_or_lt.elim (fun h ↦ (congrArg (fun x : ℝ ↦ (γ x).1) h).le)
      fun h ↦ (fst_lt hγ u.2 v.2 h).le
  have hXm : Monotone fun u : s ↦ (γ u).2 := fun u v huv ↦
    snd_le hγ.isCausalCurveOn u.2 v.2 (Subtype.coe_le_coe.2 huv)
  have hT := tendsto_atBot_ciInf hTm ⟨c, by rintro _ ⟨u, rfl⟩; exact hc u u.2⟩
  have hXb : BddBelow (range fun u : s ↦ (γ u).2) := by
    refine ⟨min (γ t₀).2 ((γ t₀).2 - sqrtTime (γ t₀).1 + sqrtTime c), ?_⟩
    rintro _ ⟨u, rfl⟩
    rcases le_total t₀ (u : ℝ) with h | h
    · exact min_le_of_left_le (snd_le hγ.isCausalCurveOn ht₀ u.2 h)
    · have h₁ := sqrtTime_sub_le hγ u.2 ht₀ h
      have h₂ := monotone_sqrtTime (hc u u.2)
      exact min_le_of_right_le (by linarith)
  exact hi _ (mem_univ _) ((hT.prodMk_nhds (tendsto_atBot_ciInf hXm hXb)))

/-- The time slices are achronal. -/
theorem isAchronal_slice (c : ℝ) : sqrtPlane.IsAchronal {p | p.1 = c} :=
  fun _ hp _ hq h ↦ (fst_lt_of_chronoLT h).ne (hp.trans hq.symm)

/-- **Every time slice of the `√|t|` plane is a Cauchy hypersurface.** -/
theorem isCauchyHypersurface_slice (c : ℝ) : sqrtPlane.IsCauchyHypersurface {p | p.1 = c} := by
  refine (isAchronal_slice c).isCauchyHypersurface fun γ s hγ hp hf ↦ ?_
  obtain ⟨a, ha, hac⟩ := exists_fst_lt hγ hp c
  obtain ⟨b, hb, hcb⟩ := exists_lt_fst hγ hf c
  have hs : s.OrdConnected := IsPiecewiseConeCurveOn.ordConnected hγ
  have hab : a ≤ b := not_lt.1 fun h ↦ (fst_lt hγ hb ha h).not_gt (hac.trans hcb)
  obtain ⟨m, hm, hmc⟩ := intermediate_value_Icc hab ((continuous_fst.comp_continuousOn
    (hγ.continuousOn.mono (hs.out ha hb)))) ⟨hac.le, hcb.le⟩
  exact ⟨m, hs.out ha hb hm, hmc⟩

/-! #### The spatial line `t = 0` is causal -/

/-- The spatial line `t = 0`. -/
def line (u : ℝ) : ℝ × ℝ := (0, u)

theorem hasDerivAt_line (u : ℝ) : HasDerivAt line ((0, 1) : ℝ × ℝ) u :=
  (hasDerivAt_const u (0 : ℝ)).prodMk (hasDerivAt_id u)

/-- The spatial line `t = 0` is a causal curve: at `t = 0` the cone is the closed quadrant. -/
theorem isCausalCurveOn_line : sqrtPlane.IsCausalCurveOn line univ := by
  have hL : LipschitzWith 1 line := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [line, Prod.dist_eq]
  refine sqrtPlane.isCausalCurveOn_iff.2 ⟨ordConnected_univ,
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2 hL.locallyLipschitz.locallyLipschitzOn,
    Eventually.of_forall fun u ↦ ⟨(hasDerivAt_line u).differentiableAt.mdifferentiableAt, ?_⟩⟩
  rw [velocity_model_space, (hasDerivAt_line u).deriv]
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ sqrtCone (line u).1 := ⟨zero_le_one, by simp [line], by simp⟩
  exact h01

theorem isFutureInextendibleOn_line : IsFutureInextendibleOn line univ :=
  isFutureInextendibleIn_of_seq (u := fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ trivial)
    tendsto_natCast_atTop_atTop fun p _ h ↦
      not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop p.2 (by
        simpa [line, Function.comp_def] using (continuous_snd.tendsto p).comp h)

theorem isPastInextendibleOn_line : IsPastInextendibleOn line univ :=
  isPastInextendibleIn_of_seq (u := fun n : ℕ ↦ -(n : ℝ)) (fun _ ↦ trivial)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) fun p _ h ↦
      not_tendsto_nhds_of_tendsto_atBot (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        p.2 (by simpa [line, Function.comp_def] using (continuous_snd.tendsto p).comp h)

/-! #### Chronological pasts and futures are nonempty -/

/-- A vector with `x' > 0` and slope below the cone's at its base point is timelike. -/
theorem mem_timelike_cone {q v : ℝ × ℝ} (h1 : 0 < v.2) (h2 : √|q.1| * v.2 < v.1) :
    v ∈ sqrtPlane.timelike.cone q := by
  have hU : IsOpen {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 < w.2.2 ∧ √|w.1.1| * w.2.2 < w.2.1} :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
      (isOpen_lt (by fun_prop) (continuous_fst.comp continuous_snd))
  have h : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ interior sqrtPlane.totalSet :=
    interior_maximal (t := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹'
      {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 < w.2.2 ∧ √|w.1.1| * w.2.2 < w.2.1})
      (fun w hw ↦ by
        obtain ⟨hw1, hw2⟩ := hw
        have hw1' : 0 < w.2.2 := hw1
        exact mem_sqrtCone.2 ⟨hw1.le, hw2.le, ne_of_apply_ne (fun x : ℝ × ℝ ↦ x.2) hw1'.ne'⟩)
      (hU.preimage (tangentBundleModelSpaceHomeomorph _).continuous) (by exact ⟨h1, h2⟩)
  exact h

/-- A steep enough segment is timelike. -/
theorem chronoLT_add {a : ℝ × ℝ} {K : ℝ} (hK : √(|a.1| + K) < K) :
    sqrtPlane.ChronoLT a (a + (K, 1)) := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans hK.le
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1 fun t : ℝ ↦ a + t • (((K, 1) : ℝ × ℝ)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have h := chronoLT_of_contMDiffOn (C := sqrtPlane) zero_lt_one hs.contMDiffOn fun t ht ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ a + t • (((K, 1) : ℝ × ℝ))) ((K, 1) : ℝ × ℝ) t := by
      simpa using ((hasDerivAt_id t).smul_const (((K, 1) : ℝ × ℝ))).const_add a
    rw [velocityWithin_model_space, hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)]
    have habs : |(a + t • (((K, 1) : ℝ × ℝ))).1| ≤ |a.1| + K := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hK0]
      exact mul_le_of_le_one_left hK0 ht.2
    have hmem : ((K, 1) : ℝ × ℝ) ∈ sqrtPlane.timelike.cone (a + t • (((K, 1) : ℝ × ℝ))) :=
      mem_timelike_cone one_pos (by rw [mul_one]; exact (Real.sqrt_le_sqrt habs).trans_lt hK)
    exact hmem
  simpa using h

/-- Every point of the `√|t|` plane has a nonempty chronological past and future. -/
theorem chronoPast_chronoFuture_nonempty (p : ℝ × ℝ) :
    (sqrtPlane.chronoPast {p}).Nonempty ∧ (sqrtPlane.chronoFuture {p}).Nonempty := by
  refine ⟨⟨p - ((|p.1| + 3 : ℝ), (1 : ℝ)), sqrtPlane.mem_chronoPast_singleton.2 ?_⟩,
    ⟨p + ((|p.1| + 2 : ℝ), (1 : ℝ)), sqrtPlane.mem_chronoFuture_singleton.2 (chronoLT_add ?_)⟩⟩
  · have h := chronoLT_add (a := p - ((|p.1| + 3 : ℝ), (1 : ℝ))) (K := |p.1| + 3) ?_
    · simpa using h
    have habs : |(p - ((|p.1| + 3 : ℝ), (1 : ℝ))).1| ≤ 2 * |p.1| + 3 := by
      simp only [Prod.fst_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |p.1| + 3)]
      linarith
    refine (Real.sqrt_le_sqrt (add_le_add habs le_rfl)).trans_lt ?_
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [abs_nonneg p.1]
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith [abs_nonneg p.1]

/-! #### The `√|t|` plane is a continuous cone structure -/

/-- The interior of a cone of `sqrtPlane` is cut out by the strict inequalities. -/
theorem mem_interior_sqrtCone {t : ℝ} {v : ℝ × ℝ} :
    v ∈ interior (sqrtCone t : Set (ℝ × ℝ)) ↔ 0 < v.2 ∧ √|t| * v.2 < v.1 := by
  constructor
  · intro hv
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
    have hd : ∀ w : ℝ × ℝ, |w.1 - v.1| ≤ ε / 2 → |w.2 - v.2| ≤ ε / 2 → w ∈ sqrtCone t :=
      fun w h1 h2 ↦ hball (by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (h1.trans_lt (half_lt_self hε)) (h2.trans_lt (half_lt_self hε)))
    have hc1 := mem_sqrtCone.1 (hd (v.1, v.2 - ε / 2) (by simp [(half_pos hε).le])
      (by simp [abs_of_pos (half_pos hε)]))
    have hc2 := mem_sqrtCone.1 (hd (v.1 - ε / 2, v.2) (by simp [abs_of_pos (half_pos hε)])
      (by simp [(half_pos hε).le]))
    exact ⟨by linarith [hc1.1], by linarith [hc2.2.1]⟩
  · rintro ⟨h1, h2⟩
    have hU : IsOpen {w : ℝ × ℝ | 0 < w.2 ∧ √|t| * w.2 < w.1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (by fun_prop) continuous_fst)
    exact interior_maximal (t := {w : ℝ × ℝ | 0 < w.2 ∧ √|t| * w.2 < w.1})
      (fun w hw ↦ mem_sqrtCone.2 ⟨hw.1.le, hw.2.le, ne_of_apply_ne Prod.snd hw.1.ne'⟩) hU
      ⟨h1, h2⟩

/-- **The `√|t|` plane is a continuous cone structure** (Minguzzi's `C⁰`): its cone bundle with the
zero section is closed, its open cones form an open set, and every point has a timelike vector.
-/
theorem sqrtPlane_isContinuous : sqrtPlane.IsContinuous where
  isClosedConeBundle := by
    have h : sqrtPlane.totalSet ∪ {v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | v.2 = 0} =
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹'
          {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ w.2.2 ∧ √|w.1.1| * w.2.2 ≤ w.2.1} := by
      ext ⟨x, w⟩
      have e : (⟨x, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ tangentBundleModelSpaceHomeomorph
          𝓘(ℝ, ℝ × ℝ) ⁻¹' {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ w.2.2 ∧ √|w.1.1| * w.2.2 ≤ w.2.1} ↔
          0 ≤ (w : ℝ × ℝ).2 ∧ √|x.1| * (w : ℝ × ℝ).2 ≤ (w : ℝ × ℝ).1 := Iff.rfl
      rw [e]
      constructor
      · rintro (hw | hw)
        · exact ⟨(mem_sqrtCone.1 hw).1, (mem_sqrtCone.1 hw).2.1⟩
        · have hw' : (w : ℝ × ℝ) = 0 := hw
          have h1 : (w : ℝ × ℝ).1 = 0 := (congrArg Prod.fst hw').trans Prod.fst_zero
          have h2 : (w : ℝ × ℝ).2 = 0 := (congrArg Prod.snd hw').trans Prod.snd_zero
          exact ⟨h2.ge, by rw [h1, h2, mul_zero]⟩
      · intro hw
        by_cases h0 : (w : ℝ × ℝ) = 0
        · exact Or.inr h0
        · exact Or.inl (mem_sqrtCone.2 ⟨hw.1, hw.2, h0⟩)
    rw [IsClosedConeBundle, h]
    exact ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      (isClosed_le (by fun_prop) (continuous_fst.comp continuous_snd))).preimage
      (tangentBundleModelSpaceHomeomorph _).continuous
  nonempty_timelike p := ⟨((√|p.1| + 1 : ℝ), (1 : ℝ)), mem_timelike_cone one_pos (by linarith)⟩
  isOpen_interiorTotalSet := by
    have h : sqrtPlane.interiorTotalSet = tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹'
        {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 < w.2.2 ∧ √|w.1.1| * w.2.2 < w.2.1} := by
      ext ⟨x, w⟩
      have e : (⟨x, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ tangentBundleModelSpaceHomeomorph
          𝓘(ℝ, ℝ × ℝ) ⁻¹' {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 < w.2.2 ∧ √|w.1.1| * w.2.2 < w.2.1} ↔
          0 < (w : ℝ × ℝ).2 ∧ √|x.1| * (w : ℝ × ℝ).2 < (w : ℝ × ℝ).1 := Iff.rfl
      rw [e]
      exact mem_interior_sqrtCone
    have hU : IsOpen {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 < w.2.2 ∧ √|w.1.1| * w.2.2 < w.2.1} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (by fun_prop) (continuous_fst.comp continuous_snd))
    rw [h]
    exact hU.preimage (tangentBundleModelSpaceHomeomorph _).continuous

/-! #### The falsifiers -/

/-- The line `t = 0` never enters the chronological future of the Cauchy hypersurface `t = 1`. -/
theorem not_eventually_mem_chronoFuture :
    ¬ ∀ᶠ t : (univ : Set ℝ) in atTop, line t ∈ sqrtPlane.chronoFuture {p | p.1 = 1} := fun h ↦ by
  obtain ⟨t, q, hq, hqt⟩ := h.exists
  have h1 : q.1 < (line t).1 := fst_lt_of_chronoLT hqt
  have hq' : q.1 = 1 := hq
  rw [hq'] at h1
  simp only [line] at h1
  linarith

/-- **Causal plainness is forced in the crossing theorem**
(`ConeStructure.IsCauchyHypersurface.eventually_mem_chronoFuture`): on the `√|t|` plane every
other hypothesis holds and the conclusion fails, so the `√|t|` plane is not causally plain. -/
theorem not_isCausallyPlain : ¬ sqrtPlane.IsCausallyPlain := fun hP ↦
  not_eventually_mem_chronoFuture ((isCauchyHypersurface_slice 1).eventually_mem_chronoFuture
    (fun p ↦ (chronoPast_chronoFuture_nonempty p).1) hP isCausalCurveOn_line
    isFutureInextendibleOn_line)

/-- **Causal plainness is forced in O'Neill's Lemma 14.29**
(`ConeStructure.IsCauchyHypersurface.exists_mem_of_isCausalCurveOn`): the inextendible causal line
`t = 0` misses the Cauchy hypersurface `t = 1`. -/
theorem not_exists_mem_slice : ¬ ∃ t ∈ (univ : Set ℝ), line t ∈ {p : ℝ × ℝ | p.1 = 1} := by
  simp [line]

example : ¬ sqrtPlane.IsCausallyPlain := fun hP ↦
  not_exists_mem_slice ((isCauchyHypersurface_slice 1).exists_mem_of_isCausalCurveOn
    chronoPast_chronoFuture_nonempty hP isCausalCurveOn_line isPastInextendibleOn_line
    isFutureInextendibleOn_line)

/-! ### A strip whose timelike curves all have endpoints -/

/-- Minkowski's cone on the strip `0 < t < 1` of the plane, the empty cone off it. -/
def stripCones (p : ℝ × ℝ) : ConvexCone ℝ (ℝ × ℝ) :=
  if p.1 ∈ Ioo (0 : ℝ) 1 then CausalEngineTest.minkowskiCone else ⊥

theorem stripCones_blunt (p : ℝ × ℝ) : (stripCones p).Blunt := by
  unfold stripCones
  split_ifs
  · exact CausalEngineTest.minkowskiCone_blunt
  · exact ConvexCone.notMem_bot

/-- The cone structure of Minkowski's cone on the strip `0 < t < 1`. -/
def strip : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone := stripCones
  blunt := stripCones_blunt

theorem strip_cone_of_mem {p : ℝ × ℝ} (h : p.1 ∈ Ioo (0 : ℝ) 1) :
    strip.cone p = CausalEngineTest.minkowskiCone :=
  ite_eq_left h

theorem strip_cone_of_notMem {p : ℝ × ℝ} (h : p.1 ∉ Ioo (0 : ℝ) 1) : strip.cone p = ⊥ :=
  ite_eq_right h

theorem strip_le_minkowski : strip ≤ CausalEngineTest.minkowski :=
  ConeStructure.le_def.2 fun p ↦ by
    by_cases h : p.1 ∈ Ioo (0 : ℝ) 1
    · rw [strip_cone_of_mem h]
      exact le_rfl
    · rw [strip_cone_of_notMem h]
      exact bot_le

/-- Before its last parameter a causal curve of `strip` lies over `t ≤ 1`: over `t > 1` the cones
are empty. -/
theorem fst_le_one {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : strip.IsCausalCurveOn γ s) {u v : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) : (γ u).1 ≤ 1 := by
  by_contra h
  push Not at h
  have hsub : Icc u v ⊆ s := hγ.ordConnected.out hu hv
  have hev : ∀ᶠ w in 𝓝[≥] u, 1 < (γ w).1 := by
    have h1 : ∀ᶠ w in 𝓝[Icc u v] u, 1 < (γ w).1 :=
      (continuous_fst.continuousAt.comp_continuousWithinAt
        ((hγ.continuousOn u hu).mono hsub)).eventually (lt_mem_nhds h)
    rwa [nhdsWithin_Icc_eq_nhdsGE huv] at h1
  obtain ⟨w, hw, hsubw⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have huw : u < w := hw
  have huw' : u < min v ((u + w) / 2) := lt_min huv (by linarith)
  have hw'w : min v ((u + w) / 2) < w := (min_le_right _ _).trans_lt (by linarith)
  have hc : strip.IsCausalCurveOn γ (Icc u (min v ((u + w) / 2))) :=
    hγ.mono ((Icc_subset_Icc_right (min_le_left _ _)).trans hsub) ordConnected_Icc
  have hne : (ae (volume.restrict (Icc u (min v ((u + w) / 2))))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Icc]
    simpa using huw'
  obtain ⟨t, ⟨-, hvel⟩, ht⟩ := (hc.ae_velocity_mem.and (ae_restrict_mem measurableSet_Icc)).exists
  have h1t : 1 < (γ t).1 := hsubw ⟨ht.1, ht.2.trans_lt hw'w⟩
  have hcone := strip_cone_of_notMem (p := γ t) fun h' ↦ h1t.not_gt h'.2
  rw [hcone] at hvel
  exact ConvexCone.notMem_bot hvel

/-- **No causal curve of `strip` is future inextendible**: it stays over `t ≤ 1`, time increases
and bounds its space, and it converges. -/
theorem not_isFutureInextendibleOn_strip {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : strip.IsCausalCurveOn γ s) : ¬ IsFutureInextendibleOn γ s := fun hi ↦ by
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have hs : s.OrdConnected := hγ.ordConnected
  have hchord : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → |(γ v).2 - (γ u).2| ≤ (γ v).1 - (γ u).1 :=
    fun u hu v hv huv ↦ by
      have h := LimitCurve.norm_sub_le_of_isCausalCurveOn CausalEngineTest.minkowskiCone_blunt
        (fun w hw ↦ hw.1) huv ((hγ.mono (hs.out hu hv) ordConnected_Icc).mono_cone
          strip_le_minkowski)
      exact (le_trans (by simp [Prod.norm_def]) h)
  have hle1 : ∀ u ∈ s, (γ u).1 ≤ 1 := fun u hu ↦ by
    obtain ⟨v, hv, huv⟩ := IsFutureInextendibleIn.exists_gt hi hu trivial
    exact fst_le_one hγ hu hv huv
  have hTm : Monotone fun u : s ↦ (γ u).1 := fun u v huv ↦
    sub_nonneg.1 ((abs_nonneg _).trans (hchord u u.2 v v.2 huv))
  have hPm : Monotone fun u : s ↦ (γ u).1 + (γ u).2 := fun u v huv ↦ by
    have h := hchord u u.2 v v.2 huv
    linarith [neg_abs_le ((γ v).2 - (γ u).2)]
  have hT := tendsto_atTop_ciSup hTm ⟨1, by rintro _ ⟨u, rfl⟩; exact hle1 u u.2⟩
  have hPb : BddAbove (range fun u : s ↦ (γ u).1 + (γ u).2) := by
    refine ⟨max ((γ t₀).1 + (γ t₀).2) (2 + (γ t₀).2 - (γ t₀).1), ?_⟩
    rintro _ ⟨u, rfl⟩
    rcases le_total (u : ℝ) t₀ with h | h
    · exact le_max_of_le_left (hPm (Subtype.coe_le_coe.1 h : u ≤ ⟨t₀, ht₀⟩))
    · have h₁ := hchord t₀ ht₀ u u.2 h
      have h₂ := hle1 u u.2
      exact le_max_of_le_right (by linarith [le_abs_self ((γ u).2 - (γ t₀).2)])
  have hX : Tendsto (fun u : s ↦ (γ u).2) atTop
      (𝓝 ((⨆ u : s, (γ u).1 + (γ u).2) - ⨆ u : s, (γ u).1)) :=
    ((tendsto_atTop_ciSup hPm hPb).sub hT).congr fun u ↦ by ring
  exact hi _ (mem_univ _) (hT.prodMk_nhds hX)

/-- Every set is a Cauchy hypersurface of `strip`. -/
theorem isCauchyHypersurface_strip (S : Set (ℝ × ℝ)) : strip.IsCauchyHypersurface S :=
  fun _ _ hγ _ hf ↦ absurd hf (not_isFutureInextendibleOn_strip hγ.isCausalCurveOn)

/-- Every set meets every inextendible causal curve of `strip` at exactly one parameter: there is
none. -/
theorem strip_forall_existsUnique (S : Set (ℝ × ℝ)) :
    ∀ γ : ℝ → ℝ × ℝ, ∀ s : Set ℝ, strip.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S :=
  fun _ _ hγ _ hf ↦ absurd hf (not_isFutureInextendibleOn_strip hγ)

/-- The vertical segment from `(1/4, 0)` to `(3/4, 0)` is timelike for `strip`. -/
theorem strip_chronoLT : strip.ChronoLT ((1 / 4 : ℝ), (0 : ℝ)) ((3 / 4 : ℝ), (0 : ℝ)) := by
  have hU : IsOpen {w : (ℝ × ℝ) × (ℝ × ℝ) | w.1.1 ∈ Ioo (0 : ℝ) 1 ∧ |w.2.2| < w.2.1} :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt (by fun_prop) (continuous_fst.comp continuous_snd))
  have hmem : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 →
      (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ strip.timelike.cone q := fun q hq ↦ by
    have h : (⟨q, ((1 / 2 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈
        interior strip.totalSet :=
      interior_maximal (t := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹'
        {w : (ℝ × ℝ) × (ℝ × ℝ) | w.1.1 ∈ Ioo (0 : ℝ) 1 ∧ |w.2.2| < w.2.1})
        (fun w hw ↦ by
          obtain ⟨hw1, hw2⟩ := hw
          have hm : w.2 ∈ CausalEngineTest.minkowskiCone := ⟨hw2.le, (abs_nonneg _).trans_lt hw2⟩
          rw [← strip_cone_of_mem hw1] at hm
          exact hm)
        (hU.preimage (tangentBundleModelSpaceHomeomorph _).continuous)
        (by exact ⟨hq, (by norm_num : |(0 : ℝ)| < 1 / 2)⟩)
    exact h
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1
      fun t : ℝ ↦ (((1 / 4 : ℝ), (0 : ℝ)) : ℝ × ℝ) + t • (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have h := chronoLT_of_contMDiffOn (C := strip) zero_lt_one hs.contMDiffOn fun t ht ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (((1 / 4 : ℝ), (0 : ℝ)) : ℝ × ℝ) +
        t • (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ)) (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ) t := by
      simpa using ((hasDerivAt_id t).smul_const (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ)).const_add
        (((1 / 4 : ℝ), (0 : ℝ)) : ℝ × ℝ)
    rw [velocityWithin_model_space, hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hmem _ ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
  convert h using 1
  · simp
  · ext <;> norm_num

/-- **`hext` is forced in `IsCauchyHypersurface.isAchronal`**: every set is a Cauchy hypersurface
of `strip`, including two chronologically related points. -/
theorem strip_not_isAchronal : strip.IsCauchyHypersurface
      {((1 / 4 : ℝ), (0 : ℝ)), ((3 / 4 : ℝ), (0 : ℝ))} ∧
    ¬ strip.IsAchronal {((1 / 4 : ℝ), (0 : ℝ)), ((3 / 4 : ℝ), (0 : ℝ))} :=
  ⟨isCauchyHypersurface_strip _, fun h ↦ h _ (by simp) _ (by simp) strip_chronoLT⟩

/-- **`hext` is forced in `isAcausal_of_forall_existsUnique`**: every set satisfies the strict
causal criterion of `strip`, including two causally related points. -/
theorem strip_not_isAcausal :
    ¬ strip.IsAcausal {((1 / 4 : ℝ), (0 : ℝ)), ((3 / 4 : ℝ), (0 : ℝ))} :=
  fun h ↦ h _ (by simp) _ (by simp) strip_chronoLT.causalPrec

end Counterexample.Cauchy
