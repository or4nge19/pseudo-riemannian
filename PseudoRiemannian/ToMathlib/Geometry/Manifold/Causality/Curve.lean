/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ConeStructure

/-!
# Causal and timelike curves

Causal curves (locally Lipschitz, velocity in the cone almost everywhere) and timelike curves
(piecewise `C¹`, every one-sided velocity in the open cone) on parameter intervals. Both classes are
local, glue along a common endpoint, and are stable under affine changes of parameter: increasing
ones keep the cone, decreasing ones pass to the reversed cone structure. A timelike curve is a
causal curve. One class of causal curves serves every interval, closed, open, half-open or
unbounded, where O'Neill uses piecewise smooth segments and separate inextendible curves.

## Main statements

* `not_isFutureInextendibleIn_of_isGreatest`, `not_isFutureInextendibleIn_empty`: a curve with a
  last parameter, or on the empty set, is not future inextendible.
* `isLocallyLipschitzCurveOn_iff_locallyLipschitzOn`: in a normed space, Mathlib's
  `LocallyLipschitzOn`.
* `IsPiecewiseContMDiffOn.isLocallyLipschitzCurveOn`: a piecewise `C¹` curve is locally Lipschitz.
* `ConeStructure.isCausalCurveOn_iff`: the velocity within the interval may be replaced by the
  velocity, almost everywhere.
* `ConeStructure.IsCausalCurveOn.union_Icc`, `IsPiecewiseConeCurveOn.union_Icc`: gluing on
  `[a, b] ∪ [b, c]`.
* `ConeStructure.IsCausalCurveOn.comp_mul_add`, `IsPiecewiseConeCurveOn.comp_mul_add`,
  `IsPiecewiseConeCurveOn.comp_neg`: affine changes of parameter.
* `ConeStructure.isCausalCurveOn_of_forall_Icc`: causality is checked on compact subintervals.
* `ConeStructure.IsTimelikeCurveOn.isCausalCurveOn`: timelike curves are causal, on any interval.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 5, p. 146, and Chapter 14, p. 402.
* P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, Classical
  Quantum Gravity 29 (2012).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal

/-! ### Intervals of the real line -/

namespace Set.OrdConnected

variable {s : Set ℝ}

/-- Almost every point of an interval lies in its interior. -/
theorem ae_restrict_mem_interior (hs : s.OrdConnected) :
    ∀ᵐ t ∂(volume.restrict s), t ∈ interior s := by
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
    ((hs.convex (𝕜 := ℝ)).addHaar_frontier volume)), ae_restrict_mem hs.measurableSet]
    with t ht hts
  by_contra hti
  exact ht ⟨subset_closure hts, hti⟩

/-- Every point of an interval has a compact interval neighbourhood within it. -/
theorem exists_Icc_mem_nhdsWithin (hs : s.OrdConnected) {t : ℝ} (ht : t ∈ s) :
    ∃ a b, Icc a b ⊆ s ∧ Icc a b ∈ 𝓝[s] t := by
  by_cases hl : ∃ a ∈ s, a < t <;> by_cases hr : ∃ b ∈ s, t < b
  · obtain ⟨a, ha, hat⟩ := hl
    obtain ⟨b, hb, htb⟩ := hr
    exact ⟨a, b, hs.out ha hb, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
  · obtain ⟨a, ha, hat⟩ := hl
    push Not at hr
    exact ⟨a, t, hs.out ha ht, mem_of_superset (inter_mem_nhdsWithin s (Ioi_mem_nhds hat))
      fun x hx ↦ ⟨hx.2.le, hr x hx.1⟩⟩
  · obtain ⟨b, hb, htb⟩ := hr
    push Not at hl
    exact ⟨t, b, hs.out ht hb, mem_of_superset (inter_mem_nhdsWithin s (Iio_mem_nhds htb))
      fun x hx ↦ ⟨hl x hx.1, hx.2.le⟩⟩
  · push Not at hl hr
    refine ⟨t, t, by rw [Icc_self]; exact singleton_subset_iff.2 ht, ?_⟩
    exact mem_of_superset self_mem_nhdsWithin fun x hx ↦ ⟨hl x hx, hr x hx⟩

/-- A property that holds almost everywhere on every compact subinterval of an interval holds
almost everywhere on the interval. -/
theorem ae_restrict_of_forall_Icc (hs : s.OrdConnected) {P : ℝ → Prop}
    (h : ∀ a b, Icc a b ⊆ s → ∀ᵐ t ∂(volume.restrict (Icc a b)), P t) :
    ∀ᵐ t ∂(volume.restrict s), P t := by
  have hQ : ∀ᵐ t ∂volume, ∀ q : ℚ × ℚ, Icc (q.1 : ℝ) q.2 ⊆ s → t ∈ Icc (q.1 : ℝ) q.2 → P t := by
    rw [ae_all_iff]
    intro q
    by_cases hq : Icc (q.1 : ℝ) q.2 ⊆ s
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (h _ _ hq)] with t ht _ htq
      exact ht htq
    · exact Eventually.of_forall fun t h' ↦ absurd h' hq
  filter_upwards [hs.ae_restrict_mem_interior, ae_restrict_of_ae hQ] with t ht htQ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
  obtain ⟨a, hta, hat⟩ := exists_rat_btwn (sub_lt_self t hε)
  obtain ⟨b, htb, hbt⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  refine htQ (a, b) (fun x hx ↦ interior_subset (hball ?_)) ⟨hat.le, htb.le⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨hta.trans_le hx.1, hx.2.trans_lt hbt⟩

/-- The preimage of an interval under an affine map is an interval. -/
theorem preimage_mul_add (hs : s.OrdConnected) (a b : ℝ) :
    ((fun t ↦ a * t + b) ⁻¹' s).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases le_total 0 a with ha | ha
  · exact hs.out hx hy ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  · exact hs.out hy hx ⟨by nlinarith [hz.2], by nlinarith [hz.1]⟩

end Set.OrdConnected

/-- Almost-everywhere statements on a measurable set of parameters pull back along an affine change
of parameter. -/
theorem ae_restrict_preimage_mul_add {s : Set ℝ} {P : ℝ → Prop} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hs : MeasurableSet s) (h : ∀ᵐ t ∂(volume.restrict s), P t) :
    ∀ᵐ t ∂(volume.restrict ((fun t ↦ a * t + b) ⁻¹' s)), P (a * t + b) := by
  have hφ : QuasiMeasurePreserving (fun t : ℝ ↦ a * t + b) volume volume :=
    (measurePreserving_add_right volume b).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume ha)
  have hm : Measurable fun t : ℝ ↦ a * t + b := (measurable_const_mul a).add_const b
  rw [ae_restrict_iff' hs] at h
  rw [ae_restrict_iff' (hm hs)]
  exact hφ.ae h

/-- Two Lipschitz pieces of a function on the line, on either side of a common point, glue to a
Lipschitz function on the union. -/
theorem LipschitzOnWith.union_of_subset_Iic_Ici {β : Type*} [PseudoMetricSpace β] {f : ℝ → β}
    {A B : Set ℝ} {b : ℝ} {K₁ K₂ : ℝ≥0} (hA : LipschitzOnWith K₁ f A) (hB : LipschitzOnWith K₂ f B)
    (hAb : A ⊆ Iic b) (hBb : B ⊆ Ici b) (hbA : b ∈ A) (hbB : b ∈ B) :
    LipschitzOnWith (max K₁ K₂) f (A ∪ B) := by
  have h₁ : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
  have h₂ : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
  have key : ∀ x ∈ A, ∀ y ∈ B, dist (f x) (f y) ≤ (max K₁ K₂ : ℝ≥0) * dist x y := by
    intro x hx y hy
    have hxb : x ≤ b := hAb hx
    have hby : b ≤ y := hBb hy
    have hd : dist x y = dist x b + dist b y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    calc dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
      _ ≤ K₁ * dist x b + K₂ * dist b y :=
        add_le_add (hA.dist_le_mul x hx b hbA) (hB.dist_le_mul b hbB y hy)
      _ ≤ (max K₁ K₂ : ℝ≥0) * dist x b + (max K₁ K₂ : ℝ≥0) * dist b y := by gcongr
      _ = (max K₁ K₂ : ℝ≥0) * dist x y := by rw [hd, mul_add]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hA.dist_le_mul x hx y hy).trans (by gcongr)
  · exact key x hx y hy
  · rw [dist_comm, dist_comm x]
    exact key y hy x hx
  · exact (hB.dist_le_mul x hx y hy).trans (by gcongr)

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ γ' : ℝ → M} {s s' : Set ℝ} {a b c c' : ℝ}

/-! ### Inextendibility -/

/-- A curve whose parameter set has a greatest element `b` with `γ b ∈ D` is not future
inextendible in `D`. -/
theorem not_isFutureInextendibleIn_of_isGreatest {D : Set M} {b : ℝ} (hb : IsGreatest s b)
    (hD : γ b ∈ D) : ¬ IsFutureInextendibleIn D γ s := fun h ↦ h _ hD <| by
  rw [atTop_eq_pure_of_isTop (x := (⟨b, hb.1⟩ : s)) fun y ↦ hb.2 y.2]
  exact tendsto_pure_nhds _ _

/-- A curve whose parameter set has a least element `a` with `γ a ∈ D` is not past inextendible in
`D`. -/
theorem not_isPastInextendibleIn_of_isLeast {D : Set M} {a : ℝ} (ha : IsLeast s a)
    (hD : γ a ∈ D) : ¬ IsPastInextendibleIn D γ s := fun h ↦ h _ hD <| by
  rw [atBot_eq_pure_of_isBot (x := (⟨a, ha.1⟩ : s)) fun y ↦ ha.2 y.2]
  exact tendsto_pure_nhds _ _

/-- A curve on the empty parameter set is not future inextendible in a nonempty set. -/
theorem not_isFutureInextendibleIn_empty {D : Set M} (hD : D.Nonempty) :
    ¬ IsFutureInextendibleIn D γ ∅ :=
  fun h ↦ hD.elim fun p hp ↦ h p hp tendsto_of_isEmpty

/-- A curve on the empty parameter set is not past inextendible in a nonempty set. -/
theorem not_isPastInextendibleIn_empty {D : Set M} (hD : D.Nonempty) :
    ¬ IsPastInextendibleIn D γ ∅ :=
  fun h ↦ hD.elim fun p hp ↦ h p hp tendsto_of_isEmpty

/-! ### Velocities within parameter sets -/

/-- The velocity within `s` only depends on the curve on `s`. -/
theorem velocityWithin_congr {t : ℝ} (hs : EqOn γ' γ s) (ht : t ∈ s) :
    velocityWithin I γ' s t = velocityWithin I γ s t := by
  rw [velocityWithin, velocityWithin, mfderivWithin_congr (fun x hx ↦ hs hx) (hs ht), hs ht]
  rfl

/-- The chain rule for velocities within parameter sets: a change of parameter `φ` with derivative
`φ'` within `s` multiplies the velocity by `φ'`. -/
theorem velocityWithin_comp_of_hasDerivWithinAt {φ : ℝ → ℝ} {t φ' : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s' (φ t)) (hφ : HasDerivWithinAt φ φ' s t)
    (hmaps : MapsTo φ s s') (hs : UniqueDiffWithinAt ℝ s t) :
    (velocityWithin I (γ ∘ φ) s t).2 = φ' • (velocityWithin I γ s' (φ t)).2 := by
  have hφm : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) φ s t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.2 hφ.differentiableWithinAt
  have hu : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) φ s t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      φ' • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ t)).symm 1 := by
    rw [mfderivWithin_eq_fderivWithin, hφ.hasFDerivWithinAt.fderivWithin hs]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [← map_smul, smul_eq_mul, mul_one]
  simp only [velocityWithin]
  rw [mfderivWithin_comp t hγ hφm hmaps (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs),
    ContinuousLinearMap.comp_apply, hu, map_smul]
  rfl

/-! ### Locally Lipschitz curves -/

/-- In a normed space, locally Lipschitz curves are Mathlib's locally Lipschitz maps. -/
theorem isLocallyLipschitzCurveOn_iff_locallyLipschitzOn {γ : ℝ → E} :
    IsLocallyLipschitzCurveOn 𝓘(ℝ, E) γ s ↔ LocallyLipschitzOn s γ := by
  simp only [IsLocallyLipschitzCurveOn, LocallyLipschitzOn, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, mapsTo_univ, true_and, PartialEquiv.refl_coe, Function.id_comp]
  exact ⟨fun h t ht ↦ (h t ht).elim fun U ⟨hU, K, hK⟩ ↦ ⟨K, U, hU, hK⟩,
    fun h t ht ↦ (h ht).elim fun K ⟨U, hU, hK⟩ ↦ ⟨U, hU, K, hK⟩⟩

/-- A curve that is `C¹` within a convex parameter set at `t` is Lipschitz near `t` within it, in
the chart at its value. -/
theorem ContMDiffWithinAt.exists_lipschitzOnWith_extChartAt {n : ℕ∞ω} {t : ℝ}
    (h : ContMDiffWithinAt 𝓘(ℝ) I n γ s t) (hn : 1 ≤ n) (hs : Convex ℝ s) :
    ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U := by
  obtain ⟨hcont, hdiff⟩ := contMDiffWithinAt_iff_target.1 (h.of_le hn)
  obtain ⟨K, U, hU, hlip⟩ :=
    (contMDiffWithinAt_iff_contDiffWithinAt.1 hdiff).exists_lipschitzOnWith hs
  exact ⟨U ∩ γ ⁻¹' (extChartAt I (γ t)).source,
    inter_mem hU (hcont.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (γ t))), K,
    fun x hx ↦ hx.2, hlip.mono inter_subset_left⟩

/-- Lipschitz germs in the chart at `γ t`, on either side of `t`, glue. -/
theorem exists_lipschitzOnWith_extChartAt_union {s₁ s₂ : Set ℝ} {t : ℝ} (hs₁ : s₁ ⊆ Iic t)
    (hs₂ : s₂ ⊆ Ici t) (ht₁ : t ∈ s₁) (ht₂ : t ∈ s₂)
    (h₁ : ∃ U ∈ 𝓝[s₁] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U)
    (h₂ : ∃ U ∈ 𝓝[s₂] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U) :
    ∃ U ∈ 𝓝[s₁ ∪ s₂] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U := by
  obtain ⟨U₁, hU₁, K₁, hm₁, hl₁⟩ := h₁
  obtain ⟨U₂, hU₂, K₂, hm₂, hl₂⟩ := h₂
  refine ⟨(U₁ ∩ s₁) ∪ (U₂ ∩ s₂), ?_, max K₁ K₂,
    (hm₁.mono_left inter_subset_left).union (hm₂.mono_left inter_subset_left), ?_⟩
  · rw [nhdsWithin_union]
    exact union_mem_sup (inter_mem hU₁ self_mem_nhdsWithin) (inter_mem hU₂ self_mem_nhdsWithin)
  · exact (hl₁.mono inter_subset_left).union_of_subset_Iic_Ici (hl₂.mono inter_subset_left)
      (inter_subset_right.trans hs₁) (inter_subset_right.trans hs₂)
      ⟨mem_of_mem_nhdsWithin ht₁ hU₁, ht₁⟩ ⟨mem_of_mem_nhdsWithin ht₂ hU₂, ht₂⟩

namespace IsLocallyLipschitzCurveOn

theorem mono (h : IsLocallyLipschitzCurveOn I γ s) (hs : s' ⊆ s) :
    IsLocallyLipschitzCurveOn I γ s' :=
  fun t ht ↦ (h t (hs ht)).imp fun _ hU ↦ ⟨nhdsWithin_mono t hs hU.1, hU.2⟩

theorem congr (h : IsLocallyLipschitzCurveOn I γ s) (hγ : EqOn γ γ' s) :
    IsLocallyLipschitzCurveOn I γ' s := by
  intro t ht
  obtain ⟨U, hU, K, hmaps, hlip⟩ := h t ht
  refine ⟨U ∩ s, inter_mem hU self_mem_nhdsWithin, K, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [← hγ ht, ← hγ hx.2]
    exact hmaps hx.1
  · simp only [Function.comp_apply]
    rw [← hγ ht, ← hγ hx.2, ← hγ hy.2]
    exact hlip hx.1 hy.1

/-- Local Lipschitz continuity on an interval is checked on its compact subintervals. -/
theorem of_forall_Icc (hs : s.OrdConnected)
    (h : ∀ a b, Icc a b ⊆ s → IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    IsLocallyLipschitzCurveOn I γ s := by
  intro t ht
  obtain ⟨a, b, hab, hmem⟩ := hs.exists_Icc_mem_nhdsWithin ht
  obtain ⟨U, hU, hrest⟩ := h a b hab t (mem_of_mem_nhdsWithin ht hmem)
  exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩

/-- Gluing on `[a, b] ∪ [b, c]`. -/
theorem union_Icc (hab : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hbc : IsLocallyLipschitzCurveOn I γ (Icc b c)) : IsLocallyLipschitzCurveOn I γ (Icc a c) := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono (Icc_subset_Icc_left hba.le)
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono (Icc_subset_Icc_right hcb.le)
  intro t ht
  rcases lt_trichotomy t b with htb | htb | hbt
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htb)) fun x hx ↦ ⟨hx.1.1, hx.2.le⟩
    obtain ⟨U, hU, hrest⟩ := hab t ⟨ht.1, htb.le⟩
    exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩
  · obtain rfl := htb.symm
    rw [← Icc_union_Icc_eq_Icc h₁ h₂]
    exact exists_lipschitzOnWith_extChartAt_union (s₁ := Icc a b) (s₂ := Icc b c)
      (fun x hx ↦ hx.2) (fun x hx ↦ hx.1) ⟨h₁, le_rfl⟩ ⟨le_rfl, h₂⟩ (hab b ⟨h₁, le_rfl⟩)
      (hbc b ⟨le_rfl, h₂⟩)
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hbt)) fun x hx ↦ ⟨hx.2.le, hx.1.2⟩
    obtain ⟨U, hU, hrest⟩ := hbc t ⟨hbt.le, ht.2⟩
    exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩

/-- An affine change of parameter keeps a curve locally Lipschitz. -/
theorem comp_mul_add (h : IsLocallyLipschitzCurveOn I γ s) (a b : ℝ) :
    IsLocallyLipschitzCurveOn I (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) := by
  intro t ht
  obtain ⟨U, hU, K, hmaps, hlip⟩ := h _ ht
  have hφ : LipschitzWith ‖a‖₊ fun t : ℝ ↦ a * t + b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, coe_nnNorm,
      Real.norm_eq_abs]
  have hcont : Continuous fun t : ℝ ↦ a * t + b := hφ.continuous
  exact ⟨(fun t ↦ a * t + b) ⁻¹' U,
    hcont.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ s) hU, K * ‖a‖₊,
    fun x hx ↦ hmaps hx, hlip.comp hφ.lipschitzOnWith (mapsTo_preimage _ U)⟩

end IsLocallyLipschitzCurveOn

/-! ### Piecewise `C^n` curves -/

namespace IsPiecewiseContMDiffOn

variable {n : ℕ∞ω}

/-- On an empty interval every curve is piecewise `C^n`. -/
theorem of_lt (h : b < a) : IsPiecewiseContMDiffOn I n γ a b :=
  ⟨by rw [Icc_eq_empty_of_lt h]; exact continuousOn_empty γ, ∅, fun c d hc hd _ ↦ by
    rw [Icc_eq_empty_of_lt (by linarith)]; exact contMDiffOn_empty⟩

theorem congr (h : IsPiecewiseContMDiffOn I n γ a b) (hγ : EqOn γ γ' (Icc a b)) :
    IsPiecewiseContMDiffOn I n γ' a b :=
  ⟨h.1.congr hγ.symm, h.2.imp fun _ hS c d hc hd hcd ↦
    (hS c d hc hd hcd).congr fun _ ht ↦ (hγ (Icc_subset_Icc hc hd ht)).symm⟩

/-- Gluing on `[a, b] ∪ [b, c]`, with one more break at `b`. -/
theorem union (hab : IsPiecewiseContMDiffOn I n γ a b) (hbc : IsPiecewiseContMDiffOn I n γ b c) :
    IsPiecewiseContMDiffOn I n γ a c := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono hba.le le_rfl
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono le_rfl hcb.le
  obtain ⟨hc₁, S₁, hS₁⟩ := hab
  obtain ⟨hc₂, S₂, hS₂⟩ := hbc
  refine ⟨?_, insert b (S₁ ∪ S₂), fun c' d' hc' hd' hS ↦ ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h₁ h₂]
    exact hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
  · rcases not_and_or.1 (hS b (Finset.mem_insert_self _ _)) with hb | hb
    · exact hS₂ c' d' (not_lt.1 hb) hd' fun t ht ↦
        hS t (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
    · exact hS₁ c' d' hc' (not_lt.1 hb) fun t ht ↦
        hS t (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))

/-- Away from finitely many breaks, a piecewise `C^n` curve is `C^n` on a closed neighbourhood of
every interior parameter. -/
theorem exists_contMDiffOn_Icc (h : IsPiecewiseContMDiffOn I n γ a b) :
    ∃ S : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ S →
      ∃ c d, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc c d) := by
  obtain ⟨-, S, hS⟩ := h
  refine ⟨S, fun t ht htS ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.inter S.finite_toSet.isClosed.isOpen_compl) t ⟨ht, htS⟩
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ Ioo a b ∩ (↑S : Set ℝ)ᶜ :=
    fun x hx ↦ hball ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨t - ε / 2, t + ε / 2, (hsub ⟨le_rfl, by linarith⟩).1.1.le, by linarith, by linarith,
    (hsub ⟨by linarith, le_rfl⟩).1.2.le, hS _ _ (hsub ⟨le_rfl, by linarith⟩).1.1.le
    (hsub ⟨by linarith, le_rfl⟩).1.2.le fun u hu hu' ↦ (hsub (Ioo_subset_Icc_self hu')).2 hu⟩

/-- Near its right end, a piecewise `C^n` curve on a nondegenerate interval is `C^n`. -/
theorem eventually_contMDiffOn_Icc_right (h : IsPiecewiseContMDiffOn I n γ a b) (hab : a < b) :
    ∀ᶠ c in 𝓝[<] b, a ≤ c ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc c b) := by
  obtain ⟨-, S, hS⟩ := h
  have hS' : ∀ᶠ c in 𝓝[<] b, ∀ u ∈ S, u ∉ Ioo c b := by
    refine (eventually_all_finset S).2 fun u _ ↦ ?_
    rcases lt_or_ge u b with hu | hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with c hc huc
      exact (lt_irrefl _ (huc.1.trans hc))
    · exact Eventually.of_forall fun c huc ↦ (not_lt.2 hu) huc.2
  filter_upwards [hS', mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)] with c hc hac
  exact ⟨hac.le, hS c b hac.le le_rfl hc⟩

/-- Near its left end, a piecewise `C^n` curve on a nondegenerate interval is `C^n`. -/
theorem eventually_contMDiffOn_Icc_left (h : IsPiecewiseContMDiffOn I n γ a b) (hab : a < b) :
    ∀ᶠ d in 𝓝[>] a, d ≤ b ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc a d) := by
  obtain ⟨-, S, hS⟩ := h
  have hS' : ∀ᶠ d in 𝓝[>] a, ∀ u ∈ S, u ∉ Ioo a d := by
    refine (eventually_all_finset S).2 fun u _ ↦ ?_
    rcases lt_or_ge a u with hu | hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with d hd hud
      exact (lt_irrefl _ (hd.trans hud.2))
    · exact Eventually.of_forall fun d hud ↦ (not_lt.2 hu) hud.1
  filter_upwards [hS', mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)] with d hd hdb
  exact ⟨hdb.le, hS a d le_rfl hdb.le hd⟩

/-- A piecewise `C¹` curve is locally Lipschitz. -/
theorem isLocallyLipschitzCurveOn (h : IsPiecewiseContMDiffOn I n γ a b) (hn : 1 ≤ n) :
    IsLocallyLipschitzCurveOn I γ (Icc a b) := by
  obtain ⟨-, S, hS⟩ := h
  intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.erase t).finite_toSet.isClosed.isOpen_compl t
    (by simp)
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨c, hc⟩ : ∃ c, c = max a (t - ε / 2) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = min b (t + ε / 2) := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ le_max_left _ _
  have hc' : t - ε / 2 ≤ c := hc ▸ le_max_right _ _
  have hdb : d ≤ b := hd ▸ min_le_left _ _
  have hd' : d ≤ t + ε / 2 := hd ▸ min_le_right _ _
  have hfree : ∀ u ∈ Ioo c d, u ≠ t → u ∉ S := fun u hu hut huS ↦
    hball ⟨by linarith [hu.1], by linarith [hu.2]⟩ (Finset.mem_erase.2 ⟨hut, huS⟩)
  have hct : c ≤ t := hc ▸ max_le ht.1 (by linarith)
  have htd : t ≤ d := hd ▸ le_min ht.2 (by linarith)
  have hl : ContMDiffOn 𝓘(ℝ) I n γ (Icc c t) := hS c t hac ht.2 fun u huS hu ↦
    hfree u ⟨hu.1, hu.2.trans_le htd⟩ hu.2.ne huS
  have hr : ContMDiffOn 𝓘(ℝ) I n γ (Icc t d) := hS t d ht.1 hdb fun u huS hu ↦
    hfree u ⟨hct.trans_lt hu.1, hu.2⟩ hu.1.ne' huS
  have hglue := exists_lipschitzOnWith_extChartAt_union (s₁ := Icc c t) (s₂ := Icc t d)
    (fun x hx ↦ hx.2) (fun x hx ↦ hx.1) ⟨hct, le_rfl⟩ ⟨le_rfl, htd⟩
    ((hl t ⟨hct, le_rfl⟩).exists_lipschitzOnWith_extChartAt hn (convex_Icc c t))
    ((hr t ⟨le_rfl, htd⟩).exists_lipschitzOnWith_extChartAt hn (convex_Icc t d))
  rw [Icc_union_Icc_eq_Icc hct htd] at hglue
  have hmem : Icc c d ∈ 𝓝[Icc a b] t := by
    refine mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds (a := t - ε / 2)
      (b := t + ε / 2) (by linarith) (by linarith))) fun x hx ↦ ⟨?_, ?_⟩
    · exact hc ▸ max_le hx.1.1 hx.2.1.le
    · exact hd ▸ le_min hx.1.2 hx.2.2.le
  obtain ⟨U, hU, hrest⟩ := hglue
  exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩

/-- An increasing affine change of parameter keeps a curve piecewise `C^n`. -/
theorem comp_mul_add {a' b' : ℝ} (h : IsPiecewiseContMDiffOn I n γ (a * a' + b) (a * b' + b))
    (ha : 0 < a) : IsPiecewiseContMDiffOn I n (fun t ↦ γ (a * t + b)) a' b' := by
  obtain ⟨hcont, S, hS⟩ := h
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ a * t + b :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  refine ⟨hcont.comp (by fun_prop) fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
    S.image fun u ↦ (u - b) / a, fun c d hc hd hcd ↦ ?_⟩
  refine (hS (a * c + b) (a * d + b) (by nlinarith) (by nlinarith) fun u hu hu' ↦ ?_).comp
    hφ.contMDiffOn fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  refine hcd _ (Finset.mem_image_of_mem _ hu) ⟨?_, ?_⟩
  · rw [lt_div_iff₀ ha]
    linarith [hu'.1]
  · rw [div_lt_iff₀ ha]
    linarith [hu'.2]

/-- Reversing the parameter keeps a curve piecewise `C^n`. -/
theorem comp_neg (h : IsPiecewiseContMDiffOn I n γ (-b) (-a)) :
    IsPiecewiseContMDiffOn I n (fun t ↦ γ (-t)) a b := by
  obtain ⟨hcont, S, hS⟩ := h
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ -t := contDiff_neg.contMDiff
  refine ⟨hcont.comp (by fun_prop) fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩,
    S.image Neg.neg, fun c d hc hd hcd ↦ ?_⟩
  refine (hS (-d) (-c) (neg_le_neg hd) (neg_le_neg hc) fun u hu hu' ↦ ?_).comp
    hφ.contMDiffOn fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  exact hcd _ (Finset.mem_image_of_mem _ hu) ⟨lt_neg_of_lt_neg hu'.2, neg_lt_of_neg_lt hu'.1⟩

end IsPiecewiseContMDiffOn

/-- The inverse of an increasing affine map sends the image interval back. -/
theorem mapsTo_inv_mul_add_Icc (ha : 0 < a) :
    MapsTo (fun u ↦ a⁻¹ * u + -(a⁻¹ * b)) (Icc (a * c + b) (a * c' + b)) (Icc c c') := by
  intro u hu
  have h : a⁻¹ * u + -(a⁻¹ * b) = (u - b) / a := by
    rw [div_eq_inv_mul, mul_sub, sub_eq_add_neg]
  simp only [mem_Icc, h, le_div_iff₀ ha, div_le_iff₀ ha]
  constructor <;> nlinarith [hu.1, hu.2]

/-! ### Piecewise cone curves -/

namespace IsPiecewiseConeCurveOn

variable {n : ℕ∞ω} {S S' : ∀ x : M, Set (TangentSpace I x)}

theorem mono (h : IsPiecewiseConeCurveOn I n S γ s) (hs : s' ⊆ s) (hs' : s'.OrdConnected) :
    IsPiecewiseConeCurveOn I n S γ s' :=
  ⟨hs', fun a b hab ↦ h.isPiecewiseContMDiffOn a b (hab.trans hs),
    fun c d hcd hsub ↦ h.velocityWithin_mem c d hcd (hsub.trans hs)⟩

theorem congr (h : IsPiecewiseConeCurveOn I n S γ s) (hγ : EqOn γ γ' s) :
    IsPiecewiseConeCurveOn I n S γ' s := by
  refine ⟨h.ordConnected, fun a b hab ↦ (h.isPiecewiseContMDiffOn a b hab).congr (hγ.mono hab),
    fun c d hcd hsub hγ' t ht ↦ ?_⟩
  have hv := h.velocityWithin_mem c d hcd hsub
    (hγ'.congr fun u hu ↦ hγ (hsub hu)) t ht
  exact (congrArg (fun v : TangentBundle I M ↦ v.2 ∈ S v.1)
    (velocityWithin_congr (fun u hu ↦ (hγ (hsub hu)).symm) ht)).mpr hv

/-- Gluing on `[a, b] ∪ [b, c]`. -/
theorem union_Icc (hab : IsPiecewiseConeCurveOn I n S γ (Icc a b))
    (hbc : IsPiecewiseConeCurveOn I n S γ (Icc b c)) (hn : 1 ≤ n) :
    IsPiecewiseConeCurveOn I n S γ (Icc a c) := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono (Icc_subset_Icc_left hba.le) ordConnected_Icc
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono (Icc_subset_Icc_right hcb.le) ordConnected_Icc
  have hpw : IsPiecewiseContMDiffOn I n γ a c :=
    (hab.isPiecewiseContMDiffOn a b subset_rfl).union (hbc.isPiecewiseContMDiffOn b c subset_rfl)
  refine ⟨ordConnected_Icc, fun a' b' hsub ↦ ?_, fun c' d' hcd hsub hγ t ht ↦ ?_⟩
  · rcases lt_or_ge b' a' with hba' | hab'
    · exact IsPiecewiseContMDiffOn.of_lt hba'
    obtain ⟨ha', hb'⟩ := (Icc_subset_Icc_iff hab').1 hsub
    exact hpw.mono ha' hb'
  obtain ⟨hac', hdc'⟩ := (Icc_subset_Icc_iff hcd.le).1 hsub
  rcases le_or_gt d' b with hdb | hbd
  · exact hab.velocityWithin_mem c' d' hcd (Icc_subset_Icc hac' hdb) hγ t ht
  rcases le_or_gt b c' with hbc' | hcb'
  · exact hbc.velocityWithin_mem c' d' hcd (Icc_subset_Icc hbc' hdc') hγ t ht
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc c' d') t :=
    ((hγ t ht).of_le hn).mdifferentiableWithinAt one_ne_zero
  rcases le_total t b with htb | hbt
  · rw [← velocityWithin_subset (Icc_subset_Icc_right hbd.le)
      (uniqueDiffOn_Icc hcb' t ⟨ht.1, htb⟩) hdiff]
    exact hab.velocityWithin_mem c' b hcb' (Icc_subset_Icc hac' le_rfl)
      (hγ.mono (Icc_subset_Icc_right hbd.le)) t ⟨ht.1, htb⟩
  · rw [← velocityWithin_subset (Icc_subset_Icc_left hcb'.le)
      (uniqueDiffOn_Icc hbd t ⟨hbt, ht.2⟩) hdiff]
    exact hbc.velocityWithin_mem b d' hbd (Icc_subset_Icc le_rfl hdc')
      (hγ.mono (Icc_subset_Icc_left hcb'.le)) t ⟨hbt, ht.2⟩

/-- An increasing affine change of parameter multiplies the one-sided velocities by `a`. -/
theorem comp_mul_add (h : IsPiecewiseConeCurveOn I n S γ s) (ha : 0 < a) (b : ℝ) (hn : 1 ≤ n)
    (hS : ∀ x, ∀ v ∈ S x, a • v ∈ S' x) :
    IsPiecewiseConeCurveOn I n S' (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) := by
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ a * t + b :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hψ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun u : ℝ ↦ a⁻¹ * u + -(a⁻¹ * b) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have himage : ∀ c d, Icc c d ⊆ (fun t ↦ a * t + b) ⁻¹' s → Icc (a * c + b) (a * d + b) ⊆ s := by
    intro c d hcd u hu
    have hu' : a * (a⁻¹ * u + -(a⁻¹ * b)) + b = u := by field_simp; ring
    rw [← hu']
    exact hcd ⟨by rw [← sub_nonneg]; nlinarith [hu.1, inv_pos.2 ha, mul_inv_cancel₀ ha.ne'],
      by rw [← sub_nonneg]; nlinarith [hu.2, inv_pos.2 ha, mul_inv_cancel₀ ha.ne']⟩
  refine ⟨h.ordConnected.preimage_mul_add a b, fun c d hcd ↦ ?_, fun c d hcd hsub hγ t ht ↦ ?_⟩
  · rcases lt_or_ge d c with hdc | hcd'
    · exact IsPiecewiseContMDiffOn.of_lt hdc
    exact (h.isPiecewiseContMDiffOn _ _ (himage c d hcd)).comp_mul_add ha
  have hφcd : a * c + b < a * d + b := by nlinarith
  have hmaps : MapsTo (fun t ↦ a * t + b) (Icc c d) (Icc (a * c + b) (a * d + b)) :=
    fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hγ' : ContMDiffOn 𝓘(ℝ) I n γ (Icc (a * c + b) (a * d + b)) := by
    refine (hγ.comp hψ.contMDiffOn (mapsTo_inv_mul_add_Icc ha)).congr fun u _ ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    field_simp
    ring
  have hv := h.velocityWithin_mem _ _ hφcd (himage c d hsub) hγ' _ (hmaps ht)
  have hd : HasDerivWithinAt (fun t ↦ a * t + b) a (Icc c d) t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b |>.hasDerivWithinAt
  have hchain := velocityWithin_comp_of_hasDerivWithinAt (I := I) (γ := γ)
    (φ := fun t ↦ a * t + b) (t := t)
    (((hγ' _ (hmaps ht)).of_le hn).mdifferentiableWithinAt one_ne_zero) hd hmaps
    (uniqueDiffOn_Icc hcd t ht)
  exact (congrArg (· ∈ S' (γ (a * t + b))) hchain).mpr (hS _ _ hv)

/-- Reversing the parameter negates the one-sided velocities. -/
theorem comp_neg (h : IsPiecewiseConeCurveOn I n S γ s) (hn : 1 ≤ n)
    (hS : ∀ x, ∀ v ∈ S x, -v ∈ S' x) :
    IsPiecewiseConeCurveOn I n S' (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) := by
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ -t := contDiff_neg.contMDiff
  have himage : ∀ c d, Icc c d ⊆ Neg.neg ⁻¹' s → Icc (-d) (-c) ⊆ s := fun c d hcd u hu ↦ by
    rw [← neg_neg u]
    exact hcd ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  have hord : (Neg.neg ⁻¹' s).OrdConnected := by
    simpa [neg_mul, one_mul, add_zero] using h.ordConnected.preimage_mul_add (-1) 0
  refine ⟨hord, fun c d hcd ↦ ?_, fun c d hcd hsub hγ t ht ↦ ?_⟩
  · rcases lt_or_ge d c with hdc | -
    · exact IsPiecewiseContMDiffOn.of_lt hdc
    exact (h.isPiecewiseContMDiffOn _ _ (himage c d hcd)).comp_neg
  have hmaps : MapsTo (fun t : ℝ ↦ -t) (Icc c d) (Icc (-d) (-c)) :=
    fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hmaps' : MapsTo (fun t : ℝ ↦ -t) (Icc (-d) (-c)) (Icc c d) :=
    fun u hu ↦ ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  have hγ' : ContMDiffOn 𝓘(ℝ) I n γ (Icc (-d) (-c)) :=
    (hγ.comp hφ.contMDiffOn hmaps').congr fun u _ ↦ by
      simp only [Function.comp_apply, neg_neg]
  have hv := h.velocityWithin_mem _ _ (neg_lt_neg hcd) (himage c d hsub) hγ' _ (hmaps ht)
  have hchain := velocityWithin_comp_of_hasDerivWithinAt (I := I) (γ := γ)
    (φ := fun t : ℝ ↦ -t) (t := t)
    (((hγ' _ (hmaps ht)).of_le hn).mdifferentiableWithinAt one_ne_zero)
    (hasDerivAt_neg t).hasDerivWithinAt hmaps (uniqueDiffOn_Icc hcd t ht)
  rw [neg_one_smul] at hchain
  exact (congrArg (· ∈ S' (γ (-t))) hchain).mpr (hS _ _ hv)

/-- A piecewise cone curve stays one for larger sets of admissible velocities. -/
theorem mono_set (h : IsPiecewiseConeCurveOn I n S γ s) (hS : ∀ x, S x ⊆ S' x) :
    IsPiecewiseConeCurveOn I n S' γ s :=
  ⟨h.ordConnected, h.isPiecewiseContMDiffOn,
    fun c d hcd hsub hγ t ht ↦ hS _ (h.velocityWithin_mem c d hcd hsub hγ t ht)⟩

/-- A curve that is `C^n` on an interval with nonempty interior, with velocity within it in `S`,
is a piecewise cone curve with no breaks. -/
theorem of_contMDiffOn (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I n γ s) (hn : 1 ≤ n)
    (hv : ∀ c d, c < d → Icc c d ⊆ s → ∀ t ∈ Icc c d, (velocityWithin I γ s t).2 ∈ S (γ t)) :
    IsPiecewiseConeCurveOn I n S γ s := by
  refine ⟨hs, fun a b hab ↦ ?_, fun c d hcd hsub _ t ht ↦ ?_⟩
  · rcases lt_or_ge b a with hba | hab'
    · exact IsPiecewiseContMDiffOn.of_lt hba
    exact (hγ.mono hab).isPiecewiseContMDiffOn
  rw [velocityWithin_subset hsub (uniqueDiffOn_Icc hcd t ht)
    (((hγ t (hsub ht)).of_le hn).mdifferentiableWithinAt one_ne_zero)]
  exact hv c d hcd hsub t ht

end IsPiecewiseConeCurveOn

/-! ### Causal and timelike curves -/

namespace Manifold.ConeStructure

variable (C : ConeStructure I M)

/-- Causal curves through the velocity: almost every parameter is interior, where the velocity
within the interval is the velocity. -/
theorem isCausalCurveOn_iff :
    C.IsCausalCurveOn γ s ↔ s.OrdConnected ∧ IsLocallyLipschitzCurveOn I γ s ∧
      ∀ᵐ t ∂(volume.restrict s), MDifferentiableAt 𝓘(ℝ) I γ t ∧
        (velocity I γ t).2 ∈ C.cone (γ t) := by
  refine ⟨fun h ↦ ⟨h.ordConnected, h.isLocallyLipschitzCurveOn, ?_⟩, fun ⟨hs, hL, hv⟩ ↦
    ⟨hs, hL, ?_⟩⟩
  · filter_upwards [h.ae_mem_cone, h.ordConnected.ae_restrict_mem_interior] with t ht hti
    have hs : s ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 hti
    exact ⟨ht.1.mdifferentiableAt hs,
      (congrArg (· ∈ C.totalSet) (velocityWithin_of_mem_nhds hs)).mp ht.2⟩
  · filter_upwards [hv, hs.ae_restrict_mem_interior] with t ht hti
    have hs' : s ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 hti
    exact ⟨ht.1.mdifferentiableWithinAt,
      (congrArg (· ∈ C.totalSet) (velocityWithin_of_mem_nhds hs')).mpr ht.2⟩

variable {C}

theorem IsCausalCurveOn.ae_velocity_mem (h : C.IsCausalCurveOn γ s) :
    ∀ᵐ t ∂(volume.restrict s), MDifferentiableAt 𝓘(ℝ) I γ t ∧
      (velocity I γ t).2 ∈ C.cone (γ t) :=
  ((C.isCausalCurveOn_iff).1 h).2.2

theorem IsCausalCurveOn.mono (h : C.IsCausalCurveOn γ s) (hs : s' ⊆ s) (hs' : s'.OrdConnected) :
    C.IsCausalCurveOn γ s' :=
  (C.isCausalCurveOn_iff).2 ⟨hs', h.isLocallyLipschitzCurveOn.mono hs,
    ae_restrict_of_ae_restrict_of_subset hs h.ae_velocity_mem⟩

theorem IsCausalCurveOn.congr (h : C.IsCausalCurveOn γ s) (hγ : EqOn γ γ' s) :
    C.IsCausalCurveOn γ' s := by
  refine ⟨h.ordConnected, h.isLocallyLipschitzCurveOn.congr hγ, ?_⟩
  filter_upwards [h.ae_mem_cone, ae_restrict_mem h.ordConnected.measurableSet] with t ht hts
  exact ⟨ht.1.congr (fun x hx ↦ (hγ hx).symm) (hγ hts).symm,
    (congrArg (· ∈ C.totalSet) (velocityWithin_congr (fun x hx ↦ (hγ hx).symm) hts)).mpr ht.2⟩

/-- A causal curve stays causal for wider cones. -/
theorem IsCausalCurveOn.mono_cone {C' : ConeStructure I M} (h : C.IsCausalCurveOn γ s)
    (hC : ∀ x, C.cone x ≤ C'.cone x) : C'.IsCausalCurveOn γ s :=
  ⟨h.ordConnected, h.isLocallyLipschitzCurveOn, h.ae_mem_cone.mono fun _ ht ↦ ⟨ht.1, hC _ ht.2⟩⟩

/-- Gluing on `[a, b] ∪ [b, c]`. -/
theorem IsCausalCurveOn.union_Icc (hab : C.IsCausalCurveOn γ (Icc a b))
    (hbc : C.IsCausalCurveOn γ (Icc b c)) : C.IsCausalCurveOn γ (Icc a c) := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono (Icc_subset_Icc_left hba.le) ordConnected_Icc
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono (Icc_subset_Icc_right hcb.le) ordConnected_Icc
  refine (C.isCausalCurveOn_iff).2 ⟨ordConnected_Icc,
    hab.isLocallyLipschitzCurveOn.union_Icc hbc.isLocallyLipschitzCurveOn, ?_⟩
  rw [← Icc_union_Icc_eq_Icc h₁ h₂, ae_restrict_union_iff]
  exact ⟨hab.ae_velocity_mem, hbc.ae_velocity_mem⟩

/-- An affine change of parameter `t ↦ a * t + b`, `a ≠ 0`, carries a causal curve of `C` to one of
any cone structure containing the cones of `C` multiplied by `a`. -/
theorem IsCausalCurveOn.comp_mul_add {C' : ConeStructure I M} (h : C.IsCausalCurveOn γ s)
    (ha : a ≠ 0) (b : ℝ) (hC : ∀ x, ∀ v ∈ C.cone x, a • v ∈ C'.cone x) :
    C'.IsCausalCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) := by
  refine (C'.isCausalCurveOn_iff).2 ⟨h.ordConnected.preimage_mul_add a b,
    h.isLocallyLipschitzCurveOn.comp_mul_add a b, ?_⟩
  filter_upwards [ae_restrict_preimage_mul_add ha b h.ordConnected.measurableSet
    h.ae_velocity_mem] with t ht
  have hd : HasDerivAt (fun t ↦ a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hvel := velocity_comp (φ := fun t ↦ a * t + b) (t := t) ht.1 hd.differentiableAt
  rw [hd.deriv] at hvel
  exact ⟨MDifferentiableAt.comp (f := fun t : ℝ ↦ a * t + b) t ht.1
      hd.differentiableAt.mdifferentiableAt,
    (congrArg (· ∈ C'.cone (γ (a * t + b))) hvel).mpr (hC _ _ ht.2)⟩

/-- An increasing affine change of parameter keeps a curve causal. -/
theorem IsCausalCurveOn.comp_mul_add_of_pos (h : C.IsCausalCurveOn γ s) (ha : 0 < a) (b : ℝ) :
    C.IsCausalCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) :=
  h.comp_mul_add ha.ne' b fun x _ hv ↦ (C.cone x).smul_mem ha hv

/-- A decreasing affine change of parameter makes a causal curve causal for the reversed cones. -/
theorem IsCausalCurveOn.comp_mul_add_of_neg (h : C.IsCausalCurveOn γ s) (ha : a < 0) (b : ℝ) :
    C.reverse.IsCausalCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) :=
  h.comp_mul_add ha.ne b fun x v hv ↦ by
    rw [mem_reverse_cone, ← neg_smul]
    exact (C.cone x).smul_mem (neg_pos.2 ha) hv

/-- Causality on an interval is checked on its compact subintervals. -/
theorem isCausalCurveOn_of_forall_Icc (hs : s.OrdConnected)
    (h : ∀ a b, Icc a b ⊆ s → C.IsCausalCurveOn γ (Icc a b)) : C.IsCausalCurveOn γ s :=
  (C.isCausalCurveOn_iff).2 ⟨hs,
    IsLocallyLipschitzCurveOn.of_forall_Icc hs fun a b hab ↦ (h a b hab).isLocallyLipschitzCurveOn,
    hs.ae_restrict_of_forall_Icc fun a b hab ↦ (h a b hab).ae_velocity_mem⟩

/-- A timelike curve on a compact interval is causal. -/
theorem IsTimelikeCurveOn.isCausalCurveOn_Icc (h : C.IsTimelikeCurveOn γ (Icc a b)) :
    C.IsCausalCurveOn γ (Icc a b) := by
  have hp := h.isPiecewiseContMDiffOn a b subset_rfl
  refine (C.isCausalCurveOn_iff).2 ⟨ordConnected_Icc, hp.isLocallyLipschitzCurveOn le_rfl, ?_⟩
  obtain ⟨S, hS⟩ := hp.exists_contMDiffOn_Icc
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
    (S.finite_toSet.measure_zero volume)), ordConnected_Icc.ae_restrict_mem_interior]
    with t htS ht
  rw [interior_Icc] at ht
  obtain ⟨c, d, hac, hct, htd, hdb, hcd⟩ := hS t ht htS
  have hn : Icc c d ∈ 𝓝 t := Icc_mem_nhds hct htd
  have hv := h.velocityWithin_mem c d (hct.trans htd) (Icc_subset_Icc hac hdb) hcd t
    ⟨hct.le, htd.le⟩
  exact ⟨((hcd.contMDiffAt hn).mdifferentiableAt one_ne_zero),
    interior_subset ((congrArg (· ∈ C.interiorTotalSet) (velocityWithin_of_mem_nhds hn)).mp hv)⟩

/-- A timelike curve is causal, on any interval. -/
theorem IsTimelikeCurveOn.isCausalCurveOn (h : C.IsTimelikeCurveOn γ s) : C.IsCausalCurveOn γ s :=
  isCausalCurveOn_of_forall_Icc (IsPiecewiseConeCurveOn.ordConnected h) fun _ _ hab ↦
    IsTimelikeCurveOn.isCausalCurveOn_Icc (IsPiecewiseConeCurveOn.mono h hab ordConnected_Icc)

end Manifold.ConeStructure

end Curves
