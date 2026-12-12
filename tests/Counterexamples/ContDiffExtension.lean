/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.Extension

/-!
# Convexity and closedness are forced in the `C^r` extension theorem

`contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt` says that a map `C^r` within a polyhedral
cone agrees near each point with a map `C^r` at that point; Whitney's theorem says the same for
closed convex sets in finite dimension. A closed set with nonempty interior does not suffice. On
`cusp = {y ≤ 0} ∪ {x⁴ ≤ y}` in the plane, the map equal to `x³` above the axis and to `0` on and
below it is `C¹` within `cusp`. A map `C¹` at the origin agreeing with it on `cusp` would rise by
`x³` across the gap of height `x⁴` above `(x, 0)`, so its derivative would have norm at least
`1 / x` near the origin.

A convex set with nonempty interior does not suffice either. On `slit`, the open upper half-plane
with the closed nonnegative half of the axis, the map `min x 0 · sin (1 / y)` is continuous; a map
continuous near the origin agreeing with it on `slit` would be continuous at `(-δ / 2, 0)`, where
the map oscillates between `-δ / 2` and `0`.

## Main statements

* `Counterexample.ContDiffExtension.contDiffOn_cuspMap`: the map is `C¹` within `cusp`.
* `Counterexample.ContDiffExtension.not_exists_contDiffAt`: it agrees near the origin with no map
  `C¹` at the origin.
* `Counterexample.ContDiffExtension.isClosed_cusp`,
  `Counterexample.ContDiffExtension.interior_cusp_nonempty`,
  `Counterexample.ContDiffExtension.not_convex_cusp`: `cusp` is closed with nonempty interior, and
  not convex.
* `Counterexample.ContDiffExtension.contDiffOn_slitMap`,
  `Counterexample.ContDiffExtension.not_exists_contDiffAt_slit`: the map on `slit` is `C⁰` within
  `slit` and agrees near the origin with no map `C⁰` at the origin.
* `Counterexample.ContDiffExtension.convex_slit`,
  `Counterexample.ContDiffExtension.interior_slit_nonempty`,
  `Counterexample.ContDiffExtension.not_isClosed_slit`: `slit` is convex with nonempty interior, and
  not closed.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace Counterexample.ContDiffExtension

/-- The closed lower half-plane together with the region above the quartic `y = x⁴`. -/
def cusp : Set (ℝ × ℝ) := {p | p.2 ≤ 0} ∪ {p | p.1 ^ 4 ≤ p.2}

/-- `x³` above the axis, `0` on and below it. -/
noncomputable def cuspMap (p : ℝ × ℝ) : ℝ := if 0 < p.2 then p.1 ^ 3 else 0

theorem isClosed_cusp : IsClosed cusp :=
  (isClosed_le continuous_snd continuous_const).union (isClosed_le (by fun_prop) continuous_snd)

theorem interior_cusp_nonempty : (interior cusp).Nonempty :=
  ⟨(0, -1), mem_interior.2 ⟨{p | p.2 < 0}, fun p hp ↦ by
    simp only [mem_ofPred_eq] at hp
    exact Or.inl (by simpa using hp.le), isOpen_lt continuous_snd continuous_const, by norm_num⟩⟩

theorem not_convex_cusp : ¬ Convex ℝ cusp := fun h ↦ by
  have := h (x := (1, 0)) (y := (1, 1)) (by simp [cusp]) (by simp [cusp])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [cusp] at this

/-- The map `x³` has derivative `0` at the origin, so its Taylor series to order one vanishes
there. -/
theorem ftaylorSeries_cube_zero {m : ℕ} (hm : m ≤ 1) :
    ftaylorSeries ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 3) 0 m = 0 := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 3) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 3
  interval_cases m
  · ext v
    simp [ftaylorSeries, iteratedFDeriv_zero_apply]
  · ext v
    simp [ftaylorSeries, iteratedFDeriv_one_apply, hd.fderiv]

/-- The cusp map is `C¹` within `cusp`: it is `x³` on `{x⁴ ≤ y}` and `0` on `{y ≤ 0}`, two closed
pieces meeting at the origin, where the Taylor series of `x³` to order one vanishes. -/
theorem contDiffOn_cuspMap : ContDiffOn ℝ 1 cuspMap cusp := by
  let p : ℝ × ℝ → FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := fun z ↦
    if 0 < z.2 then ftaylorSeries ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 3) z else 0
  have hNc : IsClosed {z : ℝ × ℝ | z.1 ^ 4 ≤ z.2} := isClosed_le (by fun_prop) continuous_snd
  have hLc : IsClosed {z : ℝ × ℝ | z.2 ≤ 0} := isClosed_le continuous_snd continuous_const
  have h0 (z : ℝ × ℝ) (hz : z.1 ^ 4 ≤ z.2) (hz' : ¬ 0 < z.2) : z = 0 := by
    have h4 : z.1 ^ 4 = 0 := le_antisymm (hz.trans (not_lt.1 hz')) (by positivity)
    have h2 : z.2 = 0 := le_antisymm (not_lt.1 hz') (le_trans (by positivity) hz)
    exact Prod.ext (pow_eq_zero_iff (by norm_num) |>.1 h4) h2
  have hN : HasFTaylorSeriesUpToOn 1 cuspMap p {z | z.1 ^ 4 ≤ z.2} := by
    have hQ := (hasFTaylorSeriesUpToOn_univ_iff.2
      ((by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ p.1 ^ 3).ftaylorSeries)).mono
      (subset_univ {z : ℝ × ℝ | z.1 ^ 4 ≤ z.2})
    refine (hQ.congr fun z hz ↦ ?_).congr_series fun m hm z hz ↦ ?_
    · simp only [mem_ofPred_eq] at hz
      by_cases hz' : 0 < z.2
      · simp [cuspMap, hz']
      · simp [cuspMap, h0 z hz hz']
    · simp only [mem_ofPred_eq] at hz
      by_cases hz' : 0 < z.2
      · simp [p, hz']
      · rw [h0 z hz hz']
        simp only [p, Prod.snd_zero, lt_irrefl, ↓reduceIte]
        exact ftaylorSeries_cube_zero (by exact_mod_cast hm)
  have hL : HasFTaylorSeriesUpToOn 1 cuspMap p {z | z.2 ≤ 0} := by
    have hc := (hasFTaylorSeriesUpToOn_univ_iff.2 ((contDiff_const (𝕜 := ℝ) (E := ℝ × ℝ)
      (n := 1) (c := (0 : ℝ))).ftaylorSeries)).mono (subset_univ {z : ℝ × ℝ | z.2 ≤ 0})
    refine (hc.congr fun z hz ↦ ?_).congr_series fun m _ z hz ↦ ?_
    · simp only [mem_ofPred_eq] at hz
      simp [cuspMap, not_lt.2 hz]
    · simp only [mem_ofPred_eq] at hz
      ext v
      simp [p, not_lt.2 hz, ftaylorSeries]
  exact (hL.union hN (fun z hz ↦ hNc.closure_subset hz.2)
    (fun z hz ↦ hLc.closure_subset hz.2)).contDiffOn

/-- **Convexity is forced.** The cusp map agrees near the origin, on the closed set `cusp` with
nonempty interior, with no map `C¹` at the origin, although it is `C¹` within `cusp`. -/
theorem not_exists_contDiffAt :
    ¬ ∃ g : ℝ × ℝ → ℝ, cuspMap =ᶠ[𝓝[cusp] 0] g ∧ ContDiffAt ℝ 1 g 0 := by
  rintro ⟨g, hfg, hg⟩
  set C := ‖fderiv ℝ g 0‖ + 1 with hC
  have h1 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
  have h2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖fderiv ℝ g z‖ < C :=
    (hg.fderiv_right (m := 0) (by norm_num)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ cusp → cuspMap z = g z :=
    eventually_nhdsWithin_iff.1 hfg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  have hC1 : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  set x := min (δ / 2) (1 / (2 * C)) with hx
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have hxδ : x < δ := (min_le_left _ _).trans_lt (by linarith)
  have hC0 : C ≠ 0 := by linarith
  have hxC : C * x < 1 := by
    calc C * x ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hx1 : x < 1 := by nlinarith
  have hx4 : x ^ 4 ≤ x := pow_le_of_le_one hx0.le hx1.le (by norm_num)
  have hA : ((x, 0) : ℝ × ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
      abs_of_pos hx0, max_lt_iff]
    exact ⟨hxδ, hδ⟩
  have hB : ((x, x ^ 4) : ℝ × ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hx0, abs_of_pos (pow_pos hx0 4), max_lt_iff]
    exact ⟨hxδ, hx4.trans_lt hxδ⟩
  have hgA : g (x, 0) = 0 :=
    ((hball _ hA).2.2 (by simp [cusp])).symm.trans (by simp [cuspMap])
  have hgB : g (x, x ^ 4) = x ^ 3 :=
    ((hball _ hB).2.2 (by simp [cusp])).symm.trans (by simp [cuspMap, pow_pos hx0 4])
  have hmvt := (convex_ball (0 : ℝ × ℝ) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hball z hz).1) (fun z hz ↦ ((hball z hz).2.1).le) hA hB
  have hnorm : ‖((x, x ^ 4) : ℝ × ℝ) - (x, 0)‖ = x ^ 4 := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
      abs_of_pos (pow_pos hx0 4), max_eq_right (pow_pos hx0 4).le]
  rw [hgA, hgB, sub_zero, hnorm, Real.norm_eq_abs, abs_of_pos (pow_pos hx0 3)] at hmvt
  have hCx : C * x ^ 4 = C * x * x ^ 3 := by ring
  have : C * x ^ 4 < x ^ 3 := hCx ▸ mul_lt_of_lt_one_left (pow_pos hx0 3) hxC
  linarith

/-- The open upper half-plane together with the closed nonnegative half of the axis. -/
def slit : Set (ℝ × ℝ) := {p | 0 < p.2} ∪ {p | p.2 = 0 ∧ 0 ≤ p.1}

/-- `min x 0 · sin (1 / y)`, which vanishes on the axis. -/
noncomputable def slitMap (p : ℝ × ℝ) : ℝ := min p.1 0 * Real.sin p.2⁻¹

theorem convex_slit : Convex ℝ slit := by
  intro p hp q hq a b ha hb hab
  simp only [slit, mem_union, mem_ofPred_eq] at hp hq ⊢
  simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have hp2 : 0 ≤ p.2 := by rcases hp with hp | hp <;> [exact hp.le; exact hp.1.ge]
  have hq2 : 0 ≤ q.2 := by rcases hq with hq | hq <;> [exact hq.le; exact hq.1.ge]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hq
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hp
  rcases hp with hp | hp
  · exact Or.inl (by nlinarith [mul_pos ha' hp, mul_nonneg hb hq2])
  rcases hq with hq | hq
  · exact Or.inl (by nlinarith [mul_pos hb' hq, mul_nonneg ha hp2])
  · exact Or.inr ⟨by simp [hp.1, hq.1], by nlinarith [mul_nonneg ha hp.2, mul_nonneg hb hq.2]⟩

theorem interior_slit_nonempty : (interior slit).Nonempty :=
  ⟨(0, 1), mem_interior.2 ⟨{p | 0 < p.2}, fun _ hp ↦ Or.inl hp,
    isOpen_lt continuous_const continuous_snd, by norm_num⟩⟩

theorem not_isClosed_slit : ¬ IsClosed slit := fun h ↦ by
  have ht : Tendsto (fun k : ℕ ↦ ((-1, ((k : ℝ) + 1)⁻¹) : ℝ × ℝ)) atTop (𝓝 (-1, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hmem := h.mem_of_tendsto ht (Eventually.of_forall fun k ↦ Or.inl (by
    simp only [mem_ofPred_eq]
    positivity))
  norm_num [slit] at hmem

/-- The map on `slit` is continuous on `slit`: it is continuous off the axis, and on the
nonnegative axis it is squeezed by `|min x 0|`. -/
theorem contDiffOn_slitMap : ContDiffOn ℝ 0 slitMap slit := by
  refine contDiffOn_zero.2 fun p hp ↦ ?_
  simp only [slit, mem_union, mem_ofPred_eq] at hp
  rcases hp with hp | hp
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_fst.min continuous_const).continuousAt).mul
      (Real.continuous_sin.continuousAt.comp ((continuousAt_inv₀ (ne_of_gt hp)).comp
        continuous_snd.continuousAt))
  · have hp0 : slitMap p = 0 := by simp [slitMap, hp.1]
    rw [ContinuousWithinAt, hp0]
    have hc : Continuous fun z : ℝ × ℝ ↦ ‖min z.1 0‖ := by fun_prop
    have hmin : Tendsto (fun z : ℝ × ℝ ↦ ‖min z.1 0‖) (𝓝[slit] p) (𝓝 0) := by
      simpa [min_eq_right hp.2] using (hc.tendsto p).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun z ↦ ?_) hmin
    rw [slitMap, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_sin_le_one _)

/-- **Closedness is forced.** The map on the convex set `slit`, with nonempty interior, agrees
near the origin with no map `C⁰` at the origin, although it is `C⁰` within `slit`. -/
theorem not_exists_contDiffAt_slit :
    ¬ ∃ g : ℝ × ℝ → ℝ, slitMap =ᶠ[𝓝[slit] 0] g ∧ ContDiffAt ℝ 0 g 0 := by
  rintro ⟨g, hfg, hg⟩
  have h1 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContinuousAt g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.continuousAt
  have h3 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ slit → slitMap z = g z :=
    eventually_nhdsWithin_iff.1 hfg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h3)
  have ha : ((-(δ / 2), 0) : ℝ × ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_neg, norm_zero, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ), max_eq_left (half_pos hδ).le]
    exact half_lt_self hδ
  have key (y : ℕ → ℝ) (c : ℝ) (hy : Tendsto y atTop (𝓝 0)) (hy0 : ∀ k, 0 < y k)
      (hyc : ∀ k, slitMap (-(δ / 2), y k) = c) : g (-(δ / 2), 0) = c := by
    have ht : Tendsto (fun k ↦ ((-(δ / 2), y k) : ℝ × ℝ)) atTop (𝓝 (-(δ / 2), 0)) :=
      tendsto_const_nhds.prodMk_nhds hy
    refine tendsto_nhds_unique (((hball _ ha).1.tendsto).comp ht)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds ha)] with k hk
    exact (hyc k).symm.trans ((hball _ hk).2 (Or.inl (by simpa using hy0 k)))
  have hA := key (fun k ↦ (π / 2 + k * (2 * π))⁻¹) (min (-(δ / 2)) 0)
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))))
    (fun k ↦ by positivity) fun k ↦ by
      simp only [slitMap, inv_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have hB := key (fun k ↦ (((k + 1 : ℕ) : ℝ) * π)⁻¹) 0
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const Real.pi_pos))
    (fun k ↦ by positivity) fun k ↦ by
      simp only [slitMap, inv_inv, Real.sin_nat_mul_pi, mul_zero]
  have : min (-(δ / 2)) 0 = -(δ / 2) := min_eq_left (by linarith)
  linarith

end Counterexample.ContDiffExtension
