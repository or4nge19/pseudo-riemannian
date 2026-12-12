/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.Whitney

/-!
# Whitney's remainder condition, and its uniformity, are forced

On the closed set `K = {0} ∪ {1 / (n + 1)}` of the real line, the constant jet `p x = (0, id)`
(value `0`, derivative `1`) has continuous, symmetric terms, but no `C¹` map has it as its jet on
`K`: such a map vanishes on `K`, so its slopes at `0` along `1 / (n + 1)` vanish, while its
derivative at `0` is `1`. By Whitney's theorem (`hasWhitneyJetOn_iff_exists_contDiff`) the
remainder condition must fail: `p` is not a Whitney jet of order one.

The remainder condition must moreover be uniform on compacts. The jet `(osc, 0)` with
`osc y = y² cos (π / y)` is continuous and symmetric, and its remainders are `o(‖y - x‖ ^ (1 - k))`
as `y → x` in `K` at every `x ∈ K`: at `0` because `|osc y| ≤ y²`, elsewhere because the points of
`K` are isolated. Along the pairs `1 / (n + 2)`, `1 / (n + 1)`, which tend to `0`, the remainder
of order zero is `1 / (n + 1)² + 1 / (n + 2)²`, more than their distance `1 / ((n + 1) (n + 2))`;
so the jet is not a Whitney jet, and no `C¹` map has it as its jet on `K`.

## Main statements

* `Counterexample.WhitneyJet.continuousOn_jet`, `Counterexample.WhitneyJet.domDomCongr_jet`: the
  jet is continuous and symmetric.
* `Counterexample.WhitneyJet.not_exists_contDiff`: no `C¹` map has this jet on `K`.
* `Counterexample.WhitneyJet.not_hasWhitneyJetOn`: it is not a Whitney jet of order one.
* `Counterexample.WhitneyJet.isLittleO_nhdsWithin_oscJet`, with `continuousOn_oscJet` and
  `domDomCongr_oscJet`: `(osc, 0)` satisfies Whitney's conditions pointwise.
* `Counterexample.WhitneyJet.not_hasWhitneyJetOn_oscJet`,
  `Counterexample.WhitneyJet.not_exists_contDiff_oscJet`: it is not a Whitney jet, and no `C¹` map
  has it as its jet on `K`.
-/

@[expose] public section

open Set Filter Topology

namespace Counterexample.WhitneyJet

/-- The closed set `{0} ∪ {1 / (n + 1)}`. -/
noncomputable def K : Set ℝ := insert 0 (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- The constant jet with value `0` and derivative `1`. -/
noncomputable def jet (_x : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).fpowerSeries 0

theorem isClosed_K : IsClosed K :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

theorem continuousOn_jet (k : ℕ) : ContinuousOn (jet · k) K :=
  continuousOn_const

theorem domDomCongr_jet {k : ℕ} (hk : k ≤ 1) (x : ℝ) (σ : Equiv.Perm (Fin k)) :
    (jet x k).domDomCongr σ = jet x k := by
  have : Subsingleton (Equiv.Perm (Fin k)) := by
    interval_cases k <;> infer_instance
  rw [Subsingleton.elim σ 1]
  exact DFunLike.ext _ _ fun v ↦ by simp

/-- No `C¹` map has the jet `(0, id)` on `K`. -/
theorem not_exists_contDiff :
    ¬ ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ ∀ x ∈ K, ∀ k ≤ 1, iteratedFDeriv ℝ k G x = jet x k := by
  rintro ⟨G, hG, hGp⟩
  have hzero : ∀ x ∈ K, G x = 0 := fun x hx ↦ by
    simpa [jet] using congrArg (fun q ↦ q 0) (hGp x hx 0 (Nat.zero_le 1))
  have hderiv : HasDerivAt G 1 0 := by
    have hd := (hG.differentiable one_ne_zero 0).hasFDerivAt.hasDerivAt
    have h1 := congrArg (fun q ↦ q ![1]) (hGp 0 (mem_insert 0 _) 1 le_rfl)
    simp only [iteratedFDeriv_one_apply, jet, ContinuousLinearMap.fpowerSeries_apply_one,
      continuousMultilinearCurryFin1_symm_apply, Matrix.cons_val_zero,
      ContinuousLinearMap.id_apply] at h1
    rwa [h1] at hd
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ by
        simp only [mem_compl_iff, mem_singleton_iff]
        positivity⟩
  have hlim := hslope.comp hseq
  have hzero' : (fun t ↦ t⁻¹ • (G (0 + t) - G 0)) ∘ (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = 0 := by
    funext n
    have hn : G (1 / ((n : ℝ) + 1)) = 0 := hzero _ (mem_insert_of_mem 0 (mem_range_self n))
    have h0 : G 0 = 0 := hzero 0 (mem_insert 0 _)
    simp only [Function.comp_apply, zero_add, hn, h0, sub_self, smul_zero, Pi.zero_apply]
  rw [hzero'] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- The jet `(0, id)` on `K` is continuous and symmetric but not a Whitney jet of order one. -/
theorem not_hasWhitneyJetOn : ¬ HasWhitneyJetOn ((1 : ℕ) : ℕ∞) jet K := fun h ↦ by
  obtain ⟨G, hG, hGp⟩ := (hasWhitneyJetOn_iff_exists_contDiff isClosed_K).1 h
  exact not_exists_contDiff ⟨G, hG, fun x hx k hk ↦ hGp x hx k (by exact_mod_cast hk)⟩

/-! ### Uniformity on compacts is forced -/

open scoped Nat

theorem isCompact_K : IsCompact K :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range

/-- `osc y = y² cos (π / y)`: it is `(-1) ^ (n + 1) / (n + 1) ^ 2` at `1 / (n + 1)` and `0` at `0`.
-/
noncomputable def osc (y : ℝ) : ℝ := y ^ 2 * Real.cos (Real.pi / y)

/-- The jet with value `osc` and derivative `0`. -/
noncomputable def oscJet (y : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  constFormalMultilinearSeries ℝ ℝ (osc y)

theorem abs_osc_le (y : ℝ) : |osc y| ≤ y ^ 2 := by
  rw [osc, abs_mul, abs_of_nonneg (sq_nonneg y)]
  exact mul_le_of_le_one_right (sq_nonneg y) (Real.abs_cos_le_one _)

theorem osc_one_div (n : ℕ) :
    osc (1 / ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) ^ 2 * (-1) ^ (n + 1) := by
  rw [osc, div_div_eq_mul_div, div_one, mul_comm, ← Real.cos_nat_mul_pi]
  push_cast
  ring_nf

theorem continuous_osc : Continuous osc := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · have h0 : osc 0 = 0 := by simp [osc]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun z ↦ (abs_osc_le z).trans_eq rfl) ?_
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  · exact ((continuous_pow 2).continuousAt).mul
      (Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id hy))

theorem continuousOn_oscJet (k : ℕ) : ContinuousOn (oscJet · k) K := by
  rcases k with _ | k
  · simp only [oscJet, constFormalMultilinearSeries_apply_zero]
    have h : (fun y ↦ ContinuousMultilinearMap.uncurry0 ℝ ℝ (osc y)) =
        (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm ∘ osc := by
      funext y
      ext
      simp
    rw [h]
    exact ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.continuous.comp continuous_osc).continuousOn
  · simp only [oscJet, constFormalMultilinearSeries_apply_succ]
    exact continuousOn_const

theorem domDomCongr_oscJet {k : ℕ} (hk : k ≤ 1) (x : ℝ) (σ : Equiv.Perm (Fin k)) :
    (oscJet x k).domDomCongr σ = oscJet x k := by
  have : Subsingleton (Equiv.Perm (Fin k)) := by
    interval_cases k <;> infer_instance
  rw [Subsingleton.elim σ 1]
  exact DFunLike.ext _ _ fun v ↦ by simp

/-- The Taylor polynomial of order one of `oscJet` at `x` is the constant `osc x`. -/
theorem partialSum_oscJet (x : ℝ) :
    FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • oscJet x j) (1 + 1) =
      fun _ ↦ osc x := by
  funext v
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, oscJet,
    -FormalMultilinearSeries.apply_eq_prod_smul_coeff]

theorem remainder_oscJet_zero (x y : ℝ) :
    oscJet y 0 - iteratedFDeriv ℝ 0
      (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • oscJet x j) (1 + 1)) (y - x) =
      ContinuousMultilinearMap.uncurry0 ℝ ℝ (osc y - osc x) := by
  rw [partialSum_oscJet]
  ext
  simp [oscJet]

theorem remainder_oscJet_one (x y : ℝ) :
    oscJet y 1 - iteratedFDeriv ℝ 1
      (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • oscJet x j) (1 + 1)) (y - x) =
      0 := by
  rw [partialSum_oscJet, iteratedFDeriv_const_of_ne one_ne_zero]
  simp [oscJet]

/-- Two distinct points `1 / (j + 1)` and `1 / (n + 1)` are at least `1 / ((n + 1) (n + 2))`
apart. -/
theorem le_abs_one_div_sub_one_div {j n : ℕ} (h : j ≠ n) :
    1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ |1 / ((j : ℝ) + 1) - 1 / ((n : ℝ) + 1)| := by
  rcases lt_or_gt_of_ne h with hj | hj
  · have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hn : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [abs_of_nonneg (by rw [sub_nonneg]; gcongr)]
    calc 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          rw [mul_comm (n : ℝ)]
          gcongr
          linarith
      _ = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by field_simp; ring
      _ ≤ 1 / ((j : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by gcongr
  · have hj' : (n : ℝ) + 2 ≤ j + 1 := by
      have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hj
      linarith
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg]; gcongr)]
    calc 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
          field_simp; ring
      _ ≤ 1 / ((n : ℝ) + 1) - 1 / ((j : ℝ) + 1) := by gcongr

/-- The points `1 / (n + 1)` are isolated in `K`. -/
theorem eventually_eq_one_div (n : ℕ) :
    ∀ᶠ y in 𝓝[K] (1 / ((n : ℝ) + 1)), y = 1 / ((n : ℝ) + 1) := by
  refine Metric.mem_nhdsWithin_iff.2 ⟨1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)), by positivity,
    fun y ⟨hy, hyK⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rcases hyK with rfl | ⟨j, rfl⟩
  · refine absurd hy (not_lt.2 ?_)
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    gcongr
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · by_cases hjn : j = n
    · rw [hjn]; rfl
    · exact absurd hy (not_lt.2 (le_abs_one_div_sub_one_div hjn))

/-- `oscJet` satisfies Whitney's remainder condition pointwise: at each `x ∈ K`, the remainders
are `o(‖y - x‖ ^ (1 - k))` as `y → x` in `K`. -/
theorem isLittleO_nhdsWithin_oscJet {x : ℝ} (hx : x ∈ K) {k : ℕ} (hk : k ≤ 1) :
    (fun y ↦ oscJet y k - iteratedFDeriv ℝ k
      (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • oscJet x j) (1 + 1)) (y - x))
      =o[𝓝[K] x] fun y ↦ ‖y - x‖ ^ (1 - k) := by
  interval_cases k
  · simp only [remainder_oscJet_zero]
    refine Asymptotics.IsLittleO.of_norm_left ?_
    simp only [ContinuousMultilinearMap.uncurry0_norm]
    refine Asymptotics.IsLittleO.norm_left ?_
    rcases hx with rfl | ⟨n, rfl⟩
    · refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hc)] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      have h0 : osc 0 = 0 := by simp [osc]
      rw [h0, sub_zero, sub_zero, pow_one, Real.norm_eq_abs, norm_norm, Real.norm_eq_abs]
      calc |osc y| ≤ y ^ 2 := abs_osc_le y
        _ = |y| * |y| := by rw [sq, abs_mul_abs_self]
        _ ≤ c * |y| := by gcongr
    · refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_eq_one_div n] with y hy
      rw [hy, sub_self]
  · simp only [remainder_oscJet_one]
    exact Asymptotics.isLittleO_zero _ _

/-- `oscJet` is continuous, symmetric and satisfies the remainder condition pointwise on `K`
(`isLittleO_nhdsWithin_oscJet`), but it is not a Whitney jet: the uniformity on compacts in
`HasWhitneyJetOn` is forced. Along the pairs `1 / (n + 2)`, `1 / (n + 1)` the remainder of order
zero is at least the distance. -/
theorem not_hasWhitneyJetOn_oscJet : ¬ HasWhitneyJetOn ((1 : ℕ) : ℕ∞) oscJet K := fun h ↦ by
  obtain ⟨δ, hδ, hδK⟩ := isLittleO_uniformity_inf_principal_prod_iff.1
    (h.isLittleO 1 le_rfl 0 (Nat.zero_le 1) K subset_rfl isCompact_K) (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set x : ℝ := 1 / (((n + 1 : ℕ) : ℝ) + 1) with hx
  set y : ℝ := 1 / ((n : ℝ) + 1) with hy
  have hxK : x ∈ K := mem_insert_of_mem 0 (mem_range_self (n + 1))
  have hyK : y ∈ K := mem_insert_of_mem 0 (mem_range_self n)
  have hx0 : 0 < x := by positivity
  have hxy : x < y := by
    rw [hx, hy]
    gcongr
    linarith
  have hxyδ : dist x y < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hxy)]
    linarith
  have hyx : y - x = x * y := by
    rw [hx, hy]
    push_cast
    field_simp
    ring
  have key := hδK x hxK y hyK hxyδ
  rw [remainder_oscJet_zero, ContinuousMultilinearMap.uncurry0_norm, Real.norm_eq_abs, hx, hy,
    osc_one_div, osc_one_div, ← hx, ← hy, norm_pow, norm_norm, Real.norm_eq_abs,
    abs_of_pos (sub_pos.2 hxy)] at key
  have hsign : y ^ 2 * (-1) ^ (n + 1) - x ^ 2 * (-1) ^ (n + 1 + 1) =
      (-1) ^ (n + 1) * (y ^ 2 + x ^ 2) := by ring
  rw [hsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity)] at key
  simp only [Nat.sub_zero, pow_one] at key
  nlinarith

/-- No `C¹` map has the jet `(osc, 0)` on `K`, although that jet satisfies Whitney's conditions
pointwise. -/
theorem not_exists_contDiff_oscJet :
    ¬ ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ ∀ x ∈ K, ∀ k ≤ 1, iteratedFDeriv ℝ k G x = oscJet x k :=
  fun ⟨G, hG, hGp⟩ ↦ not_hasWhitneyJetOn_oscJet ((hasWhitneyJetOn_iff_exists_contDiff isClosed_K).2
    ⟨G, hG, fun x hx k hk ↦ hGp x hx k (by exact_mod_cast hk)⟩)

end Counterexample.WhitneyJet
