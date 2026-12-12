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
# Whitney's remainder condition is forced beyond continuity of the jet

On the closed set `K = {0} ∪ {1 / (n + 1)}` of the real line, the constant jet `p x = (0, id)`
(value `0`, derivative `1`) has continuous, symmetric terms, but no `C¹` map has it as its jet on
`K`: such a map vanishes on `K`, so its slopes at `0` along `1 / (n + 1)` vanish, while its
derivative at `0` is `1`. By Whitney's theorem (`hasWhitneyJetOn_iff_exists_contDiff`) the
remainder condition must fail: `p` is not a Whitney jet of order one.

## Main statements

* `Counterexample.WhitneyJet.continuousOn_jet`, `Counterexample.WhitneyJet.domDomCongr_jet`: the
  jet is continuous and symmetric.
* `Counterexample.WhitneyJet.not_exists_contDiff`: no `C¹` map has this jet on `K`.
* `Counterexample.WhitneyJet.not_hasWhitneyJetOn`: it is not a Whitney jet of order one.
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
theorem not_hasWhitneyJetOn : ¬ HasWhitneyJetOn ((1 : ℕ) : ℕ∞) jet K := fun h ↦
  not_exists_contDiff ((hasWhitneyJetOn_iff_exists_contDiff isClosed_K).1 h)

end Counterexample.WhitneyJet
