/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.Projection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Projection along a nonunique timelike flow

For the bounded signed square-root drift, distinct trajectories can leave the axis.
Backward uniqueness follows from monotonicity of the drift. Thus two events on the
same time slice must project to one point, regardless of the choices made in the
maximal curve. This contradicts injectivity on achronal sets.

## Main statements

* `no_injective_projection` isolates the field regularity in
  `IsCauchyHypersurface.exists_projection`.
-/

@[expose] public noncomputable section

open Set Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold

namespace Counterexample.Projection

/-- The signed square root clipped at ±1/2, using `Real.sqrt`'s zero value on negatives. -/
def drift (x : ℝ) : ℝ := min (Real.sqrt x) (1 / 2) - min (Real.sqrt (-x)) (1 / 2)

/-- The drift equals the signed and truncated absolute square root. -/
theorem drift_eq (x : ℝ) : drift x = Real.sign x * min (Real.sqrt |x|) (1 / 2) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [drift, Real.sign_of_neg h, abs_of_neg h, Real.sqrt_eq_zero_of_nonpos h.le,
      min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), zero_sub, neg_one_mul]
  · simp [drift]
  · rw [drift, Real.sign_of_pos h, abs_of_pos h, Real.sqrt_eq_zero_of_nonpos
      (neg_nonpos.mpr h.le), min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero, one_mul]

/-- The drift is monotone, so distinct solutions can only separate in forward time. -/
theorem monotone_drift : Monotone drift := fun _ _ h ↦
  sub_le_sub (min_le_min_right _ (Real.sqrt_le_sqrt h))
    (min_le_min_right _ (Real.sqrt_le_sqrt (neg_le_neg h)))

/-- The continuous field with unit time component and spatial velocity `drift`. -/
def peano (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := ((1, drift p.2) : ℝ × ℝ)

/-- The drift has magnitude at most one half, so the field is timelike. -/
theorem timelike_peano (p : ℝ × ℝ) : peano p ∈ minkowski.timelike.cone p := by
  rw [← SetLike.mem_coe, minkowski, coe_const_timelike_cone]
  apply mem_interior_minkowskiCone
  suffices |drift p.2| < 1 from this
  have hb (x : ℝ) : 0 ≤ min (Real.sqrt x) (1 / 2) ∧ min (Real.sqrt x) (1 / 2) ≤ 1 / 2 :=
    ⟨le_min (Real.sqrt_nonneg _) (by norm_num), min_le_right _ _⟩
  unfold drift
  rw [abs_lt]
  constructor <;> linarith [hb p.2, hb (-p.2)]

/-- Backward uniqueness for a nondecreasing scalar drift. -/
theorem backward_unique {b : ℝ → ℝ} (hb : Monotone b) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt u (b (u t)) (Icc (-1) 0) t)
    (hv : ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt v (b (v t)) (Icc (-1) 0) t)
    (he : u 0 = v 0) : u (-1) = v (-1) := by
  have hd (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) := ((hu t ht).sub (hv t ht)).fun_pow 2
  have hm : MonotoneOn (fun t ↦ (u t - v t) ^ 2) (Icc (-1 : ℝ) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t _ ↦ ?_
    norm_num
    rcases le_total (u t) (v t) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hb h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hb h))]
  have h₀ : (-1 : ℝ) ≤ 0 := by norm_num
  have hh := hm (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀)
    h₀
  simp only [he, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))

/-- The two relevant spatial trajectories over the last unit of time are the axis and
the parabola leaving it at time zero. -/
theorem peano_arc {y : ℝ} (hy : y = 0 ∨ y = 1 / 4) :
    ∃ z : ℝ → ℝ, z (-1) = 0 ∧ z 0 = y ∧
      ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt z (drift (z t)) (Icc (-1) 0) t := by
  rcases hy with rfl | rfl
  · exact ⟨fun _ ↦ 0, rfl, rfl, fun t _ ↦ by
      simpa [drift] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc (-1) 0)⟩
  refine ⟨fun t ↦ ((t + 1) / 2) ^ 2, by norm_num, by norm_num, fun t ht ↦ ?_⟩
  have h : drift (((t + 1) / 2) ^ 2) = (t + 1) / 2 := by
    rw [drift, Real.sqrt_sq (by linarith [ht.1]), Real.sqrt_eq_zero_of_nonpos
      (neg_nonpos.mpr (sq_nonneg _)), min_eq_left (by linarith [ht.2]),
      min_eq_left (by norm_num), sub_zero]
  rw [h]
  convert ((((hasDerivAt_id' t).add_const 1).div_const 2).fun_pow 2).hasDerivWithinAt using 1
  norm_num
  ring

/-- Every realization of a hit of the zero slice from either test event hits the origin. -/
theorem hit_origin {y t : ℝ} (hy : y = 0 ∨ y = 1 / 4)
    (ht : t ∈ maximalIntegralCurveDomain peano (1, y))
    (hh : maximalIntegralCurve peano (1, y) t ∈ slice) :
    maximalIntegralCurve peano (1, y) t = (0, 0) := by
  rw [maximalIntegralCurve, dite_eq_left ht] at hh ⊢
  let γ := ht.choose
  obtain ⟨s, hs, h₀, hts, he, hγ⟩ := ht.choose_spec
  have hder (r : ℝ) (hr : r ∈ s) :
      HasDerivWithinAt γ (1, drift (γ r).2) s r :=
    hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hγ r hr))
  have htime (r : ℝ) (hr : r ∈ s) : HasDerivWithinAt (fun a ↦ (γ a).1) 1 s r :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r (hder r hr)
  have he' : γ 0 = (1, y) := he
  have hh' : (γ t).1 = 0 := hh
  have ht' : t = -1 := by
    have h := hs.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun r hr ↦ (htime r hr).hasFDerivWithinAt) (C := 0)
      (φ := ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (fun _ _ ↦ by simp) h₀ hts
    simp [he', hh', Real.norm_eq_abs] at h
    linarith
  have hi : Icc (-1 : ℝ) 0 ⊆ s :=
    (isPreconnected_iff_ordConnected.mp hs).out (ht' ▸ hts) h₀
  obtain ⟨z, hz, hz', hd⟩ := peano_arc hy
  have hv (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 0) :
      HasDerivWithinAt (fun a ↦ (γ a).2) (drift (γ r).2) (Icc (-1) 0) r :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r
      (hder r (hi hr))).mono hi
  have hf : (γ (-1)).2 = 0 :=
    (backward_unique monotone_drift hv hd (by rw [he', hz'])).trans hz
  exact Prod.ext hh' (ht'.symm ▸ hf : (γ t).2 = 0)

/-- The field regularity in `exists_projection` cannot be replaced by continuity.
Both events on the time-one slice would have to project to the same point. -/
theorem no_injective_projection :
    Continuous (T% peano) ∧ IsTangentToBoundary peano ∧
    (∀ p, peano p ∈ minkowski.timelike.cone p) ∧ minkowski.IsCauchyHypersurface slice ∧
    ¬ ∃ π : C(ℝ × ℝ, slice),
      (∀ x, ∃ t ∈ maximalIntegralCurveDomain peano x, maximalIntegralCurve peano x t = π x) ∧
      ∀ A : Set (ℝ × ℝ), minkowski.IsAchronal A → InjOn π A := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ ((1, drift p.2) : ℝ × ℝ)) := by
    unfold drift
    fun_prop
  refine ⟨(tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
    (continuous_id.prodMk hc), isTangentToBoundary_of_boundaryless _,
    timelike_peano, minkowski_isCauchyHypersurface_slice, ?_⟩
  rintro ⟨π, hπ, hi⟩
  have hit {y : ℝ} (hy : y = 0 ∨ y = 1 / 4) : (π (1, y)).val = (0, 0) := by
    obtain ⟨t, ht, he⟩ := hπ (1, y)
    exact he.symm.trans (hit_origin hy ht (he.symm ▸ (π (1, y)).2))
  have ha := isAchronal_slice minkowskiCone_blunt (fun _ hv ↦ hv) 1
  have he : ((1, 0) : ℝ × ℝ) = (1, 1 / 4) :=
    hi _ ha rfl rfl (Subtype.ext ((hit (Or.inl rfl)).trans (hit (Or.inr rfl)).symm))
  norm_num at he

/-- The Peano field fails precisely the regularity assumption of the projection theorem. -/
theorem not_contMDiff_peano :
    ¬ ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1 (T% peano) := by
  intro hv
  obtain ⟨_, hb, ht, hS, h⟩ := no_injective_projection
  obtain ⟨π, _, _, hπ, _, hi, _⟩ := hS.exists_projection hv hb ht
  exact h ⟨π, hπ, hi⟩

end Counterexample.Projection
