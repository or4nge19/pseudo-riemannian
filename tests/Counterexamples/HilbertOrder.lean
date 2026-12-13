/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# A causally simple Hilbert space without strong causality

On real `ℓ²` let the zeroth coordinate measure time and permit speed `n+1` in the
`(n+1)`st coordinate. The translation-invariant order is closed and antisymmetric.
Intervals with endpoints tending to zero nevertheless contain unit vectors.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure
open scoped Manifold Topology

noncomputable section

namespace Counterexample.HilbertOrder

local notation "E" => lp (fun _ : ℕ ↦ ℝ) 2

/-- Coordinatewise speed bounds with increasing weights. -/
def speed (v : E) : Prop := ∀ n : ℕ, |v (n + 1)| ≤ (n + 1 : ℝ) * v 0

/-- The nonzero cone. -/
def cone : ConvexCone ℝ E where
  carrier := {v | 0 < v 0 ∧ speed v}
  smul_mem' := fun a ha v hv ↦ by
    refine ⟨mul_pos ha hv.1, fun n ↦ ?_⟩
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.2 n) ha.le
  add_mem' := fun u hu v hv ↦ by
    refine ⟨add_pos hu.1 hv.1, fun n ↦ ?_⟩
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hu.2 n) (hv.2 n))

/-- The vertex is excluded by strict increase in time. -/
theorem blunt : cone.Blunt := fun h ↦ (lt_irrefl (0 : ℝ)) h.1

/-- The constant cone structure on the Hilbert space modelled over itself. -/
def future : ConeStructure 𝓘(ℝ, E) E := Manifold.ConeStructure.const cone blunt

/-- The speed inequalities cut out a closed set. -/
theorem closed_speed : IsClosed {v | speed v} := by
  have hc (n : ℕ) : Continuous (fun x : E ↦ x n) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous
  refine isClosed_of_closure_subset fun v hv n ↦ ?_
  have hs : {u | speed u} ⊆ {u : E | |u (n + 1)| ≤ (n + 1 : ℝ) * u 0} :=
    fun _ hu ↦ hu n
  exact closure_minimal hs (isClosed_le (hc _).abs (continuous_const.mul (hc _))) hv

/-- Zero speed in time forces every other coordinate to vanish. -/
theorem eq_zero {v : E} (hv : speed v) (ht : v 0 = 0) : v = 0 := by
  apply lp.ext
  funext n
  cases n with
  | zero => exact ht
  | succ n =>
    have h := hv n
    rw [ht, mul_zero] at h
    exact abs_nonpos_iff.mp h

/-- Time is nonnegative on the closed cone. -/
theorem time_nonneg {v : E} (h : speed v) : 0 ≤ v 0 := by
  simpa using (abs_nonneg _).trans (h 0)

/-- The speed bounds characterize the actual causal order. -/
theorem causalLE_iff {p q : E} : future.CausalLE p q ↔ speed (q - p) := by
  rw [future.causalLE_iff]
  constructor
  · rintro (rfl | h)
    · simp [speed]
    exact closure_minimal (s := (cone : Set E)) (fun _ hv ↦ hv.2) closed_speed
      (const_sub_mem_closure_of_causalPrec blunt h)
  intro h
  rcases (time_nonneg h).eq_or_lt with he | ht
  · exact Or.inl (sub_eq_zero.mp (eq_zero h he.symm)).symm
  exact Or.inr (const_causalPrec blunt ⟨ht, h⟩)

/-- The causal order is closed and antisymmetric. -/
theorem simple : future.IsCausallySimple := by
  refine future.isCausallySimple_iff.mpr ⟨?_, ?_⟩
  · refine future.isCausal_iff_antisymm.mpr fun p q h k ↦ ?_
    have hs := causalLE_iff.mp k
    have ht := time_nonneg (causalLE_iff.mp h)
    rw [← neg_sub p q, lp.coeFn_neg, Pi.neg_apply] at ht
    exact sub_eq_zero.mp (eq_zero hs (le_antisymm (neg_nonneg.mp ht) (time_nonneg hs)))
  · simp_rw [causalLE_iff]
    exact closed_speed.preimage (continuous_snd.sub continuous_fst)

/-- Coordinate vector with one specified entry. -/
def axis (i : ℕ) (a : ℝ) : E := lp.single 2 i a

/-- These coordinate inclusions preserve the norm. -/
theorem norm_axis (i : ℕ) (a : ℝ) : ‖axis i a‖ = |a| := by
  unfold axis
  rw [lp.norm_single (by norm_num), Real.norm_eq_abs]

/-- Both legs of the trip via a high coordinate respect all speed bounds. -/
theorem leg {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ (n + 1 : ℝ) * ε)
    {a : ℝ} (ha : |a| = 1) : speed (axis 0 ε + axis (n + 1) a) := by
  intro m
  have he : axis 0 ε (m + 1) = 0 := lp.single_apply_ne _ _ _ (Nat.succ_ne_zero _)
  have he' : axis (n + 1) a 0 = 0 := lp.single_apply_ne _ _ _ (Nat.succ_ne_zero _).symm
  have h₀ : axis 0 ε 0 = ε := lp.single_apply_self _ _ _
  rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, he, he', h₀, add_zero, zero_add]
  by_cases hm : m = n
  · subst m
    rwa [axis, lp.single_apply_self, ha]
  rw [axis, lp.single_apply_ne _ _ _ (by omega), abs_zero]
  positivity

/-- Without local compactness causal simplicity need not give strong causality.
Every neighbourhood of zero admits a causal excursion to the unit sphere. -/
theorem not_strong : ¬ future.IsStronglyCausalOn univ := by
  intro h
  obtain ⟨U, hU, _, hb⟩ := isStronglyCausalAt_iff_causalLE.mp (h 0 (mem_univ _))
    (Metric.ball 0 1) (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 ≤ (n + 1 : ℝ) * ε := by
    have he := (div_lt_iff₀ hε).mp hn
    linarith
  have hx : axis 0 ε ∈ U := hsub (by
    rw [Metric.mem_ball, dist_zero_right, norm_axis, abs_of_pos hε]
    exact half_lt_self hr)
  have hz : -axis 0 ε ∈ U := hsub (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_axis, abs_of_pos hε]
    exact half_lt_self hr)
  have hm := hb _ hz (axis (n + 1) 1) _ hx
    (causalLE_iff.mpr (by rw [sub_neg_eq_add, add_comm]; exact leg hε hn' (by simp)))
    (causalLE_iff.mpr (by
      rw [sub_eq_add_neg, axis, axis, ← lp.single_neg]
      exact leg hε hn' (by simp)))
  rw [Metric.mem_ball, dist_zero_right, norm_axis, abs_one] at hm
  exact (lt_irrefl (1 : ℝ)) hm

/-- This Hilbert space fails the local compactness hypothesis itself. -/
theorem not_locallyCompact : ¬ LocallyCompactSpace E := by
  intro h
  exact not_strong simple.isStronglyCausalOn

end Counterexample.HilbertOrder
