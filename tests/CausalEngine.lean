/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# The causal engine on constant cone structures of the plane

Witnesses that the objects of the causal engine are inhabited and not degenerate, on constant cone
structures of `ℝ²` (time first, then space):

* Minkowski's future cone `|x| ≤ t`, `t > 0`, is a continuous cone structure, and its
  chronological futures are open, as for every cone structure; `(0, 0) ≪ (1, 0)` along a timelike
  segment and `(0, 0) < (1, 1)` along a null one. Reversal swaps them.
* The ray `x = 0`, `t > 0` is a blunt convex cone with empty interior. Its cone structure has
  causal curves and no timelike curve, so `(0, 0)` and `(1, 0)` are in the horismos: `I ≠ J`.
* Minkowski's cone structure is causally plain, so push-up holds: `(0, 0) ≪ (1, 0) ≤ (2, 1)` gives
  `(0, 0) ≪ (2, 1)`, and the null ray from the origin is in the future horismos of the origin.

## Main statements

* `CausalEngineTest.minkowski_isContinuous`, `CausalEngineTest.minkowski_chronoLT`,
  `CausalEngineTest.minkowski_causalPrec`, `CausalEngineTest.minkowski_reverse_chronoLT`.
* `CausalEngineTest.ray_not_chronoLT`, `CausalEngineTest.ray_horismos`.
* `CausalEngineTest.minkowski_isCausallyPlain`, `CausalEngineTest.minkowski_pushUp`,
  `CausalEngineTest.minkowski_not_chronoLT_null`, `CausalEngineTest.minkowski_mem_horismosFuture`.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure
open scoped Manifold Topology

namespace CausalEngineTest

/-- Minkowski's future causal cone `|x| ≤ t`, `t > 0`, in the plane. -/
def minkowskiCone : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | |v.2| ≤ v.1 ∧ 0 < v.1}
  smul_mem' c hc v hv := ⟨by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hv.1 hc.le,
    by simpa using mul_pos hc hv.2⟩
  add_mem' v hv w hw := ⟨(abs_add_le _ _).trans (add_le_add hv.1 hw.1), add_pos hv.2 hw.2⟩

theorem minkowskiCone_blunt : minkowskiCone.Blunt := fun h ↦ lt_irrefl (0 : ℝ) h.2

/-- The closed Minkowski cone `|x| ≤ t`. -/
theorem insert_zero_minkowskiCone :
    insert 0 (minkowskiCone : Set (ℝ × ℝ)) = {v | |v.2| ≤ v.1} := by
  ext ⟨t, x⟩
  simp only [mem_insert_iff, Prod.mk_eq_zero, SetLike.mem_coe, minkowskiCone, ConvexCone.mem_mk,
    mem_ofPred_eq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨h, -⟩)
    · simp
    · exact h
  · intro h
    rcases ((abs_nonneg x).trans h).eq_or_lt with ht | ht
    · exact Or.inl ⟨ht.symm, abs_nonpos_iff.1 (by rw [ht]; exact h)⟩
    · exact Or.inr ⟨h, ht⟩

/-- The open Minkowski cone `|x| < t` lies in the interior. -/
theorem mem_interior_minkowskiCone {v : ℝ × ℝ} (hv : |v.2| < v.1) :
    v ∈ interior (minkowskiCone : Set (ℝ × ℝ)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(v.1 - |v.2|) / 2, by linarith, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hw
  obtain ⟨h₁, h₂⟩ := hw
  have h₃ := abs_sub_abs_le_abs_sub w.2 v.2
  have h₄ : 0 ≤ |v.2| := abs_nonneg _
  rw [abs_lt] at h₁
  exact ⟨by linarith, by linarith⟩

/-- Two-dimensional Minkowski causality. -/
noncomputable def minkowski : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  const minkowskiCone minkowskiCone_blunt

theorem minkowski_isContinuous : minkowski.IsContinuous :=
  const_isContinuous _ (by
    rw [insert_zero_minkowskiCone]
    exact isClosed_le (continuous_abs.comp continuous_snd) continuous_fst)
    ⟨(1, 0), mem_interior_minkowskiCone (by norm_num)⟩

/-- Chronological futures in Minkowski space are open. -/
theorem minkowski_isOpen_chronoFuture (A : Set (ℝ × ℝ)) : IsOpen (minkowski.chronoFuture A) :=
  minkowski.isOpen_chronoFuture A

theorem minkowski_chronoLT : minkowski.ChronoLT (0, 0) (1, 0) :=
  const_chronoLT _ (by simpa using mem_interior_minkowskiCone (v := (1, 0)) (by norm_num))

/-- A null segment is causal. -/
theorem minkowski_causalPrec : minkowski.CausalPrec (0, 0) (1, 1) :=
  const_causalPrec _ (by simp [minkowskiCone])

theorem minkowski_reverse_chronoLT : minkowski.reverse.ChronoLT (1, 0) (0, 0) :=
  minkowski.reverse_chronoLT_iff.2 minkowski_chronoLT

/-- The ray `x = 0`, `t > 0`. -/
def rayCone : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | v.2 = 0 ∧ 0 < v.1}
  smul_mem' c hc v hv := ⟨by simp [hv.1], by simpa using mul_pos hc hv.2⟩
  add_mem' v hv w hw := ⟨by simp [hv.1, hw.1], add_pos hv.2 hw.2⟩

theorem rayCone_blunt : rayCone.Blunt := fun h ↦ lt_irrefl (0 : ℝ) h.2

/-- The ray has empty interior in the plane. -/
theorem interior_rayCone : interior (rayCone : Set (ℝ × ℝ)) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv
  obtain ⟨ε, hε, hball⟩ := hv
  have hw : (v.1, v.2 + ε / 2) ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only
    rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact max_lt hε (half_lt_self hε)
  have h₁ : v.2 = 0 := (hball (Metric.mem_ball_self hε)).1
  have h₂ : v.2 + ε / 2 = 0 := (hball hw).1
  linarith

/-- The cone structure of the ray. -/
noncomputable def ray : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := const rayCone rayCone_blunt

/-- No timelike curve: every timelike curve ends with a timelike velocity, and the timelike cones
of a constant cone structure are the interior of its cone. -/
theorem ray_not_chronoLT (p q : ℝ × ℝ) : ¬ ray.ChronoLT p q := fun h ↦ by
  obtain ⟨v, hv⟩ := h.nonempty_timelike_cone_right
  rw [ray, coe_const_timelike_cone, interior_rayCone] at hv
  exact hv

theorem ray_causalPrec : ray.CausalPrec (0, 0) (1, 0) :=
  const_causalPrec _ (by simp [rayCone])

/-- `(0, 0)` and `(1, 0)` are in the horismos of the ray: `I ≠ J`. -/
theorem ray_horismos : ray.Horismos (0, 0) (1, 0) :=
  ⟨ray_causalPrec.causalLE, ray_not_chronoLT _ _⟩

/-- Minkowski space is causally plain. -/
theorem minkowski_isCausallyPlain : minkowski.IsCausallyPlain :=
  const_isCausallyPlain _ ⟨(1, 0), mem_interior_minkowskiCone (by norm_num)⟩

/-- Push-up in Minkowski space: `(0, 0) ≪ (1, 0) ≤ (2, 1)`, so `(0, 0) ≪ (2, 1)`. -/
theorem minkowski_pushUp : minkowski.ChronoLT (0, 0) (2, 1) :=
  minkowski_chronoLT.trans_causalLE minkowski_isCausallyPlain
    (const_causalPrec _ (by norm_num [minkowskiCone])).causalLE

/-- The null vector `(1, 1)` is not chronological: otherwise, `≪` being open, a spacelike vector
would be causal. -/
theorem minkowski_not_chronoLT_null : ¬ minkowski.ChronoLT (0, 0) (1, 1) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (minkowski_isOpen_chronoFuture {(0, 0)}) _
    (minkowski.mem_chronoFuture_singleton.2 h)
  have hq : ((1, 1 + ε / 2) : ℝ × ℝ) ∈ minkowski.chronoFuture {(0, 0)} := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only
    rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact max_lt hε (half_lt_self hε))
  have hcl : closure (minkowskiCone : Set (ℝ × ℝ)) ⊆ {v | |v.2| ≤ v.1} :=
    closure_minimal (fun _ hv ↦ hv.1)
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst)
  have hle := hcl (const_sub_mem_closure_of_causalPrec _
    (minkowski.mem_chronoFuture_singleton.1 hq).causalPrec)
  simp only [mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, sub_zero] at hle
  linarith [le_abs_self (1 + ε / 2)]

/-- `(1, 1)` is on the null cone of the origin: in its causal future and not in its chronological
future. -/
theorem minkowski_mem_horismosFuture : ((1, 1) : ℝ × ℝ) ∈ minkowski.horismosFuture {(0, 0)} :=
  minkowski.mem_horismosFuture_singleton.2
    ⟨minkowski_causalPrec.causalLE, minkowski_not_chronoLT_null⟩

end CausalEngineTest
