/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.CausalEngine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# The hypotheses of push-up and of O'Neill's Lemma 14.6 are forced

**Causal plainness.** Push-up (`ConeStructure.ChronoLT.trans_causalLE`, O'Neill, Corollary 14.1)
assumes causal plainness, and nothing else. On the plane (time first), take Minkowski's cone off the
line `t = 0` and the empty cone on it. The cones are blunt and convex, and the open cones form an
open subset of the tangent bundle, so they are the timelike cones. A causal curve crosses the line
in a null set of parameters, while a timelike curve has a timelike velocity at every parameter and
never meets the line. So `(-2, 0) ≪ (-1, 0) ≤ (1, 0)` and `(-2, 0) ≪ (1, 0)`
fails: the half-plane `t > 0` is a causal bubble of every point below the line. The future
horismos of `(-1, 0)` is not achronal either.

**Accumulation.** O'Neill's Lemma 14.6 (1) assumes that every point is a limit of its
chronological past. The empty cone structure is causally plain, its open cones form an open set,
and `int J⁺(M) = M` while `I⁺(M) = ∅`. The same cone structure falsifies Lemma 14.6 (2).

**The converse of push-up.** Causal plainness follows from push-up only when every point is a limit
of its chronological future and past (`ConeStructure.isCausallyPlain_iff_trans`). The ray `x = 0`,
`t > 0` has causal curves and no timelike curve, so push-up holds vacuously and plainness fails.

## Main statements

* `Counterexample.CausalBubble.isOpen_interiorTotalSet`, `not_isCausallyPlain`,
  `not_chronoLT_trans_causalLE`, `not_causalLE_trans_chronoLT`,
  `not_isAchronal_horismosFuture`.
* `Counterexample.CausalBubble.bot_interior_causalFuture_ne`,
  `Counterexample.CausalBubble.bot_not_causalFuture_subset_closure`.
* `Counterexample.CausalBubble.ray_not_isCausallyPlain`, `Counterexample.CausalBubble.ray_pushUp`.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure CausalEngineTest MeasureTheory
open scoped Manifold Topology

namespace Counterexample.CausalBubble

open scoped Classical in
/-- Minkowski's cone off the line `t = 0`, the empty cone on it. -/
noncomputable def cones (x : ℝ × ℝ) : ConvexCone ℝ (ℝ × ℝ) :=
  if x.1 = 0 then ⊥ else minkowskiCone

theorem cones_blunt (x : ℝ × ℝ) : (cones x).Blunt := by
  by_cases h : x.1 = 0
  · rw [cones, ite_eq_left h]
    exact ConvexCone.notMem_bot
  · rw [cones, ite_eq_right h]
    exact minkowskiCone_blunt

/-- The cone structure with a barrier on the line `t = 0`. -/
noncomputable def barrier : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone := cones
  blunt := cones_blunt

theorem barrier_cone_of_eq {x : ℝ × ℝ} (hx : x.1 = 0) : barrier.cone x = ⊥ :=
  ite_eq_left hx

theorem barrier_cone_of_ne {x : ℝ × ℝ} (hx : x.1 ≠ 0) : barrier.cone x = minkowskiCone :=
  ite_eq_right hx

theorem mem_interiorTotalSet_iff (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    v ∈ barrier.interiorTotalSet ↔
      v.1.1 ≠ 0 ∧ v.2 ∈ interior (minkowskiCone : Set (ℝ × ℝ)) := by
  by_cases h : v.1.1 = 0
  · rw [mem_interiorTotalSet, barrier_cone_of_eq h, ConvexCone.coe_bot, interior_empty]
    exact ⟨fun hv ↦ (notMem_empty _ hv).elim, fun hv ↦ (hv.1 h).elim⟩
  · rw [mem_interiorTotalSet, barrier_cone_of_ne h]
    exact ⟨fun hv ↦ ⟨h, hv⟩, fun hv ↦ hv.2⟩

/-- The open cones of `barrier` form an open subset of the tangent bundle. -/
theorem isOpen_interiorTotalSet : IsOpen barrier.interiorTotalSet := by
  have h : barrier.interiorTotalSet = tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹'
      ({x : ℝ × ℝ | x.1 ≠ 0} ×ˢ interior (minkowskiCone : Set (ℝ × ℝ))) := by
    ext v
    exact mem_interiorTotalSet_iff v
  rw [h]
  exact ((isOpen_ne_fun continuous_fst continuous_const).prod isOpen_interior).preimage
    (tangentBundleModelSpaceHomeomorph _).continuous

/-- A vertical segment is causal: it meets the barrier at most once. -/
theorem causalPrec_vertical {a b : ℝ} (hab : a < b) : barrier.CausalPrec (a, 0) (b, 0) := by
  have hL : LipschitzWith ‖((b, 0) : ℝ × ℝ) - (a, 0)‖₊
      fun t : ℝ ↦ ((a, 0) : ℝ × ℝ) + t • (((b, 0) : ℝ × ℝ) - (a, 0)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
  have hnull : volume {t : ℝ | a + t * (b - a) = 0} = 0 := by
    refine measure_mono_null (fun t (ht : a + t * (b - a) = 0) ↦ ?_)
      (measure_singleton (-a / (b - a)))
    rw [mem_singleton_iff, eq_div_iff (sub_pos.2 hab).ne']
    linarith
  have hK : ((b, 0) : ℝ × ℝ) - (a, 0) ∈ minkowskiCone := by
    simp [minkowskiCone, hab.le, hab]
  refine ⟨fun t ↦ ((a, 0) : ℝ × ℝ) + t • (((b, 0) : ℝ × ℝ) - (a, 0)),
    barrier.isCausalCurveOn_iff.2 ⟨ordConnected_Icc,
      isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2 hL.locallyLipschitz.locallyLipschitzOn,
      ?_⟩, by simp, by simp⟩
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with t ht
  have hne : (((a, 0) : ℝ × ℝ) + t • (((b, 0) : ℝ × ℝ) - (a, 0))).1 ≠ 0 := by
    simpa using ht
  refine ⟨(hasDerivAt_add_smul_sub _ _ t).differentiableAt.mdifferentiableAt, ?_⟩
  simp only [barrier_cone_of_ne hne]
  rw [velocity_model_space, (hasDerivAt_add_smul_sub _ _ t).deriv]
  exact hK

/-- A vertical segment that avoids the barrier is timelike. -/
theorem chronoLT_vertical {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∉ Icc a b) :
    barrier.ChronoLT (a, 0) (b, 0) := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1
      fun t : ℝ ↦ ((a, 0) : ℝ × ℝ) + t • (((b, 0) : ℝ × ℝ) - (a, 0)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine ⟨_, IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hs.contMDiffOn le_rfl
    fun _ _ _ hsub t ht ↦ ?_, by simp, by simp⟩
  have ht' := hsub ht
  have hne : (((a, 0) : ℝ × ℝ) + t • (((b, 0) : ℝ × ℝ) - (a, 0))).1 ≠ 0 := fun h ↦ h0 ⟨by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at h
    nlinarith [ht'.1, ht'.2], by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at h
    nlinarith [ht'.1, ht'.2]⟩
  simp only [barrier.timelike_cone_eq_interior isOpen_interiorTotalSet, barrier_cone_of_ne hne]
  rw [velocityWithin_model_space, (hasDerivAt_add_smul_sub _ _ t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht')]
  exact mem_interior_minkowskiCone (v := ((b, 0) : ℝ × ℝ) - (a, 0)) (by simp [hab])

/-- No timelike curve crosses the barrier. -/
theorem not_chronoLT_of_neg_of_pos {p q : ℝ × ℝ} (hp : p.1 < 0) (hq : 0 < q.1) :
    ¬ barrier.ChronoLT p q := by
  rintro ⟨γ, hγ, rfl, rfl⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one
    (continuous_fst.comp_continuousOn hγ.continuousOn) ⟨hp.le, hq.le⟩
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1 fun h ↦ by
    subst h
    exact hp.ne hs0
  have h := (chronoLT_of_isTimelikeCurveOn (hγ.mono (Icc_subset_Icc_right hs.2)
    ordConnected_Icc) hs₀).nonempty_timelike_cone_right
  rw [barrier.timelike_cone_eq_interior isOpen_interiorTotalSet, barrier_cone_of_eq hs0] at h
  simp at h

/-- **Push-up fails**: `(-2, 0) ≪ (-1, 0) ≤ (1, 0)`, and `(-2, 0) ≪ (1, 0)` fails. -/
theorem not_chronoLT_trans_causalLE :
    barrier.ChronoLT (-2, 0) (-1, 0) ∧ barrier.CausalLE (-1, 0) (1, 0) ∧
      ¬ barrier.ChronoLT (-2, 0) (1, 0) :=
  ⟨chronoLT_vertical (by norm_num) fun h ↦ by linarith [h.2],
    (causalPrec_vertical (by norm_num)).causalLE,
    not_chronoLT_of_neg_of_pos (by norm_num) (by norm_num)⟩

/-- **Push-up fails** in the other order: `(-1, 0) ≤ (1, 0) ≪ (2, 0)`, and `(-1, 0) ≪ (2, 0)`
fails. -/
theorem not_causalLE_trans_chronoLT :
    barrier.CausalLE (-1, 0) (1, 0) ∧ barrier.ChronoLT (1, 0) (2, 0) ∧
      ¬ barrier.ChronoLT (-1, 0) (2, 0) :=
  ⟨(causalPrec_vertical (by norm_num)).causalLE,
    chronoLT_vertical (by norm_num) fun h ↦ by linarith [h.1],
    not_chronoLT_of_neg_of_pos (by norm_num) (by norm_num)⟩

/-- The barrier is not causally plain: push-up would hold. -/
theorem not_isCausallyPlain : ¬ barrier.IsCausallyPlain := fun hP ↦
  not_chronoLT_trans_causalLE.2.2 (not_chronoLT_trans_causalLE.1.trans_causalLE hP
    not_chronoLT_trans_causalLE.2.1)

/-- The future horismos of `(-1, 0)` contains `(1, 0) ≪ (2, 0)`. -/
theorem not_isAchronal_horismosFuture :
    ¬ barrier.IsAchronal (barrier.horismosFuture {(-1, 0)}) := by
  have hmem : ∀ b : ℝ, 0 < b → ((b, 0) : ℝ × ℝ) ∈ barrier.horismosFuture {(-1, 0)} :=
    fun b hb ↦ barrier.mem_horismosFuture_singleton.2
      ⟨(causalPrec_vertical (by linarith)).causalLE, not_chronoLT_of_neg_of_pos (by norm_num) hb⟩
  exact fun h ↦ h _ (hmem 1 one_pos) _ (hmem 2 two_pos)
    (chronoLT_vertical one_lt_two fun h0 ↦ by linarith [h0.1])

/-! ### Accumulation -/

/-- The empty cone structure on the plane. -/
noncomputable abbrev empty : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := ⊥

theorem empty_isOpen_interiorTotalSet : IsOpen empty.interiorTotalSet := by
  rw [interiorTotalSet_bot]
  exact isOpen_empty

/-- O'Neill's Lemma 14.6 (1) fails without the accumulation of chronological pasts: for the empty
cone structure, which is causally plain with open cones forming an open set,
`int J⁺(M) = M ≠ ∅ = I⁺(M)`. -/
theorem bot_interior_causalFuture_ne :
    interior (empty.causalFuture univ) ≠ empty.chronoFuture univ := by
  rw [causalFuture_univ, interior_univ]
  intro h
  obtain ⟨p, -, hp⟩ : (0 : ℝ × ℝ) ∈ empty.chronoFuture univ := by
    rw [← h]
    exact mem_univ _
  exact not_chronoLT_bot hp

/-- O'Neill's Lemma 14.6 (2) fails without the accumulation of chronological futures. -/
theorem bot_not_causalFuture_subset_closure :
    ¬ empty.causalFuture {0} ⊆ closure (empty.chronoFuture {0}) := by
  intro h
  have h0 := h (empty.subset_causalFuture _ (mem_singleton (0 : ℝ × ℝ)))
  have he : empty.chronoFuture {0} = ∅ :=
    eq_empty_of_forall_notMem fun _ hq ↦ not_chronoLT_bot (empty.mem_chronoFuture_singleton.1 hq)
  rw [he, closure_empty] at h0
  exact h0

theorem empty_isCausallyPlain : empty.IsCausallyPlain :=
  isCausallyPlain_bot

/-! ### The converse of push-up -/

theorem ray_isOpen_interiorTotalSet : IsOpen ray.interiorTotalSet := by
  have h : ray.interiorTotalSet = ∅ :=
    eq_empty_of_forall_notMem fun v hv ↦ by
      rw [mem_interiorTotalSet] at hv
      exact (interior_rayCone.subset hv : v.2 ∈ (∅ : Set (ℝ × ℝ)))
  rw [h]
  exact isOpen_empty

/-- Push-up holds vacuously for the ray: it has no timelike curve. -/
theorem ray_pushUp :
    (∀ ⦃p q r⦄, ray.ChronoLT p q → ray.CausalLE q r → ray.ChronoLT p r) ∧
      ∀ ⦃p q r⦄, ray.CausalLE p q → ray.ChronoLT q r → ray.ChronoLT p r :=
  ⟨fun _ _ _ h ↦ (ray_not_chronoLT _ _ h).elim, fun _ _ _ _ h ↦ (ray_not_chronoLT _ _ h).elim⟩

/-- The ray is not causally plain: `(0, 0) < (1, 0)` and `I⁺((0, 0))` is empty. -/
theorem ray_not_isCausallyPlain : ¬ ray.IsCausallyPlain := by
  intro hP
  have h := hP.mem_closure_chronoFuture ray_causalPrec
  have he : ray.chronoFuture {((0, 0) : ℝ × ℝ)} = ∅ :=
    eq_empty_of_forall_notMem fun _ hq ↦ ray_not_chronoLT _ _ (ray.mem_chronoFuture_singleton.1 hq)
  rw [he, closure_empty] at h
  exact h

end Counterexample.CausalBubble
