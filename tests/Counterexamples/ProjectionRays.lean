/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.Projection

/-!
# The two rays in the achronality theorem

Keep the Minkowski cones on the positive-time half-plane and make the other cones empty.
Every point at positive time starts an endless vertical ray, but the whole plane still
contains every finite past endpoint. The two points at times one and two on the time
axis give a vacuous Cauchy hypersurface. Reversing the cones exchanges the two hypotheses.

## Main statements

* `missing_past` and `missing_future` separate the two ray hypotheses of
  `IsCauchyHypersurface.isAchronal_of_forall_mem`.
-/

@[expose] public noncomputable section

open Set Filter Manifold Manifold.ConeStructure CausalEngineTest MeasureTheory
open scoped Manifold Topology

namespace Counterexample.Projection

/-- Minkowski cones at positive time and empty cones elsewhere. -/
def positiveTime : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone p := {
    carrier := {v | 0 < p.1 ∧ v ∈ minkowskiCone}
    smul_mem' := fun _ ha _ hv ↦ ⟨hv.1, minkowskiCone.smul_mem ha hv.2⟩
    add_mem' := fun _ hv _ hw ↦ ⟨hv.1, minkowskiCone.add_mem hv.2 hw.2⟩ }
  blunt _ h := minkowskiCone_blunt h.2

/-- The two test events. -/
def events : Set (ℝ × ℝ) := {(1, 0), (2, 0)}

/-- A timelike curve has a past endpoint. Otherwise it visits negative times, where
even the causal cones are empty. -/
theorem positiveTime_not_past {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (h : positiveTime.IsTimelikeCurveOn γ s) : ¬ IsPastInextendibleOn γ s := by
  intro hp
  have hm : minkowski.IsTimelikeCurveOn γ s := h.mono_cone fun _ _ hv ↦ hv.2
  obtain ⟨b, hb, hb'⟩ := exists_fst_lt minkowskiCone_blunt (fun _ hv ↦ hv) hm hp 0
  obtain ⟨a, ha, ha'⟩ := exists_fst_lt minkowskiCone_blunt (fun _ hv ↦ hv) hm hp (γ b).1
  have hlt : StrictMonoOn (fun t ↦ (γ t).1) s :=
    fun _ hu _ hv huv ↦ fst_lt minkowskiCone_blunt (fun _ hv ↦ hv) hm hu hv huv
  have hab : a < b := (hlt.lt_iff_lt ha hb).mp ha'
  have hs := (IsPiecewiseConeCurveOn.ordConnected h).out ha hb
  have : (ae (volume.restrict (Icc a b))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Icc]
    simpa using hab
  obtain ⟨t, ⟨-, ht⟩, htb⟩ := ((h.isCausalCurveOn.mono hs ordConnected_Icc).ae_mem_cone.and
    (ae_restrict_mem measurableSet_Icc)).exists
  exact hb'.not_ge (ht.1.le.trans (hlt.monotoneOn (hs htb) hb htb.2))

/-- The vertical half-line through a positive-time point is timelike. -/
theorem positiveTime_vertical {p : ℝ × ℝ} (hp : 0 < p.1) :
    positiveTime.IsTimelikeCurveOn (fun t : ℝ ↦ p + t • ((1, 0) : ℝ × ℝ)) (Ici 0) := by
  have hd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun t : ℝ ↦ p + t • ((1, 0) : ℝ × ℝ)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Ici hd.contMDiffOn le_rfl
    fun a b hab hsub t ht ↦ ?_
  have hv : HasDerivAt (fun r : ℝ ↦ p + r • ((1, 0) : ℝ × ℝ)) (1, 0) t := by
    simpa using (((hasDerivAt_id' t).smul_const ((1, 0) : ℝ × ℝ)).const_add p)
  rw [velocityWithin_model_space, hv.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hab t ht).mono hsub)]
  apply positiveTime.mem_timelike_cone.mpr
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)
  refine mem_interior.mpr ⟨e ⁻¹' ({q : ℝ × ℝ | 0 < q.1} ×ˢ
    interior (minkowskiCone : Set (ℝ × ℝ))), fun z hz ↦ ⟨hz.1, interior_subset hz.2⟩,
    ((isOpen_lt continuous_const continuous_fst).prod isOpen_interior).preimage e.continuous,
    ?_, dt_mem_interior_minkowskiCone⟩
  suffices 0 < (p + t • ((1, 0) : ℝ × ℝ)).1 from this
  simpa using add_pos_of_pos_of_nonneg hp (hsub ht)

/-- Every event has an unbounded vertical future ray. -/
theorem events_future (p : ℝ × ℝ) (hp : p ∈ events) :
    ∃ σ : ℝ → ℝ × ℝ, ∃ s : Set ℝ, IsLeast s 0 ∧ positiveTime.IsTimelikeCurveOn σ s ∧
      IsFutureInextendibleOn σ s ∧ σ 0 = p := by
  have hpos : 0 < p.1 := by
    rcases (mem_insert_iff.mp hp) with rfl | h
    · norm_num
    · rw [mem_singleton_iff.mp h]
      norm_num
  refine ⟨_, Ici 0, isLeast_Ici, positiveTime_vertical hpos, ?_, by simp⟩
  intro q _ hq
  have he := (continuous_fst.continuousAt.tendsto.comp hq).eventually
    (gt_mem_nhds (lt_add_one q.1))
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop
    (⟨max 0 (q.1 + 1), le_max_left _ _⟩ : Ici (0 : ℝ))).and he).exists
  have ht'' : (p + (t : ℝ) • ((1, 0) : ℝ × ℝ)).1 < q.1 + 1 := ht'
  have hu : p.1 + (t : ℝ) * 1 < q.1 + 1 := ht''
  rw [mul_one] at hu
  exact hu.not_ge ((le_max_right _ _).trans (Subtype.coe_le_coe.2 ht) |>.trans
    (le_add_of_nonneg_left hpos.le))

/-- Without the past ray `hρ`, a Cauchy hypersurface with all the future rays
in `isAchronal_of_forall_mem` need not be achronal. -/
theorem missing_past :
    positiveTime.IsCauchyHypersurface events ∧
    (∀ x ∈ events, ∃ σ : ℝ → ℝ × ℝ, ∃ s : Set ℝ, IsLeast s 0 ∧
      positiveTime.IsTimelikeCurveOn σ s ∧ IsFutureInextendibleOn σ s ∧ σ 0 = x) ∧
    ¬ positiveTime.IsAchronal events := by
  refine ⟨fun _ _ h hp _ ↦ (positiveTime_not_past h hp).elim, events_future,
    fun ha ↦ ?_⟩
  have h := (positiveTime_vertical (p := (1, 0)) one_pos).chronoLT_of_lt
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  have h₁ : positiveTime.ChronoLT (1, 0) (2, 0) := by norm_num [Prod.mk_add_mk] at h; exact h
  exact ha _ (mem_insert _ _) _ (mem_insert_of_mem _ (mem_singleton _)) h₁

/-- Without the future ray `hσ`, the reversed cones give a Cauchy hypersurface with
all the past rays in `isAchronal_of_forall_mem` which is not achronal. -/
theorem missing_future :
    positiveTime.reverse.IsCauchyHypersurface events ∧
    (∀ x ∈ events, ∃ ρ : ℝ → ℝ × ℝ, ∃ s : Set ℝ, IsGreatest s 0 ∧
      positiveTime.reverse.IsTimelikeCurveOn ρ s ∧ IsPastInextendibleOn ρ s ∧ ρ 0 = x) ∧
    ¬ positiveTime.reverse.IsAchronal events := by
  refine ⟨missing_past.1.reverse, ?_, fun h ↦
    missing_past.2.2 (positiveTime.isAchronal_reverse_iff.mp h)⟩
  intro x hx
  obtain ⟨σ, s, hs, hσ, hf, he⟩ := events_future x hx
  exact ⟨_, _, ⟨by simpa using hs.1, fun t ht ↦ neg_nonneg.mp (hs.2 ht)⟩, hσ.comp_neg,
    isPastInextendibleIn_comp_neg_iff.2 hf, by simpa using he⟩

end Counterexample.Projection
