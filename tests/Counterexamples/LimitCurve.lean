/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.CausalEngine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit

/-!
# Falsifiers of the hypotheses of the limit curve theorems

Each falsifier applies a limit curve theorem to a datum on the plane (time first) meeting every
hypothesis but one, and derives `False`; it therefore compiles both that the other hypotheses hold
and that the conclusion fails. The theorems are `ConeStructure.exists_tendsto_isCausalPath`
(O'Neill, Lemma 14.14) and `ConeStructure.exists_tendsto_isCausalPath_or` (Minguzzi, Theorem 2.14);
their decreasing-cone forms specialize to them, so they fail too.

On a constant cone structure inside Minkowski's cone `|x| ≤ t`, a functional positive on the cone
strictly increases along causal curves (`lt_of_isCausalCurveOn`) and time bounds the chord
(`norm_sub_le_of_isCausalCurveOn`). So the structure is strongly causal (`isStronglyCausalAt`) and a
causal ray in a bounded set has a future endpoint (`not_isFutureInextendibleOn`): both alternatives
of Theorem 2.14 fail as soon as no causal curve joins `p` to `q`.

**Closed cones.** Minkowski's open cone `|x| < t` is blunt and convex. The segments from `(0, 0)` to
`(1, 1 - 1 / (n + 1))` are causal, stay in the unit ball and end at points converging to `(1, 1)`;
no causal curve of the open cone joins `(0, 0)` to `(1, 1)`, since `t - x` strictly increases along
it. So the open cone structure is not closed (`not_isClosedConeBundle_openMinkowski`,
`not_isClosedConeBundle_openMinkowski_or`).

**Distinct endpoints.** The segments from `(0, 0)` to `(1 / (n + 1), 0)` of Minkowski's closed cone
shrink to the origin, and there is no causal loop, since `t` strictly increases
(`not_zero_ne_zero`, `not_zero_ne_zero_or`).

## Main statements

* `Counterexample.LimitCurve.not_isClosedConeBundle_openMinkowski`,
  `Counterexample.LimitCurve.not_isClosedConeBundle_openMinkowski_or`: closedness of the cones is
  forced.
* `Counterexample.LimitCurve.not_zero_ne_zero`, `Counterexample.LimitCurve.not_zero_ne_zero_or`:
  `p ≠ q` is forced.
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold Topology

noncomputable section

namespace Counterexample.LimitCurve

/-! ### Constant cones inside Minkowski's -/

section Const

variable {K : ConvexCone ℝ (ℝ × ℝ)} (hK : K.Blunt)

/-- Along a causal curve of a constant cone structure, a functional bounding `c ‖v‖` on the cone
bounds `c` times the chord. -/
theorem mul_norm_sub_le_of_isCausalCurveOn {l : StrongDual ℝ (ℝ × ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ v ∈ K, c * ‖v‖ ≤ l v) {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : (const K hK).IsCausalCurveOn γ (Icc a b)) : c * ‖γ b - γ a‖ ≤ l (γ b - γ a) := by
  simpa [extChartAt_model_space_eq_id] using hγ.mul_norm_sub_le (x := 0) hc (W := univ)
    (by simp [chartAt_self_eq])
    (fun _ _ v hv ↦ by rw [TangentBundle.continuousLinearMapAt_model_space]; exact hl v hv) hab
    (mapsTo_univ _ _)

/-- **Strict increase**: a functional positive on the cone strictly increases along the causal
curves of the constant cone structure. -/
theorem lt_of_isCausalCurveOn {l : StrongDual ℝ (ℝ × ℝ)} (hl : ∀ v ∈ K, 0 < l v)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hγ : (const K hK).IsCausalCurveOn γ (Icc a b)) :
    l (γ a) < l (γ b) := by
  have hmono : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → l (γ s) ≤ l (γ s') := by
    intro s hs s' hs' hss'
    have h := mul_norm_sub_le_of_isCausalCurveOn hK le_rfl
      (fun v hv ↦ by rw [zero_mul]; exact (hl v hv).le) hss'
      (hγ.mono (Icc_subset_Icc hs.1 hs'.2) ordConnected_Icc)
    rwa [zero_mul, map_sub, sub_nonneg] at h
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  refine (hmono a ha b hb hab.le).lt_of_ne fun heq ↦ ?_
  have hconst : ∀ s ∈ Icc a b, l (γ s) = l (γ a) := fun s hs ↦
    le_antisymm ((hmono s hs b hb hs.2).trans heq.ge) (hmono a ha s hs hs.1)
  -- the velocity lies in the cone somewhere inside, where `l ∘ γ` has derivative zero
  have hpos : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have := ae_restrict_neBot.2 hpos
  obtain ⟨t, ⟨hdiff, hv⟩, ht⟩ := ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    ((const K hK).isCausalCurveOn_iff.1 hγ).2.2).and (ae_restrict_mem measurableSet_Ioo)).exists
  rw [velocity_model_space] at hv
  have hv' : deriv γ t ∈ K := hv
  have hd := (mdifferentiableAt_iff_differentiableAt.1 hdiff).hasDerivAt
  have h1 := l.hasFDerivAt.comp_hasDerivAt t hd
  have h2 : HasDerivAt (⇑l ∘ γ) 0 t := (hasDerivAt_const t (l (γ a))).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hconst s (Ioo_subset_Icc_self hs))
  exact (hl _ hv').ne' (h1.unique h2)

/-- A functional positive on the cone strictly increases along a causal path. -/
theorem lt_of_isCausalPath {l : StrongDual ℝ (ℝ × ℝ)} (hl : ∀ v ∈ K, 0 < l v)
    {Γ : C(unitInterval, ℝ × ℝ)} (hΓ : (const K hK).IsCausalPath Γ) : l (Γ 0) < l (Γ 1) := by
  have h := lt_of_isCausalCurveOn hK hl zero_lt_one hΓ
  rwa [IccExtend_left, IccExtend_right, Icc.mk_zero, Icc.mk_one] at h

/-- In Minkowski's closed cone the sup norm is the time component. -/
theorem norm_eq_fst {v : ℝ × ℝ} (hv : |v.2| ≤ v.1) : ‖v‖ = v.1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hv),
    max_eq_left hv]

/-- Inside Minkowski's cone, time bounds the chord of a causal curve. -/
theorem norm_sub_le_of_isCausalCurveOn (hKm : ∀ v ∈ K, |v.2| ≤ v.1) {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : (const K hK).IsCausalCurveOn γ (Icc a b)) :
    ‖γ b - γ a‖ ≤ (γ b).1 - (γ a).1 := by
  simpa using mul_norm_sub_le_of_isCausalCurveOn hK zero_le_one
    (l := ContinuousLinearMap.fst ℝ ℝ ℝ) (fun v hv ↦ by simp [norm_eq_fst (hKm v hv)]) hab hγ

/-- A constant cone structure inside Minkowski's cone is strongly causal. -/
theorem isStronglyCausalAt (hKm : ∀ v ∈ K, |v.2| ≤ v.1) (p : ℝ × ℝ) :
    (const K hK).IsStronglyCausalAt p := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball p (ε / 3), Metric.ball_mem_nhds p (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball, fun γ hγ h0 h1 s hs ↦ hball ?_⟩
  have hs0 := norm_sub_le_of_isCausalCurveOn hK hKm hs.1
    (hγ.mono (Icc_subset_Icc le_rfl hs.2) ordConnected_Icc)
  have hs1 := norm_sub_le_of_isCausalCurveOn hK hKm hs.2
    (hγ.mono (Icc_subset_Icc hs.1 le_rfl) ordConnected_Icc)
  have h01 : (γ 1 - γ 0).1 ≤ ‖γ 1 - γ 0‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_fst_le (γ 1 - γ 0))
  rw [Prod.fst_sub] at h01
  rw [← dist_eq_norm] at hs0 hs1 h01
  rw [Metric.mem_ball] at h0 h1 ⊢
  linarith [dist_triangle (γ s) (γ 0) p, dist_triangle_right (γ 1) (γ 0) p, dist_nonneg (x := γ 1)
    (y := γ s)]

/-- A causal ray of a constant cone structure inside Minkowski's cone, in a bounded set, has a
future endpoint. -/
theorem not_isFutureInextendibleOn (hKm : ∀ v ∈ K, |v.2| ≤ v.1) {Γ : C(Ici (0 : ℝ), ℝ × ℝ)}
    (hΓ : (const K hK).IsCausalCurveOn (IciExtend Γ) (Ici 0)) {T : ℝ} (hT : ∀ s, ‖Γ s‖ ≤ T) :
    ¬ IsFutureInextendibleOn (IciExtend Γ) (Ici 0) := by
  have hchord : ∀ s s' : Ici (0 : ℝ), s ≤ s' → ‖Γ s' - Γ s‖ ≤ (Γ s').1 - (Γ s).1 := by
    intro s s' h
    have h' := norm_sub_le_of_isCausalCurveOn hK hKm (a := s) (b := s') h
      (hΓ.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 s.2)) ordConnected_Icc)
    rwa [IciExtend_coe, IciExtend_coe] at h'
  have hmono : Monotone fun s : Ici (0 : ℝ) ↦ (Γ s).1 := fun s s' h ↦
    sub_nonneg.1 ((norm_nonneg _).trans (hchord s s' h))
  have hbdd : BddAbove (range fun s : Ici (0 : ℝ) ↦ (Γ s).1) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h : |(Γ s).1| ≤ ‖Γ s‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (Γ s)
    exact (le_abs_self _).trans (h.trans (hT s))
  have hcΓ : CauchySeq Γ := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (tendsto_atTop_ciSup hmono hbdd).cauchySeq ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm]
    exact (hchord N n hn).trans_lt ((le_abs_self _).trans_lt h)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcΓ
  exact fun h ↦ h x (mem_univ x) (by simpa only [IciExtend_coe] using hx)

end Const

/-! ### Segments and their limits -/

/-- The segment from `0` to `v`, on `[0, 1]`. -/
def seg (v : ℝ × ℝ) : C(unitInterval, ℝ × ℝ) := ⟨fun t ↦ (t : ℝ) • v, by fun_prop⟩

theorem seg_apply (v : ℝ × ℝ) (t : unitInterval) : seg v t = (t : ℝ) • v := rfl

@[simp]
theorem seg_zero (v : ℝ × ℝ) : seg v 0 = 0 := by
  rw [seg_apply, Icc.coe_zero, zero_smul]

@[simp]
theorem seg_one (v : ℝ × ℝ) : seg v 1 = v := by
  rw [seg_apply, Icc.coe_one, one_smul]

/-- A segment with direction in a constant cone is a causal path. -/
theorem isCausalPath_seg {K : ConvexCone ℝ (ℝ × ℝ)} (hK : K.Blunt) {v : ℝ × ℝ} (hv : v ∈ K) :
    (const K hK).IsCausalPath (seg v) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ t • v) v t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const v
  have hL : LipschitzWith ‖v‖₊ fun t : ℝ ↦ t • v :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
  refine IsCausalCurveOn.congr ((const K hK).isCausalCurveOn_iff.2 ⟨ordConnected_Icc,
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2 hL.locallyLipschitz.locallyLipschitzOn,
    Eventually.of_forall fun t ↦ ⟨(hd t).differentiableAt.mdifferentiableAt, ?_⟩⟩)
    fun t ht ↦ (IccExtend_of_mem _ (seg v) ht).symm
  rw [velocity_model_space, (hd t).deriv]
  exact hv

/-- A segment with direction in the unit ball stays there. -/
theorem seg_mem_closedBall {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (t : unitInterval) :
    seg v t ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
  rw [mem_closedBall_zero_iff, seg_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) t.2.2).trans hv

/-- A limit of maps into a closed set maps into it. -/
theorem mem_of_tendsto {X : Type*} [TopologicalSpace X] {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {c : ℕ → C(X, ℝ × ℝ)} {Γ : C(X, ℝ × ℝ)} (hc : Tendsto c atTop (𝓝 Γ))
    (hcS : ∀ n x, c n x ∈ S) (x : X) : Γ x ∈ S :=
  hS.mem_of_tendsto (((continuous_eval_const x).tendsto Γ).comp hc)
    (Eventually.of_forall fun n ↦ hcS n x)

/-! ### Closedness of the cones is forced -/

/-- Minkowski's open cone `|x| < t`. -/
def openMinkowskiCone : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | |v.2| < v.1}
  smul_mem' c hc v hv := by
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left hv hc
  add_mem' v hv w hw := (abs_add_le v.2 w.2).trans_lt (add_lt_add hv hw)

theorem openMinkowskiCone_blunt : openMinkowskiCone.Blunt :=
  fun h ↦ lt_irrefl (0 : ℝ) ((abs_nonneg _).trans_lt h)

/-- The constant cone structure of Minkowski's open cones. -/
def openMinkowski : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  const openMinkowskiCone openMinkowskiCone_blunt

theorem le_of_mem_openMinkowskiCone {v : ℝ × ℝ} (hv : v ∈ openMinkowskiCone) : |v.2| ≤ v.1 :=
  le_of_lt hv

/-- The `n`-th direction `(1, 1 - 1 / (n + 1))` is in the open cone. -/
theorem dir_mem_openMinkowskiCone (n : ℕ) :
    ((1, 1 - 1 / ((n : ℝ) + 1)) : ℝ × ℝ) ∈ openMinkowskiCone := by
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have h : |1 - 1 / ((n : ℝ) + 1)| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  exact h

theorem tendsto_dir : Tendsto (fun n : ℕ ↦ seg (1, 1 - 1 / ((n : ℝ) + 1)) 1) atTop (𝓝 (1, 1)) := by
  simpa only [seg_one, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ))

/-- The time-minus-space functional, positive on the open cone. -/
theorem sub_pos_of_mem_openMinkowskiCone {v : ℝ × ℝ} (hv : v ∈ openMinkowskiCone) :
    0 < (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
  simpa using (le_abs_self v.2).trans_lt hv

/-- No causal path of the open cone joins `(0, 0)` to `(1, 1)`. -/
theorem not_isCausalPath_openMinkowski {Γ : C(unitInterval, ℝ × ℝ)}
    (hΓ : openMinkowski.IsCausalPath Γ) (h0 : Γ 0 = 0) (h1 : Γ 1 = (1, 1)) : False := by
  have h := lt_of_isCausalPath openMinkowskiCone_blunt (fun v ↦ sub_pos_of_mem_openMinkowskiCone)
    hΓ
  simp [h0, h1] at h

/-- **Closedness of the cones is forced in O'Neill's limit curve lemma**: for Minkowski's open
cones, the segments from `(0, 0)` to `(1, 1 - 1 / (n + 1))` meet every other hypothesis of
`ConeStructure.exists_tendsto_isCausalPath` on the unit ball, and no causal path of the open cone
joins `(0, 0)` to `(1, 1)`. -/
theorem not_isClosedConeBundle_openMinkowski : ¬ openMinkowski.IsClosedConeBundle := fun hC ↦ by
  obtain ⟨-, -, Γ, -, -, hΓ, h0, h1, -⟩ := exists_tendsto_isCausalPath openMinkowski hC
    (isCompact_closedBall 0 1)
    (fun p _ ↦ isStronglyCausalAt openMinkowskiCone_blunt (fun _ ↦ le_of_mem_openMinkowskiCone) p)
    (fun n ↦ isCausalPath_seg openMinkowskiCone_blunt (dir_mem_openMinkowskiCone n))
    (fun n ↦ seg_mem_closedBall (norm_eq_fst (le_of_mem_openMinkowskiCone
      (dir_mem_openMinkowskiCone n))).le) (p := 0)
    (tendsto_const_nhds.congr fun n ↦ (seg_zero _).symm) tendsto_dir (by simp [Prod.ext_iff])
  exact not_isCausalPath_openMinkowski hΓ h0 h1

/-- **Closedness of the cones is forced in Minguzzi's limit curve theorem**: for Minkowski's open
cones, the segments from `(0, 0)` to `(1, 1 - 1 / (n + 1))` meet every other hypothesis of
`ConeStructure.exists_tendsto_isCausalPath_or`. No causal path of the open cone joins `(0, 0)` to
`(1, 1)`, and a causal ray in the unit ball has a future endpoint. -/
theorem not_isClosedConeBundle_openMinkowski_or : ¬ openMinkowski.IsClosedConeBundle := fun hC ↦ by
  have hball := fun n ↦ seg_mem_closedBall (norm_eq_fst (le_of_mem_openMinkowskiCone
    (dir_mem_openMinkowskiCone n))).le
  rcases exists_tendsto_isCausalPath_or openMinkowski hC
    (fun n ↦ isCausalPath_seg openMinkowskiCone_blunt (dir_mem_openMinkowskiCone n)) (p := 0)
    (tendsto_const_nhds.congr fun n ↦ (seg_zero _).symm) tendsto_dir (by simp [Prod.ext_iff]) with
    ⟨-, -, Γ, -, -, hΓ, h0, h1, -⟩ | ⟨φ, σp, -, Γp, -, -, -, hcausp, hinextp, -, -, -, -, hconvp,
      -, -⟩
  · exact not_isCausalPath_openMinkowski hΓ h0 h1
  · exact not_isFutureInextendibleOn openMinkowskiCone_blunt (fun _ ↦ le_of_mem_openMinkowskiCone)
      hcausp
      (fun s ↦ mem_closedBall_zero_iff.1 (mem_of_tendsto Metric.isClosed_closedBall hconvp
        (fun n x ↦ hball (φ n) (σp n x)) s)) hinextp

/-! ### Distinct endpoints are forced -/

/-- The `n`-th direction `(1 / (n + 1), 0)` is in Minkowski's cone. -/
theorem dir_mem_minkowskiCone (n : ℕ) : ((1 / ((n : ℝ) + 1), 0) : ℝ × ℝ) ∈ minkowskiCone := by
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨by simp only [abs_zero]; exact h0.le, h0⟩

theorem norm_dir_le (n : ℕ) : ‖((1 / ((n : ℝ) + 1), 0) : ℝ × ℝ)‖ ≤ 1 := by
  rw [norm_eq_fst (dir_mem_minkowskiCone n).1]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)

theorem tendsto_dir_zero :
    Tendsto (fun n : ℕ ↦ seg (1 / ((n : ℝ) + 1), 0) 1) atTop (𝓝 0) := by
  simpa only [seg_one, Prod.mk_zero_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))

/-- There is no causal loop in Minkowski's closed cone. -/
theorem not_isCausalPath_minkowski {Γ : C(unitInterval, ℝ × ℝ)} (hΓ : minkowski.IsCausalPath Γ)
    (h0 : Γ 0 = 0) (h1 : Γ 1 = 0) : False := by
  have h := lt_of_isCausalPath minkowskiCone_blunt (l := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun v hv ↦ hv.2) hΓ
  simp [h0, h1] at h

/-- **Distinct endpoints are forced in O'Neill's limit curve lemma**: for Minkowski's closed cones,
the segments from `(0, 0)` to `(1 / (n + 1), 0)` meet every other hypothesis of
`ConeStructure.exists_tendsto_isCausalPath` on the unit ball, and there is no causal loop. -/
theorem not_zero_ne_zero : ¬ (0 : ℝ × ℝ) ≠ 0 := fun hpq ↦ by
  obtain ⟨-, -, Γ, -, -, hΓ, h0, h1, -⟩ := exists_tendsto_isCausalPath minkowski
    minkowski_isContinuous.isClosedConeBundle (isCompact_closedBall 0 1)
    (fun p _ ↦ isStronglyCausalAt minkowskiCone_blunt (fun _ hv ↦ hv.1) p)
    (fun n ↦ isCausalPath_seg minkowskiCone_blunt (dir_mem_minkowskiCone n))
    (fun n ↦ seg_mem_closedBall (norm_dir_le n)) (p := 0)
    (tendsto_const_nhds.congr fun n ↦ (seg_zero _).symm) tendsto_dir_zero hpq
  exact not_isCausalPath_minkowski hΓ h0 h1

/-- **Distinct endpoints are forced in Minguzzi's limit curve theorem**: for Minkowski's closed
cones, the segments from `(0, 0)` to `(1 / (n + 1), 0)` meet every other hypothesis of
`ConeStructure.exists_tendsto_isCausalPath_or`. There is no causal loop, and a causal ray in the
unit ball has a future endpoint. -/
theorem not_zero_ne_zero_or : ¬ (0 : ℝ × ℝ) ≠ 0 := fun hpq ↦ by
  rcases exists_tendsto_isCausalPath_or minkowski minkowski_isContinuous.isClosedConeBundle
    (fun n ↦ isCausalPath_seg minkowskiCone_blunt (dir_mem_minkowskiCone n)) (p := 0)
    (tendsto_const_nhds.congr fun n ↦ (seg_zero _).symm) tendsto_dir_zero hpq with
    ⟨-, -, Γ, -, -, hΓ, h0, h1, -⟩ | ⟨φ, σp, -, Γp, -, -, -, hcausp, hinextp, -, -, -, -, hconvp,
      -, -⟩
  · exact not_isCausalPath_minkowski hΓ h0 h1
  · exact not_isFutureInextendibleOn minkowskiCone_blunt (fun _ hv ↦ hv.1) hcausp
      (fun s ↦ mem_closedBall_zero_iff.1 (mem_of_tendsto Metric.isClosed_closedBall hconvp
        (fun n x ↦ seg_mem_closedBall (norm_dir_le (φ n)) (σp n x)) s)) hinextp

end Counterexample.LimitCurve
