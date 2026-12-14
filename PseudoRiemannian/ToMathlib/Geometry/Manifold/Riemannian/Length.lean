/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Connected.HausdorffMeasure
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Riemannian.ChartDistance

/-!
# Variation and length of locally Lipschitz curves

In the induced extended metric, the variation of a locally Lipschitz curve equals the
integral of its Riemannian speed. Two scalar absolutely continuous functions suffice.
Distance from the starting point gives the lower bound for the integral on each piece
of a partition. Accumulated variation gives the upper bound. Equality identifies its
derivative almost everywhere, including when the curve stops.

## Main statements

* `isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist` compares the two local conditions.
* `IsLocallyLipschitzCurveOn.eVariationOn_eq_pathELength` identifies the extended lengths.
* `IsLocallyLipschitzCurveOn.hasDerivAt_variationOnFromTo_ae` identifies the density.
* `IsLocallyLipschitzCurveOn.toReal_eVariationOn_eq_integral` gives the real integral.
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {a b t : ℝ} {γ : ℝ → M} {s : Set ℝ}

/-- The intrinsic and chart definitions of locally Lipschitz agree on any parameter set. -/
theorem isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist :
    IsLocallyLipschitzCurveOn I γ s ↔ LocallyLipschitzOn s γ := by
  constructor
  · intro h t ht
    obtain ⟨U, hU, A, -, hu⟩ := h t ht
    obtain ⟨V, hV, B, _D, hv⟩ := exists_edist_extChartAt_bounds I (γ t)
    refine ⟨B * A, U ∩ γ ⁻¹' V, inter_mem hU (h.continuousOn _ ht hV), fun u hu' v hv' ↦ ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hv _ hu'.2 _ hv'.2).1.trans (mul_le_mul_right (hu hu'.1 hv'.1) _)
  · intro h t ht
    obtain ⟨A, U, hU, hu⟩ := h ht
    obtain ⟨V, hV, _D, B, hv⟩ := exists_edist_extChartAt_bounds I (γ t)
    refine ⟨U ∩ γ ⁻¹' (V ∩ (extChartAt I (γ t)).source), inter_mem hU
      (h.continuousOn _ ht (inter_mem hV (extChartAt_source_mem_nhds _))),
      B * A, fun _ hx ↦ hx.2.2, fun u hu' v hv' ↦ ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hv _ hu'.2.1 _ hv'.2.1).2.trans (mul_le_mul_right (hu hu'.1 hv'.1) _)

section Variation

variable {X : Type*} [EMetricSpace X] {f : ℝ → X} {K : ℝ≥0}

/-- Compactness gives a single Lipschitz constant even with infinite distances in the
target, since a preconnected image lies in a single finite-distance component. -/
theorem LocallyLipschitzOn.exists_lipschitzOnWith_of_isCompact_isPreconnected
    (h : LocallyLipschitzOn s f) (hc : IsCompact s) (hs : IsPreconnected s) :
    ∃ K, LipschitzOnWith K f s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, lipschitzOnWith_empty _ _⟩
  have him := hs.image f h.continuousOn
  let : MetricSpace (f '' s) := EMetricSpace.toMetricSpace
    (fun y z : f '' s ↦ him.edist_ne_top y.2 z.2)
  let g : ℝ → f '' s := fun t ↦ if ht : t ∈ s then ⟨f t, mem_image_of_mem _ ht⟩
    else ⟨f x, mem_image_of_mem _ hx⟩
  have he : ∀ t ∈ s, (g t).val = f t := fun t ht ↦ by simp [g, ht]
  have hg : LocallyLipschitzOn s g := by
    intro t ht
    obtain ⟨L, U, hU, hL⟩ := h ht
    refine ⟨L, U ∩ s, inter_mem hU self_mem_nhdsWithin, fun u hu v hv ↦ ?_⟩
    have := hL hu.1 hv.1
    rw [← he u hu.2, ← he v hv.2] at this
    exact this
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith_of_compact hc
  refine ⟨L, fun u hu v hv ↦ ?_⟩
  rw [← he u hu, ← he v hv]
  exact hL hu hv

/-- Variation increments on an interval, with no global bound on its length. -/
theorem LocallyBoundedVariationOn.eVariationOn_eq_ofReal_sub
    (hf : LocallyBoundedVariationOn f s) (hs : s.OrdConnected) (ht : t ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    eVariationOn f (Icc a b) =
      ENNReal.ofReal (variationOnFromTo f s t b - variationOnFromTo f s t a) := by
  have hfin := hf a b ha hb
  rw [inter_eq_right.2 (hs.out ha hb)] at hfin
  rw [variationOnFromTo.sub_right hf ht hb ha, variationOnFromTo.eq_of_le _ _ hab,
    inter_eq_right.2 (hs.out ha hb), ENNReal.ofReal_toReal hfin]

/-- Accumulated variation has the same Lipschitz bound as the original curve. -/
theorem LipschitzOnWith.variationOnFromTo (hf : LipschitzOnWith K f s)
    (hs : s.OrdConnected) (ht : t ∈ s) :
    LipschitzOnWith K (_root_.variationOnFromTo f s t) s := by
  have hl := hf.locallyBoundedVariationOn
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [edist_comm, edist_comm u]
    exact this hv hu (le_of_not_ge huv)
  rw [edist_dist, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (variationOnFromTo.monotoneOn hl ht hu hv huv)),
    ← hl.eVariationOn_eq_ofReal_sub hs ht hu hv huv, edist_dist u, Real.dist_eq,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv), ← eVariationOn_id_Icc]
  exact hf.comp_eVariationOn_le (g := id) (hs.out hu hv)

end Variation

namespace IsLocallyLipschitzCurveOn

/-- On a compact interval a chart-locally Lipschitz curve is intrinsically Lipschitz. -/
theorem exists_lipschitzOnWith (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    ∃ K, LipschitzOnWith K γ (Icc a b) :=
  (isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.1 h)
    |>.exists_lipschitzOnWith_of_isCompact_isPreconnected isCompact_Icc isPreconnected_Icc

/-- On compact intervals intrinsic variation is finite. -/
theorem boundedVariationOn (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    BoundedVariationOn γ (Icc a b) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc a b)

variable [FiniteDimensional ℝ E]

/-- A scalar Lipschitz observable of a curve has absolute derivative bounded by speed. -/
theorem abs_deriv_comp_le_ae (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b)
    {f : M → ℝ} (hf : LipschitzOnWith 1 f (γ '' Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), |deriv (f ∘ γ) t| ≤ ‖(velocity I γ t).2‖ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  have hac : AbsolutelyContinuousOnInterval (f ∘ γ) a b := by
    rw [← uIcc_of_le hab] at hK hf
    exact (hf.comp hK (mapsTo_image _ _)).absolutelyContinuousOnInterval
  have hd := hac.ae_differentiableAt
  rw [uIcc_of_le hab] at hd
  filter_upwards [h.ae_mdifferentiableWithinAt ordConnected_Icc,
    ordConnected_Icc.ae_restrict_mem_interior, ae_restrict_of_ae hd] with t ht hi hdt
  have hn := mem_interior_iff_mem_nhds.1 hi
  have hm := ht.mdifferentiableAt hn
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hdt (interior_subset hi)).hasDerivAt).norm
  rw [Real.norm_eq_abs] at hs
  refine le_of_tendsto_of_tendsto hs hm.tendsto_edist_div ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with u hu
  have he := hf (mem_image_of_mem γ hu) (mem_image_of_mem γ (interior_subset hi))
  rw [ENNReal.coe_one, one_mul] at he
  have hfin := (isPreconnected_Icc.image γ h.continuousOn).edist_ne_top
    (mem_image_of_mem γ hu) (mem_image_of_mem γ (interior_subset hi))
  rw [slope_def_field, Real.norm_eq_abs, abs_div, ← Real.dist_eq, dist_edist]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin he) (abs_nonneg _)

/-- Intrinsic distance is bounded by the speed integral, for Lipschitz competitors. -/
theorem edist_le_pathELength (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ pathELength I γ a b := by
  let f : M → ℝ := fun x ↦ (edist (γ a) x).toReal
  have him := isPreconnected_Icc.image γ h.continuousOn
  have ha := mem_image_of_mem γ (left_mem_Icc.2 hab)
  have hf : LipschitzOnWith 1 f (γ '' Icc a b) := lipschitzOnWith_toReal_edist him ha
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  have hac : AbsolutelyContinuousOnInterval (f ∘ γ) a b := by
    rw [← uIcc_of_le hab] at hK hf
    exact (hf.comp hK (mapsTo_image _ _)).absolutelyContinuousOnInterval
  have he : edist (γ a) (γ b) = ‖(f ∘ γ) b - (f ∘ γ) a‖ₑ := by
    simp [f, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_toReal (him.edist_ne_top ha (mem_image_of_mem γ (right_mem_Icc.2 hab)))]
  rw [he, ← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    restrict_Ioc_eq_restrict_Icc]
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [h.abs_deriv_comp_le_ae hab hf] with t ht
  rw [← ofReal_norm, Real.norm_eq_abs, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ht

/-- Every inscribed polygon is bounded by the speed integral. -/
theorem eVariationOn_le_pathELength (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    eVariationOn γ (Icc a b) ≤ pathELength I γ a b := by
  refine iSup_le fun ⟨n, u, hu, hs⟩ ↦ ?_
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, edist (γ (u (i + 1))) (γ (u i)) ≤
      pathELength I γ a (u k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle := hu (Nat.le_succ k)
      rw [Finset.sum_range_succ, ← pathELength_add (hs k).1 hle, edist_comm (γ (u (k + 1)))]
      exact add_le_add ih ((h.mono (Icc_subset_Icc (hs k).1
        (hs (k + 1)).2)).edist_le_pathELength hle)
  exact (hsum n).trans (pathELength_mono le_rfl (hs n).2)

/-- The derivative of accumulated variation dominates Riemannian speed. -/
theorem norm_velocity_le_deriv_variationOnFromTo_ae
    (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖(velocity I γ t).2‖ ≤
      deriv (variationOnFromTo γ (Icc a b) a) t := by
  let V := variationOnFromTo γ (Icc a b) a
  have ha := left_mem_Icc.2 hab
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  have hL : LipschitzOnWith K V (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hK.variationOnFromTo ordConnected_Icc ha
  have hd := hL.absolutelyContinuousOnInterval.ae_differentiableAt
  rw [uIcc_of_le hab] at hd
  filter_upwards [h.ae_mdifferentiableWithinAt ordConnected_Icc,
    ordConnected_Icc.ae_restrict_mem_interior, ae_restrict_of_ae hd] with t ht hi hdt
  have hn := mem_interior_iff_mem_nhds.1 hi
  have ht' := interior_subset hi
  have hm := (ht.mdifferentiableAt hn).tendsto_edist_div
  have hs := hasDerivAt_iff_tendsto_slope.1 (hdt ht').hasDerivAt
  refine le_of_tendsto_of_tendsto (hm.mono_left (nhdsGT_le_nhdsNE t))
    (hs.mono_left (nhdsGT_le_nhdsNE t)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
  have htu : t < u := hu
  have hvar : eVariationOn γ (Icc t u) = ENNReal.ofReal (V u - V t) :=
    hK.locallyBoundedVariationOn.eVariationOn_eq_ofReal_sub ordConnected_Icc ha ht' hu' htu.le
  have hle := eVariationOn.edist_le γ (right_mem_Icc.2 htu.le) (left_mem_Icc.2 htu.le)
  rw [hvar] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 (variationOnFromTo.monotoneOn
    hK.locallyBoundedVariationOn ha ht' hu' htu.le))] at hreal
  rw [slope_def_field, abs_of_pos (sub_pos.2 htu)]
  exact div_le_div_of_nonneg_right hreal (sub_nonneg.2 htu.le)

/-- The integral of the derivative of accumulated variation recovers the variation. -/
theorem lintegral_deriv_variationOnFromTo (h : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hab : a ≤ b) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (deriv (variationOnFromTo γ (Icc a b) a) t) =
      eVariationOn γ (Icc a b) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  have hL := hK.variationOnFromTo ordConnected_Icc (left_mem_Icc.2 hab)
  have hac : AbsolutelyContinuousOnInterval (variationOnFromTo γ (Icc a b) a) a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rwa [uIcc_of_le hab]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hac.intervalIntegrable_deriv
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv (variationOnFromTo γ (Icc a b) a) :=
    (h.norm_velocity_le_deriv_variationOnFromTo_ae hab).mono fun _ ht ↦
      (norm_nonneg _).trans ht
  have he := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, he,
    ← hK.locallyBoundedVariationOn.eVariationOn_eq_ofReal_sub ordConnected_Icc
      (left_mem_Icc.2 hab) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab]

/-- **Length identity.** The variation in the induced extended metric is the lower
Lebesgue integral of speed, with no extra measurability or smoothness hypothesis. -/
theorem eVariationOn_eq_pathELength (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    eVariationOn γ (Icc a b) = pathELength I γ a b := by
  refine le_antisymm h.eVariationOn_le_pathELength ?_
  rcases le_or_gt a b with hab | hba
  · rw [← h.lintegral_deriv_variationOnFromTo hab, pathELength_eq_lintegral_mfderiv_Icc]
    refine lintegral_mono_ae ?_
    filter_upwards [h.norm_velocity_le_deriv_variationOnFromTo_ae hab] with t ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ht
  · simp [pathELength_eq_lintegral_mfderiv_Icc, Icc_eq_empty hba.not_ge]

/-- The speed is the almost everywhere derivative of accumulated variation. -/
theorem hasDerivAt_variationOnFromTo_ae (h : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (variationOnFromTo γ (Icc a b) a) ‖(velocity I γ t).2‖ t := by
  let V := variationOnFromTo γ (Icc a b) a
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  have hL : LipschitzOnWith K V (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hK.variationOnFromTo ordConnected_Icc (left_mem_Icc.2 hab)
  have hac := hL.absolutelyContinuousOnInterval
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hac.intervalIntegrable_deriv
  have hd := hac.ae_differentiableAt
  rw [uIcc_of_le hab] at hd
  have hle := h.norm_velocity_le_deriv_variationOnFromTo_ae hab
  have he : (fun t ↦ ENNReal.ofReal ‖(velocity I γ t).2‖) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ENNReal.ofReal (deriv V t) := by
    have hl : ∫⁻ t in Icc a b, ENNReal.ofReal ‖(velocity I γ t).2‖ =
        eVariationOn γ (Icc a b) := by
      rw [h.eVariationOn_eq_pathELength, pathELength_eq_lintegral_mfderiv_Icc]
      simp only [ofReal_norm]
      rfl
    exact ae_eq_of_ae_le_of_lintegral_le (hle.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
      (hl.symm ▸ h.boundedVariationOn) hi.aemeasurable.ennreal_ofReal
      ((h.lintegral_deriv_variationOnFromTo hab).trans hl.symm).le
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc, he, hle]
    with t ht hti heq ht'
  have heq' := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal ((norm_nonneg _).trans ht')] at heq'
  exact (ht hti).hasDerivAt.congr_deriv heq'.symm

/-- The ordinary speed integral is finite and equals the real variation. -/
theorem toReal_eVariationOn_eq_integral (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    (eVariationOn γ (Icc a b)).toReal = ∫ t in Icc a b, ‖(velocity I γ t).2‖ := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
    have hL : LipschitzOnWith K (variationOnFromTo γ (Icc a b) a) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hK.variationOnFromTo ordConnected_Icc (left_mem_Icc.2 hab)
    have he := hL.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc,
      variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab, inter_self] at he
    exact he.symm.trans (integral_congr_ae
      ((h.hasDerivAt_variationOnFromTo_ae hab).mono fun _ ht ↦ ht.deriv))
  · simp [Icc_eq_empty hba.not_ge]

end IsLocallyLipschitzCurveOn
