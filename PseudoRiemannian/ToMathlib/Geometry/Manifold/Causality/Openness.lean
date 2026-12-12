/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Relation

/-!
# Openness of the chronological relation

If the open cones of a cone structure form an open subset of the tangent bundle (lower
semicontinuity), the relation `≪` is open, so the chronological future and past of every set are
open (O'Neill, Lemma 14.3). O'Neill uses convex normal neighbourhoods of a smooth metric; here
straight segments in a chart replace geodesics. Every continuous cone structure qualifies; the cone
structure of a `C⁰` time-oriented metric, which would qualify, is not yet constructed here.

This is more general than O'Neill's Lemma 14.3, which assumes a smooth metric: only the openness of
the bundle of open cones is assumed, and it is forced. On the plane with Minkowski's cone except on
the half-line `{x = 0, t > 0}`, where the cone degenerates to a ray with empty interior, no timelike
curve ends on the half-line, and `I⁺((-1, 0))` contains the origin but no point of the half-line
(`Counterexample.ChronoOpen.not_isOpen_chronoFuture`).

## Main statements

* `TangentBundle.continuous_fiberNeg`: fiberwise negation is continuous on the tangent bundle, so
  time reversal keeps a cone structure closed, proper and continuous
  (`ConeStructure.IsContinuous.reverse`).
* `ConeStructure.exists_nhds_chronoLT`: in the chart at `q`, two nearby points whose chart
  difference is a positive multiple of a vector close to an open-cone vector at `q` are
  chronologically related, through the straight segment.
* `ConeStructure.isOpen_chronoFuture`, `ConeStructure.isOpen_chronoPast`,
  `ConeStructure.isOpen_chronoLT`: O'Neill, Lemma 14.3.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Lemma 14.3.
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity within `s` of `φ ∘ γ` is the image of that of `γ` under the derivative of `φ`
within a set containing the image of `s`. -/
theorem velocityWithin_comp_mdifferentiableWithinAt {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {φ : M' → M} {γ : ℝ → M'} {s : Set ℝ}
    {u : Set M'} {t : ℝ} (hφ : MDifferentiableWithinAt I' I φ u (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I' γ s t) (hmaps : MapsTo γ s u)
    (hs : UniqueDiffWithinAt ℝ s t) :
    (velocityWithin I (φ ∘ γ) s t).2 =
      mfderivWithin I' I φ u (γ t) (velocityWithin I' γ s t).2 :=
  congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (φ (γ t)) ↦
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
    (mfderivWithin_comp t hφ hγ hmaps (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs))

/-- A curve differentiable within `s` at `t` has, in the chart at `γ t`, derivative within `s` its
velocity within `s`. -/
theorem MDifferentiableWithinAt.hasDerivWithinAt_extChartAt {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ) I γ s t) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) (velocityWithin I γ s t).2 s t := by
  have h' := h.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ,
    Function.comp_id, id_eq] at h'
  exact h'.hasDerivWithinAt

section Neg

variable [IsManifold I 1 M]

/-- In a linear trivialization, fiberwise negation is negation of the fibre coordinate. -/
theorem Bundle.Trivialization.apply_mk_neg {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [TopologicalSpace (TotalSpace F V)] (e : Trivialization F (π F V)) [e.IsLinear ℝ]
    {v : TotalSpace F V} (hv : v ∈ e.source) : (e ⟨v.1, -v.2⟩).2 = -(e v).2 := by
  have hb : v.1 ∈ e.baseSet := e.mem_source.1 hv
  have h₁ : e.linearMapAt ℝ v.1 (-v.2) = (e ⟨v.1, -v.2⟩).2 := by
    rw [e.coe_linearMapAt_of_mem hb]
  have h₂ : e.linearMapAt ℝ v.1 v.2 = (e v).2 := by
    rw [e.coe_linearMapAt_of_mem hb]
  rw [← h₁, ← h₂, map_neg]

/-- Fiberwise negation is continuous on the tangent bundle. -/
theorem TangentBundle.continuous_fiberNeg :
    Continuous fun v : TangentBundle I M ↦ (⟨v.1, -v.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ (FiberBundle.continuousAt_totalSpace E _).2
    ⟨(FiberBundle.continuous_proj E _).continuousAt, ?_⟩
  have hsrc : (trivializationAt E (TangentSpace I) v₀.1).source ∈ 𝓝 v₀ :=
    (trivializationAt E (TangentSpace I) v₀.1).open_source.mem_nhds
      FiberBundle.mem_trivializationAt_proj_source
  refine (continuous_neg.continuousAt.comp (continuous_snd.continuousAt.comp
    ((trivializationAt E (TangentSpace I) v₀.1).toOpenPartialHomeomorph.continuousAt
      (mem_of_mem_nhds hsrc)))).congr ?_
  filter_upwards [hsrc] with v hv
  exact ((trivializationAt E (TangentSpace I) v₀.1).apply_mk_neg hv).symm

end Neg

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] (C : ConeStructure I M)

omit [IsManifold I 1 M] in
/-- The open cones of the reversed structure are those of `C`, negated fiberwise. -/
theorem interiorTotalSet_reverse :
    C.reverse.interiorTotalSet =
      (fun v : TangentBundle I M ↦ (⟨v.1, -v.2⟩ : TangentBundle I M)) ⁻¹' C.interiorTotalSet := by
  ext v
  exact C.mem_interior_reverse_cone

theorem isOpen_interiorTotalSet_reverse (hC : IsOpen C.interiorTotalSet) :
    IsOpen C.reverse.interiorTotalSet := by
  rw [interiorTotalSet_reverse]
  exact hC.preimage TangentBundle.continuous_fiberNeg

/-- The reversed structure of a closed cone structure is closed. -/
theorem IsClosedConeBundle.reverse (hC : C.IsClosedConeBundle) :
    C.reverse.IsClosedConeBundle := by
  have h : C.reverse.totalSet ∪ {v : TangentBundle I M | v.2 = 0} =
      (fun v : TangentBundle I M ↦ (⟨v.1, -v.2⟩ : TangentBundle I M)) ⁻¹'
        (C.totalSet ∪ {v : TangentBundle I M | v.2 = 0}) := by
    ext v
    exact or_congr Iff.rfl neg_eq_zero.symm
  rw [IsClosedConeBundle, h]
  exact hC.preimage TangentBundle.continuous_fiberNeg

/-- The reversed structure of a proper cone structure is proper. -/
theorem IsProper.reverse (hC : C.IsProper) : C.reverse.IsProper where
  isClosedConeBundle := hC.isClosedConeBundle.reverse
  nonempty_interior x := (hC.nonempty_interior x).elim fun v hv ↦
    ⟨-v, C.mem_interior_reverse_cone.2 (by rwa [neg_neg])⟩

/-- The reversed structure of a continuous cone structure is continuous. -/
theorem IsContinuous.reverse (hC : C.IsContinuous) : C.reverse.IsContinuous where
  toIsProper := hC.toIsProper.reverse
  isOpen_interiorTotalSet := C.isOpen_interiorTotalSet_reverse hC.isOpen_interiorTotalSet

/-- Near an open-cone vector `v` at `q`, every vector whose coordinates in the trivialization of
`TM` at `q` are close to `v` lies in the open cone at its base point. -/
theorem exists_nhds_symm_mem_interior_cone (hC : IsOpen C.interiorTotalSet) {q : M} {v : E}
    (hv : v ∈ interior (C.cone q : Set (TangentSpace I q))) :
    ∃ N ∈ 𝓝 q, ∃ ε > 0, ∀ y ∈ N, ∀ u : E, dist u v < ε → y ∈ (chartAt H q).source ∧
      (trivializationAt E (TangentSpace I) q).symm y u ∈
        interior (C.cone y : Set (TangentSpace I y)) := by
  have hopen : IsOpen ((trivializationAt E (TangentSpace I) q).baseSet ×ˢ univ ∩
      (fun z : M × E ↦ (TotalSpace.mk' E z.1 ((trivializationAt E (TangentSpace I) q).symm z.1
        z.2) : TangentBundle I M)) ⁻¹' C.interiorTotalSet) :=
    (trivializationAt E (TangentSpace I) q).continuousOn_symm.isOpen_inter_preimage
      ((trivializationAt E (TangentSpace I) q).open_baseSet.prod isOpen_univ) hC
  have hq : q ∈ (trivializationAt E (TangentSpace I) q).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) q
  have hsymm : (trivializationAt E (TangentSpace I) q).symm q v = v := by
    rw [← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hq,
      TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H q)]
    exact tangentCoordChange_self (I := I) (v := v) (mem_extChartAt_source q)
  have hmem : (q, v) ∈ (trivializationAt E (TangentSpace I) q).baseSet ×ˢ univ ∩
      (fun z : M × E ↦ (TotalSpace.mk' E z.1 ((trivializationAt E (TangentSpace I) q).symm z.1
        z.2) : TangentBundle I M)) ⁻¹' C.interiorTotalSet := by
    exact ⟨⟨hq, trivial⟩,
      (congrArg (· ∈ interior (C.cone q : Set (TangentSpace I q))) hsymm).mpr hv⟩
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨N, hN, ε, hε, fun y hy u hu ↦ ?_⟩
  have hyu : (y, u) ∈ N ×ˢ B := ⟨hy, hball (Metric.mem_ball.2 hu)⟩
  exact ⟨(hNB hyu).1.1, (hNB hyu).2⟩

/-- O'Neill's convex neighbourhoods, replaced by chart segments: near `q`, two points whose chart
difference is a positive multiple of a vector close to an open-cone vector at `q` are joined by a
timelike straight segment in the chart at `q`. -/
theorem exists_nhds_chronoLT (hC : IsOpen C.interiorTotalSet) {q : M} {v : E}
    (hv : v ∈ interior (C.cone q : Set (TangentSpace I q))) :
    ∃ N ∈ 𝓝 q, ∃ ε > 0, ∀ y₀ ∈ N, ∀ y₁ ∈ N, ∀ l : ℝ, 0 < l →
      dist (l⁻¹ • (extChartAt I q y₁ - extChartAt I q y₀)) v < ε → C.ChronoLT y₀ y₁ := by
  obtain ⟨N₁, hN₁, ε, hε, hgood⟩ := C.exists_nhds_symm_mem_interior_cone hC hv
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds (I := I) hN₁)
  obtain ⟨r₂, hr₂, hb₂⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) q)
  have hK : Convex ℝ (Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I) :=
    (convex_ball _ _).inter I.convex_range
  have hKt : Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I ⊆ (extChartAt I q).target :=
    fun z hz ↦ hb₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  have hKN : ∀ z ∈ Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I,
      (extChartAt I q).symm z ∈ N₁ := fun z hz ↦
    hb₁ (Metric.ball_subset_ball (min_le_left _ _) hz.1)
  refine ⟨extChartAt I q ⁻¹' Metric.ball (extChartAt I q q) (min r₁ r₂) ∩
    (extChartAt I q).source, inter_mem
    ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (lt_min hr₁ hr₂)))
    (extChartAt_source_mem_nhds q), ε, hε, ?_⟩
  rintro y₀ ⟨hy₀, hy₀s⟩ y₁ ⟨hy₁, hy₁s⟩ l hl hdist
  have hK₀ : extChartAt I q y₀ ∈ Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I :=
    ⟨hy₀, extChartAt_target_subset_range q ((extChartAt I q).map_source hy₀s)⟩
  have hK₁ : extChartAt I q y₁ ∈ Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I :=
    ⟨hy₁, extChartAt_target_subset_range q ((extChartAt I q).map_source hy₁s)⟩
  have hzK : MapsTo (fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
      (Icc 0 1) (Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I) :=
    fun t ht ↦ hK.add_smul_sub_mem hK₀ hK₁ ht
  have hz : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) 1
      (fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hcont : ContMDiffOn 𝓘(ℝ) I 1 ((extChartAt I q).symm ∘
      fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)) (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm q).comp hz.contMDiffOn fun t ht ↦ hKt (hzK ht)
  refine ⟨_, IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hcont le_rfl
    fun _ _ _ hsub t ht ↦ ?_, ?_, ?_⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := hsub ht
    have hzt := hzK ht'
    have hx : (extChartAt I q).symm
        (extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)) ∈
          (chartAt H q).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I q).map_target (hKt hzt)
    have hderiv : HasDerivWithinAt
        (fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
        (extChartAt I q y₁ - extChartAt I q y₀) (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).smul_const
        (extChartAt I q y₁ - extChartAt I q y₀)).const_add (extChartAt I q y₀) |>.hasDerivWithinAt
    have hvel := velocityWithin_comp_mdifferentiableWithinAt (I := I)
      (φ := (extChartAt I q).symm)
      (γ := fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
      (mdifferentiableWithinAt_extChartAt_symm (hKt hzt))
      (hz.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt (fun t ht ↦ (hzK ht).2)
      (uniqueDiffOn_Icc zero_lt_one t ht')
    rw [velocityWithin_model_space, hderiv.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')]
      at hvel
    have hsymmL := TangentBundle.symmL_trivializationAt (I := I) hx
    rw [(extChartAt I q).right_inv (hKt hzt)] at hsymmL
    have hw : (velocityWithin I ((extChartAt I q).symm ∘
        fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
          (Icc 0 1) t).2 =
        l • (trivializationAt E (TangentSpace I) q).symm ((extChartAt I q).symm
          (extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)))
          (l⁻¹ • (extChartAt I q y₁ - extChartAt I q y₀)) := by
      rw [hvel, ← hsymmL, ← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hx,
        ← map_smul, smul_inv_smul₀ hl.ne']
      rfl
    rw [hw]
    exact C.smul_mem_interior_cone hl (hgood _ (hKN _ hzt) _ hdist).2
  · simp only [Function.comp_apply, zero_smul, add_zero]
    exact (extChartAt I q).left_inv hy₀s
  · simp only [Function.comp_apply, one_smul, add_sub_cancel]
    exact (extChartAt I q).left_inv hy₁s

/-- `I⁺(p)` is a neighbourhood of each of its points. -/
theorem chronoFuture_singleton_mem_nhds (hC : IsOpen C.interiorTotalSet) {p q : M}
    (h : C.ChronoLT p q) : C.chronoFuture {p} ∈ 𝓝 q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have hpw := IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn hγ 0 1 subset_rfl
  obtain ⟨c₀, ⟨hc₀, hγc₀⟩, hc₀1⟩ :=
    ((hpw.eventually_contMDiffOn_Icc_right zero_lt_one).and self_mem_nhdsWithin).exists
  have hc₀1 : c₀ < 1 := hc₀1
  have hv := IsPiecewiseConeCurveOn.velocityWithin_mem hγ c₀ 1 hc₀1 (Icc_subset_Icc_left hc₀)
    hγc₀ 1 ⟨hc₀1.le, le_rfl⟩
  obtain ⟨N, hN, ε, hε, hseg⟩ := C.exists_nhds_chronoLT hC hv
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc c₀ 1) 1 :=
    (hγc₀ 1 ⟨hc₀1.le, le_rfl⟩).mdifferentiableWithinAt one_ne_zero
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hdiff.hasDerivWithinAt_extChartAt
  rw [Icc_sdiff_right, nhdsWithin_Ico_eq_nhdsLT hc₀1] at hslope
  have hγN : ∀ᶠ c in 𝓝[<] (1 : ℝ), γ c ∈ N := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hc₀1]
    exact nhdsWithin_mono 1 Ico_subset_Icc_self ((hγc₀.continuousOn 1 ⟨hc₀1.le, le_rfl⟩) hN)
  obtain ⟨c, hcN, hcs, hc₀c, hc1⟩ := (hγN.and (Filter.Eventually.and
    (hslope (Metric.ball_mem_nhds _ (half_pos hε))) (Filter.Eventually.and
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc₀1)) self_mem_nhdsWithin))).exists
  have hc1 : c < 1 := hc1
  have hc1' : 0 < 1 - c := sub_pos.2 hc1
  have hpc : C.ChronoLT (γ 0) (γ c) := chronoLT_of_isTimelikeCurveOn
    (IsPiecewiseConeCurveOn.mono hγ (Icc_subset_Icc_right hc1.le) ordConnected_Icc)
    (hc₀.trans_lt hc₀c)
  have hs : slope (extChartAt I (γ 1) ∘ γ) 1 c =
      (1 - c)⁻¹ • (extChartAt I (γ 1) (γ 1) - extChartAt I (γ 1) (γ c)) := by
    rw [slope_def_module, Function.comp_apply, Function.comp_apply, ← neg_sub 1 c, inv_neg,
      neg_smul, ← smul_neg, neg_sub]
  refine mem_of_superset (inter_mem hN ((continuousAt_extChartAt (I := I) (γ 1)).preimage_mem_nhds
    (Metric.ball_mem_nhds _ (mul_pos hc1' (half_pos hε))))) fun q' hq' ↦
    ⟨γ 0, rfl, hpc.trans (hseg _ hcN _ hq'.1 (1 - c) hc1' ?_)⟩
  have hq'd : dist (extChartAt I (γ 1) q') (extChartAt I (γ 1) (γ 1)) < (1 - c) * (ε / 2) :=
    hq'.2
  have hfirst : dist ((1 - c)⁻¹ • (extChartAt I (γ 1) q' - extChartAt I (γ 1) (γ c)))
      (slope (extChartAt I (γ 1) ∘ γ) 1 c) < ε / 2 := by
    rw [hs, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hc1', ← dist_eq_norm, inv_mul_lt_iff₀ hc1']
    exact hq'd
  calc dist ((1 - c)⁻¹ • (extChartAt I (γ 1) q' - extChartAt I (γ 1) (γ c)))
        (velocityWithin I γ (Icc c₀ 1) 1).2
      ≤ dist ((1 - c)⁻¹ • (extChartAt I (γ 1) q' - extChartAt I (γ 1) (γ c)))
          (slope (extChartAt I (γ 1) ∘ γ) 1 c) +
        dist (slope (extChartAt I (γ 1) ∘ γ) 1 c) (velocityWithin I γ (Icc c₀ 1) 1).2 :=
          dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hcs
    _ = ε := add_halves ε

/-- The chronological future of every set is open (O'Neill, Lemma 14.3). -/
theorem isOpen_chronoFuture (hC : IsOpen C.interiorTotalSet) (A : Set M) :
    IsOpen (C.chronoFuture A) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, hpq⟩
  exact mem_of_superset (C.chronoFuture_singleton_mem_nhds hC hpq) fun r ⟨_, hp', hr⟩ ↦
    ⟨p, hp, (mem_singleton_iff.1 hp') ▸ hr⟩

/-- The chronological past of every set is open (O'Neill, Lemma 14.3). -/
theorem isOpen_chronoPast (hC : IsOpen C.interiorTotalSet) (A : Set M) :
    IsOpen (C.chronoPast A) := by
  rw [← reverse_chronoFuture]
  exact C.reverse.isOpen_chronoFuture (C.isOpen_interiorTotalSet_reverse hC) A

/-- The relation `≪` is open (O'Neill, Lemma 14.3). -/
theorem isOpen_chronoLT (hC : IsOpen C.interiorTotalSet) :
    IsOpen {x : M × M | C.ChronoLT x.1 x.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, q⟩ hpq
  obtain ⟨r, hpr, hrq⟩ := ChronoLT.exists_between hpq
  refine mem_of_superset (prod_mem_nhds ((C.isOpen_chronoPast hC {r}).mem_nhds ⟨r, rfl, hpr⟩)
    ((C.isOpen_chronoFuture hC {r}).mem_nhds ⟨r, rfl, hrq⟩)) ?_
  rintro ⟨x, y⟩ ⟨⟨_, hx, h₁⟩, ⟨_, hy, h₂⟩⟩
  rw [mem_singleton_iff] at hx hy
  subst hx hy
  exact h₁.trans h₂

end Manifold.ConeStructure
