/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.RiemannianLimit
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Bounded
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset

/-!
# Noncollapse and metric completeness

The causal lines of slope `1 / (n + 1)` converge to a stopped curve. On the open
interval `(-∞, 1)`, the smooth unit coordinate field runs out of time at the missing
endpoint. These examples test the lower speed bound and completeness separately.

## Main statements

* `Counterexample.CurveLength.jump` has positive variation and zero metric speed almost everywhere.
* `Counterexample.CurveLength.collapse` retains every fixed-parameter limit hypothesis
  except the common positive lower bound.
* `Counterexample.CurveLength.incomplete_interval` retains every bounded-field hypothesis
  except completeness of the intrinsic metric.
* `Counterexample.CurveLength.converges_to_equilibrium` separates a nonzero field along
  an orbit from a nonzero field at the limit.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Manifold Manifold.ConeStructure Bundle TopologicalSpace
open scoped Manifold Topology NNReal ENNReal ContDiff

namespace Counterexample.CurveLength

/-- The time line uses Mathlib's standard continuous Euclidean bundle metric. -/
theorem continuous_real :
    IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
  ⟨⟨(riemannianMetricVectorSpace ℝ).inner,
    (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

/-- The positive directions on the time line. -/
def future : ConvexCone ℝ ℝ where
  carrier := Ioi 0
  smul_mem' _ hc _ hx := mul_pos hc hx
  add_mem' _ hx _ hy := add_pos hx hy

/-- Zero is excluded from the positive directions. -/
theorem blunt : future.Blunt := fun h ↦ lt_irrefl (0 : ℝ) h

/-- Index the curves `t / n` starting at denominator one. -/
def slow (n : ℕ) (t : ℝ) := t / ((n : ℝ) + 1)

/-- Removing the common lower speed bound from
`IsClosedConeBundle.isCausalCurveOn_of_tendsto_of_le_speed` loses causality even
for pointwise convergence of one-Lipschitz curves on the entire real line. -/
theorem collapse :
    IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) ∧
    (const future blunt).IsClosedConeBundle ∧
    (∀ n, (const future blunt).IsCausalCurveOn (slow n) univ) ∧
    (∀ n, LipschitzOnWith 1 (slow n) univ) ∧
    (∀ t ∈ (univ : Set ℝ), Tendsto (fun n ↦ slow n t) atTop (𝓝 0)) ∧
    (¬ ∃ κ > (0 : ℝ), ∀ n, ∀ᵐ t ∂volume.restrict (univ : Set ℝ),
      κ ≤ ‖(velocity 𝓘(ℝ) (slow n) t).2‖) ∧
    ¬ (const future blunt).IsCausalCurveOn (fun _ ↦ 0) univ := by
  have hd : ∀ n t, HasDerivAt (slow n) (1 / ((n : ℝ) + 1)) t := fun n t ↦
    (hasDerivAt_id' t).div_const _
  have hL : ∀ n, LipschitzWith 1 (slow n) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [slow, Real.dist_eq, ← sub_div, abs_div, NNReal.coe_one, one_mul]
    exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans
      (le_abs_self _))
  have hp : ∀ t, Tendsto (fun n ↦ slow n t) atTop (𝓝 0) := fun t ↦
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop t
  refine ⟨continuous_real, ?_, ?_, fun n ↦ (hL n).lipschitzOnWith, fun t _ ↦ hp t, ?_, ?_⟩
  · have hcl : insert 0 (future : Set ℝ) = Ici 0 := by
      ext t
      simp [future, le_iff_eq_or_lt, eq_comm]
    exact (const_isContinuous blunt (hcl.symm ▸ isClosed_Ici)
      ⟨1, mem_interior_iff_mem_nhds.2 (Ioi_mem_nhds zero_lt_one)⟩).isClosedConeBundle
  · intro n
    refine (const future blunt).isCausalCurveOn_iff.2 ⟨ordConnected_univ,
      isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2
        (hL n).locallyLipschitz.locallyLipschitzOn, Eventually.of_forall fun t ↦
          ⟨(hd n t).differentiableAt.mdifferentiableAt, ?_⟩⟩
    rw [velocity_model_space, (hd n t).deriv]
    exact (by positivity : 0 < 1 / ((n : ℝ) + 1))
  · rintro ⟨κ, hκ, h⟩
    obtain ⟨n, hn⟩ := ((hp 1).eventually (gt_mem_nhds hκ)).exists
    have hh := h n
    rw [Measure.restrict_univ] at hh
    obtain ⟨t, ht⟩ := hh.exists
    rw [velocity_model_space, norm_tangentSpace_vectorSpace, (hd n t).deriv] at ht
    have he : ‖1 / ((n : ℝ) + 1)‖ = 1 / ((n : ℝ) + 1) :=
      Real.norm_of_nonneg (by positivity)
    exact hn.not_ge (ht.trans_eq he)
  · intro h
    obtain ⟨t, _, ht⟩ := (h.mono (subset_univ (Icc 0 1)) ordConnected_Icc).exists_ne zero_lt_one
    exact ht rfl

/-- The open interval with missing right endpoint. -/
def U : Opens ℝ := ⟨Iio 1, isOpen_Iio⟩

/-- The constant Euclidean metric on the interval, in its canonical chart frame. -/
def euclidean : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : U ↦ TangentSpace 𝓘(ℝ) x) where
  inner _ := innerSL ℝ (E := ℝ)
  symm _ := (riemannianMetricVectorSpace ℝ).symm 0
  pos _ := (riemannianMetricVectorSpace ℝ).pos 0
  isVonNBounded _ := (riemannianMetricVectorSpace ℝ).isVonNBounded 0
  contMDiff _ := Opens.contMDiffAt_bilinearForm_iff.mpr
    (contDiffAt_const (c := innerSL ℝ (E := ℝ)))

/-- The positive coordinate field. -/
def unit (x : U) : TangentSpace 𝓘(ℝ) x := (1 : ℝ)

/-- The coordinate field is smooth in every chart. -/
theorem smooth_unit : CMDiff ∞ (T% unit) := fun x ↦ by
  refine (contMDiffAt_section_iff x).2 ((contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_))
  exact U.trivializationAt_snd x y (unit y)

/-- The orbit through zero reaches the missing endpoint at time one. -/
theorem reaches_endpoint :
    ∃ γ : ℝ → U, IsMIntegralCurveOn γ unit (Iio 1) ∧
      (∀ t < 1, (γ t : ℝ) = t) ∧ Tendsto (fun t ↦ (γ t : ℝ)) (𝓝[<] 1) (𝓝 1) := by
  let p : U := ⟨0, zero_lt_one⟩
  let γ := (extChartAt 𝓘(ℝ) p).symm ∘ id
  have he : ∀ t < 1, (γ t : ℝ) = t := fun t ht ↦
    congrArg Subtype.val (U.extChartAt_symm_apply p (y := t) ht)
  refine ⟨γ, isMIntegralCurveOn_extChartAt_symm_comp (g := id) (p := p) ?_ ?_, he,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_⟩
  · intro t _
    have hv : VectorField.writtenInExtChartAt 𝓘(ℝ) p unit t = 1 :=
      U.trivializationAt_snd p (γ t) (unit (γ t))
    exact (hasDerivAt_id t).congr_deriv hv.symm
  · exact fun _ ht ↦ interior_maximal (fun _ hy ↦ U.mem_extChartAt_target p hy) U.isOpen ht
  · exact eventually_mem_nhdsWithin.mono fun t ht ↦ (he t ht).symm

/-- No global solution extends this orbit, by uniqueness and continuity at time one. -/
theorem not_complete_unit : ¬ IsMComplete unit := by
  intro hc
  obtain ⟨γ, hg, he, hlim⟩ := reaches_endpoint
  obtain ⟨η, h0, hη⟩ := hc (γ 0)
  have heq := isMIntegralCurveOn_eqOn_of_contMDiffAt isPreconnected_Iio
    (mem_Iio.2 zero_lt_one) (fun _ _ ↦ (smooth_unit.of_le (by norm_num)) _)
    (hη.isMIntegralCurveOn _) hg h0
  have hcont : Continuous (fun t ↦ (η t : ℝ)) := continuous_subtype_val.comp hη.continuous
  have ht := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hx : (η 1 : ℝ) = 1 := tendsto_nhds_unique ht (hlim.congr'
    (eventually_mem_nhdsWithin.mono fun t ht ↦ congrArg Subtype.val (heq ht).symm))
  exact (mem_Iio.1 (η 1).2).ne hx

/-- Dropping only completeness from `isMComplete_iff_isTangentToBoundary_of_bounded`
fails for the induced extended metric on the open interval and the smooth unit field. -/
theorem incomplete_interval :
    letI : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ) x) :=
      ⟨euclidean.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI d : EMetricSpace U := .ofRiemannianMetric 𝓘(ℝ) U
    letI : PseudoEMetricSpace U := d.toPseudoEMetricSpace
    letI : UniformSpace U := d.toUniformSpace
    IsRiemannianManifold 𝓘(ℝ) U ∧ CMDiff 1 (T% unit) ∧ (∀ x, ‖unit x‖ = 1) ∧
      IsTangentToBoundary unit ∧ ¬ IsMComplete unit ∧ ¬ CompleteSpace U := by
  let : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ) x) :=
    ⟨euclidean.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let d : EMetricSpace U := .ofRiemannianMetric 𝓘(ℝ) U
  let : PseudoEMetricSpace U := d.toPseudoEMetricSpace
  let : UniformSpace U := d.toUniformSpace
  have hn : ∀ x, ‖unit x‖ = 1 := by
    intro x
    rw [norm_eq_sqrt_real_inner]
    have hi : inner ℝ (unit x) (unit x) = inner ℝ (1 : ℝ) 1 := rfl
    rw [hi]
    simp
  have hv : CMDiff 1 (T% unit) := smooth_unit.of_le (by norm_num)
  have ht := isTangentToBoundary_of_boundaryless unit
  have hr : IsRiemannianManifold 𝓘(ℝ) U := inferInstance
  refine ⟨hr, hv, hn, ht, not_complete_unit, fun hc ↦ not_complete_unit ?_⟩
  exact (isMComplete_iff_isTangentToBoundary_of_bounded (K := 1) hv (fun x ↦ (hn x).le)).2 ht

/-- A bounded smooth vector field with an attractive equilibrium from the left. -/
def cosineSquare (x : ℝ) : TangentSpace 𝓘(ℝ) x := Real.cos x ^ 2

/-- Only the hypothesis `w y ≠ 0` of `IsMComplete.not_tendsto_atTop` fails.
The orbit of zero is `arctan`, with strictly positive speed at every finite time. -/
theorem converges_to_equilibrium :
    CMDiff 1 (T% cosineSquare) ∧ (∀ x, ‖cosineSquare x‖ ≤ 1) ∧ IsMComplete cosineSquare ∧
      (∀ t, cosineSquare (maximalIntegralCurve cosineSquare 0 t) ≠ 0) ∧
      cosineSquare (Real.pi / 2) = 0 ∧
      Tendsto (maximalIntegralCurve cosineSquare 0) atTop (𝓝 (Real.pi / 2)) := by
  have hd : ContDiff ℝ 1 (fun x : ℝ ↦ Real.cos x ^ 2) := by fun_prop
  have hv : CMDiff 1 (T% cosineSquare) := fun x ↦ by
    refine (contMDiffAt_section_iff x).2
      ((contMDiff_iff_contDiff.2 hd x).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_))
    exact congrArg Prod.snd
      (trivializationAt_model_space_apply (I := 𝓘(ℝ)) ⟨y, cosineSquare y⟩ x)
  have hb : ∀ x, ‖cosineSquare x‖ ≤ 1 := by
    intro x
    rw [norm_tangentSpace_vectorSpace]
    exact (Real.norm_of_nonneg (sq_nonneg (Real.cos x))).trans_le (Real.cos_sq_le_one x)
  have := continuous_real
  have hc := (isMComplete_iff_isTangentToBoundary_of_bounded (K := 1) hv hb).2
    (isTangentToBoundary_of_boundaryless _)
  have hγ : IsMIntegralCurve Real.arctan cosineSquare := by
    intro t
    have h : HasDerivAt Real.arctan (Real.cos (Real.arctan t) ^ 2) t := by
      rw [Real.cos_sq_arctan]
      exact Real.hasDerivAt_arctan t
    exact hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt
  have he : maximalIntegralCurve cosineSquare 0 = Real.arctan :=
    funext (maximalIntegralCurve_eq_of_isMIntegralCurve hv hγ Real.arctan_zero)
  rw [he]
  refine ⟨hv, hb, hc, fun t ↦ pow_ne_zero 2 (Real.cos_arctan_pos t).ne', ?_,
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds⟩
  exact (by simp : Real.cos (Real.pi / 2) ^ 2 = 0)

/-- A monotone curve can have zero metric speed almost everywhere and positive
variation. Bounded variation alone cannot replace local Lipschitz continuity
in the integral formula for length. -/
theorem jump :
    ∃ f : ℝ → ℝ, Monotone f ∧ eVariationOn f (Icc 0 1) = 1 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        Tendsto (fun u ↦ (edist (f u) (f t)).toReal / |u - t|) (𝓝[≠] t) (𝓝 0)) ∧
      ¬ LocallyLipschitzOn (Icc 0 1) f := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1
  have hm : Monotone f := by
    intro x y hxy
    by_cases hx : x ≤ 0
    · simp [f, hx, apply_ite (fun x : ℝ ↦ 0 ≤ x)]
    · simp [f, hx, mt (hxy.trans ·) hx]
  have he : eVariationOn f (Icc 0 1) = 1 := by
    simpa [f, (zero_lt_one : (0 : ℝ) < 1).not_ge] using
      (hm.monotoneOn (Icc 0 1)).eVariationOn_eq
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun u ↦ (edist (f u) (f t)).toReal / |u - t|) (𝓝[≠] t) (𝓝 0) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with u hu
    simp [f, ht.1.not_ge, (mem_Ioi.mp hu).not_ge]
  refine ⟨f, hm, he, hv, fun hl ↦ ?_⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_isCompact_isPreconnected
    isCompact_Icc isPreconnected_Icc
  have hz := hK.eVariationOn_eq_lintegral_of_tendsto_edist_div (v := fun _ ↦ 0) hv
  simp [he] at hz

end Counterexample.CurveLength
