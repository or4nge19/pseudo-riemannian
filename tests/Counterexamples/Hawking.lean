/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hawking
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.FlatCompleteness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hawking's theorem on spatially flat surfaces

A contracting linear scale on the negative time axis gives a noncompact
Cauchy slice with convergence one. On the whole time axis, comoving clocks
have unbounded proper time both for a constant scale and for the hyperbolic
cosine scale. The latter violates even the weighted convergence condition
on a realizing normal. An empty time interval gives an empty source and a
future complete spacetime with the same model dimensions.
-/

public section

open Set TopologicalSpace Module PseudoRiemannian PseudoRiemannian.RobertsonWalker
open Manifold PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff

namespace Counterexample.Hawking

local notation "I₀" => 𝓘(ℝ, ℝ)
local notation "Iₘ" => (ModelWithCorners.prod I₀ I₀)

/-- The range of a slice parametrization is the time level set. -/
theorem range_slice {J : Opens ℝ} (t : J) :
    range (fun p : ℝ ↦ (t, p)) = {x : J × ℝ | x.1 = t} := by
  ext ⟨s, x⟩
  simp [eq_comm]

section EmptySource

local notation "Jₑ" => (⊥ : Opens ℝ)
local notation "ιₑ" => (fun t : Jₑ ↦ (t, (0 : ℝ)))
local notation "Dₑ" => pseudoLeviCivitaConnection Iₘ (Jₑ × ℝ)
local notation "aₑ" => (fun _ : ℝ ↦ (1 : ℝ))
local notation "g" => flatMetric ℝ (J := Jₑ) (a := aₑ)
  (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ zero_lt_one)
local notation "W" => isWarpedProduct_flatMetric (J := Jₑ) (a := aₑ) (V := ℝ)
  (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ zero_lt_one)

/-- The empty Robertson–Walker spacetime isolates `[Nonempty N]` in `TimeOrientation.hawking`
and `TimeOrientation.hawking_of_integral_ricci_ge`. Both models retain their dimensions.
The expansion inequality has `β = 1` and every initial velocity is future complete. -/
theorem empty_source :
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    (¬ Nonempty Jₑ) ∧ finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 ∧ (0 : ℝ) < 1 ∧
      o.coneStructure.IsCauchyHypersurface (range ιₑ) ∧
      o.coneStructure.IsFutureCauchyHypersurface (range ιₑ) ∧
      (∀ x ∈ o.coneStructure.chronoFuture (range ιₑ), NonnegOnTimelikeCone ((Dₑ).ricci x)) ∧
      (∀ (p : Jₑ) (k : TangentSpace Iₘ (ιₑ p)) (γ : ℝ → Jₑ × ℝ),
        (Dₑ).IsGeodesicOn γ (Icc 0 1) → velocityWithin Iₘ γ (Icc 0 1) 0 = ⟨ιₑ p, k⟩ →
        k ∈ o.timecone (ιₑ p) → (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ιₑ p u) = 0) →
        ENNReal.ofReal (√(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ιₑ) (γ 1) →
        let T : ∀ t, TangentSpace Iₘ (γ t) := fun t ↦ (velocityWithin Iₘ γ (Icc 0 1) t).2
        0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (Dₑ).ricci (γ t) (T t) (T t)) ∧
      o.IsFutureTimelikeComplete ∧
      ∃ hi : IsSpacelikeImmersion I₀ Iₘ 2 ιₑ,
        letI := (hi.metric one_le_two).toPseudoInnerProductSpace
        ∀ p : Jₑ, ∀ k ∈ o.timecone (ιₑ p), (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ιₑ p u) = 0) →
          (hi.isIsometricImmersion one_le_two).nullExpansion Dₑ p k ≤
            -1 * √(pseudoInner ℝ k k) := by
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let o := flatTimeOrientation W
  have he (t : Jₑ) : False := t.2
  have hS : o.coneStructure.IsCauchyHypersurface (range ιₑ) :=
    fun γ ↦ (he (γ 0).1).elim
  exact ⟨fun ⟨t⟩ ↦ he t, by rw [finrank_prod, finrank_self], zero_lt_one, hS,
    TimeOrientation.isFutureCauchyHypersurface_of_isCauchyHypersurface hS,
    fun x ↦ (he x.1).elim, fun p ↦ (he p).elim, fun v ↦ (he v.proj.1).elim,
    ⟨fun p ↦ (he p).elim, fun p ↦ (he p).elim⟩, fun p ↦ (he p).elim⟩

end EmptySource

section Contracting

local notation "J₋" => (Opens.mk (Iio (0 : ℝ)) isOpen_Iio : Opens ℝ)
local notation "t₀" => (Subtype.mk (-1) neg_one_lt_zero : J₋)
local notation "ι" => (fun p : ℝ ↦ (t₀, p))
local notation "D" => pseudoLeviCivitaConnection Iₘ (J₋ × ℝ)

/-- The scale of the contracting example is smooth on the entire time domain. -/
theorem linear_smooth (s : ℝ) (_ : s ∈ J₋) :
    ContDiffAt ℝ 2 (Neg.neg : ℝ → ℝ) s := contDiffAt_id.neg

/-- Positivity of the linear scale up to the singular time. -/
theorem linear_pos (s : ℝ) (hs : s ∈ J₋) : 0 < -s := neg_pos.mpr hs

local notation "g" => flatMetric ℝ linear_smooth linear_pos
local notation "W" => isWarpedProduct_flatMetric (V := ℝ) linear_smooth linear_pos

/-- The slice at time minus one satisfies every hypothesis of `TimeOrientation.hawking`
with `β = 1`. Here Ricci vanishes even outside the chronological future of the slice. -/
theorem witness :
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    o.coneStructure.IsCauchyHypersurface (range ι) ∧ ¬ IsCompact (range ι) ∧
      finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 ∧ TimelikeConvergence Iₘ (J₋ × ℝ) ∧
      (∀ p : ℝ, ∀ k ∈ o.timecone (ι p), (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) →
        (hi.isIsometricImmersion one_le_two).nullExpansion D p k =
          -1 * √(pseudoInner ℝ k k)) ∧ ¬ o.IsFutureTimelikeComplete := by
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let o := flatTimeOrientation W
  let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have hS : o.coneStructure.IsCauchyHypersurface (range ι) := by
    rw [range_slice]
    exact isCauchyHypersurface_flatSlice W (convex_Iio _) continuous_neg.continuousOn t₀
  have hd : finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 := by rw [finrank_prod, finrank_self]
  have hr : TimelikeConvergence Iₘ (J₋ × ℝ) := by
    intro x v _
    exact (ricci_flat_of_deriv_deriv_eq_zero W linear_smooth (finrank_self ℝ) x
      (by rw [deriv_neg', deriv_const]) v).ge
  have he (p : ℝ) (k : TangentSpace Iₘ (ι p)) (ht : k ∈ o.timecone (ι p))
      (hk : ∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) :
      (hi.isIsometricImmersion one_le_two).nullExpansion D p k =
        -1 * √(pseudoInner ℝ k k) := by
    rw [nullExpansion_flatSlice W (differentiable_neg (t₀ : ℝ)) hi p k ht hk]
    norm_num
  refine ⟨hS, ?_, hd, hr, he, TimeOrientation.hawking hi hS hd zero_lt_one
    (fun p k ht hk ↦ (he p k ht hk).le) (fun x _ ↦ hr x)⟩
  rw [range_slice]
  exact not_isCompact_flatSlice t₀

end Contracting

local notation "J" => (⊤ : Opens ℝ)
local notation "t₀" => (Subtype.mk (-1) trivial : J)
local notation "ι" => (fun p : ℝ ↦ (t₀, p))
local notation "D" => pseudoLeviCivitaConnection Iₘ (J × ℝ)
local notation "T" => liftB I₀ I₀ (F := ℝ) (unitTime J)

section Clock

variable {a : ℝ → ℝ}
  (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t) (ha₀ : ∀ t ∈ J, 0 < a t)
local notation "g" => flatMetric ℝ ha ha₀
local notation "W" => isWarpedProduct_flatMetric (V := ℝ) ha ha₀

/-- On the whole time axis, the cosmic clock realizes every positive proper time. -/
theorem clock {b : ℝ} (hb : 0 < b) :
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    ∃ γ : ℝ → J × ℝ, (flatTimeOrientation W).coneStructure.IsTimelikeCurveOn γ (Icc 0 b) ∧
      γ 0 ∈ range ι ∧ lorentzianLength Iₘ γ 0 b = b := by
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let τ : ℝ → J := fun s ↦ ⟨s - 1, trivial⟩
  let φ : J → J × ℝ := fun t ↦ (t, 0)
  let γ := φ ∘ τ
  have hτ : ContMDiff I₀ I₀ ∞ τ :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (contDiff_id.sub contDiff_const).contMDiff
  have hφ : ContMDiff I₀ Iₘ 1 φ := contMDiff_id.prodMk contMDiff_const
  have hc : ContMDiff I₀ Iₘ 1 γ := hφ.comp (hτ.of_le (by simp))
  have hv (s : ℝ) : (velocity Iₘ γ s).2 = T (γ s) := by
    refine (velocity_comp_left ((hφ (τ s)).mdifferentiableAt one_ne_zero)
      ((hτ s).mdifferentiableAt (by simp))).trans ?_
    have he := velocity_eq_smul_unitTime (τ := τ) (t := s) (d := 1)
      ((hasDerivAt_id' s).sub_const 1)
    rw [he, one_smul]
    exact DFunLike.congr_fun (mfderiv_prodMk_left_eq_inlT (IB := I₀) (IF := I₀) (γ s)) _
  refine ⟨γ, IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hc.contMDiffOn
    le_rfl ?_, ⟨0, Prod.ext (Subtype.ext (by simp [γ, φ, τ])) rfl⟩, ?_⟩
  · intro _ _ _ hs s h
    apply (flatTimeOrientation W).timecone_subset_timelike
    rw [((hc s).mdifferentiableAt one_ne_zero).velocityWithin_eq
      (uniqueDiffOn_Icc hb s (hs h)), hv]
    have hp := zero_lt_one.trans_eq (inner_flatUnitTime W (γ s)).symm
    exact ⟨hp, hp⟩
  · unfold lorentzianLength
    have hr (s : ℝ) : √(pseudoInner ℝ (velocity Iₘ γ s).2 (velocity Iₘ γ s).2) = 1 := by
      have he := congrArg (fun v : TangentSpace Iₘ (γ s) ↦ pseudoInner ℝ v v) (hv s)
      exact (congrArg Real.sqrt (he.trans (inner_flatUnitTime W _))).trans Real.sqrt_one
    refine Eq.trans (b := ∫ _ in (0 : ℝ)..b, (1 : ℝ))
      (intervalIntegral.integral_congr fun t _ ↦ hr t) ?_
    simp

end Clock


section Static

local notation "a" => (fun _ : ℝ ↦ (1 : ℝ))
local notation "B" => (1 : ℝ)

/-- Smoothness of the static scale. -/
theorem constant_smooth (s : ℝ) (_ : s ∈ J) : ContDiffAt ℝ 2 a s :=
  contDiffAt_const

/-- Positivity of the static scale. -/
theorem constant_pos (s : ℝ) (_ : s ∈ J) : 0 < a s := zero_lt_one

local notation "g" => flatMetric ℝ constant_smooth constant_pos
local notation "W" => isWarpedProduct_flatMetric (V := ℝ) constant_smooth constant_pos

/-- The complete static flat metric isolates the expansion hypothesis in
`hawking_lorentzianLength_le`. The shape operator has zero trace and a comoving
clock exceeds the proposed bound with `β = 1`. -/
theorem static_scale :
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    o.coneStructure.IsCauchyHypersurface (range ι) ∧ finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 ∧
      0 < B ∧ TimelikeConvergence Iₘ (J × ℝ) ∧
      (∀ p : ℝ, ∀ k ∈ o.timecone (ι p), (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) →
        (hi.isIsometricImmersion one_le_two).nullExpansion D p k = 0) ∧
      o.IsFutureTimelikeComplete ∧
      ∃ (b : ℝ) (γ : ℝ → J × ℝ), 0 < b ∧ o.coneStructure.IsTimelikeCurveOn γ (Icc 0 b) ∧
        γ 0 ∈ range ι ∧ (finrank ℝ ℝ : ℝ) / B < lorentzianLength Iₘ γ 0 b := by
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let o := flatTimeOrientation W
  let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have hS : o.coneStructure.IsCauchyHypersurface (range ι) := by
    rw [range_slice]
    exact isCauchyHypersurface_flatSlice W (convex_univ)
      continuous_const.continuousOn t₀
  have hd : finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 := by rw [finrank_prod, finrank_self]
  have hB : 0 < B := zero_lt_one
  have he (p : ℝ) (k : TangentSpace Iₘ (ι p)) (ht : k ∈ o.timecone (ι p))
      (hk : ∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) :
      (hi.isIsometricImmersion one_le_two).nullExpansion D p k = 0 := by
    rw [nullExpansion_flatSlice W (differentiableAt_const _) hi p k ht hk]
    simp
  let l := (finrank ℝ ℝ : ℝ) / B
  have hb : 0 < l + 1 := by unfold l; positivity
  obtain ⟨γ, hγ, h₀, hl⟩ := clock constant_smooth constant_pos hb
  have hlt : l < lorentzianLength Iₘ γ 0 (l + 1) := (lt_add_one l).trans_eq hl.symm
  have hfull : o.IsFutureTimelikeComplete := by
    intro v _ t _
    rw [geodesicDomain_eq_univ_flat W rfl (fun _ _ ↦ differentiableAt_const _)
      zero_lt_one (fun _ _ ↦ le_rfl)]
    exact mem_univ _
  refine ⟨hS, hd, hB, ?_, he, hfull, _, γ, hb, hγ, h₀, hlt⟩
  intro x v _
  exact (ricci_flat_of_deriv_deriv_eq_zero W constant_smooth (finrank_self ℝ) x
    (by simp) v).ge

end Static

section DeSitter

local notation "a" => Real.cosh
local notation "B" => (-(Real.sinh (-1) / Real.cosh (-1)))

/-- Smoothness of the hyperbolic cosine scale. -/
theorem cosh_smooth (s : ℝ) (_ : s ∈ J) : ContDiffAt ℝ 2 a s :=
  Real.contDiff_cosh.contDiffAt

/-- Positivity of the hyperbolic cosine scale. -/
theorem cosh_pos (s : ℝ) (_ : s ∈ J) : 0 < a s := Real.cosh_pos _

local notation "g" => flatMetric ℝ cosh_smooth cosh_pos
local notation "W" => isWarpedProduct_flatMetric (V := ℝ) cosh_smooth cosh_pos

/-- The cosh scale on the spatial line (the covering metric of two-dimensional
de Sitter space) is complete and isolates timelike convergence in
`hawking_lorentzianLength_le`.
The slice contracts at time minus one, yet the clock exceeds the predicted bound. -/
theorem cosh_scale :
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    o.coneStructure.IsCauchyHypersurface (range ι) ∧ finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 ∧
      0 < B ∧ (¬ ∀ x ∈ o.coneStructure.chronoFuture (range ι), NonnegOnTimelikeCone ((D).ricci x)) ∧
      (∀ p : ℝ, ∀ k ∈ o.timecone (ι p), (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) →
        (hi.isIsometricImmersion one_le_two).nullExpansion D p k = -B * √(pseudoInner ℝ k k)) ∧
      o.IsFutureTimelikeComplete ∧
      ∃ (b : ℝ) (γ : ℝ → J × ℝ), 0 < b ∧ o.coneStructure.IsTimelikeCurveOn γ (Icc 0 b) ∧
        γ 0 ∈ range ι ∧ (finrank ℝ ℝ : ℝ) / B < lorentzianLength Iₘ γ 0 b := by
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let o := flatTimeOrientation W
  let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have hS : o.coneStructure.IsCauchyHypersurface (range ι) := by
    rw [range_slice]
    exact isCauchyHypersurface_flatSlice W (convex_univ)
      Real.continuous_cosh.continuousOn t₀
  have hd : finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 := by rw [finrank_prod, finrank_self]
  have hB : 0 < B := neg_pos.mpr
    (div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr neg_one_lt_zero) (Real.cosh_pos _))
  have he (p : ℝ) (k : TangentSpace Iₘ (ι p)) (ht : k ∈ o.timecone (ι p))
      (hk : ∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) :
      (hi.isIsometricImmersion one_le_two).nullExpansion D p k = -B * √(pseudoInner ℝ k k) := by
    rw [nullExpansion_flatSlice W (Real.differentiable_cosh _) hi p k ht hk]
    simp [Real.deriv_cosh]
  let l := (finrank ℝ ℝ : ℝ) / B
  have hb : 0 < l + 1 := by unfold l; positivity
  obtain ⟨γ, hγ, h₀, hl⟩ := clock cosh_smooth cosh_pos hb
  have hlt : l < lorentzianLength Iₘ γ 0 (l + 1) := (lt_add_one l).trans_eq hl.symm
  have hfull : o.IsFutureTimelikeComplete := by
    intro v _ t _
    rw [geodesicDomain_eq_univ_flat W rfl (fun _ _ ↦ Real.differentiable_cosh _)
      zero_lt_one (fun _ _ ↦ Real.one_le_cosh _)]
    exact mem_univ _
  refine ⟨hS, hd, hB, ?_, he, hfull, _, γ, hb, hγ, h₀, hlt⟩
  intro hr
  exact hlt.not_ge (TimeOrientation.hawking_lorentzianLength_le hi hS hd hB
    (fun p k ht hk ↦ (he p k ht hk).le) hr hb.le hγ.isCausalCurveOn h₀)

/-- The complete cosh spacetime isolates the weighted Ricci hypothesis of
`hawking_of_integral_ricci_ge`. Some realizing future timelike normal has
strictly negative weighted integral, despite the contracting initial slice. -/
theorem cosh_scale_integral_ricci_neg :
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    o.coneStructure.IsFutureCauchyHypersurface (range ι) ∧ finrank ℝ (ℝ × ℝ) = finrank ℝ ℝ + 1 ∧
      0 < B ∧ (∀ p : ℝ, ∀ k ∈ o.timecone (ι p),
        (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) →
        (hi.isIsometricImmersion one_le_two).nullExpansion D p k ≤ -B * √(pseudoInner ℝ k k)) ∧
      o.IsFutureTimelikeComplete ∧
      ∃ (p : ℝ) (k : TangentSpace Iₘ (ι p)) (γ : ℝ → J × ℝ),
        (D).IsGeodesicOn γ (Icc 0 1) ∧ velocityWithin Iₘ γ (Icc 0 1) 0 = ⟨ι p, k⟩ ∧
        k ∈ o.timecone (ι p) ∧ (∀ u, pseudoInner ℝ k (mfderiv I₀ Iₘ ι p u) = 0) ∧
        ENNReal.ofReal (√(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ 1) ∧
        let v : ∀ t, TangentSpace Iₘ (γ t) := fun t ↦ (velocityWithin Iₘ γ (Icc 0 1) t).2
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (D).ricci (γ t) (v t) (v t)) < 0 := by
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let hi := (isSpacelikeImmersion_flatSlice W t₀).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  obtain ⟨hS, hd, hB, -, he, hfull, -⟩ := cosh_scale
  have hf := TimeOrientation.isFutureCauchyHypersurface_of_isCauchyHypersurface hS
  refine ⟨hf, hd, hB, fun p k ht hk ↦ (he p k ht hk).le, hfull, ?_⟩
  by_contra hn
  refine TimeOrientation.hawking_of_integral_ricci_ge hi hf hd hB
    (fun p k ht hk ↦ (he p k ht hk).le) ?_ hfull
  exact fun p k γ hg hv ht hk hl ↦ le_of_not_gt fun hlt ↦
    hn ⟨p, k, γ, hg, hv, ht, hk, hl, hlt⟩

end DeSitter

end Counterexample.Hawking
