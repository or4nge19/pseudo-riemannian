/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.FLRW.RicciTransport
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy.DustPropagation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Unique
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuityEquation
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-! # The central observer's causal past, non-vacuously

For `Λ = 3`, radius `a = 2` (so `a > √(3 / Λ) = 1`), `G = ρ₀ = 1` and initial time `0`, the
expanding closed Λ–dust universe exists, solves Einstein's equation for dust, and its conformal
horizon is `r_* = [2 √(3 / 4)]⁻¹ = 1 / √3 < 1`: no point of the initial slice at polar angle
`χ ≥ 1` causally precedes the central worldline. -/

public section

open Set Filter Real PseudoRiemannian PseudoRiemannian.FLRW
open scoped Manifold ContDiff Topology EuclideanSpace

namespace FLRWCausalTest

theorem conformalHorizon_lt_one : conformalHorizon 3 2 < 1 := by
  unfold conformalHorizon
  have h : (1 : ℝ) / 2 < √(3 / 3 - ((2 : ℝ) ^ 2)⁻¹) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [inv_lt_one_iff₀]
  right
  linarith

/-- **The deformation region is never seen**, for explicit constants. -/
theorem exists_flrw_not_causalLE :
    ∃ t₁ s, ∃ h : IsFriedmannScale 3 1 1 2 0 t₁ s, Tendsto s atTop atTop ∧
      ∀ (C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
          (timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        (∀ p, ∀ w ∈ C.cone p, letI := (flrwMetric h).toPseudoInnerProductSpace
          letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 3))
            (timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          PseudoInnerProductSpace.IsFutureCausal
            (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) p) w) →
      ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        1 ≤ arccos ((x : EuclideanSpace ℝ (Fin 4)) 0) →
        ∀ (t : ℝ) (ht : t ∈ timeAxis t₁),
          ¬ C.CausalLE ((⟨0, h.lt⟩ : timeAxis t₁), x) ((⟨t, ht⟩ : timeAxis t₁), pole) := by
  obtain ⟨t₁, s, h, hs⟩ := exists_isFriedmannScale (Λ := 3) (G := 1) (ρ₀ := 1) (a := 2)
    (by norm_num) (by norm_num) (by norm_num) 0
  exact ⟨t₁, s, h, hs, fun C hC x hx t ht ↦ h.not_causalLE_of_conformalHorizon_lt (by norm_num)
    (by norm_num) (by norm_num) conformalHorizon_lt_one hx ht hC⟩

open CovariantDerivative in
/-- On a closed Einstein–dust solution with positive density the material Ricci derivative
really is nonzero at the initial pole. The shifted tensor evaluates to `4π` on the observer. -/
theorem exists_flrw_material_ricci_ne_zero :
    ∃ t₁ s, ∃ h : IsFriedmannScale 3 1 1 2 0 t₁ s,
      letI := (flrwMetric h).toPseudoInnerProductSpace
      let I := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)
      let X := timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      let D := pseudoLeviCivitaConnection I X
      let x : X := ((⟨0, h.lt⟩ : timeAxis t₁), pole)
      let U := liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (RobertsonWalker.unitTime (timeAxis t₁))
      D.homBundle (D.homBundle (trivial I X ℝ)) D.ricci x (U x) ≠ 0 := by
  obtain ⟨t₁, s, h, _⟩ := exists_isFriedmannScale (Λ := 3) (G := 1) (ρ₀ := 1) (a := 2)
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨t₁, s, h, ?_⟩
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let I := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)
  let X := timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let x : X := ((⟨0, h.lt⟩ : timeAxis t₁), pole)
  let D := pseudoLeviCivitaConnection I X
  let U := liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (RobertsonWalker.unitTime (timeAxis t₁))
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hUU : pseudoInner ℝ (U x) (U x) = -1 :=
    (hW.inner_inlT_inlT x _ _).trans (RobertsonWalker.inner_unitTime_self
      (RobertsonWalker.inner_base _) x.1)
  have hn : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let ρ := fun y : X ↦ 1 * ((2 : ℝ) / s y.1) ^ 3
  have hE : D.SatisfiesEinstein 3 (8 * π * 1) (dust ρ U) := h.satisfiesEinstein_flrwMetric
  have hRic := (satisfiesEinstein_iff_ricci_eq (cov := D) (by rw [hn]; decide)).1 hE x
  have hρ : ρ x = 1 := by change 1 * ((2 : ℝ) / s 0) ^ 3 = 1; rw [h.init]; norm_num
  have hg : (PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
    ℝ)
      (U x) (U x) = -1 := (PseudoInnerProductSpace.real_pseudoInnerSL_apply _ _).trans hUU
  have hQ : D.ricci x - ((3 : ℝ) • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ≠ 0 := by
    intro he
    have hx := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (U x) (U x)) he
    rw [hRic, metricTrace_dust, hUU, hρ, hn] at hx
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply, dust_apply, hρ, hUU, hg]
      at hx
    norm_num at hx
  change D.homBundle (D.homBundle (trivial I X ℝ)) D.ricci x (U x) ≠ 0
  rw [h.homBundle_ricci x]
  have hd : 0 < deriv s (0 : ℝ) := (h.deriv_eq h.lt).symm ▸ Real.sqrt_pos.2 (h.rhs_pos 0 h.lt)
  exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num)
    (div_ne_zero hd.ne' (h.pos 0 h.lt).ne'))) hQ

section Rescaling

open Bundle CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {U : (x : M) → TangentSpace I x}
  {a ρ : M → ℝ} {x : M}

/-- The same dust tensor can be represented by velocities with different derivatives. -/
example [∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)] (ha : ∀ y, a y ≠ 0) :
    dust (fun y ↦ ρ y / a y ^ 2) (a • U) = dust ρ U := by
  funext y
  ext v w
  simp only [dust_apply, Pi.smul_apply', real_pseudoInner_smul_left]
  field_simp [ha y]

/-- Agreement of the two velocities at the event does not suffice for expansion transport. -/
example [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ha : MDiffAt a x) (hU : MDiffAt (T% U) x) (hax : a x = 1)
    (hda : mvfderiv I a x (U x) ≠ 0)
    {R : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    {Q : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hQ : Q ≠ 0)
    (h : cov.homBundle (cov.homBundle (trivial I M ℝ)) R x (U x) = -cov.divergence U x • Q) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) R x ((a • U) x) ≠
      -cov.divergence (a • U) x • Q := by
  simp only [Pi.smul_apply', hax, one_smul, cov.divergence_smul hU ha, one_mul]
  intro hr
  have hz := smul_left_injective ℝ (m := Q) hQ (h.symm.trans hr)
  exact hda (by linarith)

end Rescaling

section TransportEndpoints

open MeasureTheory

/-- An unbounded nonintegrable coefficient permits escape from zero. -/
example : ∃ A f : ℝ → ℝ, ContinuousOn A (Ioo 0 1) ∧ ¬ IntervalIntegrable A volume 0 1 ∧
    ContinuousOn f (Icc 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (A t * f t) t) ∧ f 0 = 0 ∧ f 1 ≠ 0 := by
  refine ⟨fun t ↦ t⁻¹, fun t ↦ t, ?_, by norm_num [intervalIntegrable_inv_iff],
    continuous_id.continuousOn, ?_, rfl, one_ne_zero⟩
  · intro t ht
    exact (continuousAt_inv₀ ht.1.ne').continuousWithinAt
  · intro t ht
    simpa [ht.1.ne'] using hasDerivAt_id' t

/-- The flat equation admits a jump if the initial trace is discarded. -/
example : ∃ f : ℝ → ℝ, f 0 = 0 ∧ f 1 ≠ 0 ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 t := by
  refine ⟨fun t ↦ if t = 0 then 0 else 1, by simp, by simp, ?_⟩
  intro t ht
  apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds ht.1.ne'] with y hy
  simp [hy]

/-- Parallelity on a disconnected open time set leaves the constants independent. -/
example : ∃ f : ℝ → ℝ, f (-1) = 0 ∧ f 1 ≠ 0 ∧
    ∀ t ∈ ({0}ᶜ : Set ℝ), HasDerivAt f 0 t := by
  refine ⟨fun t ↦ if 0 < t then 1 else 0, by norm_num, by norm_num, ?_⟩
  intro t ht
  have hne : t ≠ 0 := ht
  rcases lt_or_gt_of_ne hne with h | h
  · apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    simp [not_lt_of_gt hu]
  · apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    simp [hu]

/-- A scalar solution of the continuity equation whose instantaneous expansion tends to
minus infinity at a finite future time and whose density tends to one there. -/
example : ∃ θ ρ : ℝ → ℝ, IntervalIntegrable θ volume (-1) 0 ∧
    Tendsto θ (𝓝[<] 0) atBot ∧ (∀ t, 0 < ρ t) ∧ Tendsto ρ (𝓝[<] 0) (𝓝 1) ∧
    ∀ t < 0, HasDerivAt ρ (-(θ t) * ρ t) t := by
  refine ⟨Real.log, fun t ↦ Real.exp (t - t * Real.log t), intervalIntegral.intervalIntegrable_log',
    Real.tendsto_log_nhdsLT_zero, fun _ ↦ Real.exp_pos _, ?_, ?_⟩
  · have hc := (continuous_id.sub Real.continuous_mul_log).rexp
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · intro t ht
    convert ((hasDerivAt_id' t).sub (Real.hasDerivAt_mul_log ht.ne)).exp using 1
    simp only [Pi.sub_apply]
    ring

end TransportEndpoints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``absolutelyContinuousOnInterval_of_hasDerivAt_of_intervalIntegrable,
    ``IntervalIntegrable.absolutelyContinuousOnInterval_exp_integral,
    ``AbsolutelyContinuousOnInterval.eq_exp_neg_integral_smul,
    ``eq_exp_neg_integral_smul_of_differentiableOn_of_ae,
    ``eq_exp_neg_integral_smul_of_hasDerivAt,
    ``AbsolutelyContinuousOnInterval.le_exp_integral_mul_add_integral,
    ``norm_le_exp_integral_mul_add_integral_of_norm_deriv_le,
    ``eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable,
    ``CovariantDerivative.hasDerivAt_readout_comp,
    ``CovariantDerivative.eqOn_comp_of_covariantDerivative_eq_of_integrableAtFilter,
    ``CovariantDerivative.eqOn_comp_of_covariantDerivative_eq_of_eventually_le,
    ``CovariantDerivative.continuousWithinAt_connectionCoeff_apply,
    ``CovariantDerivative.eqOn_comp_of_covariantDerivative_eq,
    ``IsMIntegralCurveOn.eqOn_of_covariantDerivative_eq,
    ``CovariantDerivative.eqOn_of_covariantDerivative_eq_of_eventually_le,
    ``CovariantDerivative.eqOn_of_covariantDerivative_eq,
    ``CovariantDerivative.eqOn_of_covDerivAlong_eq,
    ``CovariantDerivative.IsPseudoMetricCompatible.eq_dust_source_along,
    ``CovariantDerivative.IsPseudoMetricCompatible.eq_dust_source_of_isMIntegralCurveOn,
    ``IsMIntegralCurveAt.hasDerivAt_comp_divergence_smul,
    ``IsMIntegralCurveOn.eq_exp_neg_integral_divergence_mul,
    ``IsMIntegralCurveOn.tendsto_density_atTop_iff,
    ``PseudoRiemannian.dust_eq_smul,
    ``PseudoRiemannian.metricTrace_dust,
    ``PseudoRiemannian.mdifferentiableAt_dust,
    ``PseudoRiemannian.mdifferentiableAt_of_dust_source,
    ``CovariantDerivative.IsPseudoMetricCompatible.homBundle_dust_apply,
    ``CovariantDerivative.IsPseudoMetricCompatible.homBundle_dust_of_continuity,
    ``CovariantDerivative.IsPseudoMetricCompatible.homBundle_of_dust_source,
    ``CovariantDerivative.IsPseudoMetricCompatible.homBundle_sub_dust_source_eq_zero_iff,
    ``CovariantDerivative.SatisfiesEinstein.homBundle_ricci_of_dust,
    ``PseudoRiemannian.IsWarpedProduct.divergence_liftB_add_liftF,
    ``PseudoRiemannian.IsWarpedProduct.divergence_liftB,
    ``PseudoRiemannian.FLRW.IsFriedmannScale.divergence_unitTime,
    ``PseudoRiemannian.FLRW.IsFriedmannScale.homBundle_ricci,
    ``FLRWCausalTest.exists_flrw_material_ricci_ne_zero]
  for name in declarations do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} depends on additional axioms {extra}"

end FLRWCausalTest
