/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Analysis.Calculus.Variation
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Horismos
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CurvatureInChart.Jet
import tests.Counterexamples.KinkLine
import tests.Counterexamples.NullIndex
import tests.Counterexamples.NormalDomainBoundary
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Variation
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Hypotheses of the second variation formula

Two line metrics and a constant bilinear form on the plane separate invertibility,
second differentiability and symmetry. Two endpoint curves with identical two-jets
can disagree at every nonzero parameter.
-/

open ContinuousLinearMap Filter PseudoRiemannian
open scoped Topology ContDiff

namespace Counterexample.SecondVariation

/-- Invertibility in `hasDerivAt_deriv_sq_speed`. For `X(r) = r` and `Y(r) = 1` the proposed
right side at zero vanishes because the metric does. The actual second derivative is two. -/
theorem degenerate_line :
    ∃ g : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ,
      ContDiff ℝ ∞ g ∧ (∀ x u v, g x u v = g x v u) ∧ g 0 = 0 ∧
      HasDerivAt (deriv (fun r ↦ g r 1 1)) 2 0 ∧
      ¬ HasDerivAt (deriv (fun r ↦ g r 1 1)) 0 0 := by
  let g := fun x : ℝ ↦ x ^ 2 • ContinuousLinearMap.mul ℝ ℝ
  have he : deriv (fun r ↦ g r 1 1) = fun r ↦ 2 * r := by
    funext r
    simp [g]
  have hd : HasDerivAt (deriv (fun r ↦ g r 1 1)) 2 0 := by
    rw [he]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
  refine ⟨g, ?_, ?_, ?_, hd, fun h ↦ ?_⟩
  · rw [← contDiffOn_univ, contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v
    simp only [g, smul_apply, smul_eq_mul]
    fun_prop
  · intro x u v
    simp [g, mul_comm u v]
  · ext
    simp [g]
  · exact two_ne_zero (hd.unique h)

/-- Metric regularity in `hasDerivAt_deriv_sq_speed`. The metric `1 + r + r |r|` is `C¹`
and invertible at zero. Along `X(r) = r`, `Y(r) = 1`, no second derivative exists there. -/
theorem kink_line :
    ∃ g : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ,
      ContDiff ℝ 1 g ∧ (∀ x u v, g x u v = g x v u) ∧ (g 0).IsInvertible ∧
      ¬ DifferentiableAt ℝ (deriv (fun r ↦ g r 1 1)) 0 := by
  let g := fun x : ℝ ↦ (1 + Kink.kink x) • ContinuousLinearMap.mul ℝ ℝ
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [← contDiffOn_univ, contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v
    simp only [g, smul_apply, smul_eq_mul]
    exact ((contDiff_const.add Kink.contDiff_kink).mul contDiff_const).contDiffOn
  · intro x u v
    simp [g, mul_comm u v]
  · apply isInvertible_of_nondegenerate
    intro v hv
    simpa [g, Kink.kink] using hv 1
  · have he : deriv (fun r ↦ g r 1 1) = fun r ↦ 1 + 2 * |r| := by
      funext r
      simpa [g] using ((Kink.hasDerivAt_kink r).const_add 1).deriv
    rw [he]
    intro hd
    refine not_differentiableAt_abs_zero ?_
    convert (hd.sub (differentiableAt_const 1)).const_mul (1 / 2 : ℝ) using 1
    funext s
    simp only [Pi.sub_apply]
    ring

/-- Symmetry in `hasDerivAt_deriv_sq_speed`. At constant base point the Christoffel symbols
vanish. For the velocity `(1, r²)` the squared speed is `3r²`, while twice the pairing of the
second velocity derivative with the velocity is eight at zero. -/
theorem asymmetric_plane :
    ∃ B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ,
      B.IsInvertible ∧ B (1, 0) (0, 1) ≠ B (0, 1) (1, 0) ∧
      HasDerivAt (deriv (fun r : ℝ ↦ B (1, r ^ 2) (1, r ^ 2))) 6 0 ∧
      2 * B (0, 2) (1, 0) = 8 ∧
      ¬ HasDerivAt (deriv (fun r : ℝ ↦ B (1, r ^ 2) (1, r ^ 2))) (2 * B (0, 2) (1, 0)) 0 := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let h := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := f.smulRight h + h.smulRight (f + f)
  have he (u v : ℝ × ℝ) : B u v = u.1 * v.2 + u.2 * (v.1 + v.1) := by
    simp [B, f, h, mul_add]
  have hdB : HasDerivAt (deriv (fun r : ℝ ↦ B (1, r ^ 2) (1, r ^ 2))) 6 0 := by
    have hs : (fun r : ℝ ↦ B (1, r ^ 2) (1, r ^ 2)) = fun r ↦ 3 * r ^ 2 := by
      funext r
      rw [he]
      dsimp only
      ring
    have hd : deriv (fun r : ℝ ↦ 3 * r ^ 2) = fun r ↦ 6 * r := by
      funext r
      rw [deriv_const_mul _ (by fun_prop), (hasDerivAt_pow 2 r).deriv]
      norm_num
      ring
    rw [hs, hd]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 6
  refine ⟨B, isInvertible_of_nondegenerate ?_, ?_, hdB, ?_, ?_⟩
  · intro u hu
    apply Prod.ext
    · simpa [he] using hu (0, 1)
    · have h₀ := hu (1, 0)
      norm_num [he] at h₀
      simpa using h₀
  · norm_num [he]
  · norm_num [he]
  · intro hd
    have hbad := hdB.unique hd
    norm_num [he] at hbad

/-- Distinct endpoints in `exists_variation_with_endpoints`. Take all three coefficient
fields zero on the whole line and both endpoints at zero. The constant and cubic endpoint
curves have matching two-jets but cannot be the restriction of one variation there. -/
theorem coincident_endpoint_germs :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ R 0 = 0 ∧ deriv R 0 = 0 ∧ deriv (deriv R) 0 = 0 ∧
      ¬ ∃ X : ℝ → ℝ → ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), X r 0 = 0 ∧ X r 0 = R r := by
  let R (r : ℝ) := r ^ 3
  have hd : deriv R = fun r ↦ 3 * r ^ 2 := by
    funext r
    simp [R]
  refine ⟨R, by unfold R; fun_prop, by simp [R], by simp [hd], ?_, ?_⟩
  · rw [hd, deriv_const_mul _ (by fun_prop)]
    simp
  · rintro ⟨X, hX⟩
    have h : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (X r 0 = 0 ∧ X r 0 = R r) ∧ r ≠ 0 :=
      (hX.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨r, hr, hne⟩ := h.exists
    exact (pow_ne_zero 3 hne) (hr.2.symm.trans hr.1)

/-- The coincident endpoint obstruction also rules out exact interpolation on the line. -/
theorem coincident_endpoints :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ R 0 = 0 ∧ deriv R 0 = 0 ∧ deriv (deriv R) 0 = 0 ∧
      ¬ ∃ X : ℝ → ℝ → ℝ, ∀ r, X r 0 = 0 ∧ X r 0 = R r := by
  obtain ⟨R, hR, h₀, h₁, h₂, h⟩ := coincident_endpoint_germs
  exact ⟨R, hR, h₀, h₁, h₂, fun ⟨X, hX⟩ ↦ h ⟨X, Eventually.of_forall hX⟩⟩

end Counterexample.SecondVariation

section

open Bundle Set Filter CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open PseudoRiemannian.TimeOrientation
open scoped Manifold ContDiff Topology

namespace Counterexample.NullIndex

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace
local notation "I₁" => 𝓘(ℝ, ℝ × ℝ)
local notation "H₁" => EuclideanHalfSpace 1

/-- At the boundary of the spacelike ray `(0,-s)`, the null geodesic `(t,t)` reaches
the horismos at `(1,1)` without being normal. The inward velocity pairs to one,
so the one-sided inequality is strict. -/
theorem half_ray_not_normal :
    letI := isLorentzian_prodDiff ℝ
    letI : IsContMDiffPseudoRiemannianBundle I₁ ω (ℝ × ℝ) (TangentSpace I₁ : ℝ × ℝ → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let o := ofField (I := I₁) (fun _ ↦ ((1, 0) : ℝ × ℝ)) (continuous_mk_const _)
      fun _ ↦ time_timelike
    let ι := fun s : H₁ ↦ ((0, -s.val 0) : ℝ × ℝ)
    let D := trivialTangent ℝ (ℝ × ℝ)
    let k := ((1, 1) : ℝ × ℝ)
    let v : TangentBundle I₁ (ℝ × ℝ) := ⟨ι 0, k⟩
    let γ := D.maximalGeodesic v
    let S := Icc (0 : ℝ) 1
    let u : TangentSpace (𝓡∂ 1) (0 : H₁) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    D.IsPseudoLeviCivitaConnection ∧ ContMDiffAt (𝓡∂ 1) I₁ 2 ι 0 ∧
      ¬(𝓡∂ 1).IsInteriorPoint (0 : H₁) ∧ (∀ t ∈ S, (I₁).IsInteriorPoint (γ t)) ∧
      D.IsGeodesicOn γ S ∧ velocityWithin I₁ γ S 0 = v ∧
      k ∈ o.coneStructure.cone (ι 0) ∧ pseudoInner ℝ k k = 0 ∧
      γ 1 ∈ o.coneStructure.horismosFuture (range ι) ∧
      pseudoInner ℝ k (mfderiv (𝓡∂ 1) I₁ ι 0 u) = 1 ∧
      ¬o.IsFutureNullNormal (𝓡∂ 1) ι 0 k := by
  let _ := isLorentzian_prodDiff ℝ
  let _ : IsContMDiffPseudoRiemannianBundle I₁ ω (ℝ × ℝ) (TangentSpace I₁ : ℝ × ℝ → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let k := ((1, 1) : ℝ × ℝ)
  let ι := fun s : H₁ ↦ ((0, -s.val 0) : ℝ × ℝ)
  let f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod 0 (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0))
  have hi : ι = f ∘ extChartAt (𝓡∂ 1) (0 : H₁) := rfl
  have hc : ContMDiffAt (𝓡∂ 1) I₁ 2 ι 0 := by
    rw [hi]
    exact f.contDiff.contMDiff.contMDiffAt.comp 0
      contMDiffAt_extChartAt
  let u : TangentSpace (𝓡∂ 1) (0 : H₁) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : mfderiv (𝓡∂ 1) I₁ ι 0 u = ((0, -1) : ℝ × ℝ) := by
    rw [hi, mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr f.differentiableAt)
      (mdifferentiableAt_extChartAt (mem_chart_source H₁ _)), mfderiv_extChartAt_self,
      mfderiv_eq_fderiv, f.hasFDerivAt.fderiv]
    suffices f (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = (0, -1) from this
    simp [f]
  have hp : pseudoInner ℝ k (mfderiv (𝓡∂ 1) I₁ ι 0 u) = 1 := by rw [he]; simp [k]
  have hco : PseudoInnerProductSpace.coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff]; simp
  obtain ⟨hd, hγ⟩ := maximalGeodesic_trivialTangent (ι 0) k 1
  obtain ⟨hg, h0⟩ := (trivialTangent ℝ (ℝ × ℝ)).isGeodesicOn_maximalGeodesic_Icc
    zero_lt_one hd
  refine ⟨isPseudoLeviCivitaConnection_trivialTangent, hc,
    Counterexample.NormalDomainBoundary.not_isInteriorPoint_zero,
    fun _ _ ↦ BoundarylessManifold.isInteriorPoint, hg, h0, ?_, by simp, ?_, hp, ?_⟩
  · have hh : IsFutureCausal ((1, 0) : ℝ × ℝ) k := by
      simp [IsFutureCausal, IsCausal, k]
    exact mem_coneStructure_ofField_cone.mpr hh
  · have hz : ι 0 = 0 := by exact Prod.ext rfl (neg_zero : -(0 : ℝ) = 0)
    have heq : (trivialTangent ℝ (ℝ × ℝ)).maximalGeodesic ⟨ι 0, k⟩ 1 = k :=
      hγ.trans (by rw [hz, one_smul, zero_add])
    let o := ofField (I := I₁) (fun _ ↦ ((1, 0) : ℝ × ℝ)) (continuous_mk_const _)
      fun _ ↦ time_timelike
    suffices k ∈ o.coneStructure.horismosFuture (range ι) from
      (congrArg (fun y ↦ y ∈ o.coneStructure.horismosFuture (range ι)) heq).mpr this
    constructor
    · refine ⟨ι 0, ⟨0, rfl⟩, (causalLE_ofField_const_iff hco time_timelike).mpr (.inr ?_)⟩
      rw [hz, sub_zero]
      simp [IsFutureCausal, IsCausal, k]
    · rintro ⟨_, ⟨s, rfl⟩, h⟩
      have hh := ((chronoLT_ofField_const_iff hco time_timelike).mp h).1
      unfold IsTimelike at hh
      simp [k, ι] at hh
      exact (not_lt.mpr (le_trans (le_add_of_nonneg_right s.property) (le_abs_self _))) hh
  · intro hn
    exact one_ne_zero (hp.symm.trans (hn.pseudoInner_mfderiv u))

end Counterexample.NullIndex

end

open Lean Elab Command CovariantDerivative.IsPseudoLeviCivitaConnection in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``exists_variation_with_endpoints,
    ``CovariantDerivative.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff,
    ``CovariantDerivative.continuousLinearMapAt_pullbackWithin_self,
    ``continuousLinearMapAt_velocity,
    ``CovariantDerivative.continuousLinearMapAt_acceleration,
    ``continuousLinearMapAt_velocityWithin,
    ``CovariantDerivative.continuousLinearMapAt_accelerationWithin,
    ``CovariantDerivative.velocity_acceleration_eq_iff,
    ``CovariantDerivative.exists_curve_velocity_acceleration,
    ``CovariantDerivative.exists_variation_of_forall_chart,
    ``CovariantDerivative.exists_variation_in_chart,
    ``CovariantDerivative.exists_piecewise_variation_with_endpoints,
    ``Counterexample.NormalDomainBoundary.not_exists_variation_at_boundary,
    ``Counterexample.NormalDomainBoundary.not_exists_unit_velocity_acceleration,
    ``PseudoRiemannian.fderiv_apply_eq_apply_christoffel_add,
    ``PseudoRiemannian.contDiffAt_christoffel_family,
    ``ContDiffAt.christoffel,
    ``PseudoRiemannian.contDiffAt_christoffel,
    ``PseudoRiemannian.fderiv_christoffel_comm,
    ``PseudoRiemannian.christoffel_secondVariation_eq,
    ``PseudoRiemannian.hasDerivAt_apply_apply_christoffel,
    ``PseudoRiemannian.hasDerivAt_sq_speed,
    ``PseudoRiemannian.hasDerivAt_deriv_sq_speed,
    ``PseudoRiemannian.contDiffOn_formInChart_of_contMDiffVectorBundle,
    ``PseudoRiemannian.contDiffOn_metricInChart_of_contMDiffVectorBundle,
    ``PseudoRiemannian.contDiffOn_formInChart,
    ``PseudoRiemannian.contDiffOn_metricInChart,
    ``PseudoRiemannian.metricInChart_eq_formInChart,
    ``PseudoRiemannian.hasDerivAt_sq_speed_of_variation,
    ``CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_sq_speed_of_variation,
    ``CovariantDerivative.continuousLinearMapAt_curvatureTensor_fderivWithin,
    ``continuousLinearMapAt_curvatureTensor_of_mem_interior,
    ``metricInChart_riemannInChartLM_eq_neg_inner_tidalMap,
    ``continuousLinearMapAt_covDerivWithin_eq_christoffel,
    ``indexFormIntegrand_eq_metricInChart,
    ``ModelWithCorners.IsInteriorPoint.exists_curve_velocity,
    ``Manifold.ConeStructure.eventually_chronoLT_of_sub_velocityWithin_mem,
    ``CovariantDerivative.acceleration_comp_of_eventually_differentiableAt,
    ``CovariantDerivative.acceleration_comp,
    ``CovariantDerivative.acceleration_comp_affine,
    ``CovariantDerivative.acceleration_const,
    ``PseudoRiemannian.exists_timelike_variation_of_inner_acceleration_lt_indexForm,
    ``PseudoRiemannian.inner_velocity_nonneg_of_notMem_chronoFuture_of_contMDiffAt,
    ``PseudoRiemannian.inner_velocity_nonneg_of_notMem_chronoFuture,
    ``PseudoRiemannian.TimeOrientation.isFutureNullNormal_of_notMem_chronoFuture,
    ``Counterexample.NullIndex.half_ray_not_normal,
    ``lt_of_velocityWithin_Icc_eq,
    ``ContDiffAt.hasDerivAt_deriv_comp,
    ``PseudoInnerProductSpace.IsCausal.inner_self_neg_of_orthogonal_image,
    ``PseudoRiemannian.TimeOrientation.IsClosedFutureTrappedSurface.boundarylessManifold,
    ``PseudoRiemannian.TimeOrientation.eventually_isTimelikeCurveOn_of_chart,
    ``PseudoRiemannian.TimeOrientation.exists_timelike_variation_of_indexFormIntegrand_pos,
    ``PseudoRiemannian.TimeOrientation.mem_cone_iff_of_isPreconnected,
    ``PseudoRiemannian.TimeOrientation.affine_time_le_one_of_nonnegOnNullCone,
    ``PseudoRiemannian.TimeOrientation.affine_time_le_one_of_mem_horismosFuture,
    ``PseudoRiemannian.exists_timelike_variation_of_indexForm_pos,
    ``PseudoRiemannian.submanifoldIndexForm_nonpos_of_horismos,
    ``PseudoRiemannian.mem_chronoFuture_of_integral_ricci_gt,
    ``PseudoRiemannian.integral_ricci_le_of_horismos,
    ``PseudoRiemannian.nullExpansion_ge_of_horismos,
    ``PseudoRiemannian.mem_chronoFuture_of_affine_time_gt,
    ``PseudoRiemannian.affine_time_le_of_horismos,
    ``Counterexample.NullIndex.zero_expansion_roundSphere,
    ``Counterexample.NullIndex.beyond_vertex_roundSphere,
    ``Counterexample.NullIndex.index_fields_roundSphere,
    ``Counterexample.NullIndex.nonaffine_roundSphere,
    ``Counterexample.SecondVariation.degenerate_line,
    ``Counterexample.SecondVariation.kink_line,
    ``Counterexample.SecondVariation.asymmetric_plane,
    ``Counterexample.SecondVariation.coincident_endpoint_germs,
    ``Counterexample.SecondVariation.coincident_endpoints] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
