/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.CurveDynamics
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.SprayFlow
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential

/-!
# Native geodesic regressions

Affine Minkowski lines follow the native spray, for every causal character of velocity: they are
geodesics on `ℝ`, on closed intervals, after affine changes of parameter and reversal, and
geodesics with given initial velocity exist. Their maximal geodesics are defined for all time,
rescale with the initial velocity and read through `exp`, whose domain is star-shaped and open,
and `exp` is smooth on it. A cubic curve has zero acceleration at zero but its velocity is not an
integral-curve germ there: the neighbourhood quantifier is essential even for analytic curves on
the flat line.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace Filter CurveDynamicsRegression
open scoped Manifold ContDiff Topology

namespace GeodesicSprayRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

-- This applies to stationary, timelike, spacelike and null initial velocities alike.
theorem line_isGeodesicOn (p v : P) : (trivialTangent ℝ P).IsGeodesicOn (line p v) Set.univ :=
  ((trivialTangent ℝ P).isGeodesicOn_univ_iff_acceleration_eq_zero _
    (((line_smooth p v 2).velocity (m := 1) (by norm_num)).mdifferentiable one_ne_zero)).mpr
    (acceleration_line p v)

/-- A line is a geodesic on the closed interval `[0, 1]`, with one-sided velocities at the ends, and
its acceleration within `[0, 1]` vanishes there, ends included. -/
example (p v : P) : (trivialTangent ℝ P).IsGeodesicOn (line p v) (Set.Icc 0 1) ∧
    (trivialTangent ℝ P).accelerationWithin (line p v) (Set.Icc 0 1) 1 = 0 := by
  have h := (line_isGeodesicOn p v).mono (Set.subset_univ _) (uniqueDiffOn_Icc zero_lt_one)
  exact ⟨h, (isGeodesicOn_iff_accelerationWithin_eq_zero.mp h).2 1 ⟨zero_le_one, le_rfl⟩⟩

/-- Affine changes of parameter carry the line to a geodesic, here `t ↦ p + (2 t + 3) v`. -/
example (p v : P) : (trivialTangent ℝ P).IsGeodesicOn (fun t ↦ line p v (2 * t + 3)) Set.univ :=
  (line_isGeodesicOn p v).comp_mul_add 2 3

/-- Reversing the parameter carries the line to a geodesic. -/
example (p v : P) : (trivialTangent ℝ P).IsGeodesicOn (fun t ↦ line p v (-t)) Set.univ := by
  simpa using (line_isGeodesicOn p v).comp_neg

/-- A constant curve is a geodesic near every parameter. -/
example (p : P) (t : ℝ) : (trivialTangent ℝ P).IsGeodesicAt (fun _ ↦ p) t :=
  isGeodesicAt_const p

/-- Geodesics with any initial velocity exist, here in the plane. -/
example (v₀ : TangentBundle I P) :
    ∃ γ : ℝ → P, velocity I γ 0 = v₀ ∧ (trivialTangent ℝ P).IsGeodesicAt γ 0 :=
  (trivialTangent ℝ P).exists_isGeodesicAt BoundarylessManifold.isInteriorPoint 0

example : ContMDiff (I).tangent (I).tangent.tangent ∞ (T% (trivialTangent ℝ P).geodesicSpray) :=
  (trivialTangent ℝ P).contMDiff_geodesicSpray (by simp)

example (v₀ : TangentBundle I P) :
    ∃ ε > (0 : ℝ), ∃ U : Set (TangentBundle I P), IsOpen U ∧ v₀ ∈ U ∧
      ∃ F : ℝ × TangentBundle I P → TangentBundle I P,
        ContMDiff (𝓘(ℝ).prod (I).tangent) (I).tangent 1 F ∧ (∀ v, F (0, v) = v) ∧
        (∀ v ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, v))
          (trivialTangent ℝ P).geodesicSpray (Set.Ioo (-ε) ε)) ∧
        ∀ v ∈ U, ∀ t ∈ Set.Ioo (-ε) ε,
          velocity I (fun s ↦ (F (s, v)).proj) t = F (t, v) :=
  (trivialTangent ℝ P).exists_contMDiff_geodesicSpray_flow (n := 1) le_rfl v₀

/-- Two geodesics with one common velocity agree: here the line and itself reparametrized by a
translation of `0`. -/
example (p v : P) : Set.EqOn (line p v) (fun t ↦ line p v (1 * t + 0)) Set.univ :=
  (line_isGeodesicOn p v).eqOn (by simpa using (line_isGeodesicOn p v).comp_mul_add 1 0)
    isPreconnected_univ (Set.mem_univ 0) (by simp)

/-- The maximal geodesic of a line is defined for all time. -/
example (p v : P) : (trivialTangent ℝ P).geodesicDomain (velocity I (line p v) 0) = Set.univ := by
  have h := (line_isGeodesicOn p v).subset_geodesicDomain isPreconnected_univ (Set.mem_univ 0)
  rw [velocityWithin_univ] at h
  exact Set.eq_univ_of_univ_subset h

/-- Along a line, `γ(t) = exp (t γ'(0))`. -/
example (p v : P) (t : ℝ) :
    line p v t = (trivialTangent ℝ P).expAt (line p v 0) (t • (velocity I (line p v) 0).2) := by
  have h := (line_isGeodesicOn p v).eq_expAt isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ t)
  rwa [velocityWithin_univ] at h

/-- Rescaling the initial velocity rescales the maximal geodesic: `γ_{2 v}(t) = γ_v(2 t)`. -/
example (v : TangentBundle I P) (t : ℝ) :
    (trivialTangent ℝ P).maximalGeodesic ⟨v.proj, (2 : ℝ) • v.2⟩ t =
      (trivialTangent ℝ P).maximalGeodesic v (2 * t) :=
  (trivialTangent ℝ P).maximalGeodesic_smul_apply two_ne_zero t

/-- The domain of `exp_p` is star-shaped and open. -/
example (p : P) :
    StarConvex ℝ 0 ((trivialTangent ℝ P).expDomainAt p) ∧
      IsOpen ((trivialTangent ℝ P).expDomainAt p) :=
  ⟨(trivialTangent ℝ P).starConvex_expDomainAt p, (trivialTangent ℝ P).isOpen_expDomainAt p⟩

/-- `exp` is smooth on its domain. -/
example : ContMDiffOn (I).tangent I ∞ (trivialTangent ℝ P).exp (trivialTangent ℝ P).expDomain :=
  (trivialTangent ℝ P).contMDiffOn_exp (n := ⊤) le_top

example (t : ℝ) : ¬ (trivialTangent ℝ ℝ).IsGeodesicAt square t := by
  intro h
  have hzero := (((trivialTangent ℝ ℝ).isGeodesicAt_iff_eventually_acceleration_eq_zero square
    (Eventually.of_forall fun u ↦
      ((square_smooth 2 u).velocity (m := 1) (by norm_num)).mdifferentiableAt
        one_ne_zero)).mp h).self_of_nhds
  have hreal := congrArg (fromTangentSpace (𝕜 := ℝ) (square t)) hzero
  change (show ℝ from (trivialTangent ℝ ℝ).acceleration square t) = 0 at hreal
  rw [acceleration_square] at hreal
  norm_num at hreal

/-- On a single parameter every curve is a geodesic, as every curve is an integral curve there
(Mathlib's convention for `IsMIntegralCurveOn`): here the square, which is a geodesic near no
parameter. -/
example : (trivialTangent ℝ ℝ).IsGeodesicOn square {0} :=
  isMIntegralCurveOn_singleton _ 0

@[expose] def cubic : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun t ↦ t ^ 3, contMDiff_iff_contDiff.mpr (contDiff_id.pow 3)⟩

theorem cubic_smooth (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n cubic :=
  contMDiff_iff_contDiff.mpr (contDiff_id.pow 3)

theorem deriv_cubic (t : ℝ) : deriv cubic t = 3 * t ^ 2 := by
  exact (hasDerivAt_pow 3 t).deriv

theorem acceleration_cubic (t : ℝ) :
    (show ℝ from (trivialTangent ℝ ℝ).acceleration cubic t) = 6 * t := by
  rw [acceleration_trivialTangent cubic (cubic_smooth 2 t)]
  change deriv (deriv cubic) t = _
  rw [show deriv cubic = fun u ↦ 3 * u ^ 2 from funext deriv_cubic]
  rw [((hasDerivAt_pow 2 t).const_mul 3).deriv]
  ring

example : (trivialTangent ℝ ℝ).acceleration cubic 0 = 0 := by
  change (show ℝ from (trivialTangent ℝ ℝ).acceleration cubic 0) = 0
  rw [acceleration_cubic]
  ring

example : ¬ (trivialTangent ℝ ℝ).IsGeodesicAt cubic 0 := by
  intro h
  have ha := ((trivialTangent ℝ ℝ).isGeodesicAt_iff_eventually_acceleration_eq_zero cubic
    (Eventually.of_forall fun u ↦
      ((cubic_smooth 2 u).velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero)).mp h
  have hz : (fun t : ℝ ↦ 6 * t) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ha] with t ht
    have hreal := congrArg (fromTangentSpace (𝕜 := ℝ) (cubic t)) ht
    change (show ℝ from (trivialTangent ℝ ℝ).acceleration cubic t) = 0 at hreal
    rwa [acceleration_cubic] at hreal
  have hd := hz.deriv_eq
  norm_num at hd

end GeodesicSprayRegression
