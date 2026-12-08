/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.CurveDynamics
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.SprayFlow

/-!
# Native geodesic regressions

Affine Minkowski lines follow the native spray, for every causal character of velocity.
A cubic curve has zero acceleration at zero but its velocity is not an integral-curve germ
there: the neighbourhood quantifier is essential even for analytic curves on the flat line.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace Filter CurveDynamicsRegression
open scoped Manifold ContDiff Topology

namespace GeodesicSprayRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

-- This applies to stationary, timelike, spacelike and null initial velocities alike.
theorem line_isMIntegralCurve (p v : P) :
    IsMIntegralCurve (velocity I (line p v)) (trivialTangent ℝ P).geodVF :=
  ((trivialTangent ℝ P).isMIntegralCurve_velocity_iff _
    (((line_smooth p v 2).velocity (m := 1) (by norm_num)).mdifferentiable one_ne_zero)).mpr
    (acceleration_line p v)

example : ContMDiff (I).tangent (I).tangent.tangent ∞ (T% (trivialTangent ℝ P).geodVF) :=
  (trivialTangent ℝ P).contMDiff_geodVF (by simp)

example (v₀ : TangentBundle I P) :
    ∃ ε > (0 : ℝ), ∃ U : Set (TangentBundle I P), IsOpen U ∧ v₀ ∈ U ∧
      ∃ F : ℝ × TangentBundle I P → TangentBundle I P,
        ContMDiff (𝓘(ℝ).prod (I).tangent) (I).tangent 1 F ∧ (∀ v, F (0, v) = v) ∧
        (∀ v ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, v))
          (trivialTangent ℝ P).geodVF (Set.Ioo (-ε) ε)) ∧
        ∀ v ∈ U, ∀ t ∈ Set.Ioo (-ε) ε,
          velocity I (fun s ↦ (F (s, v)).proj) t = F (t, v) :=
  (trivialTangent ℝ P).exists_contMDiff_geodVF_flow (n := 1) le_rfl v₀

example (t : ℝ) :
    ¬ IsMIntegralCurveAt (velocity 𝓘(ℝ) square) (trivialTangent ℝ ℝ).geodVF t := by
  intro h
  have hzero := (((trivialTangent ℝ ℝ).isMIntegralCurveAt_velocity_iff square
    (Eventually.of_forall fun u ↦
      ((square_smooth 2 u).velocity (m := 1) (by norm_num)).mdifferentiableAt
        one_ne_zero)).mp h).self_of_nhds
  have hreal := congrArg (fromTangentSpace (𝕜 := ℝ) (square t)) hzero
  change (show ℝ from (trivialTangent ℝ ℝ).acceleration square t) = 0 at hreal
  rw [acceleration_square] at hreal
  norm_num at hreal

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

example : ¬ IsMIntegralCurveAt (velocity 𝓘(ℝ) cubic) (trivialTangent ℝ ℝ).geodVF 0 := by
  intro h
  have ha := ((trivialTangent ℝ ℝ).isMIntegralCurveAt_velocity_iff cubic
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
