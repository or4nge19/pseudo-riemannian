/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Killing
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.FirstIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Native acceleration and Lorentzian first integrals

A nonlinear reparametrization has nonzero acceleration, even at zero speed. Straight lines in
Minkowski space have conserved indefinite energy and boost momentum, including null velocity.
All connections, metrics and Killing fields are constructed and their laws proved.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace CurveDynamicsRegression

@[expose] def square : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun t ↦ t * t, contMDiff_iff_contDiff.mpr (contDiff_id.mul contDiff_id)⟩

theorem square_smooth (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n square :=
  contMDiff_iff_contDiff.mpr (contDiff_id.mul contDiff_id)

theorem deriv_square (t : ℝ) : deriv square t = 2 * t := by
  have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).deriv
  change deriv square t = 1 * t + t * 1 at h
  rw [h]
  ring

theorem deriv_deriv_square (t : ℝ) : deriv (deriv square) t = 2 := by
  rw [show deriv square = fun u ↦ 2 * u from funext deriv_square]
  simp

theorem acceleration_square (t : ℝ) :
    (show ℝ from (trivialTangent ℝ ℝ).acceleration square t) = 2 := by
  rw [acceleration_trivialTangent square (square_smooth 2 t), deriv_deriv_square]
  rfl

-- The second term of the acceleration chain rule is essential for a nonlinear parameter.
example (t : ℝ) :
    (show ℝ from (trivialTangent ℝ ℝ).acceleration (square.comp square) t) = 12 * t ^ 2 := by
  have hφ : DifferentiableAt ℝ (deriv square) t := by
    rw [show deriv square = fun u ↦ 2 * u from funext deriv_square]
    fun_prop
  have h := (trivialTangent ℝ ℝ).acceleration_comp square square
    (square_smooth 2 (square t)) hφ
  have ha (u : ℝ) : (trivialTangent ℝ ℝ).acceleration square u =
      (fromTangentSpace (𝕜 := ℝ) (square u)).symm 2 := acceleration_square u
  have hv (u : ℝ) : (velocity 𝓘(ℝ) square u).2 =
      (fromTangentSpace (𝕜 := ℝ) (square u)).symm (2 * u) := by
    rw [velocity_model_space, deriv_square]
  rw [ha, hv, deriv_square, deriv_deriv_square] at h
  have hreal := congrArg (fromTangentSpace (𝕜 := ℝ) (square (square t))) h
  change fromTangentSpace (𝕜 := ℝ) (square (square t))
    ((trivialTangent ℝ ℝ).acceleration (square.comp square) t) =
      ((2 * t) ^ 2 * 2 + 2 * (2 * (t * t)) : ℝ) at hreal
  exact hreal.trans (by ring)

-- Vanishing velocity does not imply vanishing intrinsic acceleration.
example : (velocity 𝓘(ℝ) square 0).2 = 0 := by
  rw [velocity_model_space]
  change deriv square 0 = 0
  rw [deriv_square]
  ring

example : (trivialTangent ℝ ℝ).acceleration square 0 ≠ 0 := by
  change (show ℝ from (trivialTangent ℝ ℝ).acceleration square 0) ≠ 0
  rw [acceleration_square]
  norm_num

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

@[expose] def line (p v : P) : C^1⟮𝓘(ℝ), ℝ; I, P⟯ :=
  ⟨fun t ↦ p + t • v, contMDiff_iff_contDiff.mpr (by fun_prop)⟩

theorem line_smooth (p v : P) (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) I n (line p v) :=
  contMDiff_iff_contDiff.mpr (by change ContDiff ℝ n (fun t : ℝ ↦ p + t • v); fun_prop)

theorem deriv_line (p v : P) (t : ℝ) : deriv (line p v) t = v := by
  change deriv (fun u : ℝ ↦ p + u • v) t = v
  calc
    _ = 0 + (1 : ℝ) • v :=
      ((hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)).deriv
    _ = v := by simp

theorem acceleration_line (p v : P) (t : ℝ) :
    (trivialTangent ℝ P).acceleration (line p v) t = 0 := by
  rw [acceleration_trivialTangent _ (line_smooth p v 2 t)]
  rw [show deriv (line p v) = fun _ ↦ v from funext (deriv_line p v)]
  simp

theorem velocity_line (p v : P) (t : ℝ) :
    (velocity I (line p v) t).2 = (fromTangentSpace (𝕜 := ℝ) (line p v t)).symm v := by
  rw [velocity_model_space, deriv_line]

-- Velocity regularity includes the analytic endpoint; acceleration uses the proved
-- real finite/smooth pullback theorem, without assuming analytic localization.
example (p v : P) : ContMDiff 𝓘(ℝ) (I).tangent ω (velocity I (line p v)) :=
  (line_smooth p v ω).velocity (by simp)

example (p v : P) (n : ℕ∞ω) (hn : n + 1 ≤ ∞) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) n
      (fun t ↦ (⟨t, (trivialTangent ℝ P).acceleration (line p v) t⟩ :
        TotalSpace P ((line p v : ℝ → P) *ᵖ (TangentSpace I : P → Type _)))) :=
  (trivialTangent ℝ P).contMDiff_acceleration (line p v) (line_smooth p v (n + 2)) hn

-- Constant-form compatibility is proved for the actual flat tangent connection.
example : (trivialTangent ℝ P).IsPseudoLeviCivitaConnection :=
  isPseudoLeviCivitaConnection_trivialTangent

example (p v : P) (a b : ℝ) :
    pseudoInner ℝ (velocity I (line p v) a).2 (velocity I (line p v) a).2 =
      pseudoInner ℝ (velocity I (line p v) b).2 (velocity I (line p v) b).2 :=
  inner_velocity_eq_of_acceleration_eq_zero isPseudoMetricCompatible_trivialTangent
    isOpen_univ isPreconnected_univ (fun t _ ↦ line_smooth p v 2 t)
    (fun t _ ↦ acceleration_line p v t) (Set.mem_univ a) (Set.mem_univ b)

example (p v : P) (a b : ℝ) :
    pseudoInner ℝ (KillingRegression.boost (line p v a))
        (show TangentSpace I (line p v a) from (velocity I (line p v) a).2) =
      pseudoInner ℝ (KillingRegression.boost (line p v b))
        (show TangentSpace I (line p v b) from (velocity I (line p v) b).2) :=
  KillingRegression.boost_isKilling.inner_velocity_eq_of_acceleration_eq_zero
    isPseudoMetricCompatible_trivialTangent torsion_trivialTangent_eq_zero
    isOpen_univ isPreconnected_univ (fun t _ ↦ line_smooth p v 2 t)
    (fun t _ ↦ acceleration_line p v t) (Set.mem_univ a) (Set.mem_univ b)

-- Timelike energy is negative, while null energy vanishes for a nonzero velocity.
example (t : ℝ) : pseudoInner ℝ (velocity I (line (0, 0) (0, 1)) t).2
    (velocity I (line (0, 0) (0, 1)) t).2 = -1 := by
  rw [velocity_line]
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ (0, 1) (0, 1) = -1
  norm_num [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

example (t : ℝ) : pseudoInner ℝ (velocity I (line (0, 1) (1, 1)) t).2
    (velocity I (line (0, 1) (1, 1)) t).2 = 0 := by
  rw [velocity_line]
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ (1, 1) (1, 1) = 0
  norm_num [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

-- A null straight line has a nonzero conserved boost momentum.
example (t : ℝ) : pseudoInner ℝ (KillingRegression.boost (line (0, 1) (1, 1) t))
    (show TangentSpace I (line (0, 1) (1, 1) t) from
      (velocity I (line (0, 1) (1, 1)) t).2) = 1 := by
  rw [velocity_line]
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    ((line (0, 1) (1, 1) t).2, (line (0, 1) (1, 1) t).1) (1, 1) = 1
  simp [PseudoInnerProductSpace.prodDiffSL_apply, line]

end CurveDynamicsRegression
