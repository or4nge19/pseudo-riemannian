/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.NativePullbackConnection
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Reparametrization

/-!
# Nonlinear and reversed parameters for a nontrivial connection

For `∇s = ds + s dx`, the section `σ(t) = t` along `γ(t) = t²` does not descend to an
ambient section. Its covariant derivative is `1 + 2t²`. Reparametrizing by `t²` gives
`2t + 4t⁵`, reversing the parameter gives `-1 - 2t²`, and a constant parameter gives zero.
-/

public noncomputable section

open Bundle CovariantDerivative NativePullbackConnectionRegression
open scoped Manifold ContDiff

namespace PullbackReparametrizationRegression

local notation "I" => 𝓘(ℝ)

@[expose] def reverseMap : C^1⟮I, ℝ; I, ℝ⟯ :=
  ⟨fun t ↦ -t, contMDiff_iff_contDiff.mpr contDiff_id.neg⟩

theorem square_deriv_scalar (t : ℝ) : deriv squareMap t = 2 * t := by
  change deriv (fun y : ℝ ↦ y * y) t = _
  have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).deriv
  change deriv (fun y : ℝ ↦ y * y) t = 1 * t + t * 1 at h
  rw [h]
  ring

theorem along_identity (t : ℝ) :
    (show ℝ from lineConnection.covDerivAlong squareMap (fun y ↦ y) t) =
      1 + 2 * t ^ 2 := by
  simp only [covDerivAlong_eq_pullback]
  change (show ℝ from (lineConnection.pullback squareMap) (fun y ↦ y) t (1 : ℝ)) = _
  rw [pullback_line_apply]
  simp
  ring

-- Noninjective reparametrization and a section that does not descend through the curve.
example (t : ℝ) :
    (show ℝ from lineConnection.covDerivAlong (squareMap.comp squareMap)
      (fun y ↦ squareMap y) t) = 2 * t + 4 * t ^ 5 := by
  have h := lineConnection.covDerivAlong_comp squareMap squareMap
    (along_identity_differentiable (squareMap t))
  change (show ℝ from lineConnection.covDerivAlong (squareMap.comp squareMap)
    (fun y ↦ squareMap y) t) = deriv squareMap t *
      (show ℝ from lineConnection.covDerivAlong squareMap (fun y ↦ y) (squareMap t)) at h
  rw [h, square_deriv_scalar, along_identity]
  change 2 * t * (1 + 2 * (t * t) ^ 2) = _
  ring

-- At the critical parameter, the chain rule needs no division by the scalar speed.
example :
    (show ℝ from lineConnection.covDerivAlong (squareMap.comp squareMap)
      (fun y ↦ squareMap y) 0) = 0 := by
  have h := lineConnection.covDerivAlong_comp squareMap squareMap
    (along_identity_differentiable (squareMap 0))
  have hd : deriv squareMap 0 = 0 := by rw [square_deriv_scalar]; ring
  rw [hd, zero_smul] at h
  exact h

example (t : ℝ) :
    (show ℝ from lineConnection.covDerivAlong (squareMap.comp reverseMap)
      (fun y ↦ reverseMap y) t) = -1 - 2 * t ^ 2 := by
  have h := lineConnection.covDerivAlong_comp squareMap reverseMap
    (along_identity_differentiable (reverseMap t))
  change (show ℝ from lineConnection.covDerivAlong (squareMap.comp reverseMap)
    (fun y ↦ reverseMap y) t) = deriv reverseMap t *
      (show ℝ from lineConnection.covDerivAlong squareMap (fun y ↦ y) (reverseMap t)) at h
  rw [h, along_identity]
  have hd : deriv reverseMap t = -1 := (hasDerivAt_id t).neg.deriv
  rw [hd]
  change -1 * (1 + 2 * (-t) ^ 2) = _
  ring

example (t c : ℝ) :
    (show ℝ from lineConnection.covDerivAlong
      (squareMap.comp (ContMDiffMap.const (n := 1) c : C^1⟮I, ℝ; I, ℝ⟯)) (fun _ ↦ c) t) = 0 := by
  have h := lineConnection.covDerivAlong_comp squareMap
    (ContMDiffMap.const (n := 1) c) (t := t) (along_identity_differentiable c)
  have hd : deriv (ContMDiffMap.const (n := 1) c : C^1⟮I, ℝ; I, ℝ⟯) t = 0 :=
    deriv_const t c
  rw [hd, zero_smul] at h
  exact h

end PullbackReparametrizationRegression
