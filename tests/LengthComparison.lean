/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LengthComparison
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Proper-time comparisons in Minkowski space

The native constant metric is `dx² - dt²`. Arbitrary future causal curves obey the sharp
endpoint bound, including zero length for null separation. A bent polynomial timelike curve
tests the velocity and interval machinery without assuming its causal character.
-/

open Set PseudoRiemannian PseudoInnerProductSpace NormedSpace
open scoped Manifold ContDiff

public noncomputable section

namespace LengthComparisonTest

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

theorem inner_model (x : P) (u v : TangentSpace I x) :
    pseudoInner ℝ u v = (fromTangentSpace (𝕜 := ℝ) x u).1 *
      (fromTangentSpace (𝕜 := ℝ) x v).1 -
      (fromTangentSpace (𝕜 := ℝ) x u).2 * (fromTangentSpace (𝕜 := ℝ) x v).2 := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    (fromTangentSpace (𝕜 := ℝ) x u) (fromTangentSpace (𝕜 := ℝ) x v) = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

theorem deriv_model (f : P → ℝ) (x : P) (v : TangentSpace I x) :
    mvfderiv I f x v = fderiv ℝ f x (fromTangentSpace (𝕜 := ℝ) x v) :=
  congrArg (fun A : TangentSpace I x →L[ℝ] ℝ ↦ A v)
    (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x))

theorem index_plane : PseudoInnerProductSpace.index P = 1 := by
  rw [PseudoInnerProductSpace.index_prodDiff]
  simp

theorem timelike_time : IsTimelike ((0, 1) : P) := by
  change (0 : ℝ) * 0 - 1 * 1 < 0
  norm_num

/-- A timelike endpoint gives its sharp proper-time bound for every competing causal curve. -/
example {γ : ℝ → P} {a b : ℝ}
    (h : IsFutureCausalCurve I (fun _ ↦ (0, 1)) γ a b)
    (ha : γ a = (0, 0)) (hb : γ b = (0, 2)) : lorentzianLength I γ a b ≤ 2 := by
  have hle := h.lorentzianLength_le_lineMap index_plane timelike_time
  rw [lorentzianLength_lineMap, ha, hb] at hle
  change lorentzianLength I γ a b ≤ √(-((0 - 0) * (0 - 0) - (2 - 0) * (2 - 0))) at hle
  norm_num at hle ⊢
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle
  exact hle

/-- Null-separated endpoints force zero length; they are not excluded by an extra hypothesis. -/
example {γ : ℝ → P} {a b : ℝ}
    (h : IsFutureCausalCurve I (fun _ ↦ (0, 1)) γ a b)
    (ha : γ a = (0, 0)) (hb : γ b = (1, 1)) : lorentzianLength I γ a b = 0 := by
  have hle := h.lorentzianLength_le_lineMap index_plane timelike_time
  rw [lorentzianLength_lineMap, ha, hb] at hle
  change lorentzianLength I γ a b ≤ √(-((1 - 0) * (1 - 0) - (1 - 0) * (1 - 0))) at hle
  norm_num at hle
  exact le_antisymm hle (lorentzianLength_nonneg γ h.1.le)

/-- The non-straight curve `(s(1-s), 2s)` has future timelike velocity on `[0,1]`. -/
theorem bent_timelike :
    IsFutureTimelikeCurve I (fun _ ↦ (0, 1)) (fun s : ℝ ↦ (s * (1 - s), 2 * s)) 0 1 := by
  refine ⟨zero_lt_one, (by fun_prop : ContDiff ℝ 1 _).contMDiff, fun s hs ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (s * (1 - s), 2 * s)) (1 - 2 * s, 2) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * s) s := by
      convert (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1) using 1 <;>
        first | rfl | (dsimp; ring)
    have h₂ : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    exact HasDerivAt.prodMk h₁ h₂
  rw [velocity_model_space, hd.deriv]
  simp only [IsFutureTimelike, IsTimelike, inner_model,
    ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  · change PseudoInnerProductSpace.prodDiffSL ℝ ℝ
      ((fromTangentSpace (𝕜 := ℝ) (s * (1 - s), 2 * s)).symm (1 - 2 * s, 2)) (0, 1) < 0
    have he : (fromTangentSpace (𝕜 := ℝ) (s * (1 - s), 2 * s)).symm (1 - 2 * s, 2) =
        (show TangentSpace I (s * (1 - s), 2 * s) from (1 - 2 * s, 2)) := rfl
    rw [he, PseudoInnerProductSpace.prodDiffSL_apply]
    norm_num

example :
    lorentzianLength I (fun s : ℝ ↦ (s * (1 - s), 2 * s)) 0 1 ≤ 2 := by
  have h := bent_timelike.isFutureCausalCurve.lorentzianLength_le_lineMap index_plane timelike_time
  rw [lorentzianLength_lineMap] at h
  change lorentzianLength I (fun s : ℝ ↦ (s * (1 - s), 2 * s)) 0 1 ≤
    √(-((1 * (1 - 1) - 0 * (1 - 0)) * (1 * (1 - 1) - 0 * (1 - 0)) -
      (2 * 1 - 2 * 0) * (2 * 1 - 2 * 0))) at h
  norm_num at h ⊢
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  exact h

/-- The generic steep-gradient estimate computes with the negative time gradient. -/
example {γ : ℝ → P} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hdir : ∀ s ∈ Ioo a b, 0 ≤ (deriv γ s).2) :
    lorentzianLength I γ a b ≤ (γ b).2 - (γ a).2 := by
  have hg (x : P) : gradient I (fun y : P ↦ y.2) x =
      (fromTangentSpace (𝕜 := ℝ) x).symm (0, -1) := by
    apply gradient_eq_iff.mpr
    intro v
    rw [inner_model, deriv_model, fderiv_snd]
    simp
  apply lorentzianLength_le_sub_of_gradient hab hγ
    ((continuous_snd.comp hγ.continuous).continuousOn)
    (fun s _ ↦ mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd)
  · intro s _
    exact index_plane
  · intro s _
    rw [hg, inner_model]
    simp
  · intro s hs
    rw [mvfderiv_eq_fderiv, fderiv_snd, velocity_model_space]
    exact hdir s hs

end LengthComparisonTest
