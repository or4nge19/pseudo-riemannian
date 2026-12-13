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

The native constant metric is `dt² - dx²`. Arbitrary future causal curves obey the sharp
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

theorem coindex_plane : PseudoInnerProductSpace.coindex P = 1 := by
  rw [PseudoInnerProductSpace.coindex_prodDiff]
  simp

theorem timelike_time : IsTimelike ((1, 0) : P) := by
  change (0 : ℝ) < 1 * 1 - 0 * 0
  norm_num

/-- A timelike endpoint gives its sharp proper-time bound for every competing causal curve. -/
example {γ : ℝ → P} {a b : ℝ} (hab : a < b) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (h : ∀ s ∈ Icc a b, IsFutureCausal ((1, 0) : P) (velocity I γ s).2)
    (ha : γ a = (0, 0)) (hb : γ b = (2, 0)) : lorentzianLength I γ a b ≤ 2 := by
  have hle := lorentzianLength_le_lineMap coindex_plane timelike_time hab hγ h
  rw [lorentzianLength_lineMap, ha, hb] at hle
  change lorentzianLength I γ a b ≤ √((2 - 0) * (2 - 0) - (0 - 0) * (0 - 0)) at hle
  norm_num at hle ⊢
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle
  exact hle

/-- Null-separated endpoints force zero length; they are not excluded by an extra hypothesis. -/
example {γ : ℝ → P} {a b : ℝ} (hab : a < b) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (h : ∀ s ∈ Icc a b, IsFutureCausal ((1, 0) : P) (velocity I γ s).2)
    (ha : γ a = (0, 0)) (hb : γ b = (1, 1)) : lorentzianLength I γ a b = 0 := by
  have hle := lorentzianLength_le_lineMap coindex_plane timelike_time hab hγ h
  rw [lorentzianLength_lineMap, ha, hb] at hle
  change lorentzianLength I γ a b ≤ √((1 - 0) * (1 - 0) - (1 - 0) * (1 - 0)) at hle
  norm_num at hle
  exact le_antisymm hle (lorentzianLength_nonneg γ hab.le)

/-- The non-straight curve `(2s, s(1-s))` has future timelike velocity on `[0,1]`. -/
theorem bent_timelike : ∀ s ∈ Icc (0 : ℝ) 1,
    IsFutureTimelike (E := TangentSpace I ((2 * s, s * (1 - s)) : P)) ((1, 0) : P)
      (velocity I (fun s : ℝ ↦ (2 * s, s * (1 - s))) s).2 := by
  intro s hs
  have hd : HasDerivAt (fun s : ℝ ↦ (2 * s, s * (1 - s))) (2, 1 - 2 * s) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * s) s := by
      convert (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1) using 1 <;>
        first | rfl | (dsimp; ring)
    have h₂ : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    exact HasDerivAt.prodMk h₂ h₁
  rw [velocity_model_space, hd.deriv]
  simp only [IsFutureTimelike, IsTimelike, inner_model,
    ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  · change 0 < PseudoInnerProductSpace.prodDiffSL ℝ ℝ
      ((fromTangentSpace (𝕜 := ℝ) (2 * s, s * (1 - s))).symm (2, 1 - 2 * s)) (1, 0)
    have he : (fromTangentSpace (𝕜 := ℝ) (2 * s, s * (1 - s))).symm (2, 1 - 2 * s) =
        (show TangentSpace I (2 * s, s * (1 - s)) from (2, 1 - 2 * s)) := rfl
    rw [he, PseudoInnerProductSpace.prodDiffSL_apply]
    norm_num

example :
    lorentzianLength I (fun s : ℝ ↦ (2 * s, s * (1 - s))) 0 1 ≤ 2 := by
  have h := lorentzianLength_le_lineMap coindex_plane timelike_time zero_lt_one
    (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦ ((2 * s, s * (1 - s)) : P)).contMDiff
    fun s hs ↦ (bent_timelike s hs).isFutureCausal
  rw [lorentzianLength_lineMap] at h
  change lorentzianLength I (fun s : ℝ ↦ (2 * s, s * (1 - s))) 0 1 ≤
    √((2 * 1 - 2 * 0) * (2 * 1 - 2 * 0) -
      (1 * (1 - 1) - 0 * (1 - 0)) * (1 * (1 - 1) - 0 * (1 - 0))) at h
  norm_num at h ⊢
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  exact h

/-- The generic steep-gradient estimate computes with the time gradient. -/
example {γ : ℝ → P} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hdir : ∀ s ∈ Ioo a b, 0 ≤ (deriv γ s).1) :
    lorentzianLength I γ a b ≤ (γ b).1 - (γ a).1 := by
  have hg (x : P) : gradient I (fun y : P ↦ y.1) x =
      (fromTangentSpace (𝕜 := ℝ) x).symm (1, 0) := by
    apply gradient_eq_iff.mpr
    intro v
    rw [inner_model, deriv_model, fderiv_fst]
    simp
  apply lorentzianLength_le_sub_of_gradient hab hγ
    ((continuous_fst.comp hγ.continuous).continuousOn)
    (fun s _ ↦ mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst)
  · intro s _
    exact coindex_plane
  · intro s _
    rw [hg, inner_model]
    simp
  · intro s hs
    rw [mvfderiv_eq_fderiv, fderiv_fst, velocity_model_space]
    exact hdir s hs

end LengthComparisonTest
