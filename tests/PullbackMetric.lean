/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricPullback
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# A Lorentzian metric pulled back along a nonconstant curve

The parabola in the native Minkowski plane pulls its tangent bundle back to a rank-two
Lorentzian bundle on the parameter line. The metric remains analytic and gives the radial
section squared length `t² - t⁴`, which is negative at `t = 2`. Compatibility of the actual
Levi-Civita connection gives the covariant derivative of this length, with value `-28`.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace PullbackMetricRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "TM" => (TangentSpace I : P → Type _)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

@[expose] def parabola (n : ℕ∞ω) : C^n⟮𝓘(ℝ), ℝ; I, P⟯ :=
  ⟨fun t ↦ (t, t * t),
    contMDiff_iff_contDiff.mpr (contDiff_id.prodMk (contDiff_id.mul contDiff_id))⟩

-- Every regularity, including the analytic endpoint, is inferred on the actual pullback bundle.
example (n : ℕ∞ω) : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ) n P
    ((parabola n : ℝ → P) *ᵖ TM) := inferInstance

@[expose] def radial (x : P) : TM x := (fromTangentSpace (𝕜 := ℝ) x).symm x

theorem contMDiff_radial (n : ℕ∞ω) : ContMDiff I (I).tangent n (T% radial) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  exact contDiff_id

@[expose] def radialAlong : Π t : ℝ, ((parabola 1 : ℝ → P) *ᵖ TM) t :=
  fun t ↦ radial (parabola 1 t)

theorem radialAlong_inner (t : ℝ) :
    pseudoInner ℝ (radialAlong t) (radialAlong t) = t * t - (t * t) * (t * t) := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ (t, t * t) (t, t * t) = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

example : pseudoInner ℝ (radialAlong 2) (radialAlong 2) = -12 := by
  rw [radialAlong_inner]
  norm_num

-- Metric compatibility comes from the actual constructed Levi-Civita connection.
example : ((pseudoLeviCivitaConnection I P).pullback (parabola 1)).IsPseudoMetricCompatible :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).pullback (parabola 1)

-- This checks the nonconstant base velocity, the native along-curve operator and Lorentzian sign.
example : 2 * pseudoInner ℝ
    ((pseudoLeviCivitaConnection I P).covDerivAlong (parabola 1) radialAlong 2)
    (radialAlong 2) = -28 := by
  have hS : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, P))
      (fun t ↦ (⟨t, radialAlong t⟩ : TotalSpace P ((parabola 1 : ℝ → P) *ᵖ TM))) 2 :=
    ((contMDiff_radial 1).mdifferentiable one_ne_zero (parabola 1 2)).pullback_section
      ((parabola 1).contMDiff 2 |>.mdifferentiableAt one_ne_zero)
  have hpair := (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).deriv_inner_covDerivAlong
    (parabola 1) hS hS
  have hfun : (fun t ↦ pseudoInner ℝ (radialAlong t) (radialAlong t)) =
      (fun t : ℝ ↦ t * t - (t * t) * (t * t)) := funext radialAlong_inner
  have hd : HasDerivAt (fun t : ℝ ↦ t * t - (t * t) * (t * t)) (-28) 2 := by
    convert ((hasDerivAt_id (2 : ℝ)).mul (hasDerivAt_id (2 : ℝ))).sub
      (((hasDerivAt_id (2 : ℝ)).mul (hasDerivAt_id (2 : ℝ))).mul
        ((hasDerivAt_id (2 : ℝ)).mul (hasDerivAt_id (2 : ℝ)))) using 1 <;>
      first | rfl | norm_num
  rw [hfun, hd.deriv] at hpair
  change -28 = pseudoInner ℝ
    ((pseudoLeviCivitaConnection I P).covDerivAlong (parabola 1) radialAlong 2) (radialAlong 2) +
    pseudoInner ℝ (radialAlong 2)
      ((pseudoLeviCivitaConnection I P).covDerivAlong (parabola 1) radialAlong 2) at hpair
  rw [real_pseudoInner_comm _ (radialAlong 2)] at hpair
  linarith

end PullbackMetricRegression
