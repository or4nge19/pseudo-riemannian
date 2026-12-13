/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LocalTime

/-!
# Curves in the closed half-space

The global chart reads off velocities even at a boundary endpoint. This file gives the
straight curves and the linear time functions used in the half-space counterexamples.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure
open scoped Manifold

namespace Counterexample.HalfSpace

variable {n : ℕ} [NeZero n]

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanHalfSpace n
local notation "𝓗" => 𝓡∂ n

/-- Inclusion of the closed half-space is smooth up to the boundary. -/
theorem contMDiff_val : ContMDiff 𝓗 𝓘(ℝ, E) 1 (⇑𝓗) := fun x ↦
  contMDiffAt_extChartAt (I := 𝓗) (x := x)

/-- The differential of the global chart reads the tangent vector itself. -/
theorem mvfderiv_val (x : H) (v : TangentSpace 𝓗 x) : mvfderiv 𝓗 (⇑𝓗) x v = (v : E) := by
  have he : mfderiv 𝓗 𝓘(ℝ, E) (⇑𝓗) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := 𝓗) (x := x)
  rw [mvfderiv, he]
  rfl

/-- A linear time coordinate positive on the cones increases strictly along causal curves. -/
theorem strictMonoOn {C : ConeStructure 𝓗 H} {γ : ℝ → H} {s : Set ℝ}
    (hγ : C.IsCausalCurveOn γ s) (L : StrongDual ℝ E)
    (hL : ∀ x, ∀ v ∈ C.cone x, 0 < L v) :
    StrictMonoOn (fun t ↦ L (𝓗 (γ t))) s :=
  hγ.strictMonoOn_comp contMDiff_val L fun x v hv ↦ by
    rw [mvfderiv_val]
    exact hL x v hv

/-- An affine curve staying in the half-space on its parameter interval has the indicated
velocity, including at the endpoints. -/
theorem affine {s : Set ℝ} (hs : s.OrdConnected) {a v : E}
    (hm : ∀ t ∈ s, 0 ≤ (a + t • v) 0) {S : ∀ x : H, Set (TangentSpace 𝓗 x)}
    (hv : ∀ t ∈ s, v ∈ S ((𝓗).symm (a + t • v))) :
    IsPiecewiseConeCurveOn 𝓗 1 S (fun t : ℝ ↦ (𝓗).symm (a + t • v)) s := by
  have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ a + t • v) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hr : MapsTo (fun t : ℝ ↦ a + t • v) s (range ⇑𝓗) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact fun t ht ↦ hm t ht
  have he : (extChartAt 𝓗 (0 : H)).target = range ⇑𝓗 := by simp [chartAt_self_eq]
  have hc : ContMDiffOn 𝓘(ℝ) 𝓗 1 (fun t : ℝ ↦ (𝓗).symm (a + t • v)) s :=
    (contMDiffOn_extChartAt_symm (I := 𝓗) (0 : H)).comp hf.contMDiffOn (by rwa [he])
  refine IsPiecewiseConeCurveOn.of_contMDiffOn hs hc le_rfl fun b c hbc hsub t ht ↦ ?_
  have hu := uniqueDiffOn_Icc hbc t ht
  have hmem : a + t • v ∈ range ⇑𝓗 := hr (hsub ht)
  have hd : HasDerivAt (fun t : ℝ ↦ a + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have hsymm : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓗 (⇑(𝓗).symm) (range ⇑𝓗) (a + t • v) :=
    mdifferentiableWithinAt_extChartAt_symm (x := (0 : H)) (by rwa [he])
  have heq : mfderivWithin 𝓘(ℝ, E) 𝓗 (⇑(𝓗).symm) (range ⇑𝓗) (a + t • v) =
      ContinuousLinearMap.id ℝ E := by
    obtain ⟨x, hx⟩ := hmem
    rw [← hx]
    exact mfderivWithin_range_extChartAt_symm (I := 𝓗) (x := x)
  have hvel := velocityWithin_comp_mdifferentiableWithinAt (γ := fun r : ℝ ↦ a + r • v)
    hsymm (hf.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt (hr.mono_left hsub) hu
  rw [velocityWithin_model_space, hd.hasDerivWithinAt.derivWithin hu, heq] at hvel
  rw [← velocityWithin_subset hsub hu (hc.mdifferentiableOn one_ne_zero t (hsub ht))]
  exact (congrArg (· ∈ S ((𝓗).symm (a + t • v))) hvel).mpr (hv t (hsub ht))

end Counterexample.HalfSpace
