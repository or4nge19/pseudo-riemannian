/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Causal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.ChainRule
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LorentzianLength
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.Basic

/-!
# Velocities of curves in products

The velocity of a curve `γ` in a product manifold `B × F` is the sum of the horizontal and
vertical lifts of the velocities of its components `Prod.fst ∘ γ` and `Prod.snd ∘ γ`.

## Main statements

* `PseudoRiemannian.velocity_prod`: the velocity of a curve in a product is
  `inlT (velocity (Prod.fst ∘ γ)) + inrT (velocity (Prod.snd ∘ γ))`.

## Implementation notes

The statement involves no metric; it is stated with the lifts `PseudoRiemannian.inlT` and
`PseudoRiemannian.inrT` of `WarpedProduct/Basic.lean` and with `velocity_comp_left`.
-/

public section

open Bundle NormedSpace TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

/-- The velocity of a curve in a product is the sum of the lifts of the velocities of its two
components. -/
theorem velocity_prod {γ : ℝ → B × F} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (IB.prod IF) γ t) :
    (velocity (IB.prod IF) γ t).2 = inlT IB IF (γ t) (velocity IB (Prod.fst ∘ γ) t).2 +
      inrT IB IF (γ t) (velocity IF (Prod.snd ∘ γ) t).2 := by
  have h₁ : mfderiv (IB.prod IF) IB Prod.fst (γ t) (velocity (IB.prod IF) γ t).2 =
      (velocity IB (Prod.fst ∘ γ) t).2 := (velocity_comp_left mdifferentiableAt_fst hγ).symm
  have h₂ : mfderiv (IB.prod IF) IF Prod.snd (γ t) (velocity (IB.prod IF) γ t).2 =
      (velocity IF (Prod.snd ∘ γ) t).2 := (velocity_comp_left mdifferentiableAt_snd hγ).symm
  exact (inlT_add_inrT (γ t) _).symm.trans
    (congrArg₂ (fun a b ↦ inlT IB IF (γ t) a + inrT IB IF (γ t) b) h₁ h₂)

end PseudoRiemannian
