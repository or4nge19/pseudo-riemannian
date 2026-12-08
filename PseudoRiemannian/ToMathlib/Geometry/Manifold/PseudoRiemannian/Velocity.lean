/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Causal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.Basic

/-!
# Velocities of curves in products

* `PseudoRiemannian.velocity_prod`: the velocity of a curve in a product manifold is the sum of
  the horizontal and vertical lifts (`inlT`, `inrT`) of the velocities of its components.

It is a statement about manifolds, with no metric. It sits in `PseudoRiemannian/` because its
carriers do: `inlT`, `inrT` and `inlT_add_inrT` (`PseudoRiemannian/WarpedProduct/Basic.lean`). Its
other carrier, `velocity_comp_left`, and the open-subset statement
`TopologicalSpace.Opens.tangentSpaceCastModel_velocity` are in `IntegralCurve/Basic.lean`; the
owed move of `inlT`, `inrT`, `inlT_add_inrT` and of this file is in `docs/FidelityAudit.md`.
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

/-- **The velocity of a curve in a product** is the sum of the lifts of the velocities of its
two components. -/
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
