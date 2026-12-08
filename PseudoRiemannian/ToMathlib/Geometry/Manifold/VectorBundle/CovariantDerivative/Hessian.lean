/-
Copyright (c) 2026 Michał Pacholski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michał Pacholski, Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Covariant Hessians

The native induced Hom connection differentiates the first covariant derivative.
Its antisymmetric part is curvature minus the derivative along torsion.
No metric or norm on tangent fibres is needed.

The definition and extension formula adapt Mathlib PR #43052 at
`5fa6a5bd3112b668e63a77d607e23252732659c2`, under the same Apache 2.0 license.
-/

open Bundle
open scoped Manifold ContDiff Topology

public noncomputable section

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

-- Base manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → _) I]

-- Fiber bundle
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

-- Covariant derivatives and the tangent bundle and on the fiber bundle V
variable (covTM : CovariantDerivative I E (TangentSpace I : M → _))
  (cov : CovariantDerivative I F V)

-- Section of the bundle V
variable (v : (x : M) → V x)

local notation "TD% " A => fun y ↦ TotalSpace.mk' (E →L[𝕜] F)
  (E := fun y ↦ TangentSpace I y →L[𝕜] V y) y (A y)

namespace CovariantDerivative

/-- Covariant Hessian acting on a section `v` of a vector bundle `V`. -/
@[expose] def hessian (x : M) : TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] V x :=
  (covTM.homBundle cov) (cov v) x

theorem hessian_apply_eq_extend {x : M} (hv : MDiffAt (TD% (cov v)) x)
  (X Y : TangentSpace I x) : hessian covTM cov v x X Y =
  (cov (fun y ↦ (cov v y) (FiberBundle.extend E Y y)) x) X
    - (cov v x) ((covTM (FiberBundle.extend E Y) x) X) := by
  exact covTM.homBundle_apply_eq_extend cov hv X

/-- Evaluation on a differentiable direction field is the second covariant derivative
corrected by the derivative of that field. -/
theorem hessian_apply {x : M} (hv : MDiffAt (TD% (cov v)) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (X : TangentSpace I x) :
    covTM.hessian cov v x X (Y x) =
      cov (fun y ↦ cov v y (Y y)) x X - cov v x (covTM Y x X) :=
  covTM.homBundle_apply cov hv hY X

/-- The Leibniz evaluation formula characterizes the Hessian, independently of frames. -/
theorem eq_hessian_of_apply {x : M} (hv : MDiffAt (TD% (cov v)) x)
    {L : TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hL : ∀ (X : TangentSpace I x) (Y : Π y : M, TangentSpace I y),
      MDiffAt (T% Y) x →
      L X (Y x) = cov (fun y ↦ cov v y (Y y)) x X - cov v x (covTM Y x X)) :
    L = covTM.hessian cov v x :=
  covTM.eq_homBundle_of_leibniz cov hv hL

/-- The antisymmetric part of the covariant Hessian is curvature minus differentiation
along torsion. This identity uses arbitrary bundle fibres and no metric. -/
theorem hessian_sub_hessian_eq_curvature_sub_torsion [CompleteSpace E] [IsManifold I 2 M]
    {x : M} (hv : MDiffAt (TD% (cov v)) x)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    covTM.hessian cov v x (X x) (Y x) - covTM.hessian cov v x (Y x) (X x) =
      cov.curvature X Y v x - cov v x (covTM.torsion x (X x) (Y x)) := by
  rw [hessian_apply covTM cov v hv hY, hessian_apply covTM cov v hv hX,
    curvature_apply, covTM.torsion_apply hX hY, map_sub, map_sub]
  abel

end CovariantDerivative

end General
