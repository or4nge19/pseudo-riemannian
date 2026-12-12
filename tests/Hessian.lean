/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian.Function
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-! # Hessians on native pseudo-Riemannian tangent fibres

Symmetry uses a `C¹` metric and a `C²` function, without assuming a norm on tangent
fibres. A `C²` metric gives a `C¹` Hessian of a `C³` function. The companion
`MetricCurvature` regression checks a nonsymmetric Hessian for a connection with torsion.
-/

public section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

example {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x) (X Y : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x X Y =
      (pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x Y X :=
  (pseudoLeviCivitaConnection I M).hessian_trivial_symm
    (torsion_pseudoLeviCivitaConnection_eq_zero I) hf X Y

example [T2Space M] [IsManifold I 3 M]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {f : M → ℝ} (hf : CMDiff 3 f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y)
        y ((pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f y)) := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E
      (TangentSpace I : M → Type _) := by norm_num; infer_instance
  have : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 :=
    contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M
  have : IsManifold I (1 + 1 + 1) M := by norm_num; infer_instance
  exact (pseudoLeviCivitaConnection I M).contMDiff_hessian_trivial (by norm_num) hf
