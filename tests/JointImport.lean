/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib
import PseudoRiemannian

/-!
# The library imports together with Mathlib

This file imports all of Mathlib and then the library: a library declaration that redeclares a
Mathlib name fails here. Each example uses one bridge from a Mathlib notion to its
pseudo-Riemannian generalization, with Mathlib's Riemannian API in scope.
-/

open Bundle CovariantDerivative
open scoped Manifold

namespace JointImportTest

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  (cov : CovariantDerivative I F V)

/-- A Riemannian bundle is a pseudo-Riemannian bundle. -/
example : IsContMDiffPseudoRiemannianBundle I 1 F V :=
  inferInstance

/-- Mathlib's compatibility tensor is the pseudo-Riemannian one. -/
example : cov.derivMetricTensor = cov.derivPseudoMetricTensor :=
  cov.derivMetricTensor_eq_derivPseudoMetricTensor

/-- Mathlib's metric compatibility is the pseudo-Riemannian one. -/
example [IsManifold I 1 M] : cov.IsMetricCompatible ↔ cov.IsPseudoMetricCompatible :=
  cov.isMetricCompatible_iff_isPseudoMetricCompatible

end Bundle

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Mathlib's Levi-Civita connection is a pseudo-Riemannian Levi-Civita connection. -/
example : (leviCivitaConnection I M).IsPseudoLeviCivitaConnection :=
  (isLeviCivitaConnection_iff_isPseudoLeviCivitaConnection I _).1
    (isLeviCivitaConnection_leviCivitaConnection I)

/-- The Levi-Civita connection constructed here agrees with Mathlib's on differentiable fields. -/
example {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace I x) :
    pseudoLeviCivitaConnection I M Y x X₀ = leviCivitaConnection I M Y x X₀ :=
  pseudoLeviCivitaConnection_apply_eq_leviCivitaConnection I hY X₀

/-- Mathlib's Riemannian API stays usable next to the library: the inner product is nonnegative. -/
example (x : M) (v : TangentSpace I x) : 0 ≤ inner ℝ v v :=
  real_inner_self_nonneg

end Tangent

end JointImportTest
