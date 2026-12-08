/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Lowering bundle regularity from four to two

Pinned Mathlib lowers vector-bundle regularity from `2` to `1` by an instance. The derivative of
curvature reads a `C³` bundle through frames, while the curvature tensor is named on a `C²`
bundle; lowering the regularity of a connection tests it on frames of a bundle one degree more
regular. These instances continue the pinned pattern, as `instIsManifoldThreeOfFour` does for
manifolds.

## Main statements

* `instContMDiffVectorBundleTwoOfThree`: a `C³` vector bundle is `C²`.
* `instContMDiffVectorBundleThreeOfFour`: a `C⁴` vector bundle is `C³`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 1 (smoothness classes of manifolds and bundles).
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- A `C³` vector bundle is `C²`. -/
instance instContMDiffVectorBundleTwoOfThree [ContMDiffVectorBundle 3 F E IB] :
    ContMDiffVectorBundle 2 F E IB :=
  ContMDiffVectorBundle.of_le (n := 3) (by norm_cast)

/-- A `C⁴` vector bundle is `C³`. -/
instance instContMDiffVectorBundleThreeOfFour [ContMDiffVectorBundle 4 F E IB] :
    ContMDiffVectorBundle 3 F E IB :=
  ContMDiffVectorBundle.of_le (n := 4) (by norm_cast)
