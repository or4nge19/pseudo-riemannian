/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Regularity of the tangent bundle of a `C³` and of a `C⁴` manifold

The tangent bundle of a `C^{n+1}` manifold is a `C^n` vector bundle
(`TangentBundle.contMDiffVectorBundle`). Pinned Mathlib installs this as an instance at the
degrees `∞`, `ω` and `2 ⇒ 1` (`Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean`). Curvature
is named on a `C²` tangent bundle and differentiated on a `C³` one, so the next two finite
degrees are instances too: a theorem stated on a `C³` (or `C⁴`) manifold needs no separate
tangent-bundle binder.

## Main statements

* `TangentBundle.instContMDiffVectorBundleTwo`: the tangent bundle of a `C³` manifold is `C²`.
* `TangentBundle.instContMDiffVectorBundleThree`: the tangent bundle of a `C⁴` manifold is `C³`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 1 (the tangent bundle).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent bundle of a `C³` manifold is a `C²` vector bundle. -/
instance instContMDiffVectorBundleTwo [h : IsManifold I 3 M] :
    ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I := by
  have : IsManifold I (2 + 1) M := h
  exact TangentBundle.contMDiffVectorBundle

/-- The tangent bundle of a `C⁴` manifold is a `C³` vector bundle. -/
instance instContMDiffVectorBundleThree [h : IsManifold I 4 M] :
    ContMDiffVectorBundle 3 E (TangentSpace I : M → Type _) I := by
  have : IsManifold I (3 + 1) M := h
  exact TangentBundle.contMDiffVectorBundle

end TangentBundle
