/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The tangent bundle of a `C³` and of a `C⁴` manifold

The tangent bundle of a `C^{n+1}` manifold is a `C^n` vector bundle
(`TangentBundle.contMDiffVectorBundle`). This file registers the cases `n = 2` and `n = 3` as
instances, so that a theorem stated on a `C³` or a `C⁴` manifold needs no separate hypothesis on
its tangent bundle. It also shows that the tangent trivialization at a point is the identity on the
fibre over that point, and that the tangent trivializations of a normed space are the identity.

## Main statements

* `TangentBundle.instContMDiffVectorBundleTwo`: the tangent bundle of a `C³` manifold is `C²`.
* `TangentBundle.instContMDiffVectorBundleThree`: the tangent bundle of a `C⁴` manifold is `C³`.
* `TangentBundle.continuousLinearMapAt_trivializationAt_self`,
  `TangentBundle.symmL_trivializationAt_self`: read at its own centre, the tangent trivialization
  is the identity.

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


section Self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Read at its own centre, the tangent trivialization is the identity. -/
theorem continuousLinearMapAt_trivializationAt_self (b : M) :
    (trivializationAt E (TangentSpace I) b).continuousLinearMapAt 𝕜 b =
      ContinuousLinearMap.id 𝕜 E :=
  ContinuousLinearMap.ext fun v => by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H b)]
    exact tangentCoordChange_self (I := I) (x := b) (z := b) (v := v) (mem_extChartAt_source b)

/-- Read at its own centre, the inverse tangent trivialization is the identity. -/
theorem symmL_trivializationAt_self (b : M) :
    (trivializationAt E (TangentSpace I) b).symmL 𝕜 b = ContinuousLinearMap.id 𝕜 E :=
  ContinuousLinearMap.ext fun v => by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H b)]
    exact tangentCoordChange_self (I := I) (x := b) (z := b) (v := v) (mem_extChartAt_source b)

/-- Read at its own centre, the inverse tangent trivialization fixes every vector. -/
theorem symm_trivializationAt_self (b : M) (w : E) :
    (trivializationAt E (TangentSpace I) b).symm b w = w := by
  rw [← Trivialization.symmL_apply (R := 𝕜) _ (mem_baseSet_trivializationAt E (TangentSpace I) b),
    symmL_trivializationAt_self]
  rfl

/-- Read at its own centre, the tangent trivialization returns the vector itself. -/
theorem trivializationAt_self_snd (v : TangentBundle I M) :
    (trivializationAt E (TangentSpace I) v.proj v).2 = v.2 := by
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _
    (mem_baseSet_trivializationAt E (TangentSpace I) v.proj),
    continuousLinearMapAt_trivializationAt_self]
  rfl

end Self

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a model space the inverse tangent trivialization is the identity of the fibre. -/
theorem symmL_model_space_id (b b' : F) :
    (trivializationAt F (TangentSpace 𝓘(𝕜, F)) b).symmL 𝕜 b' =
      ContinuousLinearMap.id 𝕜 (TangentSpace 𝓘(𝕜, F) b') :=
  TangentBundle.symmL_model_space b b'

/-- On a model space the tangent trivialization is the identity of the fibre. -/
theorem continuousLinearMapAt_model_space_id (b b' : F) :
    (trivializationAt F (TangentSpace 𝓘(𝕜, F)) b).continuousLinearMapAt 𝕜 b' =
      ContinuousLinearMap.id 𝕜 (TangentSpace 𝓘(𝕜, F) b') :=
  TangentBundle.continuousLinearMapAt_model_space b b'

end TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every trivialization of the tangent bundle of the tangent bundle of a normed space `F` reads a
tangent vector as itself. -/
theorem snd_trivializationAt_tangentBundle_model_space_apply (p₀ p : TangentBundle 𝓘(𝕜, F) F)
    (u : F × F) :
    (trivializationAt (F × F) (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F))) p₀ ⟨p, u⟩).2 = u := by
  simp only [TangentBundle.trivializationAt_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, tangentBundle_model_space_coe_chartAt,
    tangentBundle_model_space_coe_chartAt_symm, modelWithCorners_prod_coe,
    modelWithCornersSelf_coe, modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe_symm,
    Prod.map_id, Set.range_id, fderivWithin_univ]
  exact DFunLike.congr_fun (fderiv_id (𝕜 := 𝕜) (E := F × F)) u
