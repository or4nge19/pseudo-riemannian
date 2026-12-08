/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Noether.FromMathlib.Topology.VectorBundle.Constructions

/-!
# Pulled-back trivializations belong to the pullback atlas

noether's `Noether/FromMathlib/Topology/VectorBundle/Constructions.lean` gives the fibres of a
pullback bundle `f *ᵖ E` their group, topological-group and continuous-scalar instances
(definitionally those of `E (f x)`) and reads pulled-back trivializations
(`Bundle.Trivialization.pullback_continuousLinearMapAt`, `Bundle.Trivialization.pullback_symmL`,
`Bundle.Pullback.continuousLinearMapAt_trivializationAt`, `Bundle.Pullback.symmL_trivializationAt`);
it is consumed. This file adds that a pulled-back atlas trivialization belongs to the native
pullback bundle's atlas, so the trivialization API that asks `MemTrivializationAtlas` applies to it.

The consumed declarations were ported here from
`noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`; they are now read from the noether dependency,
under the same names. The atlas-membership instance is extracted from that commit's
`Geometry/Manifold/VectorBundle/Pullback.lean`.
-/

public section

namespace Bundle

variable {B B' : Type*} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace B] [TopologicalSpace B']
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, Nonempty (E x)] [FiberBundle F E]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- A pulled-back atlas trivialization belongs to the native pullback bundle's atlas. -/
instance Trivialization.pullback_memTrivializationAtlas
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (f : K) :
    MemTrivializationAtlas (e.pullback f) :=
  ⟨⟨e, inferInstance, rfl⟩⟩

end Bundle
