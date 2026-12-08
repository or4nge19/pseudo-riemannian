/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Topological module structure on the fibres of a pullback bundle, and its frames

Mathlib gives the fibres of `f *ᵖ E` a `TopologicalSpace`, an `AddCommMonoid`, an `SMul` and a
`Module`, which is what `VectorBundle.pullback` needs, but stops there: `Pullback` is a `def`, so
instance search does not unfold `(f *ᵖ E) x` to `E (f x)` and every further class has to be
transferred by hand. Sections of a pullback bundle (`ContMDiffSection`) need the group, and a hom
bundle into a pullback needs its fibres to be topological modules. The three instances are recorded
here, definitionally those of the fibre `E (f x)`; the underlying monoid is Mathlib's.

The linear readout of a pulled-back trivialization at `b` is the readout of the original one at
`f b` (`Bundle.Trivialization.pullback_continuousLinearMapAt`), and so is the inverse readout
(`Bundle.Trivialization.pullback_symmL`); for the preferred trivializations these are
`Bundle.Pullback.continuousLinearMapAt_trivializationAt` and
`Bundle.Pullback.symmL_trivializationAt`.

Ported from `Noether/FromMathlib/Topology/VectorBundle/Constructions.lean` at
`noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`. The atlas-membership instance is extracted
from that commit's `Geometry/Manifold/VectorBundle/Pullback.lean`. Pin adaptations: public
modules and local import organization; declaration names and bodies are retained.
-/

public section

namespace Bundle

variable {B B' : Type*} (E : B → Type*) (f : B' → B)

instance Pullback.instAddCommGroup [∀ x : B, AddCommGroup (E x)] (x : B') :
    AddCommGroup ((f *ᵖ E) x) :=
  inferInstanceAs <| AddCommGroup (E (f x))

instance Pullback.instIsTopologicalAddGroup [∀ x : B, TopologicalSpace (E x)]
    [∀ x : B, AddCommGroup (E x)] [∀ x : B, IsTopologicalAddGroup (E x)] (x : B') :
    IsTopologicalAddGroup ((f *ᵖ E) x) :=
  inferInstanceAs <| IsTopologicalAddGroup (E (f x))

instance Pullback.instContinuousSMul {R : Type*} [Semiring R] [TopologicalSpace R]
    [∀ x : B, TopologicalSpace (E x)] [∀ x : B, AddCommMonoid (E x)] [∀ x : B, Module R (E x)]
    [∀ x : B, ContinuousSMul R (E x)] (x : B') :
    ContinuousSMul R ((f *ᵖ E) x) :=
  inferInstanceAs <| ContinuousSMul R (E (f x))

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, Nonempty (E x)] [FiberBundle F E] {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

variable {E}

/-- A pulled-back atlas trivialization belongs to the native pullback bundle's atlas. -/
instance Trivialization.pullback_memTrivializationAtlas
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (f : K) :
    MemTrivializationAtlas (e.pullback f) :=
  ⟨⟨e, inferInstance, rfl⟩⟩

/-- The linear readout of a pulled-back trivialization at `b` is the readout of the trivialization
at `f b`. -/
theorem Trivialization.pullback_continuousLinearMapAt (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    (f : K) (b : B') (v : ((f : B' → B) *ᵖ E) b) :
    (e.pullback f).continuousLinearMapAt 𝕜 b v = e.continuousLinearMapAt 𝕜 (f b) v :=
  rfl

/-- The inverse linear readout of a pulled-back trivialization at `b` is the inverse readout of the
trivialization at `f b`. -/
theorem Trivialization.pullback_symmL (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (f : K)
    (b : B') (v : F) : (e.pullback f).symmL 𝕜 b v = e.symmL 𝕜 (f b) v := by
  by_cases hb : f b ∈ e.baseSet
  · exact ((e.pullback f).symmL_apply (R := 𝕜) hb v).trans <|
      ((congrArg ((e.pullback f).symm b) (congrArg Prod.snd (e.apply_mk_symm hb v))).symm.trans
        ((e.pullback f).symm_apply_apply_mk hb _)).trans (e.symmL_apply (R := 𝕜) hb v).symm
  · exact ((e.pullback f).symmL_apply_of_notMem (R := 𝕜) hb v).trans
      (e.symmL_apply_of_notMem (R := 𝕜) hb v).symm

variable [VectorBundle 𝕜 F E]

/-- The preferred trivialization of `f *ᵖ E` at `b₀` reads a fibre element over `b` as the
preferred trivialization of `E` at `f b₀` reads it over `f b`. -/
theorem Pullback.continuousLinearMapAt_trivializationAt (f : K) (b₀ b : B')
    (v : ((f : B' → B) *ᵖ E) b) :
    (trivializationAt F ((f : B' → B) *ᵖ E) b₀).continuousLinearMapAt 𝕜 b v =
      (trivializationAt F E (f b₀)).continuousLinearMapAt 𝕜 (f b) v :=
  Trivialization.pullback_continuousLinearMapAt (trivializationAt F E (f b₀)) f b v

/-- The inverse readout of the preferred trivialization of `f *ᵖ E` at `b₀` over `b` is that of
the preferred trivialization of `E` at `f b₀` over `f b`. -/
theorem Pullback.symmL_trivializationAt (f : K) (b₀ b : B') (v : F) :
    (trivializationAt F ((f : B' → B) *ᵖ E) b₀).symmL 𝕜 b v =
      (trivializationAt F E (f b₀)).symmL 𝕜 (f b) v :=
  Trivialization.pullback_symmL (trivializationAt F E (f b₀)) f b v

end

end Bundle
