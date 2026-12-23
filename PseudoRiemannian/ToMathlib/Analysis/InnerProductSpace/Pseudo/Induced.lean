/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo

/-!
# The pseudo-inner product induced along a continuous linear equivalence

`PseudoInnerProductSpace.induced e`, for `e : G ≃L[𝕜] E`, is the pseudo-inner product
`⟪v, w⟫ = ⟪e v, e w⟫` on `G` (`pseudoInner_induced`), for which `e` is an isometry. It is the
transport of a metric along a linear identification, as Mathlib's `InnerProductSpace.induced` is
for inner products; along an equivalence nondegeneracy is inherited, so no hypothesis is asked.
The fibres of a vector bundle are read on the model fibre this way.
-/

@[expose] public section

namespace PseudoInnerProductSpace

variable {𝕜 E G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PseudoInnerProductSpace 𝕜 E] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- The pseudo-inner product `⟪v, w⟫ = ⟪e v, e w⟫` induced on `G` by `e : G ≃L[𝕜] E`. -/
abbrev induced (e : G ≃L[𝕜] E) : PseudoInnerProductSpace 𝕜 G where
  pseudoInnerSL := ContinuousLinearMap.precomp 𝕜 (e : G →L[𝕜] E) ∘SL
    ((pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜) ∘SL (e : G →L[𝕜] E))
  pseudoInner_conj_symm v w := PseudoInnerProductSpace.pseudoInner_conj_symm (e v) (e w)
  pseudoInner_nondegenerate v hv := e.map_eq_zero_iff.1
    (PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) (e v) fun w ↦ by
      simpa using hv (e.symm w))

/-- The induced pseudo-inner product is the pairing of the images. -/
@[simp]
theorem pseudoInner_induced (e : G ≃L[𝕜] E) (v w : G) :
    (letI := induced e; pseudoInner 𝕜 v w) = pseudoInner 𝕜 (e v) (e w) :=
  rfl

end PseudoInnerProductSpace
