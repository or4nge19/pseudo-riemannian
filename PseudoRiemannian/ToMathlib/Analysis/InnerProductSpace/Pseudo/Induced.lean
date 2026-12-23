/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo

/-!
# The pseudo-inner product induced along a continuous linear map

`PseudoInnerProductSpace.induced f hf`, for `f : G →L[𝕜] E` along which the pullback is
nondegenerate (`hf`), is the pseudo-inner product `⟪v, w⟫ = ⟪f v, f w⟫` on `G`
(`pseudoInner_induced`), as Mathlib's `InnerProductSpace.induced` is for inner products. An
indefinite form can degenerate on a subspace, so `hf` is asked; it is the nondegeneracy of the
restricted form for `restrict` (the inclusion of a subspace) and automatic along an equivalence
(`inducedEquiv`), which transports a metric along a linear identification, as the fibres of a
vector bundle are read on the model fibre.
-/

@[expose] public section

namespace PseudoInnerProductSpace

variable {𝕜 E G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PseudoInnerProductSpace 𝕜 E] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- The pseudo-inner product `⟪v, w⟫ = ⟪f v, f w⟫` induced on `G` by a continuous linear map
`f : G →L[𝕜] E` along which it is nondegenerate. -/
abbrev induced (f : G →L[𝕜] E) (hf : ∀ v, (∀ w, pseudoInner 𝕜 (f v) (f w) = 0) → v = 0) :
    PseudoInnerProductSpace 𝕜 G where
  pseudoInnerSL := ContinuousLinearMap.precomp 𝕜 f ∘SL
    ((pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜) ∘SL f)
  pseudoInner_conj_symm v w := PseudoInnerProductSpace.pseudoInner_conj_symm (f v) (f w)
  pseudoInner_nondegenerate := hf

/-- The induced pseudo-inner product is the pairing of the images. -/
@[simp]
theorem pseudoInner_induced (f : G →L[𝕜] E)
    (hf : ∀ v, (∀ w, pseudoInner 𝕜 (f v) (f w) = 0) → v = 0) (v w : G) :
    (letI := induced f hf; pseudoInner 𝕜 v w) = pseudoInner 𝕜 (f v) (f w) :=
  rfl

/-- The pseudo-inner product `⟪v, w⟫ = ⟪e v, e w⟫` induced on `G` by `e : G ≃L[𝕜] E`: the case of
`induced` in which nondegeneracy is inherited. -/
abbrev inducedEquiv (e : G ≃L[𝕜] E) : PseudoInnerProductSpace 𝕜 G :=
  induced (e : G →L[𝕜] E) fun v hv ↦ e.map_eq_zero_iff.1
    (PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) (e v) fun w ↦ by
      simpa using hv (e.symm w))

end PseudoInnerProductSpace
