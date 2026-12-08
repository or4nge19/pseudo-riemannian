/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Bounded linearity of the alternating flip

`Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean` records the unbundled bounded linearity
of the multilinear operations calculus uses — `isBoundedLinearMap_prod_multilinear`,
`isBoundedLinearMap_continuousMultilinearMap_comp_linear`. This file adds the alternating flip to
that list.

The unbundled form is what calculus consumes. A bundled operator fixes the additive structure of
`E [⋀^ι]→L[𝕜] (F →L[𝕜] G)` to whichever of the topological and normed paths its construction
chose, while `ContDiffWithinAt.continuousLinearMap_comp` asks for the normed one; the two agree by
`rfl` but not by instance search. `IsBoundedLinearMap.contDiff` has no operator in it, so the
question does not arise.

## Main results

* `ContinuousAlternatingMap.isBoundedLinearMap_flipLinear`
* `ContinuousLinearMap.isBoundedLinearMap_flipAlternating`
* `ContinuousAlternatingMap.isBoundedLinearMap_compContinuousLinearMap` — the alternating
  counterpart of `isBoundedLinearMap_continuousMultilinearMap_comp_linear`.
* `ContinuousLinearMap.isBoundedLinearMap_compContinuousAlternatingMap` — the same for
  post-composition of the values by a fixed operator.

Upstream target: `Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean`, beside
`isBoundedLinearMap_continuousMultilinearMap_comp_linear`.
-/

@[expose] public section

namespace ContinuousAlternatingMap

variable (𝕜 E F G ι : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

/-- Flipping an alternating map with operator values is a bounded linear operation: it is linear
in the map and norm preserving (`norm_flipLinear`). -/
theorem isBoundedLinearMap_flipLinear :
    IsBoundedLinearMap 𝕜 fun f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G) => flipLinear f where
  map_add _ _ := ContinuousLinearMap.ext fun _ => ext fun _ => rfl
  map_smul _ _ := ContinuousLinearMap.ext fun _ => ext fun _ => rfl
  bound := ⟨1, one_pos, fun f => by rw [norm_flipLinear, one_mul]⟩

/-- The same for Mathlib's half of the flip. -/
theorem _root_.ContinuousLinearMap.isBoundedLinearMap_flipAlternating :
    IsBoundedLinearMap 𝕜 fun f : F →L[𝕜] (E [⋀^ι]→L[𝕜] G) =>
      ContinuousLinearMap.flipAlternating f where
  map_add _ _ := ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  map_smul _ _ := ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  bound := ⟨1, one_pos, fun f => by rw [ContinuousLinearMap.norm_flipAlternating, one_mul]⟩

/-- Post-composing the values of an alternating map by a fixed operator is a bounded linear
operation, so it costs no derivative. The bound is Mathlib's
`ContinuousLinearMap.norm_compContinuousAlternatingMap_le`. -/
theorem _root_.ContinuousLinearMap.isBoundedLinearMap_compContinuousAlternatingMap
    (g : F →L[𝕜] G) :
    IsBoundedLinearMap 𝕜 fun f : E [⋀^ι]→L[𝕜] F => g.compContinuousAlternatingMap f where
  map_add _ _ := ext fun _ => by simp
  map_smul _ _ := ext fun _ => by simp
  bound := ⟨‖g‖ + 1, by positivity, fun f =>
    (g.norm_compContinuousAlternatingMap_le f).trans (by nlinarith [norm_nonneg f, norm_nonneg g])⟩

section Comp

variable (𝕜 E E' F ι : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]

/-- Given a fixed continuous linear map `g`, precomposing an alternating map with `g` in every
slot is a bounded linear operation: this is the alternating counterpart of
`isBoundedLinearMap_continuousMultilinearMap_comp_linear`. -/
theorem isBoundedLinearMap_compContinuousLinearMap (g : E' →L[𝕜] E) :
    IsBoundedLinearMap 𝕜 fun f : E [⋀^ι]→L[𝕜] F => f.compContinuousLinearMap g where
  map_add _ _ := ext fun _ => rfl
  map_smul _ _ := ext fun _ => rfl
  bound := ⟨‖g‖ ^ Fintype.card ι + 1, by positivity, fun f =>
    (f.norm_compContinuousLinearMap_le g).trans
      (by nlinarith [norm_nonneg f, pow_nonneg (norm_nonneg g) (Fintype.card ι)])⟩

end Comp

end ContinuousAlternatingMap
