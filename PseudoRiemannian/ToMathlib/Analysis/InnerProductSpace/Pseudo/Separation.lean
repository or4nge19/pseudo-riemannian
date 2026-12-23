/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo

/-!
# A pseudo-inner product space is Hausdorff

By nondegeneracy the continuous functionals `⟪y, ·⟫` separate points, so every pseudo-inner
product space is Hausdorff (`PseudoInnerProductSpace.t2Space_of_pseudoInner`), with no axiom on
its topology: a statement that carries a pseudo-inner product never needs to assume `T2Space`.
-/

@[expose] public section

namespace PseudoInnerProductSpace

/-- A pseudo-inner product space is Hausdorff: the continuous functionals obtained by fixing one
slot separate points. -/
theorem t2Space_of_pseudoInner (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [PseudoInnerProductSpace 𝕜 V] : T2Space V :=
  T2Space.of_injective_continuous (f := fun x y : V ↦ pseudoInner 𝕜 y x)
    (fun _ _ h ↦ ext_pseudoInner_left fun y ↦ congrFun h y)
    (continuous_pi fun y ↦ (pseudoInnerSL (𝕜 := 𝕜) y).continuous)

end PseudoInnerProductSpace
