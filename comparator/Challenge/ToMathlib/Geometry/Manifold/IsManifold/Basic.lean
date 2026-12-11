/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.Basic`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
public section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C⁴` manifold is `C³`. -/
instance instIsManifoldThreeOfFour [IsManifold I 4 M] : IsManifold I 3 M :=
  sorry

end
end
