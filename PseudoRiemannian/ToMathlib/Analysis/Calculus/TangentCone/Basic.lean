/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# The tangent cone of a closed submodule

`Submodule.tangentConeAt_subset`: a closed submodule contains its own tangent cone.
-/

@[expose] public section

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- A closed submodule contains its own tangent cone. -/
theorem Submodule.tangentConeAt_subset (S : Submodule R E) (hS : IsClosed (S : Set E)) {x : E}
    (hx : x ∈ S) : tangentConeAt R (S : Set E) x ⊆ S := fun y hy ↦ by
  obtain ⟨ι, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  exact hS.mem_of_tendsto hcd
    (hds.mono fun m hm ↦ S.smul_mem (c m) (by simpa using S.sub_mem hm hx))
