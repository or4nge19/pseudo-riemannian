/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Lowering the regularity of maps

A bundled map of class `C^n` may be read at any lower order, without changing its values.
-/

@[expose] public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {m n : ℕ∞ω}

namespace ContMDiffMap

/-- A `C^n` map read as a `C^m` map, for `m ≤ n`. -/
def ofLe (h : m ≤ n) (f : C^n⟮I, M; I', M'⟯) : C^m⟮I, M; I', M'⟯ :=
  ⟨f, f.contMDiff.of_le h⟩

/-- Lowering the regularity preserves the underlying function. -/
@[simp] theorem coe_ofLe (h : m ≤ n) (f : C^n⟮I, M; I', M'⟯) : ⇑(ofLe h f) = ⇑f := rfl

/-- Lowering the regularity preserves every value. -/
@[simp] theorem ofLe_apply (h : m ≤ n) (f : C^n⟮I, M; I', M'⟯) (x : M) : ofLe h f x = f x := rfl

/-- Lowering a map to its own regularity is the identity. -/
@[simp] theorem ofLe_self (h : n ≤ n) (f : C^n⟮I, M; I', M'⟯) : ofLe h f = f :=
  ContMDiffMap.ext fun _ ↦ rfl

end ContMDiffMap
