/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Lowering the regularity of a bundled section

`ContMDiffSection` stores the regularity in the type, so `ContMDiff.of_le` does not by itself
relate two of them. `ContMDiffSection.ofLe` is that map, and `ContMDiffSection.ofLeₗ` is it as a
linear map; neither touches the underlying function. `ContMDiffSection.contDiff_trivial` reads a
section of the trivial bundle over a normed space as a `C^n` map.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x : M, TopologicalSpace (V x)] [FiberBundle F V]

namespace ContMDiffSection

/-- A `C^n` section read as a `C^m` section, for `m ≤ n`. -/
def ofLe {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m n : ℕ∞ω}
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x : M, TopologicalSpace (V x)] [FiberBundle F V]
    (h : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) : Cₛ^m⟮I; F, V⟯ :=
  ⟨fun x ↦ s x, s.contMDiff.of_le h⟩

@[simp] theorem coe_ofLe (h : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) : ⇑(ofLe h s) = ⇑s := rfl

@[simp] theorem ofLe_apply (h : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) (x : M) : ofLe h s x = s x := rfl

/-- Lowering a section to its own regularity is the identity. -/
@[simp] theorem ofLe_self (h : n ≤ n) (s : Cₛ^n⟮I; F, V⟯) : ofLe h s = s :=
  ContMDiffSection.ext fun _ ↦ rfl

/-- A `C^n` section of the trivial bundle over a normed space is a `C^n` map. -/
theorem contDiff_trivial (s : Cₛ^n⟮𝓘(𝕜, E); F, Bundle.Trivial E F⟯) :
    ContDiff 𝕜 n fun x ↦ (s x : F) :=
  contMDiff_iff_contDiff.mp fun x₀ ↦
    (contMDiffAt_section (F := F) (E := Bundle.Trivial E F) (s := fun x ↦ s x) x₀).mp
      (s.contMDiff x₀)

section Module

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- Lowering the regularity of a section is `𝕜`-linear. -/
def ofLeₗ (h : m ≤ n) : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^m⟮I; F, V⟯ where
  toFun := ofLe h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ofLeₗ_apply (h : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) :
    ofLeₗ (𝕜 := 𝕜) h s = ofLe h s := rfl

end Module

end ContMDiffSection
