/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Sections as a module over the functions

The `C^n` sections of a vector bundle form a module over the ring of `C^n` functions, which act
pointwise, `(f • s) x = f x • s x` (Bourbaki, *Variétés* 7.4.1). The action asks of the bundle only
what Mathlib's `ContMDiff.smul_section` asks, and restricted to the constants it is Mathlib's action
of `𝕜` on sections, so the two form a scalar tower.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace ContMDiffSection

/-- `C^n` functions act on `C^n` sections pointwise. -/
instance instSMulContMDiffMap : SMul C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ :=
  ⟨fun f s ↦ ⟨fun x ↦ f x • s x, f.contMDiff.smul_section s.contMDiff⟩⟩

@[simp] theorem contMDiffMap_smul_apply (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    (f • s) x = f x • s x :=
  rfl

/-- The `C^n` sections are a module over the `C^n` functions (Bourbaki, *Variétés* 7.4.1). -/
instance instModuleContMDiffMap : Module C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ where
  one_smul s := ext fun x ↦ one_smul 𝕜 (s x)
  mul_smul f g s := ext fun x ↦ mul_smul (f x) (g x) (s x)
  smul_zero f := ext fun x ↦ smul_zero (f x)
  smul_add f s t := ext fun x ↦ smul_add (f x) (s x) (t x)
  add_smul f g s := ext fun x ↦ add_smul (f x) (g x) (s x)
  zero_smul s := ext fun x ↦ zero_smul 𝕜 (s x)

instance instIsScalarTowerContMDiffMap : IsScalarTower 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ :=
  ⟨fun c f s ↦ ext fun x ↦ smul_assoc c (f x) (s x)⟩

end ContMDiffSection
