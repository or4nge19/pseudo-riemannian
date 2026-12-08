/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.BumpFunction

/-!
# Extending regular section germs

Cutting off a section on an open set by a coordinate bump produces a global section which
agrees near the chosen point and vanishes outside the open set. The prescribed nonanalytic
regularity is proved, not supplied as extension data. No finite-rank or completeness assumption
on the fibre is needed. Finite regularity at a point first gives regularity on a neighborhood.
-/

public section

open Bundle Filter Function Set
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsManifold I n M] {x : M} {s : Set M} {σ : Π x : M, V x}

/-- A regular section on an open set has a global representative of its germ,
zero outside the set. -/
theorem ContMDiffOn.exists_contMDiff_section_eq_nhds (hσ : CMDiff[s] n (T% σ))
    (hs : IsOpen s) (hx : x ∈ s) (hn : n ≤ ∞) :
    ∃ τ : Π x : M, V x, CMDiff n (T% τ) ∧ (∀ y ∉ s, τ y = 0) ∧
      ∀ᶠ y in 𝓝 x, τ y = σ y := by
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (hs.mem_nhds hx)
  refine ⟨(f : M → ℝ) • σ,
    (f.contMDiff_of_le hn).contMDiffOn.smul_section_of_tsupport hs hf hσ, ?_, ?_⟩
  · intro y hy
    have hf0 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf h))
    simp [hf0]
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]

/-- A section of finite regularity at a point has a global representative of the same germ. -/
theorem ContMDiffAt.exists_contMDiff_section_eq_nhds [ContMDiffVectorBundle n F V I]
    (hσ : CMDiffAt n (T% σ) x) (hn : n < ∞) :
    ∃ τ : Π x : M, V x, CMDiff n (T% τ) ∧ ∀ᶠ y in 𝓝 x, τ y = σ y := by
  obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds hn.ne).mp hσ
  obtain ⟨t, htu, ht, hxt⟩ := mem_nhds_iff.mp hu
  obtain ⟨τ, hτ, _, heq⟩ := (hσu.mono htu).exists_contMDiff_section_eq_nhds ht hxt hn.le
  exact ⟨τ, hτ, heq⟩
