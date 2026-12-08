/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Bump functions on manifolds of finite regularity

A smooth bump in coordinates has the regularity of the manifold's chart transitions.
This is the proof of Mathlib's `SmoothBumpFunction.contMDiff`, with the regularity exposed.
Proof source: `Mathlib/Geometry/Manifold/BumpFunction.lean` at `d13f23b7`,
copyright 2021 Yury Kudryashov, Apache 2.0.
-/

public section

open Set Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ∞ω} [IsManifold I n M] {x : M}

/-- Coordinate bump functions inherit every nonanalytic degree of manifold regularity. -/
theorem SmoothBumpFunction.contMDiff_of_le (f : SmoothBumpFunction I x) (hn : n ≤ ∞) :
    ContMDiff I 𝓘(ℝ, ℝ) n f := by
  refine contMDiff_of_tsupport fun y hy ↦ ?_
  have hys := f.tsupport_subset_chartAt_source hy
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (f.eqOn_source.eventuallyEq_of_mem ((chartAt H x).open_source.mem_nhds hys))
  exact (f.contDiffAt.of_le hn).contMDiffAt.comp _ (contMDiffAt_extChartAt' hys)
