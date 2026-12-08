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

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {x₀ : M}

theorem tsupport_indicator_comp_extChartAt_subset {G : Type*} [Zero G] {ψ : E → G}
    (hψ : HasCompactSupport ψ) (hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target) :
    tsupport ((extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀)) ⊆
      (extChartAt I x₀).symm '' (tsupport ψ ∩ range I) :=
  closure_minimal (fun x hx => ⟨extChartAt I x₀ x,
      ⟨subset_tsupport _ (Set.indicator_apply_ne_zero.mp hx).2,
        extChartAt_target_subset_range x₀
          ((extChartAt I x₀).map_source (Set.indicator_apply_ne_zero.mp hx).1)⟩,
      (extChartAt I x₀).left_inv (Set.indicator_apply_ne_zero.mp hx).1⟩)
    ((hψ.isCompact.inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hψt)).isClosed

theorem hasCompactSupport_indicator_comp_extChartAt {G : Type*} [Zero G] {ψ : E → G}
    (hψ : HasCompactSupport ψ) (hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target) :
    HasCompactSupport ((extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀)) :=
  ((hψ.isCompact.inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hψt)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_indicator_comp_extChartAt_subset hψ hψt)

theorem contMDiff_indicator_comp_extChartAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {ψ : E → G} {n : ℕ∞ω} [IsManifold I n M] (hψ : ContDiff 𝕜 n ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target) :
    ContMDiff I 𝓘(𝕜, G) n ((extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀)) :=
  contMDiff_of_tsupport fun x hx => by
    obtain ⟨z, hz, rfl⟩ := tsupport_indicator_comp_extChartAt_subset hψc hψt hx
    exact (hψ.contMDiff.contMDiffAt.comp _ (contMDiffAt_extChartAt' (by
      simpa only [extChartAt_source] using (extChartAt I x₀).map_target (hψt hz)))
      ).congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds
        ((extChartAt I x₀).map_target (hψt hz))) fun y hy => Set.indicator_of_mem hy _)
