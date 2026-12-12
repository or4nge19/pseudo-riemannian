/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.GeodesicSpray

/-!
# Unique differentiability is forced in the restriction of geodesics

`CovariantDerivative.IsGeodesicOn.mono` restricts a geodesic on `s` to a subset `s'` of unique
differentiability. The hypothesis cannot be dropped. On `S = {0} ∪ {1 / (n + 1)}` the points
`1 / (n + 1)` are isolated, so the velocity within `S` vanishes there, while at the accumulation
point `0` it is the velocity of the curve. A line of the plane with nonzero velocity is a geodesic
on `ℝ` (`GeodesicSprayRegression.line_isGeodesicOn`) but not on `S`: its velocity within `S` is not
even continuous within `S` at `0`.

## Main statements

* `Counterexample.GeodesicMono.not_uniqueDiffOn_S`: `S` is not a set of unique differentiability.
* `Counterexample.GeodesicMono.not_isGeodesicOn_S`: the restriction to `S` is not a geodesic.
-/

public noncomputable section

open Set Filter Topology Bundle CovariantDerivative CurveDynamicsRegression
open scoped Manifold

namespace Counterexample.GeodesicMono

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

/-- `0` together with the points `1 / (n + 1)`. -/
def S : Set ℝ := insert 0 (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- The points `1 / (n + 1)` are isolated in `S`. -/
theorem not_accPt_S (n : ℕ) : ¬ AccPt (1 / ((n : ℝ) + 1)) (𝓟 S) := by
  rw [accPt_iff_nhds]
  push Not
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨Ioo (2 / (2 * n + 3)) (2 / (2 * n + 1)), Ioo_mem_nhds ?_ ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rintro y ⟨⟨hl, hu⟩, hy⟩
  rcases hy with rfl | ⟨m, rfl⟩
  · exact absurd hl (not_lt.mpr (by positivity))
  · have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rcases lt_trichotomy m n with h | rfl | h
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      refine absurd hu (not_lt.mpr ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rfl
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      refine absurd hl (not_lt.mpr ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

/-- `S` is not a set of unique differentiability: its point `1` is isolated. -/
theorem not_uniqueDiffOn_S : ¬ UniqueDiffOn ℝ S := fun h ↦ by
  have h1 : 1 / ((0 : ℕ) + 1 : ℝ) ∈ S := mem_insert_of_mem 0 ⟨0, rfl⟩
  exact not_accPt_S 0 (uniqueDiffWithinAt_iff_accPt.mp (h _ h1))

/-- The points `1 / (n + 1)` of `S` tend to `0`. -/
theorem tendsto_S : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[S] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n ↦ mem_insert_of_mem 0 ⟨n, rfl⟩⟩

/-- `0` is an accumulation point of `S`. -/
theorem accPt_S : AccPt (0 : ℝ) (𝓟 S) := by
  rw [accPt_iff_frequently]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.frequently (Frequently.of_forall fun n ↦
    ⟨by positivity, mem_insert_of_mem 0 ⟨n, rfl⟩⟩)

/-- **The restriction of a geodesic to a set without unique differentiability**: a line with
nonzero velocity, a geodesic on `ℝ`, is not a geodesic on `S`. -/
theorem not_isGeodesicOn_S (p : P) {v : P} (hv : v ≠ 0) :
    ¬ (trivialTangent ℝ P).IsGeodesicOn (line p v) S := fun h ↦ by
  have hv0 : (velocityWithin I (line p v) S 0).2 = v := by
    rw [(((line_smooth p v 1) 0).mdifferentiableAt one_ne_zero).velocityWithin_eq
      (uniqueDiffWithinAt_iff_accPt.mpr accPt_S), velocity_line]
    rfl
  have hlim := (continuous_snd.tendsto _).comp
    (((tangentBundleModelSpaceHomeomorph I).continuous.tendsto _).comp
      ((h 0 (mem_insert 0 _)).continuousWithinAt.tendsto.comp tendsto_S))
  have hzero : ((tangentBundleModelSpaceHomeomorph I) (velocityWithin I (line p v) S 0)).2 = 0 :=
    tendsto_nhds_unique (hlim.congr fun n ↦ by
      simp only [Function.comp_apply]
      rw [velocityWithin_of_not_accPt (not_accPt_S n)]
      rfl) tendsto_const_nhds
  exact hv (hv0.symm.trans hzero)

/-- Every hypothesis of `CovariantDerivative.IsGeodesicOn.mono` but unique differentiability
holds: the line is a geodesic on `ℝ ⊇ S`. -/
theorem isGeodesicOn_univ (p v : P) : (trivialTangent ℝ P).IsGeodesicOn (line p v) univ :=
  GeodesicSprayRegression.line_isGeodesicOn p v

end Counterexample.GeodesicMono
