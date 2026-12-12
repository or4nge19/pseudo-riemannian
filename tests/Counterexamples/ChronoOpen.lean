/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.CausalEngine

/-!
# Lower semicontinuity of the cones is forced for the openness of `I⁺`

`ConeStructure.isOpen_chronoFuture` (O'Neill, Lemma 14.3) assumes that the open cones form an open
subset of the tangent bundle. On the plane (time first), take Minkowski's cone everywhere except on
the half-line `L = {(t, 0) : t > 0}`, where the cone degenerates to the ray `x = 0`, `t > 0`. The
cones are blunt and convex, but on `L` they have empty interior. A timelike curve ends with a
velocity in the open cone, so no timelike curve ends on `L`; the segment from `(-1, 0)` to the
origin stays off `L`. So `I⁺((-1, 0))` contains the origin and no point of `L`, which accumulates
at the origin: it is not open, and the open cones do not form an open set.

## Main statements

* `Counterexample.ChronoOpen.not_isOpen_chronoFuture`: `I⁺((-1, 0))` is not open.
* `Counterexample.ChronoOpen.not_isOpen_interiorTotalSet`: the hypothesis fails.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold Topology

namespace Counterexample.ChronoOpen

/-- The half-line `{(t, 0) : t > 0}`, where the cones degenerate. -/
def halfLine : Set (ℝ × ℝ) := {x | x.2 = 0 ∧ 0 < x.1}

open scoped Classical in
/-- Minkowski's cone off the half-line, the ray on it. -/
noncomputable def cones (x : ℝ × ℝ) : ConvexCone ℝ (ℝ × ℝ) :=
  if x ∈ halfLine then rayCone else minkowskiCone

theorem cones_blunt (x : ℝ × ℝ) : (cones x).Blunt := by
  by_cases h : x ∈ halfLine
  · rw [cones, ite_eq_left h]
    exact rayCone_blunt
  · rw [cones, ite_eq_right h]
    exact minkowskiCone_blunt

/-- The cone structure with Minkowski's cones off the half-line and rays on it. -/
noncomputable def degenerate : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone := cones
  blunt := cones_blunt

theorem degenerate_cone_of_mem {x : ℝ × ℝ} (hx : x ∈ halfLine) : degenerate.cone x = rayCone :=
  ite_eq_left hx

theorem degenerate_cone_of_notMem {x : ℝ × ℝ} (hx : x ∉ halfLine) :
    degenerate.cone x = minkowskiCone :=
  ite_eq_right hx

/-- The origin is in the chronological future of `(-1, 0)`. -/
theorem zero_mem_chronoFuture : ((0, 0) : ℝ × ℝ) ∈ degenerate.chronoFuture {(-1, 0)} := by
  refine ⟨(-1, 0), rfl, fun t ↦ (t - 1, 0), IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc
    ((contDiff_id.sub contDiff_const).prodMk contDiff_const).contMDiff.contMDiffOn le_rfl
    fun _ _ _ hsub t ht ↦ ?_, by simp, by simp⟩
  have ht' := hsub ht
  have hnot : ((t - 1, 0) : ℝ × ℝ) ∉ halfLine := fun h ↦ by linarith [h.2, ht'.2]
  have hd : HasDerivAt (fun t : ℝ ↦ ((t - 1, 0) : ℝ × ℝ)) (1, 0) t :=
    ((hasDerivAt_id t).sub_const 1).prodMk (hasDerivAt_const t (0 : ℝ))
  simp only [degenerate_cone_of_notMem hnot]
  rw [velocityWithin_model_space, hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht')]
  exact mem_interior_minkowskiCone (v := (1, 0)) (by norm_num)

/-- No point of the half-line is in any chronological future. -/
theorem notMem_chronoFuture {x : ℝ × ℝ} (hx : x ∈ halfLine) (A : Set (ℝ × ℝ)) :
    x ∉ degenerate.chronoFuture A := by
  rintro ⟨p, -, h⟩
  have h' := ChronoLT.nonempty_interior_cone_right h
  rw [degenerate_cone_of_mem hx] at h'
  exact h'.ne_empty interior_rayCone

/-- `I⁺((-1, 0))` is not open. -/
theorem not_isOpen_chronoFuture : ¬ IsOpen (degenerate.chronoFuture {(-1, 0)}) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h _ zero_mem_chronoFuture
  refine notMem_chronoFuture (x := (ε / 2, 0)) ⟨rfl, half_pos hε⟩ _ (hball ?_)
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only
  rw [sub_zero, sub_zero, abs_zero, abs_of_pos (half_pos hε)]
  exact max_lt (half_lt_self hε) hε

/-- The open cones of `degenerate` do not form an open subset of the tangent bundle. -/
theorem not_isOpen_interiorTotalSet : ¬ IsOpen degenerate.interiorTotalSet :=
  fun h ↦ not_isOpen_chronoFuture (degenerate.isOpen_chronoFuture h _)

end Counterexample.ChronoOpen
