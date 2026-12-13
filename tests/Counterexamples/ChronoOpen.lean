/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.CausalEngine

/-!
# Timelike vectors are not the open cones without lower semicontinuity

A timelike vector is a point of the interior, in the tangent bundle, of the cone bundle
(`ConeStructure.timelike`), so `I⁺` is open for every cone structure
(`ConeStructure.isOpen_chronoFuture`). When the open cones form an open set the timelike cones are
the open cones (`ConeStructure.timelike_cone_eq_interior`), and that hypothesis is forced. On the
plane (time first), take Minkowski's cone everywhere except on the half-line
`L = {(t, 0) : t > 0}`, where the cone degenerates to the ray `x = 0`, `t > 0`. The cones are blunt
and convex. Every neighbourhood of the origin meets `L`, where vectors near `(1, 0)` off the ray are
not causal, so the origin has no timelike vector although its open cone is Minkowski's. The segment
from `(-1, 0)` to the origin has its velocity in the open cones, and the origin is not in
`I⁺((-1, 0))`: with the open cones in place of the timelike vectors, `I⁺((-1, 0))` would contain
the origin and no point of `L`, which accumulates there, and would not be open.

## Main statements

* `Counterexample.ChronoOpen.notMem_timelike_cone_zero`: the origin has no timelike vector.
* `Counterexample.ChronoOpen.not_isOpen_interiorTotalSet`: the open cones do not form an open set.
* `Counterexample.ChronoOpen.isPiecewiseConeCurveOn_interior`,
  `Counterexample.ChronoOpen.zero_notMem_chronoFuture`: the segment to the origin has its velocity
  in the open cones, and the origin is not in `I⁺((-1, 0))`.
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

/-- The segment from `(-1, 0)` to the origin has its velocity in the open cones. -/
theorem isPiecewiseConeCurveOn_interior :
    IsPiecewiseConeCurveOn 𝓘(ℝ, ℝ × ℝ) 1
      (fun x ↦ interior (degenerate.cone x : Set (TangentSpace 𝓘(ℝ, ℝ × ℝ) x)))
      (fun t ↦ (t - 1, 0)) (Icc 0 1) := by
  refine IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc
    ((contDiff_id.sub contDiff_const).prodMk contDiff_const).contMDiff.contMDiffOn le_rfl
    fun _ _ _ hsub t ht ↦ ?_
  have ht' := hsub ht
  have hnot : ((t - 1, 0) : ℝ × ℝ) ∉ halfLine := fun h ↦ by linarith [h.2, ht'.2]
  have hd : HasDerivAt (fun t : ℝ ↦ ((t - 1, 0) : ℝ × ℝ)) (1, 0) t :=
    ((hasDerivAt_id t).sub_const 1).prodMk (hasDerivAt_const t (0 : ℝ))
  simp only [degenerate_cone_of_notMem hnot]
  rw [velocityWithin_model_space, hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht')]
  exact mem_interior_minkowskiCone (v := (1, 0)) (by norm_num)

/-- The origin has no timelike vector: near `((0, 0), v)` in the tangent bundle lie
`((ε, 0), v)` and `((ε, 0), v + (0, ε))`, and on `L` they cannot both be on the ray. -/
theorem notMem_timelike_cone_zero (v : ℝ × ℝ) : v ∉ degenerate.timelike.cone (0, 0) := by
  intro hv'
  have hv := (mem_timelike_cone degenerate (x := ((0 : ℝ), (0 : ℝ))) (v := v)).1 hv'
  rw [mem_interior_iff_mem_nhds] at hv
  have hcont : ∀ w : ℝ → ℝ × ℝ, Continuous w → w 0 = v →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ∈ degenerate.cone (ε, 0) := fun w hw hw0 ↦ by
    have hF : Continuous fun ε : ℝ ↦
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (((ε, 0) : ℝ × ℝ), w ε) :=
      (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp (by fun_prop)
    have h0 : (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm
        ((((0 : ℝ), (0 : ℝ)) : ℝ × ℝ), w 0) = ⟨((0 : ℝ), (0 : ℝ)), v⟩ := by
      rw [hw0]
      rfl
    rw [← h0] at hv
    filter_upwards [nhdsWithin_le_nhds ((hF.tendsto 0) hv)] with ε hε
    exact hε
  obtain ⟨ε, ⟨h₁, h₂⟩, hε⟩ := ((hcont (fun _ ↦ v) continuous_const rfl).and
    (hcont (fun ε ↦ v + (0, ε)) (continuous_const.add (continuous_const.prodMk continuous_id))
      (by simp)) |>.and self_mem_nhdsWithin).exists
  have hL : ((ε, 0) : ℝ × ℝ) ∈ halfLine := ⟨rfl, hε⟩
  rw [degenerate_cone_of_mem hL] at h₁ h₂
  have e₁ : v.2 = 0 := h₁.1
  have e₂ : v.2 + ε = 0 := by simpa using h₂.1
  have hε' : (0 : ℝ) < ε := hε
  linarith

/-- The origin is not in the chronological future of `(-1, 0)`: it has no timelike vector. -/
theorem zero_notMem_chronoFuture : ((0, 0) : ℝ × ℝ) ∉ degenerate.chronoFuture {(-1, 0)} := by
  rintro ⟨p, -, h⟩
  obtain ⟨v, hv⟩ := ChronoLT.nonempty_timelike_cone_right h
  exact notMem_timelike_cone_zero v hv

/-- The open cones of `degenerate` do not form an open subset of the tangent bundle: otherwise they
would be the timelike cones, and `(1, 0)` would be timelike at the origin. -/
theorem not_isOpen_interiorTotalSet : ¬ IsOpen degenerate.interiorTotalSet := fun h ↦ by
  have h0 : ((0, 0) : ℝ × ℝ) ∉ halfLine := fun h' ↦ lt_irrefl _ h'.2
  have hv : ((1, 0) : ℝ × ℝ) ∈
      (degenerate.timelike.cone (0, 0) : Set (TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)))) := by
    rw [degenerate.timelike_cone_eq_interior h, degenerate_cone_of_notMem h0]
    exact mem_interior_minkowskiCone (v := (1, 0)) (by norm_num)
  exact notMem_timelike_cone_zero _ hv

end Counterexample.ChronoOpen
