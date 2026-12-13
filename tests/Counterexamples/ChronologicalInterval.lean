/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A compact chronological manifold with boundary

The differential of the interval coordinate chooses opposite signs in the two endpoint
charts. Its positive half-lines are proper cones and the coordinate is a global time function.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure
open scoped Manifold ContDiff Topology

noncomputable section

namespace Counterexample.ChronologicalInterval

local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "M" => Icc (0 : ℝ) 1
local notation "𝓗" => 𝓡∂ 1

/-- The interval coordinate. -/
def time : M → ℝ := Subtype.val

/-- In either chart the coordinate is affine, with slope one or minus one. -/
theorem chart (p : M) :
    ∃ (f : V → ℝ) (L : StrongDual ℝ V), time = f ∘ extChartAt 𝓗 p ∧
      ContDiff ℝ 1 f ∧ (∀ x, HasFDerivAt f L x) ∧ Function.Injective L ∧ ∃ v, 0 < L v := by
  let e : StrongDual ℝ V := EuclideanSpace.proj 0
  have hinj : Function.Injective e := by
    intro u v h
    ext i
    fin_cases i
    exact h
  rcases lt_or_ge p.val 1 with hp | hp
  · refine ⟨e, e, ?_, e.contDiff, fun _ ↦ e.hasFDerivAt, hinj, !₂[1], zero_lt_one⟩
    funext y
    rw [Function.comp_apply, extChartAt, Icc_chartedSpaceChartAt_of_le_top hp]
    exact (sub_zero y.val).symm
  · refine ⟨fun x ↦ 1 - e x, -e, ?_, contDiff_const.sub e.contDiff, ?_, ?_, !₂[-1], ?_⟩
    · funext y
      rw [Function.comp_apply, extChartAt, Icc_chartedSpaceChartAt_of_top_le hp]
      exact (sub_sub_cancel (1 : ℝ) y.val).symm
    · intro x
      simpa using! (hasFDerivAt_const (1 : ℝ) x).sub e.hasFDerivAt
    · intro x y he
      exact hinj (neg_injective he)
    · exact neg_pos.mpr (neg_lt_zero.mpr zero_lt_one)

/-- The coordinate is smooth up to both endpoints. -/
theorem contMDiff_time : ContMDiff 𝓗 𝓘(ℝ) 1 time := by
  intro p
  obtain ⟨f, _, he, hf, _⟩ := chart p
  rw [he]
  exact hf.contMDiff.contMDiffAt.comp p contMDiffAt_extChartAt

/-- The coordinate differential has zero kernel and takes positive values everywhere. -/
theorem differential (p : M) : Function.Injective (mvfderiv 𝓗 time p) ∧
    ∃ v, 0 < mvfderiv 𝓗 time p v := by
  obtain ⟨f, L, he, hf, hd, hi, hv⟩ := chart p
  have h : mvfderiv 𝓗 time p = L := by
    rw [he, mvfderiv_comp p (hf.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
      (contMDiffAt_extChartAt.mdifferentiableAt one_ne_zero), mfderiv_extChartAt_self,
      mvfderiv_eq_fderiv, (hd _).fderiv]
    rfl
  rw [h]
  exact ⟨hi, hv⟩

/-- The cone of strictly increasing time. -/
def future : ConeStructure 𝓗 M where
  cone p := {
    carrier := {v | 0 < mvfderiv 𝓗 time p v}
    smul_mem' := fun a ha v hv ↦ by
      simpa only [mem_ofPred_eq, map_smul, smul_eq_mul] using mul_pos ha
        (hv : 0 < mvfderiv 𝓗 time p v)
    add_mem' := fun u hu v hv ↦ by
      simp only [mem_ofPred_eq, map_add] at *
      exact add_pos hu hv }
  blunt p h := by
    have hh : 0 < mvfderiv 𝓗 time p 0 := h
    exact hh.ne' (map_zero (mvfderiv 𝓗 time p))

/-- The cones are open in the tangent bundle and closed upon adjoining the zero section. -/
theorem isProper : future.IsProper := by
  have hc : Continuous (fun v : TangentBundle 𝓗 M ↦ mvfderiv 𝓗 time v.1 v.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous).comp
      (contMDiff_time.continuous_tangentMap le_rfl)
  have ho : IsOpen future.totalSet := isOpen_lt (continuous_const (y := (0 : ℝ))) hc
  refine future.isProper_iff.mpr ⟨?_, fun p ↦ ?_⟩
  · have he : future.totalSet ∪ {v : TangentBundle 𝓗 M | v.2 = 0} =
        {v | 0 ≤ mvfderiv 𝓗 time v.1 v.2} := by
      ext v
      have hz := map_eq_zero_iff (mvfderiv 𝓗 time v.1) (differential v.1).1 (x := v.2)
      suffices 0 < mvfderiv 𝓗 time v.1 v.2 ∨ v.2 = 0 ↔
          0 ≤ mvfderiv 𝓗 time v.1 v.2 from this
      rw [← hz]
      exact (le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)).symm
    unfold IsClosedConeBundle
    rw [he]
    exact isClosed_le continuous_const hc
  · obtain ⟨v, hv⟩ := (differential p).2
    refine ⟨v, ?_⟩
    apply future.mem_timelike_cone.mpr
    rw [ho.interior_eq]
    exact hv

/-- Boundarylessness in `not_isChronological_of_boundaryless` cannot be dropped even
for proper cones on a compact nonempty interval. -/
theorem isChronological : future.IsChronological := by
  intro p h
  exact lt_irrefl (time p) (h.causalPrec.lt_of_mvfderiv_pos contMDiff_time
    (ContinuousLinearMap.id ℝ ℝ) (fun _ _ hv ↦ hv))

/-- The nonempty compact interval fails precisely the boundaryless hypothesis. -/
theorem not_boundaryless : ¬ BoundarylessManifold 𝓗 M := by
  intro h
  exact future.not_isChronological_of_boundaryless isProper.2 isChronological

end Counterexample.ChronologicalInterval
