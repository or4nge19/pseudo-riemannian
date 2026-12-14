/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Basic
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Invertibility needs both chart domains

On two disjoint copies of the line, read the identity on the tangent space at a point on
one copy using a chart from the other copy on just one side. Each such readout is zero.
-/

open Bundle ContinuousLinearMap
open scoped Manifold

namespace Counterexample.BundleCoordinates

local notation "V" => (TangentSpace 𝓘(ℝ) : ℝ ⊕ ℝ → Type _)
local notation "a" => (Sum.inl (0 : ℝ) : ℝ ⊕ ℝ)
local notation "b" => (Sum.inr (0 : ℝ) : ℝ ⊕ ℝ)

/-- Either leg outside its chart destroys invertibility even for the identity. -/
theorem identity_off_chart :
    let f := ContinuousLinearMap.id ℝ (V b)
    f.IsInvertible ∧ b ∈ (trivializationAt ℝ V b).baseSet ∧
      (inCoordinates ℝ V ℝ V b b b b f).IsInvertible ∧
      ¬ (inCoordinates ℝ V ℝ V a b b b f).IsInvertible ∧
      ¬ (inCoordinates ℝ V ℝ V b b a b f).IsInvertible := by
  intro f
  have h : b ∉ (trivializationAt ℝ V a).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ChartedSpace.sum_chartAt_inl,
      OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro ⟨_, _, he⟩
    cases he
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := ℝ) (E := V) b
  have hf : f.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  refine ⟨hf, hb, (isInvertible_inCoordinates_iff hb hb).2 hf, ?_, ?_⟩
  · rw [inCoordinates_eq_zero_of_notMem f (fun hf ↦ h hf.1), isInvertible_zero_iff]
    exact fun hh ↦ zero_ne_one (hh.1.elim 0 1)
  · rw [inCoordinates_eq_zero_of_notMem f (fun hf ↦ h hf.2), isInvertible_zero_iff]
    exact fun hh ↦ zero_ne_one (hh.1.elim 0 1)

open Lean in
run_cmd do
  for n in [``inCoordinates_eq_zero_of_notMem, ``isInvertible_inCoordinates_iff,
      ``inCoordinates_inverse, ``inverse_inCoordinates, ``identity_off_chart] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.BundleCoordinates
