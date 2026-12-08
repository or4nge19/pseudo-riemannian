/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Noether.FromMathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Noether.FromMathlib.Geometry.Manifold.VectorBundle.VerticalLift

/-!
# The tangent map of a map into a fibre bundle

noether's `Noether/FromMathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean` computes the
tangent map of the projection (`Bundle.mfderiv_proj`: `T π = fst` in the preferred charts) and of
a section (`Bundle.mfderiv_section_eq`: `u ↦ (u, T(fibre readout) u)`); it is consumed. This file
adds the general case: the tangent map of any map `f : N → TotalSpace F E` is the tangent of its
projection paired with the derivative of its fibre readout in the preferred trivialization at
`(f x).proj`.

## Main results

* `Bundle.hasMFDerivAt_trivializationAt_snd` — the preferred fibre-coordinate readout has
  derivative `ContinuousLinearMap.snd` in the preferred chart.
* `Bundle.mfderiv_totalSpace` — `T f = (T (π ∘ f), T (fibre readout of f))`.

Both need only a continuous bundle over a charted base: they compute in the preferred chart at the
point. No smooth atlas or vector-space structure on the individual fibres is used.

## Port

The projection and section derivatives were extracted here from
`noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`,
`Noether/FromMathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean`; they are now consumed
from the noether dependency, under the same names. The two results above are additions.
-/

public noncomputable section

open Bundle Set

open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

/-- The derivative of the preferred fibre-coordinate readout is the second projection. -/
theorem Bundle.hasMFDerivAt_trivializationAt_snd (p : TotalSpace F E) :
    HasMFDerivAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F)
      (fun v ↦ (trivializationAt F E p.proj v).2) p (ContinuousLinearMap.snd 𝕜 EB F) := by
  let J := IB.prod 𝓘(𝕜, F)
  have hw : ∀ z ∈ (extChartAt J p).target,
      writtenInExtChartAt J 𝓘(𝕜, F) p
        (fun v ↦ (trivializationAt F E p.proj v).2) z = z.2 := by
    intro z hz
    have h := extChartAt_totalSpace_apply_snd (IB := IB) p ((extChartAt J p).symm z)
    rw [(extChartAt J p).right_inv hz] at h
    exact h.symm
  refine ⟨((trivializationAt F E p.proj).continuousAt
    ((trivializationAt F E p.proj).mem_source.mpr
      (mem_baseSet_trivializationAt F E p.proj))).snd, ?_⟩
  exact (hasFDerivAt_snd (𝕜 := 𝕜) (p := extChartAt J p p)).hasFDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin p) hw)
      (hw _ ((extChartAt J p).map_source (mem_extChartAt_source p)))

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The tangent of a map to a bundle consists of the tangent of its projection and the
derivative of its preferred fibre readout. No smooth bundle atlas is needed. -/
theorem Bundle.mfderiv_totalSpace {f : N → TotalSpace F E} {x : N}
    (hf : MDifferentiableAt IN (IB.prod 𝓘(𝕜, F)) f x) (u : TangentSpace IN x) :
    mfderiv IN (IB.prod 𝓘(𝕜, F)) f x u =
      (mfderiv IN IB (fun y ↦ (f y).proj) x u,
        mfderiv IN 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (f x).proj (f y)).2) x u) := by
  apply Prod.ext
  · have h := mfderiv_comp x (hasMFDerivAt_proj (IB := IB) (f x)).mdifferentiableAt hf
    rw [mfderiv_proj] at h
    exact (congrArg (fun L ↦ L u) h).symm
  · have h := mfderiv_comp x
      (hasMFDerivAt_trivializationAt_snd (IB := IB) (f x)).mdifferentiableAt hf
    rw [(hasMFDerivAt_trivializationAt_snd (IB := IB) (f x)).mfderiv] at h
    exact (congrArg (fun L ↦ L u) h).symm
