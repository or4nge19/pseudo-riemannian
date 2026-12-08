/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Lift

/-!
# Regularity of horizontal lifts

Horizontal lifting preserves the regularity of a tangent vector varying over the total space.
The local theorem uses the native local connection form; the real global theorem derives its
regularity from the connection's native regularity class by bump locality. The latter applies
at finite degrees and smoothness, not analytic regularity.

The vertical evaluation and frame-family proof adapt
`noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`,
`Noether/FromMathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Lift.lean`.
They allow arbitrary vectors along the projection instead of only pullbacks of base fields.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω}

local notation "TV" => TangentSpace (I.prod 𝓘(𝕜, F)) (M := TotalSpace F V)

namespace CovariantDerivative

/-- Evaluation of a regular connection form on the point and a vector along the projection
produces a regular vertical vector field. -/
theorem contMDiffAt_verticalAt_apply (v₀ : TotalSpace F V)
    {Γ : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hΓ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x (Γ x)) v₀.proj)
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v
        (verticalAt (IB := I) v (Γ v.proj v.2 (U v)))) v₀ :=
  (Bundle.contMDiffAt_verticalAt_iff_trivializationAt v₀).mpr (contMDiffAt_totalSpace.mp
    ((hΓ.comp v₀ (contMDiffAt_proj V)).clm_bundle_apply contMDiffAt_id |>.clm_bundle_apply
      hU)).2

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  (cov : CovariantDerivative I F V)

/-- **Horizontal lifting preserves regularity** when the actual local connection form is
regular at the base point. -/
theorem contMDiffAt_horizontalLift_of_localConnectionForm (v₀ : TotalSpace F V)
    (hΓ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x
        (localConnectionForm I (trivializationAt F V v₀.proj) cov.isCovariantDerivativeOn x))
      v₀.proj)
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v (cov.horizontalLift v (U v))) v₀ := by
  refine ((Bundle.contMDiffAt_mfderiv_symmL_trivializationAt v₀ hU).sub_section
    (contMDiffAt_verticalAt_apply v₀ hΓ hU)).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
    ((trivializationAt F V v₀.proj).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V v₀.proj))] with v hv
  exact congrArg (TotalSpace.mk' (E × F) (E := TV) v) (eq_sub_of_add_eq
    (cov.horizontalLift_add_verticalAt_difference _ hv (U v)))

/-- Local connection regularity supplies regular horizontal lifts on the total space. -/
theorem contMDiffAt_horizontalLift [ContMDiffVectorBundle (n + 1) F V I]
    (v₀ : TotalSpace F V)
    [ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V v₀.proj).baseSet]
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v (cov.horizontalLift v (U v))) v₀ :=
  cov.contMDiffAt_horizontalLift_of_localConnectionForm v₀
    (contMDiffAt_localConnectionForm I _ cov.isCovariantDerivativeOn
      (mem_baseSet_trivializationAt F V v₀.proj)) hU

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [ContMDiffVectorBundle (n + 1) F V I]

/-- A globally regular real connection has regular horizontal lifts. The restriction to finite
or smooth degrees is used only to localize connection regularity by a smooth bump function. -/
theorem CovariantDerivative.contMDiff_horizontalLift
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    (hn : n + 1 ≤ ∞) {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v))) :
    ContMDiff (I.prod 𝓘(ℝ, F)) ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TangentSpace (I.prod 𝓘(ℝ, F))) v
        (cov.horizontalLift v (U v))) := fun v₀ ↦
  cov.contMDiffAt_horizontalLift_of_localConnectionForm v₀
    (cov.contMDiffAt_localConnectionForm_of_contMDiff _ hn
      (mem_baseSet_trivializationAt F V v₀.proj)) (hU v₀)

end Real
