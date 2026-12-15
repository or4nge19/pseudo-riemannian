/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricDivergence
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HomSmooth
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Scalar reduction and metric contraction of the rough Laplacian

The rough Laplacian on a trivial real line is the metric trace of the scalar Hessian. For any
metric connection this equals the divergence of the gradient. For Levi-Civita it therefore
recovers the intrinsic Laplacian. On bilinear forms the metric trace itself is parallel, so
the rough Laplacian commutes with it. Taking the form to be Ricci yields the scalar curvature
identity.

## Main statements

* `CovariantDerivative.IsPseudoMetricCompatible.roughLaplacian_trivial` gives div grad.
* `CovariantDerivative.IsPseudoMetricCompatible.roughLaplacian_metricTrace` commutes the rough
  Laplacian through the inverse metric contraction.
* `PseudoRiemannian.laplacian_metricTrace` applies this result to a twice differentiable germ.
-/

open Bundle Filter PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {f : M → ℝ} {x : M}

namespace CovariantDerivative

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The trace formula for the trivial real bundle needs no compatibility. -/
theorem roughLaplacian_trivial_eq_metricTrace (f : M → ℝ) (x : M) :
    cov.roughLaplacian (trivial I M ℝ) f x =
      metricTrace (cov.hessian (trivial I M ℝ) f x) :=
  metricContraction_toLinearMap₁₂ _

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- On functions a metric connection suffices to identify the rough operator with div grad. -/
theorem IsPseudoMetricCompatible.roughLaplacian_trivial (hm : cov.IsPseudoMetricCompatible)
    (hf : CMDiffAt 2 f x) :
    cov.roughLaplacian (trivial I M ℝ) f x = cov.divergence (PseudoRiemannian.gradient I f) x := by
  rw [roughLaplacian_trivial_eq_metricTrace, hm.divergence_gradient_eq_trace_hessian hf,
    metricTrace_eq_trace_sharpL]

end CovariantDerivative

namespace CovariantDerivative

variable [T2Space M] [IsManifold I 2 M]

/-- Pulling a section through a parallel covector commutes with the rough Laplacian. -/
theorem roughLaplacian_linear_of_commute
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]
    (L : Π y, V y →ₗ[ℝ] ℝ) {s : Π y, V y}
    (hL : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      mvfderiv I (fun z ↦ L z (t z)) y u = L y (cov t y u))
    (hs : CMDiffAt 2 (T% s) x) (ht : CMDiffAt 2 (fun z ↦ L z (s z)) x) :
    D.roughLaplacian (trivial I M ℝ) (fun z ↦ L z (s z)) x = L x (D.roughLaplacian cov s x) :=
  D.roughLaplacian_map_of_commute cov (trivial I M ℝ) L hL
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono
      fun _ hy ↦ hy.mdifferentiableAt two_ne_zero)
    (cov.mdifferentiableAt_covariantDerivative hs)
    ((contMDiffAt_trivial (n := 1) ht).mdifferentiableAt one_ne_zero)

variable [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- An independent tangent connection can be used in the two Hessians. Only the connection
on the tensor indices must preserve the metric. -/
theorem IsPseudoMetricCompatible.roughLaplacian_metricTrace (hm : cov.IsPseudoMetricCompatible)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {h : Π y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x)
    (ht : CMDiffAt 2 (fun y ↦ metricTrace (h y)) x) :
    D.roughLaplacian (trivial I M ℝ) (fun y ↦ metricTrace (h y)) x =
      metricTrace (D.roughLaplacian (cov.homBundle (cov.homBundle (trivial I M ℝ))) h x) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hn : (1 + 1 : ℕ∞ω) ≤ ∞ := (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)).le
  have hdual := cov.contMDiffCovariantDerivative_homBundle (trivial I M ℝ) (n := 1) hn
  have := cov.contMDiffCovariantDerivative_homBundle (cov.homBundle (trivial I M ℝ)) (n := 1) hn
  let L (y : M) : (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := metricTrace
      map_add' := metricTrace_add
      map_smul' := metricTrace_smul }
  exact D.roughLaplacian_linear_of_commute (cov.homBundle (cov.homBundle (trivial I M ℝ)))
    L (.of_forall fun _ _ hA u ↦ hm.mvfderiv_metricTrace hA u) hh ht

end CovariantDerivative

namespace PseudoRiemannian

/-- The metric trace of a twice differentiable field is twice differentiable. -/
theorem contMDiffAt_metricTrace [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x) :
    CMDiffAt 2 (fun y ↦ metricTrace (h y)) x := by
  have (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := inferInstance
  have (y : M) : AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := inferInstance
  obtain ⟨s, hhs, hso, hxs⟩ :=
    eventually_nhds_iff.mp ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hh)
  exact (contMDiffOn_metricTrace (h := h) hso
    fun y hy ↦ (hhs y hy).contMDiffWithinAt).contMDiffAt (hso.mem_nhds hxs)

variable [IsManifold I 3 M] [T2Space M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

local notation "D" => pseudoLeviCivitaConnection I M

/-- Taking the metric trace of the tensor Laplacian gives the Laplacian of the trace. -/
theorem laplacian_metricTrace {h : Π y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x) :
    laplacian I (fun y ↦ metricTrace (h y)) x =
      metricTrace ((D).roughLaplacian ((D).homBundle ((D).homBundle (trivial I M ℝ))) h x) := by
  have ht := contMDiffAt_metricTrace hh
  rw [laplacian,
    ← (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).roughLaplacian_trivial ht]
  exact (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).roughLaplacian_metricTrace (D) hh ht

end PseudoRiemannian
