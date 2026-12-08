/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullCongruence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian.Function

/-!
# Optical functions

Symmetry of the scalar Hessian makes a gradient congruence twist-free. Differentiating
the eikonal equation then gives the affinely parametrized geodesic equation. These are
pointwise tensor identities and use the metric in its native signature.
-/

public section

open Bundle PseudoRiemannian PseudoInnerProductSpace Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {f : M → ℝ} {x : M}

/-- **Vanishing twist of a gradient**. The sign of the metric does not enter. -/
theorem cov_gradient_symmetric (hm : cov.IsMetricCompatible) (ht : cov.torsion x = 0)
    (hf : CMDiffAt 2 f x) (v w : TangentSpace I x) :
    inner ℝ (cov (gradient I f) x v) w = inner ℝ (cov (gradient I f) x w) v := by
  rw [← hm.hessian_eq_inner_cov_gradient hf, ← hm.hessian_eq_inner_cov_gradient hf]
  have h := cov.hessian_trivial_sub_hessian_trivial hf v w
  simpa [ht, sub_eq_zero] using h

/-- **Null gradients are affinely geodesic**. Only the eikonal germ at the point is used. -/
theorem cov_gradient_self_eq_zero_of_eikonal (hm : cov.IsMetricCompatible) (ht : cov.torsion x = 0)
    (hf : CMDiffAt 2 f x)
    (hnull : ∀ᶠ y in 𝓝 x, inner ℝ (gradient I f y) (gradient I f y) = 0) :
    cov (gradient I f) x (gradient I f x) = 0 := by
  refine eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  rw [hm.cov_gradient_symmetric ht hf, inner_comm]
  exact hm.inner_cov_eq_zero_of_null hf.mdifferentiableAt_gradient hnull w

end CovariantDerivative.IsMetricCompatible
