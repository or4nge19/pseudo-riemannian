/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Laplacian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian

/-!
# The metric trace of the native Hessian

For a metric-compatible connection, differentiating the gradient raises one index of the native
scalar Hessian. Pairing lowers that index again, and divergence contracts the resulting tangent
endomorphism. Thus the Laplacian is the metric trace of the actual covariant Hessian.
These identities require no torsion assumption and hold in every signature.
-/

public section

open Bundle NormedSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  (hcov : cov.IsMetricCompatible) {f : M → ℝ} {x : M}

include hcov

/-- Metric compatibility raises one index of the covariant Hessian when differentiating
the gradient. -/
theorem cov_gradient (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov (gradient I f) x = (PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
      (cov.hessian (trivial I M ℝ) f x) :=
  hcov.cov_sharpL ((contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero)

/-- Pairing the covariant derivative of the gradient recovers the scalar Hessian. -/
theorem hessian_eq_inner_cov_gradient (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    cov.hessian (trivial I M ℝ) f x u v = inner ℝ (cov (gradient I f) x u) v := by
  simp only [hcov.cov_gradient hf, ContinuousLinearMap.comp_apply,
    PseudoInnerProductSpace.inner_sharpL_left]

/-- **The Laplacian is the metric trace of the Hessian** (O'Neill, after Definition 3.50:
`Δf = C₁₂(H^f)`), the inverse-metric trace of the native covariant Hessian. -/
theorem laplacian_eq_trace_hessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.laplacian f x = LinearMap.trace ℝ (TangentSpace I x)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
        (cov.hessian (trivial I M ℝ) f x)).toLinearMap := by
  rw [laplacian_apply, hcov.cov_gradient hf]

@[deprecated (since := "2026-10-15")] alias waveOperator_eq_trace_hessian :=
  laplacian_eq_trace_hessian

end CovariantDerivative.IsMetricCompatible
