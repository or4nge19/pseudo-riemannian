/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import Mathlib.LinearAlgebra.Trace

/-!
# Ricci curvature of an affine connection

Ricci is the trace of `w ↦ R(w, u)v`. It contracts the first input of the curvature tensor
with its output. This construction does not require a metric or a torsion-free connection.

**Sign conventions.** With the library's `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, the negative of
O'Neill's `R_{XY}` (see `Curvature/Basic.lean`), `Ric(u, v) = tr (w ↦ R(w, u)v)` equals O'Neill's
`tr (w ↦ R^{O'Neill}_{u w} v)` (Definition 3.51, Lemma 3.52): Ricci curvature has the same sign in
both conventions (O'Neill, Remark 3.55), and the unit `n`-sphere has `Ric = (n - 1) g`. For the
Levi-Civita connection Ricci is symmetric (`IsMetricCompatible.ricci_symm`).

## Main definitions

* `CovariantDerivative.ricci`: `Ric(u, v) = tr (w ↦ R(w, u)v)`.

## Main statements

* `CovariantDerivative.ricci_apply`: the defining trace.
* `CovariantDerivative.ricci_eq_zero_of_curvatureTensor_eq_zero`: flat connections are Ricci flat.
* `CovariantDerivative.ricci_congr`: Ricci depends on the connection only through its curvature.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Definition 3.51).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

@[expose] public section

/-- **Ricci curvature**, the trace in the first and output slots of the curvature tensor:
`Ric(u, v) = tr (w ↦ R(w, u)v)`, O'Neill's Definition 3.51 with his sign. -/
noncomputable def ricci (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let R₂ := ContinuousLinearMap.coeLM ℝ ∘ₗ (cov.curvatureTensor x).toLinearMap
  let R₃ := R₂.compr₂ (ContinuousLinearMap.coeLM ℝ)
  let perm := LinearMap.lflip.toLinearMap ∘ₗ R₃.flip
  let ric := perm.compr₂ (LinearMap.trace ℝ (TangentSpace I x))
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ric).toContinuousLinearMap

end

/-- Ricci traces the endomorphism `w ↦ R(w, u)v`, fixing the curvature sign convention. -/
theorem ricci_apply (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = LinearMap.trace ℝ (TangentSpace I x)
      { toFun := fun w ↦ cov.curvatureTensor x w u v
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp } := rfl

/-- Flat curvature has zero Ricci contraction. -/
theorem ricci_eq_zero_of_curvatureTensor_eq_zero {x : M} (hR : cov.curvatureTensor x = 0) :
    cov.ricci x = 0 := by
  ext u v
  rw [ricci_apply]
  have hzero : (show TangentSpace I x →ₗ[ℝ] TangentSpace I x from
      { toFun := fun w ↦ cov.curvatureTensor x w u v
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp }) = 0 := by
    ext w
    simp [hR]
  simpa using! congrArg (LinearMap.trace ℝ (TangentSpace I x)) hzero

variable {cov} in
/-- Ricci curvature depends on the connection only through its curvature tensor. -/
theorem ricci_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor) :
    cov.ricci = cov'.ricci := by
  funext x
  ext u v
  rw [ricci_apply, ricci_apply]
  exact congrArg (LinearMap.trace ℝ (TangentSpace I x))
    (LinearMap.ext fun w ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, hR])

end CovariantDerivative
