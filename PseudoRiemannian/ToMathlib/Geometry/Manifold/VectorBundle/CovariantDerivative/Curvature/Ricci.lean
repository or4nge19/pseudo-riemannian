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

Ricci curvature `Ric(u, v) = tr (w ↦ R(w, u)v)` contracts the first input of the curvature tensor
with its output. It needs neither a metric nor a torsion-free connection. For a torsion-free
metric connection it is symmetric (`CovariantDerivative.IsPseudoMetricCompatible.ricci_symm`).

## Main definitions

* `CovariantDerivative.ricci`: `Ric(u, v) = tr (w ↦ R(w, u)v)`.

## Main statements

* `CovariantDerivative.ricci_apply`: the defining trace.
* `CovariantDerivative.ricci_eq_zero_of_curvatureTensor_eq_zero`: flat connections are Ricci flat.
* `CovariantDerivative.ricci_congr`: Ricci depends on the connection only through its curvature.

## Conventions

With `R = -R^{O'Neill}` (see `CovariantDerivative.curvature`), `tr (w ↦ R(w, u)v)` is O'Neill's
`tr (w ↦ R^{O'Neill}_{u w} v)`: Ricci curvature is O'Neill's, with his sign (Definition 3.51,
Lemma 3.52, Remark 3.55).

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

/-- The *Ricci curvature* `Ric(u, v) = tr (w ↦ R(w, u)v)`, the trace in the first and output
slots of the curvature tensor: O'Neill's Definition 3.51, with his sign. -/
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
