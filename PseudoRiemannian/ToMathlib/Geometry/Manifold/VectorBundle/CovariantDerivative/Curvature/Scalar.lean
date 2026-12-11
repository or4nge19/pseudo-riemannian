/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo

/-!
# Scalar curvature in arbitrary signature

Raising one Ricci index with the nondegenerate metric gives an endomorphism of the tangent
space. Its trace is scalar curvature, `scal = g^{ij} R_{ij}`: O'Neill's Definition 3.53, with the
same sign, since Ricci agrees with O'Neill's (`Curvature/Ricci.lean`). The pointwise contraction
requires no metric regularity or positivity; regularity is required when the connection is
constructed from the metric.

Constant curvature `K` (`HasConstantCurvatureAt K x`, `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)`)
contracts to `Ric = (n - 1) K g` and `scal = n (n - 1) K` in dimension `n`, for every connection
and every signature; the unit sphere has `K = 1`.

## Main definitions

* `CovariantDerivative.scalarCurvature`: `scal = tr (g⁻¹ Ric)`.

## Main statements

* `CovariantDerivative.scalarCurvature_eq_mul_finrank`: `Ric = c g` gives `scal = c n`.
* `CovariantDerivative.HasConstantCurvatureAt.ricci_eq`,
  `HasConstantCurvatureAt.scalarCurvature_eq`: **constant curvature `K` has `Ric = (n - 1) K g`
  and `scal = n (n - 1) K`**.
* `CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero`: flat connections.
* `CovariantDerivative.scalarCurvature_congr`: scalar curvature depends on the connection only
  through its curvature.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Definition 3.53, Corollary 3.43).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

@[expose] public section

/-- **Scalar curvature** is the metric trace of Ricci, using the actual inverse metric. -/
noncomputable def scalarCurvature (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L cov.ricci x).toLinearMap

end

/-- The Einstein coefficient determines scalar curvature in every signature. -/
theorem scalarCurvature_eq_mul_finrank {x : M} {c : ℝ}
    (hRic : cov.ricci x = c • PseudoInnerProductSpace.innerSL) :
    cov.scalarCurvature x = c * Module.finrank ℝ E := by
  have heq : ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L cov.ricci x).toLinearMap =
      c • LinearMap.id := by
    ext v
    change PseudoInnerProductSpace.sharpL (TangentSpace I x) (cov.ricci x v) = c • v
    rw [hRic]
    change PseudoInnerProductSpace.sharpL (TangentSpace I x)
      (c • PseudoInnerProductSpace.innerSL v) = c • v
    rw [map_smul]
    exact congrArg (c • ·) (PseudoInnerProductSpace.sharpL_innerSL v)
  rw [scalarCurvature, heq, map_smul, LinearMap.trace_id]
  rfl

variable {cov}

/-- **Constant curvature `K` contracts to `Ric = (n - 1) K g`**, for every connection and every
signature. -/
theorem HasConstantCurvatureAt.ricci_eq {x : M} {K : ℝ} (h : cov.HasConstantCurvatureAt K x) :
    cov.ricci x = (K * ((Module.finrank ℝ E : ℝ) - 1)) • PseudoInnerProductSpace.innerSL := by
  ext u v
  have heq : (show TangentSpace I x →ₗ[ℝ] TangentSpace I x from
      { toFun := fun w ↦ cov.curvatureTensor x w u v
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp }) =
      (K * inner ℝ u v) • LinearMap.id -
        K • (PseudoInnerProductSpace.innerSL v).toLinearMap.smulRight u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      PseudoInnerProductSpace.innerSL_apply, h w u v, PseudoInnerProductSpace.inner_comm w v,
      smul_sub, smul_smul]
  calc
    _ = LinearMap.trace ℝ (TangentSpace I x)
        ((K * inner ℝ u v) • LinearMap.id -
          K • (PseudoInnerProductSpace.innerSL v).toLinearMap.smulRight u) := by
      simpa only [ricci_apply] using!
        congrArg (LinearMap.trace ℝ (TangentSpace I x)) heq
    _ = _ := by
      rw [map_sub, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
      simp only [smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
      simp only [PseudoInnerProductSpace.innerSL_apply, PseudoInnerProductSpace.inner_comm v u]
      rw [PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      ring

/-- **Constant curvature `K` has scalar curvature `n (n - 1) K`** in dimension `n`; the unit
`n`-sphere has `scal = n (n - 1)`. -/
theorem HasConstantCurvatureAt.scalarCurvature_eq {x : M} {K : ℝ}
    (h : cov.HasConstantCurvatureAt K x) :
    cov.scalarCurvature x = K * Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) := by
  rw [cov.scalarCurvature_eq_mul_finrank h.ricci_eq]
  ring

variable (cov) in
/-- The constant-curvature tensor contracts to `(dim M - 1) K g` in every signature. -/
@[deprecated HasConstantCurvatureAt.ricci_eq (since := "2026-10-14")]
theorem ricci_eq_smul_of_constant_curvature {x : M} {K : ℝ}
    (hR : ∀ u v w, cov.curvatureTensor x u v w =
      K • (inner ℝ v w • u - inner ℝ u w • v)) :
    cov.ricci x = (K * ((Module.finrank ℝ E : ℝ) - 1)) •
      PseudoInnerProductSpace.innerSL :=
  HasConstantCurvatureAt.ricci_eq hR

variable (cov) in
/-- The curvature convention gives scalar curvature `K n (n - 1)` in dimension `n`. -/
@[deprecated HasConstantCurvatureAt.scalarCurvature_eq (since := "2026-10-14")]
theorem scalarCurvature_eq_of_constant_curvature {x : M} {K : ℝ}
    (hR : ∀ u v w, cov.curvatureTensor x u v w =
      K • (inner ℝ v w • u - inner ℝ u w • v)) :
    cov.scalarCurvature x = K * Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) :=
  HasConstantCurvatureAt.scalarCurvature_eq hR

variable (cov)

/-- Flat curvature has zero scalar curvature, including indefinite metrics. -/
theorem scalarCurvature_eq_zero_of_curvatureTensor_eq_zero {x : M}
    (hR : cov.curvatureTensor x = 0) : cov.scalarCurvature x = 0 := by
  simp [scalarCurvature, cov.ricci_eq_zero_of_curvatureTensor_eq_zero hR]

variable {cov} in
/-- Scalar curvature depends on the connection only through its curvature tensor. -/
theorem scalarCurvature_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor) :
    cov.scalarCurvature = cov'.scalarCurvature := by
  funext x
  rw [scalarCurvature, scalarCurvature, ricci_congr hR]

end CovariantDerivative
