/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.AlgebraicCurvature
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricContraction
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Symmetries
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# The Weyl decomposition of the curvature of a metric connection

At each point the curvature tensor of a connection on `TM`, read as the `(1, 3)`-tensor
`u v w ↦ R(u, v)w` of linear maps, has the connection's Ricci curvature as its Ricci form, and for
a pseudo-Riemannian metric its scalar curvature as its scalar curvature against `metricForm`. For
a torsion-free metric connection it is an algebraic curvature tensor, so the algebra of
`LinearMap.BilinForm.weyl` applies: away from dimension two its Weyl part is Ricci-flat, and in
dimension three the Ricci curvature determines the curvature tensor,
`⟪R(u, v)w, z⟫ = P(v, w)⟪u, z⟫ + P(u, z)⟪v, w⟫ - P(v, z)⟪u, w⟫ - P(u, w)⟪v, z⟫` with
`P = Ric - (scal / 4) g`. The Levi-Civita connection `pseudoLeviCivitaConnection` of a metric, and
every other Levi-Civita connection, is a torsion-free metric connection.

## Main statements

* `CovariantDerivative.toLinearMap₁₂_ricci`: the Ricci curvature is the Ricci form of the
  curvature tensor, for every connection.
* `CovariantDerivative.scalarCurvature_eq`: the scalar curvature is the scalar curvature of the
  curvature tensor against the metric.
* `CovariantDerivative.IsPseudoMetricCompatible.isAlgebraicCurvature_curvatureTensor`: the
  curvature of a torsion-free metric connection is an algebraic curvature tensor.
* `CovariantDerivative.IsPseudoMetricCompatible.ricci_weyl_curvatureTensor`: its Weyl part is
  Ricci-flat in every dimension but two.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_curvatureTensor_eq_of_finrank_eq_three`: in
  dimension three the Ricci curvature determines the curvature tensor.

## Implementation notes

The `(1, 3)`-tensor is `(cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)`,
the curvature tensor with its continuous maps forgotten; no second curvature encoding is
introduced. Every signature is allowed, and the connection need only be `C¹` with a `C²` metric
on a `C³` manifold with corners. This beats the Riemannian, smooth statements of the dimension-three
reconstruction by holding for every torsion-free metric connection in every signature at that
regularity.

## References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), Chapter 1, §G.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.36, Definition 3.51 and Lemma 3.52.
-/

public section

open Bundle Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace CovariantDerivative

section Ricci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The Ricci curvature is the Ricci form `LinearMap.ricci` of the curvature tensor, for every
connection. -/
theorem toLinearMap₁₂_ricci (x : M) :
    (cov.ricci x).toLinearMap₁₂ =
      LinearMap.ricci
        ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) :=
  rfl

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The scalar curvature is the scalar curvature of the curvature tensor against the metric. -/
theorem scalarCurvature_eq (x : M) :
    cov.scalarCurvature x = metricForm.scalarCurvature toBilinForm_nondegenerate
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) := by
  rw [LinearMap.BilinForm.scalarCurvature_apply, ← toLinearMap₁₂_ricci,
    ← metricContraction_eq_contraction, metricContraction_toLinearMap₁₂]
  rfl

end Ricci

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

namespace IsPseudoMetricCompatible

variable (hcov : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0)
include hcov ht

/-- The curvature of a torsion-free metric connection is an algebraic curvature tensor for the
metric (O'Neill, Proposition 3.36). -/
theorem isAlgebraicCurvature_curvatureTensor (x : M) :
    metricForm.IsAlgebraicCurvature
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) where
  apply_self u := by
    ext w
    simp [cov.curvatureTensor_self]
  pair_swap u v w z := by
    exact hcov.inner_curvatureTensor_pair_swap ht x u v w z
  bianchi u v w := by
    simpa using cov.curvatureTensor_firstBianchi ht x u v w

/-- **The Weyl part of the curvature is Ricci-flat** for a torsion-free metric connection, in
every signature and every dimension other than two. -/
theorem ricci_weyl_curvatureTensor (hn : finrank ℝ E ≠ 2) (x : M) :
    LinearMap.ricci (metricForm.weyl toBilinForm_nondegenerate
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))) = 0 := by
  have hT := hcov.isAlgebraicCurvature_curvatureTensor ht x
  rcases le_or_gt (finrank ℝ E) 1 with h1 | h1
  · rw [hT.eq_zero_of_finrank_le_one h1, map_zero, map_zero]
  · refine LinearMap.BilinForm.ricci_weyl _ toBilinForm_isSymm ?_ ?_ _
    · exact sub_ne_zero.mpr (by exact_mod_cast hn)
    · have h1' : (1 : ℝ) < finrank ℝ E := by exact_mod_cast h1
      exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1'.ne')

/-- **In dimension three the Ricci curvature determines the curvature tensor**: for a
torsion-free metric connection in every signature,
`⟪R(u, v)w, z⟫ = P(v, w)⟪u, z⟫ + P(u, z)⟪v, w⟫ - P(v, z)⟪u, w⟫ - P(u, w)⟪v, z⟫` with
`P = Ric - (scal / 4) g`, its Schouten form; the Weyl part vanishes. -/
theorem inner_curvatureTensor_eq_of_finrank_eq_three (hn : finrank ℝ E = 3) (x : M)
    (u v w z : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x u v w) z =
      (cov.ricci x v w - cov.scalarCurvature x / 4 * pseudoInner ℝ v w) * pseudoInner ℝ u z +
        (cov.ricci x u z - cov.scalarCurvature x / 4 * pseudoInner ℝ u z) * pseudoInner ℝ v w -
        (cov.ricci x v z - cov.scalarCurvature x / 4 * pseudoInner ℝ v z) * pseudoInner ℝ u w -
        (cov.ricci x u w - cov.scalarCurvature x / 4 * pseudoInner ℝ u w) * pseudoInner ℝ v z := by
  have hT := (hcov.isAlgebraicCurvature_curvatureTensor ht
    x).eq_kulkarniNomizu_schouten_of_finrank_eq_three
    (toBilinForm_nondegenerate (E := TangentSpace I x)) (toBilinForm_isSymm (E := TangentSpace I x))
    two_ne_zero hn
  have hfin : (finrank ℝ (TangentSpace I x) : ℝ) = 3 := by exact_mod_cast hn
  have hR (a b c : TangentSpace I x) : ((cov.curvatureTensor x).toLinearMap₁₂.compr₂
      (ContinuousLinearMap.coeLM ℝ)) a b c = cov.curvatureTensor x a b c := rfl
  have hr (a b : TangentSpace I x) : (cov.ricci x).toLinearMap₁₂ a b = cov.ricci x a b := rfl
  have h := congrArg (fun T ↦ metricForm (V := TangentSpace I x) (T u v w) z) hT
  simp only [LinearMap.BilinForm.apply_kulkarniNomizu_apply, LinearMap.BilinForm.schouten_apply,
    ← scalarCurvature_eq, ← toLinearMap₁₂_ricci, hfin, hR, hr, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, metricForm_apply] at h
  rw [h]
  ring

end IsPseudoMetricCompatible

end Metric

end CovariantDerivative
