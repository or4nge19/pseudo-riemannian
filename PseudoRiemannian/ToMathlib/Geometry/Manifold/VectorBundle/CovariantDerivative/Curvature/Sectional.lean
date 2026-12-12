/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# Sectional curvature and constant curvature

For a connection on the tangent bundle of a manifold whose tangent spaces carry nondegenerate
metrics of any signature, the sectional curvature of two tangent vectors is
`K(v, w) = ⟪R(v, w)w, v⟫ / Q(v, w)`, with `Q(v, w) = ⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²`. The denominator is
nonzero exactly when `v, w` span a nondegenerate plane (O'Neill, Lemma 2.19); on a degenerate
pair `K(v, w)` takes the junk value `0`. For a metric connection it depends only on the plane.

The curvature at `x` has constant curvature `K` when `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)`. The
coefficient of `CovariantDerivative.HasConstantCurvatureAt` may depend on the point, as for the
2-dimensional metrics `-dt² + a(t)² dx²`; `CovariantDerivative.HasConstantCurvature` asks one `K`
everywhere. The predicate is the curvature formula, not a condition on planes, so for every
connection it gives sectional curvature `K` on every nondegenerate plane and contracts to Ricci
and scalar curvature (`CovariantDerivative.HasConstantCurvatureAt.ricci_eq`,
`CovariantDerivative.HasConstantCurvatureAt.scalarCurvature_eq`). For a torsion-free metric
connection the converse holds
(`CovariantDerivative.IsPseudoMetricCompatible.hasConstantCurvatureAt_iff_sectionalCurvature_eq`).

## Main definitions

* `CovariantDerivative.sectionalCurvature x v w`: `⟪R(v, w)w, v⟫ / (⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²)`.
* `CovariantDerivative.HasConstantCurvatureAt K x`: `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at `x`.
* `CovariantDerivative.HasConstantCurvature K`: the same at every point.

## Main statements

* `CovariantDerivative.HasConstantCurvatureAt.curvatureTensor_apply`: the curvature formula.
* `CovariantDerivative.HasConstantCurvatureAt.sectionalCurvature_eq`: constant curvature `K` has
  sectional curvature `K` on every nondegenerate plane.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_curvatureTensor_smul_add_smul`,
  `CovariantDerivative.IsPseudoMetricCompatible.sectionalCurvature_smul_add_smul`: sectional
  curvature depends only on the plane (O'Neill, Lemma 3.39).

## Conventions

With `R = -R^{O'Neill}` (see `CovariantDerivative.curvature`),
`⟪R(v, w)w, v⟫ = ⟪R^{O'Neill}_{vw} v, w⟫`: this is O'Neill's sectional curvature (Lemma 3.39),
with his sign, and the formula above is his Corollary 3.43 with the sign of `R` changed.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Lemma 3.39, Corollary 3.43).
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

/-- The *sectional curvature* `⟪R(v, w)w, v⟫ / (⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²)` of two tangent vectors
(O'Neill, Lemma 3.39). It depends only on the plane spanned by `v, w` for a metric connection;
on a degenerate pair it takes the junk value `0`. -/
noncomputable def sectionalCurvature (x : M) (v w : TangentSpace I x) : ℝ :=
  inner ℝ (cov.curvatureTensor x v w w) v / (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)

/-- The curvature at `x` has *constant curvature `K`*: `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` for
all tangent vectors at `x`, the curvature of constant sectional curvature `K` (O'Neill,
Corollary 3.43, with `R = -R^{O'Neill}`). -/
def HasConstantCurvatureAt (K : ℝ) (x : M) : Prop :=
  ∀ u v w : TangentSpace I x,
    cov.curvatureTensor x u v w = K • (inner ℝ v w • u - inner ℝ u w • v)

/-- *Constant curvature `K`*: `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at every point. -/
def HasConstantCurvature (K : ℝ) : Prop :=
  ∀ x, cov.HasConstantCurvatureAt K x

end

variable {cov} {K : ℝ} {x : M}

theorem hasConstantCurvatureAt_iff :
    cov.HasConstantCurvatureAt K x ↔ ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (inner ℝ v w • u - inner ℝ u w • v) :=
  Iff.rfl

theorem hasConstantCurvature_iff :
    cov.HasConstantCurvature K ↔ ∀ x, cov.HasConstantCurvatureAt K x :=
  Iff.rfl

theorem HasConstantCurvatureAt.curvatureTensor_apply (h : cov.HasConstantCurvatureAt K x)
    (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = K • (inner ℝ v w • u - inner ℝ u w • v) :=
  h u v w

theorem HasConstantCurvature.hasConstantCurvatureAt (h : cov.HasConstantCurvature K) (x : M) :
    cov.HasConstantCurvatureAt K x :=
  h x

/-- The numerator of the sectional curvature of constant curvature `K` is `K Q(v, w)`. -/
theorem HasConstantCurvatureAt.inner_curvatureTensor_apply_self
    (h : cov.HasConstantCurvatureAt K x) (v w : TangentSpace I x) :
    inner ℝ (cov.curvatureTensor x v w w) v =
      K * (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2) := by
  rw [h v w w]
  simp only [PseudoInnerProductSpace.inner_sub_left,
    PseudoInnerProductSpace.real_inner_smul_left]
  rw [PseudoInnerProductSpace.inner_comm w v]
  ring

/-- Constant curvature `K` gives sectional curvature `K` on every nondegenerate plane, for any
connection. -/
theorem HasConstantCurvatureAt.sectionalCurvature_eq (h : cov.HasConstantCurvatureAt K x)
    {v w : TangentSpace I x} (hvw : inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2 ≠ 0) :
    cov.sectionalCurvature x v w = K := by
  rw [sectionalCurvature, h.inner_curvatureTensor_apply_self, mul_div_cancel_right₀ K hvw]

section Metric

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- The sectional numerator scales by the square of the determinant under a change of basis of
the plane: `⟪R(a v + b w, c v + d w)(c v + d w), a v + b w⟫ = (a d - b c)² ⟪R(v, w)w, v⟫`. Only
alternation and the skew-adjointness of a metric connection's curvature are used. -/
theorem IsPseudoMetricCompatible.inner_curvatureTensor_smul_add_smul
    (hcov : cov.IsPseudoMetricCompatible)
    (x : M) (a b c d : ℝ) (v w : TangentSpace I x) :
    inner ℝ (cov.curvatureTensor x (a • v + b • w) (c • v + d • w) (c • v + d • w))
        (a • v + b • w) =
      (a * d - b * c) ^ 2 * inner ℝ (cov.curvatureTensor x v w w) v := by
  have hwv : cov.curvatureTensor x w v = -cov.curvatureTensor x v w :=
    cov.curvatureTensor_swap x w v
  have hR : cov.curvatureTensor x (a • v + b • w) (c • v + d • w) =
      (a * d - b * c) • cov.curvatureTensor x v w := by
    simp only [map_add, map_smul, add_apply, smul_apply, cov.curvatureTensor_self, hwv,
      smul_zero, zero_add, add_zero, smul_neg]
    module
  have s1 : inner ℝ (cov.curvatureTensor x v w v) v = 0 := by
    have h := hcov.inner_curvatureTensor x v w v v
    rw [PseudoInnerProductSpace.inner_comm v (cov.curvatureTensor x v w v)] at h
    linarith
  have s2 : inner ℝ (cov.curvatureTensor x v w w) w = 0 := by
    have h := hcov.inner_curvatureTensor x v w w w
    rw [PseudoInnerProductSpace.inner_comm w (cov.curvatureTensor x v w w)] at h
    linarith
  have s3 : inner ℝ (cov.curvatureTensor x v w v) w =
      -inner ℝ (cov.curvatureTensor x v w w) v := by
    rw [hcov.inner_curvatureTensor x v w v w, PseudoInnerProductSpace.inner_comm v]
  rw [hR]
  simp only [smul_apply, map_add, map_smul, PseudoInnerProductSpace.inner_add_left,
    PseudoInnerProductSpace.inner_add_right, PseudoInnerProductSpace.inner_smul_right,
    PseudoInnerProductSpace.real_inner_smul_left, s1, s2, s3]
  ring

/-- Sectional curvature depends only on the plane (O'Neill, Lemma 3.39): replacing `v, w` by
`a v + b w, c v + d w` with `a d - b c ≠ 0` does not change it, for a metric connection in every
signature. Numerator and `Q` both scale by `(a d - b c)²`, so this holds on degenerate planes as
well, where both sides are the junk value `0`. -/
theorem IsPseudoMetricCompatible.sectionalCurvature_smul_add_smul
    (hcov : cov.IsPseudoMetricCompatible)
    (x : M) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) (v w : TangentSpace I x) :
    cov.sectionalCurvature x (a • v + b • w) (c • v + d • w) = cov.sectionalCurvature x v w := by
  have hQ : inner ℝ (a • v + b • w) (a • v + b • w) * inner ℝ (c • v + d • w) (c • v + d • w) -
        inner ℝ (a • v + b • w) (c • v + d • w) ^ 2 =
      (a * d - b * c) ^ 2 * (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2) := by
    simp only [PseudoInnerProductSpace.inner_add_left, PseudoInnerProductSpace.inner_add_right,
      PseudoInnerProductSpace.inner_smul_right, PseudoInnerProductSpace.real_inner_smul_left]
    rw [PseudoInnerProductSpace.inner_comm w v]
    ring
  rw [sectionalCurvature, sectionalCurvature, hcov.inner_curvatureTensor_smul_add_smul, hQ,
    mul_div_mul_left _ _ (pow_ne_zero 2 hdet)]

end Metric

end CovariantDerivative
