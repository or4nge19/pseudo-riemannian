/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Trace
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Musical
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.ProdDiff
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Curvature and Einstein's equation of a connection: definitions

For a connection `∇` on a vector bundle `V`, the commutator `R(X, Y)σ` of
`CovariantDerivative.curvature` is tensorial, and this file defines the curvature tensor through
which it factors. On the tangent bundle of a manifold whose tangent spaces carry a pseudo-inner
product, it defines the Ricci and scalar curvatures, constant curvature, the Einstein tensor and
Einstein's equation of the connection. The theory is in the files that import it.

## Main definitions

* `CovariantDerivative.curvatureTensor`: the continuous trilinear map through which `R(X, Y)σ`
  factors at a point.
* `CovariantDerivative.ricci`: `Ric(u, v) = tr (w ↦ R(w, u)v)`.
* `CovariantDerivative.HasConstantCurvatureAt`, `CovariantDerivative.HasConstantCurvature`:
  `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at a point, and at every point.
* `CovariantDerivative.scalarCurvature`: the metric trace of the Ricci curvature.
* `CovariantDerivative.einsteinTensor`: `G = Ric - (scal / 2) g`.
* `CovariantDerivative.SatisfiesEinstein`, `CovariantDerivative.IsEinsteinVacuum`: the equation
  `G + Λ g = κ T` of a connection, and its vacuum case.

## Conventions

`R(X, Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`, the negative of O'Neill's `R_{XY}`; the Ricci and
scalar curvatures agree with his.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3 and Chapter 12.
-/

@[expose] public section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

/-- The *curvature tensor* at `x`, the continuous trilinear map through which the commutator
`R(X, Y)σ` factors at `x`. -/
noncomputable def curvatureTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x := by
  refine TensorialAt.mkHom₃OfContMDiff (I := I) (F := E) (F' := E) (F'' := F)
    (n := 1) (m := 1) (k := 2) (fun X Y σ ↦ cov.curvature X Y σ x) ?_ ?_ ?_ ?_ ?_ ?_
  · intro Y σ hY hσ f X hf hX
    exact cov.curvature_smul_left
      (hf.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)) hσ
  · intro Y σ hY hσ X X' hX hX'
    exact cov.curvature_add_left
      (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ f Y hf hY
    exact cov.curvature_smul_right
      (hf.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ Y Y' hY hY'
    exact cov.curvature_add_right
      (hY.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp)) hσ
  · intro X Y hX hY f σ hf hσ
    exact cov.curvature_smul_section hf hσ
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  · intro X Y hX hY σ σ' hσ hσ'
    exact cov.curvature_add_section hσ hσ'
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))

end Tensor

section Ricci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The *Ricci curvature* `Ric(u, v) = tr (w ↦ R(w, u)v)`, the trace in the first and output
slots of the curvature tensor: O'Neill's Definition 3.51, with his sign. -/
noncomputable def ricci (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let R₂ := ContinuousLinearMap.coeLM ℝ ∘ₗ (cov.curvatureTensor x).toLinearMap
  let R₃ := R₂.compr₂ (ContinuousLinearMap.coeLM ℝ)
  let perm := LinearMap.lflip.toLinearMap ∘ₗ R₃.flip
  let ric := perm.compr₂ (LinearMap.trace ℝ (TangentSpace I x))
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ric).toContinuousLinearMap

end Ricci

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The curvature at `x` has *constant curvature `K`*: `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` for
all tangent vectors at `x`, the curvature of constant sectional curvature `K` (O'Neill,
Corollary 3.43, with `R = -R^{O'Neill}`). -/
def HasConstantCurvatureAt (K : ℝ) (x : M) : Prop :=
  ∀ u v w : TangentSpace I x,
    cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v)

/-- *Constant curvature `K`*: `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at every point. -/
def HasConstantCurvature (K : ℝ) : Prop :=
  ∀ x, cov.HasConstantCurvatureAt K x

/-- The *scalar curvature*, the metric trace of Ricci curvature through the inverse metric. -/
noncomputable def scalarCurvature (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L cov.ricci x).toLinearMap

/-- The _Einstein tensor_ `G = Ric - (scal / 2) g` (O'Neill, Definition 12.1), a field of
bilinear forms of the same type as `ricci`. -/
noncomputable def einsteinTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.ricci x - ((cov.scalarCurvature x / 2) • PseudoInnerProductSpace.pseudoInnerSL :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- The equation `G^∇ + Λ g = κ T` of a connection `∇`, for a field `T` of bilinear forms
(the stress-energy tensor), a cosmological constant `Λ` and a coupling `κ` (`κ = 8πG` in physical
units). For a Levi-Civita connection it is _Einstein's equation_ (O'Neill 12.3, with `Λ`), the
metric-level `PseudoRiemannian.SatisfiesEinstein`
(`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`). For other connections it is an equation on
the connection, which a flat connection satisfies with `Λ = 0` and `T = 0` whatever the metric
(`isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`). -/
def SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, cov.einsteinTensor x +
    (Λ • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      κ • T x

/-- The _vacuum equation_ `G^∇ + Λ g = 0` of a connection, with cosmological constant `Λ`: the
connection's equation without matter. For the metric this is the case of a Levi-Civita connection
(`IsPseudoLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). It is an abbreviation, so
every theorem about `SatisfiesEinstein` applies to it. The coupling multiplies the zero source and
plays no role (`isEinsteinVacuum_iff_satisfiesEinstein_zero`); the abbreviation fixes `κ = 1`.
Outside dimension two the vacuum equation is the Einstein condition `Ric = (2Λ / (n - 2)) g`
(`isEinsteinVacuum_iff_isEinstein`); in dimension two it forces `Λ = 0` and says nothing about
the metric. -/
abbrev IsEinsteinVacuum (Λ : ℝ) : Prop :=
  cov.SatisfiesEinstein Λ 1 0

end Metric

end CovariantDerivative
