/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import comparator.Challenge.ToMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Omega
public import comparator.Challenge.ToMathlib.Geometry.Manifold.DifferentialForm
public import comparator.Challenge.ToMathlib.Geometry.Manifold.DifferentialForm.Density
public import comparator.Challenge.ToMathlib.Geometry.Manifold.DifferentialForm.ExtDeriv
public import comparator.Challenge.ToMathlib.Geometry.Manifold.DifferentialForm.Polyhedral
public import comparator.Challenge.ToMathlib.Geometry.Manifold.DifferentialForm.Pullback
public import comparator.Challenge.ToMathlib.Geometry.Manifold.DifferentialForm.Stokes
public import comparator.Challenge.ToMathlib.Geometry.Manifold.IsManifold.Basic
public import comparator.Challenge.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import comparator.Challenge.ToMathlib.LinearAlgebra.Orientation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Sign
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.StokesHausdorff`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section PolyhedralStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
open Classical

/-- **The Stokes formula for a locally polyhedral set** (Bourbaki, *Variétés* 11.3.4), for a
twisted `k`-form, with `A` polyhedral off an `H^k`-null set `Z` and `T2Space` asked only of an open
`U ⊇ A ∩ K`. -/
theorem DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback
    {A K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hbi : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) :=
  sorry

end PolyhedralStokes
end
end
end

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section PolyhedralStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
open Classical

/-- **The Stokes formula for an ordinary form** (Bourbaki, *Variétés* 11.2.3 (ii) and 11.3.4):
`∫_A dσ = ∫_{∂A} σ`, the boundary oriented outward-first. Bourbaki asks `M` Hausdorff and
oriented; here both are asked only of an open `U ⊇ A ∩ K`. It is the twisted formula for
`η = ± σ` according to `o`. -/
theorem DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback
    {A K Z : Set M} (hK : IsClosed K)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {o : M → Orientation ℝ E (Fin (k + 1))} (ho : Manifold.IsOrientationOn I o U)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        (o₀ y).frameSign w = (o (f y)).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.extDeriv I σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) :=
  sorry

end PolyhedralStokes
end
end
end

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section PolyhedralStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
open Classical

/-- **The Stokes formula on a manifold without boundary**: `∫_M dσ = 0` for a compactly supported
`C¹` form `σ`. Bourbaki asks `M` Hausdorff and oriented; here both are asked only of an open
`U ⊇ K`, and Hausdorffness cannot be dropped (`DifferentialForm.HausdorffWitness.not_t2Space_univ`
in `tests/Counterexamples`). Off `U` the form
vanishes and so does `dσ` almost everywhere; on `U` this is the case `A = U` of the Stokes
formula, `K` being closed in `U` (`IsCompact.inter_closure_eq`). -/
theorem DifferentialForm.densityIntegral_extDeriv_eq_zero [BoundarylessManifold I M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} {K : Set M} (hK : IsCompact K)
    (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Set M} (hU : IsOpen U) (hUD : K ⊆ U) [T2Space U]
    {o : M → Orientation ℝ E (Fin (k + 1))} (ho : Manifold.IsOrientationOn I o U) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o
      (DifferentialForm.extDeriv I σ)) = 0 :=
  sorry

end PolyhedralStokes
end
end
end

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section PolyhedralStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
open Classical

/-- **The Stokes formula on a region cut by constraints** `g i ≤ 0`, finitely many and transverse
off an `H^k`-null set `Z`, in a manifold whose model range is cut near the region by finitely many
constraints `h j ≤ 0`, all `C¹` where active. `f` parametrizes the stratum where exactly one
constraint is active, up to an `H^k`-null set. -/
theorem DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_linearIndependent
    {ι : Type*} [Finite ι] {g : ι → M → ℝ} {κ : Type*} [Finite κ] {h : κ → E → ℝ}
    {K Z : Set M} (hK : IsClosed K) {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hσK : ∀ x ∉ K, σ x = 0) (hc : IsCompact ({x | ∀ i, g i x ≤ 0} ∩ K))
    (hgc : ∀ i, ∀ x ∈ K, ContinuousAt (g i) x)
    (hg : ∀ i, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, g i x = 0 → ContMDiffAt I 𝓘(ℝ) 1 (g i) x)
    (hI : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K,
      ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContinuousAt (h j) (extChartAt I x x))
    (hh : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, h j (extChartAt I x x) = 0 →
      ContDiffAt ℝ 1 (h j) (extChartAt I x x))
    (htr : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, x ∉ Z → LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Set M} (hU : IsOpen U) (hUD : {x | ∀ i, g i x ≤ 0} ∩ K ⊆ U) [T2Space U]
    {o : M → Orientation ℝ E (Fin (k + 1))} (ho : Manifold.IsOrientationOn I o U)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∉ Z ∧ (∀ i, g i (f y) ≤ 0) ∧ Nat.card {i // g i (f y) = 0} +
      Nat.card {j // h j (extChartAt I (f y) (f y)) = 0} = 1)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      (({x | (∀ i, g i x ≤ 0) ∧ Nat.card {i // g i x = 0} +
        Nat.card {j // h j (extChartAt I x x) = 0} = 1} ∩ K) \ range f ∩
          (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ i, g i (f y) = 0 → @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ) (g i) (f y) u)) →
        (∀ j, h j (extChartAt I (f y) (f y)) = 0 →
          0 < fderiv ℝ (h j) (extChartAt I (f y) (f y)) u) →
        (o₀ y).frameSign w = (o (f y)).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o
        (fun x ↦ if ∀ i, g i x ≤ 0 then DifferentialForm.extDeriv I σ x else 0)) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) :=
  sorry

end PolyhedralStokes
end
end
end

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section PolyhedralStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
open Classical

/-- **The Stokes formula on a pièce** `{g ≤ 0}` (Bourbaki, *Variétés* 11.2.3), for `g` continuous
on `K`, `C¹` on `{g = 0} ∩ K` with nonzero differential there off an `H^k`-null set `Z`, and
`{g ≤ 0} ∩ K` compact and away from `∂M`. Bourbaki asks `dg ≠ 0` on all of `{g = 0}`. -/
theorem DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_sublevel
    {g : M → ℝ} {K Z : Set M} (hK : IsClosed K)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hc : IsCompact ({x | g x ≤ 0} ∩ K)) (hgc : ∀ x ∈ K, ContinuousAt g x)
    (hg : ∀ x ∈ {x | g x = 0} ∩ K, ContMDiffAt I 𝓘(ℝ) 1 g x)
    (hb : {x | g x ≤ 0} ∩ K ∩ I.boundary M = ∅)
    (hreg : ∀ x ∈ {x | g x = 0} ∩ K, x ∉ Z → mfderiv I 𝓘(ℝ) g x ≠ 0)
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ {x | g x ≤ 0} ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Set M} (hU : IsOpen U) (hUD : {x | g x ≤ 0} ∩ K ⊆ U) [T2Space U]
    {o : M → Orientation ℝ E (Fin (k + 1))} (ho : Manifold.IsOrientationOn I o U)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → g (f y) = 0 ∧ f y ∉ Z)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      (({x | g x = 0} ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ) g (f y) u) →
        (o₀ y).frameSign w = (o (f y)).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o
        (fun x ↦ if g x ≤ 0 then DifferentialForm.extDeriv I σ x else 0)) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) :=
  sorry

end PolyhedralStokes
end
end
end
