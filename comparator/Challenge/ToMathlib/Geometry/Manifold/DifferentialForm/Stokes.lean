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
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convolution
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
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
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
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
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
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Sign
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

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Stokes`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section L4a
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
attribute [local instance] ChartedSpace.ofDiscreteTopology
open Classical

/-- **Stokes for a locally polyhedral set in a model space** (Bourbaki, *Variétés* 11.3.4): if `P`
is near the compact `K` a finite union of finite intersections of closed half-spaces and the
`k`-form `σ` is `C¹` within `P` and vanishes off `K`, the integral of `dσ` over `P` is the integral
of `σ` pulled back along any parametrization `f` of the regular boundary of `P` near `K` (`C¹`,
injective, covering it up to an `H^k`-null set), oriented outward-first. -/
theorem DifferentialForm.densityIntegral_extDeriv_polyhedron_eq {P K : Set E} (hK : IsCompact K)
    (hP : ∀ x ∈ K, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j})
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ P ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) P x)
    (o : Orientation ℝ E (Fin (k + 1))) {f : M₀ → E}
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hcov : Measure.hausdorffMeasure (k : ℝ)
      ((Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f y + t • v ∉ P) →
        (o₀ y).frameSign w = o.frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ)) :=
  sorry

end L4a
end
end
end

section
@[expose] public section
open Bundle Set Filter Metric Module Function MeasureTheory
open scoped Manifold ContDiff Topology NNReal
noncomputable section
section L7
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
variable [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)]
variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  [Fact (finrank ℝ E₀ = k)]
attribute [local instance] ChartedSpace.ofDiscreteTopology
open Classical

/-- **Stokes for the `C¹` image of a polyhedron** (Bourbaki, *Variétés* 11.3.4; L7, the class-`1`
brick): `h`, `C¹` on `P` (near each of its points a finite union of finite intersections of closed
half-spaces) with an invertible derivative within `P` at each point, injective on `P`, with
`invFunOn h P` continuous within `h '' P` at the points of `h '' P ∩ K`, maps `P` into a closed
convex `R` within which `σ` is `C¹` at the points of `h '' P ∩ K`, and `h '' P ∩ K` is compact;
then the integral of `dσ` over `h '' P` is the integral of `σ` pulled back along any
parametrization `f` of `h '' ∂P` near `K` (`C¹`, injective, covering it up to an `H^k`-null set),
oriented outward-first. Forced: `hhe` (refute 6: the fold `P = Iio 0 ∪ Ici 1`, `h t = t` or
`t - 1`, carries the edge `1 ∈ ∂P` to the interior point `0` of `h '' P = ℝ`, where no vector is
outward and both orientations pass `hout`; the strip glued to a line `P = (0,1) × ℝ ∪ {2} × ℝ`,
`h (2, b) = (1, b)`, forces it at `K`; global `hhe` is stronger than forced, the fold outside `K`),
`hPK` (the open `P = (-1, 0)`), `IsLindelof (f ⁻¹' K)` (L4a's compiled falsifier at `h = id`,
`DifferentialForm.PolyhedronWitness.densityIntegral_extDeriv_image_polyhedron_ne`). The
route's, not shown forced: `R` closed and convex (the smooth approximations of `h` stay in the
closed convex hull of its values), the invertible derivative (outward vectors transport). Route:
the region side is the interior integral of `h^* dσ` signed by `det dh`
(`DifferentialForm.densityIntegral_ite_image_extDeriv_eq_setIntegral_interior`); the weak
polyhedral Stokes of `PolyhedronApprox.lean` for the pair `h^* σ`, `h^* dσ`, with approximants
pulled back along smooth approximations of `h` on convex cells
(`exists_tendsto_pullback_of_convex`); the sheets of `P` read through `h` are B0-equivalent to `f`
(`DifferentialForm.sum_sheets_image_eq_densityIntegral_pullback`). -/
theorem DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq
    {P R K : Set E} (hK : IsCompact K) (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
      (c : Fin a → Fin b → ℝ), P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j})
    (hR : Convex ℝ R) (hRc : IsClosed R) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hhd : ∀ y ∈ P, ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt h (L : E →L[ℝ] E) P y)
    (hhi : InjOn h P)
    (hhe : ∀ y ∈ h '' P ∩ K, ContinuousWithinAt (Function.invFunOn h P) (h '' P) y)
    (hhR : MapsTo h P R) (hPK : IsCompact (h '' P ∩ K))
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ h '' P ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) R x)
    (o : Orientation ℝ E (Fin (k + 1))) {f : M₀ → E}
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hcov : Measure.hausdorffMeasure (k : ℝ)
      ((h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f y + t • v ∉ h '' P) →
        (o₀ y).frameSign w = o.frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ h '' P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ)) :=
  sorry

end L7
end
end
end
