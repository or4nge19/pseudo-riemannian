/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

-- The Mathlib modules the library files of the definitions below import, sorted, then those the
-- statements need. Lean tries instances of equal priority in the order their modules load; with
-- this list each copy finds the instance its original found, which the shorter list of the
-- statements' modules alone does not achieve.
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Basic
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
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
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
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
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
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Sign
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Stokes, orientations, the index of a metric, and smooth flows

This is the Challenge file (the statement file a reader should audit) of the pseudo-Riemannian
library <https://github.com/or4nge19/pseudo-riemannian>. It imports only Mathlib. The definitions
below are verbatim copies of the library's, each with the `variable`s, `open`s and sections it is
declared in, so they are the exact definitions the proofs use; the file each comes from is named
above it. `Solution.lean` proves the five theorems at the end of this file.

The references are N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de
résultats* (cited by section) and B. O'Neill, *Semi-Riemannian Geometry With Applications to
Relativity* (1983).

## The five theorems

* `stokes_polyhedron` (Bourbaki 11.3.4, on the model): Stokes's formula with boundary for a
  polyhedron. Let `E` be a real vector space of dimension `k + 1` with an orientation `o`, and let
  `P ⊆ E` agree, near each point of a compact `K` off a compact set `Z` that is null for the
  `k`-dimensional Hausdorff measure and for Lebesgue measure, with the interior of `P`, with its
  exterior, or with one of finitely many half-spaces `ℓ j ≤ c j`. The face of the half-space `j` is
  parametrized by `w ↦ p j + L j w` on a `k`-dimensional space `E₁`, with `nv j` a vector on which
  `ℓ j` is `1`. For a `k`-form `σ` that is `C¹` on `P` and vanishes off `K`, the integral of `dσ`
  over the interior of `P` equals the sum over the faces of the integral of `σ` on the face,
  where `P` agrees near the point with that half-space, each face read in the frame that `nv j`
  completes to an `o`-frame. `σ` is `C¹` only on `P`, and `P` need be neither smooth nor bounded.
* `stokes_no_boundary`: `∫ dη = 0` for a differentiable `k`-form `η` on a finite-dimensional real
  space with a Haar measure, when `η` and its directional derivatives are integrable. Compact
  support is not assumed.
* `orientable_iff_volume_form` (Bourbaki 10.2.4): a Hausdorff, `σ`-compact `C^∞` manifold with
  corners is orientable exactly when it carries a nowhere-vanishing `C^∞` top-degree form.
* `index_locally_constant`: the index (the number of negative directions) of a pseudo-Riemannian
  metric of class `C^n` on a manifold of class `C¹` is locally constant. O'Neill assumes a constant
  index as part of the definition of a metric (3.1); here it follows from continuity and
  nondegeneracy, for any `n`, `0` included.
* `smooth_local_flow`: a vector field of class `C^n`, `1 ≤ n ≤ ∞`, near `x₀` on a boundaryless
  manifold modelled on a Banach space has a local flow `F : ℝ × M → M` of class `C^n` jointly in
  time and initial point near `(0, x₀)`. Mathlib has the local integral curves, not their smooth
  dependence.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The definitions

* `Orientation.frameSign o v`: the sign `1`, `-1` or `0` of the frame `v` against the linear
  orientation `o`.
* `DifferentialForm I F k n`: the `C^n` sections of the bundle of continuous alternating `k`-linear
  maps from the tangent spaces of `M` to `F`, Mathlib's `ContMDiffSection` (Bourbaki 8.3.1).
* `Manifold.IsOrientationOn I o U`: a pointwise linear orientation `o` of the tangent spaces whose
  sign against every chart frame is continuous on the chart over `U` (Bourbaki 10.2.3).
  `Manifold.chartDensity`, a density read in a chart, is copied before it because Lean abstracts
  the proof obligations of both definitions into the same two auxiliary lemmas.
* `PseudoInnerProductSpace 𝕜 E`: a topological module over `ℝ` or `ℂ` with a continuous
  conjugate-symmetric sesquilinear form that is nondegenerate; positivity is not assumed.
* `PseudoInnerProductSpace.index E`: the negative index of inertia of the form, Mathlib's
  `QuadraticMap.sigNeg` of `v ↦ ⟪v, v⟫` (`ContinuousLinearMap.toQuadraticForm`,
  `PseudoInnerProductSpace.toQuadraticForm`).
* `IsContMDiffPseudoRiemannianBundle I n F E`: the fibrewise forms are the values of a `C^n`
  section of the bundle of bilinear forms.
* `PseudoRiemannian.index I x`: the index of the metric on the tangent space at `x`.
* `instIsManifoldThreeOfFour`: a `C⁴` manifold is `C³`. It is copied with its proof, because the
  statement of `orientable_iff_volume_form` meets it in an instance search.

Everything else is Mathlib's: `extDeriv`, `ContinuousAlternatingMap`, `Measure.addHaar`,
`Measure.hausdorffMeasure`, `ContMDiffSection`, `IsMIntegralCurveOn`.

## What is not here yet

Stokes's formula on a manifold with corners, the Levi-Civita connection and the Einstein
equation are proved in the library but not stated here. Their definitions come from several library
files, and two obstacles keep a single-file copy from being the library's constants, which is what
the judge checks:

* Lean names the proof obligations a definition abstracts after it, and reuses one abstracted proof
  for every later obligation of the same statement *in the same file*. Copied into one file,
  `DifferentialForm.extDeriv` and `Manifold.IsChartPartition` would cite
  `DifferentialForm.chartRepr`'s proof of `IsTopologicalAddGroup F` where the library cites their
  own, and so would the curvature, Ricci and Einstein tensors.
* Metric compatibility (`CovariantDerivative.IsMetricCompatible`) is built on module-private
  definitions, whose names carry their module.

They are added once the library keeps the definitions they need in one module, as the
statements here are.
-/

/-! ## Orientations and volume forms -/

-- From `PseudoRiemannian/ToMathlib/Geometry/Manifold/IsManifold/Basic.lean`.
section
public section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C⁴` manifold is `C³`. -/
instance instIsManifoldThreeOfFour [IsManifold I 4 M] : IsManifold I 3 M :=
  IsManifold.of_le (n := 4) (by norm_cast)

end
end

-- From `PseudoRiemannian/ToMathlib/LinearAlgebra/Orientation.lean`.
section
@[expose] public section
open Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The sign of a frame against a linear orientation: `1`, `-1`, or `0` on a degenerate frame. -/
noncomputable def Orientation.frameSign (o : Orientation ℝ E (Fin n)) (v : Fin n → E) : ℝ :=
  (SignType.sign (Module.Ray.someVector o v) : ℝ)

end
end

-- From `PseudoRiemannian/ToMathlib/Geometry/Manifold/DifferentialForm.lean`.
section
@[expose] public section
open Bundle
open scoped Manifold ContDiff
open ContinuousAlternatingMap
noncomputable section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A `C^n` differential `k`-form on `M` with values in `F` is a `C^n` section of the bundle of
continuous alternating maps `TangentSpace I x [⋀^Fin k]→L[𝕜] F`. -/
abbrev DifferentialForm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (k : ℕ) (n : ℕ∞ω) :
    Type _ :=
  ContMDiffSection I (E [⋀^Fin k]→L[𝕜] F) n
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] (Trivial M F x))

end
end
end

-- From `PseudoRiemannian/ToMathlib/Geometry/Manifold/DifferentialForm/Density.lean`.
section
@[expose] public section
open Set MeasureTheory Module Function
open scoped Manifold
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- A density read in the chart at `x₀`: at `y`, its value on the chart frame of the model basis
`Module.finBasisOfFinrankEq`, whose Haar measure it is integrated against. -/
def Manifold.chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x₀ : M) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

end
end
end

-- From `PseudoRiemannian/ToMathlib/Geometry/Manifold/DifferentialForm/Density.lean`.
section
@[expose] public section
open Set MeasureTheory Module Function
open scoped Manifold
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
section Twisted
open Bundle Filter Metric
open scoped Topology ContDiff

/-- An *orientation on `U`* (Bourbaki, *Variétés* 10.2.3): a pointwise linear orientation whose
sign against every chart frame is continuous on the chart over `U`. `U = univ` is an orientation
of `M`. -/
def Manifold.IsOrientationOn [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (o : M → Orientation ℝ E (Fin n)) (U : Set M) : Prop :=
  ∀ x₀ : M, ContinuousOn (fun x ↦ (o x).frameSign (⇑(tangentCoordChange I x₀ x x) ∘
    ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))) ((chartAt H x₀).source ∩ U)

end Twisted
end
end
end

/-! ## The index of a pseudo-Riemannian metric -/

-- From `PseudoRiemannian/ToMathlib/Analysis/Normed/Operator/QuadraticForm.lean`.
section
@[expose] public section
open Filter Module Metric Set QuadraticMap
open scoped Topology
namespace ContinuousLinearMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The quadratic form `v ↦ b v v` of a continuous bilinear map. No symmetry is required: the
companion is `(v, w) ↦ b v w + b w v`. -/
noncomputable def toQuadraticForm (b : E →L[ℝ] E →L[ℝ] ℝ) : QuadraticForm ℝ E :=
  b.toBilinForm.toQuadraticMap

end ContinuousLinearMap
end
end

-- From `PseudoRiemannian/ToMathlib/Analysis/InnerProductSpace/Pseudo.lean`.
section
@[expose] public section
open Module QuadraticMap RCLike ComplexConjugate

/-- A topological module over `ℝ` or `ℂ` with a continuous nondegenerate Hermitian form.
Positivity is not assumed, so the topology of `E` is independent data.

Here `Pseudo` means *indefinite*, as in "pseudo-Riemannian", not the usual Mathlib sense of
dropping a separation axiom: nondegeneracy is retained. -/
class PseudoInnerProductSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] extends Inner 𝕜 E where
  /-- The pairing as a continuous sesquilinear map, conjugate-linear in the first slot like
  Mathlib's `innerSL`. It sends a vector to its metric covector `♭ v`. -/
  innerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜
  /-- The `Inner` structure is the one carried by `innerSL`. Both are stored, so that an
  `InnerProductSpace` supplies its own `Inner` instance and Mathlib's `inner_*` lemmas apply
  verbatim in the positive definite case. -/
  inner_eq_innerSL : ∀ v w : E, inner v w = innerSL v w
  /-- The pairing is conjugate-symmetric. Over `ℝ` this is plain symmetry. -/
  innerSL_conj_symm : ∀ v w : E, conj (innerSL v w) = innerSL w v
  /-- The pairing is nondegenerate: a vector pairing to zero with everything is itself zero. -/
  innerSL_nondegenerate : ∀ v : E, (∀ w : E, innerSL v w = 0) → v = 0

end
end

-- From `PseudoRiemannian/ToMathlib/Analysis/InnerProductSpace/Pseudo.lean`.
section
@[expose] public section
open Module QuadraticMap RCLike ComplexConjugate
namespace PseudoInnerProductSpace
section RealTheory
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
section Forms
variable [PseudoInnerProductSpace ℝ E]
variable (E)

/-- The quadratic form `v ↦ inner ℝ v v`. Its `sigNeg` is the index. -/
noncomputable def toQuadraticForm : QuadraticForm ℝ E := (innerSL (𝕜 := ℝ) (E := E)).toQuadraticForm

end Forms
end RealTheory
end PseudoInnerProductSpace
end
end

-- From `PseudoRiemannian/ToMathlib/Analysis/InnerProductSpace/Pseudo.lean`.
section
@[expose] public section
open Module QuadraticMap RCLike ComplexConjugate
namespace PseudoInnerProductSpace
section RealTheory
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-- The _index_, or negative inertia: the largest dimension of a subspace on which the form is
negative definite; `0` when `E` is infinite-dimensional. A positive definite form has index `0`
(`index_eq_zero_of_posDef`).

With `coindex` and `coindex_add_index_eq_finrank`, a statement can be phrased in either signature
convention: a Lorentzian form has index `1` in the `(-, +, …, +)` convention and coindex `1` in
the `(+, -, …, -)` one. -/
noncomputable def index : ℕ := sigNeg (toQuadraticForm E)

end RealTheory
end PseudoInnerProductSpace
end
end

-- From `PseudoRiemannian/ToMathlib/Geometry/Manifold/VectorBundle/PseudoRiemannian.lean`.
section
@[expose] public section
open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Bundle Topology ContDiff
section Class
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
variable (IB n F E)

/-- The fibrewise pseudo-inner product depends `C^n`-smoothly on the base point.

As for the Riemannian metrics it generalizes, this is phrased as the existence of a smooth family
agreeing
with the fibrewise structure, keeping the class `Prop`-valued. -/
class IsContMDiffPseudoRiemannianBundle : Prop where
  exists_contMDiff : ∃ g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ,
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b))
    ∧ ∀ (x : B) (v w : E x), inner ℝ v w = g x v w

end Class
end
end

-- From `PseudoRiemannian/ToMathlib/Geometry/Manifold/PseudoRiemannian/Basic.lean`.
section
@[expose] public section
open Bundle Module
open scoped Manifold Bundle Topology ContDiff
namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
variable (I)

/-- The index of the metric at `x`: the number of negative directions. Index `0` is Riemannian,
index `1` Lorentzian in the "mostly plus" convention. -/
noncomputable def index (x : M) : ℕ := PseudoInnerProductSpace.index (TangentSpace I x)

end PseudoRiemannian
end
end

/-! ## The theorems -/

public section Statements

open Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

/-- **Stokes's formula on a polyhedron** (Bourbaki, *Variétés* 11.3.4, on the model): let
`dim E = k + 1`, oriented by `o`, and let `P` agree near each point of the compact `K`, off a
compact set `Z` null for `H^k` and for Lebesgue measure, with its interior, its exterior, or one of
the half-spaces `ℓ j ≤ c j`, whose face is parametrized by `w ↦ p j + L j w` and leaves it along
`nv j`. For a `k`-form `σ`, `C¹` on `P` and vanishing off `K`, the integral of `dσ` over the
interior of `P` is the sum over the faces of the integral of `σ`, each face oriented outward-first.
Bourbaki asks `P` to be locally polyhedral at every point and `σ` to be `C¹` everywhere. -/
theorem stokes_polyhedron {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ} [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₁ = k)]
    (o : Orientation ℝ E (Fin (k + 1))) {P K Z : Set E} (hK : IsCompact K)
    (hPK : IsClosed (P ∩ K)) {σ : E → E [⋀^Fin k]→L[ℝ] W} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ContDiffOn ℝ 1 σ P) {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ} {c : Fin N → ℝ} {nv : Fin N → E}
    {L : Fin N → E₁ →L[ℝ] E} {p : Fin N → E}
    (hn : ∀ j, ℓ j (nv j) = 1) (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0)
    (hp : ∀ j, ℓ j (p j) = c j) (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hZc : IsCompact Z) (hZH : Measure.hausdorffMeasure (k : ℝ) Z = 0)
    (hZμ : (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar Z = 0)
    (hZ₁ : ∀ j, (finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar
      {w | p j + L j w ∈ Z} = 0)
    (hcl : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv σ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          σ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar :=
  sorry

/-- **Stokes's formula without boundary**: on a finite-dimensional real space with a Haar measure
`μ`, a differentiable form `η` such that `η` and each directional derivative `D_w η` are integrable
has `∫ dη = 0`. Compact support is not assumed. -/
theorem stokes_no_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {η : E → E [⋀^Fin n]→L[ℝ] F} (hη : Differentiable ℝ η) (hi : Integrable η μ)
    (hd : ∀ w, Integrable (fun x ↦ fderiv ℝ η x w) μ) (v : Fin (n + 1) → E) :
    ∫ x, extDeriv η x v ∂μ = 0 :=
  sorry

/-- **Orientable iff a volume form exists** (Bourbaki, *Variétés* 10.2.4): a Hausdorff,
`σ`-compact `C^∞` manifold with corners has an orientation exactly when it carries a
nowhere-vanishing `C^∞` top-degree form. -/
theorem orientable_iff_volume_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)] :
    (∃ o : M → Orientation ℝ E (Fin n), Manifold.IsOrientationOn I o univ) ↔
      ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x, μ x ≠ 0 :=
  sorry

/-- **The index of a pseudo-Riemannian metric is locally constant**: for a `C^n` fibrewise
nondegenerate form on the tangent bundle of a `C¹` manifold, any `n`, the number of negative
directions is locally constant. O'Neill (3.1) assumes a constant index; here it is a theorem. -/
theorem index_locally_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsManifold I 1 M] [FiniteDimensional ℝ E] (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsLocallyConstant (PseudoRiemannian.index I : M → ℕ) :=
  sorry

/-- **The smooth local flow**: a vector field `v` of class `C^n`, `1 ≤ n ≤ ∞`, near `x₀` on a
boundaryless manifold modelled on a Banach space has a local flow `F`, of class `C^n` jointly in
time and initial point on `(-ε, ε) × U` for an open `U ∋ x₀`, with `F (0, y) = y` and
`t ↦ F (t, y)` an integral curve of `v` for every `y ∈ U`. -/
theorem smooth_local_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x} [CompleteSpace E]
    [BoundarylessManifold I M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {x₀ : M}
    (hv : ∀ᶠ y in 𝓝 x₀, CMDiffAt n (T% v) y) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ F : ℝ × M → M,
      ContMDiffOn (𝓘(ℝ).prod I) I n F (Ioo (-ε) ε ×ˢ U) ∧ (∀ y, F (0, y) = y) ∧
      ∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, y)) v (Ioo (-ε) ε) :=
  sorry

end Statements
