/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Neg

/-!
# Einstein's equation of a metric

Two connections that agree on differentiable sections have the same curvature tensor, and two
Levi-Civita connections of one metric agree there. So every metric-compatible torsion-free
connection has the curvature, Ricci, scalar and Einstein tensors of `pseudoLeviCivitaConnection`,
and _Einstein's equation of the metric_, `PseudoRiemannian.SatisfiesEinstein I M Λ κ T`, is the
equation `G + Λ g = κ T` of any of them. Solutions have divergence-free `T` when `κ ≠ 0`, and
pseudo-Euclidean spaces, Minkowski spacetime among them, solve the vacuum equation in both
signature conventions.

## Main definitions

* `PseudoRiemannian.SatisfiesEinstein I M Λ κ T`: Einstein's equation of the metric,
  `G + Λ g = κ T` for its Levi-Civita connection.

## Main statements

* `CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq`: all Levi-Civita connections
  of a metric have the same curvature tensor.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`,
  `isEinsteinVacuum_iff_satisfiesEinstein`: every Levi-Civita connection gives Einstein's equation
  of the metric.
* `CovariantDerivative.not_isPseudoMetricCompatible_of_satisfiesEinstein`,
  `torsion_ne_zero_of_satisfiesEinstein`: a torsion-free (metric) connection solving an equation
  the metric does not solve is not metric (has torsion).
* `PseudoRiemannian.SatisfiesEinstein.divergenceBilin_eq_zero`: a solution with `κ ≠ 0` has
  `div T = 0`.
* `CovariantDerivative.mvfderiv_scalarCurvature_pseudoLeviCivitaConnection`: `d scal = 2 div Ric`
  (O'Neill, Corollary 3.54).
* `CovariantDerivative.divergenceBilin_einsteinTensor_pseudoLeviCivitaConnection`: `div G = 0`.
* `PseudoRiemannian.satisfiesEinstein_vectorSpace`, `satisfiesEinstein_minkowski`:
  pseudo-Euclidean spaces and Minkowski spacetime `F × ℝ` solve the vacuum equation;
  `not_satisfiesEinstein_vectorSpace`: a nonzero one does so with no `Λ ≠ 0`.
* `CovariantDerivative.isEinsteinVacuum_minkowski_negMetric`,
  `PseudoRiemannian.coindex_negMetric_minkowski`: Minkowski spacetime is vacuum in the
  `(+, -, …, -)` convention, where it has coindex one.

## Implementation notes

`PseudoRiemannian.SatisfiesEinstein` asks for a `C¹` Levi-Civita connection, the weakest binder
that names its curvature; instances supply it for a `C²` metric on a `C³` manifold and for smooth
data. Both halves of the Levi-Civita condition are needed in
`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`: on the conformally flat metric `e^{2a} η`,
`a ≠ 0`, in dimension `≥ 3`, a flat torsion-free connection and a flat metric connection solve the
vacuum equation while the metric does not
(`EinsteinCountermodelsTest.isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein`).

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 3 and 12.

## Tags

Einstein equation, Levi-Civita connection, Minkowski spacetime, vacuum
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- `d scal = 2 div Ric` for the Levi-Civita connection of a smooth metric of any
signature. -/
theorem mvfderiv_scalarCurvature_pseudoLeviCivitaConnection (x : M) :
    mvfderiv I (pseudoLeviCivitaConnection I M).scalarCurvature x =
      (2 : ℝ) • (pseudoLeviCivitaConnection I M).divergenceBilin
        (pseudoLeviCivitaConnection I M).ricci x :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).mvfderiv_scalarCurvature
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x

/-- The Einstein tensor of a smooth metric is divergence-free, in every signature. -/
theorem divergenceBilin_einsteinTensor_pseudoLeviCivitaConnection (x : M) :
    (pseudoLeviCivitaConnection I M).divergenceBilin
    (pseudoLeviCivitaConnection I M).einsteinTensor x = 0 :=
  divergenceBilin_einsteinTensor (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x

end LeviCivita

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- All Levi-Civita connections of a metric have the same curvature tensor: they agree on
sections differentiable at the point, which is all that curvature reads. -/
theorem IsPseudoLeviCivitaConnection.curvatureTensor_eq (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) : cov.curvatureTensor = cov'.curvatureTensor :=
  curvatureTensor_congr fun hσ ↦ eq_of_isPseudoMetricCompatible_of_torsion_eq_zero
    hcov.isPseudoMetricCompatible hcov'.isPseudoMetricCompatible hcov.torsion hcov'.torsion hσ

end Uniqueness

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] PseudoRiemannian.tangentPseudoInnerProductSpace

/-- A pseudo-Euclidean space solves the vacuum equation: the flat connection, which is the
Levi-Civita connection of the constant form
(`PseudoRiemannian.isPseudoLeviCivitaConnection_trivialTangent`), has zero Einstein tensor in every
signature. -/
theorem isEinsteinVacuum_trivialTangent : (trivialTangent ℝ V).IsEinsteinVacuum 0 :=
  isEinsteinVacuum_zero_of_curvatureTensor_eq_zero fun x ↦ curvatureTensor_trivialTangent x

end Flat

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff
  PseudoRiemannian.tangentPseudoInnerProductSpace

/-- Minkowski spacetime solves the vacuum Einstein equation, in every dimension: `F × ℝ` with
`⟪x, x'⟫ - t t'`, for any finite-dimensional inner product space `F`. -/
theorem isEinsteinVacuum_minkowski : (trivialTangent ℝ (F × ℝ)).IsEinsteinVacuum 0 :=
  isEinsteinVacuum_trivialTangent

/-- Minkowski spacetime in the `(+, -, …, -)` convention solves the vacuum equation: the
sign bridge maps the vacuum constant `0` to `0`. -/
theorem isEinsteinVacuum_minkowski_negMetric :
    (letI := PseudoRiemannian.negMetric 𝓘(ℝ, F × ℝ) (F × ℝ);
      (trivialTangent ℝ (F × ℝ)).IsEinsteinVacuum 0) := by
  rw [isEinsteinVacuum_negMetric_iff, neg_zero]
  exact isEinsteinVacuum_minkowski F

end Minkowski

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

section Canonical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- _Einstein's equation of the metric_ `G + Λ g = κ T`, for a field `T` of bilinear forms, a
cosmological constant `Λ` and a coupling `κ`: the equation of its Levi-Civita connection. Every
metric-compatible torsion-free connection gives the same equation
(`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`). The binder is the weakest that names it, a
`C¹` Levi-Civita connection; instances supply it for a `C²` metric on a `C³` manifold and for smooth
data. -/
abbrev SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  (pseudoLeviCivitaConnection I M).SatisfiesEinstein Λ κ T

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Every Levi-Civita connection gives Einstein's equation of the metric: for a
metric-compatible torsion-free connection, `G^∇ + Λ g = κ T` is
`PseudoRiemannian.SatisfiesEinstein`. Both halves of `hcov` are needed: neither metric
compatibility nor torsion-freeness alone gives it
(`EinsteinCountermodelsTest.isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein`). -/
theorem _root_.CovariantDerivative.IsPseudoLeviCivitaConnection.satisfiesEinstein_iff
    (hcov : cov.IsPseudoLeviCivitaConnection) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    cov.SatisfiesEinstein Λ κ T ↔ SatisfiesEinstein I M Λ κ T :=
  satisfiesEinstein_congr
    (hcov.curvatureTensor_eq (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I))

/-- A torsion-free connection that solves an equation the metric does not solve is not
metric-compatible: otherwise it would be Levi-Civita
(`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`). -/
theorem _root_.CovariantDerivative.not_isPseudoMetricCompatible_of_satisfiesEinstein
    (htor : cov.torsion = 0) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hg : ¬ SatisfiesEinstein I M Λ κ T) :
    ¬ cov.IsPseudoMetricCompatible :=
  fun hm ↦ hg ((⟨hm, htor⟩ : cov.IsPseudoLeviCivitaConnection).satisfiesEinstein_iff.1 h)

/-- A metric connection that solves an equation the metric does not solve has torsion:
otherwise it would be Levi-Civita (`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`). -/
theorem _root_.CovariantDerivative.torsion_ne_zero_of_satisfiesEinstein
    (hm : cov.IsPseudoMetricCompatible) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hg : ¬ SatisfiesEinstein I M Λ κ T) : cov.torsion ≠ 0 :=
  fun ht ↦ hg ((⟨hm, ht⟩ : cov.IsPseudoLeviCivitaConnection).satisfiesEinstein_iff.1 h)

end Canonical

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Every Levi-Civita connection gives the vacuum Einstein equation of the metric. -/
theorem isEinsteinVacuum_iff_satisfiesEinstein (hcov : cov.IsPseudoLeviCivitaConnection) {Λ : ℝ} :
    cov.IsEinsteinVacuum Λ ↔ PseudoRiemannian.SatisfiesEinstein I M Λ 1 0 :=
  hcov.satisfiesEinstein_iff

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace PseudoRiemannian

open CovariantDerivative

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2]

/-- Matter is conserved, for Einstein's equation of the metric: a solution with `κ ≠ 0` has a
divergence-free `T` for the Levi-Civita connection
(`CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero`). The binder is a `C²`
Levi-Civita connection: smooth metrics supply it by instance, a `C³` metric on a `C⁴` manifold by
`contMDiffCovariantDerivative_pseudoLeviCivitaConnection`. -/
theorem SatisfiesEinstein.divergenceBilin_eq_zero {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : SatisfiesEinstein I M Λ κ T) (hκ : κ ≠ 0) (x : M) :
    (pseudoLeviCivitaConnection I M).divergenceBilin T x = 0 :=
  CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
      (torsion_pseudoLeviCivitaConnection_eq_zero I) h hκ x

end Conservation

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- A pseudo-Euclidean space solves the vacuum Einstein equation, in every signature: its flat
connection is Levi-Civita. -/
theorem satisfiesEinstein_vectorSpace : SatisfiesEinstein 𝓘(ℝ, V) V 0 1 0 :=
  isPseudoLeviCivitaConnection_trivialTangent.isEinsteinVacuum_iff_satisfiesEinstein.1
    isEinsteinVacuum_trivialTangent

/-- A nonzero pseudo-Euclidean space solves the vacuum Einstein equation with no `Λ ≠ 0`: its
flat Levi-Civita connection pins `Λ = 0`
(`CovariantDerivative.eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero`). -/
theorem not_satisfiesEinstein_vectorSpace [Nontrivial V] {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0 := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hΛ (eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero (x := 0) (v := v)
    (isPseudoLeviCivitaConnection_trivialTangent.isEinsteinVacuum_iff_satisfiesEinstein.2 h)
    (CovariantDerivative.curvatureTensor_trivialTangent 0) hv)

end VectorSpace

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- Minkowski spacetime solves the vacuum Einstein equation, in every dimension: `F × ℝ` with
`⟪x, x'⟫ - t t'`, for any finite-dimensional inner product space `F`. -/
theorem satisfiesEinstein_minkowski : SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) 0 1 0 :=
  satisfiesEinstein_vectorSpace (F × ℝ)

/-- Negated Minkowski spacetime has coindex one: it is Lorentzian in the `(+, -, …, -)` sense. -/
theorem coindex_negMetric_minkowski (x : F × ℝ) :
    (letI := negMetric 𝓘(ℝ, F × ℝ) (F × ℝ); coindex 𝓘(ℝ, F × ℝ) x) = 1 := by
  rw [coindex_negMetric, index_vectorSpace, PseudoInnerProductSpace.index_prodDiff,
    Module.finrank_self]

end Minkowski

end PseudoRiemannian
