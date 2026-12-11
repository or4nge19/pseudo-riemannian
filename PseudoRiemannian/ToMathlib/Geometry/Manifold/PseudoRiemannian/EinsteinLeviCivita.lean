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
# Einstein's equation for Levi-Civita connections

Two connections that agree on differentiable sections have the same curvature tensor
(`CovariantDerivative.curvatureTensor_congr`), and two Levi-Civita connections of one metric
agree there (`CovariantDerivative.eq_of_isMetricCompatible_of_torsion_eq_zero`). So every
metric-compatible torsion-free connection has the curvature, Ricci, scalar and Einstein tensors of
the library's `leviCivitaConnection`, and **Einstein's equation of the metric**,
`PseudoRiemannian.SatisfiesEinstein I M Λ κ T`, is the equation `G + Λ g = κ T` of that
connection. It is stated with the weakest binder that names it, a `C¹` Levi-Civita connection;
instances supply that binder for a `C²` metric on a `C³` manifold and for smooth data. It is
generally covariant: solutions pull back along every `C³` local isometry between manifolds of the
same dimension, and the pulled-back equation is equivalent to the original along a surjective
one (`PseudoRiemannian.satisfiesEinstein_mpullbackBilin`, `satisfiesEinstein_mpullbackBilin_iff`,
`PseudoRiemannian/Covariance.lean`).

The Levi-Civita connection of a smooth metric has every finite regularity, so the contracted
Bianchi identities apply to it with no hypothesis beyond smoothness and nondegeneracy. The flat
connection of a pseudo-Euclidean space is its Levi-Civita connection and is flat, so it solves
the vacuum equation: Minkowski spacetime in every dimension, in both signature conventions.

## Main definitions

* `PseudoRiemannian.SatisfiesEinstein I M Λ κ T`: **Einstein's equation of the metric**,
  `G + Λ g = κ T` for its Levi-Civita connection.

## Main statements

* `CovariantDerivative.IsLeviCivitaConnection.curvatureTensor_eq`: all Levi-Civita connections of
  a metric have the same curvature tensor.
* `CovariantDerivative.IsLeviCivitaConnection.satisfiesEinstein_iff`,
  `isEinsteinVacuum_iff_satisfiesEinstein`: **every Levi-Civita connection gives Einstein's
  equation of the metric**.
* `PseudoRiemannian.satisfiesEinstein_vectorSpace`, `satisfiesEinstein_minkowski`:
  pseudo-Euclidean spaces and Minkowski spacetime solve the vacuum Einstein equation;
  `not_satisfiesEinstein_vectorSpace`: a nonzero one does with no `Λ ≠ 0`.
* `PseudoRiemannian.SatisfiesEinstein.divergenceBilin_eq_zero`: **matter is conserved** for
  Einstein's equation of the metric, `κ ≠ 0`.
* `CovariantDerivative.not_isMetricCompatible_of_satisfiesEinstein`,
  `torsion_ne_zero_of_satisfiesEinstein`: a torsion-free (metric) connection solving an equation
  the metric does not solve is not metric (has torsion).
* `CovariantDerivative.mvfderiv_scalarCurvature_leviCivitaConnection`: `d scal = 2 div Ric`.
* `CovariantDerivative.divergenceBilin_einsteinTensor_leviCivitaConnection`: `div G = 0`.
* `CovariantDerivative.isEinsteinVacuum_trivialTangent`: pseudo-Euclidean spaces are vacuum.
* `CovariantDerivative.isEinsteinVacuum_minkowski`: Minkowski spacetime `F × ℝ` is vacuum in the
  `(-, +, …, +)` convention.
* `CovariantDerivative.isEinsteinVacuum_minkowski_negMetric`,
  `PseudoRiemannian.coindex_negMetric_minkowski`: Minkowski spacetime is vacuum in the
  `(+, -, …, -)` convention, where it has coindex one.

## Hypotheses

`IsLeviCivitaConnection.satisfiesEinstein_iff` needs both halves of `IsLeviCivitaConnection`:
FORCED by two countermodels in `tests/EinsteinCountermodels.lean`. Both live on the conformally
flat metric `e^{2a(x)} η` on a vector space of dimension `n ≥ 3`, for any signature and any
nonzero covector `a`. Its Ricci form is `(n - 2) (a ⊗ a - |a|² η)`, so it solves the vacuum
equation for no `Λ`.
* Metric compatibility: the flat coordinate connection is torsion-free and not metric, and solves
  the vacuum equation of a connection with `Λ = 0`
  (`EinsteinCountermodelsTest.isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein`).
* Torsion-freeness: the flat Weitzenböck connection `d + a ⊗ id` is metric, with torsion
  `a(u) v - a(v) u`, and solves the same equation
  (`EinsteinCountermodelsTest.isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein`).

For `η` Minkowski and `a = dt` the metric is the flat-slicing FLRW metric `e^{2t} (|dx|² - dt²)`
(`EinsteinCountermodelsTest.countermodels_minkowski`).

`[ContMDiffCovariantDerivative cov 1]` and the `C¹` regularity of `leviCivitaConnection` name the
two sides. Given `hcov`, each follows from the other
(`IsLeviCivitaConnection.contMDiffCovariantDerivative_of`), so `cov`'s instance alone suffices
mathematically: the right side is then named by
`letI := (isLeviCivitaConnection_leviCivitaConnection I).contMDiffCovariantDerivative_of hcov`.
The library states the link with both binders, since instance search does not derive the second
from `hcov`; instances supply it for a `C²` metric on a `C³` manifold and for smooth data.
`T2Space`, `IsManifold I 2` and `ContMDiffVectorBundle 2` are the signature of `curvatureTensor`,
and the `C¹` metric that of the uniqueness theorem.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 3 and 12.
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

/-- **`d scal = 2 div Ric` for the Levi-Civita connection** of a smooth metric of any
signature. -/
theorem mvfderiv_scalarCurvature_leviCivitaConnection (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x =
      (2 : ℝ) • (leviCivitaConnection I M).divergenceBilin (leviCivitaConnection I M).ricci x :=
  (isMetricCompatible_leviCivitaConnection I).mvfderiv_scalarCurvature
    (torsion_leviCivitaConnection_eq_zero I) x

/-- **The Einstein tensor of a smooth metric is divergence-free**, in every signature. -/
theorem divergenceBilin_einsteinTensor_leviCivitaConnection (x : M) :
    (leviCivitaConnection I M).divergenceBilin (leviCivitaConnection I M).einsteinTensor x = 0 :=
  divergenceBilin_einsteinTensor (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) x

@[deprecated (since := "2026-10-14")] alias divergence_einsteinTensor_leviCivitaConnection :=
  divergenceBilin_einsteinTensor_leviCivitaConnection

end LeviCivita

/-- The Levi-Civita connection of a smooth metric has every finite regularity. No longer an
instance: `CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection` is the same
instance under weaker binders (no `T2Space`). Kept at its original type for the DSO port audit. -/
@[deprecated instContMDiffCovariantDerivativeLeviCivitaConnection (since := "2026-12-11")]
theorem contMDiffCovariantDerivative_leviCivitaConnection_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] {n : ℕ∞ω}
    [ENat.LEInfty n] : ContMDiffCovariantDerivative (leviCivitaConnection I M) n :=
  inferInstance

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- **All Levi-Civita connections of a metric have the same curvature tensor**: they agree on
sections differentiable at the point, which is all that curvature reads. -/
theorem IsLeviCivitaConnection.curvatureTensor_eq (hcov : cov.IsLeviCivitaConnection)
    (hcov' : cov'.IsLeviCivitaConnection) : cov.curvatureTensor = cov'.curvatureTensor :=
  curvatureTensor_congr fun hσ ↦ eq_of_isMetricCompatible_of_torsion_eq_zero
    hcov.isMetricCompatible hcov'.isMetricCompatible hcov.torsion hcov'.torsion hσ

end Uniqueness

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] PseudoRiemannian.tangentPseudoInnerProductSpace

/-- **A pseudo-Euclidean space solves the vacuum equation**: the flat connection, which is the
Levi-Civita connection of the constant form
(`PseudoRiemannian.isLeviCivitaConnection_trivialTangent`), has zero Einstein tensor in every
signature. -/
theorem isEinsteinVacuum_trivialTangent : (trivialTangent ℝ V).IsEinsteinVacuum 0 :=
  isEinsteinVacuum_zero_of_curvatureTensor_eq_zero fun x ↦ curvatureTensor_trivialTangent x

end Flat

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff
  PseudoRiemannian.tangentPseudoInnerProductSpace

/-- **Minkowski spacetime solves the vacuum Einstein equation**, in every dimension: `F × ℝ` with
`⟪x, x'⟫ - t t'`, for any finite-dimensional inner product space `F`. -/
theorem isEinsteinVacuum_minkowski : (trivialTangent ℝ (F × ℝ)).IsEinsteinVacuum 0 :=
  isEinsteinVacuum_trivialTangent

/-- **Minkowski spacetime in the `(+, -, …, -)` convention** solves the vacuum equation: the
sign bridge maps the vacuum constant `0` to `0`. -/
theorem isEinsteinVacuum_minkowski_negMetric :
    (letI := PseudoRiemannian.negMetric 𝓘(ℝ, F × ℝ) (F × ℝ);
      (trivialTangent ℝ (F × ℝ)).IsEinsteinVacuum 0) := by
  rw [isEinsteinVacuum_negMetric_iff, neg_zero]
  exact isEinsteinVacuum_minkowski F

@[deprecated (since := "2026-10-14")] alias isEinsteinVacuum_minkowski_neg_metric :=
  isEinsteinVacuum_minkowski_negMetric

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
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 1]

variable (I M) in
/-- **Einstein's equation of the metric** `G + Λ g = κ T`, for a field `T` of bilinear forms,
cosmological constant `Λ` and coupling `κ`: the equation of its Levi-Civita connection. Every
metric-compatible torsion-free connection gives the same equation
(`IsLeviCivitaConnection.satisfiesEinstein_iff`). The binder is the weakest that names it, a `C¹`
Levi-Civita connection; instances supply it for a `C²` metric on a `C³` manifold and for smooth
data. -/
abbrev SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  (leviCivitaConnection I M).SatisfiesEinstein Λ κ T

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **Every Levi-Civita connection gives Einstein's equation of the metric**: for a
metric-compatible torsion-free connection, `G^∇ + Λ g = κ T` is
`PseudoRiemannian.SatisfiesEinstein`. Both halves of `hcov` are needed: neither metric
compatibility nor torsion-freeness alone gives it (`tests/EinsteinCountermodels.lean`). -/
theorem _root_.CovariantDerivative.IsLeviCivitaConnection.satisfiesEinstein_iff
    (hcov : cov.IsLeviCivitaConnection) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    cov.SatisfiesEinstein Λ κ T ↔ SatisfiesEinstein I M Λ κ T :=
  satisfiesEinstein_congr (hcov.curvatureTensor_eq (isLeviCivitaConnection_leviCivitaConnection I))

/-- **Every Levi-Civita connection gives the vacuum Einstein equation of the metric.** -/
theorem _root_.CovariantDerivative.IsLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein
    (hcov : cov.IsLeviCivitaConnection) {Λ : ℝ} :
    cov.IsEinsteinVacuum Λ ↔ SatisfiesEinstein I M Λ 1 0 :=
  hcov.satisfiesEinstein_iff

/-- **A torsion-free connection that solves an equation the metric does not solve is not
metric-compatible**: otherwise it would be Levi-Civita
(`IsLeviCivitaConnection.satisfiesEinstein_iff`). -/
theorem _root_.CovariantDerivative.not_isMetricCompatible_of_satisfiesEinstein
    (htor : cov.torsion = 0) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hg : ¬ SatisfiesEinstein I M Λ κ T) :
    ¬ cov.IsMetricCompatible :=
  fun hm ↦ hg ((⟨hm, htor⟩ : cov.IsLeviCivitaConnection).satisfiesEinstein_iff.1 h)

/-- **A metric connection that solves an equation the metric does not solve has torsion**:
otherwise it would be Levi-Civita (`IsLeviCivitaConnection.satisfiesEinstein_iff`). -/
theorem _root_.CovariantDerivative.torsion_ne_zero_of_satisfiesEinstein
    (hm : cov.IsMetricCompatible) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hg : ¬ SatisfiesEinstein I M Λ κ T) : cov.torsion ≠ 0 :=
  fun ht ↦ hg ((⟨hm, ht⟩ : cov.IsLeviCivitaConnection).satisfiesEinstein_iff.1 h)

end Canonical

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 2]

/-- **Matter is conserved**, for Einstein's equation of the metric: a solution with `κ ≠ 0` has a
divergence-free `T` for the Levi-Civita connection
(`CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero`). The binder is a `C²`
Levi-Civita connection: smooth metrics supply it by instance, a `C³` metric on a `C⁴` manifold by
`contMDiffCovariantDerivative_leviCivitaConnection`. -/
theorem SatisfiesEinstein.divergenceBilin_eq_zero {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : SatisfiesEinstein I M Λ κ T) (hκ : κ ≠ 0) (x : M) :
    (leviCivitaConnection I M).divergenceBilin T x = 0 :=
  CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) h hκ x

end Conservation

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- **A pseudo-Euclidean space solves the vacuum Einstein equation**, in every signature: its flat
connection is Levi-Civita. -/
theorem satisfiesEinstein_vectorSpace : SatisfiesEinstein 𝓘(ℝ, V) V 0 1 0 :=
  isLeviCivitaConnection_trivialTangent.isEinsteinVacuum_iff_satisfiesEinstein.1
    isEinsteinVacuum_trivialTangent

/-- **A nonzero pseudo-Euclidean space solves the vacuum Einstein equation with no `Λ ≠ 0`**: its
flat Levi-Civita connection pins `Λ = 0`
(`CovariantDerivative.eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero`). -/
theorem not_satisfiesEinstein_vectorSpace [Nontrivial V] {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0 := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hΛ (eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero (x := 0) (v := v)
    (isLeviCivitaConnection_trivialTangent.isEinsteinVacuum_iff_satisfiesEinstein.2 h)
    (CovariantDerivative.curvatureTensor_trivialTangent 0) hv)

end VectorSpace

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- **Minkowski spacetime solves the vacuum Einstein equation**, in every dimension: `F × ℝ` with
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

@[deprecated (since := "2026-10-14")] alias CovariantDerivative.coindex_negMetric_minkowski :=
  PseudoRiemannian.coindex_negMetric_minkowski
