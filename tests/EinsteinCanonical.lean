/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.DeSitterSpace
public import tests.Kottler

/-! # Einstein's equation of a metric

`PseudoRiemannian.SatisfiesEinstein I M Λ κ T` is the equation `G + Λ g = κ T` of the metric's
Levi-Civita connection. This file checks that it is non-vacuous in both directions.

* It holds for a metric that is only `C²`: the Schwarzschild–de Sitter metric of
  `tests/Kottler.lean`, on the lapse region, which is nonempty for every `m` and `Λ`. There the
  `C¹` regularity that names the equation comes from the `C²` instance alone.
* Minkowski spacetime and de Sitter space satisfy it, read off from any of their Levi-Civita
  connections through `IsLeviCivitaConnection.satisfiesEinstein_iff`.
* A nonzero pseudo-Euclidean space does not satisfy it with `Λ ≠ 0`.
* At `κ = 0` every field `T` is a source of a vacuum metric, so no conservation law follows there;
  `SatisfiesEinstein.divergenceBilin_eq_zero` takes `κ ≠ 0`.
-/

public section

open Bundle CovariantDerivative PseudoRiemannian PseudoInnerProductSpace Module
open scoped Manifold ContDiff

namespace EinsteinCanonicalTest

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- **A flat connection solves the vacuum equation only with `Λ = 0`**, at any point with a nonzero
tangent vector: its Einstein tensor vanishes there, and `Λ g ≠ 0` for `Λ ≠ 0`. -/
theorem eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero {Λ : ℝ}
    (h : cov.IsEinsteinVacuum Λ) {x : M} (hR : cov.curvatureTensor x = 0)
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ = 0 := by
  have hG := isEinsteinVacuum_iff.1 h x
  rw [einsteinTensor_eq_zero_of_curvatureTensor_eq_zero hR] at hG
  by_contra hΛ
  refine hv (eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hvw := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w) hG
  beta_reduce at hvw
  rw [add_apply, add_apply] at hvw
  simp only [smul_apply, smul_eq_mul, zero_apply] at hvw
  rw [innerSL_apply, zero_add] at hvw
  exact (mul_eq_zero.1 hvw).resolve_left hΛ

/-- **At `κ = 0` every field is a source of a vacuum connection**, conserved or not. -/
theorem satisfiesEinstein_zero_coupling {Λ : ℝ} (h : cov.IsEinsteinVacuum Λ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    cov.SatisfiesEinstein Λ 0 T := fun x ↦ by
  have h0 : ((0 : ℝ) • T x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
    ext a b
    simp
  rw [h0]
  exact isEinsteinVacuum_iff.1 h x

end General

section C2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- **A `C²` metric on a `C³` manifold has an Einstein equation**, with no further binder, and
every Levi-Civita connection of it gives that equation. -/
theorem satisfiesEinstein_iff_of_C2 {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    cov.SatisfiesEinstein Λ κ T ↔ PseudoRiemannian.SatisfiesEinstein I M Λ κ T :=
  hcov.satisfiesEinstein_iff

end C2

section Kottler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2 + 1)]

/-- **A `C²` metric solves Einstein's equation**: the Schwarzschild–de Sitter metric of
`tests/Kottler.lean` is a `PseudoRiemannianMetric … 2`, and on the lapse region, nonempty for
every `m` and `Λ`, it satisfies `G + Λ g = 0`. -/
theorem satisfiesEinstein_kottler (m Λ : ℝ) :
    (KottlerTest.lapseRegion m Λ : Set (ℝ × ℝ)).Nonempty ∧
      letI := (KottlerTest.metric (le_refl (KottlerTest.lapseRegion m Λ))
        (V := V)).toPseudoInnerProductSpace
      PseudoRiemannian.SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (KottlerTest.lapseRegion m Λ × Metric.sphere (0 : V) 1) Λ 1 0 :=
  ⟨KottlerTest.lapseRegion_nonempty, KottlerTest.satisfiesEinstein_metric le_rfl⟩

end Kottler

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- **A nonzero pseudo-Euclidean space does not solve Einstein's vacuum equation with `Λ ≠ 0`**.
With `satisfiesEinstein_vectorSpace`, the predicate pins `Λ = 0`. -/
theorem not_satisfiesEinstein_vectorSpace [Nontrivial V] {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0 := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hΛ (eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero (x := 0) (v := v)
    (isLeviCivitaConnection_trivialTangent.isEinsteinVacuum_iff_satisfiesEinstein.2 h)
    (CovariantDerivative.curvatureTensor_trivialTangent 0) hv)

/-- **At `κ = 0` every field is a source of flat space**: Einstein's equation of the metric with
`κ = 0` and `Λ = 0` holds for every `T`, conserved or not. -/
theorem satisfiesEinstein_vectorSpace_zero_coupling
    (T : Π x : V, TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 0 0 T :=
  satisfiesEinstein_zero_coupling (satisfiesEinstein_vectorSpace V) T

end VectorSpace

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- **Minkowski spacetime solves Einstein's vacuum equation**, read off from its flat connection
through the link theorem. -/
theorem satisfiesEinstein_minkowski_of_trivialTangent :
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) 0 1 0 :=
  isLeviCivitaConnection_trivialTangent.isEinsteinVacuum_iff_satisfiesEinstein.1
    (isEinsteinVacuum_minkowski F)

/-- **Minkowski spacetime has no cosmological constant**: for `Λ ≠ 0` the equation fails. -/
theorem not_satisfiesEinstein_minkowski {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) Λ 1 0 :=
  not_satisfiesEinstein_vectorSpace (F × ℝ) hΛ

end Minkowski

section DeSitter

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **Four-dimensional de Sitter space solves Einstein's vacuum equation with `Λ = 3 / ℓ²`**, read
off from any Levi-Civita connection of the induced metric. -/
theorem satisfiesEinstein_deSitter_of_isLeviCivitaConnection
    [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) :
    PseudoRiemannian.SatisfiesEinstein (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) (3 / ℓ ^ 2) 1 0 :=
  hcov.isEinsteinVacuum_iff_satisfiesEinstein.1 (isEinsteinVacuum_deSitter_four F hcov)

end DeSitter

end EinsteinCanonicalTest
