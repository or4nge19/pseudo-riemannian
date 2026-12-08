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

The Levi-Civita connection of a smooth metric has every finite regularity, so the contracted
Bianchi identities apply to it with no hypothesis beyond smoothness and nondegeneracy. The flat
connection of a pseudo-Euclidean space is its Levi-Civita connection and is flat, so it solves
the vacuum equation: Minkowski spacetime in every dimension, in both signature conventions.

## Main statements

* `CovariantDerivative.contMDiffCovariantDerivative_leviCivitaConnection_of_le`: the
  Levi-Civita connection of a smooth metric is `C^n` for every `n ≤ ∞` (an instance).
* `CovariantDerivative.mvfderiv_scalarCurvature_leviCivitaConnection`: `d scal = 2 div Ric`.
* `CovariantDerivative.divergenceBilin_einsteinTensor_leviCivitaConnection`: `div G = 0`.
* `CovariantDerivative.isEinsteinVacuum_trivialTangent`: pseudo-Euclidean spaces are vacuum.
* `CovariantDerivative.isEinsteinVacuum_minkowski`: Minkowski spacetime `F × ℝ` is vacuum in the
  `(-, +, …, +)` convention.
* `CovariantDerivative.isEinsteinVacuum_minkowski_negMetric`,
  `PseudoRiemannian.coindex_negMetric_minkowski`: Minkowski spacetime is vacuum in the
  `(+, -, …, -)` convention, where it has coindex one.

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

/-- The Levi-Civita connection of a smooth metric has every finite regularity, as an instance:
the curvature identities apply to it with no further hypothesis. -/
instance contMDiffCovariantDerivative_leviCivitaConnection_of_le {n : ℕ∞ω}
    [h : ENat.LEInfty n] : ContMDiffCovariantDerivative (leviCivitaConnection I M) n := by
  have hn : n + 2 ≤ ∞ := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, n = m := by
      cases n with
      | top => exact absurd h.out (by decide)
      | coe m => exact ⟨m, rfl⟩
    rw [show (2 : ℕ∞ω) = ((2 : ℕ∞) : ℕ∞ω) from rfl, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have : IsManifold I (n + 2) M := IsManifold.of_le hn
  have : IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le
      (le_trans (add_le_add_right (show (1 : ℕ∞ω) ≤ 2 by norm_num) n) hn)
  exact contMDiffCovariantDerivative_leviCivitaConnection I M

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

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- Negated Minkowski spacetime has coindex one: it is Lorentzian in the `(+, -, …, -)` sense. -/
theorem coindex_negMetric_minkowski (x : F × ℝ) :
    (letI := negMetric 𝓘(ℝ, F × ℝ) (F × ℝ); coindex 𝓘(ℝ, F × ℝ) x) = 1 := by
  rw [coindex_negMetric, index_vectorSpace, PseudoInnerProductSpace.index_prodDiff,
    Module.finrank_self]

end Minkowski

end PseudoRiemannian

@[deprecated (since := "2026-10-14")] alias CovariantDerivative.coindex_negMetric_minkowski :=
  PseudoRiemannian.coindex_negMetric_minkowski
