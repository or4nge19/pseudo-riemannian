/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita

/-!
# Four-dimensional de Sitter space

The background spacetime of the papers: de Sitter space of radius `ℓ`, the pseudosphere
`⟪x, x⟫ = ℓ²` in five-dimensional Minkowski space `F × ℝ` (`PseudoInnerProductSpace.prodDiff`,
signature `(-, +, +, +, +)`), solves the vacuum Einstein equation `G + Λ g = 0` with `Λ = 3 / ℓ²`.
This is the case `n = 4`, `c = ℓ²` of the host theorem
`PseudoRiemannian.isEinsteinVacuum_coe_pseudosphere` (`Λ = (n - 1)(n - 2) / (2c)`), for every
Levi-Civita connection of the induced metric (the global instance `pseudosphere.metric`). That the
induced metric is Lorentzian is `PseudoRiemannian.isLorentzian_deSitter`.

## Main statements

* `PseudoRiemannian.satisfiesEinstein_deSitter_four`: **four-dimensional de Sitter space of
  radius `ℓ` solves Einstein's equation `G + (3 / ℓ²) g = 0`**, as a statement about its metric
  (`PseudoRiemannian.SatisfiesEinstein`).
* `PseudoRiemannian.isEinsteinVacuum_deSitter_four`,
  `isEinsteinVacuum_leviCivitaConnection_deSitter_four`: the same equation for every Levi-Civita
  connection of the induced metric, and for the library's.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.29 and Definition 12.1.
-/

public section

open Module CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **Four-dimensional de Sitter space of radius `ℓ` solves the vacuum Einstein equation with
`Λ = 3 / ℓ²`**, for every Levi-Civita connection of the pseudosphere of `ℓ²` in five-dimensional
Minkowski space; for the metric, `satisfiesEinstein_deSitter_four`. -/
theorem isEinsteinVacuum_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) :
    cov.IsEinsteinVacuum (3 / ℓ ^ 2) := by
  convert isEinsteinVacuum_coe_pseudosphere (V := F × ℝ) (c := ℓ ^ 2) (n := 4) hcov using 1
  field_simp
  norm_num

/-- **Four-dimensional de Sitter space of radius `ℓ` solves `G + (3 / ℓ²) g = 0`**, for its
Levi-Civita connection. -/
theorem isEinsteinVacuum_leviCivitaConnection_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ] :
    (leviCivitaConnection (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2))).IsEinsteinVacuum (3 / ℓ ^ 2) :=
  isEinsteinVacuum_deSitter_four F (isLeviCivitaConnection_leviCivitaConnection _)

/-- **Four-dimensional de Sitter space of radius `ℓ` solves Einstein's equation** with
`Λ = 3 / ℓ²` and no matter, as a statement about its metric. -/
theorem satisfiesEinstein_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ] :
    SatisfiesEinstein (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) (3 / ℓ ^ 2) 1 0 :=
  isEinsteinVacuum_leviCivitaConnection_deSitter_four F

end PseudoRiemannian
