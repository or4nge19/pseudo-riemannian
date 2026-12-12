/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere.Isometry
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere.Geodesic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere.SphericalHarmonics
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Neg

/-!
# de Sitter regressions: Lorentz isometries, Killing fields and plane geodesics

On `dS₂ = pseudosphere (Fin 2 ⊕ Unit → ℝ) 1` inside Minkowski space `x₁² + x₂² - t²`
(`PseudoInnerProductSpace.ofIndefiniteDiagonal (Fin 2) Unit`, of index one) the induced metric `g`
has index one, so that `-g` is Lorentzian; the boost generator of `so' 2 1` restricts to a Killing
field; the hyperbola `cosh u e₁ + sinh u e_t`, timelike for `-g`, is a geodesic of the constructed
Levi-Civita connection, defined on all of `ℝ`; and a geodesic through `e₁` stays in the plane of
its initial position and velocity.
The instances `Fact (finrank = 2 + 1)`, `NeZero 1` and the `C¹` regularity of
`pseudoLeviCivitaConnection` are found, so the host statements apply without extra binders.

On the round `S² = pseudosphere (EuclideanSpace ℝ (Fin 3)) 1` the intrinsic Laplace–Beltrami
operator of the library's Levi-Civita connection acts on the first spherical harmonics, the
coordinates, by `−2`.
-/

public noncomputable section

open PseudoRiemannian Matrix LieAlgebra.Orthogonal CovariantDerivative
open scoped Manifold ContDiff

namespace DeSitterRegression

local notation "V" => Fin 2 ⊕ Unit → ℝ

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal

instance : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp⟩

/-- Minkowski space has index one. -/
theorem index_minkowski : PseudoInnerProductSpace.index V = 1 := by
  rw [PseudoInnerProductSpace.index_ofIndefiniteDiagonal, Fintype.card_unit]

/-- de Sitter space is Lorentzian for `-g`: its metric `g` has index one. -/
example : letI := negMetric (𝓡 2) (pseudosphere V 1); IsLorentzian (𝓡 2) (pseudosphere V 1) :=
  isLorentzian_negMetric_iff.mpr fun x ↦ by
    rw [index_coe_pseudosphere, index_minkowski, ite_eq_right (not_lt.mpr zero_le_one)]

/-- The boost generator mixing `x₁` and `t`. -/
@[expose] def boost : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  fun i j ↦ if (i = .inl 0 ∧ j = .inr ()) ∨ (i = .inr () ∧ j = .inl 0) then 1 else 0

theorem boost_mem_so' : boost ∈ so' (Fin 2) Unit ℝ := by
  rw [mem_so']
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [boost, indefiniteDiagonal, Matrix.mul_apply]

/-- The boost restricts to a Killing field of de Sitter space. -/
example : IsKilling (𝓡 2)
    (pseudosphere.skewField (c := 1) 2 (LinearMap.toContinuousLinearMap (Matrix.toLin' boost))) :=
  isKilling_skewField_of_mem_so' boost_mem_so'

/-- The spatial unit vector `e₁`, a point of de Sitter space. -/
@[expose] def e₁ : pseudosphere V 1 :=
  ⟨Pi.single (.inl 0) 1, by
    simp [PseudoInnerProductSpace.ofIndefiniteDiagonal_inner, indefiniteDiagonal,
      -PseudoInnerProductSpace.pseudoInner_ofBilinForm]⟩

/-- The time unit vector `e_t`. -/
@[expose] def eₜ : V := Pi.single (.inr ()) 1

theorem inner_e₁_eₜ : pseudoInner ℝ (e₁ : V) eₜ = 0 := by
  simp [e₁, eₜ, PseudoInnerProductSpace.ofIndefiniteDiagonal_inner, indefiniteDiagonal,
      -PseudoInnerProductSpace.pseudoInner_ofBilinForm]

theorem inner_eₜ_eₜ : pseudoInner ℝ eₜ eₜ = -1 := by
  simp [eₜ, PseudoInnerProductSpace.ofIndefiniteDiagonal_inner, indefiniteDiagonal,
      -PseudoInnerProductSpace.pseudoInner_ofBilinForm]

theorem hyperbola_mem (u : ℝ) :
    Real.cosh (1 * (u - 0)) • (e₁ : V) + Real.sinh (1 * (u - 0)) • eₜ ∈ pseudosphere V 1 :=
  pseudosphere.cosh_smul_add_sinh_smul_mem e₁.2 inner_e₁_eₜ inner_eₜ_eₜ _

theorem contMDiff_hyperbola : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (Set.codRestrict _ _ hyperbola_mem) :=
  ContMDiff.codRestrict_pseudosphere
    (ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ ↦
      Real.cosh (1 * (u - 0)) • (e₁ : V) + Real.sinh (1 * (u - 0)) • eₜ))) hyperbola_mem

/-- The hyperbola through `e₁` in the direction `e_t`, a curve in de Sitter space. -/
@[expose] def hyperbola : C^1⟮𝓘(ℝ), ℝ; (𝓡 2), pseudosphere V 1⟯ :=
  ⟨Set.codRestrict _ _ hyperbola_mem, contMDiff_hyperbola.of_le (by norm_num)⟩

/-- The hyperbola is a geodesic of de Sitter space, timelike and defined on all of `ℝ`. -/
theorem acceleration_hyperbola (t : ℝ) :
    (pseudoLeviCivitaConnection (𝓡 2) (pseudosphere V 1)).acceleration hyperbola t = 0 :=
  pseudosphere.acceleration_eq_zero_of_coe_eq_cosh_sinh
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hyperbola inner_e₁_eₜ
      inner_eₜ_eₜ 1 0
    (fun u ↦ Set.val_codRestrict_apply _ _ hyperbola_mem u) t

/-- A geodesic of de Sitter space through `e₁` stays in the plane of its position and velocity:
the hyperbola stays in `span {e₁, e_t}`. -/
example (t : ℝ) : (hyperbola t : V) ∈
    Submodule.span ℝ {(hyperbola 0 : V), deriv (fun u ↦ (hyperbola u : V)) 0} :=
  pseudosphere.coe_mem_span_of_acceleration_eq_zero
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) isOpen_univ isPreconnected_univ
    (fun t _ ↦ (contMDiff_hyperbola t).of_le (by norm_num))
    (fun t _ ↦ acceleration_hyperbola t) (Set.mem_univ 0) t (Set.mem_univ t)

/-- **The coordinates are eigenfunctions of the round `S²`**: `Δ_{S²} x₀ = −2 x₀`, the degree-one
case `ℓ(ℓ + 1) = 2` of `laplacian_eval_coe_of_mem_harmonicSubmodule`. -/
theorem laplacian_coord_sphere (x : pseudosphere (EuclideanSpace ℝ (Fin 3)) 1) :
    (pseudoLeviCivitaConnection (𝓡 2) (pseudosphere (EuclideanSpace ℝ (Fin 3)) 1)).laplacian
        (fun y : pseudosphere (EuclideanSpace ℝ (Fin 3)) 1 ↦ (y : EuclideanSpace ℝ (Fin 3)) 0) x =
      -2 * (x : EuclideanSpace ℝ (Fin 3)) 0 := by
  have hp : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 := by
    rw [MvPolynomial.harmonicSubmodule_of_lt_two (by norm_num)]
    exact MvPolynomial.isHomogeneous_X ℝ 0
  have h := laplacian_eval_coe_of_mem_harmonicSubmodule (n := 2)
    (cov := pseudoLeviCivitaConnection (𝓡 2) (pseudosphere (EuclideanSpace ℝ (Fin 3)) 1))
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hp x
  simp only [MvPolynomial.eval_X] at h
  rw [h]
  norm_num

end DeSitterRegression
