/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinScalar
public import PseudoRiemannian.DeSitterSpace

/-! # Einstein's equation with a scalar source does not imply Klein–Gordon

A pseudo-Euclidean space `V`, with its constant metric and its flat Levi-Civita connection
`trivialTangent`, and the constant field `φ ≡ 0` with potential `V(φ) = φ`: the stress-energy
`T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` vanishes, so the flat metric solves Einstein's equation with
this source at every coupling, while `□φ = 0 ≠ 1 = V'(φ)`.

Every hypothesis of `CovariantDerivative.SatisfiesEinstein.kleinGordon_of_scalarFieldStress`
other than `dφ ≠ 0` holds, and its conclusion fails: in particular Einstein's equation does not
imply the Klein–Gordon equation where `dφ = 0`, where conservation, `div T = (□φ - V'(φ)) dφ`, says
nothing of `□φ`. A solution of the coupled Einstein–scalar system states the Klein–Gordon equation
as an equation of its own. The same holds for Einstein's equation of the metric,
`PseudoRiemannian.SatisfiesEinstein`, so the coupled system
`PseudoRiemannian.IsEinsteinScalarSolution` is strictly stronger than Einstein's equation with a
scalar source (`satisfiesEinstein_and_not_isEinsteinScalarSolution`).

Non-vacuity of the coupled system: de Sitter space of radius `ℓ` with the constant field `φ ≡ 0`
and the potential `V(φ) = 1 + φ²` solves it at `Λ = 0`, `κ = 3 / ℓ²`, the potential energy `V(0)`
supplying the curvature (`isEinsteinScalarSolution_deSitter_four`).
-/

public section

open Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff

namespace EinsteinScalarTest

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- The constant field `φ ≡ 0` with potential `V(φ) = φ` has zero stress-energy. -/
theorem scalarFieldStress_zero_id :
    scalarFieldStress 𝓘(ℝ, V) (fun _ : V ↦ (0 : ℝ)) id = 0 := by
  funext x
  ext u v
  rw [scalarFieldStress_apply, gradient_const, Pi.zero_apply,
    PseudoInnerProductSpace.inner_zero_left, mvfderiv_const]
  simp

/-- **Einstein's equation with a scalar source does not imply Klein–Gordon**: the flat connection
of a pseudo-Euclidean space is Levi-Civita and solves `G = κ T` for `φ ≡ 0`, `V(φ) = φ`, at every
coupling `κ`; the field is smooth with `dφ = 0`, the potential is differentiable, and
`□φ ≠ V'(φ)` at every point. -/
theorem satisfiesEinstein_scalarFieldStress_and_not_kleinGordon (κ : ℝ) (x : V) :
    (trivialTangent ℝ V).IsLeviCivitaConnection ∧
      (trivialTangent ℝ V).SatisfiesEinstein 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun _ : V ↦ (0 : ℝ)) x ∧
      DifferentiableAt ℝ (id : ℝ → ℝ) ((fun _ : V ↦ (0 : ℝ)) x) ∧
      mvfderiv 𝓘(ℝ, V) (fun _ : V ↦ (0 : ℝ)) x = 0 ∧
      (trivialTangent ℝ V).laplacian (fun _ ↦ (0 : ℝ)) x ≠ deriv id ((fun _ : V ↦ (0 : ℝ)) x) := by
  refine ⟨isLeviCivitaConnection_trivialTangent, ?_, contMDiffAt_const, differentiableAt_id,
    mvfderiv_const 0, by simp⟩
  rw [scalarFieldStress_zero_id, ← isEinsteinVacuum_iff_satisfiesEinstein_zero 0 κ]
  exact isEinsteinVacuum_trivialTangent

/-- **Einstein's equation of the metric with a scalar source does not imply Klein–Gordon**: the
flat metric solves `G = κ T` for `φ ≡ 0`, `V(φ) = φ`, at every coupling, and `□φ ≠ V'(φ)` for its
Levi-Civita connection at every point. -/
theorem satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon (κ : ℝ) (x : V) :
    SatisfiesEinstein 𝓘(ℝ, V) V 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      (leviCivitaConnection 𝓘(ℝ, V) V).laplacian (fun _ ↦ (0 : ℝ)) x ≠
        deriv id ((fun _ : V ↦ (0 : ℝ)) x) :=
  ⟨isLeviCivitaConnection_trivialTangent.satisfiesEinstein_iff.1
    (satisfiesEinstein_scalarFieldStress_and_not_kleinGordon κ x).2.1, by simp⟩

/-- **The Einstein–scalar system is strictly stronger than Einstein's equation with a scalar
source**: the flat metric with `φ ≡ 0`, `V(φ) = φ` solves the latter at every coupling and is not a
solution of the former, whose Klein–Gordon conjunct fails. -/
theorem satisfiesEinstein_and_not_isEinsteinScalarSolution (κ : ℝ) :
    SatisfiesEinstein 𝓘(ℝ, V) V 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, V) V 0 κ (fun _ ↦ 0) id :=
  ⟨(satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon κ 0).1,
    fun h ↦ (satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon κ 0).2 (h.2 0)⟩

/-- **The density hypothesis of `isEinsteinScalarSolution_iff_of_dense` is forced**: the flat
metric with the smooth field `φ ≡ 0`, `dφ = 0` everywhere, and the smooth potential `V(φ) = φ`, at
`κ = 1`, solves Einstein's equation with the scalar source and not the Einstein–scalar system. -/
theorem not_isEinsteinScalarSolution_iff_satisfiesEinstein :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun _ : V ↦ (0 : ℝ)) ∧ ContDiff ℝ 1 (id : ℝ → ℝ) ∧
      ¬ (IsEinsteinScalarSolution 𝓘(ℝ, V) V 0 1 (fun _ ↦ 0) id ↔
        SatisfiesEinstein 𝓘(ℝ, V) V 0 1 (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id)) :=
  ⟨contMDiff_const, contDiff_id, fun h ↦ (satisfiesEinstein_and_not_isEinsteinScalarSolution 1).2
    (h.2 (satisfiesEinstein_and_not_isEinsteinScalarSolution 1).1)⟩

end EinsteinScalarTest

namespace EinsteinScalarDeSitterTest

open Module

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **De Sitter space solves the Einstein–scalar system** with the constant field `φ ≡ 0` and the
potential `V(φ) = 1 + φ²`, at `Λ = 0` and `κ = 3 / ℓ²`: `V'(0) = 0`, and `V(0) = 1` is the vacuum
energy of curvature `3 / ℓ²`. -/
theorem isEinsteinScalarSolution_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ}
    [NeZero ℓ] :
    IsEinsteinScalarSolution (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) 0 (3 / ℓ ^ 2) (fun _ ↦ 0)
      (fun t ↦ 1 + t ^ 2) :=
  isEinsteinScalarSolution_const_deSitter_four F (by simp) (by ring)

end EinsteinScalarDeSitterTest
