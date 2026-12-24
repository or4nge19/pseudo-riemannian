/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.Mechanics.CanonicalSymplectic
import PseudoRiemannian.Mechanics.HamiltonianField
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Sections over the functions and the Hamiltonian field

The action of the `C^n` functions on sections restricts to Mathlib's action of `𝕜`, on the trivial
bundle and on the line bundle, and meets Mathlib's module of functions along `zeroFormEquiv`.
Two falsifiers on `T^*ℝ`, the plane with `ω = dq ∧ dp`:

* the `2`-form `q ω` is degenerate where `q = 0`, and `i(X) (q ω) = d q` has no solution, so
  nondegeneracy is forced for the Hamiltonian field to exist;
* the constant map from the point, a zero-dimensional symplectic manifold, pulls `ω` back to the
  zero form, and carries `X_{φ^* q} = 0` to `0 ≠ X_q`, so surjectivity of `T φ` is forced in
  `IsStronglyNondegenerate.mfderiv_hamiltonianVectorField_pullback`.
-/

open Bundle DifferentialForm
open scoped Manifold ContDiff

noncomputable section

namespace HamiltonianFieldTest

section Module

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}

/-- On the trivial bundle the constants act as Mathlib's `𝕜`: no diamond. -/
example (c : 𝕜) (s : Cₛ^n⟮I; F, Bundle.Trivial M F⟯) :
    algebraMap 𝕜 C^n⟮I, M; 𝕜⟯ c • s = c • s :=
  ContMDiffSection.ext fun _ ↦ rfl

example : IsScalarTower 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; 𝕜, Bundle.Trivial M 𝕜⟯ :=
  inferInstance

/-- On the trivial line bundle the functions act by multiplication of values. -/
example (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; 𝕜, Bundle.Trivial M 𝕜⟯) (x : M) :
    (f • s) x = f x * s x :=
  rfl

/-- Mathlib's module of functions meets the module of sections along `zeroFormEquiv`, which is
linear over the functions. -/
example [IsManifold I 1 M] (f : C^n⟮I, M; 𝕜⟯) (σ : DifferentialForm (M := M) I F 0 n) :
    zeroFormEquiv I F (f • σ) = f • zeroFormEquiv I F σ :=
  ContMDiffMap.ext fun _ ↦ rfl

end Module

section Falsifiers

local notation "TR" => CotangentBundle 𝓘(ℝ, ℝ) ℝ
local notation "J" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)

/-- The base coordinate `q` of `T^*ℝ`, as a function. -/
def qFun : C^∞⟮J, TR; ℝ⟯ :=
  ⟨fun z ↦ z.proj, Bundle.contMDiff_proj _⟩

/-- The base coordinate `q` of `T^*ℝ`, as a `0`-form. -/
def q : DifferentialForm (M := TR) J ℝ 0 ∞ :=
  (zeroFormEquiv J ℝ).symm qFun

/-- The point `(0, 0)` of `T^*ℝ`. -/
def z₀ : TR :=
  ⟨0, 0⟩

/-- `d q (∂_q) = 1` at every point. -/
theorem extDerivₗ_q (z : TR) :
    extDerivₗ J ENat.coe_top_add_one.le q z ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))] = 1 :=
  (extDerivₗ_zeroForm_apply J ℝ ENat.coe_top_add_one.le q z ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))).trans
    (DFunLike.congr_fun (Bundle.hasMFDerivAt_proj z).mfderiv ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)))

/-- **Nondegeneracy is forced for the Hamiltonian field to exist**: `i(X) (q ω) = d q` has no
solution on `T^*ℝ`, since the left side vanishes where `q = 0` and `d q (∂_q) = 1`. -/
theorem not_exists_isHamiltonian :
    ¬ ∃ X : Cₛ^∞⟮J; ℝ × (ℝ →L[ℝ] ℝ), (TangentSpace J : TR → Type _)⟯,
      IsHamiltonian J ENat.coe_top_add_one.le (qFun • canonicalTwoForm 𝓘(ℝ, ℝ) ℝ) X q := by
  rintro ⟨X, hX⟩
  have h := congrArg (fun α : DifferentialForm (M := TR) J ℝ 1 ∞ ↦
    α z₀ ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))]) hX
  have h0 : interiorProduct J X (qFun • canonicalTwoForm 𝓘(ℝ, ℝ) ℝ) z₀
      ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))] = 0 :=
    zero_smul ℝ (canonicalTwoForm 𝓘(ℝ, ℝ) ℝ z₀
      (Matrix.vecCons (X z₀) ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))]))
  exact one_ne_zero ((extDerivₗ_q z₀).symm.trans (h.symm.trans h0))

/-- The point, modelled on the zero space. -/
local notation "P" => (Fin 0 → ℝ)

/-- The constant map from the point to `(0, 0)`. -/
def const₀ : C^∞⟮𝓘(ℝ, P), P; J, TR⟯ :=
  ContMDiffMap.const z₀

theorem isStronglyNondegenerate_zero :
    IsStronglyNondegenerate 𝓘(ℝ, P) (0 : DifferentialForm (M := P) 𝓘(ℝ, P) ℝ 2 ∞) :=
  IsNondegenerate.isStronglyNondegenerate fun _ v _ ↦ Subsingleton.elim (α := P) v 0

theorem strong_ω :
    IsStronglyNondegenerate J (canonicalTwoForm 𝓘(ℝ, ℝ) ℝ) :=
  (isNondegenerate_canonicalTwoForm 𝓘(ℝ, ℝ) ℝ).isStronglyNondegenerate

/-- The constant map pulls `ω` back to the symplectic form `0` of the point. -/
theorem pullbackₗ_const₀ :
    pullbackₗ (m := ∞) (p := ∞) le_rfl ENat.coe_top_add_one.le const₀
      (canonicalTwoForm 𝓘(ℝ, ℝ) ℝ) = 0 :=
  ContMDiffSection.ext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [Subsingleton.elim (α := Fin 2 → P) v 0]
    exact ContinuousAlternatingMap.map_zero _

/-- **Surjectivity of `T φ` is forced in naturality**: along the constant map, which pulls `ω`
back to the strongly nondegenerate `0`, `T φ (X_{φ^* q}) = 0` while `X_q ≠ 0`. -/
theorem mfderiv_hamiltonianVectorField_pullback_const₀_ne :
    mfderiv 𝓘(ℝ, P) J const₀ 0
        (isStronglyNondegenerate_zero.hamiltonianVectorField ENat.coe_top_add_one.le
          (pullbackₗ le_rfl ENat.coe_top_add_one.le const₀ q) 0) ≠
      strong_ω.hamiltonianVectorField ENat.coe_top_add_one.le q
        (const₀ 0) := by
  intro h
  have hc : mfderiv 𝓘(ℝ, P) J const₀ 0 = 0 := mfderiv_const
  rw [hc] at h
  have hX := congrArg (fun α : DifferentialForm (M := TR) J ℝ 1 ∞ ↦
    α z₀ ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))])
    (strong_ω.isHamiltonian_hamiltonianVectorField ENat.coe_top_add_one.le q)
  have hX0 : strong_ω.hamiltonianVectorField ENat.coe_top_add_one.le q z₀ = 0 :=
    h.symm.trans (zero_apply _)
  have h0 : interiorProduct J (strong_ω.hamiltonianVectorField ENat.coe_top_add_one.le q)
      (canonicalTwoForm 𝓘(ℝ, ℝ) ℝ) z₀ ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))] = 0 :=
    (congrArg (fun u ↦ ContinuousAlternatingMap.curryLeft (E := ℝ × (ℝ →L[ℝ] ℝ)) (F := ℝ)
      (canonicalTwoForm 𝓘(ℝ, ℝ) ℝ z₀) u ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))]) hX0).trans
      (ContinuousAlternatingMap.map_coord_zero (canonicalTwoForm 𝓘(ℝ, ℝ) ℝ z₀)
        (m := Matrix.vecCons 0 ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))]) 0 rfl)
  exact one_ne_zero ((extDerivₗ_q z₀).symm.trans (hX.symm.trans h0))

end Falsifiers

end HamiltonianFieldTest
