/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.AlgebraicCurvature
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.NormNum

/-!
# The scalar hypotheses of the Weyl decomposition are forced

`LinearMap.BilinForm.ricci_weyl` asks `n - 2 ≠ 0` and `2 (n - 1) ≠ 0`, and
`LinearMap.BilinForm.IsAlgebraicCurvature.eq_zero_of_ricci_eq_zero_of_finrank_eq_three` asks
`2 ≠ 0`. Each fails without its hypothesis, the others holding:

* `n = 2` over `ℚ` with the dot product: `B ⊙ B` keeps its Ricci form `2 B` as Weyl part
  (`WeylDecompositionTest.ricci_weyl_ne_zero_of_finrank_eq_two`); here `2 (n - 1) = 2`.
* `n = 1` over `ℚ` with `B x y = x y`: the tensor `T x y z = x y z` has Weyl part with Ricci form
  `B` (`WeylDecompositionTest.ricci_weyl_ne_zero_of_finrank_eq_one`); here `n - 2 = -1`.
* `n = 3` over `ZMod 2` with the dot product: the constant-curvature tensor
  `C x y z = B(y, z) x - B(x, z) y` is a nonzero algebraic curvature tensor with zero Ricci form
  `(n - 1) B = 2 B` (`WeylDecompositionTest.constCurv_B₃_ne_zero`, `ricci_constCurv_B₃`).
-/

@[expose] public section

open Module LinearMap LinearMap.BilinForm

namespace WeylDecompositionTest

section DimensionTwo

/-- The dot product on `ℚ²`. -/
noncomputable abbrev B₂ : LinearMap.BilinForm ℚ (Fin 2 → ℚ) := Matrix.toBilin' 1

theorem isSymm_B₂ : B₂.IsSymm := ⟨fun x y ↦ by simp [Matrix.toBilin'_apply', dotProduct_comm]⟩

theorem nondegenerate_B₂ : B₂.Nondegenerate :=
  nondegenerate_toBilin'_of_det_ne_zero' 1 (by simp)

theorem finrank_two : finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ

/-- **`n - 2 ≠ 0` is forced**: in dimension two the Weyl part of `B ⊙ B` is not Ricci-flat. -/
theorem ricci_weyl_ne_zero_of_finrank_eq_two :
    ricci (B₂.weyl nondegenerate_B₂ (B₂.kulkarniNomizu nondegenerate_B₂ B₂ B₂)) ≠ 0 := by
  have hP : B₂.schouten nondegenerate_B₂ (B₂.kulkarniNomizu nondegenerate_B₂ B₂ B₂) = 0 := by
    rw [schouten_apply, finrank_two]
    norm_num
  intro h
  rw [weyl_apply, ricci_sub, hP, map_zero, map_zero, ricci_kulkarniNomizu nondegenerate_B₂
    isSymm_B₂, contraction_self nondegenerate_B₂ isSymm_B₂, finrank_two] at h
  have h00 := congrArg (fun F : LinearMap.BilinForm ℚ (Fin 2 → ℚ) ↦
    F (Pi.single 0 1) (Pi.single 0 1)) h
  norm_num [Matrix.toBilin'_apply'] at h00

end DimensionTwo

section DimensionOne

/-- The product on `ℚ`. -/
noncomputable abbrev B₁ : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ

theorem isSymm_B₁ : B₁.IsSymm := ⟨fun x y ↦ mul_comm x y⟩

theorem nondegenerate_B₁ : B₁.Nondegenerate :=
  ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩

/-- The `(1, 3)`-tensor `T x y z = x y z` on `ℚ`. -/
noncomputable abbrev T₁ : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).compr₂ (LinearMap.mul ℚ ℚ)

theorem ricci_T₁ : ricci T₁ = B₁ := by
  ext
  have h : (T₁.flip 1).flip 1 = LinearMap.id := by
    ext
    simp
  rw [ricci_apply, h, LinearMap.trace_id, Module.finrank_self]
  simp

/-- **`2 (n - 1) ≠ 0` is forced**: in dimension one the Weyl part of `T x y z = x y z` has Ricci
form `B`. -/
theorem ricci_weyl_ne_zero_of_finrank_eq_one : ricci (B₁.weyl nondegenerate_B₁ T₁) ≠ 0 := by
  have hn : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hscal : B₁.scalarCurvature nondegenerate_B₁ T₁ = 1 := by
    rw [scalarCurvature_apply, ricci_T₁, contraction_self nondegenerate_B₁ isSymm_B₁, hn]
    norm_num
  have hP : B₁.schouten nondegenerate_B₁ T₁ = -B₁ := by
    rw [schouten_apply, hscal, ricci_T₁, hn]
    ext
    norm_num
  intro h
  rw [weyl_apply, ricci_sub, hP, ricci_kulkarniNomizu nondegenerate_B₁ isSymm_B₁, map_neg,
    contraction_self nondegenerate_B₁ isSymm_B₁, ricci_T₁, hn] at h
  have h11 := congrArg (fun F : LinearMap.BilinForm ℚ ℚ ↦ F 1 1) h
  norm_num at h11

end DimensionOne

section ConstantCurvature

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The constant-curvature tensor `C x y z = B(y, z) x - B(x, z) y` of a bilinear form. -/
noncomputable def constCurv (B : LinearMap.BilinForm K V) : V →ₗ[K] V →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K (fun x y ↦ (B y).smulRight x - (B x).smulRight y)
    (fun _ _ _ ↦ by ext; simp; module) (fun _ _ _ ↦ by ext; simp; module)
    (fun _ _ _ ↦ by ext; simp; module) (fun _ _ _ ↦ by ext; simp; module)

theorem constCurv_apply (B : LinearMap.BilinForm K V) (x y z : V) :
    constCurv B x y z = B y z • x - B x z • y :=
  rfl

theorem isAlgebraicCurvature_constCurv {B : LinearMap.BilinForm K V} (hs : B.IsSymm) :
    B.IsAlgebraicCurvature (constCurv B) where
  apply_self x := by
    ext
    simp [constCurv_apply]
  pair_swap x y z w := by
    simp only [constCurv_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hs.eq z y, hs.eq w x, hs.eq z x, hs.eq w y]
    ring
  bianchi x y z := by
    simp only [constCurv_apply]
    rw [hs.eq x y, hs.eq y z, hs.eq x z]
    module

/-- `Ric(C) = (n - 1) B`. -/
theorem ricci_constCurv [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hs : B.IsSymm) :
    ricci (constCurv B) = ((finrank K V : K) - 1) • B := by
  let b := Module.finBasis K V
  ext y z
  have hn : ∑ i, B (b i) (B.dualBasis hB b i) = finrank K V := by
    simpa [B.contraction_eq_sum hB b] using contraction_self hB hs
  rw [ricci_apply_eq_sum hB hs b]
  simp only [constCurv_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hn,
    sum_apply_mul_apply_dualBasis hB hs]
  ring

end ConstantCurvature

section CharacteristicTwo

/-- The dot product on `(ZMod 2)³`. -/
noncomputable abbrev B₃ : LinearMap.BilinForm (ZMod 2) (Fin 3 → ZMod 2) := Matrix.toBilin' 1

theorem isSymm_B₃ : B₃.IsSymm := ⟨fun x y ↦ by simp [Matrix.toBilin'_apply', dotProduct_comm]⟩

theorem nondegenerate_B₃ : B₃.Nondegenerate :=
  nondegenerate_toBilin'_of_det_ne_zero' 1 (by simp)

theorem constCurv_B₃_ne_zero : constCurv B₃ ≠ 0 := by
  intro h
  have h0 := congrArg (fun T ↦ T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1) 0) h
  simp [constCurv_apply, Matrix.toBilin'_apply'] at h0

/-- **`2 ≠ 0` is forced in dimension three**: the nonzero algebraic curvature tensor
`constCurv B₃` has zero Ricci form over `ZMod 2`. -/
theorem ricci_constCurv_B₃ : ricci (constCurv B₃) = 0 := by
  have h : ((finrank (ZMod 2) (Fin 3 → ZMod 2) : ℕ) : ZMod 2) - 1 = 0 := by
    rw [Module.finrank_fin_fun]
    decide
  rw [ricci_constCurv nondegenerate_B₃ isSymm_B₃, h, zero_smul]

end CharacteristicTwo

end WeylDecompositionTest
