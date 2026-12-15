/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Polarization of symmetric multilinear forms

## Main statements

* `MultilinearMap.symmetrize_eq_iff` identifies equality after averaging with equality
  on the diagonal, including degree zero. Restriction to the span of a tuple removes
  every norm and dimension assumption on the source.
* `MultilinearMap.symmMulBilin` is multiplication by a quadratic form in the symmetric
  algebra, normalized so that diagonal evaluation is multiplicative.

The polarization identity is the top derivative of the homogeneous polynomial on the
coefficient space of the tuple, computed by
`ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal`.
-/

public noncomputable section

open Equiv

namespace MultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

/-- Multilinear maps on finite-dimensional normed spaces over a complete field are
continuous, by successive currying. -/
theorem continuous_of_finiteDimensional [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    (T : (Fin n → E) →ₘₗ[𝕜] F) : Continuous T := by
  induction n with
  | zero =>
    have h : ⇑T = fun _ ↦ T 0 := funext fun v ↦ congrArg T (Subsingleton.elim v 0)
    rw [h]
    exact continuous_const
  | succ n ih =>
    let L : E →ₗ[𝕜] E [×n]→L[𝕜] F :=
      { toFun := fun x ↦ ⟨T.curryLeft x, ih _⟩
        map_add' := fun x y ↦ by
          ext v
          exact DFunLike.congr_fun (map_add T.curryLeft x y) v
        map_smul' := fun c x ↦ by
          ext v
          exact DFunLike.congr_fun (map_smul T.curryLeft c x) v }
    let U : E [×n + 1]→L[𝕜] F :=
      ContinuousLinearMap.uncurryLeft (Ei := fun _ ↦ E) L.toContinuousLinearMap
    have hu : ⇑T = ⇑U := by
      funext v
      exact congrArg T (Fin.cons_self_tail v).symm
    rw [hu]
    exact U.cont

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- The normalized sum over all permutations of the arguments. -/
@[expose] def symmetrize (T : (Fin n → V) →ₘₗ[𝕜] F) : (Fin n → V) →ₘₗ[𝕜] F :=
  (n.factorial : 𝕜)⁻¹ • ∑ σ : Perm (Fin n), T.domDomCongr σ

/-- Evaluation of the Reynolds operator. -/
theorem symmetrize_apply (T : (Fin n → V) →ₘₗ[𝕜] F) (v : Fin n → V) :
    T.symmetrize v =
      (n.factorial : 𝕜)⁻¹ • ∑ σ : Perm (Fin n), T (fun i ↦ v (σ i)) := by
  rw [symmetrize, smul_apply, sum_apply]
  rfl

/-- The average is invariant under every permutation of the slots. -/
theorem domDomCongr_symmetrize (T : (Fin n → V) →ₘₗ[𝕜] F) (σ : Perm (Fin n)) :
    T.symmetrize.domDomCongr σ = T.symmetrize := by
  ext v
  rw [domDomCongr_apply, symmetrize_apply, symmetrize_apply]
  exact congrArg ((n.factorial : 𝕜)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)

variable [CharZero 𝕜]

/-- Averaging fixes every symmetric tensor. -/
theorem symmetrize_eq_self (T : (Fin n → V) →ₘₗ[𝕜] F)
    (h : ∀ σ : Perm (Fin n), T.domDomCongr σ = T) : T.symmetrize = T := by
  simp only [symmetrize, h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Diagonal evaluation ignores symmetrization. -/
@[simp] theorem symmetrize_diag (T : (Fin n → V) →ₘₗ[𝕜] F) (x : V) :
    T.symmetrize (fun _ ↦ x) = T (fun _ ↦ x) := by
  rw [symmetrize_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- **Polarization** on an arbitrary vector space. The polynomial on the diagonal
determines exactly the symmetric part of a tensor. -/
theorem symmetrize_eq_iff [CompleteSpace 𝕜] {T U : (Fin n → V) →ₘₗ[𝕜] F} :
    T.symmetrize = U.symmetrize ↔ ∀ x, T (fun _ ↦ x) = U (fun _ ↦ x) := by
  constructor
  · intro h x
    simpa only [symmetrize_diag] using DFunLike.congr_fun h (fun _ ↦ x)
  intro h
  ext v
  let L : (Fin n → 𝕜) →ₗ[𝕜] V := ∑ i, (LinearMap.proj i).smulRight (v i)
  let e : Fin n → Fin n → 𝕜 := fun i ↦ Pi.single i 1
  have he (i : Fin n) : L (e i) = v i := by
    simp [L, e, LinearMap.sum_apply, Pi.single_apply, ite_smul]
  let P (A : (Fin n → V) →ₘₗ[𝕜] F) : (Fin n → 𝕜) [×n]→L[𝕜] F :=
    ⟨A.compLinearMap (fun _ ↦ L), continuous_of_finiteDimensional _⟩
  have hp : (fun x ↦ P T fun _ ↦ x) = (fun x ↦ P U fun _ ↦ x) := funext fun x ↦ h (L x)
  have heq := congrArg (fun f ↦ iteratedFDeriv 𝕜 n f 0 e) hp
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal,
    ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal] at heq
  have hP (A : (Fin n → V) →ₘₗ[𝕜] F) (σ : Perm (Fin n)) :
      P A (fun i ↦ e (σ i)) = A (fun i ↦ v (σ i)) :=
    congrArg A (funext fun i ↦ he (σ i))
  simp only [hP] at heq
  rw [symmetrize_apply, symmetrize_apply, heq]

/-- Symmetric tensors agreeing on the diagonal coincide. -/
theorem ext_of_diagonal [CompleteSpace 𝕜] {T U : (Fin n → V) →ₘₗ[𝕜] F}
    (hT : ∀ σ : Perm (Fin n), T.domDomCongr σ = T)
    (hU : ∀ σ : Perm (Fin n), U.domDomCongr σ = U)
    (h : ∀ x, T (fun _ ↦ x) = U (fun _ ↦ x)) : T = U := by
  simpa only [symmetrize_eq_self T hT, symmetrize_eq_self U hU] using
    symmetrize_eq_iff.mpr h

omit [CharZero 𝕜] in
/-- Tensor product with a bilinear form, in the first two slots. -/
@[expose] def mulBilin (B : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜) (T : (Fin n → V) →ₘₗ[𝕜] 𝕜) :
    (Fin (n + 2) → V) →ₘₗ[𝕜] 𝕜 :=
  LinearMap.uncurryLeft (M := fun _ ↦ V)
    { toFun := fun u ↦ LinearMap.uncurryLeft (M := fun _ ↦ V) ((B u).smulRight T)
      map_add' := fun u v ↦ by ext w; simp [add_smul]
      map_smul' := fun c v ↦ by ext w; simp [mul_assoc] }

/-- Symmetric multiplication by a quadratic form. -/
@[expose] def symmMulBilin (B : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜) (T : (Fin n → V) →ₘₗ[𝕜] 𝕜) :
    (Fin (n + 2) → V) →ₘₗ[𝕜] 𝕜 :=
  (T.mulBilin B).symmetrize

/-- Evaluation of a symmetric product on a pure power. -/
@[simp] theorem symmMulBilin_diag (B : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜) (T : (Fin n → V) →ₘₗ[𝕜] 𝕜)
    (x : V) : T.symmMulBilin B (fun _ ↦ x) = B x x * T (fun _ ↦ x) := by
  rw [symmMulBilin, symmetrize_diag]
  rfl

section Cancellation

open Filter
open scoped Topology

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Diagonal evaluation is continuous on every affine line, even in a vector space
with no topology. -/
theorem continuous_diag_line (T : (Fin n → W) →ₘₗ[ℝ] ℝ) (v w : W) :
    Continuous (fun t : ℝ ↦ T (fun _ ↦ v + t • w)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] W :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have h := (T.compLinearMap (fun _ ↦ L)).continuous_of_finiteDimensional.comp
    (continuous_pi fun _ ↦ (continuous_const (y := (1 : ℝ))).prodMk (continuous_id' (X := ℝ)))
  simpa [Function.comp_def, L] using h

/-- Cancellation of a nonzero quadratic factor on symmetric forms. At a null vector
use both signs of a perturbation in a non-null direction. -/
theorem symmMulBilin_inj {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ∃ w, B w w ≠ 0)
    {T U : (Fin n → W) →ₘₗ[ℝ] ℝ}
    (hT : ∀ σ : Perm (Fin n), T.domDomCongr σ = T)
    (hU : ∀ σ : Perm (Fin n), U.domDomCongr σ = U)
    (h : T.symmMulBilin B = U.symmMulBilin B) : T = U := by
  obtain ⟨w, hw⟩ := hB
  have hz (x : W) (hne : T (fun _ ↦ x) ≠ U (fun _ ↦ x)) : B x x = 0 := by
    have e := DFunLike.congr_fun h (fun _ ↦ x)
    rw [symmMulBilin_diag, symmMulBilin_diag] at e
    exact by_contra fun hn ↦ hne (mul_left_cancel₀ hn e)
  apply ext_of_diagonal hT hU
  intro v
  by_contra hv
  have hp (u : W) : ∀ᶠ t : ℝ in 𝓝[≠] 0, B (v + t • u) (v + t • u) = 0 := by
    have hn := ((T.continuous_diag_line v u).continuousAt.ne_iff_eventually_ne
      (x := 0) (U.continuous_diag_line v u).continuousAt).mp (by simpa using hv)
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ hz _ ht
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (((hp w).and (hp (-w))).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0)).exists
  simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_eq_mul, hz v hv] at h₁ h₂
  exact (mul_ne_zero (pow_ne_zero 2 ht) hw) (by linarith)

end Cancellation

end MultilinearMap
