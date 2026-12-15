/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Calculus.NullPolarization
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Collineation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Tensor
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Difference
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Semisimple

/-!
# Counterexamples to omitting hypotheses in the infinitesimal equations

The flat line distinguishes a total derivative from a differentiable field.
Two perturbations of flat connections separate torsion from nonmetricity.
These examples test deletion of a condition. They do not address weaker conditions
on the symmetric part of the connection or on a particular trajectory.
The Lorentz plane also admits a self-adjoint Jordan block.
On the real line the conformal tensor `x dx` detects the nullity restriction.
-/

public noncomputable section

open Bundle NormedSpace Filter Set CovariantDerivative PseudoRiemannian
open scoped Manifold Topology

namespace Counterexample.Killing

/-- For `c = 1` drop the negative direction, for `c = -1` drop the positive
direction in `MultilinearMap.exists_mulBilin_of_eq_zero_on_null`. A nonzero
multiple of the Euclidean square vanishes only at the origin and does not
divide the square of the first coordinate. -/
theorem null_divisibility_sign_required (c : ℝ) (hc : c ≠ 0) :
    ∃ (B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ)
      (T : (Fin 2 → ℝ × ℝ) →ₘₗ[ℝ] ℝ),
      (∃ e, B e e = c) ∧ (∀ x, B x x = 0 → T (fun _ ↦ x) = 0) ∧
        ¬ ∃ A : (Fin 0 → ℝ × ℝ) →ₘₗ[ℝ] ℝ, ∀ x, T (fun _ ↦ x) = B x x * A (fun _ ↦ x) := by
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  let Q := f.smulRight f
  let B := c • (Q + g.smulRight g)
  let U : (Fin 0 → ℝ × ℝ) →ₘₗ[ℝ] ℝ := MultilinearMap.constOfIsEmpty (RingHom.id ℝ) _ 1
  refine ⟨B, U.mulBilin Q, ⟨(1, 0), by simp [B, Q, f, g]⟩, ?_, ?_⟩
  · intro x hx
    have h : x.1 * x.1 + x.2 * x.2 = 0 := (mul_eq_zero.mp
      (hx : c * (x.1 * x.1 + x.2 * x.2) = 0)).resolve_left hc
    have hz : x.1 * x.1 = 0 := by
      nlinarith [mul_self_nonneg x.2]
    exact (congrArg (· * (1 : ℝ)) hz).trans (zero_mul _)
  rintro ⟨A, hA⟩
  have ha (x : ℝ × ℝ) : x.1 * x.1 * 1 =
      c * (x.1 * x.1 + x.2 * x.2) * A 0 := by
    have h := hA x
    rw [Subsingleton.elim (fun _ : Fin 0 ↦ x) 0] at h
    exact h
  have h₁ := ha (1, 0)
  have h₂ := ha (0, 1)
  simp only [zero_mul, zero_add, add_zero, mul_one] at h₁ h₂
  exact one_ne_zero (h₁.trans h₂.symm)

/-- The determinant and zero have the same diagonal. Over the reals this
isolates symmetry of the first tensor in `MultilinearMap.ext_of_diagonal`.
Exchanging the tensors isolates symmetry of the second. -/
theorem diagonal_symmetry_required {R : Type*} [CommRing R] [Nontrivial R] :
    let T := (Matrix.detRowAlternating : (Fin 2 → R) [⋀^Fin 2]→ₗ[R] R).toMultilinearMap
    (∀ σ : Equiv.Perm (Fin 2), (0 : (Fin 2 → Fin 2 → R) →ₘₗ[R] R).domDomCongr σ = 0) ∧
      (∀ v, T (fun _ ↦ v) = 0) ∧ T ≠ 0 := by
  let A := (Matrix.detRowAlternating : (Fin 2 → R) [⋀^Fin 2]→ₗ[R] R)
  refine ⟨fun _ ↦ rfl, fun v ↦ A.map_eq_zero_of_eq _ rfl (zero_ne_one : (0 : Fin 2) ≠ 1),
    fun h ↦ ?_⟩
  have he : Matrix.det (1 : Matrix (Fin 2) (Fin 2) R) = 0 :=
    DFunLike.congr_fun h (1 : Matrix (Fin 2) (Fin 2) R)
  exact one_ne_zero (Matrix.det_one.symm.trans he)

/-- Drop only cancellation of the factorial in
`MultilinearMap.ext_of_diagonal_of_factorial_smul_injective`. In characteristic
two the nonzero determinant is also symmetric. -/
theorem diagonal_factorial_required :
    ∃ T U : (Fin 2 → Fin 2 → ZMod 2) →ₘₗ[ZMod 2] ZMod 2,
      (∀ σ : Equiv.Perm (Fin 2), T.domDomCongr σ = T) ∧
      (∀ σ : Equiv.Perm (Fin 2), U.domDomCongr σ = U) ∧
      (∀ v, T (fun _ ↦ v) = U (fun _ ↦ v)) ∧ T ≠ U := by
  let A := (Matrix.detRowAlternating : (Fin 2 → ZMod 2) [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2)
  obtain ⟨h₀, hd, hn⟩ := diagonal_symmetry_required (R := ZMod 2)
  refine ⟨A.toMultilinearMap, 0, fun σ ↦ ?_, h₀, hd, hn⟩
  ext v
  have h := A.map_perm v σ
  have hz : ∀ z : ZMod 2, -z = z := by decide
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
    rw [he] at h <;> simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
      one_smul, hz] using! h

/-- Drop only the nonzero quadratic factor in `MultilinearMap.symmMulBilin_inj`.
Already in rank zero the zero form annihilates distinct symmetric tensors. -/
theorem symmMulBilin_factor_required :
    ∃ T U : (Fin 0 → ℝ) →ₘₗ[ℝ] ℝ,
      (∀ σ : Equiv.Perm (Fin 0), T.domDomCongr σ = T) ∧
      (∀ σ : Equiv.Perm (Fin 0), U.domDomCongr σ = U) ∧
      T.symmMulBilin 0 = U.symmMulBilin 0 ∧ T ≠ U := by
  let T : (Fin 0 → ℝ) →ₘₗ[ℝ] ℝ := MultilinearMap.constOfIsEmpty (RingHom.id ℝ) _ 1
  refine ⟨T, 0, fun _ ↦ rfl, fun _ ↦ rfl, ?_, fun h ↦ ?_⟩
  · apply MultilinearMap.symmetrize_eq_iff.mpr
    intro x
    simp
  · exact one_ne_zero (α := ℝ) (DFunLike.congr_fun h 0)


attribute [local instance] tangentPseudoInnerProductSpace

/-- The rational indicator. -/
def dirichlet (x : ℝ) : ℝ := by
  classical
  exact if x ∈ range ((↑) : ℚ → ℝ) then 1 else 0

/-- Both level sets meet every neighbourhood. -/
theorem dirichlet_discontinuous (x : ℝ) : ¬ ContinuousAt dirichlet x := by
  classical
  intro h
  by_cases hx : x ∈ range ((↑) : ℚ → ℝ)
  · have hn := h.eventually_ne (y := 0) (by simp [dirichlet, hx])
    obtain ⟨y, hy, hne⟩ := dense_irrational.inter_nhds_nonempty hn
    have hy' : y ∉ range ((↑) : ℚ → ℝ) := hy
    exact hne (ite_eq_right hy')
  · have hn := h.eventually_ne (y := 1) (by simp [dirichlet, hx])
    have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    obtain ⟨y, hy, hne⟩ := hd.inter_nhds_nonempty hn
    exact hne (ite_eq_left hy)

/-- The rational indicator as a vector field on the flat line. -/
def badField (x : ℝ) : TangentSpace 𝓘(ℝ) x :=
  (fromTangentSpace (𝕜 := ℝ) x).symm (dirichlet x)

/-- Dropping only differentiability from the right side of `isKilling_iff_cov`
admits the nowhere continuous rational indicator for the flat Levi-Civita connection. -/
theorem differentiability_required :
    (trivialTangent ℝ ℝ).IsPseudoMetricCompatible ∧ (trivialTangent ℝ ℝ).torsion = 0 ∧
    (∀ x (u v : TangentSpace 𝓘(ℝ) x),
      pseudoInner ℝ (trivialTangent ℝ ℝ badField x u) v +
        pseudoInner ℝ u (trivialTangent ℝ ℝ badField x v) = 0) ∧
    ¬ IsKilling 𝓘(ℝ) badField := by
  refine ⟨isPseudoMetricCompatible_trivialTangent, torsion_trivialTangent_eq_zero, ?_, ?_⟩
  · intro x u v
    have hd : ¬ DifferentiableAt ℝ dirichlet x :=
      fun h ↦ dirichlet_discontinuous x h.continuousAt
    have hz (w : TangentSpace 𝓘(ℝ) x) : trivialTangent ℝ ℝ badField x w = 0 := by
      rw [trivialTangent_apply]
      simp [badField, fderiv_zero_of_not_differentiableAt hd]
    simp [hz]
  · intro h
    have hd : DifferentiableAt ℝ dirichlet 0 :=
      TangentBundle.mdifferentiableAt_section_model_space_iff.mp (h.mdifferentiable 0)
    exact dirichlet_discontinuous 0 hd.continuousAt

/-- Dropping only differentiability from `IsOpen.exists_affine_of_fderiv_skew`
admits the rational indicator even for the usual nondegenerate pairing. -/
theorem affine_differentiability_required :
    let B := ContinuousLinearMap.mul ℝ ℝ
    let s := (Set.univ : Set ℝ)
    IsOpen s ∧ IsPreconnected s ∧ Function.Injective B ∧ ¬ DifferentiableOn ℝ dirichlet s ∧
      (∀ x ∈ s, ∀ v w, B (fderiv ℝ dirichlet x v) w + B (fderiv ℝ dirichlet x w) v = 0) ∧
      ¬ ∃ (A : ℝ →L[ℝ] ℝ) (b : ℝ), ∀ x ∈ s, dirichlet x = A x + b := by
  refine ⟨isOpen_univ, isPreconnected_univ, fun x y h ↦ ?_, fun h ↦ ?_, fun x _ v w ↦ ?_, ?_⟩
  · simpa using DFunLike.congr_fun h 1
  · exact dirichlet_discontinuous 0 ((differentiableOn_univ.mp h) 0).continuousAt
  · rw [fderiv_zero_of_not_differentiableAt
      (fun h ↦ dirichlet_discontinuous x h.continuousAt)]
    simp
  · rintro ⟨A, b, h⟩
    exact dirichlet_discontinuous 0 ((A.continuous.add continuous_const).continuousAt
      |>.congr (.of_forall fun x ↦ (h x (mem_univ _)).symm))

/-- Dropping only injectivity of the lowering map in
`IsOpen.exists_affine_of_fderiv_skew` lets the zero pairing hide a quadratic. -/
theorem injectivity_required :
    let B := (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    let f := fun x : ℝ ↦ x ^ 2
    let s := (Set.univ : Set ℝ)
    IsOpen s ∧ IsPreconnected s ∧ ¬ Function.Injective B ∧ DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, ∀ v w, B (fderiv ℝ f x v) w + B (fderiv ℝ f x w) v = 0) ∧
      ¬ ∃ (A : ℝ →L[ℝ] ℝ) (b : ℝ), ∀ x ∈ s, f x = A x + b := by
  refine ⟨isOpen_univ, isPreconnected_univ, fun h ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (h rfl),
    (differentiable_id.pow 2).differentiableOn, by simp, ?_⟩
  rintro ⟨A, b, he⟩
  have ha := he 0 (mem_univ _)
  have hb := he 1 (mem_univ _)
  have hc := he (-1) (mem_univ _)
  norm_num at ha hb hc
  linarith

/-- Dropping only preconnectedness in `IsOpen.exists_affine_of_fderiv_skew`
allows distinct translations on the two halves of the punctured line. -/
theorem preconnectedness_required :
    let B := ContinuousLinearMap.mul ℝ ℝ
    let f := fun x : ℝ ↦ if x < 0 then (0 : ℝ) else 1
    let s := ({0}ᶜ : Set ℝ)
    IsOpen s ∧ Function.Injective B ∧ DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, ∀ v w, B (fderiv ℝ f x v) w + B (fderiv ℝ f x w) v = 0) ∧
      ¬ IsPreconnected s ∧ ¬ ∃ (A : ℝ →L[ℝ] ℝ) (b : ℝ), ∀ x ∈ s, f x = A x + b := by
  let f := fun x : ℝ ↦ if x < 0 then (0 : ℝ) else 1
  let s := ({0}ᶜ : Set ℝ)
  have hi : Function.Injective (ContinuousLinearMap.mul ℝ ℝ) := by
    intro x y he
    simpa using DFunLike.congr_fun he 1
  have hd (x) (hx : x ∈ s) : HasFDerivAt (𝕜 := ℝ) f 0 x := by
    rcases lt_or_gt_of_ne (hx : x ≠ 0) with h | h
    · refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy using ite_eq_left hy
    · refine (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with y hy using ite_eq_right (not_lt.mpr (le_of_lt hy))
  refine ⟨isClosed_singleton.isOpen_compl, hi,
    fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · intro x hx v w
    rw [(hd x hx).fderiv]
    simp
  · intro h
    exact (by simp [s] : (0 : ℝ) ∉ s)
      (h.ordConnected.out (by simp [s] : (-1 : ℝ) ∈ s) (by simp [s] : (1 : ℝ) ∈ s)
        (by norm_num : (0 : ℝ) ∈ Icc (-1) 1))
  · rintro ⟨A, b, he⟩
    have ha := he 1 (by norm_num [s])
    have hb := he (-1) (by norm_num [s])
    have hc := he (1 + 1) (by norm_num [s])
    rw [map_add] at hc
    norm_num [f] at ha hb hc
    linarith

/-- Every constant translation is Killing for a constant metric of any signature. -/
theorem translation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V] (z : V) :
    IsKilling 𝓘(ℝ, V) (constField z) := by
  rw [isKilling_iff_cov isPseudoMetricCompatible_trivialTangent torsion_trivialTangent_eq_zero]
  refine ⟨fun x ↦ ?_, fun x u v ↦ by simp [trivialTangent_constField]⟩
  exact TangentBundle.mdifferentiableAt_section_model_space_iff.mpr (differentiableAt_const z)

/-- The connection on the flat line with constant Christoffel symbol one. -/
abbrev lineConnection :=
  (trivialTangent ℝ ℝ).addOneForm (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)

/-- Dropping only metric compatibility from `lieDerivativeMetric_eq_cov` fails.
The connection is torsion-free and the unit translation is Killing, but the
symmetrized connection expression is two. -/
theorem compatibility_required :
    let X := constField (1 : ℝ)
    let e := X 0
    IsKilling 𝓘(ℝ) X ∧ lineConnection.torsion = 0 ∧
      ¬ lineConnection.IsPseudoMetricCompatible ∧
      lieDerivativeMetric 𝓘(ℝ) X 0 e e = 0 ∧
      pseudoInner ℝ (lineConnection X 0 e) e + pseudoInner ℝ e (lineConnection X 0 e) = 2 := by
  let X := constField (1 : ℝ)
  have ht : lineConnection.torsion = 0 := by
    funext x
    exact ((trivialTangent ℝ ℝ).torsion_addOneForm_of_comm
      (A := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) (x := x)
      (fun u v ↦ @mul_comm ℝ _ v u)).trans
        (congrFun torsion_trivialTangent_eq_zero x)
  have hk := translation (1 : ℝ)
  have he : pseudoInner ℝ (lineConnection X 0 (X 0)) (X 0) +
      pseudoInner ℝ (X 0) (lineConnection X 0 (X 0)) = 2 := by
    rw [trivialTangent_addOneForm_const_constField]
    suffices pseudoInner ℝ ((1 : ℝ) * 1) (1 : ℝ) + pseudoInner ℝ (1 : ℝ) ((1 : ℝ) * 1) = 2
      from this
    norm_num
  refine ⟨hk, ht, ?_, by rw [hk.2]; rfl, he⟩
  intro hm
  have h := (isKilling_iff_cov hm ht).mp hk
  exact two_ne_zero (he.symm.trans (h.2 0 (X 0) (X 0)))

open PseudoInnerProductSpace in
/-- A constant covector paired nontrivially with the acceleration of a coordinate
line cannot be Killing for the perturbed connection. -/
theorem not_isKillingTensor_const_of_pair_ne_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]
    (A : V →L[ℝ] V →L[ℝ] V) (z v : V) (h : pseudoInner ℝ z (A v v) ≠ 0) :
    ¬ ((trivialTangent ℝ V).addOneForm (fun _ ↦ A)).IsKillingTensor
      (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _ (0 : Fin 1)
        (pseudoInnerSL (𝕜 := ℝ) (constField z y)).toLinearMap) := by
  intro hk
  let cov := (trivialTangent ℝ V).addOneForm (fun _ ↦ A)
  let α := fun y ↦ pseudoInnerSL (𝕜 := ℝ) (constField z y)
  have hz := (isKillingTensor_iff_diagonal.mp hk).2.2 0 (constField v 0)
  have hα := ((translation z).mdifferentiable 0).pseudoInnerSL_bundle
  rw [cov.tensor_one_eq_homBundle] at hz
  have he : cov.homBundle (trivial 𝓘(ℝ, V) V ℝ) α 0 (constField v 0) (constField v 0) = 0 := hz
  have hc : (fun y ↦ α y (constField v y)) = fun _ ↦ pseudoInner ℝ z v := rfl
  rw [cov.homBundle_apply _ hα ((translation v).mdifferentiable 0), trivial_apply, hc,
    mvfderiv_const, zero_apply, zero_sub, neg_eq_zero] at he
  unfold cov at he
  rw [trivialTangent_addOneForm_const_constField] at he
  exact h he

open PseudoInnerProductSpace in
/-- Drop only metric compatibility in `isKillingTensor_one_iff_isKilling_sharpL`.
The dual of the unit translation fails the tensor equation for the torsion-free line
connection. -/
theorem rank_one_compatibility_required :
    let α := fun y ↦ pseudoInnerSL (𝕜 := ℝ) (constField (1 : ℝ) y)
    lineConnection.torsion = 0 ∧ ¬ lineConnection.IsPseudoMetricCompatible ∧
      IsKilling 𝓘(ℝ) (fun y ↦ sharpL (TangentSpace 𝓘(ℝ) y) (α y)) ∧
      ¬ lineConnection.IsKillingTensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ)
        _ _ (0 : Fin 1) (α y).toLinearMap) := by
  intro α
  refine ⟨compatibility_required.2.1, compatibility_required.2.2.1, ?_,
    not_isKillingTensor_const_of_pair_ne_zero (ContinuousLinearMap.mul ℝ ℝ) 1 1 (by simp)⟩
  simpa only [α, sharpL_pseudoInnerSL] using translation (1 : ℝ)

section Hom

open VectorField

local notation "U" => constField (1 : ℝ)
local notation "D" => lineConnection
local notation "S" => trivial 𝓘(ℝ) ℝ ℝ

/-- The order zero correction on the unit field is one. -/
theorem lieEnd_unit : (D).lieEnd U 0 (U 0) = U 0 := by
  have hU := (translation (1 : ℝ)).mdifferentiable 0
  rw [lieEnd_apply _ hU hU, mlieBracket_constField, sub_zero,
    trivialTangent_addOneForm_const_constField]
  exact congrArg (fun z : ℝ ↦ constField z 0) (one_mul 1)

/-- On the line with Christoffel symbol one, the connection term on the repeated
unit vector counts the slots. The derivative of the discontinuous component defaults
to zero. This falsifies deletion of differentiability in `tensor_apply` for positive rank. -/
theorem tensor_dirichlet {n : ℕ}
    (T : Π y : ℝ, (Fin n → TangentSpace 𝓘(ℝ) y) →ₘₗ[ℝ] ℝ)
    (ht : ∀ y, T y (fun _ ↦ U y) = dirichlet y) :
    ¬ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ [×n]→L[ℝ] ℝ)
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (0 : ℝ)).tensorCoordinates T) 0 ∧
    (D).tensor T 0 = 0 ∧
    (let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (0 : ℝ)
     mvfderiv 𝓘(ℝ) (e.tensorCoordinates T) 0 (U 0) (fun _ ↦ 1) -
       ∑ i : Fin n, T 0 (Function.update (fun _ ↦ U 0) i
         (localConnectionForm 𝓘(ℝ) e (D).isCovariantDerivativeOn 0 (U 0) (U 0))) = -(n : ℝ)) ∧
    lieDerivativeTensor 𝓘(ℝ) U T 0 (fun _ ↦ U 0) = 0 := by
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (0 : ℝ)
  have hw : (fun y ↦ e.symmL ℝ y 1) = U := by
    funext y
    simp only [e, TangentBundle.symmL_model_space]
    rfl
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) ℝ (fun _ ↦ 1)
  have he : L ∘ e.tensorCoordinates T = dirichlet := by
    funext y
    suffices T y (fun _ ↦ e.symmL ℝ y 1) = dirichlet y from this
    exact (congrArg (fun w : Π y : ℝ, TangentSpace 𝓘(ℝ) y ↦ T y (fun _ ↦ w y)) hw).trans (ht y)
  have hd : ¬ DifferentiableAt ℝ (e.tensorCoordinates T) 0 := by
    intro h
    apply dirichlet_discontinuous 0
    rw [← he]
    exact L.continuous.continuousAt.comp h.continuousAt
  have h₀ : dirichlet 0 = 1 := by simp [dirichlet]
  have hΓ : localConnectionForm 𝓘(ℝ) e (D).isCovariantDerivativeOn 0 (U 0) (U 0) = U 0 := by
    have h := localConnectionForm_symmL 𝓘(ℝ) e (D).isCovariantDerivativeOn
      (FiberBundle.mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (0 : ℝ)) 1
    rw [hw, congrFun hw 0] at h
    rw [h, trivialTangent_addOneForm_const_constField]
    exact congrArg (fun z : ℝ ↦ constField z 0) (one_mul 1)
  have hn : ¬ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ [×n]→L[ℝ] ℝ) (e.tensorCoordinates T) 0 :=
    fun h ↦ hd (mdifferentiableAt_iff_differentiableAt.mp h)
  refine ⟨hn, (D).tensor_eq_zero_of_not_mdifferentiableAt e
    (FiberBundle.mem_baseSet_trivializationAt ..) hn, ?_, ?_⟩
  · dsimp only
    rw [mvfderiv_eq_fderiv, fderiv_zero_of_not_differentiableAt hd]
    unfold e at hΓ
    simp [hΓ, ht, h₀]
  · have hb : frameBracket 𝓘(ℝ) U 0 (U 0) = 0 := by
      rw [(D).frameBracket_eq ((translation (1 : ℝ)).mdifferentiable 0), hΓ, lieEnd_unit,
        sub_self]
    unfold e at hd
    simp only [lieDerivativeTensor, mvfderiv_eq_fderiv, fderiv_zero_of_not_differentiableAt hd,
      sub_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.sumInserts_apply,
      hb]
    rw [Finset.sum_eq_zero (fun i _ ↦ (T 0).map_coord_zero i (Function.update_self ..))]
    simp

/-- Drop only differentiability of the one-form in
`lieDerivativeTensor_one_eq_lieHom`. The differentiating field is constant. -/
theorem covector_differentiability_required :
    let α := fun y : ℝ ↦ dirichlet y • (fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap
    let T := fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _ (0 : Fin 1)
      (α y).toLinearMap
    MDiffAt (T% U) 0 ∧
      ¬ MDiffAt (fun y ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ) y (α y)) 0 ∧
      (D).tensor T 0 (U 0) (fun _ ↦ U 0) = (D).homBundle S α 0 (U 0) (U 0) ∧
      lieDerivativeTensor 𝓘(ℝ) U T 0 (fun _ ↦ U 0) ≠
        (D).lieHom S α 0 (U 0) ((D).lieEnd U 0) 0 (U 0) := by
  intro α T
  have h := tensor_dirichlet T (fun y ↦ mul_one (dirichlet y))
  have hn := mt mdifferentiableAt_tensorCoordinates_one_iff.mpr h.1
  have hD : (D).homBundle S α 0 (U 0) = 0 := by
    simp [homBundle, IsCovariantDerivativeOn.homBundleAt, hn]
  have hU := (translation (1 : ℝ)).mdifferentiable 0
  refine ⟨hU, hn, by simp [h.2.1, hD], ?_⟩
  have h₀ : α 0 (U 0) = 1 := (mul_one (dirichlet 0)).trans (by simp [dirichlet])
  simp [h.2.2.2, lieHom, hD, ContinuousLinearMap.homEnd, lieEnd_unit, h₀]

/-- Drop only differentiability of the bilinear field in
`lieDerivativeTensor_two_eq_lieHom`. Both slots contribute to the discrepancy. -/
theorem bilinear_differentiability_required :
    let B : Π y : ℝ, TangentSpace 𝓘(ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ :=
      fun y ↦ dirichlet y • ContinuousLinearMap.mul ℝ ℝ
    let T := fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂
    MDiffAt (T% U) 0 ∧
      ¬ MDiffAt (fun y ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace 𝓘(ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ) y (B y)) 0 ∧
      (D).tensor T 0 (U 0) (fun _ ↦ U 0) = (D).homBundle ((D).homBundle S) B 0 (U 0) (U 0) (U 0) ∧
      lieDerivativeTensor 𝓘(ℝ) U T 0 (fun _ ↦ U 0) ≠
        (D).lieHom ((D).homBundle S) B 0 (U 0) ((D).lieEnd U 0)
          (((D).lieEnd U 0).homEnd 0) (U 0) (U 0) := by
  intro B T
  have he (y : ℝ) : B y (U y) (U y) = dirichlet y := by
    suffices dirichlet y * (1 * 1) = dirichlet y from this
    simp
  have h := tensor_dirichlet T he
  have hn := mt mdifferentiableAt_tensorCoordinates_two_iff.mpr h.1
  have hD : (D).homBundle ((D).homBundle S) B 0 (U 0) = 0 := by
    simp [homBundle, IsCovariantDerivativeOn.homBundleAt, hn]
  refine ⟨(translation (1 : ℝ)).mdifferentiable 0, hn, by norm_num [h.2.1, hD], ?_⟩
  have h₀ : B 0 (U 0) (U 0) = 1 := (he 0).trans (by simp [dirichlet])
  norm_num [h.2.2.2, lieHom, hD, ContinuousLinearMap.homEnd, lieEnd_unit, h₀]

/-- A connection may take arbitrary values on a field at a point where it is
not differentiable. Prescribe its value there while keeping ordinary differentiation
on every differentiable field. -/
theorem exists_connection_of_not_mdifferentiableAt
    {X : Π y : ℝ, TangentSpace 𝓘(ℝ) y} (hn : ¬ MDiffAt (T% X) 0)
    (A : ℝ →L[ℝ] ℝ) :
    ∃ c : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type),
      c X 0 = A ∧ ∀ Y, MDiffAt (T% Y) 0 → c Y 0 = trivialTangent ℝ ℝ Y 0 := by
  classical
  let c := fun (Y : Π y : ℝ, TangentSpace 𝓘(ℝ) y) y ↦
    if MDiffAt (T% Y) y then trivialTangent ℝ ℝ Y y else A
  have hd {Y : Π y : ℝ, TangentSpace 𝓘(ℝ) y} {y : ℝ} (hY : MDiffAt (T% Y) y) :
      c Y y = trivialTangent ℝ ℝ Y y := ite_eq_left hY
  have hc : IsCovariantDerivativeOn ℝ c univ := by
    have h := (trivialTangent ℝ ℝ).isCovariantDerivativeOnUniv
    constructor
    · intro Y Z y hY hZ hy
      rw [hd (mdifferentiableAt_add_section hY hZ), hd hY, hd hZ]
      exact h.add hY hZ hy
    · intro Y f y hY hf hy
      rw [hd (hf.smul_section hY), hd hY]
      exact h.leibniz hY hf hy
  exact ⟨⟨c, hc⟩, ite_eq_right hn, fun _ h ↦ hd h⟩

open PseudoInnerProductSpace in
/-- Dropping only differentiability of the acting field in
`lieDerivativeTensor_one_eq_lieHom`, `lieDerivativeTensor_two_eq_lieHom` and
`lieHom_pseudoInnerSL` fails even for a constant one-form and the Euclidean metric. -/
theorem acting_field_differentiability_required :
    let α := fun y ↦ pseudoInnerSL (𝕜 := ℝ) (U y)
    let B := fun y : ℝ ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ) y)
    let T := fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _ (0 : Fin 1)
      (α y).toLinearMap
    ¬ MDiffAt (T% badField) 0 ∧
      MDiffAt (fun y ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ) y (α y)) 0 ∧
      MDiffAt (fun y ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace 𝓘(ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ) y (B y)) 0 ∧
      ∃ c : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type),
        lieDerivativeTensor 𝓘(ℝ) badField T 0 (fun _ ↦ U 0) ≠
          c.lieHom S α 0 (badField 0) (c.lieEnd badField 0) 0 (U 0) ∧
        lieDerivativeMetric 𝓘(ℝ) badField 0 (U 0) (U 0) ≠
          c.lieHom (c.homBundle S) B 0 (badField 0) (c.lieEnd badField 0)
            ((c.lieEnd badField 0).homEnd 0) (U 0) (U 0) := by
  intro α B T
  have hn : ¬ MDiffAt (T% badField) 0 := by
    intro h
    have hd : DifferentiableAt ℝ dirichlet 0 :=
      TangentBundle.mdifferentiableAt_section_model_space_iff.mp h
    exact dirichlet_discontinuous 0 hd.continuousAt
  have hU := (translation (1 : ℝ)).mdifferentiable 0
  have hα := hU.pseudoInnerSL_bundle
  have hB := mdifferentiableAt_pseudoInnerSL (I := 𝓘(ℝ)) (0 : ℝ)
  let a := lieDerivativeTensor 𝓘(ℝ) badField T 0 (fun _ ↦ U 0)
  let b := lieDerivativeMetric 𝓘(ℝ) badField 0 (U 0) (U 0)
  let r := |a| + |b| + 1
  obtain ⟨c, hc, h⟩ := exists_connection_of_not_mdifferentiableAt hn
    (ContinuousLinearMap.mul ℝ ℝ r)
  refine ⟨hn, hα, hB, c, ?_⟩
  have h₀ : badField 0 = U 0 := congrArg (fun z : ℝ ↦ constField z 0)
    (by simp [dirichlet] : dirichlet 0 = 1)
  have he : c.lieEnd badField 0 (U 0) = constField r 0 := by
    rw [lieEnd, add_apply, h₀, c.torsion_apply hU hU, mlieBracket_constField, sub_self,
      sub_zero, add_zero, hc]
    exact mul_one r
  have hz : c U 0 = 0 := (h U hU).trans (trivialTangent_constField ..)
  have hp : (fun y ↦ α y (U y)) = fun _ ↦ pseudoInner ℝ (1 : ℝ) 1 := rfl
  have hq : (fun y ↦ B y (U y) (U y)) = fun _ ↦ pseudoInner ℝ (1 : ℝ) 1 := rfl
  have hu : α 0 (constField r 0) = r := by
    suffices pseudoInner ℝ (1 : ℝ) r = r from this
    simp
  have hv : B 0 (constField r 0) (U 0) = r := by
    suffices pseudoInner ℝ r (1 : ℝ) = r from this
    simp
  have hw : B 0 (U 0) (constField r 0) = r := hu
  rw [lieHom, sub_apply, c.homBundle_apply S hα hU, trivial_apply, hp,
    lieHom, sub_apply, sub_apply, c.homBundle_homBundle_apply c S hB hU hU, trivial_apply, hq]
  simp only [ContinuousLinearMap.homEnd, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, sub_apply,
    mvfderiv_const, hz, zero_apply, map_zero, he, hu, hv, hw]
  suffices a ≠ 0 - 0 - (0 - r) ∧ b ≠ 0 - 0 - 0 - (0 - r - r) from this
  unfold r
  constructor <;> linarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]

end Hom

section Dilation

/-- The covector dual to the Euler field on the flat line. -/
def dilation (x : ℝ) : (Fin 1 → TangentSpace 𝓘(ℝ) x) →ₘₗ[ℝ] ℝ :=
  MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _ 0
    (x • (fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv.toLinearMap)

/-- The normalized symmetrized derivative of `x dx` is the Euclidean metric. -/
theorem dilation_conformal :
    (trivialTangent ℝ ℝ).IsConformalKillingTensorWith dilation
      (fun x ↦ MultilinearMap.constOfIsEmpty (RingHom.id ℝ)
        (fun _ ↦ TangentSpace 𝓘(ℝ) x) 1) := by
  let L : ℝ [×1]→L[ℝ] ℝ :=
    ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)
  have hd (x : ℝ) : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ [×1]→L[ℝ] ℝ)
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x).tensorCoordinates dilation) x := by
    have he : (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x).tensorCoordinates dilation =
        fun y ↦ y • L := by
      funext y
      apply ContinuousMultilinearMap.ext
      intro v
      simp only [Trivialization.tensorCoordinates, TangentBundle.symmL_model_space]
      rfl
    rw [he]
    exact mdifferentiableAt_iff_differentiableAt.mpr
      ((ContinuousLinearMap.id ℝ ℝ).smulRight L).differentiableAt
  refine isConformalKillingTensorWith_iff_diagonal.mpr ⟨hd, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro x σ
    have he : σ = 1 := Equiv.ext fun i ↦ Fin.ext (by omega)
    rw [he]
    rfl
  intro x v
  let a := fromTangentSpace (𝕜 := ℝ) x v
  have hw (i : Fin 1) : MDiffAt (T% (constField a)) x :=
    (translation a).mdifferentiable x
  have he := (trivialTangent ℝ ℝ).tensor_apply_section
    (w := fun _ ↦ constField a) (hd x) hw v
  have hf : (fun y ↦ dilation y (fun _ ↦ constField a y)) =
      ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight a) := rfl
  have h₀ : (fun _ : Fin 1 ↦ constField a x) = fun _ ↦ v := rfl
  rw [h₀, hf, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at he
  rw [he]
  have hz : dilation x (Function.update (fun _ ↦ v) (0 : Fin 1) 0) = 0 :=
    (dilation x).map_coord_zero 0 (Function.update_self ..)
  simp only [trivialTangent_constField, zero_apply, Fin.sum_univ_one, hz, sub_zero,
    MultilinearMap.constOfIsEmpty_apply, Function.const_apply, mul_one]
  suffices a * a = pseudoInner ℝ a a from this
  simp [pow_two]

/-- Dropping only nullity in `IsConformalKillingTensorWith.eq_of_isGeodesicOn`
fails already on the flat line. Use the converse to obtain a geodesic witnessing failure. -/
theorem nullity_required :
    ∃ (γ : ℝ → ℝ) (s : Set ℝ), (trivialTangent ℝ ℝ).IsGeodesicOn γ s ∧ IsPreconnected s ∧
      ∃ a ∈ s, ∃ b ∈ s, dilation (γ a) (fun _ ↦ (velocityWithin 𝓘(ℝ) γ s a).2) ≠
        dilation (γ b) (fun _ ↦ (velocityWithin 𝓘(ℝ) γ s b).2) := by
  by_contra! h
  have hc := dilation_conformal
  have hk : (trivialTangent ℝ ℝ).IsKillingTensor dilation :=
    (isKillingTensor_iff_conserved hc.1 hc.2.1).mpr h
  have ha := hc.unique (isConformalKillingTensorWith_zero.mpr hk)
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (DFunLike.congr_fun (congrFun ha 0) 0)

end Dilation

section Plane

attribute [local instance] PseudoInnerProductSpace.prodDiff
local notation "P" => ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)

/-- The infinitesimal boost `(x,y) ↦ (y,x)` multiplied by the first
coordinate of the differentiating direction. -/
def boost : P →L[ℝ] P →L[ℝ] P :=
  (ContinuousLinearMap.smulRightL ℝ P P (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The boost is skew for the Lorentz metric in every direction. -/
theorem boost_skew (v w u : P) :
    pseudoInner ℝ (boost v u) w + pseudoInner ℝ v (boost w u) = 0 := by
  simp [boost, PseudoInnerProductSpace.prodDiff_pseudoInner]
  ring

open VectorField in
/-- Dilation detects the constant perturbation of a flat connection.
In the library's order the section slot of the perturbation comes first. -/
theorem lieDerivativeConnection_dilation {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : W →L[ℝ] W →L[ℝ] W) (x u v : W) :
    let X : Π y : W, TangentSpace 𝓘(ℝ, W) y := fun y ↦ constField y y
    ((trivialTangent ℝ W).addOneForm fun _ ↦ A).lieDerivativeConnection X x
      (constField u x) (constField v x) = constField (A v u) x := by
  intro X
  have hx : CMDiff 2 (T% X) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_id (𝕜 := ℝ) (E := W))
  have hc (z : W) : CMDiff 2 (T% (constField z)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const (c := z) (𝕜 := ℝ) (E := W))
  have hb (z : W) : mlieBracket 𝓘(ℝ, W) X (constField z) = constField (-z) := by
    funext y
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    suffices lieBracketWithin ℝ (id : W → W) (fun _ ↦ z) Set.univ y = -z from this
    rw [lieBracketWithin_univ]
    suffices fderiv ℝ (fun _ : W ↦ z) y y - fderiv ℝ id y z = -z from this
    simp
  rw [lieDerivativeConnection_apply (hx x) ((hc u x).mdifferentiableAt two_ne_zero) (hc v x),
    trivialTangent_addOneForm_const_constField_comp, hb, hb, hb,
    trivialTangent_addOneForm_const_constField, trivialTangent_addOneForm_const_constField]
  suffices -(A v u) - A v (-u) - A (-v) u = A v u from this
  simp

/-- Drop only symmetry of the Lie derivative from
`isProjectiveWith_iff_geodesics_and_symm`. Dilation preserves even the
affine parameters to first order, but the alternating perturbation excludes
every pure-trace one-form. -/
theorem projective_symmetry_required :
    let A := boost - boost.flip
    let D := (trivialTangent ℝ P).addOneForm fun _ ↦ A
    let X : Π y : P, TangentSpace J y := fun y ↦ constField y y
    D.IsProjectiveOnGeodesicsWith X 0 ∧ ∀ α, ¬ D.IsProjectiveWith X α := by
  intro A D X
  have he (x u v : P) :
      D.lieDerivativeConnection X x (constField u x) (constField v x) = constField (A v u) x :=
    lieDerivativeConnection_dilation A x u v
  constructor
  · rw [isProjectiveOnGeodesicsWith_zero]
    refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr
      (contDiff_id (𝕜 := ℝ) (E := P)), fun x v ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
    exact (he x v v).trans (by simp [A, constField])
  intro α h
  let u : P := (1, 0)
  let v : P := (0, 1)
  have hs := (isProjectiveWith_iff_geodesics_and_symm.mp h).2 0 (constField u 0) (constField v 0)
  rw [he, he] at hs
  have h₁ : (A v u).1 = (A u v).1 := congrArg (fun w : TangentSpace J (0 : P) ↦
    (fromTangentSpace (𝕜 := ℝ) 0 w).1) hs
  norm_num [A, boost, u, v] at h₁

/-- A metric connection with torsion on the Lorentz plane. -/
abbrev planeConnection := (trivialTangent ℝ P).addOneForm fun _ ↦ boost

/-- The skew endomorphism term preserves metric compatibility. -/
theorem plane_compatible : planeConnection.IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have h := isPseudoMetricCompatible_trivialTangent.mvfderiv_inner_eq X hσ hτ
  have hs : pseudoInner ℝ (@id (TangentSpace J x) (boost (σ x) (X x))) (τ x) +
      pseudoInner ℝ (σ x) (@id (TangentSpace J x) (boost (τ x) (X x))) = 0 :=
    boost_skew (σ x) (τ x) (X x)
  simp only [trivialTangent_addOneForm_const_apply, planeConnection, pseudoInner_add_left,
    pseudoInner_add_right]
  linarith

/-- Dropping only torsion-freeness from `lieDerivativeMetric_eq_cov` fails.
The metric-compatible boost connection gives a nonzero symmetrized derivative
for the second coordinate translation. -/
theorem torsion_required :
    let X := constField ((0, 1) : P)
    let e := constField ((1, 0) : P) 0
    IsKilling J X ∧ planeConnection.IsPseudoMetricCompatible ∧ planeConnection.torsion ≠ 0 ∧
      lieDerivativeMetric J X 0 e e = 0 ∧
      pseudoInner ℝ (planeConnection X 0 e) e + pseudoInner ℝ e (planeConnection X 0 e) = 2 := by
  let X := constField ((0, 1) : P)
  let e := constField ((1, 0) : P) 0
  have hk := translation ((0, 1) : P)
  have he : pseudoInner ℝ (planeConnection X 0 e) e +
      pseudoInner ℝ e (planeConnection X 0 e) = 2 := by
    rw [trivialTangent_addOneForm_const_constField]
    suffices pseudoInner ℝ (boost (0, 1) (1, 0)) ((1, 0) : P) +
        pseudoInner ℝ ((1, 0) : P) (boost (0, 1) (1, 0)) = 2 from this
    norm_num [boost, PseudoInnerProductSpace.prodDiff_pseudoInner]
  refine ⟨hk, plane_compatible, ?_, by rw [hk.2]; rfl, he⟩
  intro ht
  have h := (isKilling_iff_cov plane_compatible ht).mp hk
  exact two_ne_zero (he.symm.trans (h.2 0 e e))

open PseudoInnerProductSpace in
/-- Drop only torsion-freeness in `isKillingTensor_one_iff_isKilling_sharpL`. The
boost connection preserves the metric but the dual translation is not Killing for it. -/
theorem rank_one_torsion_required :
    let α := fun y ↦ pseudoInnerSL (𝕜 := ℝ) (constField ((0, 1) : P) y)
    planeConnection.IsPseudoMetricCompatible ∧ planeConnection.torsion ≠ 0 ∧
      IsKilling J (fun y ↦ sharpL (TangentSpace J y) (α y)) ∧
      ¬ planeConnection.IsKillingTensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ)
        _ _ (0 : Fin 1) (α y).toLinearMap) := by
  intro α
  refine ⟨plane_compatible, torsion_required.2.2.1, ?_,
    not_isKillingTensor_const_of_pair_ne_zero boost (0, 1) (1, 0)
      (by norm_num [boost, prodDiff_pseudoInner])⟩
  simpa only [α, sharpL_pseudoInnerSL] using translation ((0, 1) : P)

/-- The null vector `k = (1,1)` gives the endomorphism `k ⊗ k♭`. -/
def jordan : Module.End ℝ P :=
  (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).smulRight (1, 1)

/-- Dropping only positivity from `LinearMap.IsSymmetric.isFinitelySemisimple`
fails for the self-adjointness equation of a nondegenerate symmetric real form.
The nonzero square-zero map already fails semisimplicity in dimension two. -/
theorem positivity_required :
    (PseudoInnerProductSpace.metricForm (V := P)).IsSelfAdjoint jordan ∧
      jordan ^ 2 = 0 ∧ jordan ≠ 0 ∧ ¬ jordan.IsSemisimple ∧ ¬ jordan.IsFinitelySemisimple := by
  have hn : jordan ^ 2 = 0 := by
    apply LinearMap.ext
    intro x
    simp [pow_two, jordan]
  have hne : jordan ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h ((1, 0) : P)
    simp [jordan] at he
  have hs : ¬ jordan.IsSemisimple :=
    fun h ↦ hne (Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨2, hn⟩ h)
  refine ⟨?_, hn, hne, hs, fun h ↦ hs (Module.End.isFinitelySemisimple_iff_isSemisimple.mp h)⟩
  intro u v
  rw [PseudoInnerProductSpace.metricForm_apply, PseudoInnerProductSpace.metricForm_apply]
  simp [jordan, PseudoInnerProductSpace.prodDiff_pseudoInner]
  ring

end Plane

section Point

local notation "O" => EuclideanSpace ℝ (Fin 0)
local notation "J₀" => 𝓘(ℝ, O)

/-- Dropping only nontriviality in `IsConformalKillingTensorWith.unique` fails
in rank one on a point. Every scalar is an associated tensor of the zero covector. -/
theorem nontriviality_required :
    ∃ (L : Π x : O, (Fin 1 → TangentSpace J₀ x) →ₘₗ[ℝ] ℝ)
      (A B : Π x : O, (Fin 0 → TangentSpace J₀ x) →ₘₗ[ℝ] ℝ),
      (trivialTangent ℝ O).IsConformalKillingTensorWith L A ∧
      (trivialTangent ℝ O).IsConformalKillingTensorWith L B ∧ A ≠ B := by
  let L : Π x : O, (Fin 1 → TangentSpace J₀ x) →ₘₗ[ℝ] ℝ := 0
  let A (c : ℝ) (x : O) : (Fin 0 → TangentSpace J₀ x) →ₘₗ[ℝ] ℝ :=
    MultilinearMap.constOfIsEmpty (RingHom.id ℝ) (fun _ ↦ TangentSpace J₀ x) c
  have h (c : ℝ) : (trivialTangent ℝ O).IsConformalKillingTensorWith L (A c) := by
    refine isConformalKillingTensorWith_iff_diagonal.mpr ⟨fun x ↦ ?_, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun x v ↦ ?_⟩
    · have he : (trivializationAt O (TangentSpace J₀) x).tensorCoordinates L =
          fun _ ↦ (0 : O [×1]→L[ℝ] ℝ) := by
        ext
        rfl
      rw [he]
      exact mdifferentiableAt_const
    · have : Subsingleton (TangentSpace J₀ x) := inferInstanceAs (Subsingleton O)
      rw [Subsingleton.elim v 0, map_zero, zero_apply, pseudoInner_zero_left, zero_mul]
  refine ⟨L, A 0, A 1, h 0, h 1, fun he ↦ (zero_ne_one : (0 : ℝ) ≠ 1) ?_⟩
  exact DFunLike.congr_fun (congrFun he 0) 0

end Point

end Counterexample.Killing
