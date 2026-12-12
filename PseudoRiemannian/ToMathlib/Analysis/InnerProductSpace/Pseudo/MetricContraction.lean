/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace
public import Mathlib.LinearAlgebra.Coevaluation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The metric contraction of vector-valued bilinear maps

On a finite-dimensional real pseudo-inner product space `V`, of any signature, the inverse metric
is the tensor `g⁻¹ = g^{ab} eₐ ⊗ e_b ∈ V ⊗ V` (`PseudoInnerProductSpace.inverseMetric`): Mathlib's
coevaluation `∑ₐ eₐ ⊗ eᵃ ∈ V ⊗ V*`, with the covector raised by the metric. Contracting a bilinear
map `h : V → V → W` with it is the metric contraction `g^{ab} h(eₐ, e_b) ∈ W`
(`PseudoInnerProductSpace.metricContraction`), for every real vector space `W`. Neither object
takes a basis; in a basis `bᵢ` with metric dual basis `bⁱ` they are `∑ᵢ bᵢ ⊗ bⁱ` and
`∑ᵢ h(bᵢ, bⁱ)` (`inverseMetric_eq_sum`, `metricContraction_eq_sum`), and in an orthogonal basis
`∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ h(bᵢ, bᵢ)` (`metricContraction_eq_sum_of_isOrthoᵢ`). For `W = ℝ` it is the
metric trace (`metricContraction_toLinearMap₁₂`).

## Main definitions

* `PseudoInnerProductSpace.inverseMetric`: the inverse metric `g⁻¹ ∈ V ⊗ V`.
* `PseudoInnerProductSpace.metricContraction`: the contraction `h ↦ g^{ab} h(eₐ, e_b)`, a linear
  map `(V →ₗ V →ₗ W) →ₗ W`.
* `PseudoInnerProductSpace.metricContractionCLM`: the same contraction on continuous bilinear
  maps, continuous and linear over any scalars acting on `W`.

## Main statements

* `PseudoInnerProductSpace.metricContraction_eq_sum`, `metricContraction_eq_sum_dualBasis_left`:
  the contraction in any basis and its metric dual basis, in either order.
* `PseudoInnerProductSpace.metricContraction_eq_sum_of_isOrthoᵢ`,
  `metricContraction_eq_sum_of_isOrthoᵢ_of_abs_eq_one`,
  `metricContraction_eq_sum_orthonormalBasis`: the contraction in an orthogonal, a
  pseudo-orthonormal and a Euclidean orthonormal basis.
* `PseudoInnerProductSpace.dualBasis_map_of_isometry`: isometries map metric dual bases to metric
  dual bases.
* `PseudoInnerProductSpace.map_metricContraction`: contraction commutes with linear maps of `W`.
* `PseudoInnerProductSpace.metricContraction_flip`: contraction does not see the order of the two
  slots.
* `PseudoInnerProductSpace.metricContraction_toLinearMap₁₂`: for `W = ℝ` it is `metricTrace`.

## Implementation notes

The tree's `metricTrace` is scalar and continuous; Mathlib's `LinearMap.trace` is scalar. The
contraction here takes values in an arbitrary module `W` and needs no topology on it, so forms with
values in a Lie algebra, in `ℂ`, or in any normed space contract without a choice of coordinates.
It beats the frame sums of lgt's codifferentials by having no frame argument: a frame enters only
through `metricContraction_eq_sum`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, pp. 40 and 82–83 (metric contraction).
-/

@[expose] public section

open Module TensorProduct

namespace PseudoInnerProductSpace

variable {V W W' : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']

omit [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- In `V ⊗ V*`, the sum `∑ᵢ bᵢ ⊗ bᵢ*` of a basis against its dual basis does not depend on the
basis. -/
theorem sum_tmul_coord_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι ℝ V)
    (c : Basis κ ℝ V) :
    ∑ i, b i ⊗ₜ[ℝ] b.coord i = ∑ j, c j ⊗ₜ[ℝ] c.coord j := by
  have hb (i : ι) : b i ⊗ₜ[ℝ] b.coord i = ∑ j, c j ⊗ₜ[ℝ] (c.coord j (b i) • b.coord i) := by
    conv_lhs => rw [← c.sum_repr (b i)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.smul_tmul, Basis.coord_apply]
  simp only [hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.tmul_sum, b.sum_dual_apply_smul_coord]

variable (V) in
/-- The inverse metric `g⁻¹ = g^{ab} eₐ ⊗ e_b ∈ V ⊗ V`: Mathlib's coevaluation with the covector
raised by the metric. -/
noncomputable def inverseMetric : V ⊗[ℝ] V :=
  TensorProduct.map LinearMap.id (metricForm.toDual toBilinForm_nondegenerate).symm.toLinearMap
    (coevaluation ℝ V 1)

/-- The inverse metric in a basis `bᵢ` and its metric dual basis `bⁱ`: `g⁻¹ = ∑ᵢ bᵢ ⊗ bⁱ`. -/
theorem inverseMetric_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) :
    inverseMetric V = ∑ i, b i ⊗ₜ[ℝ] metricForm.dualBasis toBilinForm_nondegenerate b i := by
  rw [inverseMetric, coevaluation_apply_one]
  simp only
  rw [sum_tmul_coord_eq _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  simp only [LinearMap.BilinForm.dualBasis, Basis.map_apply, Basis.coe_dualBasis]
  rfl

/-- The inverse metric is symmetric. -/
theorem comm_inverseMetric : TensorProduct.comm ℝ V V (inverseMetric V) = inverseMetric V := by
  set b := Module.finBasis ℝ V
  set d := metricForm.dualBasis (V := V) toBilinForm_nondegenerate b
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  conv_rhs => rw [inverseMetric_eq_sum d, hdd]
  rw [inverseMetric_eq_sum b, map_sum]
  rfl

/-- The metric contraction `h ↦ g^{ab} h(eₐ, e_b)` of a bilinear map with values in any real
vector space: `h` applied to the inverse metric. -/
noncomputable def metricContraction : (V →ₗ[ℝ] V →ₗ[ℝ] W) →ₗ[ℝ] W :=
  LinearMap.applyₗ (inverseMetric V) ∘ₗ TensorProduct.uncurry (.id ℝ) V V W

theorem metricContraction_apply (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = TensorProduct.lift h (inverseMetric V) :=
  rfl

/-- The metric contraction in a basis `bᵢ` and its metric dual basis `bⁱ`:
`g^{ab} h(eₐ, e_b) = ∑ᵢ h(bᵢ, bⁱ)`. -/
theorem metricContraction_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, h (b i) (metricForm.dualBasis toBilinForm_nondegenerate b i) := by
  rw [metricContraction_apply, inverseMetric_eq_sum b, map_sum]
  simp only [TensorProduct.lift.tmul]

/-- The metric contraction in a basis with the metric dual basis in the first slot:
`g^{ab} h(eₐ, e_b) = ∑ᵢ h(bⁱ, bᵢ)`. -/
theorem metricContraction_eq_sum_dualBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, h (metricForm.dualBasis toBilinForm_nondegenerate b i) (b i) := by
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate
      (metricForm.dualBasis (V := V) toBilinForm_nondegenerate b) = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  rw [metricContraction_eq_sum (metricForm.dualBasis toBilinForm_nondegenerate b), hdd]

/-- The metric contraction does not see the order of the two slots. -/
@[simp]
theorem metricContraction_flip (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h.flip = metricContraction h := by
  rw [metricContraction_eq_sum (Module.finBasis ℝ V),
    metricContraction_eq_sum_dualBasis_left (Module.finBasis ℝ V)]
  rfl

/-- The metric contraction commutes with every linear map of the values. -/
theorem map_metricContraction (f : W →ₗ[ℝ] W') (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    f (metricContraction h) = metricContraction (h.compr₂ f) := by
  rw [metricContraction_apply, metricContraction_apply, TensorProduct.lift_compr₂,
    LinearMap.comp_apply]

/-- The metric contraction commutes with scalars acting on the values. -/
theorem metricContraction_compr₂_smul {S : Type*} [Monoid S] [DistribMulAction S W]
    [SMulCommClass S ℝ W] (c : S) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction (h.compr₂ (DistribSMul.toLinearMap ℝ W c)) =
      c • metricContraction h :=
  (map_metricContraction (DistribSMul.toLinearMap ℝ W c) h).symm

omit [FiniteDimensional ℝ V] in
/-- An orthogonal basis has no null vector. -/
theorem pseudoInner_self_ne_zero_of_isOrthoᵢ {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (i : ι) : pseudoInner ℝ (b i) (b i) ≠ 0 := by
  intro hi
  refine b.ne_zero i (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  rw [← metricForm_apply, ← b.sum_repr w, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [metricForm_apply, hi, mul_zero]
  · rw [hb hij, mul_zero]

omit [FiniteDimensional ℝ V] in
/-- The metric dual basis of an orthogonal basis is `bⁱ = ⟪bᵢ, bᵢ⟫⁻¹ bᵢ`. -/
theorem dualBasis_eq_inv_smul_of_isOrthoᵢ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ V} (hb : metricForm.IsOrthoᵢ b) (i : ι) :
    metricForm.dualBasis toBilinForm_nondegenerate b i = (pseudoInner ℝ (b i) (b i))⁻¹ • b i := by
  refine (metricForm.dualBasis toBilinForm_nondegenerate b).ext_elem fun j ↦ ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    LinearMap.BilinForm.apply_dualBasis_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hji
  · rw [ite_eq_left_iff.2 fun h ↦ (h rfl).elim, metricForm_apply,
      inv_mul_cancel₀ (pseudoInner_self_ne_zero_of_isOrthoᵢ hb j)]
  · rw [ite_eq_right_iff.2 fun h ↦ (hji h).elim, hb hji.symm, mul_zero]

/-- The metric contraction in an orthogonal basis: `g^{ab} h(eₐ, e_b) = ∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ h(bᵢ, bᵢ)`.
-/
theorem metricContraction_eq_sum_of_isOrthoᵢ {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, (pseudoInner ℝ (b i) (b i))⁻¹ • h (b i) (b i) := by
  classical
  rw [metricContraction_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_eq_inv_smul_of_isOrthoᵢ hb, map_smul]

/-- The metric contraction in a pseudo-orthonormal basis, `⟪bᵢ, bⱼ⟫ = εᵢ δᵢⱼ` with `εᵢ = ±1`:
`g^{ab} h(eₐ, e_b) = ∑ᵢ εᵢ h(bᵢ, bᵢ)`. -/
theorem metricContraction_eq_sum_of_isOrthoᵢ_of_abs_eq_one {ι : Type*} [Fintype ι]
    {b : Basis ι ℝ V} (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1)
    (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, pseudoInner ℝ (b i) (b i) • h (b i) (b i) := by
  rw [metricContraction_eq_sum_of_isOrthoᵢ hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_eq_of_mul_eq_one_left (by rw [← sq, ← sq_abs, hn i, one_pow])]

omit [FiniteDimensional ℝ V] in
/-- A linear isometry maps the metric dual basis of `b` to the metric dual basis of its image. -/
theorem dualBasis_map_of_isometry {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
    [PseudoInnerProductSpace ℝ V'] {ι : Type*} [Fintype ι] [DecidableEq ι] (L : V ≃ₗ[ℝ] V')
    (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v) (b : Basis ι ℝ V) :
    metricForm.dualBasis toBilinForm_nondegenerate (b.map L) =
      (metricForm.dualBasis toBilinForm_nondegenerate b).map L := by
  refine Basis.eq_of_apply_eq fun i ↦
    (metricForm.dualBasis toBilinForm_nondegenerate (b.map L)).ext_elem fun j ↦ ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    LinearMap.BilinForm.apply_dualBasis_left, Basis.map_apply, Basis.map_apply, metricForm_apply,
    hL, ← metricForm_apply, LinearMap.BilinForm.apply_dualBasis_left]

@[simp]
theorem metricContraction_zero : metricContraction (0 : V →ₗ[ℝ] V →ₗ[ℝ] W) = 0 :=
  map_zero _

/-- The metric contraction of the metric is the dimension: `g^{ab} g_{ab} = n`. -/
@[simp]
theorem metricContraction_metricForm : metricContraction (metricForm (V := V)) = finrank ℝ V := by
  rw [metricContraction_eq_sum (Module.finBasis ℝ V)]
  simp only [LinearMap.BilinForm.apply_dualBasis_right toBilinForm_nondegenerate toBilinForm_isSymm,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The metric dual basis of an orthonormal basis is the basis itself. -/
theorem dualBasis_toBasis_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) :
    metricForm.dualBasis toBilinForm_nondegenerate b.toBasis = b.toBasis := by
  have hb : metricForm.IsOrthoᵢ b.toBasis := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [metricForm_apply, pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis,
      b.orthonormal.inner_eq_zero hij]
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  rw [dualBasis_eq_inv_smul_of_isOrthoᵢ hb, pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, inv_one, one_smul]

/-- On a Euclidean space the metric contraction is the sum over any orthonormal basis:
`g^{ab} h(eₐ, e_b) = ∑ᵢ h(bᵢ, bᵢ)`. -/
theorem metricContraction_eq_sum_orthonormalBasis [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, h (b i) (b i) := by
  classical
  rw [metricContraction_eq_sum b.toBasis, dualBasis_toBasis_orthonormalBasis,
    OrthonormalBasis.coe_toBasis]

end InnerProductSpace

section Topological

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- For real values the metric contraction is the metric trace. -/
@[simp]
theorem metricContraction_toLinearMap₁₂ (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricContraction h.toLinearMap₁₂ = metricTrace h := by
  classical
  rw [metricContraction_eq_sum (Module.finBasis ℝ V), metricTrace_eq_sum (Module.finBasis ℝ V)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sharpL_coord_eq_dualBasis, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

end Topological

section Normed

variable {𝕜 E G : Type*} [Semiring 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Module 𝕜 G] [SMulCommClass ℝ 𝕜 G] [SMulCommClass 𝕜 ℝ G] [ContinuousConstSMul 𝕜 G]

variable (𝕜 E G) in
/-- The metric contraction of continuous bilinear maps, `h ↦ g^{ab} h(eₐ, e_b)`, as a continuous
map linear over any scalars `𝕜` acting on the values. -/
noncomputable def metricContractionCLM : (E →L[ℝ] E →L[ℝ] G) →L[𝕜] G where
  toFun h := metricContraction h.toLinearMap₁₂
  map_add' h k := by rw [map_add, map_add]
  map_smul' c h := by
    rw [RingHom.id_apply, ← metricContraction_compr₂_smul]
    rfl
  cont := by
    have hfun : (fun h : E →L[ℝ] E →L[ℝ] G ↦ metricContraction h.toLinearMap₁₂) = fun h ↦
        ∑ i, h (Module.finBasis ℝ E i)
          (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ E) i) := by
      funext h
      rw [metricContraction_eq_sum (Module.finBasis ℝ E)]
      rfl
    rw [hfun]
    fun_prop

theorem metricContractionCLM_apply (h : E →L[ℝ] E →L[ℝ] G) :
    metricContractionCLM 𝕜 E G h = metricContraction h.toLinearMap₁₂ :=
  rfl

/-- The continuous metric contraction in a basis `bᵢ` and its metric dual basis `bⁱ`. -/
theorem metricContractionCLM_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (h : E →L[ℝ] E →L[ℝ] G) :
    metricContractionCLM 𝕜 E G h =
      ∑ i, h (b i) (metricForm.dualBasis toBilinForm_nondegenerate b i) :=
  metricContraction_eq_sum b h.toLinearMap₁₂

end Normed

end PseudoInnerProductSpace
