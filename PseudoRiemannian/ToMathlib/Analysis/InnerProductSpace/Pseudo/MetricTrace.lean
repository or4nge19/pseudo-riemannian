/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Metric traces of bilinear forms

On a finite-dimensional pseudo-inner product space `V`, of any signature, the musical isomorphism
`♯ = sharpL V` raises the second slot of a bilinear form `h : V →L[ℝ] V →L[ℝ] ℝ` to an endomorphism
`♯ ∘ h`. Its trace is the metric trace `tr_g h = g^{ab} h_{ab}`, O'Neill's metric contraction
(Chapter 2), and the trace of the composite of two raised forms is the pairing
`⟨h, k⟩_g = g^{ac} g^{bd} h_{ab} k_{dc} = h_{ab} k^{ba}`. For symmetric `k` this is the scalar
product induced on bilinear forms; in general it pairs `h` with the transpose of `k`. No
positivity is used, so `|h|²_g` may have either sign.

## Main definitions

* `PseudoInnerProductSpace.metricTrace`: the metric trace `tr_g h`.
* `PseudoInnerProductSpace.metricInner`, `metricNormSq`: the pairing `h_{ab} k^{ba}` and the square
  `|h|²_g`.

## Main statements

* `PseudoInnerProductSpace.real_innerSL_apply`: the pairing read as a real bilinear map.
* `PseudoInnerProductSpace.trace_eq_sum_inner`, `metricTrace_eq_sum`: a trace is the pairing of a
  basis with its metric dual basis.
* `PseudoInnerProductSpace.metricTrace_add`, `metricTrace_sub`, `metricTrace_smul`,
  `metricTrace_innerSL`, `metricTrace_smul_innerSL`: the metric trace is linear and the metric
  has trace the dimension.
* `PseudoInnerProductSpace.metricTrace_smulRight`: `tr_g (α ⊗ β) = α(β♯)`.
* `PseudoInnerProductSpace.metricInner_comm`, `metricInner_smul_left`, `metricInner_smul_right`,
  `metricInner_add_right`, `metricInner_sub_right`,
  `metricInner_innerSL`, `metricNormSq_smul_innerSL`, `metricNormSq_smul`,
  `metricNormSq_smul_innerSL_add`: the pairing is symmetric and bilinear, `⟨h, g⟩_g = tr_g h`,
  `|a g|²_g = a² n` and `|a g + S|²_g = a² n + 2a tr_g S + |S|²_g`.
* `PseudoInnerProductSpace.trace_comp_eq_zero_of_symm_of_skew`,
  `metricInner_eq_zero_of_symm_of_antisymm`: a symmetric form pairs to zero with an
  antisymmetric one.
* `PseudoInnerProductSpace.trace_eq_of_inner_apply_eq`, `metricTrace_eq_of_apply_eq`,
  `metricTrace_eq_sum_swap`: metric adjoints have the same trace, so the metric trace does not see
  transposition.
* `PseudoInnerProductSpace.metricTrace_eq_of_isometry`: the metric trace is invariant under
  isometries, `tr_g (L^* h) = tr_g h` for a surjective isometric `L`.
* `PseudoInnerProductSpace.metricTrace_eq_of_isotropic_pair`: the metric trace in a null frame
  of a plane, `tr_g h = (h(a, b) + h(b, a)) / ⟪a, b⟫` for null `a`, `b` with `⟪a, b⟫ ≠ 0`.
* `PseudoInnerProductSpace.exists_basis_inner_eq_zero`,
  `metricNormSq_eq_sum_of_inner_eq_zero`: on an orthogonal basis `v` (which exists, by Mathlib's
  `LinearMap.BilinForm.exists_orthogonal_basis`), the square of a symmetric form is
  `|h|²_g = ∑ᵢ ⟪(h vᵢ)♯, (h vᵢ)♯⟫ / ⟪vᵢ, vᵢ⟫`.
* `PseudoInnerProductSpace.metricNormSq_nonneg`, `metricNormSq_eq_zero_iff`, `metricNormSq_pos`:
  in a positive definite metric the square of a symmetric form is nonnegative and vanishes only
  at `0`.

## Implementation notes

Positivity and symmetry are both needed for `metricNormSq_nonneg`: in `ℝ^{1,1}` the symmetric
`dt ⊗ dx + dx ⊗ dt` has square `-2`, and in Euclidean `ℝ²` the antisymmetric
`dx ⊗ dy - dy ⊗ dx` has square `-2`.

## TODO

* The scalar product induced on bilinear forms, `trace (♯ ∘ h ∘ ♯ ∘ flip k)`, which agrees with
  `metricInner` on symmetric forms and is positive definite for a positive definite metric.
* Identify `metricTrace h` with the trace of Mathlib's
  `LinearMap.BilinForm.symmCompOfNondegenerate`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2 (metric contraction).
-/

public section

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- A trace is the pairing of a basis with its metric dual basis, in every signature: the
dual vectors `(b.coord i)♯` satisfy `⟪(b.coord i)♯, w⟫ = b.coord i w`. -/
theorem trace_eq_sum_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (f : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V f =
      ∑ i, inner ℝ (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) (f (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sharpL_left, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- Evaluation of the pairing read as a real bilinear map. Over `ℝ` the conjugation in the type
of `innerSL` is trivial, but its coercion differs syntactically. -/
@[simp]
theorem real_innerSL_apply (v w : V) : (innerSL : V →L[ℝ] V →L[ℝ] ℝ) v w = inner ℝ v w :=
  innerSL_apply v w

@[expose] public section

/-- The metric trace `tr_g h = g^{ab} h_{ab}` of a bilinear form: the trace after raising the
second slot. Positivity is not used. -/
noncomputable def metricTrace (h : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V ((sharpL V).comp h).toLinearMap

/-- The pairing `⟨h, k⟩_g = h_{ab} k^{ba}` of bilinear forms, the trace of the composite of the
raised forms. For symmetric `k` it is the induced scalar product `h_{ab} k^{ab}`; in general it
pairs `h` with the transpose of `k`. -/
noncomputable def metricInner (h k : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V (((sharpL V).comp h).comp ((sharpL V).comp k)).toLinearMap

/-- The metric square `|h|²_g = ⟨h, h⟩_g` of a bilinear form, of any sign in indefinite
signature. -/
noncomputable def metricNormSq (h : V →L[ℝ] V →L[ℝ] ℝ) : ℝ := metricInner h h

end

@[simp]
theorem metricTrace_add (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (h + k) = metricTrace h + metricTrace k := by
  simp [metricTrace, ContinuousLinearMap.comp_add]

@[simp]
theorem metricTrace_smul (c : ℝ) (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (c • h) = c * metricTrace h := by
  simp [metricTrace]

@[simp]
theorem metricTrace_sub (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (h - k) = metricTrace h - metricTrace k := by
  simp [metricTrace, ContinuousLinearMap.comp_sub]

/-- The metric has trace the dimension, in every signature. -/
@[simp]
theorem metricTrace_innerSL :
    metricTrace (innerSL : V →L[ℝ] V →L[ℝ] ℝ) = Module.finrank ℝ V := by
  have h : ((sharpL V).comp (innerSL : V →L[ℝ] V →L[ℝ] ℝ)).toLinearMap = LinearMap.id := by
    ext v
    exact sharpL_innerSL v
  rw [metricTrace, h, LinearMap.trace_id]

/-- The metric trace of a multiple of the metric: `tr (a g) = a n`. -/
theorem metricTrace_smul_innerSL (a : ℝ) :
    metricTrace (a • (innerSL : V →L[ℝ] V →L[ℝ] ℝ)) = a * Module.finrank ℝ V := by
  rw [metricTrace_smul, metricTrace_innerSL]

/-- The metric trace of a tensor product of covectors is their metric pairing
`tr_g (α ⊗ β) = α(β♯)`. -/
theorem metricTrace_smulRight (α β : V →L[ℝ] ℝ) :
    metricTrace (α.smulRight β) = α (sharpL V β) := by
  have h : ((sharpL V).comp (α.smulRight β)).toLinearMap =
      α.toLinearMap.smulRight (sharpL V β) := by
    ext v
    simp
  rw [metricTrace, h, LinearMap.trace_smulRight]
  rfl

/-- The metric trace evaluated in a basis and its metric dual basis. -/
theorem metricTrace_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = ∑ i, h (b i) (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) := by
  rw [metricTrace, trace_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sharpL_right]

/-- The metric pairing with the metric is the metric trace. -/
theorem metricInner_innerSL (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (innerSL : V →L[ℝ] V →L[ℝ] ℝ) = metricTrace h := by
  have hid : (sharpL V).comp (innerSL : V →L[ℝ] V →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ V := by
    ext v
    exact sharpL_innerSL v
  rw [metricInner, hid, ContinuousLinearMap.comp_id, metricTrace]

/-- The metric pairing is symmetric. -/
theorem metricInner_comm (h k : V →L[ℝ] V →L[ℝ] ℝ) : metricInner h k = metricInner k h := by
  exact LinearMap.trace_comp_comm' (R := ℝ) ((sharpL V).comp k).toLinearMap
    ((sharpL V).comp h).toLinearMap

theorem metricInner_smul_left (a : ℝ) (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (a • h) k = a * metricInner h k := by
  simp [metricInner, ContinuousLinearMap.smul_comp]

theorem metricInner_smul_right (a : ℝ) (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (a • k) = a * metricInner h k := by
  rw [metricInner_comm, metricInner_smul_left, metricInner_comm]

/-- The metric pairing is additive in its second slot. -/
theorem metricInner_add_right (h k k' : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (k + k') = metricInner h k + metricInner h k' := by
  simp only [metricInner, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add,
    map_add]

/-- The metric pairing is subtractive in its second slot. -/
theorem metricInner_sub_right (h k k' : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (k - k') = metricInner h k - metricInner h k' := by
  simp only [metricInner, ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub,
    map_sub]

/-- The metric square of a multiple of the metric: `|a g|² = a² n`, in every signature. -/
theorem metricNormSq_smul_innerSL (a : ℝ) :
    metricNormSq (a • (innerSL : V →L[ℝ] V →L[ℝ] ℝ)) = a ^ 2 * Module.finrank ℝ V := by
  rw [metricNormSq, metricInner_smul_left, metricInner_smul_right, metricInner_innerSL,
    metricTrace_innerSL]
  ring

/-- The metric square of a multiple of the metric plus a form:
`|a g + S|² = a² n + 2a tr_g S + |S|²`, in every signature. -/
theorem metricNormSq_smul_innerSL_add (a : ℝ) (S : V →L[ℝ] V →L[ℝ] ℝ) :
    metricNormSq ((a • innerSL : V →L[ℝ] V →L[ℝ] ℝ) + S) =
      a ^ 2 * Module.finrank ℝ V + 2 * a * metricTrace S + metricNormSq S := by
  have hid : (sharpL V).comp (a • innerSL : V →L[ℝ] V →L[ℝ] ℝ) =
      a • ContinuousLinearMap.id ℝ V := by
    ext v
    change sharpL V (a • innerSL (𝕜 := ℝ) v) = a • v
    rw [map_smul, sharpL_innerSL]
  rw [metricNormSq, metricInner, ContinuousLinearMap.comp_add, hid, metricTrace]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
  rw [show ((ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.id from rfl,
    LinearMap.trace_id]
  simp only [metricNormSq, metricInner]
  ring

/-- The metric square is quadratic: `|a S|² = a² |S|²`. -/
theorem metricNormSq_smul (a : ℝ) (S : V →L[ℝ] V →L[ℝ] ℝ) :
    metricNormSq (a • S) = a ^ 2 * metricNormSq S := by
  rw [metricNormSq, metricInner_smul_left, metricInner_smul_right, metricNormSq]
  ring

/-- A self-adjoint map composed with a skew-adjoint one is traceless, in every signature:
the transpose of `S A` is conjugate, through `♭`, to `(S A)^† = -A S`, and a map and its transpose
have the same trace. -/
theorem trace_comp_eq_zero_of_symm_of_skew {S A : V →ₗ[ℝ] V}
    (hS : ∀ u w, inner ℝ (S u) w = inner ℝ u (S w))
    (hA : ∀ u w, inner ℝ (A u) w = -inner ℝ u (A w)) :
    LinearMap.trace ℝ V (S ∘ₗ A) = 0 := by
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    (flatEquiv V).toLinearEquiv.trans
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).symm
  have he (v w : V) : e v w = inner ℝ v w := flatEquiv_apply v w
  have hesymm (φ : Module.Dual ℝ V) (w : V) : inner ℝ (e.symm φ) w = φ w := by
    rw [← he, LinearEquiv.apply_symm_apply]
  have key : Module.Dual.transpose (R := ℝ) (S ∘ₗ A) = e.conj (-(A ∘ₗ S)) := by
    ext φ w
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, he, Module.Dual.transpose_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      PseudoInnerProductSpace.inner_neg_left, hA, hS, neg_neg]
    exact (hesymm φ (S (A w))).symm
  have h := LinearMap.trace_transpose' (R := ℝ) (S ∘ₗ A)
  rw [key, LinearMap.trace_conj', map_neg, LinearMap.trace_comp_comm'] at h
  linarith

/-- The metric pairing of a symmetric and an antisymmetric form vanishes, in every
signature. -/
theorem metricInner_eq_zero_of_symm_of_antisymm {h k : V →L[ℝ] V →L[ℝ] ℝ}
    (hh : ∀ u w, h u w = h w u) (hk : ∀ u w, k u w = -k w u) : metricInner h k = 0 :=
  trace_comp_eq_zero_of_symm_of_skew
    (fun u w ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sharpL_left,
        inner_sharpL_right]
      exact hh u w)
    (fun u w ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sharpL_left,
        inner_sharpL_right]
      exact hk u w)

/-- Metric adjoints have the same trace, in every signature: if `⟪A u, w⟫ = ⟪u, B w⟫` then
`tr A = tr B`, since the transpose of `A` is `B` conjugated by `♭`. -/
theorem trace_eq_of_inner_apply_eq {A B : V →ₗ[ℝ] V}
    (h : ∀ u w, inner ℝ (A u) w = inner ℝ u (B w)) :
    LinearMap.trace ℝ V A = LinearMap.trace ℝ V B := by
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    (flatEquiv V).toLinearEquiv.trans
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).symm
  have he (v w : V) : e v w = inner ℝ v w := flatEquiv_apply v w
  have hesymm (φ : Module.Dual ℝ V) (w : V) : inner ℝ (e.symm φ) w = φ w := by
    rw [← he, LinearEquiv.apply_symm_apply]
  have key : Module.Dual.transpose (R := ℝ) A = e.conj B := by
    ext φ w
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, he, Module.Dual.transpose_apply, LinearMap.comp_apply,
      inner_comm, ← h, inner_comm]
    exact (hesymm φ (A w)).symm
  have ht := LinearMap.trace_transpose' (R := ℝ) A
  rw [key, LinearMap.trace_conj'] at ht
  exact ht.symm

/-- The metric trace does not see transposition: if `k(a, d) = h(d, a)` then
`tr_g k = tr_g h`, in every signature. -/
theorem metricTrace_eq_of_apply_eq {h k : V →L[ℝ] V →L[ℝ] ℝ} (hk : ∀ a d, k a d = h d a) :
    metricTrace k = metricTrace h :=
  trace_eq_of_inner_apply_eq fun u w ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sharpL_left,
      inner_sharpL_right, hk]

/-- The metric trace evaluated in a basis and its metric dual basis, in the other order:
`tr_g h = ∑ᵢ h(bⁱ♯, bᵢ)`. -/
theorem metricTrace_eq_sum_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = ∑ i, h (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) (b i) := by
  let k : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun d ↦ h d a
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  rw [← metricTrace_eq_of_apply_eq (h := h) (k := k) fun a d ↦ rfl, metricTrace_eq_sum b]
  rfl

/-- The metric trace is invariant under isometries, in every signature: if `L : U → V` is onto
and `⟪L u, L v⟫ = ⟪u, v⟫`, a form `k = h (L ·, L ·)` has `tr_g k = tr_g h`. Nondegeneracy makes `L`
injective, and the raised forms are conjugate, `♯ k = L⁻¹ (♯ h) L`. Surjectivity is forced: in
codimension one the trace splits off a normal term (`trace_eq_trace_adjoint_comp_add`). -/
theorem metricTrace_eq_of_isometry {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
    [PseudoInnerProductSpace ℝ U] (L : U →ₗ[ℝ] V) (hL : ∀ u v, inner ℝ (L u) (L v) = inner ℝ u v)
    (hLs : Function.Surjective L) {h : V →L[ℝ] V →L[ℝ] ℝ} {k : U →L[ℝ] U →L[ℝ] ℝ}
    (hk : ∀ u v, k u v = h (L u) (L v)) : metricTrace k = metricTrace h := by
  have hLi : Function.Injective L := fun u u' huu' ↦ sub_eq_zero.mp <|
    eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun v ↦ by
      rw [← hL, map_sub, huu', sub_self, inner_zero_left]
  have hsharp (u : U) : L (sharpL U (k u)) = sharpL V (h (L u)) := by
    refine sub_eq_zero.mp (eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
    obtain ⟨v, rfl⟩ := hLs w
    rw [inner_sub_left, hL, inner_sharpL_left, inner_sharpL_left, hk, sub_self]
  have key : ((sharpL U).comp k).toLinearMap =
      (LinearEquiv.ofBijective L ⟨hLi, hLs⟩).symm.conj ((sharpL V).comp h).toLinearMap := by
    ext u
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply]
    exact hsharp u
  rw [metricTrace, metricTrace, key, LinearMap.trace_conj']

/-- The metric trace in a null frame of a plane: if `⟪a, a⟫ = ⟪b, b⟫ = 0` and `⟪a, b⟫ ≠ 0` in a
two-dimensional space, then `tr_g h = (h(a, b) + h(b, a)) / ⟪a, b⟫`. The pair is a basis, with
metric dual basis `(b / ⟪a, b⟫, a / ⟪a, b⟫)` (`metricTrace_eq_sum`). In Lorentzian signature these
are the light-cone frames of null coordinates. -/
theorem metricTrace_eq_of_isotropic_pair (hV : Module.finrank ℝ V = 2) {a b : V}
    (ha : inner ℝ a a = 0) (hb : inner ℝ b b = 0) (hab : inner ℝ a b ≠ 0)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = (h a b + h b a) / inner ℝ a b := by
  have hba : inner ℝ b a ≠ 0 := by rwa [inner_comm]
  have hli : LinearIndependent ℝ ![a, b] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have h1 := congrArg (inner ℝ a) hst
    have h2 := congrArg (inner ℝ b) hst
    simp only [inner_add_right, inner_smul_right, ha, hb, mul_zero, zero_add, add_zero,
      inner_zero_right] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_right hba, (mul_eq_zero.mp h1).resolve_right hab⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
  have hB : ⇑B = ![a, b] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hsharp (i : Fin 2) (v : V) (hv : ∀ j, inner ℝ v (B j) = B.coord i (B j)) :
      sharpL V (LinearMap.toContinuousLinearMap (B.coord i)) = v := by
    refine (flatEquiv V).injective (ContinuousLinearMap.ext fun w ↦ ?_)
    have hw : (innerSL (𝕜 := ℝ) (E := V) v).toLinearMap = B.coord i :=
      B.ext fun j ↦ by simpa [innerSL_apply] using hv j
    rw [show flatEquiv V (sharpL V (LinearMap.toContinuousLinearMap (B.coord i))) =
      LinearMap.toContinuousLinearMap (B.coord i) from (flatEquiv V).apply_symm_apply _]
    rw [flatEquiv_apply, ← innerSL_apply (𝕜 := ℝ)]
    exact (congrArg (fun L : V →ₗ[ℝ] ℝ ↦ L w) hw).symm
  have h0 : sharpL V (LinearMap.toContinuousLinearMap (B.coord 0)) = (inner ℝ a b)⁻¹ • b :=
    hsharp 0 _ fun j ↦ by
      fin_cases j <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;>
        simp [hB, inner_comm b a, hab, hb]
  have h1 : sharpL V (LinearMap.toContinuousLinearMap (B.coord 1)) = (inner ℝ a b)⁻¹ • a :=
    hsharp 1 _ fun j ↦ by
      fin_cases j <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;>
        simp [hB, hab, ha]
  rw [metricTrace_eq_sum B h, Fin.sum_univ_two, h0, h1, hB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, smul_eq_mul]
  field_simp

/-- The metric square on an orthogonal basis, in every signature: for a symmetric form `h`
and a basis `v` with `⟪vᵢ, vⱼ⟫ = 0` for `i ≠ j`,
`|h|²_g = ∑ᵢ ⟪(h vᵢ)♯, (h vᵢ)♯⟫ / ⟪vᵢ, vᵢ⟫`. The coordinates of `u` are `⟪vᵢ, u⟫ / ⟪vᵢ, vᵢ⟫`,
nonzero denominators by nondegeneracy, and `⟪vᵢ, (♯h)² vᵢ⟫ = |(♯h) vᵢ|²` by symmetry. -/
theorem metricNormSq_eq_sum_of_inner_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℝ V) (hv : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0)
    {h : V →L[ℝ] V →L[ℝ] ℝ} (hh : ∀ a b, h a b = h b a) :
    metricNormSq h = ∑ i, inner ℝ (sharpL V (h (v i))) (sharpL V (h (v i))) /
      inner ℝ (v i) (v i) := by
  have hexp (i : ι) (u : V) : inner ℝ (v i) u = ∑ j, v.repr u j * inner ℝ (v i) (v j) := by
    conv_lhs => rw [← v.sum_repr u]
    rw [← innerSL_apply (𝕜 := ℝ), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, innerSL_apply, smul_eq_mul]
  have hdiag (i : ι) (u : V) : inner ℝ (v i) u = v.repr u i * inner ℝ (v i) (v i) := by
    rw [hexp, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hv i j (Ne.symm hji), mul_zero])
      (by simp)]
  have hc (i : ι) : inner ℝ (v i) (v i) ≠ 0 := by
    intro h0
    refine v.ne_zero i (eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun u ↦ ?_)
    rw [hdiag, h0, mul_zero]
  rw [metricNormSq, metricInner, LinearMap.trace_eq_matrix_trace ℝ v, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, eq_div_iff (hc i), ← hdiag]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sharpL_right]
  rw [hh]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- Every metric has an orthogonal basis, in every signature (Mathlib's
`LinearMap.BilinForm.exists_orthogonal_basis` for the symmetric form `⟪·, ·⟫`). -/
theorem exists_basis_inner_eq_zero :
    ∃ v : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0 := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 (toBilinForm_isSymm (E := V)))
  exact ⟨v, fun i j hij ↦ by simpa [Function.onFun, innerSL_apply (𝕜 := ℝ)] using hv hij⟩

/-- The square of a symmetric form is nonnegative in a positive definite metric: on an
orthogonal basis it is a sum of squares over positive weights
(`metricNormSq_eq_sum_of_inner_eq_zero`). -/
theorem metricNormSq_nonneg (hpos : ∀ v : V, v ≠ 0 → 0 < inner ℝ v v)
    {h : V →L[ℝ] V →L[ℝ] ℝ} (hh : ∀ a b, h a b = h b a) : 0 ≤ metricNormSq h := by
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  rw [metricNormSq_eq_sum_of_inner_eq_zero v hv hh]
  refine Finset.sum_nonneg fun i _ ↦ div_nonneg ?_ (hpos _ (v.ne_zero i)).le
  by_cases h0 : sharpL V (h (v i)) = 0
  · rw [h0, inner_zero_left]
  · exact (hpos _ h0).le

/-- A symmetric form of zero square vanishes in a positive definite metric: every term of the
sum of `metricNormSq_eq_sum_of_inner_eq_zero` vanishes, so `h` kills a basis. -/
theorem metricNormSq_eq_zero_iff (hpos : ∀ v : V, v ≠ 0 → 0 < inner ℝ v v)
    {h : V →L[ℝ] V →L[ℝ] ℝ} (hh : ∀ a b, h a b = h b a) : metricNormSq h = 0 ↔ h = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by
    rw [h0, metricNormSq, metricInner]
    simp⟩
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  rw [metricNormSq_eq_sum_of_inner_eq_zero v hv hh] at h0
  have hnn (i : Fin (Module.finrank ℝ V)) :
      0 ≤ inner ℝ (sharpL V (h (v i))) (sharpL V (h (v i))) / inner ℝ (v i) (v i) := by
    refine div_nonneg ?_ (hpos _ (v.ne_zero i)).le
    by_cases h0 : sharpL V (h (v i)) = 0
    · rw [h0, inner_zero_left]
    · exact (hpos _ h0).le
  have hi (i : Fin (Module.finrank ℝ V)) : h (v i) = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).1 h0 i (Finset.mem_univ _)
    rw [div_eq_zero_iff, or_iff_left (hpos _ (v.ne_zero i)).ne'] at this
    by_contra hne
    have hs : sharpL V (h (v i)) ≠ 0 := fun hs ↦ hne (by
      rw [← innerSL_sharpL (h (v i)), hs, map_zero])
    exact (hpos _ hs).ne' this
  ext a b
  rw [← v.sum_repr a, map_sum]
  simp [hi]

/-- A nonzero symmetric form has positive square in a positive definite metric. -/
theorem metricNormSq_pos (hpos : ∀ v : V, v ≠ 0 → 0 < inner ℝ v v)
    {h : V →L[ℝ] V →L[ℝ] ℝ} (hh : ∀ a b, h a b = h b a) (h0 : h ≠ 0) : 0 < metricNormSq h :=
  (metricNormSq_nonneg hpos hh).lt_of_ne fun he ↦ h0 ((metricNormSq_eq_zero_iff hpos hh).1 he.symm)

end PseudoInnerProductSpace
