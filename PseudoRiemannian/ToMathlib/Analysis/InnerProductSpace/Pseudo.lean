/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Operator.QuadraticForm
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pseudo-inner product spaces

A _pseudo-inner product space_ `PseudoInnerProductSpace 𝕜 E` is a real or complex topological
vector space with a continuous Hermitian form that is nondegenerate: only `0` pairs to zero with
every vector. Positivity is not assumed, so the topology of `E` is independent data. Every
`InnerProductSpace` is one, with Mathlib's own `inner`. Over `ℝ` the form is symmetric bilinear;
its negative and positive inertia indices are the `index` and the `coindex`, and in finite
dimension `flatEquiv` identifies `E` with its continuous dual.

## Main definitions

* `PseudoInnerProductSpace 𝕜 E`: the class; `PseudoInnerProductSpace.innerSL` is the form as a
  continuous sesquilinear map, sending a vector to its metric covector.
* `PseudoInnerProductSpace.ofBilinForm`: the structure given by a symmetric nondegenerate bilinear
  form on a finite-dimensional Hausdorff space.
* `PseudoInnerProductSpace.flatEquiv`, `PseudoInnerProductSpace.sharpEquiv`,
  `PseudoInnerProductSpace.sharpL`: the musical isomorphisms `♭ : E ≃L[ℝ] E⋆` and `♯`.
* `PseudoInnerProductSpace.dualInnerSL`, `PseudoInnerProductSpace.dual`: the induced form on `E⋆`,
  that is the inverse metric.
* `PseudoInnerProductSpace.index`, `PseudoInnerProductSpace.coindex`: the negative and positive
  inertia indices, `sigNeg` and `sigPos` of `PseudoInnerProductSpace.toQuadraticForm`.
* `PseudoInnerProductSpace.prodDiff`: the indefinite form `⟪f, f'⟫ - ⟪g, g'⟫` on `F × G`.

## Main statements

* `PseudoInnerProductSpace.coindex_add_index_eq_finrank`: in finite dimension the two inertia
  indices add up to the dimension.
* `PseudoInnerProductSpace.index_eq_zero_of_posDef`: a positive definite form has index `0`.
* `PseudoInnerProductSpace.one_le_index_of_neg`, `one_le_coindex_of_pos`,
  `exists_inner_self_neg_of_index_ne_zero`, `exists_inner_self_pos_of_coindex_ne_zero`: a vector
  of negative (positive) square exists exactly when the index (coindex) is positive.
* `PseudoInnerProductSpace.index_dual_eq`: the inverse metric has the same index.
* `PseudoInnerProductSpace.coindex_prodDiff`, `PseudoInnerProductSpace.index_prodDiff`: `F × G`
  has coindex `finrank ℝ F` and index `finrank ℝ G`, so every signature occurs.
* `PseudoInnerProductSpace.eq_zero_of_symm_of_antisymm`: the algebraic identity behind the
  uniqueness of the Levi-Civita connection, in every signature.

## Implementation notes

The class extends `Inner` and stores `innerSL` with the law `inner_eq_innerSL`, so the instance
from `InnerProductSpace` keeps Mathlib's `inner` definitionally and every Mathlib `inner_*` lemma
applies verbatim in the positive definite case. This follows Sébastien Gouëzel's proposal on
Zulip:
https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/near/619490991

Nondegeneracy is the kernel condition. In infinite dimension it is weaker than Lang's
non-singularity (V, §6), which asks `♭` to be a topological isomorphism onto the dual; the class
does not assume it, and the musical isomorphisms are built in finite dimension only. In infinite
dimension `index` and `coindex` are `0`, since `sigNeg` and `sigPos` are bounded by
`Module.finrank`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press,
  1983, chapter 2.
* Serge Lang, *Differential and Riemannian Manifolds*, Graduate Texts in Mathematics 160,
  Springer, 1995, chapter V, §6.

## Tags

pseudo-inner product, nondegenerate bilinear form, musical isomorphism, index raising, signature
-/

@[expose] public section

open Module QuadraticMap RCLike ComplexConjugate

/-! ## The class -/

/-- A topological module over `ℝ` or `ℂ` with a continuous nondegenerate Hermitian form.
Positivity is not assumed, so the topology of `E` is independent data.

Here `Pseudo` means *indefinite*, as in "pseudo-Riemannian", not the usual Mathlib sense of
dropping a separation axiom: nondegeneracy is retained. -/
class PseudoInnerProductSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] extends Inner 𝕜 E where
  /-- The pairing as a continuous sesquilinear map, conjugate-linear in the first slot like
  Mathlib's `innerSL`. It sends a vector to its metric covector `♭ v`. -/
  innerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜
  /-- The `Inner` structure is the one carried by `innerSL`. Both are stored, so that an
  `InnerProductSpace` supplies its own `Inner` instance and Mathlib's `inner_*` lemmas apply
  verbatim in the positive definite case. -/
  inner_eq_innerSL : ∀ v w : E, inner v w = innerSL v w
  /-- The pairing is conjugate-symmetric. Over `ℝ` this is plain symmetry. -/
  innerSL_conj_symm : ∀ v w : E, conj (innerSL v w) = innerSL w v
  /-- The pairing is nondegenerate: a vector pairing to zero with everything is itself zero. -/
  innerSL_nondegenerate : ∀ v : E, (∀ w : E, innerSL v w = 0) → v = 0

namespace PseudoInnerProductSpace

section Generic

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

section Basic

variable [PseudoInnerProductSpace 𝕜 E]

/-- The pairing evaluated through its continuous sesquilinear map.

The class field `inner_eq_innerSL` is the reverse direction, and is the one to feed to `simp` when
bilinearity is wanted: unfolding to `innerSL` lets the `ContinuousLinearMap.map_*` lemmas do the
algebra. Neither direction is `@[simp]`, so Mathlib's `inner` stays the normal form in the
positive-definite case. -/
lemma innerSL_apply (v w : E) : innerSL v w = inner 𝕜 v w :=
  (PseudoInnerProductSpace.inner_eq_innerSL v w).symm

lemma inner_conj_symm (v w : E) : conj (inner 𝕜 v w) = inner 𝕜 w v := by
  simp only [← innerSL_apply]; exact innerSL_conj_symm v w

lemma eq_zero_of_inner_eq_zero {v : E} (h : ∀ w : E, inner 𝕜 v w = 0) : v = 0 :=
  innerSL_nondegenerate v fun w ↦ (innerSL_apply v w).trans (h w)

lemma eq_zero_of_inner_right_eq_zero {w : E} (h : ∀ v : E, inner 𝕜 v w = 0) : w = 0 := by
  refine eq_zero_of_inner_eq_zero (𝕜 := 𝕜) fun v ↦ ?_
  have hv := congrArg conj (h v)
  rwa [inner_conj_symm, map_zero] at hv

/-! ### Sesquilinearity

These generalise Mathlib's root-level `inner_add_left` and friends from `InnerProductSpace` to the
present weaker class, so they live in this namespace (as `CStarModule.inner_add_right` does for
`CStarModule`). Each is immediate from the continuous sesquilinear map underlying the pairing.
With the namespace open, an unqualified `inner_add_left` is ambiguous with the root lemma. -/

@[simp] lemma inner_zero_left (w : E) : inner 𝕜 (0 : E) w = 0 := by
  simp [← innerSL_apply]

@[simp] lemma inner_zero_right (v : E) : inner 𝕜 v (0 : E) = 0 := by
  simp [← innerSL_apply]

@[simp] lemma inner_add_left (u v w : E) :
    inner 𝕜 (u + v) w = inner 𝕜 u w + inner 𝕜 v w := by
  simp [← innerSL_apply]

@[simp] lemma inner_add_right (u v w : E) :
    inner 𝕜 u (v + w) = inner 𝕜 u v + inner 𝕜 u w := by
  simp [← innerSL_apply]

@[simp] lemma inner_neg_left (v w : E) : inner 𝕜 (-v) w = -inner 𝕜 v w := by
  simp [← innerSL_apply]

@[simp] lemma inner_neg_right (v w : E) : inner 𝕜 v (-w) = -inner 𝕜 v w := by
  simp [← innerSL_apply]

@[simp] lemma inner_sub_left (u v w : E) :
    inner 𝕜 (u - v) w = inner 𝕜 u w - inner 𝕜 v w := by
  simp [← innerSL_apply]

@[simp] lemma inner_sub_right (u v w : E) :
    inner 𝕜 u (v - w) = inner 𝕜 u v - inner 𝕜 u w := by
  simp [← innerSL_apply]

@[simp] lemma inner_smul_right (c : 𝕜) (v w : E) :
    inner 𝕜 v (c • w) = c * inner 𝕜 v w := by
  simp [← innerSL_apply]

/-- The first slot is *conjugate*-linear, as for `InnerProductSpace`. Over `ℝ` use
`real_inner_smul_left`. -/
@[simp] lemma inner_smul_left (c : 𝕜) (v w : E) :
    inner 𝕜 (c • v) w = conj c * inner 𝕜 v w := by
  simp [← innerSL_apply]

end Basic

/-! ## Riemannian geometry as a special case -/

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every inner product space is a pseudo-inner product space: positive definiteness is in
particular nondegeneracy.

The `Inner` field is Mathlib's own instance, so `inner 𝕜` denotes the same function on the nose:
every `inner_*` lemma applies verbatim and no bridging lemma is needed. -/
noncomputable instance (priority := 100) _root_.InnerProductSpace.toPseudoInnerProductSpace :
    PseudoInnerProductSpace 𝕜 F where
  toInner := inferInstance
  innerSL := _root_.innerSL 𝕜
  inner_eq_innerSL _ _ := rfl
  innerSL_conj_symm v w := _root_.inner_conj_symm w v
  innerSL_nondegenerate v hv := (inner_self_eq_zero (𝕜 := 𝕜)).mp (hv v)

/-- On an inner product space the form of `InnerProductSpace.toPseudoInnerProductSpace` is
Mathlib's `innerSL`. -/
@[simp] lemma innerSL_eq_innerSL : (innerSL : F →L⋆[𝕜] F →L[𝕜] 𝕜) = _root_.innerSL 𝕜 := rfl

end InnerProduct

end Generic

section RealTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-! ## The real case

Over `ℝ` conjugation is the identity, so the pairing is a genuine symmetric bilinear form. This is
the setting of pseudo-Riemannian geometry. -/

section Real

variable [PseudoInnerProductSpace ℝ E]

lemma inner_comm (v w : E) : inner ℝ v w = inner ℝ w v := by
  simpa using inner_conj_symm (𝕜 := ℝ) v w

lemma real_inner_smul_left (c : ℝ) (v w : E) :
    inner ℝ (c • v) w = c * inner ℝ v w := by
  simp

/-! ### The Levi-Civita rigidity identity -/

/-- A map `S` symmetric in its two arguments with `⟪S u v, w⟫ = -⟪S w v, u⟫` vanishes; only
symmetry and nondegeneracy of the form are used. Applied to the difference of two torsion-free
metric connections, this is the uniqueness of the Levi-Civita connection in every signature. -/
lemma eq_zero_of_symm_of_antisymm {S : E → E → E} (hsymm : ∀ u v, S u v = S v u)
    (hanti : ∀ u v w, inner ℝ (S u v) w = -inner ℝ (S w v) u) (u v : E) :
    S u v = 0 := by
  refine eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  have h1 := hanti u v w
  have h2 : inner ℝ (S w v) u = inner ℝ (S v w) u := by rw [hsymm w v]
  have h3 := hanti v w u
  have h4 : inner ℝ (S u w) v = inner ℝ (S w u) v := by rw [hsymm u w]
  have h5 := hanti w u v
  have h6 : inner ℝ (S v u) w = inner ℝ (S u v) w := by rw [hsymm v u]
  linarith


end Real

/-! ## The associated bilinear and quadratic forms -/

section Forms

variable [PseudoInnerProductSpace ℝ E]

lemma toBilinForm_isSymm : (innerSL (𝕜 := ℝ) (E := E)).toBilinForm.IsSymm :=
  ⟨fun v w ↦ by simpa [innerSL_apply (𝕜 := ℝ)] using (inner_comm v w)⟩

lemma toBilinForm_nondegenerate : (innerSL (𝕜 := ℝ) (E := E)).toBilinForm.Nondegenerate := by
  constructor
  · exact fun v hv ↦ eq_zero_of_inner_eq_zero fun w ↦ by simpa [innerSL_apply (𝕜 := ℝ)] using hv w
  · exact fun w hw ↦ eq_zero_of_inner_right_eq_zero fun v ↦ by
      simpa [innerSL_apply (𝕜 := ℝ)] using hw v

variable (E) in
/-- The quadratic form `v ↦ inner ℝ v v`. Its `sigNeg` is the index. -/
noncomputable def toQuadraticForm : QuadraticForm ℝ E := (innerSL (𝕜 := ℝ) (E := E)).toQuadraticForm

@[simp]
lemma toQuadraticForm_apply (v : E) : toQuadraticForm E v = inner ℝ v v := innerSL_apply v v

end Forms

/-! ## Building an instance from a bilinear form -/

section OfBilinForm

variable (E) in
/-- Build a pseudo-inner product from a symmetric nondegenerate bilinear form on a
finite-dimensional Hausdorff space. Continuity is automatic there, so no analytic input is
needed; this is how a concrete metric (Minkowski, Schwarzschild, FLRW) is supplied. -/
@[reducible] noncomputable def ofBilinForm [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm)
    (hn : B.Nondegenerate) : PseudoInnerProductSpace ℝ E where
  toInner := ⟨fun v w ↦ B v w⟩
  innerSL := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ B)
  inner_eq_innerSL _ _ := rfl
  innerSL_conj_symm v w := LinearMap.BilinForm.isSymm_def.mp hs v w
  innerSL_nondegenerate := hn.1

end OfBilinForm

/-! ## Musical isomorphisms -/

section Musical

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  [FiniteDimensional ℝ E] [PseudoInnerProductSpace ℝ E]

variable (E) in
/-- The musical isomorphism `♭ : E ≃L[ℝ] E⋆`, from `LinearMap.BilinForm.toDual` composed with the
identification of the algebraic and continuous duals in finite dimension. -/
noncomputable def flatEquiv : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    (((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.toDual toBilinForm_nondegenerate).trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)))

@[simp]
lemma flatEquiv_apply (v w : E) : flatEquiv E v w = inner ℝ v w := innerSL_apply v w

variable (E) in
/-- The musical isomorphism `♯ : E⋆ ≃L[ℝ] E`, inverse to `♭`. -/
noncomputable def sharpEquiv : (E →L[ℝ] ℝ) ≃L[ℝ] E := (flatEquiv E).symm

variable (E) in
/-- Index raising `♯ : E⋆ →L[ℝ] E`, as a continuous linear map. -/
noncomputable def sharpL : (E →L[ℝ] ℝ) →L[ℝ] E := (sharpEquiv E).toContinuousLinearMap

lemma sharpL_apply (ω : E →L[ℝ] ℝ) : sharpL E ω = sharpEquiv E ω := rfl

@[simp]
lemma sharpL_innerSL (v : E) : sharpL E (innerSL (𝕜 := ℝ) (E := E) v) = v :=
  (flatEquiv E).symm_apply_apply v

@[simp]
lemma innerSL_sharpL (ω : E →L[ℝ] ℝ) : innerSL (𝕜 := ℝ) (E := E) (sharpL E ω) = ω :=
  (flatEquiv E).apply_symm_apply ω

/-- Pairing with a raised covector is evaluation. -/
@[simp]
lemma inner_sharpL_right (v : E) (ω : E →L[ℝ] ℝ) :
    inner ℝ v (sharpL E ω) = ω v := by
  rw [inner_comm, ← innerSL_apply]
  exact congrFun (congrArg (fun f : E →L[ℝ] ℝ ↦ (f : E → ℝ)) (innerSL_sharpL ω)) v

/-- Pairing with a raised covector is evaluation. -/
@[simp]
lemma inner_sharpL_left (v : E) (ω : E →L[ℝ] ℝ) :
    inner ℝ (sharpL E ω) v = ω v := by
  rw [inner_comm]; exact inner_sharpL_right v ω

/-! ### The induced form on the dual -/

variable (E) in
/-- The form induced on `E⋆` by raising both indices, `(ω₁, ω₂) ↦ ω₁ (ω₂♯)`; for a metric tensor,
the inverse metric `g^{ab}`. -/
noncomputable def dualInnerSL : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E →L[ℝ] ℝ) (F' := (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    { toFun := fun ω : E →L[ℝ] ℝ ↦ ω.comp (sharpL E)
      map_add' := fun ω₁ ω₂ ↦ by ext ω; simp
      map_smul' := fun c ω ↦ by ext ω'; simp }

@[simp]
lemma dualInnerSL_apply (ω₁ ω₂ : E →L[ℝ] ℝ) :
    dualInnerSL E ω₁ ω₂ = ω₁ (sharpL E ω₂) := rfl

lemma dualInnerSL_eq_inner_sharpL (ω₁ ω₂ : E →L[ℝ] ℝ) :
    dualInnerSL E ω₁ ω₂ = inner ℝ (sharpL E ω₁) (sharpL E ω₂) := by
  rw [dualInnerSL_apply, inner_sharpL_left]

lemma dualInnerSL_symm (ω₁ ω₂ : E →L[ℝ] ℝ) :
    dualInnerSL E ω₁ ω₂ = dualInnerSL E ω₂ ω₁ := by
  simp only [dualInnerSL_eq_inner_sharpL]
  exact inner_comm _ _

lemma dualInnerSL_nondegenerate (ω : E →L[ℝ] ℝ)
    (h : ∀ η : E →L[ℝ] ℝ, dualInnerSL E ω η = 0) : ω = 0 := by
  ext v
  simpa only [dualInnerSL_apply, sharpL_innerSL, zero_apply]
    using h (innerSL (𝕜 := ℝ) (E := E) v)

variable (E) in
/-- `E⋆` with the inverse form. Deliberately a `def`: as an instance it would let typeclass
inference loop through iterated duals. -/
@[reducible] noncomputable def dual : PseudoInnerProductSpace ℝ (E →L[ℝ] ℝ) where
  toInner := ⟨fun ω η ↦ dualInnerSL E ω η⟩
  innerSL := dualInnerSL E
  inner_eq_innerSL _ _ := rfl
  innerSL_conj_symm ω η := dualInnerSL_symm ω η
  innerSL_nondegenerate := dualInnerSL_nondegenerate

end Musical

/-! ## The index -/

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-- The _index_, or negative inertia: the largest dimension of a subspace on which the form is
negative definite; `0` when `E` is infinite-dimensional. A positive definite form has index `0`
(`index_eq_zero_of_posDef`).

With `coindex` and `coindex_add_index_eq_finrank`, a statement can be phrased in either signature
convention: a Lorentzian form has index `1` in the `(-, +, …, +)` convention and coindex `1` in
the `(+, -, …, -)` one. -/
noncomputable def index : ℕ := sigNeg (toQuadraticForm E)

lemma index_def : index E = sigNeg (toQuadraticForm E) := rfl

/-- The _coindex_, or positive inertia: the largest dimension of a subspace on which the form is
positive definite; `0` when `E` is infinite-dimensional. -/
noncomputable def coindex : ℕ := sigPos (toQuadraticForm E)

lemma coindex_def : coindex E = sigPos (toQuadraticForm E) := rfl

/-- Nondegeneracy, restated: the quadratic form has trivial radical. -/
lemma radical_toQuadraticForm_eq_bot : (toQuadraticForm E).radical = ⊥ := by
  rw [QuadraticMap.radical_eq_ker_polarBilin, Submodule.eq_bot_iff]
  intro v hv
  refine eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  have h0 : QuadraticMap.polar (toQuadraticForm E) v w = 0 := by
    simpa using DFunLike.congr_fun (LinearMap.mem_ker.mp hv) w
  have hpolar : QuadraticMap.polar (toQuadraticForm E) v w = 2 * inner ℝ v w := by
    simp only [QuadraticMap.polar, toQuadraticForm_apply, inner_add_left, inner_add_right,
      inner_comm w v]
    ring
  linarith

variable {E} in
/-- A form of positive coindex lives on a finite-dimensional space: in infinite dimension
`Module.finrank` vanishes, and `sigPos` is bounded by it. -/
lemma finiteDimensional_of_coindex_pos (h : 0 < coindex E) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (lt_of_lt_of_le h (sigPos_le_finrank (toQuadraticForm E)))

variable {E} in
/-- A form of positive index lives on a finite-dimensional space. -/
lemma finiteDimensional_of_index_pos (h : 0 < index E) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (lt_of_lt_of_le h (sigNeg_le_finrank (toQuadraticForm E)))

variable {E} in
/-- Positive index is witnessed by a vector of negative square, the converse of
`one_le_index_of_neg`: a maximal negative definite subspace is nonzero. -/
lemma exists_inner_self_neg_of_index_ne_zero (h : index E ≠ 0) : ∃ v : E, inner ℝ v v < 0 := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_index_pos (Nat.pos_of_ne_zero h)
  obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q := toQuadraticForm E)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun hbot ↦ by
    rw [hbot, finrank_bot] at hW
    exact h hW.symm
  have hlt := hneg ⟨w, hwW⟩ fun hw ↦ hw0 (congrArg Subtype.val hw)
  simp only [QuadraticMap.restrict_apply, neg_apply, toQuadraticForm_apply] at hlt
  exact ⟨w, neg_pos.mp hlt⟩

variable {E} in
/-- Positive coindex is witnessed by a vector of positive square, the converse of
`one_le_coindex_of_pos`: a maximal positive definite subspace is nonzero. -/
lemma exists_inner_self_pos_of_coindex_ne_zero (h : coindex E ≠ 0) :
    ∃ v : E, 0 < inner ℝ v v := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_coindex_pos (Nat.pos_of_ne_zero h)
  obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q := toQuadraticForm E)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun hbot ↦ by
    rw [hbot, finrank_bot] at hW
    exact h hW.symm
  have hlt := hpos ⟨w, hwW⟩ fun hw ↦ hw0 (congrArg Subtype.val hw)
  simp only [QuadraticMap.restrict_apply, toQuadraticForm_apply] at hlt
  exact ⟨w, hlt⟩

variable [FiniteDimensional ℝ E]

/-- The two inertia indices add up to the dimension. The form is nondegenerate, so its radical
is trivial and Sylvester's law of inertia leaves nothing else. This is what lets a statement be
translated between the `(+, -, …, -)` and `(-, +, …, +)` conventions. -/
lemma coindex_add_index_eq_finrank : coindex E + index E = Module.finrank ℝ E := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := toQuadraticForm E)
  rwa [radical_toQuadraticForm_eq_bot, finrank_bot, Nat.add_zero] at h

variable {E} in
/-- One vector of negative square already forces positive index: the form is not Riemannian. -/
lemma one_le_index_of_neg {v : E} (hv : v ≠ 0) (h : inner ℝ v v < 0) : 1 ≤ index E := by
  have key : Module.finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ sigNeg (toQuadraticForm E) := by
    refine le_sigNeg_of_negDef _ fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hx (Subtype.ext (by simpa using hc.symm))
    have hval : toQuadraticForm E (x : E) = c * c * inner ℝ v v := by
      rw [← hc, ← toQuadraticForm_apply v, QuadraticMap.map_smul]
      simp [smul_eq_mul]
    simp only [QuadraticMap.restrict_apply, neg_apply, hval]
    nlinarith [mul_self_pos.mpr hc0]
  rwa [finrank_span_singleton hv] at key

variable {E} in
/-- One vector of positive square already forces positive coindex. -/
lemma one_le_coindex_of_pos {v : E} (hv : v ≠ 0) (h : 0 < inner ℝ v v) : 1 ≤ coindex E := by
  have key : Module.finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ sigPos (toQuadraticForm E) := by
    refine le_sigPos_of_posDef _ fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hx (Subtype.ext (by simpa using hc.symm))
    have hval : toQuadraticForm E (x : E) = c * c * inner ℝ v v := by
      rw [← hc, ← toQuadraticForm_apply v, QuadraticMap.map_smul]
      simp [smul_eq_mul]
    rw [QuadraticMap.restrict_apply, hval]
    exact mul_pos (mul_self_pos.mpr hc0) h
  rwa [finrank_span_singleton hv] at key

variable {E} in
/-- A positive definite form has index `0`. -/
lemma index_eq_zero_of_posDef (h : (toQuadraticForm E).PosDef) : index E = 0 := by
  obtain ⟨W, hW, hWneg⟩ :=
    exists_finrank_eq_sigNeg_and_negDef (Q := toQuadraticForm E)
  have hWbot : W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hxW : (⟨x, hx⟩ : W) ≠ 0 := fun hcontra ↦ hx0 (congrArg Subtype.val hcontra)
    have hlt : toQuadraticForm E x < 0 := by
      have := hWneg _ hxW
      simp only [QuadraticMap.restrict_apply, neg_apply] at this
      linarith
    exact absurd (h x hx0) (by linarith)
  simp [index, ← hW, hWbot]

/-- Raising both indices is an isometry, so the inverse metric on `E⋆` has the same index. -/
lemma index_dual_eq [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] :
    letI := dual E
    index (E →L[ℝ] ℝ) = index E := by
  have hfe : ∀ u : E, ((flatEquiv E u : E →L[ℝ] ℝ)) = innerSL u := fun u ↦ by
    ext w; simp [innerSL_apply]
  have key : ∀ u w : E, dualInnerSL E (flatEquiv E u) (flatEquiv E w) = innerSL u w := by
    intro u w
    rw [hfe u, hfe w, dualInnerSL_apply, sharpL_innerSL]
  exact (ContinuousLinearMap.sigNeg_toQuadraticForm_of_congr
    (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := E)) (dualInnerSL E)
    (flatEquiv E).toLinearEquiv key).symm

/-- A finite-dimensional real inner product space has index `0`. -/
@[simp]
lemma index_eq_zero_of_innerProductSpace (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : index F = 0 :=
  index_eq_zero_of_posDef fun v hv ↦ by
    simpa using real_inner_self_pos.mpr hv

end RealTheory

/-! ## The standard indefinite model -/

section Model

variable (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The continuous bilinear form `(v, w) ↦ ⟪v.1, w.1⟫ - ⟪v.2, w.2⟫` on `F × G`. -/
noncomputable def prodDiffSL : (F × G) →L[ℝ] (F × G) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ F G).precomp ℝ).comp
      ((_root_.innerSL ℝ).comp (ContinuousLinearMap.fst ℝ F G)) -
    ((ContinuousLinearMap.snd ℝ F G).precomp ℝ).comp
      ((_root_.innerSL ℝ).comp (ContinuousLinearMap.snd ℝ F G))

@[simp]
lemma prodDiffSL_apply (v w : F × G) :
    prodDiffSL F G v w = inner ℝ v.1 w.1 - inner ℝ v.2 w.2 := rfl

lemma prodDiffSL_symm (v w : F × G) : prodDiffSL F G v w = prodDiffSL F G w v := by
  rw [prodDiffSL_apply, prodDiffSL_apply, real_inner_comm w.1 v.1, real_inner_comm w.2 v.2]

lemma prodDiffSL_nondegenerate (v : F × G) (hv : ∀ w, prodDiffSL F G v w = 0) : v = 0 := by
  have h := hv (v.1, -v.2)
  simp only [prodDiffSL_apply, _root_.inner_neg_right, sub_neg_eq_add] at h
  have h1 : (0 : ℝ) ≤ inner ℝ v.1 v.1 := real_inner_self_nonneg
  have h2 : (0 : ℝ) ≤ inner ℝ v.2 v.2 := real_inner_self_nonneg
  have e1 : v.1 = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.mp (by linarith)
  have e2 : v.2 = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.mp (by linarith)
  exact Prod.ext e1 e2

/-- The pseudo-inner product `⟪(f, g), (f', g')⟫ = ⟪f, f'⟫ - ⟪g, g'⟫` on `F × G`, of coindex
`finrank ℝ F` and index `finrank ℝ G` (`coindex_prodDiff`, `index_prodDiff`). With `G := ℝ` it is
Lorentzian; `F := EuclideanSpace ℝ (Fin 3)`, `G := ℝ` is Minkowski space in the `(-, +, +, +)`
convention.

A `def`, used through `letI`: as an instance it would impose this indefinite form on every product
of inner product spaces. -/
@[reducible] noncomputable def prodDiff : PseudoInnerProductSpace ℝ (F × G) where
  toInner := ⟨fun v w ↦ prodDiffSL F G v w⟩
  innerSL := prodDiffSL F G
  inner_eq_innerSL _ _ := rfl
  -- over `ℝ` the conjugation is the identity, so this is plain symmetry of the form
  innerSL_conj_symm := prodDiffSL_symm F G
  innerSL_nondegenerate := prodDiffSL_nondegenerate F G

@[simp]
lemma prodDiff_inner (v w : F × G) :
    letI := prodDiff F G
    inner ℝ v w = inner ℝ v.1 w.1 - inner ℝ v.2 w.2 := rfl

section Signature

private lemma posDef_restrict_fst :
    letI := prodDiff F G
    ((toQuadraticForm (F × G)).restrict (Submodule.fst ℝ F G)).PosDef := by
  let _ := prodDiff F G
  rintro ⟨v, hv⟩ hne
  have hv2 : v.2 = 0 := by simpa [Submodule.fst] using hv
  have hv1 : v.1 ≠ 0 := fun h ↦ hne (Subtype.ext (Prod.ext h hv2))
  simpa [QuadraticMap.restrict_apply, hv2] using real_inner_self_pos.mpr hv1

private lemma posDef_restrict_snd :
    letI := prodDiff F G
    ((-toQuadraticForm (F × G)).restrict (Submodule.snd ℝ F G)).PosDef := by
  let _ := prodDiff F G
  rintro ⟨v, hv⟩ hne
  have hv1 : v.1 = 0 := by simpa [Submodule.snd] using hv
  have hv2 : v.2 ≠ 0 := fun h ↦ hne (Subtype.ext (Prod.ext hv1 h))
  simpa [QuadraticMap.restrict_apply, hv1] using real_inner_self_pos.mpr hv2

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- The model realises every signature. The positive part of `F × G` has dimension
`finrank ℝ F`. -/
lemma coindex_prodDiff :
    letI := prodDiff F G
    coindex (F × G) = Module.finrank ℝ F := by
  let _ := prodDiff F G
  have hF : Module.finrank ℝ F ≤ coindex (F × G) := by
    have h := le_sigPos_of_posDef (toQuadraticForm (F × G)) (posDef_restrict_fst F G)
    rwa [(Submodule.fstEquiv ℝ F G).finrank_eq] at h
  have hG : Module.finrank ℝ G ≤ index (F × G) := by
    have h := le_sigNeg_of_negDef (toQuadraticForm (F × G)) (posDef_restrict_snd F G)
    rwa [(Submodule.sndEquiv ℝ F G).finrank_eq] at h
  have hsum := coindex_add_index_eq_finrank (F × G)
  rw [Module.finrank_prod] at hsum
  lia

/-- The negative part of `F × G` has dimension `finrank ℝ G`; in particular every index is
attained, so `PseudoInnerProductSpace` is non-vacuous in every signature. -/
lemma index_prodDiff :
    letI := prodDiff F G
    index (F × G) = Module.finrank ℝ G := by
  let _ := prodDiff F G
  have hsum := coindex_add_index_eq_finrank (F × G)
  rw [Module.finrank_prod, coindex_prodDiff] at hsum
  lia

end Signature

end Model

end PseudoInnerProductSpace
