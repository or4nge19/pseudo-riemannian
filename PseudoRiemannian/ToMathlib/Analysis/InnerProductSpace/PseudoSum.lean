/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Rescale
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthogonal sums of pseudo-inner product spaces and their index

The index of an indefinite form is computed by exhibiting definite subspaces: a negative definite
subspace and a positive definite subspace whose dimensions add up to the dimension of the space
realise the index and the coindex, by Sylvester's law (`index_eq_finrank_of_neg_of_pos`).
Orthogonal sums of definite subspaces are definite (`inner_self_pos_of_mem_sup`), so the index
is additive on orthogonal sums. Two cases are recorded.

* An orthogonal sum `⟪v, w⟫ = ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` has index `index E₁ + index E₂`; with the
  fibre rescaled by `f² > 0`, this is the tangent space of a warped product.
* A hyperplane orthogonal to a non-null vector `x`, with `⟪x, x⟫ = c ≠ 0`, is nondegenerate, and
  `index E = index x^⊥ + [c < 0]`. This is the tangent space of a quadric `⟪y, y⟫ = c`.

No positivity is assumed anywhere, and the space carries no norm.

Orthogonal complements and nondegenerate subspaces are Mathlib's: `B.orthogonal K` and
`(B.restrict K).Nondegenerate` for the bilinear form `B = (innerSL ℝ).toBilinForm` of `⟪·, ·⟫`.

## Main definitions

* `PseudoInnerProductSpace.restrict K hK`: a subspace on which the form is nondegenerate
  (`(B.restrict K).Nondegenerate`), with the restricted pseudo-inner product.

## Main statements

* `PseudoInnerProductSpace.negDef_iff`, `posDef_iff`: definiteness on a subspace, read on the
  pairing.
* `PseudoInnerProductSpace.finrank_le_index`, `finrank_le_coindex`: definite subspaces bound the
  inertia indices.
* `PseudoInnerProductSpace.index_eq_finrank_of_neg_of_pos`: complementary definite subspaces
  compute the index.
* `PseudoInnerProductSpace.inner_self_pos_of_mem_sup`, `finrank_sup_of_orthogonal`: orthogonal
  sums of definite subspaces.
* `PseudoInnerProductSpace.injective_of_inner_eq`, `inner_self_pos_of_mem_map`: a map
  preserving a form up to a nonzero factor is injective, and a positive factor carries definite
  subspaces to definite subspaces.
* `PseudoInnerProductSpace.index_eq_add_of_inner_eq_add`, `coindex_eq_add_of_inner_eq_add`:
  **index additivity for orthogonal sums**, `index (E₁ ⊕ E₂) = index E₁ + index E₂`. With the
  scaling rule (`index_rescale_of_pos`, `index_rescale_of_neg`: `c < 0` exchanges index and
  coindex) this gives the index of any weighted sum `Q₁ ∘ fst + c • Q₂ ∘ snd`.
* `PseudoInnerProductSpace.mem_orthogonal`, `mem_orthogonal_span_singleton`,
  `restrict_nondegenerate_orthogonal_span_singleton`, `finrank_orthogonal_span_singleton`: `x^⊥`
  is a nondegenerate hyperplane when `⟪x, x⟫ ≠ 0`.
* `PseudoInnerProductSpace.range_eq_orthogonal_span_singleton`,
  `exists_eq_smul_add_of_injective`: an injective map of codimension one with image orthogonal to
  a non-null `x` has image `x^⊥`, and every vector splits along `x`.
* `PseudoInnerProductSpace.index_eq_add_of_isometry`: **an isometric hyperplane orthogonal to
  `x` has index `index E - [⟪x, x⟫ < 0]`**.
* `PseudoInnerProductSpace.index_eq_index_orthogonal_add`: `index E = index x^⊥ + [⟪x, x⟫ < 0]`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 2.
-/

@[expose] public section

open Module QuadraticMap

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-! ### Definite subspaces and the inertia indices -/

section Definite

/-- Negative definiteness of the quadratic form on a subspace, read on the pairing. -/
theorem negDef_iff {N : Submodule ℝ E} :
    ((-toQuadraticForm E).restrict N).PosDef ↔ ∀ v ∈ N, v ≠ 0 → inner ℝ v v < 0 := by
  refine ⟨fun h v hv hv0 ↦ ?_, fun h v hv ↦ ?_⟩
  · have := h ⟨v, hv⟩ (by simpa using hv0)
    simp only [QuadraticMap.restrict_apply, neg_apply, toQuadraticForm_apply] at this
    linarith
  · have := h v v.2 (by simpa using hv)
    simp only [QuadraticMap.restrict_apply, neg_apply, toQuadraticForm_apply]
    linarith

/-- Positive definiteness of the quadratic form on a subspace, read on the pairing. -/
theorem posDef_iff {P : Submodule ℝ E} :
    ((toQuadraticForm E).restrict P).PosDef ↔ ∀ v ∈ P, v ≠ 0 → 0 < inner ℝ v v := by
  refine ⟨fun h v hv hv0 ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h ⟨v, hv⟩ (by simpa using hv0)
  · simpa using h v v.2 (by simpa using hv)

variable [FiniteDimensional ℝ E]

/-- A negative definite subspace bounds the index from below. -/
theorem finrank_le_index {N : Submodule ℝ E} (hN : ∀ v ∈ N, v ≠ 0 → inner ℝ v v < 0) :
    finrank ℝ N ≤ index E :=
  le_sigNeg_of_negDef (toQuadraticForm E) (negDef_iff.mpr hN)

/-- A positive definite subspace bounds the coindex from below. -/
theorem finrank_le_coindex {P : Submodule ℝ E} (hP : ∀ v ∈ P, v ≠ 0 → 0 < inner ℝ v v) :
    finrank ℝ P ≤ coindex E :=
  le_sigPos_of_posDef (toQuadraticForm E) (posDef_iff.mpr hP)

/-- **Complementary definite subspaces compute the index.** A negative definite and a positive
definite subspace of complementary dimensions are maximal, by Sylvester's law. -/
theorem index_eq_finrank_of_neg_of_pos {N P : Submodule ℝ E}
    (hN : ∀ v ∈ N, v ≠ 0 → inner ℝ v v < 0) (hP : ∀ v ∈ P, v ≠ 0 → 0 < inner ℝ v v)
    (h : finrank ℝ N + finrank ℝ P = finrank ℝ E) : index E = finrank ℝ N := by
  have h1 := finrank_le_index hN
  have h2 := finrank_le_coindex hP
  have h3 := coindex_add_index_eq_finrank E
  lia

end Definite

/-! ### Orthogonal sums of definite subspaces -/

section Sum

/-- **An orthogonal sum of definite subspaces of the same sign is definite.** The sign is the
factor `ε`: `ε = -1` for negative and `ε = 1` for positive definiteness. -/
theorem inner_self_pos_of_mem_sup {ε : ℝ} {N₁ N₂ : Submodule ℝ E}
    (h₁ : ∀ v ∈ N₁, v ≠ 0 → 0 < ε * inner ℝ v v) (h₂ : ∀ v ∈ N₂, v ≠ 0 → 0 < ε * inner ℝ v v)
    (h : ∀ a ∈ N₁, ∀ b ∈ N₂, inner ℝ a b = 0) :
    ∀ v ∈ N₁ ⊔ N₂, v ≠ 0 → 0 < ε * inner ℝ v v := by
  intro v hv hv0
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  have hab := h a ha b hb
  have hba : inner ℝ b a = 0 := (inner_comm b a).trans hab
  have hsum : inner ℝ (a + b) (a + b) = inner ℝ a a + inner ℝ b b := by
    simp only [inner_add_left, inner_add_right, hab, hba]
    ring
  have ha' : 0 ≤ ε * inner ℝ a a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · exact (h₁ a ha ha0).le
  have hb' : 0 ≤ ε * inner ℝ b b := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · exact (h₂ b hb hb0).le
  rw [hsum, mul_add]
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb0 : b ≠ 0 := by simpa using hv0
    have := h₂ b hb hb0
    linarith
  · have := h₁ a ha ha0
    linarith

/-- Two orthogonal subspaces, one of them anisotropic, intersect trivially, so the dimension of
their sum is the sum of their dimensions. -/
theorem finrank_sup_of_orthogonal [FiniteDimensional ℝ E] {N₁ N₂ : Submodule ℝ E}
    (h₁ : ∀ v ∈ N₁, v ≠ 0 → inner ℝ v v ≠ 0) (h : ∀ a ∈ N₁, ∀ b ∈ N₂, inner ℝ a b = 0) :
    finrank ℝ ↥(N₁ ⊔ N₂) = finrank ℝ N₁ + finrank ℝ N₂ := by
  have hinf : N₁ ⊓ N₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h₁ v hv.1 hv0 (h v hv.1 v hv.2)
  have := Submodule.finrank_sup_add_finrank_inf_eq N₁ N₂
  rw [hinf, finrank_bot, add_zero] at this
  exact this

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [PseudoInnerProductSpace ℝ F]

/-- A linear map preserving the form up to a nonzero factor is injective: the form of the source
is nondegenerate. -/
theorem injective_of_inner_eq {A : F →ₗ[ℝ] E} {c : ℝ} (hc : c ≠ 0)
    (hA : ∀ u v, inner ℝ (A u) (A v) = c * inner ℝ u v) : Function.Injective A := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  refine eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun v ↦ ?_
  have h := hA u v
  rw [LinearMap.mem_ker.mp hu, inner_zero_left] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

/-- The image of a subspace definite of sign `ε` under a map scaling the form by `c > 0`. -/
theorem inner_self_pos_of_mem_map {ε c : ℝ} (hc : 0 < c) {A : F →ₗ[ℝ] E}
    (hA : ∀ u v, inner ℝ (A u) (A v) = c * inner ℝ u v) {N : Submodule ℝ F}
    (hN : ∀ v ∈ N, v ≠ 0 → 0 < ε * inner ℝ v v) :
    ∀ v ∈ N.map A, v ≠ 0 → 0 < ε * inner ℝ v v := by
  rintro _ ⟨u, hu, rfl⟩ hv0
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hv0 (map_zero A)
  rw [hA, mul_left_comm]
  exact mul_pos hc (hN u hu hu0)

end Sum

/-! ### Weighted products -/

section Product

variable {E₁ E₂ P : Type*} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [PseudoInnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
  [PseudoInnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [PseudoInnerProductSpace ℝ P]

/-- **Index additivity for orthogonal sums.** A form on `P ≅ E₁ × E₂` reading
`⟪v, w⟫ = ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`, the orthogonal sum `Q₁ ∘ fst + Q₂ ∘ snd`, has index
`index E₁ + index E₂`: maximal definite subspaces of the summands add up to maximal definite
subspaces of the sum. The identification `φ` lets `P` be a tangent space of a product rather
than the product itself; a weighted sum `⟪v₁, w₁⟫ + c ⟪v₂, w₂⟫` is the orthogonal sum with the
rescaled form `c ⟪·, ·⟫` on `E₂` (`rescale`, whose index is given by the scaling rule
`index_rescale_of_pos`, `index_rescale_of_neg`). -/
theorem index_eq_add_of_inner_eq_add (φ : P ≃ₗ[ℝ] E₁ × E₂)
    (h : ∀ v w : P, inner ℝ v w = inner ℝ (φ v).1 (φ w).1 + inner ℝ (φ v).2 (φ w).2) :
    index P = index E₁ + index E₂ := by
  have : FiniteDimensional ℝ P := LinearEquiv.finiteDimensional φ.symm
  let L₁ : E₁ →ₗ[ℝ] P := φ.symm.toLinearMap ∘ₗ LinearMap.inl ℝ E₁ E₂
  let L₂ : E₂ →ₗ[ℝ] P := φ.symm.toLinearMap ∘ₗ LinearMap.inr ℝ E₁ E₂
  have hL₁ (a a' : E₁) : inner ℝ (L₁ a) (L₁ a') = 1 * inner ℝ a a' := by
    simp [L₁, h]
  have hL₂ (b b' : E₂) : inner ℝ (L₂ b) (L₂ b') = 1 * inner ℝ b b' := by
    simp [L₂, h]
  have hL₁₂ (a : E₁) (b : E₂) : inner ℝ (L₁ a) (L₂ b) = 0 := by
    simp [L₁, L₂, h]
  have hinj₁ := injective_of_inner_eq one_ne_zero hL₁
  have hinj₂ := injective_of_inner_eq one_ne_zero hL₂
  obtain ⟨N₁, hN₁, hN₁d⟩ := exists_finrank_eq_sigNeg_and_negDef (toQuadraticForm E₁)
  obtain ⟨N₂, hN₂, hN₂d⟩ := exists_finrank_eq_sigNeg_and_negDef (toQuadraticForm E₂)
  obtain ⟨P₁, hP₁, hP₁d⟩ := exists_finrank_eq_sigPos_and_posDef (toQuadraticForm E₁)
  obtain ⟨P₂, hP₂, hP₂d⟩ := exists_finrank_eq_sigPos_and_posDef (toQuadraticForm E₂)
  have neg (Q : Submodule ℝ P) (hQ : ∀ v ∈ Q, v ≠ 0 → 0 < -1 * inner ℝ v v) :
      ∀ v ∈ Q, v ≠ 0 → inner ℝ v v < 0 := fun v hv hv0 ↦ by linarith [hQ v hv hv0]
  have pos (Q : Submodule ℝ P) (hQ : ∀ v ∈ Q, v ≠ 0 → 0 < 1 * inner ℝ v v) :
      ∀ v ∈ Q, v ≠ 0 → 0 < inner ℝ v v := fun v hv hv0 ↦ by linarith [hQ v hv hv0]
  have neg₁ := inner_self_pos_of_mem_map one_pos hL₁ (ε := -1) (N := N₁)
    fun v hv hv0 ↦ by linarith [negDef_iff.mp hN₁d v hv hv0]
  have neg₂ := inner_self_pos_of_mem_map one_pos hL₂ (ε := -1) (N := N₂)
    fun v hv hv0 ↦ by linarith [negDef_iff.mp hN₂d v hv hv0]
  have pos₁ := inner_self_pos_of_mem_map one_pos hL₁ (ε := 1) (N := P₁)
    fun v hv hv0 ↦ by linarith [posDef_iff.mp hP₁d v hv hv0]
  have pos₂ := inner_self_pos_of_mem_map one_pos hL₂ (ε := 1) (N := P₂)
    fun v hv hv0 ↦ by linarith [posDef_iff.mp hP₂d v hv hv0]
  have orth (S₁ : Submodule ℝ E₁) (S₂ : Submodule ℝ E₂) :
      ∀ a ∈ S₁.map L₁, ∀ b ∈ S₂.map L₂, inner ℝ a b = 0 := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    exact hL₁₂ a b
  have hNdim : finrank ℝ ↥(N₁.map L₁ ⊔ N₂.map L₂) = index E₁ + index E₂ := by
    rw [finrank_sup_of_orthogonal (fun v hv hv0 ↦ (neg _ neg₁ v hv hv0).ne) (orth N₁ N₂),
      ← (Submodule.equivMapOfInjective _ hinj₁ N₁).finrank_eq,
      ← (Submodule.equivMapOfInjective _ hinj₂ N₂).finrank_eq, hN₁, hN₂]
    rfl
  have hPdim : finrank ℝ ↥(P₁.map L₁ ⊔ P₂.map L₂) = coindex E₁ + coindex E₂ := by
    rw [finrank_sup_of_orthogonal (fun v hv hv0 ↦ (pos _ pos₁ v hv hv0).ne') (orth P₁ P₂),
      ← (Submodule.equivMapOfInjective _ hinj₁ P₁).finrank_eq,
      ← (Submodule.equivMapOfInjective _ hinj₂ P₂).finrank_eq, hP₁, hP₂]
    rfl
  rw [← hNdim]
  refine index_eq_finrank_of_neg_of_pos
    (neg _ (inner_self_pos_of_mem_sup neg₁ neg₂ (orth N₁ N₂)))
    (pos _ (inner_self_pos_of_mem_sup pos₁ pos₂ (orth P₁ P₂))) ?_
  rw [hNdim, hPdim, φ.finrank_eq, Module.finrank_prod, ← coindex_add_index_eq_finrank E₁,
    ← coindex_add_index_eq_finrank E₂]
  ring

/-- **Coindex additivity for orthogonal sums**, the companion of `index_eq_add_of_inner_eq_add`. -/
theorem coindex_eq_add_of_inner_eq_add (φ : P ≃ₗ[ℝ] E₁ × E₂)
    (h : ∀ v w : P, inner ℝ v w = inner ℝ (φ v).1 (φ w).1 + inner ℝ (φ v).2 (φ w).2) :
    coindex P = coindex E₁ + coindex E₂ := by
  have : FiniteDimensional ℝ P := LinearEquiv.finiteDimensional φ.symm
  have hi := index_eq_add_of_inner_eq_add φ h
  have hP := coindex_add_index_eq_finrank P
  have h₁ := coindex_add_index_eq_finrank E₁
  have h₂ := coindex_add_index_eq_finrank E₂
  rw [φ.finrank_eq, Module.finrank_prod] at hP
  lia

/-- Index additivity for a weighted product `⟪v₁, w₁⟫ + c ⟪v₂, w₂⟫`, `c > 0`: the orthogonal sum
with the rescaled form on `E₂`, which has the index of `E₂` by the scaling rule. -/
@[deprecated index_eq_add_of_inner_eq_add (since := "2026-10-15")]
theorem index_eq_add_of_inner_eq (φ : P ≃ₗ[ℝ] E₁ × E₂) {c : ℝ} (hc : 0 < c)
    (h : ∀ v w : P, inner ℝ v w = inner ℝ (φ v).1 (φ w).1 + c * inner ℝ (φ v).2 (φ w).2) :
    index P = index E₁ + index E₂ := by
  have : NeZero c := ⟨hc.ne'⟩
  have h' (v w : P) : inner ℝ v w = inner ℝ (φ v).1 (φ w).1 +
      (letI := rescale (V := E₂) c; inner ℝ (φ v).2 (φ w).2) := by
    rw [inner_rescale]
    exact h v w
  have key : index P = index E₁ + (letI := rescale (V := E₂) c; index E₂) :=
    letI := rescale (V := E₂) c
    index_eq_add_of_inner_eq_add φ h'
  rwa [index_rescale_of_pos hc] at key

end Product

/-! ### Hyperplanes orthogonal to a non-null vector -/

section Hyperplane

variable {K : Submodule ℝ E}

/-- **Orthogonality for a pseudo-inner product**: `v` lies in the orthogonal complement
`K^⊥` of Mathlib's `LinearMap.BilinForm.orthogonal`, for the bilinear form `⟪·, ·⟫`, exactly when
`⟪u, v⟫ = 0` for all `u ∈ K`. -/
theorem mem_orthogonal {v : E} :
    v ∈ (innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal K ↔ ∀ u ∈ K, inner ℝ u v = 0 := by
  simp [LinearMap.BilinForm.mem_orthogonal_iff, PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ)]

theorem mem_orthogonal_span_singleton {x v : E} :
    v ∈ (innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal (ℝ ∙ x) ↔ inner ℝ x v = 0 := by
  rw [mem_orthogonal]
  refine ⟨fun h ↦ h x (Submodule.mem_span_singleton_self x), fun h u hu ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  simp [h]

variable (K) in
/-- The orthogonal complement `K^⊥ = {v | ∀ u ∈ K, ⟪u, v⟫ = 0}`. -/
@[deprecated LinearMap.BilinForm.orthogonal (since := "2026-10-15")]
noncomputable def orthogonal : Submodule ℝ E :=
  LinearMap.BilinForm.orthogonal (innerSL (𝕜 := ℝ) (E := E)).toBilinForm K

variable (K) in
/-- **The restricted pseudo-inner product** on a subspace `K` on which the form is nondegenerate,
`(B.restrict K).Nondegenerate` for the bilinear form `B = ⟪·, ·⟫`: the pullback of the form along
the inclusion. Deliberately a `def`, used through `letI`. -/
@[reducible] noncomputable def restrict
    (hK : ((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.restrict K).Nondegenerate) :
    PseudoInnerProductSpace ℝ K where
  toInner := ⟨fun v w ↦ inner ℝ (v : E) (w : E)⟩
  innerSL := ContinuousLinearMap.precomp ℝ K.subtypeL ∘L
    ((innerSL (𝕜 := ℝ) (E := E) : E →L[ℝ] E →L[ℝ] ℝ) ∘L K.subtypeL)
  inner_eq_innerSL v w := (innerSL_apply (v : E) (w : E)).symm
  innerSL_conj_symm v w := innerSL_conj_symm (v : E) (w : E)
  innerSL_nondegenerate v hv := hK.1 v hv

/-- **The orthogonal complement of a non-null vector is nondegenerate.** -/
theorem restrict_nondegenerate_orthogonal_span_singleton {x : E} (hx : inner ℝ x x ≠ 0) :
    ((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.restrict
      ((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal (ℝ ∙ x))).Nondegenerate :=
  LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton _ toBilinForm_nondegenerate
    toBilinForm_isSymm.isRefl (by simpa [PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ)] using hx)

/-- The orthogonal complement of a non-null vector is nondegenerate, read on the pairing. -/
@[deprecated restrict_nondegenerate_orthogonal_span_singleton (since := "2026-10-15")]
theorem nondegenerate_orthogonal_span_singleton {x : E} (hx : inner ℝ x x ≠ 0) :
    ∀ v ∈ orthogonal (ℝ ∙ x), (∀ w ∈ orthogonal (ℝ ∙ x), inner ℝ v w = 0) → v = 0 :=
  fun v hv h ↦ congrArg Subtype.val <| (restrict_nondegenerate_orthogonal_span_singleton hx).1
    ⟨v, hv⟩ fun w ↦ (innerSL_apply (v : E) (w : E)).trans (h w w.2)

/-- `x^⊥` is a hyperplane when `⟪x, x⟫ ≠ 0`. -/
theorem finrank_orthogonal_span_singleton [FiniteDimensional ℝ E] {x : E}
    (hx : inner ℝ x x ≠ 0) :
    finrank ℝ ((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal (ℝ ∙ x)) + 1 =
      finrank ℝ E := by
  have hB : (innerSL (𝕜 := ℝ) (E := E)).toBilinForm x x ≠ 0 := by
    simpa [PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ)] using hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have := Submodule.finrank_add_eq_of_isCompl
    (LinearMap.BilinForm.isCompl_span_singleton_orthogonal hB)
  rw [finrank_span_singleton hx0] at this
  rw [← this, add_comm]

/-- **An injective map of codimension one with image orthogonal to a non-null vector `x` has
image `x^⊥`.** -/
theorem range_eq_orthogonal_span_singleton {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] {A : F →ₗ[ℝ] E} (hA : Function.Injective A)
    {x : E} (hx : ∀ u, inner ℝ x (A u) = 0) (hxx : inner ℝ x x ≠ 0)
    (hdim : finrank ℝ E = finrank ℝ F + 1) :
    LinearMap.range A = (innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal (ℝ ∙ x) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact mem_orthogonal_span_singleton.mpr (hx u)
  · rw [LinearMap.finrank_range_of_inj hA]
    have := finrank_orthogonal_span_singleton hxx
    lia

/-- **Every vector splits along a non-null normal line**: if `A` is injective of codimension one
with image orthogonal to `x`, then `z = (⟪x, z⟫ / ⟪x, x⟫) x + A u` for some `u`. -/
theorem exists_eq_smul_add_of_injective {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] {A : F →ₗ[ℝ] E} (hA : Function.Injective A)
    {x : E} (hx : ∀ u, inner ℝ x (A u) = 0) (hxx : inner ℝ x x ≠ 0)
    (hdim : finrank ℝ E = finrank ℝ F + 1) (z : E) :
    ∃ u, z = (inner ℝ x z / inner ℝ x x) • x + A u := by
  have hmem : z - (inner ℝ x z / inner ℝ x x) • x ∈ LinearMap.range A := by
    rw [range_eq_orthogonal_span_singleton hA hx hxx hdim, mem_orthogonal_span_singleton,
      inner_sub_right, inner_smul_right]
    field_simp
    ring
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, by rw [hu]; abel⟩

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [PseudoInnerProductSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]

/-- **Index of a hypersurface.** If `A` embeds `F` isometrically as a hyperplane orthogonal to `x`,
with `⟪x, x⟫ ≠ 0`, then `index E = index F + 1` when `x` is timelike (`⟪x, x⟫ < 0`), and
`index E = index F` otherwise. -/
theorem index_eq_add_of_isometry (A : F →ₗ[ℝ] E) (hA : ∀ u v, inner ℝ (A u) (A v) = inner ℝ u v)
    {x : E} (hx : ∀ u, inner ℝ x (A u) = 0) (hxx : inner ℝ x x ≠ 0)
    (hdim : finrank ℝ E = finrank ℝ F + 1) :
    index E = index F + if inner ℝ x x < 0 then 1 else 0 := by
  have hA' (u v : F) : inner ℝ (A u) (A v) = 1 * inner ℝ u v := by rw [hA, one_mul]
  have hinj := injective_of_inner_eq one_ne_zero hA'
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hxx
  obtain ⟨N, hN, hNd⟩ := exists_finrank_eq_sigNeg_and_negDef (toQuadraticForm F)
  obtain ⟨P, hP, hPd⟩ := exists_finrank_eq_sigPos_and_posDef (toQuadraticForm F)
  have negN := inner_self_pos_of_mem_map one_pos hA' (ε := -1) (N := N)
    fun v hv hv0 ↦ by linarith [negDef_iff.mp hNd v hv hv0]
  have posP := inner_self_pos_of_mem_map one_pos hA' (ε := 1) (N := P)
    fun v hv hv0 ↦ by linarith [posDef_iff.mp hPd v hv hv0]
  have hS (ε : ℝ) (hε : 0 < ε * inner ℝ x x) :
      ∀ v ∈ ℝ ∙ x, v ≠ 0 → 0 < ε * inner ℝ v v := by
    intro v hv hv0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hv0
    simp only [real_inner_smul_left, inner_smul_right]
    have : 0 < t * t := mul_self_pos.mpr ht
    nlinarith
  have orth (S : Submodule ℝ F) : ∀ a ∈ S.map A, ∀ b ∈ ℝ ∙ x, inner ℝ a b = 0 := by
    rintro _ ⟨a, -, rfl⟩ b hb
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [inner_smul_right, inner_comm, hx, mul_zero]
  have hdS (S : Submodule ℝ F) (ε : ℝ) (hε : 0 < ε * inner ℝ x x)
      (hSd : ∀ v ∈ S.map A, v ≠ 0 → 0 < ε * inner ℝ v v) :
      finrank ℝ ↥(S.map A ⊔ ℝ ∙ x) = finrank ℝ S + 1 := by
    rw [finrank_sup_of_orthogonal (fun v hv hv0 h0 ↦ by simpa [h0] using hSd v hv hv0)
      (orth S), ← (Submodule.equivMapOfInjective _ hinj S).finrank_eq,
      finrank_span_singleton hx0]
  have hsum := coindex_add_index_eq_finrank F
  split_ifs with hneg
  · have hε : 0 < -1 * inner ℝ x x := by linarith
    have hNS := inner_self_pos_of_mem_sup negN (hS (-1) hε) (orth N)
    rw [index_eq_finrank_of_neg_of_pos (N := N.map A ⊔ ℝ ∙ x) (P := P.map A)
      (fun v hv hv0 ↦ by linarith [hNS v hv hv0])
      (fun v hv hv0 ↦ by linarith [posP v hv hv0]) ?_, hdS N (-1) hε negN, hN]
    · rfl
    · rw [hdS N (-1) hε negN, ← (Submodule.equivMapOfInjective _ hinj P).finrank_eq, hN, hP,
        hdim]
      change index F + 1 + coindex F = _
      lia
  · have hε : 0 < 1 * inner ℝ x x := by
      rcases lt_or_gt_of_ne hxx with h | h
      · exact absurd h hneg
      · linarith
    have hPS := inner_self_pos_of_mem_sup posP (hS 1 hε) (orth P)
    rw [index_eq_finrank_of_neg_of_pos (N := N.map A) (P := P.map A ⊔ ℝ ∙ x)
      (fun v hv hv0 ↦ by linarith [negN v hv hv0])
      (fun v hv hv0 ↦ by linarith [hPS v hv hv0]) ?_,
      ← (Submodule.equivMapOfInjective _ hinj N).finrank_eq, hN]
    · rfl
    · rw [hdS P 1 hε posP, ← (Submodule.equivMapOfInjective _ hinj N).finrank_eq, hN, hP, hdim]
      change index F + (coindex F + 1) = _
      lia

/-- **The index of `x^⊥`.** For `⟪x, x⟫ ≠ 0`, the orthogonal complement carries the restricted
nondegenerate form, and `index E = index x^⊥ + 1` exactly when `x` is timelike. -/
theorem index_eq_index_orthogonal_add {x : E} (hx : inner ℝ x x ≠ 0) :
    letI := restrict _ (restrict_nondegenerate_orthogonal_span_singleton hx)
    index E = index ((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal (ℝ ∙ x)) +
      if inner ℝ x x < 0 then 1 else 0 := by
  let _ := restrict _ (restrict_nondegenerate_orthogonal_span_singleton hx)
  exact index_eq_add_of_isometry
    ((innerSL (𝕜 := ℝ) (E := E)).toBilinForm.orthogonal (ℝ ∙ x)).subtype (fun _ _ ↦ rfl)
    (fun u ↦ mem_orthogonal_span_singleton.mp u.2) hx
    (finrank_orthogonal_span_singleton hx).symm

end Hyperplane

end PseudoInnerProductSpace
