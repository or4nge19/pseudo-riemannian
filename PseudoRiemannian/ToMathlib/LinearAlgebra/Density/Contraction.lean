/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.Quotient
public import Mathlib.LinearAlgebra.Matrix.Basis
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Alternating.Contract
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Basic

/-!
# Contraction of a density with vectors

A density `ρ` of degree `κ ⊕ ι` on `V`, contracted with vectors `t : κ → V` and read on frames of
a submodule `F`, is the density `b ↦ ρ (Sum.elim t b)` of `F` when `F` has a basis indexed by `ι`,
and `0` otherwise: the factorization of a top-degree density along `F`. It depends on `t` only
modulo `F` and scales by `χ (det A)` when a matrix `A` moves `t`, so it descends to a density of
degree `κ` on `V ⧸ F` with values in the densities of `F`. Everything holds over a commutative
ring. For alternating maps of any degree, as in Bourbaki (*Variétés* 11.4.1), see
`AlternatingMap.contract`.

## Main definitions

* `Module.Density.contract F ρ t`: the density `b ↦ ρ (Sum.elim t b)` of `F`.
* `Module.Density.contractQuotient F ρ`: the density `[t] ↦ contract F ρ t` of degree `κ` on
  `V ⧸ F`, with values in the densities of `F`.

## Main statements

* `Module.Density.apply_sum_smul`: a density scales by `χ (det A)` when a matrix `A` moves a frame,
  a basis or not.
* `Module.Density.contract_eq_of_sub_mem`, `Module.Density.contract_sum_smul`: only the classes of
  the `t i` modulo `F` matter, and the character law in `t`.
* `Module.Density.contract_eq_comap`, `Module.Density.contract_domDomCongr_apply_cons`: with no
  contracted vector the pullback along `F.subtype`; with one in front, `Fin.cons`.
* `Module.Density.contractQuotient_mk`: the descended density on classes.

## Implementation notes

`Module.Density.contractQuotient` reads a frame of `V ⧸ F` through `Quotient.finChoice`, so it asks
`Fintype κ` and `DecidableEq κ`; its value does not depend on them.

## References

* N. Bourbaki, *Algèbre*, III, §8.3, Proposition 5 (`det (X Y) = det X det Y` over a commutative
  ring) and §8.6 (block triangular matrices).
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.4.1.
-/

@[expose] public section

open Module Function Set

noncomputable section

/-- A basis `(t, b)` of `V`, with `b` spanning `F`, gives the basis `t` modulo `F` of `V ⧸ F`. -/
theorem Submodule.linearIndependent_and_span_mkQ_comp {K V κ ι : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [Finite κ] [Finite ι] {F : Submodule K V} {t : κ → V}
    {b : ι → F} (hb : span K (range b) = ⊤)
    (hv : LinearIndependent K (Sum.elim t (F.subtype ∘ b)) ∧
      span K (range (Sum.elim t (F.subtype ∘ b))) = ⊤) :
    LinearIndependent K (F.mkQ ∘ t) ∧ span K (range (F.mkQ ∘ t)) = ⊤ := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  have hF : span K (range (F.subtype ∘ b)) = F := by
    rw [range_comp, span_image, hb, map_subtype_top]
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc ↦ ?_, ?_⟩
  · have hc' : ∑ i, c i • t i ∈ span K (range (F.subtype ∘ b)) := by
      rw [hF, ← Quotient.mk_eq_zero, ← mkQ_apply, map_sum]
      simpa using hc
    obtain ⟨d, hd⟩ := (mem_span_range_iff_exists_fun K).1 hc'
    refine fun i ↦ Fintype.linearIndependent_iff.1 hv.1 (Sum.elim c (-d)) ?_ (.inl i)
    simp [Fintype.sum_sum_type, ← hd]
  · rw [range_comp, span_image, map_mkQ_eq_top, eq_top_iff, ← hv.2, Sum.elim_range, span_union]
    exact sup_le le_sup_right (hF.le.trans le_sup_left)

namespace Module.Density

variable {K : Type*} [CommRing K] {V W κ ι : Type*} [AddCommGroup V] [Module K V] {R : Type*}
  [CommSemiring R] {χ : MulChar K R} [AddCommGroup W] [Module R W]

/-- **The character law on frames**: a density scales by `χ (det A)` when a matrix `A` moves a
frame `v` to `k ↦ ∑ l, A l k • v l`, whether `v` is a basis or not. -/
theorem apply_sum_smul [Fintype ι] [DecidableEq ι] (ρ : Module.Density χ V W ι)
    (A : Matrix ι ι K) (v : ι → V) : ρ (fun k ↦ ∑ l, A l k • v l) = χ A.det • ρ v := by
  rcases isEmpty_or_nonempty (Basis ι K V) with hV | hV
  · rw [ρ.apply_eq_zero_of_isEmpty, ρ.apply_eq_zero_of_isEmpty, smul_zero]
  obtain ⟨e⟩ := hV
  have hM : e.toMatrix (fun k ↦ ∑ l, A l k • v l) = e.toMatrix v * A := by
    ext i k
    simp [Basis.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [ρ.apply_eq_det_smul e, ρ.apply_eq_det_smul e v, e.det_apply, e.det_apply, hM, Matrix.det_mul,
    mul_comm (Matrix.det _), map_mul, mul_smul]

open Classical in
/-- The **contraction** of a density of degree `κ ⊕ ι` on `V` with vectors `t : κ → V`, on the
submodule `F`: the density `b ↦ ρ (Sum.elim t b)` of `F` when `F` has a basis indexed by `ι`
(`Module.Density.contract_apply`), `0` otherwise. -/
def contract [Finite κ] [Finite ι] (F : Submodule K V) (ρ : Module.Density χ V W (κ ⊕ ι))
    (t : κ → V) : Module.Density χ F W ι :=
  if hF : Nonempty (Basis ι K F) then
    ⟨fun b ↦ ρ (Sum.elim t (F.subtype ∘ b)), fun L b ↦ by
      have := Fintype.ofFinite κ
      have := Fintype.ofFinite ι
      rcases isEmpty_or_nonempty (Basis (κ ⊕ ι) K V) with hV | hV
      · rw [ρ.apply_eq_zero_of_isEmpty, ρ.apply_eq_zero_of_isEmpty, smul_zero]
      · rw [ρ.apply_eq_det_smul hV.some, ρ.apply_eq_det_smul hV.some (Sum.elim t _),
          ← AlternatingMap.contract_apply F, ← AlternatingMap.contract_apply F,
          AlternatingMap.apply_comp_eq_det_smul hF.some, smul_eq_mul, map_mul, mul_smul],
      fun b hb ↦ by
      have := Fintype.ofFinite κ
      have := Fintype.ofFinite ι
      rcases isEmpty_or_nonempty (Basis (κ ⊕ ι) K V) with hV | hV
      · exact ρ.apply_eq_zero_of_isEmpty _
      · rw [ρ.apply_eq_det_smul hV.some, ← AlternatingMap.contract_apply F,
          AlternatingMap.eq_smul_basis_det hF.some (hV.some.det.contract F t),
          _root_.smul_apply, smul_eq_mul, map_mul,
          χ.map_nonunit (mt hF.some.is_basis_iff_det.2 hb), mul_zero, zero_smul]⟩
  else 0

section Contract

variable [Finite κ] [Finite ι] (F : Submodule K V)

@[simp]
theorem contract_apply [h : Nonempty (Basis ι K F)] (ρ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V)
    (b : ι → F) : contract F ρ t b = ρ (Sum.elim t (F.subtype ∘ b)) := by
  rw [contract, dite_eq_left h]
  rfl

theorem contract_of_isEmpty [IsEmpty (Basis ι K F)] (ρ : Module.Density χ V W (κ ⊕ ι))
    (t : κ → V) : contract F ρ t = 0 :=
  eq_zero_of_isEmpty _

@[simp]
theorem contract_zero (t : κ → V) : contract F (0 : Module.Density χ V W (κ ⊕ ι)) t = 0 := by
  rcases isEmpty_or_nonempty (Basis ι K F) with h | h
  · exact contract_of_isEmpty F 0 t
  · exact ext fun b ↦ by rw [contract_apply, zero_apply, zero_apply]

theorem contract_add (ρ σ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V) :
    contract F (ρ + σ) t = contract F ρ t + contract F σ t := by
  rcases isEmpty_or_nonempty (Basis ι K F) with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [contract_apply, add_apply, add_apply, contract_apply, contract_apply]

theorem contract_smul (c : R) (ρ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V) :
    contract F (c • ρ) t = c • contract F ρ t := by
  rcases isEmpty_or_nonempty (Basis ι K F) with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [contract_apply, smul_apply, smul_apply, contract_apply]

/-- The contraction with `t`, linear in the density. -/
def contractₗ (t : κ → V) : Module.Density χ V W (κ ⊕ ι) →ₗ[R] Module.Density χ F W ι where
  toFun ρ := contract F ρ t
  map_add' ρ σ := contract_add F ρ σ t
  map_smul' c ρ := contract_smul F c ρ t

@[simp]
theorem contractₗ_apply (t : κ → V) (ρ : Module.Density χ V W (κ ⊕ ι)) :
    contractₗ (R := R) F t ρ = contract F ρ t :=
  rfl

/-- **Only the classes modulo `F` matter**: the contraction of a density depends on the vectors
`t` only modulo `F`. -/
theorem contract_eq_of_sub_mem (ρ : Module.Density χ V W (κ ⊕ ι)) {t t' : κ → V}
    (h : ∀ i, t i - t' i ∈ F) : contract F ρ t = contract F ρ t' := by
  rcases isEmpty_or_nonempty (Basis ι K F) with hF | hF
  · exact Subsingleton.elim _ _
  refine ext fun b ↦ ?_
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  classical
  rw [contract_apply, contract_apply]
  rcases isEmpty_or_nonempty (Basis (κ ⊕ ι) K V) with hV | hV
  · rw [ρ.apply_eq_zero_of_isEmpty, ρ.apply_eq_zero_of_isEmpty]
  · rw [ρ.apply_eq_det_smul hV.some, ρ.apply_eq_det_smul hV.some (Sum.elim t' _),
      ← AlternatingMap.contract_apply F, ← AlternatingMap.contract_apply F,
      AlternatingMap.contract_eq_of_sub_mem hF.some hF.some.span_eq le_rfl _ h]

/-- **The character law in `t`**: moving the contracted vectors by a matrix `A` scales the
contraction by `χ (det A)`. -/
theorem contract_sum_smul [Fintype κ] [DecidableEq κ] (ρ : Module.Density χ V W (κ ⊕ ι))
    (A : Matrix κ κ K) (t : κ → V) :
    contract F ρ (fun i ↦ ∑ j, A j i • t j) = χ A.det • contract F ρ t := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty (Basis ι K F) with hF | hF
  · rw [contract_of_isEmpty, contract_of_isEmpty, smul_zero]
  refine ext fun b ↦ ?_
  have hv : Sum.elim (fun i ↦ ∑ j, A j i • t j) (F.subtype ∘ b) =
      fun k ↦ ∑ l, Matrix.fromBlocks A 0 0 1 l k • Sum.elim t (F.subtype ∘ b) l := by
    funext k
    rcases k with i | i <;> simp [Fintype.sum_sum_type, Matrix.one_apply]
  rw [smul_apply, contract_apply, contract_apply, hv, apply_sum_smul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- With no contracted vector, the contraction is the pullback along the inclusion of `F`. -/
theorem contract_eq_comap [Fintype ι] [IsEmpty κ] (ρ : Module.Density χ V W (κ ⊕ ι))
    (t : κ → V) : contract F ρ t = comap F.subtype (ρ.domDomCongr (Equiv.emptySum κ ι)) := by
  rcases isEmpty_or_nonempty (Basis ι K F) with hF | hF
  · exact Subsingleton.elim _ _
  refine ext fun b ↦ ?_
  rw [contract_apply, comap_apply, domDomCongr_apply]
  congr 1
  funext k
  rcases k with k | i
  · exact isEmptyElim k
  · rfl

/-- On the class of a frame whose classes form a basis `e` of `V ⧸ F`, the contraction is the line
law of `e`. -/
theorem contract_eq_det_smul [Fintype κ] [DecidableEq κ] (ρ : Module.Density χ V W (κ ⊕ ι))
    (e : Basis κ K (V ⧸ F)) {t₀ : κ → V} (ht₀ : ∀ i, F.mkQ (t₀ i) = e i) (t : κ → V) :
    contract F ρ t = χ (e.det (F.mkQ ∘ t)) • contract F ρ t₀ := by
  rw [e.det_apply, ← contract_sum_smul]
  refine contract_eq_of_sub_mem F ρ fun i ↦ (Submodule.Quotient.eq F).1 ?_
  rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, ht₀]
  exact (e.sum_toMatrix_smul_self (F.mkQ ∘ t) i).symm

/-- Without a basis of `V ⧸ F` indexed by `κ`, every contraction vanishes. -/
theorem contract_eq_zero_of_isEmpty [IsEmpty (Basis κ K (V ⧸ F))]
    (ρ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V) : contract F ρ t = 0 := by
  rcases isEmpty_or_nonempty (Basis ι K F) with hF | hF
  · exact contract_of_isEmpty F ρ t
  refine ext fun b ↦ ?_
  by_cases hb : LinearIndependent K b ∧ Submodule.span K (range b) = ⊤
  · rw [contract_apply, zero_apply]
    refine ρ.map_eq_zero_of_not_basis fun hv ↦ IsEmpty.false (Basis.mk
      (Submodule.linearIndependent_and_span_mkQ_comp hb.2 hv).1
      (Submodule.linearIndependent_and_span_mkQ_comp hb.2 hv).2.ge)
  · exact (contract F ρ t).map_eq_zero_of_not_basis hb

/-- The contraction scales by `χ (det L)` when an endomorphism `L` of `V ⧸ F` moves the classes of
the contracted vectors. -/
theorem contract_eq_det_smul_of_mkQ_comp [Fintype κ] [DecidableEq κ]
    (ρ : Module.Density χ V W (κ ⊕ ι)) (L : (V ⧸ F) →ₗ[K] V ⧸ F) {t u : κ → V}
    (h : F.mkQ ∘ u = ⇑L ∘ F.mkQ ∘ t) : contract F ρ u = χ (LinearMap.det L) • contract F ρ t := by
  rcases isEmpty_or_nonempty (Basis κ K (V ⧸ F)) with hQ | hQ
  · rw [contract_eq_zero_of_isEmpty, contract_eq_zero_of_isEmpty, smul_zero]
  obtain ⟨e⟩ := hQ
  obtain ⟨t₀, ht₀⟩ := F.mkQ_surjective.comp_left e
  rw [contract_eq_det_smul F ρ e (congrFun ht₀) u, contract_eq_det_smul F ρ e (congrFun ht₀) t, h,
    e.det_comp, map_mul, mul_smul]

/-- The contraction vanishes when the classes of the contracted vectors are not a basis of
`V ⧸ F`. -/
theorem contract_eq_zero_of_not_basis [Fintype κ] [DecidableEq κ]
    (ρ : Module.Density χ V W (κ ⊕ ι)) {t : κ → V}
    (ht : ¬(LinearIndependent K (F.mkQ ∘ t) ∧ Submodule.span K (range (F.mkQ ∘ t)) = ⊤)) :
    contract F ρ t = 0 := by
  rcases isEmpty_or_nonempty (Basis κ K (V ⧸ F)) with hQ | hQ
  · exact contract_eq_zero_of_isEmpty F ρ t
  obtain ⟨e⟩ := hQ
  obtain ⟨t₀, ht₀⟩ := F.mkQ_surjective.comp_left e
  rw [contract_eq_det_smul F ρ e (congrFun ht₀) t, χ.map_nonunit (mt e.is_basis_iff_det.2 ht),
    zero_smul]

end Contract

/-- With one contracted vector `ζ` in front, the contraction of a density of degree `Fin (m + 1)`
is `b ↦ ρ (Fin.cons ζ b)`. -/
theorem contract_domDomCongr_apply_cons {m : ℕ} (F : Submodule K V) [Nonempty (Basis (Fin m) K F)]
    (ρ : Module.Density χ V W (Fin (m + 1))) (ζ : V) (b : Fin m → F) :
    contract F (ρ.domDomCongr ((finSuccEquiv m).trans
      ((Equiv.optionEquivSumPUnit.{0} (Fin m)).trans (Equiv.sumComm _ _)))) (fun _ ↦ ζ) b =
      ρ (Fin.cons ζ (F.subtype ∘ b)) := by
  rw [contract_apply, domDomCongr_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- The **contraction on classes modulo `F`**, for densities what Bourbaki's `u ⌞ (t₁, …, t_p)` with
`tᵢ` in `V ⧸ F` is for alternating maps (*Variétés* 11.4.1): the density of degree `κ` on `V ⧸ F`,
with values in the densities of `F`, whose value on the classes of `t` is `contract F ρ t`
(`Module.Density.contractQuotient_mk`). -/
def contractQuotient [Fintype κ] [DecidableEq κ] [Finite ι] (F : Submodule K V)
    (ρ : Module.Density χ V W (κ ⊕ ι)) : Module.Density χ (V ⧸ F) (Module.Density χ F W ι) κ where
  toFun s := Quotient.lift (fun t : κ → V ↦ contract F ρ t)
    (fun a a' h ↦ contract_eq_of_sub_mem F ρ fun i ↦
      F.quotientRel_def.1 ((h : ∀ i, F.quotientRel (a i) (a' i)) i))
    (Quotient.finChoice (S := fun _ ↦ F.quotientRel) s)
  map_comp' L s := by
    refine Quotient.induction_on_fintype_pi (S := fun _ ↦ F.quotientRel) s fun t ↦ ?_
    obtain ⟨u, hu⟩ := F.mkQ_surjective.comp_left (⇑L ∘ F.mkQ ∘ t)
    have hLt : (⇑L ∘ fun i ↦ Quotient.mk F.quotientRel (t i)) =
        fun i ↦ Quotient.mk F.quotientRel (u i) := hu.symm
    simp only [hLt, Quotient.finChoice_eq, Quotient.lift_mk]
    exact contract_eq_det_smul_of_mkQ_comp F ρ L hu
  map_eq_zero_of_not_basis' s hs := by
    revert hs
    refine Quotient.induction_on_fintype_pi (S := fun _ ↦ F.quotientRel) s fun t hs ↦ ?_
    simp only [Quotient.finChoice_eq, Quotient.lift_mk]
    exact contract_eq_zero_of_not_basis F ρ hs

@[simp]
theorem contractQuotient_mk [Fintype κ] [DecidableEq κ] [Finite ι] (F : Submodule K V)
    (ρ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V) :
    contractQuotient F ρ (fun i ↦ Submodule.Quotient.mk (t i)) = contract F ρ t :=
  congrArg (Quotient.lift _ _) (Quotient.finChoice_eq t)

end Module.Density
