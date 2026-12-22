/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Basic

/-!
# Contraction with vectors

Bourbaki's `u ⌞ (t₁, …, t_p)` (*Variétés* 11.4.1): an alternating map `u` of degree `κ ⊕ ι` on
`V`, contracted with `p` vectors `t : κ → V` and read on frames of a submodule `F`, is an
alternating map of degree `ι` on `F`, and it is alternating in `t`. When the dimension of `F` is
at most the number of frame vectors it depends on `t` only modulo `F`. A density contracts in the
same way: a density of degree `κ ⊕ ι` on `V` contracted with `t` is a density of `F`, the
factorization of the top degree along `F`. That `t ↦ ρ ⌞ t` is a density of degree `κ` on `V ⧸ F`,
and the isomorphism `|Λ|(V) ≃ |Λ|(F) ⊗ |Λ|(V ⧸ F)` behind it, are not stated here.

## Main definitions

* `AlternatingMap.contract F u`: `t ↦ (b ↦ u (Sum.elim t b))`, alternating in the vectors `t` of
  `V` with values in the alternating maps on `F`.
* `Module.Density.contract F ρ t`: the density `b ↦ ρ (Sum.elim t b)` of `F`, `0` when `F` has no
  basis indexed by `ι`.

## Main statements

* `AlternatingMap.contract_eq_of_sub_mem`, `Module.Density.contract_eq_of_sub_mem`: only the
  classes of the `t i` modulo `F` matter.
-/

@[expose] public section

open Module Function

noncomputable section

namespace AlternatingMap

variable {K V N κ ι : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N]
  [Module K N]

/-- The alternating map `b ↦ u (Sum.elim t b)` on frames of `F`, the value of
`AlternatingMap.contract` at `t`. -/
def contractAux (F : Submodule K V) (u : V [⋀^κ ⊕ ι]→ₗ[K] N) (t : κ → V) : F [⋀^ι]→ₗ[K] N where
  toFun b := u (Sum.elim t (F.subtype ∘ b))
  map_update_add' b i x y := by
    classical
    simp only [comp_update, map_add, ← Sum.update_elim_inr, u.map_update_add]
  map_update_smul' b i c x := by
    classical
    simp only [comp_update, map_smul, ← Sum.update_elim_inr, u.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' b i j h hij :=
    u.map_eq_zero_of_eq _ (i := .inr i) (j := .inr j) (by simp [h]) (Sum.inr_injective.ne hij)

/-- The **contraction** `u ⌞ t` (Bourbaki, *Variétés* 11.4.1): an alternating map of the vectors
`t : κ → V` with values in the alternating maps of degree `ι` on `F`,
`(u ⌞ t) b = u (Sum.elim t b)`. -/
def contract (F : Submodule K V) (u : V [⋀^κ ⊕ ι]→ₗ[K] N) : V [⋀^κ]→ₗ[K] F [⋀^ι]→ₗ[K] N where
  toFun := u.contractAux F
  map_update_add' t i x y := ext fun b ↦ by
    classical
    simp only [contractAux, coe_mk, MultilinearMap.coe_mk, _root_.add_apply, ← Sum.update_elim_inl,
      u.map_update_add]
  map_update_smul' t i c x := ext fun b ↦ by
    classical
    simp only [contractAux, coe_mk, MultilinearMap.coe_mk, _root_.smul_apply, ← Sum.update_elim_inl,
      u.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' t i j h hij := ext fun b ↦
    u.map_eq_zero_of_eq _ (i := .inl i) (j := .inl j) (by simp [h]) (Sum.inl_injective.ne hij)

theorem contract_apply (F : Submodule K V) (u : V [⋀^κ ⊕ ι]→ₗ[K] N) (t : κ → V) (b : ι → F) :
    u.contract F t b = u (Sum.elim t (F.subtype ∘ b)) :=
  rfl

/-- **Only the classes modulo `F` matter** (Bourbaki, *Variétés* 11.4.1): when the dimension of `F`
is at most the number of frame vectors, `u ⌞ t` depends on `t` only modulo `F`. -/
theorem contract_eq_of_sub_mem {K : Type*} [Field K] [Module K V] [Module K N] [Fintype κ]
    [Fintype ι] {F : Submodule K V} [FiniteDimensional K F] (hF : finrank K F ≤ Fintype.card ι)
    (u : V [⋀^κ ⊕ ι]→ₗ[K] N) {t t' : κ → V} (h : ∀ i, t i - t' i ∈ F) :
    u.contract F t = u.contract F t' := by
  classical
  ext b
  have key (s : κ → V) (i : κ) {f : V} (hf : f ∈ F) :
      u (Sum.elim (update s i f) (F.subtype ∘ b)) = 0 := by
    refine u.map_linearDependent _ fun hli ↦ ?_
    let g : Option ι → κ ⊕ ι := fun o ↦ o.elim (.inl i) .inr
    have hg : Injective g := by
      rintro (_ | a) (_ | c) hac
      · rfl
      · exact (Sum.inl_ne_inr hac).elim
      · exact (Sum.inr_ne_inl hac).elim
      · exact congrArg some (Sum.inr_injective hac)
    let v : Option ι → F := fun o ↦ o.elim ⟨f, hf⟩ b
    have hv : F.subtype ∘ v = Sum.elim (update s i f) (F.subtype ∘ b) ∘ g := by
      funext o
      cases o with
      | none => simp only [comp_apply, v, g, Option.elim_none, Sum.elim_inl, update_self]; rfl
      | some a => rfl
    have := ((hv ▸ hli.comp g hg : LinearIndependent K (F.subtype ∘ v)).of_comp
      F.subtype).fintype_card_le_finrank
    simp only [Fintype.card_option] at this
    omega
  have step (S : Finset κ) :
      u (Sum.elim (fun i ↦ if i ∈ S then t i else t' i) (F.subtype ∘ b)) =
        u (Sum.elim t' (F.subtype ∘ b)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hS : (fun i ↦ if i ∈ insert a S then t i else t' i) =
          update (fun i ↦ if i ∈ S then t i else t' i) a (t' a + (t a - t' a)) := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp
        · simp [hi]
      rw [hS, ← Sum.update_elim_inl, u.map_update_add, Sum.update_elim_inl, Sum.update_elim_inl,
        key _ _ (h a), add_zero, update_eq_self_iff.2 (by simp [ha])]
      exact ih
  have hS := step Finset.univ
  simp only [Finset.mem_univ, ite_true] at hS
  exact hS

end AlternatingMap

namespace Module.Density

variable {K : Type*} [Field K] {V W κ ι : Type*} [AddCommGroup V] [Module K V] {R : Type*}
  [CommSemiring R] {χ : MulChar K R} [AddCommGroup W] [Module R W] [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι]

open Classical in
/-- The **contraction** of a density of degree `κ ⊕ ι` on `V` with vectors `t : κ → V`, on the
submodule `F` (the top-degree factorization along `F`; for forms, Bourbaki, *Variétés* 11.4.1):
the density `b ↦ ρ (Sum.elim t b)` of `F`
when `F` has a basis indexed by `ι` (`Module.Density.contract_apply`), `0` otherwise. -/
def contract (F : Submodule K V) (ρ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V) :
    Module.Density χ F W ι :=
  if hF : Nonempty (Basis ι K F) then
    ⟨fun b ↦ ρ (Sum.elim t (F.subtype ∘ b)), fun L b ↦ by
      rcases isEmpty_or_nonempty (Basis (κ ⊕ ι) K V) with hV | hV
      · rw [ρ.apply_eq_zero_of_isEmpty, ρ.apply_eq_zero_of_isEmpty, smul_zero]
      · rw [ρ.apply_eq_det_smul hV.some, ρ.apply_eq_det_smul hV.some (Sum.elim t _),
          ← AlternatingMap.contract_apply F, ← AlternatingMap.contract_apply F,
          AlternatingMap.apply_comp_eq_det_smul hF.some, smul_eq_mul, map_mul, mul_smul],
      fun b hb ↦ by
      rcases isEmpty_or_nonempty (Basis (κ ⊕ ι) K V) with hV | hV
      · exact ρ.apply_eq_zero_of_isEmpty _
      · rw [ρ.apply_eq_det_smul hV.some, ← AlternatingMap.contract_apply F,
          AlternatingMap.eq_smul_basis_det hF.some (hV.some.det.contract F t),
          _root_.smul_apply, smul_eq_mul, map_mul,
          χ.map_nonunit (mt hF.some.is_basis_iff_det.2 hb), mul_zero, zero_smul]⟩
  else 0

theorem contract_apply (F : Submodule K V) [h : Nonempty (Basis ι K F)]
    (ρ : Module.Density χ V W (κ ⊕ ι)) (t : κ → V) (b : ι → F) :
    contract F ρ t b = ρ (Sum.elim t (F.subtype ∘ b)) := by
  rw [contract, dite_eq_left h]
  rfl

/-- **Only the classes modulo `F` matter** (Bourbaki, *Variétés* 11.4.1): the contraction of a
density depends on the vectors `t` only modulo `F`. -/
theorem contract_eq_of_sub_mem (F : Submodule K V) (ρ : Module.Density χ V W (κ ⊕ ι))
    {t t' : κ → V} (h : ∀ i, t i - t' i ∈ F) : contract F ρ t = contract F ρ t' := by
  rcases isEmpty_or_nonempty (Basis ι K F) with hF | hF
  · exact (eq_zero_of_isEmpty _).trans (eq_zero_of_isEmpty _).symm
  have : FiniteDimensional K F := Module.Finite.of_basis hF.some
  refine DFunLike.ext _ _ fun b ↦ ?_
  rw [contract_apply, contract_apply]
  rcases isEmpty_or_nonempty (Basis (κ ⊕ ι) K V) with hV | hV
  · rw [ρ.apply_eq_zero_of_isEmpty, ρ.apply_eq_zero_of_isEmpty]
  · rw [ρ.apply_eq_det_smul hV.some, ρ.apply_eq_det_smul hV.some (Sum.elim t' _),
      ← AlternatingMap.contract_apply F, ← AlternatingMap.contract_apply F,
      AlternatingMap.contract_eq_of_sub_mem (finrank_eq_card_basis hF.some).le _ h]

end Module.Density
