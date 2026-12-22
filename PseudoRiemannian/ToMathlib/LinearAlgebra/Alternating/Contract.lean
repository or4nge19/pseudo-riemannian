/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Finset.Piecewise
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Contraction of an alternating map with vectors

An alternating map `u` of degree `κ ⊕ ι` on `V`, contracted with vectors `t : κ → V` and read on
frames of a submodule `F`, is the alternating map `b ↦ u (Sum.elim t b)` of degree `ι` on `F`
(Bourbaki, *Variétés* 11.4.1, `u ⌞ (t₁, …, t_p)`). It is alternating in `t` and linear in `u`.
When `F` is spanned by at most `card ι` vectors it depends on `t` only modulo `F`; over a field this
asks `dim F ≤ card ι`, and a dimension larger than `card ι` breaks it.

## Main definitions

* `AlternatingMap.contract F u : V [⋀^κ]→ₗ[R] F [⋀^ι]→ₗ[R] N`.
* `AlternatingMap.contractₗ F`: the contraction, linear in `u`.

## Main statements

* `AlternatingMap.eq_zero_of_span_eq_top_of_card_lt`: an alternating map of degree `ι` on a
  module spanned by fewer than `card ι` vectors vanishes.
* `AlternatingMap.contract_update_eq_zero`, `AlternatingMap.contract_eq_of_sub_mem`: a contracted
  vector in `F` gives `0`, and only the classes of the `t i` modulo `F` matter, over any
  commutative ring.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.4.1.
-/

@[expose] public section

open Function Set

namespace AlternatingMap

variable {R V N κ ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N]
  [Module R N]

/-- An alternating map of degree `ι` on a module spanned by fewer than `card ι` vectors is `0`
(`exteriorPower.subsingleton_of_span_eq_top_of_card_lt`). -/
theorem eq_zero_of_span_eq_top_of_card_lt [Finite ι] {ι' : Type*} [Finite ι'] (g : ι' → V)
    (hg : Submodule.span R (range g) = ⊤) (h : Nat.card ι' < Nat.card ι)
    (u : V [⋀^ι]→ₗ[R] N) : u = 0 := by
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg (Nat.card ι) h
  let σ : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  have hu : u.domDomCongr σ = 0 := by
    rw [← exteriorPower.alternatingMapLinearEquiv_comp_ιMulti (u.domDomCongr σ)]
    ext v
    rw [LinearMap.compAlternatingMap_apply,
      Subsingleton.elim (exteriorPower.ιMulti R (Nat.card ι) v) 0, LinearMap.map_zero]
    rfl
  ext v
  simpa [comp_assoc] using congrArg (fun A : V [⋀^Fin (Nat.card ι)]→ₗ[R] N ↦ A (v ∘ σ.symm)) hu

/-- The **contraction** `u ⌞ t` (Bourbaki, *Variétés* 11.4.1) of an alternating map `u` of degree
`κ ⊕ ι` with vectors `t : κ → V`, on frames of a submodule `F`: the alternating map
`b ↦ u (Sum.elim t b)` of degree `ι` on `F`, itself alternating in `t`. -/
def contract (F : Submodule R V) (u : V [⋀^κ ⊕ ι]→ₗ[R] N) : V [⋀^κ]→ₗ[R] F [⋀^ι]→ₗ[R] N where
  toFun t :=
    { toFun b := u (Sum.elim t (F.subtype ∘ b))
      map_update_add' b i x y := by
        classical
        simp only [comp_update, map_add, ← Sum.update_elim_inr, u.map_update_add]
      map_update_smul' b i c x := by
        classical
        simp only [comp_update, map_smul, ← Sum.update_elim_inr, u.map_update_smul,
          RingHom.id_apply]
      map_eq_zero_of_eq' b i j h hij :=
        u.map_eq_zero_of_eq _ (i := .inr i) (j := .inr j) (by simp [h]) (Sum.inr_injective.ne hij) }
  map_update_add' t i x y := ext fun b ↦ by
    classical
    simp only [coe_mk, MultilinearMap.coe_mk, add_apply, ← Sum.update_elim_inl, u.map_update_add]
  map_update_smul' t i c x := ext fun b ↦ by
    classical
    simp only [coe_mk, MultilinearMap.coe_mk, smul_apply, ← Sum.update_elim_inl,
      u.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' t i j h hij := ext fun b ↦
    u.map_eq_zero_of_eq _ (i := .inl i) (j := .inl j) (by simp [h]) (Sum.inl_injective.ne hij)

@[simp]
theorem contract_apply (F : Submodule R V) (u : V [⋀^κ ⊕ ι]→ₗ[R] N) (t : κ → V) (b : ι → F) :
    u.contract F t b = u (Sum.elim t (F.subtype ∘ b)) :=
  rfl

@[simp]
theorem contract_zero (F : Submodule R V) :
    (0 : V [⋀^κ ⊕ ι]→ₗ[R] N).contract F = 0 :=
  ext fun _ ↦ ext fun _ ↦ rfl

@[simp]
theorem contract_add (F : Submodule R V) (u u' : V [⋀^κ ⊕ ι]→ₗ[R] N) :
    (u + u').contract F = u.contract F + u'.contract F :=
  ext fun _ ↦ ext fun _ ↦ rfl

@[simp]
theorem contract_smul (F : Submodule R V) (c : R) (u : V [⋀^κ ⊕ ι]→ₗ[R] N) :
    (c • u).contract F = c • u.contract F :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- The contraction, linear in the alternating map. -/
def contractₗ (F : Submodule R V) :
    (V [⋀^κ ⊕ ι]→ₗ[R] N) →ₗ[R] V [⋀^κ]→ₗ[R] F [⋀^ι]→ₗ[R] N where
  toFun u := u.contract F
  map_add' := contract_add F
  map_smul' := contract_smul F

@[simp]
theorem contractₗ_apply (F : Submodule R V) (u : V [⋀^κ ⊕ ι]→ₗ[R] N) :
    contractₗ F u = u.contract F :=
  rfl

/-- **A contracted vector of `F` gives `0`** when `F` is spanned by at most `card ι` vectors: the
`card ι + 1` vectors of `F` it then pairs with are too many. -/
theorem contract_update_eq_zero [Finite ι] {F : Submodule R V} {ι' : Type*} [Finite ι']
    (g : ι' → F) (hg : Submodule.span R (range g) = ⊤) (hcard : Nat.card ι' ≤ Nat.card ι)
    (u : V [⋀^κ ⊕ ι]→ₗ[R] N) [DecidableEq κ] (t : κ → V) (i : κ) {f : V} (hf : f ∈ F) :
    u.contract F (update t i f) = 0 := by
  ext b
  let A : F [⋀^Option ι]→ₗ[R] N :=
    { toFun v := u (Sum.elim (update t i (v none)) (F.subtype ∘ (v ∘ some)))
      map_update_add' v o x y := by
        classical
        cases o with
        | none =>
          simp only [update_self, update_comp_eq_of_forall_ne _ _ (Option.some_ne_none),
            Submodule.coe_add, ← Sum.update_elim_inl, u.map_update_add]
        | some a =>
          simp only [update_of_ne (Option.some_ne_none a).symm,
            update_comp_eq_of_injective _ (Option.some_injective _), comp_update,
            map_add, ← Sum.update_elim_inr, u.map_update_add]
      map_update_smul' v o c x := by
        classical
        cases o with
        | none =>
          simp only [update_self, update_comp_eq_of_forall_ne _ _ (Option.some_ne_none),
            Submodule.coe_smul, ← Sum.update_elim_inl, u.map_update_smul, RingHom.id_apply]
        | some a =>
          simp only [update_of_ne (Option.some_ne_none a).symm,
            update_comp_eq_of_injective _ (Option.some_injective _), comp_update,
            map_smul, ← Sum.update_elim_inr, u.map_update_smul, RingHom.id_apply]
      map_eq_zero_of_eq' v p q hpq hne := by
        cases p with
        | none =>
          cases q with
          | none => exact absurd rfl hne
          | some c =>
            exact u.map_eq_zero_of_eq _ (i := .inl i) (j := .inr c) (by simp [hpq]) Sum.inl_ne_inr
        | some a =>
          cases q with
          | none =>
            exact u.map_eq_zero_of_eq _ (i := .inr a) (j := .inl i) (by simp [hpq]) Sum.inr_ne_inl
          | some c =>
            exact u.map_eq_zero_of_eq _ (i := .inr a) (j := .inr c) (by simp [hpq])
              fun h ↦ hne (congrArg some (Sum.inr_injective h)) }
  exact congrArg (fun A : F [⋀^Option ι]→ₗ[R] N ↦ A (fun o ↦ o.elim ⟨f, hf⟩ b))
    (eq_zero_of_span_eq_top_of_card_lt g hg (by rw [Finite.card_option]; omega) A)

/-- **Only the classes modulo `F` matter** (Bourbaki, *Variétés* 11.4.1): when `F` is spanned by
at most `card ι` vectors, `u ⌞ t` depends on `t` only modulo `F`. -/
theorem contract_eq_of_sub_mem [Finite κ] [Finite ι] {F : Submodule R V} {ι' : Type*} [Finite ι']
    (g : ι' → F) (hg : Submodule.span R (range g) = ⊤) (hcard : Nat.card ι' ≤ Nat.card ι)
    (u : V [⋀^κ ⊕ ι]→ₗ[R] N) {t t' : κ → V} (h : ∀ i, t i - t' i ∈ F) :
    u.contract F t = u.contract F t' := by
  classical
  have := Fintype.ofFinite κ
  have step (S : Finset κ) : u.contract F (S.piecewise t t') = u.contract F t' := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert a S ha ih =>
      rw [Finset.piecewise_insert, ← add_sub_cancel (t' a) (t a), (u.contract F).map_update_add,
        contract_update_eq_zero g hg hcard u _ a (h a), add_zero,
        ← Finset.piecewise_eq_of_notMem S t t' ha, update_eq_self, ih]
  simpa using step Finset.univ

end AlternatingMap
