/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals over a set cut into countably many pieces

The integrability half of `MeasureTheory.hasSum_integral_iUnion_ae`, for pieces that cover the set
up to a set where the function vanishes.
-/

@[expose] public section

open Set Function

/-- **Integrability and integral over countably many pieces**: for a.e.-disjoint pieces `s i ⊆ t`
off whose union `f` vanishes a.e. on `t`, `f` is integrable on `t` iff on every piece with
summable integrals of norms, and its integral on `t` is the sum over the pieces. -/
theorem MeasureTheory.integrableOn_iff_and_hasSum_setIntegral_of_ae_sdiff_eq_zero
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Countable ι]
    {μ : Measure X} {f : X → F} {t : Set X} {s : ι → Set X} (ht : NullMeasurableSet t μ)
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hst : ∀ i, s i ⊆ t) (hd : Pairwise (AEDisjoint μ on s))
    (hf : ∀ᵐ x ∂μ, x ∈ t \ ⋃ i, s i → f x = 0) :
    (IntegrableOn f t μ ↔ (∀ i, IntegrableOn f (s i) μ) ∧
      Summable fun i ↦ ∫ x in s i, ‖f x‖ ∂μ) ∧
      (IntegrableOn f t μ → HasSum (fun i ↦ ∫ x in s i, f x ∂μ) (∫ x in t, f x ∂μ)) := by
  have hU : ⋃ i, s i ⊆ t := iUnion_subset hst
  refine ⟨⟨fun h ↦ ⟨fun i ↦ h.mono_set (hst i),
      (hasSum_integral_iUnion_ae hs hd (IntegrableOn.mono_set h.norm hU)).summable⟩,
    fun h ↦ (integrableOn_iUnion_of_summable_integral_norm h.1 h.2).of_ae_sdiff_eq_zero ht hf⟩,
    fun h ↦ ?_⟩
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ht hU hf]
  exact hasSum_integral_iUnion_ae hs hd (h.mono_set hU)
