/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.StdBasis
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Metrizable

/-!
# An infinite-dimensional σ-compact model

The algebraic span of the coordinate vectors in `ℓ∞(ℕ, ℝ)` is σ-compact. As a manifold over
itself it isolates the Baire hypothesis of `FiniteDimensional.of_sigmaCompactSpace_manifold`.
-/

@[expose] public section

open Set
open scoped Manifold ENNReal

noncomputable section

namespace Counterexample.SigmaCompactModel

/-- A countable spanning set exhibits its span as a countable union of continuous images
of Euclidean spaces. -/
theorem isSigmaCompact_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : s.Countable) : IsSigmaCompact (Submodule.span ℝ s : Set E) := by
  have := hs.to_subtype
  let f (n : ℕ) (g : Fin n → s) (a : Fin n → ℝ) := ∑ i, a i • (g i : E)
  have he : (Submodule.span ℝ s : Set E) = ⋃ n, ⋃ g, range (f n g) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_span_set', mem_iUnion, mem_range, f]
    exact exists_congr fun _ ↦ exists_comm
  rw [he]
  exact isSigmaCompact_iUnion _ fun n ↦ isSigmaCompact_iUnion _ fun g ↦
    isSigmaCompact_range (f := f n g) (by unfold f; fun_prop)

/-- The coordinate unit vectors in the space of bounded sequences. -/
def e (i : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single ∞ i 1

/-- Finitely supported sequences with the supremum norm inherited from `ℓ∞`. -/
abbrev c₀₀ := Submodule.span ℝ (range e)

/-- The model is σ-compact. -/
theorem sigmaCompactSpace : SigmaCompactSpace c₀₀ :=
  isSigmaCompact_iff_sigmaCompactSpace.1 (isSigmaCompact_span (countable_range e))

/-- The model is infinite-dimensional, as witnessed by the coordinate vectors. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℝ c₀₀ := by
  intro h
  let v : ℕ → c₀₀ := fun i ↦ ⟨e i, Submodule.subset_span (mem_range_self i)⟩
  let L : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) v
    (LinearIndependent.of_comp (L.comp c₀₀.subtype) (Pi.linearIndependent_single_one ℕ ℝ))

/-- Only Baire fails in `FiniteDimensional.of_sigmaCompactSpace_manifold`. The manifold
is the nonempty Hausdorff σ-compact normed space itself. -/
theorem not_baireSpace : ¬ BaireSpace c₀₀ := by
  intro h
  have := sigmaCompactSpace
  exact not_finiteDimensional (FiniteDimensional.of_sigmaCompactSpace_manifold 𝓘(ℝ, c₀₀) c₀₀)

end Counterexample.SigmaCompactModel
