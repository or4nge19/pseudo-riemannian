/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.DoubleCone

/-!
# Causal completeness of all double cones needs dimension at least two

On the real line with its inner product, a Lorentz vector space of dimension `1` time-oriented by
`1`, no vector is strictly spacelike. The double cone `D(0, 2) = (0, 2)` is nonempty, its causal
complement is empty and its double causal complement is the whole line. So the dimension
hypothesis of `PseudoInnerProductSpace.causalComplement_causalComplement_doubleCone` is forced,
and so is that of `PseudoInnerProductSpace.exists_isNull_inner_nonpos`: no vector of `ℝ` is null.

## Main statements

* `Counterexample.DoubleCone.coindex_real`, `Counterexample.DoubleCone.finrank_real`: the line is
  a Lorentz vector space of dimension `1`.
* `Counterexample.DoubleCone.causalComplement_causalComplement_ne`: `D(0, 2)′′ ≠ D(0, 2)`.
* `Counterexample.DoubleCone.not_exists_isNull`: no null vector.
-/

@[expose] public section

open PseudoInnerProductSpace Module Set

namespace Counterexample.DoubleCone

/-- The real line has coindex `1`. -/
theorem coindex_real : coindex ℝ = 1 := by
  have h := coindex_add_index_eq_finrank ℝ
  rwa [index_eq_zero_of_innerProductSpace, add_zero, finrank_self] at h

theorem finrank_real : finrank ℝ ℝ = 1 :=
  finrank_self ℝ

theorem isTimelike_one : IsTimelike (1 : ℝ) := by
  simp [IsTimelike]

/-- No point of the line is strictly spacelike to another. -/
theorem causalComplement_eq_empty {O : Set ℝ} (hO : O.Nonempty) : causalComplement O = ∅ :=
  (causalComplement_eq_empty_iff_of_finrank_eq_one isTimelike_one finrank_real).2 hO

/-- Coincident tips give an empty double cone on the timelike line. This isolates the
nonemptiness hypothesis of `causalComplement_eq_empty`. -/
theorem causalComplement_doubleCone_self_ne_empty :
    causalComplement (doubleCone (1 : ℝ) 0 0) ≠ ∅ := by
  have h : doubleCone (1 : ℝ) 0 0 = ∅ :=
    (doubleCone_eq_empty_iff coindex_real isTimelike_one).2 (by simp)
  rw [h, causalComplement_empty]
  exact univ_nonempty.ne_empty

/-- **Causal completeness fails in dimension `1`**: `D(0, 2)′′ = ℝ ≠ D(0, 2)`. -/
theorem causalComplement_causalComplement_ne :
    causalComplement (causalComplement (doubleCone (1 : ℝ) 0 2)) ≠ doubleCone 1 0 2 := by
  have hne : (doubleCone (1 : ℝ) 0 2).Nonempty := ⟨1, by simp [IsFutureTimelike, IsTimelike]⟩
  rw [causalComplement_eq_empty hne, causalComplement_empty]
  intro h
  have h3 : (3 : ℝ) ∈ doubleCone (1 : ℝ) 0 2 := h ▸ mem_univ 3
  have := h3.2.2
  simp only [pseudoInner_eq_inner, RCLike.inner_apply, conj_trivial] at this
  norm_num at this

/-- The line has no null vector. -/
theorem not_exists_isNull : ¬ ∃ k : ℝ, IsNull k := by
  rintro ⟨k, hk, hk0⟩
  simp only [pseudoInner_eq_inner, RCLike.inner_apply, conj_trivial, mul_self_eq_zero] at hk
  exact hk0 hk

end Counterexample.DoubleCone
