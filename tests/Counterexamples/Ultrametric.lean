/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Bases.Ultrametric

/-!
# A Riesz chain in the real plane

The sup norm on the real plane gives a counterexample to `tOrthogonal_of_riesz` without
the ultrametric inequality, even when every rate is one.
-/

@[expose] public section

namespace RieszChain.RealPlane

/-- The sequence `(1, 0), (1, 1), 0, …` in the real plane with the sup norm. -/
def vector : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | _ => 0

/-- The chain consisting of the zero subspace, the horizontal axis and the whole plane. -/
def subspace : ℕ → Submodule ℝ (ℝ × ℝ)
  | 0 => ⊥
  | 1 => Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  | _ => ⊤

/-- Each subspace of the real plane in this chain contains the earlier vectors. -/
theorem vector_mem : ∀ m n : ℕ, m < n → vector m ∈ subspace n := by
  intro m n hmn
  match n with
  | 0 => omega
  | 1 =>
    obtain rfl : m = 0 := by omega
    exact Submodule.mem_span_singleton_self _
  | (_ + 2) => exact Submodule.mem_top

/-- The vectors in the real plane satisfy the Riesz inequality with rate one. -/
theorem vector_riesz :
    ∀ n, ∀ y ∈ subspace n, (1 : ℝ) * ‖vector n‖ ≤ ‖vector n - y‖ := by
  intro n y hy
  match n with
  | 0 =>
    obtain rfl : y = 0 := (Submodule.mem_bot ℝ).1 hy
    simp
  | 1 =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h1 : ‖vector 1‖ = 1 := by simp [vector, Prod.norm_def]
    have h2 : (1 : ℝ) ≤ ‖vector 1 - a • ((1 : ℝ), (0 : ℝ))‖ := by
      simp only [vector, Prod.norm_def, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul, mul_one, mul_zero, sub_zero]
      exact le_max_of_le_right (by simp)
    rw [one_mul, h1]
    exact h2
  | (_ + 2) => simp [vector]

end RieszChain.RealPlane

open RieszChain.RealPlane in
/-- `IsUltrametricDist X` cannot be dropped from `tOrthogonal_of_riesz`. Over `ℝ` there is a
Riesz chain with every rate equal to `1` — so every partial product is `1` — whose family is not
`t`-orthogonal for any `t > 1/2`. -/
theorem exists_riesz_chain_not_tOrthogonal :
    ∃ (e : ℕ → ℝ × ℝ) (D : ℕ → Submodule ℝ (ℝ × ℝ)),
      (∀ m n : ℕ, m < n → e m ∈ D n) ∧
        (∀ n, ∀ y ∈ D n, (1 : ℝ) * ‖e n‖ ≤ ‖e n - y‖) ∧
        ∀ t : ℝ, 1 / 2 < t → ¬ TOrthogonal ℝ t e := by
  refine ⟨vector, subspace, vector_mem, vector_riesz, fun t ht h ↦ ?_⟩
  set l : ℕ →₀ ℝ := Finsupp.single 0 1 + Finsupp.single 1 (-1 / 2) with hldef
  have key := h l 0
  have hl : l 0 = 1 := by simp [hldef]
  have hv : Finsupp.linearCombination ℝ vector l = ((1 / 2 : ℝ), (-1 / 2 : ℝ)) := by
    rw [hldef, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    ext <;> simp [vector]
    norm_num
  have hn : ‖(((1 / 2 : ℝ), (-1 / 2 : ℝ)) : ℝ × ℝ)‖ = 1 / 2 := by
    simp only [Prod.norm_def, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
    norm_num
  have he0 : ‖vector 0‖ = 1 := by simp [vector, Prod.norm_def]
  rw [hl, hv, hn, he0] at key
  norm_num at key
  linarith
