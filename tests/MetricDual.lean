/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib.Analysis.InnerProductSpace.l2Space
import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Dual

open scoped ENNReal
open Filter InnerProductSpace

/-- Finite sequences in real ℓ² carry their inherited positive inner product. -/
private noncomputable abbrev c₀₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (lpSubmodule ℝ (fun _ : ℕ ↦ ℝ) 0).comap (lpSubmodule ℝ (fun _ : ℕ ↦ ℝ) 2).subtype

/-- The incomplete positive inner product space of finitely supported sequences has a metric
covector map that misses continuous functionals. -/
example : ¬ Function.Surjective (toDualMap ℝ c₀₀) := by
  rw [Submodule.surjective_toDualMap_iff_isClosed]
  intro hc
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ)), ← pow_right_comm]
      using summable_geometric_of_lt_one (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 2) (by norm_num)⟩
  have hs (i : ℕ) : lp.single 2 i (v i) ∈ c₀₀ := by
    change Memℓp (Pi.single i (v i) : ℕ → ℝ) 0
    exact (lp.single (E := fun _ : ℕ ↦ ℝ) 0 i (v i)).property
  have hv : v ∈ c₀₀ := hc.mem_of_tendsto (lp.hasSum_single (by norm_num) v)
    (Eventually.of_forall fun s ↦ c₀₀.sum_mem fun i _ ↦ hs i)
  have hfin : Set.Finite {i : ℕ | v i ≠ 0} := memℓp_zero_iff.mp (show Memℓp (⇑v) 0 from hv)
  have he : {i : ℕ | v i ≠ 0} = Set.univ := Set.eq_univ_of_forall fun i ↦
    pow_ne_zero i (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact Set.infinite_univ (he ▸ hfin)
