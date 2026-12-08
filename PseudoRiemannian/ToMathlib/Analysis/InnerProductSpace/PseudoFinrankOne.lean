/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo

/-!
# Pseudo-inner product spaces of dimension one

On a line every bilinear form is a multiple of any nonzero one. For a nondegenerate form this has
three readings, which are what a one-dimensional pseudo-Riemannian manifold (a time axis, the base
of a Robertson–Walker spacetime, a curve with its induced metric) uses:
* every nonzero vector is non-null, `⟪t, t⟫ ≠ 0`;
* every vector is its projection on any nonzero `t`, `u = (⟪u, t⟫ / ⟪t, t⟫) • t`;
* every bilinear form is a multiple of the metric, `h = (h t t / ⟪t, t⟫) g`, and the raised square
  of a covector is `⟪♯α, ♯α⟫ = (α t)² / ⟪t, t⟫`.

The sign of the form plays no role. In any dimension, a nontrivial space has a non-null vector
(polarization), which is what makes a nondegenerate block of a metric detectable on the diagonal.

## Main statements

* `PseudoInnerProductSpace.exists_inner_self_ne_zero`: **a nontrivial space has a non-null
  vector**.
* `PseudoInnerProductSpace.inner_self_ne_zero_of_finrank_eq_one`: nonzero vectors of a line are
  non-null.
* `PseudoInnerProductSpace.eq_inner_div_smul_of_finrank_eq_one`: `u = (⟪u, t⟫ / ⟪t, t⟫) • t`.
* `PseudoInnerProductSpace.eq_smul_innerSL_of_finrank_eq_one`: **every bilinear form on a line is
  `(h t t / ⟪t, t⟫) g`**.
* `PseudoInnerProductSpace.inner_sharpL_self_of_finrank_eq_one`: `⟪♯α, ♯α⟫ = (α t)² / ⟪t, t⟫`.
-/

public section

open Module

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-- **A nontrivial pseudo-inner product space has a non-null vector**: by polarization a form that
vanishes on the diagonal vanishes, and a nondegenerate form vanishes only on the zero space. -/
theorem exists_inner_self_ne_zero [Nontrivial E] : ∃ v : E, inner ℝ v v ≠ 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine hu (eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have h₁ := h (u + w)
  rw [inner_add_left, inner_add_right, inner_add_right, h u, h w, inner_comm w u] at h₁
  linarith

variable (hE : finrank ℝ E = 1)
include hE

/-- **On a line every nonzero vector is non-null**: a null `t` would pair to zero with every
multiple of itself, that is with every vector. -/
theorem inner_self_ne_zero_of_finrank_eq_one {t : E} (ht : t ≠ 0) : inner ℝ t t ≠ 0 := by
  intro h0
  refine ht (eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hE w
  rw [inner_smul_right, h0, mul_zero]

/-- **Every vector of a line is its projection on a nonzero `t`**:
`u = (⟪u, t⟫ / ⟪t, t⟫) • t`. -/
theorem eq_inner_div_smul_of_finrank_eq_one {t : E} (ht : t ≠ 0) (u : E) :
    u = (inner ℝ u t / inner ℝ t t) • t := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hE u
  rw [real_inner_smul_left, mul_div_assoc, div_self (inner_self_ne_zero_of_finrank_eq_one hE ht),
    mul_one]

/-- **Every bilinear form on a line is a multiple of the metric**: `h = (h t t / ⟪t, t⟫) g` for any
nonzero `t`. -/
theorem eq_smul_innerSL_of_finrank_eq_one {t : E} (ht : t ≠ 0) (h : E →L[ℝ] E →L[ℝ] ℝ) :
    h = (h t t / inner ℝ t t) • (innerSL : E →L[ℝ] E →L[ℝ] ℝ) := by
  have h0 := inner_self_ne_zero_of_finrank_eq_one hE ht
  ext u v
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hE u
  obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hE v
  have hi : (innerSL : E →L[ℝ] E →L[ℝ] ℝ) t t = inner ℝ t t := innerSL_apply t t
  simp only [map_smul, smul_apply, smul_eq_mul, hi]
  field_simp

/-- **The raised square of a covector on a line**: `⟪♯α, ♯α⟫ = (α t)² / ⟪t, t⟫`. -/
theorem inner_sharpL_self_of_finrank_eq_one [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] {t : E} (ht : t ≠ 0) (α : E →L[ℝ] ℝ) :
    inner ℝ (sharpL E α) (sharpL E α) = α t ^ 2 / inner ℝ t t := by
  have h0 := inner_self_ne_zero_of_finrank_eq_one hE ht
  rw [eq_inner_div_smul_of_finrank_eq_one hE ht (sharpL E α), inner_sharpL_left,
    real_inner_smul_left, inner_smul_right]
  field_simp

end PseudoInnerProductSpace
