/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Trace decomposition on a transverse screen

An endomorphism that kills a line and takes values in a hyperplane containing the line has
the same first and second traces as its action on the hyperplane modulo the line. In an
adapted basis the quotient action is the transverse submatrix. The trace-free part measures
anisotropy; for symmetric real matrices its quadratic trace is the sum of squares of entries.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix induced on the hyperplane modulo its distinguished line in adapted coordinates.
The first coordinate spans the line; the second is transverse to the hyperplane. -/
@[expose] def screenBlock {R : Type*} (B : Matrix (Option (Option ι)) (Option (Option ι)) R) :
    Matrix ι ι R :=
  B.submatrix (fun i ↦ some (some i)) (fun i ↦ some (some i))

omit [DecidableEq ι] in
/-- The two discarded diagonal entries vanish. -/
theorem trace_eq_trace_screenBlock {R : Type*} [AddCommMonoid R]
    (B : Matrix (Option (Option ι)) (Option (Option ι)) R)
    (hc : B none none = 0) (hr : B (some none) (some none) = 0) :
    B.trace = B.screenBlock.trace := by
  simp [trace, Fintype.sum_option, hc, hr, screenBlock]

/-- Squaring commutes with taking the quotient block for a flag-preserving map of this shape. -/
theorem trace_sq_eq_trace_screenBlock_sq {R : Type*} [Semiring R]
    (B : Matrix (Option (Option ι)) (Option (Option ι)) R)
    (hc : ∀ i, B i none = 0) (hr : ∀ j, B (some none) j = 0) :
    (B ^ 2).trace = (B.screenBlock ^ 2).trace := by
  simp [sq, trace, mul_apply, Fintype.sum_option, hc, hr, screenBlock]

/-- The trace-free part in dimension `card ι`, including the empty matrix. -/
@[expose] noncomputable def traceFreePart (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B - (B.trace / Fintype.card ι) • 1

/-- **Expansion and anisotropy** in any screen dimension. -/
theorem trace_sq_eq_trace_sq_div_add (B : Matrix ι ι ℝ) :
    (B ^ 2).trace = B.trace ^ 2 / Fintype.card ι + (B.traceFreePart ^ 2).trace := by
  by_cases h : Fintype.card ι = 0
  · simp [h, traceFreePart]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [traceFreePart, sq, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, trace_sub, trace_smul, smul_eq_mul, trace_one]
    field_simp
    ring

/-- For a twist-free deformation the quadratic shear is nonnegative and detects its vanishing. -/
theorem IsSymm.traceFreePart_sq_nonneg_eq_zero_iff {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    0 ≤ (B.traceFreePart ^ 2).trace ∧
      ((B.traceFreePart ^ 2).trace = 0 ↔ B.traceFreePart = 0) := by
  have hS : B.traceFreePart.IsSymm := hB.sub (isSymm_one.smul _)
  have hT : B.traceFreePart.conjTranspose = B.traceFreePart := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
  rw [sq]
  simpa only [hT] using And.intro
    (posSemidef_conjTranspose_mul_self B.traceFreePart).trace_nonneg
    (trace_conjTranspose_mul_self_eq_zero_iff (A := B.traceFreePart))

/-- The quadratic contraction of any real matrix is the difference of the squared
Hilbert–Schmidt norms of its self-adjoint and skew-adjoint parts. On the trace-free
optical tensor these parts are the shear and twist in an orthonormal screen frame. -/
theorem trace_sq_eq_selfAdjointPart_sub_skewAdjointPart (B : Matrix ι ι ℝ) :
    let S : Matrix ι ι ℝ := selfAdjointPart ℝ B
    let W : Matrix ι ι ℝ := skewAdjointPart ℝ B
    (B ^ 2).trace = (Sᵀ * S).trace - (Wᵀ * W).trace := by
  intro S W
  simp only [sq, trace, diag_apply, mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [S, W, selfAdjointPart_apply_coe, skewAdjointPart_apply_coe, star_eq_conjTranspose]
  ring

/-- A scalar matrix is its own trace part: its trace-free part vanishes. -/
theorem traceFreePart_smul_one (c : ℝ) : traceFreePart (c • (1 : Matrix ι ι ℝ)) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact Subsingleton.elim _ _
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [traceFreePart, trace_smul, trace_one, smul_eq_mul, mul_div_assoc, div_self hn, mul_one,
      sub_self]

end Matrix
