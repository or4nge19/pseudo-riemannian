/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace

/-!
# Trace reversal of bilinear forms

On a pseudo-inner product space `V` of finite dimension `n`, in any signature, subtracting a
multiple of the metric trace, `h ↦ h - (t tr_g h) g`, multiplies the trace by `1 - t n`. When
`t n ≠ 1` the map is therefore invertible, with inverse `k ↦ k + (t / (1 - t n)) (tr_g k) g`: a
form is recovered from its trace-reversed form. For `t = 1/2` this is O'Neill's
`Ric = G - (1/2) C(G) g` in dimension four (Lemma 12.2(2)), and `n ≠ 2` in general.

The affine version with `t = 1` is the algebra of the dilaton equation of two-dimensional dilaton
gravity: `(tr_g h + a) g - h = k` holds iff `h = ((tr_g k - a) / (n - 1)) g - k`, for `n ≠ 1`.
With `h` the Hessian of `φ`, whose metric trace is the Laplacian (d'Alembertian) `□φ`, and
`a = Λφ`, the operator `(□φ + Λφ) g - Hess φ` determines `Hess φ` in terms of the source. In
dimension two `Hess φ = (tr_g k - Λφ) g - k`, and the vacuum equation `k = 0` reads
`Hess φ = -Λφ g`.

## Main statements

* `PseudoInnerProductSpace.metricTrace_sub_smul_innerSL`: `tr_g (h - (t tr_g h) g) =
  (1 - t n) tr_g h`.
* `PseudoInnerProductSpace.sub_smul_innerSL_eq_iff`: **trace reversal is invertible** when
  `t n ≠ 1`.
* `PseudoInnerProductSpace.add_smul_innerSL_sub_eq_iff`: `(tr_g h + a) g - h = k ↔
  h = ((tr_g k - a) / (n - 1)) g - k` when `n ≠ 1`; `add_smul_innerSL_sub_eq_zero_iff` is the
  case `k = 0`.
* `PseudoInnerProductSpace.add_smul_innerSL_sub_eq_iff_of_finrank_eq_two`: the case `n = 2`,
  `h = (tr_g k - a) g - k`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2 (metric contraction) and Lemma 12.2.
-/

public section

open Module

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- Subtracting `t` times the trace times the metric multiplies the trace by `1 - t n`, since
`tr_g g = n`. -/
theorem metricTrace_sub_smul_innerSL (t : ℝ) (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (h - ((t * metricTrace h) • innerSL : V →L[ℝ] V →L[ℝ] ℝ)) =
      (1 - t * finrank ℝ V) * metricTrace h := by
  rw [metricTrace_sub, metricTrace_smul_innerSL]
  ring

/-- **Trace reversal is invertible** away from `t n = 1`: `k = h - (t tr_g h) g` exactly when
`h = k + (t / (1 - t n)) (tr_g k) g`, in every signature. The trace of `k` is `(1 - t n) tr_g h`
(**`metricTrace_sub_smul_innerSL`**). -/
theorem sub_smul_innerSL_eq_iff {t : ℝ} (ht : t * finrank ℝ V ≠ 1)
    {h k : V →L[ℝ] V →L[ℝ] ℝ} :
    h - ((t * metricTrace h) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) = k ↔
      h = k + ((t / (1 - t * finrank ℝ V) * metricTrace k) • innerSL :
        V →L[ℝ] V →L[ℝ] ℝ) := by
  have ht' : 1 - t * (finrank ℝ V : ℝ) ≠ 0 := sub_ne_zero.mpr ht.symm
  constructor
  · rintro rfl
    rw [metricTrace_sub_smul_innerSL]
    ext u v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp
    ring
  · rintro rfl
    rw [metricTrace_add, metricTrace_smul_innerSL]
    ext u v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp
    ring

/-- **The trace-reversed affine equation**: away from dimension one,
`(tr_g h + a) g - h = k` exactly when `h = ((tr_g k - a) / (n - 1)) g - k`, in every signature.
The trace of the left side is `(n - 1) tr_g h + n a`. For a Hessian `h = Hess φ` and `a = Λφ`
this solves the dilaton equation `(□φ + Λφ) g - Hess φ = k` for `Hess φ`. -/
theorem add_smul_innerSL_sub_eq_iff (hn : finrank ℝ V ≠ 1) {a : ℝ}
    {h k : V →L[ℝ] V →L[ℝ] ℝ} :
    ((metricTrace h + a) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) - h = k ↔
      h = (((metricTrace k - a) / (finrank ℝ V - 1)) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) - k := by
  have hn' : (finrank ℝ V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  constructor
  · rintro rfl
    rw [metricTrace_sub, metricTrace_smul_innerSL]
    ext u v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    field_simp
    ring
  · rintro rfl
    rw [metricTrace_sub, metricTrace_smul_innerSL]
    ext u v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    field_simp
    ring

/-- **The trace-reversed affine equation with no source**: away from dimension one,
`(tr_g h + a) g = h` exactly when `h = -(a / (n - 1)) g`. For `h = Hess φ` and `a = Λφ` these are
the vacuum dilatons. -/
theorem add_smul_innerSL_sub_eq_zero_iff (hn : finrank ℝ V ≠ 1) {a : ℝ}
    {h : V →L[ℝ] V →L[ℝ] ℝ} :
    ((metricTrace h + a) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) - h = 0 ↔
      h = (-(a / (finrank ℝ V - 1)) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  have h0 : metricTrace (0 : V →L[ℝ] V →L[ℝ] ℝ) = 0 := by simp [metricTrace]
  rw [add_smul_innerSL_sub_eq_iff hn, h0]
  refine Eq.congr_right ?_
  ext u v
  simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

/-- **The trace-reversed affine equation in dimension two**: `(tr_g h + a) g - h = k` exactly when
`h = (tr_g k - a) g - k`. -/
theorem add_smul_innerSL_sub_eq_iff_of_finrank_eq_two (hn : finrank ℝ V = 2) {a : ℝ}
    {h k : V →L[ℝ] V →L[ℝ] ℝ} :
    ((metricTrace h + a) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) - h = k ↔
      h = ((metricTrace k - a) • innerSL : V →L[ℝ] V →L[ℝ] ℝ) - k := by
  rw [add_smul_innerSL_sub_eq_iff (by lia), hn]
  norm_num

end PseudoInnerProductSpace
