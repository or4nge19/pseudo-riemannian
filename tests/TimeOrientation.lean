/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Causal
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.NullCone
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Time orientations

`PseudoRiemannian.TimeOrientation I M` is a continuous timelike vector field of a Lorentzian
metric. This file checks that it is the right object.

* Minkowski space `F × ℝ` has its standard time orientation, the constant field `(0, 1)`. Its
  chronological relation is `q - p` future timelike (`chronoRel_vectorSpace_iff`), so it relates
  `p ≪ p + (0, 1)`; the zero field relates nothing (`not_chronoRel_zero`).
* The relations depend only on the cones: the field `(0, 2)` gives the same relations, and the
  field `(0, -1)`, of the opposite cones, does not.
* Index one is needed for that: on `ℝ × ℂ`, of index two, a timelike field `t'` in the timecone
  of `t` has different future causal curves.
* Continuity is the content of the structure: every Lorentzian manifold carries a timelike field,
  chosen pointwise.
-/

public section

open PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace TimeOrientationTest

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace
  isLorentzian_prodDiff

/-- The constant field `(0, c)`, `c ≠ 0`, of Minkowski space is a time orientation. -/
@[expose] noncomputable def timeOrientation {c : ℝ} (hc : c ≠ 0) :
    TimeOrientation 𝓘(ℝ, F × ℝ) (F × ℝ) where
  toFun _ := ((0, c) : F × ℝ)
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  isTimelike_toFun x := by
    simp only [IsTimelike, inner_tangentSpace_vectorSpace, prodDiff_inner,
      _root_.inner_zero_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, zero_sub,
      neg_neg_iff_pos]
    positivity

theorem timeOrientation_apply {c : ℝ} (hc : c ≠ 0) (x : F × ℝ) :
    timeOrientation F hc x = ((0, c) : F × ℝ) :=
  rfl

/-- **Minkowski space is time-orientable.** -/
theorem isTimeOrientable : IsTimeOrientable 𝓘(ℝ, F × ℝ) (F × ℝ) :=
  ⟨timeOrientation F one_ne_zero⟩

/-- **The chronological future of Minkowski space is the open future timecone**: for the time
orientation `(0, c)`, `p ≪ q` exactly when `q - p` is future timelike relative to `(0, c)`. -/
theorem chronoRel_iff {c : ℝ} (hc : c ≠ 0) (p q : F × ℝ) :
    (timeOrientation F hc).ChronoRel p q ↔ IsFutureTimelike ((0, c) : F × ℝ) (q - p) :=
  chronoRel_vectorSpace_iff (by rw [index_prodDiff, Module.finrank_self])
    ((timeOrientation F hc).isTimelike 0)

/-- **The standard time orientation relates `p ≪ p + (0, 1)`, and the zero field relates
nothing**: the structure excludes the field of `not_chronoRel_zero`. -/
theorem chronoRel_time_and_not_chronoRel_zero (p : F × ℝ) :
    (timeOrientation F one_ne_zero).ChronoRel p (p + (0, 1)) ∧
      ¬ ChronoRel 𝓘(ℝ, F × ℝ) 0 p (p + (0, 1)) :=
  ⟨(chronoRel_iff F one_ne_zero p _).2 (by simp [IsFutureTimelike, IsTimelike]),
    not_chronoRel_zero⟩

/-- **The relations depend only on the cones**: the fields `(0, 1)` and `(0, 2)` select the same
timecones and give the same chronological relation. -/
theorem chronoRel_two_iff (p q : F × ℝ) :
    (timeOrientation F two_ne_zero).ChronoRel p q ↔
      (timeOrientation F one_ne_zero).ChronoRel p q :=
  TimeOrientation.chronoRel_congr fun x ↦ by
    simp [timeOrientation_apply, inner_tangentSpace_vectorSpace]

/-- **Opposite cones give opposite relations**: `p ≪ p + (0, 1)` for the field `(0, 1)` and not for
`(0, -1)`, so `TimeOrientation.chronoRel_congr` needs its hypothesis `⟪τ', τ⟫ < 0`. -/
theorem chronoRel_and_not_chronoRel_neg (p : F × ℝ) :
    (timeOrientation F one_ne_zero).ChronoRel p (p + (0, 1)) ∧
      ¬ (timeOrientation F (neg_ne_zero.2 one_ne_zero)).ChronoRel p (p + (0, 1)) := by
  refine ⟨(chronoRel_time_and_not_chronoRel_zero F p).1, fun h ↦ ?_⟩
  have h' := ((chronoRel_iff F _ p _).1 h).2
  norm_num at h'

end Minkowski

section IndexTwo

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- `ℝ × ℂ` with `⟪(a, z), (b, w)⟫ = ab - Re(z̄w)` has index two. -/
theorem index_real_complex : index (ℝ × ℂ) = 2 := by
  rw [index_prodDiff, Complex.finrank_real_complex]

/-- **In index two the timecone does not fix the future vectors**: `t' = (0, 1 + i)` lies in the
timecone of the timelike `t = (0, 1)`, and `v = (0, 1 - 2i)` is future timelike for `t` but not
future causal for `t'`. -/
theorem isFutureTimelike_and_not_isFutureCausal :
    IsTimelike ((0, 1) : ℝ × ℂ) ∧ IsFutureTimelike ((0, 1) : ℝ × ℂ) (0, 1 + Complex.I) ∧
      IsFutureTimelike ((0, 1) : ℝ × ℂ) (0, 1 - 2 * Complex.I) ∧
        ¬ IsFutureCausal ((0, 1 + Complex.I) : ℝ × ℂ) (0, 1 - 2 * Complex.I) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h ↦ ?_⟩
  all_goals simp [IsTimelike, IsFutureCausal, Complex.inner, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at *
  all_goals norm_num at *

/-- **The curve congruence fails in index two**: on the manifold `ℝ × ℂ`, the straight line along
`v = (0, 1 - 2i)` is a future timelike curve for the constant field `t = (0, 1)` and not a future
causal curve for the field `t' = (0, 1 + i)` in its timecones. So `isFutureCausalCurve_congr`
needs `IsLorentzian`. -/
theorem isFutureTimelikeCurve_and_not_isFutureCausalCurve :
    IsFutureTimelikeCurve 𝓘(ℝ, ℝ × ℂ) (fun _ ↦ ((0, 1) : ℝ × ℂ))
        (fun s : ℝ ↦ s • ((0, 1 - 2 * Complex.I) : ℝ × ℂ)) 0 1 ∧
      ¬ IsFutureCausalCurve 𝓘(ℝ, ℝ × ℂ) (fun _ ↦ ((0, 1 + Complex.I) : ℝ × ℂ))
        (fun s : ℝ ↦ s • ((0, 1 - 2 * Complex.I) : ℝ × ℂ)) 0 1 := by
  refine ⟨by simpa using (isFutureTimelikeCurve_lineMap (p := (0 : ℝ × ℂ))
    isFutureTimelike_and_not_isFutureCausal.2.2.1), fun h ↦ ?_⟩
  have hv := h.2.2 0 ⟨le_rfl, zero_le_one⟩
  rw [velocity_model_space, ((hasDerivAt_id' (0 : ℝ)).smul_const _).deriv, one_smul] at hv
  exact isFutureTimelike_and_not_isFutureCausal.2.2.2
    ((isFutureCausal_tangentSpace_iff _ _ _).1 hv)

end IndexTwo

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsLorentzian I M]

/-- **Every Lorentzian manifold carries a timelike vector field**, chosen pointwise. A time
orientation is such a field that is continuous; without continuity, every Lorentzian manifold
would be time-orientable. -/
theorem exists_isTimelike : ∃ T : Π x : M, TangentSpace I x, ∀ x, IsTimelike (T x) :=
  ⟨fun x ↦ (exists_isTimelike_of_index_ne_zero (ne_of_eq_of_ne (index_eq_one (I := I) x)
      one_ne_zero)).choose,
    fun x ↦ (exists_isTimelike_of_index_ne_zero (ne_of_eq_of_ne (index_eq_one (I := I) x)
      one_ne_zero)).choose_spec⟩

end Continuity

end TimeOrientationTest
