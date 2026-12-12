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

* Minkowski space `ℝ × F` has its standard time orientation, the constant field `(1, 0)`. Its
  chronological relation is `q - p` future timelike (`chronoRel_vectorSpace_iff`), so it relates
  `p ≪ p + (1, 0)`; the zero field relates nothing (`not_chronoRel_zero`).
* The relations depend only on the cones: the field `(2, 0)` gives the same relations, and the
  field `(-1, 0)`, of the opposite cones, does not.
* Coindex one is needed for that: on `ℂ × ℝ`, of coindex two, a timelike field `t'` in the
  timecone of `t` has different future causal curves.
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

/-- The constant field `(c, 0)`, `c ≠ 0`, of Minkowski space is a time orientation. -/
@[expose] noncomputable def timeOrientation {c : ℝ} (hc : c ≠ 0) :
    TimeOrientation 𝓘(ℝ, ℝ × F) (ℝ × F) where
  toFun _ := ((c, 0) : ℝ × F)
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  isTimelike_toFun x := by
    simp only [IsTimelike, inner_tangentSpace_vectorSpace, prodDiff_pseudoInner,
      _root_.inner_zero_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sub_zero]
    positivity

theorem timeOrientation_apply {c : ℝ} (hc : c ≠ 0) (x : ℝ × F) :
    timeOrientation F hc x = ((c, 0) : ℝ × F) :=
  rfl

/-- **Minkowski space is time-orientable.** -/
theorem isTimeOrientable : IsTimeOrientable 𝓘(ℝ, ℝ × F) (ℝ × F) :=
  ⟨timeOrientation F one_ne_zero⟩

/-- **The chronological future of Minkowski space is the open future timecone**: for the time
orientation `(c, 0)`, `p ≪ q` exactly when `q - p` is future timelike relative to `(c, 0)`. -/
theorem chronoRel_iff {c : ℝ} (hc : c ≠ 0) (p q : ℝ × F) :
    (timeOrientation F hc).ChronoRel p q ↔ IsFutureTimelike ((c, 0) : ℝ × F) (q - p) :=
  chronoRel_vectorSpace_iff (by rw [coindex_prodDiff, Module.finrank_self])
    ((timeOrientation F hc).isTimelike 0)

/-- **The standard time orientation relates `p ≪ p + (1, 0)`, and the zero field relates
nothing**: the structure excludes the field of `not_chronoRel_zero`. -/
theorem chronoRel_time_and_not_chronoRel_zero (p : ℝ × F) :
    (timeOrientation F one_ne_zero).ChronoRel p (p + (1, 0)) ∧
      ¬ ChronoRel 𝓘(ℝ, ℝ × F) 0 p (p + (1, 0)) :=
  ⟨(chronoRel_iff F one_ne_zero p _).2 (by simp [IsFutureTimelike, IsTimelike]),
    not_chronoRel_zero⟩

/-- **The relations depend only on the cones**: the fields `(1, 0)` and `(2, 0)` select the same
timecones and give the same chronological relation. -/
theorem chronoRel_two_iff (p q : ℝ × F) :
    (timeOrientation F two_ne_zero).ChronoRel p q ↔
      (timeOrientation F one_ne_zero).ChronoRel p q :=
  TimeOrientation.chronoRel_congr fun x ↦ by
    simp [timeOrientation_apply, inner_tangentSpace_vectorSpace]

/-- **Opposite cones give opposite relations**: `p ≪ p + (1, 0)` for the field `(1, 0)` and not for
`(-1, 0)`, so `TimeOrientation.chronoRel_congr` needs its hypothesis `0 < ⟪τ', τ⟫`. -/
theorem chronoRel_and_not_chronoRel_neg (p : ℝ × F) :
    (timeOrientation F one_ne_zero).ChronoRel p (p + (1, 0)) ∧
      ¬ (timeOrientation F (neg_ne_zero.2 one_ne_zero)).ChronoRel p (p + (1, 0)) := by
  refine ⟨(chronoRel_time_and_not_chronoRel_zero F p).1, fun h ↦ ?_⟩
  have h' := ((chronoRel_iff F _ p _).1 h).2
  norm_num at h'

end Minkowski

section CoindexTwo

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- `ℂ × ℝ` with `⟪(z, a), (w, b)⟫ = Re(z̄w) - ab` has coindex two. -/
theorem coindex_complex_real : coindex (ℂ × ℝ) = 2 := by
  rw [coindex_prodDiff, Complex.finrank_real_complex]

/-- **In coindex two the timecone does not fix the future vectors**: `t' = (1 + i, 0)` lies in the
timecone of the timelike `t = (1, 0)`, and `v = (1 - 2i, 0)` is future timelike for `t` but not
future causal for `t'`. -/
theorem isFutureTimelike_and_not_isFutureCausal :
    IsTimelike ((1, 0) : ℂ × ℝ) ∧ IsFutureTimelike ((1, 0) : ℂ × ℝ) (1 + Complex.I, 0) ∧
      IsFutureTimelike ((1, 0) : ℂ × ℝ) (1 - 2 * Complex.I, 0) ∧
        ¬ IsFutureCausal ((1 + Complex.I, 0) : ℂ × ℝ) (1 - 2 * Complex.I, 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h ↦ ?_⟩
  all_goals simp [IsTimelike, IsFutureCausal, Complex.inner, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at *
  norm_num at *

/-- **The curve congruence fails in coindex two**: on the manifold `ℂ × ℝ`, the straight line along
`v = (1 - 2i, 0)` is a future timelike curve for the constant field `t = (1, 0)` and not a future
causal curve for the field `t' = (1 + i, 0)` in its timecones. So `isFutureCausalCurve_congr`
needs `IsLorentzian`. -/
theorem isFutureTimelikeCurve_and_not_isFutureCausalCurve :
    IsFutureTimelikeCurve 𝓘(ℝ, ℂ × ℝ) (fun _ ↦ ((1, 0) : ℂ × ℝ))
        (fun s : ℝ ↦ s • ((1 - 2 * Complex.I, 0) : ℂ × ℝ)) 0 1 ∧
      ¬ IsFutureCausalCurve 𝓘(ℝ, ℂ × ℝ) (fun _ ↦ ((1 + Complex.I, 0) : ℂ × ℝ))
        (fun s : ℝ ↦ s • ((1 - 2 * Complex.I, 0) : ℂ × ℝ)) 0 1 := by
  refine ⟨by simpa using (isFutureTimelikeCurve_lineMap (p := (0 : ℂ × ℝ))
    isFutureTimelike_and_not_isFutureCausal.2.2.1), fun h ↦ ?_⟩
  have hv := h.2.2 0 ⟨le_rfl, zero_le_one⟩
  rw [velocity_model_space, ((hasDerivAt_id' (0 : ℝ)).smul_const _).deriv, one_smul] at hv
  exact isFutureTimelike_and_not_isFutureCausal.2.2.2
    ((isFutureCausal_tangentSpace_iff _ _ _).1 hv)

end CoindexTwo

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsLorentzian I M]

/-- **Every Lorentzian manifold carries a timelike vector field**, chosen pointwise. A time
orientation is such a field that is continuous; without continuity, every Lorentzian manifold
would be time-orientable. -/
theorem exists_isTimelike : ∃ T : Π x : M, TangentSpace I x, ∀ x, IsTimelike (T x) :=
  ⟨fun x ↦ (exists_isTimelike_of_coindex_ne_zero (ne_of_eq_of_ne (coindex_eq_one (I := I) x)
      one_ne_zero)).choose,
    fun x ↦ (exists_isTimelike_of_coindex_ne_zero (ne_of_eq_of_ne (coindex_eq_one (I := I) x)
      one_ne_zero)).choose_spec⟩

end Continuity

end TimeOrientationTest
