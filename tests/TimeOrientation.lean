/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LengthComparison
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeOrientation
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.NullCone
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Time orientations

`PseudoRiemannian.TimeOrientation I M` is a choice of timecones, locally those of a continuous
timelike vector field, and its cone structure carries the causal relations. This file checks that it
is the right object.

* Minkowski space `ℝ × F` has the time orientation of the constant field `(c, 0)`, `c ≠ 0`. Its
  chronological relation is `q - p` future timelike (`chronoLT_ofField_const_iff`), so it relates
  `p ≪ p + (1, 0)`.
* A time orientation is its cones: the fields `(2, 0)` and `(1, 0)` give the same time orientation,
  and `(-1, 0)` gives the opposite one, for which `p ≪ p + (1, 0)` fails.
* Coindex one is needed for the cone structure: on `ℂ × ℝ`, of coindex two, a vector `t'` in the
  timecone of `t` has different future causal vectors, so the causal cone of a timecone is not
  defined.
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

omit [FiniteDimensional ℝ F] in
theorem isTimelike_const {c : ℝ} (hc : c ≠ 0) (x : ℝ × F) :
    IsTimelike (E := TangentSpace 𝓘(ℝ, ℝ × F) x) ((c, 0) : ℝ × F) := by
  simp only [IsTimelike, inner_tangentSpace_vectorSpace, prodDiff_pseudoInner,
    _root_.inner_zero_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sub_zero]
  positivity

/-- The time orientation of the constant field `(c, 0)`, `c ≠ 0`, of Minkowski space. -/
@[expose] noncomputable def timeOrientation {c : ℝ} (hc : c ≠ 0) :
    TimeOrientation 𝓘(ℝ, ℝ × F) (ℝ × F) :=
  TimeOrientation.ofField (fun _ ↦ ((c, 0) : ℝ × F)) (TimeOrientation.continuous_mk_const _)
    (isTimelike_const F hc)

omit [FiniteDimensional ℝ F] in
/-- **Minkowski space is time-orientable.** -/
theorem isTimeOrientable : IsTimeOrientable 𝓘(ℝ, ℝ × F) (ℝ × F) :=
  ⟨timeOrientation F one_ne_zero⟩

theorem coindex_minkowski : PseudoInnerProductSpace.coindex (ℝ × F) = 1 := by
  rw [coindex_prodDiff, Module.finrank_self]

/-- **The chronological future of Minkowski space is the open future timecone**: for the time
orientation `(c, 0)`, `p ≪ q` exactly when `q - p` is future timelike relative to `(c, 0)`. -/
theorem chronoLT_iff {c : ℝ} (hc : c ≠ 0) (p q : ℝ × F) :
    (timeOrientation F hc).coneStructure.ChronoLT p q ↔
      IsFutureTimelike ((c, 0) : ℝ × F) (q - p) :=
  TimeOrientation.chronoLT_ofField_const_iff (coindex_minkowski F) (isTimelike_const F hc 0)

/-- **The standard time orientation relates `p ≪ p + (1, 0)`.** -/
theorem chronoLT_time (p : ℝ × F) :
    (timeOrientation F one_ne_zero).coneStructure.ChronoLT p (p + (1, 0)) :=
  (chronoLT_iff F one_ne_zero p _).2 (by simp [IsFutureTimelike, IsTimelike])

/-- **A time orientation is its cones**: the fields `(2, 0)` and `(1, 0)` select the same
timecones, so they are the same time orientation. -/
theorem timeOrientation_two_eq_one :
    timeOrientation F two_ne_zero = timeOrientation F one_ne_zero :=
  TimeOrientation.ext <| funext fun x ↦ Set.ext fun v ↦
    isFutureTimelike_congr (coindex_minkowski F) (isTimelike_const F two_ne_zero x).isCausal
      ⟨isTimelike_const F one_ne_zero x, by
        simp [inner_tangentSpace_vectorSpace, prodDiff_pseudoInner]⟩

/-- **The field `(-1, 0)` gives the opposite time orientation**, for which `p ≪ p + (1, 0)` fails:
`TimeOrientation.eq_or_eq_neg` has two alternatives. -/
theorem chronoLT_and_not_chronoLT_neg (p : ℝ × F) :
    (timeOrientation F one_ne_zero).coneStructure.ChronoLT p (p + (1, 0)) ∧
      ¬ (timeOrientation F (neg_ne_zero.2 one_ne_zero)).coneStructure.ChronoLT p (p + (1, 0)) := by
  refine ⟨chronoLT_time F p, fun h ↦ ?_⟩
  have h' := ((chronoLT_iff F _ p _).1 h).2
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
