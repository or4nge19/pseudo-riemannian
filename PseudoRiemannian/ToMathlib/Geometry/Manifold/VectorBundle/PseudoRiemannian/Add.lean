/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Perturbing a metric by a symmetric field of forms

A `C^n` metric `g` on a vector bundle plus a symmetric `C^n` field `h` of bilinear forms is again a
`C^n` metric wherever the sum stays nondegenerate (`Bundle.ContMDiffPseudoRiemannianMetric.add`).
For a positive definite `g` with `|h(v, v)| ≤ C g(v, v)`, the sum `g + q h` is positive definite, so
nondegenerate, for `|q| C < 1` (`ContMDiffPseudoRiemannianMetric.add_smul_pos`); on a compact
base such a `C` exists for every continuous `h`. This is how the deformed metrics `g + q h` of
gluing and of perturbation theory are installed as metrics.

## Main definitions

* `Bundle.ContMDiffPseudoRiemannianMetric.add g h`: the metric `g + h`, given its nondegeneracy.

## Main statements

* `Bundle.ContMDiffPseudoRiemannianMetric.add_metric`: `(g + h)(v, w) = g(v, w) + h(v, w)`.
* `Bundle.ContMDiffPseudoRiemannianMetric.nondegenerate_of_pos`: positive definite forms are
  nondegenerate.
* `Bundle.ContMDiffPseudoRiemannianMetric.add_smul_pos`: `g + q h` is positive definite for
  `|q| C < 1`.
* `ContinuousLinearMap.exists_abs_apply_self_le`: a continuous family of bilinear forms on a
  compact space has such a bound `|T x (v, v)| ≤ C ‖v‖²`.
-/

public section

open Bundle
open scoped Manifold ContDiff

/-- **A continuous family of bilinear forms on a compact space is uniformly bounded**:
`|T x (v, v)| ≤ C ‖v‖²`. Through a norm `‖dι v‖² = g(v, v)` this is the constant `C` of
`Bundle.ContMDiffPseudoRiemannianMetric.add_smul_pos`. -/
theorem ContinuousLinearMap.exists_abs_apply_self_le {X V : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : X → V →L[ℝ] V →L[ℝ] ℝ} (hT : Continuous T) :
    ∃ C, 0 ≤ C ∧ ∀ x v, |T x v v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (f := T) isCompact_univ
    hT.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x v ↦ ?_⟩
  calc |T x v v| = ‖T x v v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖T x‖ * ‖v‖ * ‖v‖ := (T x).le_opNorm₂ v v
    _ ≤ max C 0 * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right ((hC x (Set.mem_univ x)).trans (le_max_left _ _))
        (sq_nonneg _)

namespace Bundle.ContMDiffPseudoRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

@[expose] public section

/-- **A metric plus a symmetric field of forms**, given that the sum is nondegenerate: the
`C^n` metric `b ↦ g b + h b` for a `C^n` symmetric `h`. -/
noncomputable def add [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    (g : ContMDiffPseudoRiemannianMetric IB n F E)
    (h : Π b : B, E b →L[ℝ] E b →L[ℝ] ℝ) (hsymm : ∀ b v w, h b v w = h b w v)
    (hh : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (h b)))
    (hnd : ∀ b (v : E b), (∀ w, g.metric b v w + h b v w = 0) → v = 0) :
    ContMDiffPseudoRiemannianMetric IB n F E where
  metric b := g.metric b + h b
  symm b v w := by
    simp only [add_apply]
    rw [g.symm, hsymm]
  nondegenerate b v hv := hnd b v fun w ↦ by simpa using hv w
  contMDiff := g.contMDiff.add_section hh

end

variable {g : ContMDiffPseudoRiemannianMetric IB n F E} {h : Π b : B, E b →L[ℝ] E b →L[ℝ] ℝ}

@[simp]
theorem add_metric [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    (hsymm : ∀ b v w, h b v w = h b w v)
    (hh : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (h b)))
    (hnd : ∀ b (v : E b), (∀ w, g.metric b v w + h b v w = 0) → v = 0) (b : B) :
    (g.add h hsymm hh hnd).metric b = g.metric b + h b :=
  rfl

/-- **A positive definite form is nondegenerate.** -/
theorem nondegenerate_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {A : V →L[ℝ] V →L[ℝ] ℝ} (hA : ∀ v, v ≠ 0 → 0 < A v v) (v : V) (hv : ∀ w, A v w = 0) :
    v = 0 := by
  by_contra h0
  exact (hA v h0).ne' (hv v)

/-- **A small multiple of a bounded symmetric field keeps a metric positive definite**: if
`0 < g(v, v)` for `v ≠ 0` and `|h(v, v)| ≤ C g(v, v)`, then `g + q h` is positive definite for
`|q| C < 1`. -/
theorem add_smul_pos {b : B} (hg : ∀ v : E b, v ≠ 0 → 0 < g.metric b v v) {C q : ℝ}
    (hC : ∀ v : E b, |h b v v| ≤ C * g.metric b v v) (hq : |q| * C < 1) (v : E b) (hv : v ≠ 0) :
    0 < (g.metric b + q • h b) v v := by
  have hgv := hg v hv
  have h1 : |q * h b v v| ≤ |q| * C * g.metric b v v := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC v) (abs_nonneg q)
  have h2 : -(q * h b v v) ≤ |q| * C * g.metric b v v := (neg_le_abs _).trans h1
  simp only [add_apply, smul_apply, smul_eq_mul]
  nlinarith

end Bundle.ContMDiffPseudoRiemannianMetric
