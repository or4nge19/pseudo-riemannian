/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.FutureCone
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimeFunction
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Gradient
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeOrientation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian.Wick

/-!
# Temporal functions on time-oriented manifolds

With positive timelike square the gradient itself is future timelike. This is a pointwise
duality statement, independent of the regularity of the metric. Unit steepness is a
Lorentzian normalization and does not involve an auxiliary Riemannian metric.

## Main statements

* `TimeOrientation.isTemporalFunction_iff` identifies cone positivity with the gradient test.
* `TimeOrientation.isUnitSteep_iff` characterizes the unit bound by proper-time speed.
* `TimeOrientation.exists_wickMetric` gives the rotated metric with the regularity of the
  differential and the original metric.
-/

@[expose] public section

open Set Manifold PseudoInnerProductSpace Bundle
open scoped Manifold ContDiff

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsLorentzian I M]
  (o : TimeOrientation I M) {T : M → ℝ}

/-- The strict dual of the future causal cone is the future timecone. -/
theorem mem_timecone_iff_forall_pos {x : M} {w : TangentSpace I x} :
    w ∈ o.timecone x ↔ ∀ v ∈ o.coneStructure.cone x, 0 < pseudoInner ℝ v w := by
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  have ht' := o.isTimelike_of_mem_timecone ht
  rw [o.timecone_eq_of_mem ht, mem_ofPred_eq,
    isFutureTimelike_iff_forall_inner_pos (coindex_eq_one x) ht']
  constructor
  · intro h v hv
    have hf := (o.mem_coneStructure_cone_iff ht).mp hv
    exact h v hf.1.1 hf.2.le hf.ne_zero
  · intro h v hv hv' hne
    exact h v ((o.mem_coneStructure_cone_iff ht).mpr
      ((eq_zero_or_isFutureCausal (coindex_eq_one x) ht' hv hv').resolve_left hne))

variable [FiniteDimensional ℝ E]

/-- Metric characterization of temporality in the positive-time convention. -/
theorem isTemporalFunction_iff :
    o.coneStructure.IsTemporalFunction T ↔
      ContMDiff I 𝓘(ℝ) 1 T ∧ ∀ x, gradient I T x ∈ o.timecone x := by
  simp only [ConeStructure.IsTemporalFunction, o.mem_timecone_iff_forall_pos,
    inner_gradient_right]

/-- Unit steepness normalizes the positive Lorentzian square of a temporal gradient. -/
def IsUnitSteep (T : M → ℝ) : Prop :=
  o.coneStructure.IsTemporalFunction T ∧
    ∀ x, 1 ≤ pseudoInner ℝ (gradient I T x) (gradient I T x)

/-- A temporal function is unit steep exactly when its differential dominates the
proper-time speed of every future causal vector. Test the converse on the gradient. -/
theorem isUnitSteep_iff (h : o.coneStructure.IsTemporalFunction T) :
    o.IsUnitSteep T ↔ ∀ x, ∀ v ∈ o.coneStructure.cone x,
      √(pseudoInner ℝ v v) ≤ mvfderiv I T x v := by
  have hg := (o.isTemporalFunction_iff.mp h).2
  constructor
  · intro hu x v hv
    have ht := o.isTimelike_of_mem_timecone (hg x)
    have hf := (o.mem_coneStructure_cone_iff (hg x)).mp hv
    have hcs := ht.isFutureTimelike_self.isFutureCausal.sqrt_mul_sqrt_le_inner
      (coindex_eq_one x) ht hf
    rw [inner_gradient_left T x v] at hcs
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (hu.2 x))).trans hcs
  · intro hu
    refine ⟨h, fun x ↦ ?_⟩
    have ht := o.isTimelike_of_mem_timecone (hg x)
    have hle := hu x _ (o.timecone_subset_coneStructure_cone x (hg x))
    rw [← inner_gradient_left, Real.sqrt_le_self_iff] at hle
    exact hle.resolve_left ht.ne'

/-- The Wick length of a future causal vector is at most `√2` times its time increment. -/
theorem sqrt_wickForm_le_mvfderiv (h : o.coneStructure.IsTemporalFunction T)
    {x : M} {v : TangentSpace I x} (hv : v ∈ o.coneStructure.cone x) :
    √(wickForm (mvfderiv I T x) v v) ≤ √2 * mvfderiv I T x v := by
  have hg := (o.isTemporalFunction_iff.mp h).2 x
  have hf := (o.mem_coneStructure_cone_iff hg).mp hv
  have ht : IsTimelike (sharpL _ (mvfderiv I T x)) := o.isTimelike_of_mem_timecone hg
  simpa only [abs_of_pos (h.2 x v hv)] using sqrt_wickForm_le ht hf.1.1

variable {n : ℕ∞ω}
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]

/-- The inverse gradient square is as regular as the gradient and metric. -/
theorem contMDiff_inv_gradient_sq (h : o.coneStructure.IsTemporalFunction T)
    (hT : ContMDiff I 𝓘(ℝ) (n + 1) T) :
    ContMDiff I 𝓘(ℝ) n (fun x ↦ (pseudoInner ℝ (gradient I T x) (gradient I T x))⁻¹) :=
  (hT.gradient.pseudoInner_bundle hT.gradient).inv₀ fun x ↦
    (o.isTimelike_of_mem_timecone ((o.isTemporalFunction_iff.mp h).2 x)).ne'

/-- The Wick metric of a temporal function as a Riemannian metric on the tangent bundle.
Order zero gives the continuous metric of any temporal function for a continuous metric. -/
theorem exists_wickMetric (h : o.coneStructure.IsTemporalFunction T)
    (hT : ContMDiff I 𝓘(ℝ) (n + 1) T) :
    ∃ g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _),
      ∀ x, g.inner x = wickForm (mvfderiv I T x) := by
  have hd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ)
        x (mvfderiv I T x)) :=
    fun x ↦ CovariantDerivative.contMDiffAt_trivial (hT x)
  exact ⟨Bundle.wickMetric hd (fun x ↦ coindex_eq_one x)
    (fun x ↦ o.isTimelike_of_mem_timecone ((o.isTemporalFunction_iff.mp h).2 x)), fun _ ↦ rfl⟩

end PseudoRiemannian.TimeOrientation
