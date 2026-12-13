/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeOrientation

/-!
# Two components, four time orientations

`PseudoRiemannian.TimeOrientation.card_eq_two` assumes a connected manifold. The two half-lines
`ℝ \ {0}` with the metric `dt²` of the line form a Lorentzian manifold, with a continuous metric,
whose components are oriented independently: the fields `1`, `-1`, `t / |t|` and `-t / |t|` give
four pairwise distinct time orientations, so there are not exactly two.
-/

@[expose] public section

open Set PseudoInnerProductSpace PseudoRiemannian Manifold
open scoped Manifold Topology

namespace Counterexample.TimeOrientationComponents

/-- The two half-lines `ℝ \ {0}`. -/
def halfLines : TopologicalSpace.Opens ℝ := ⟨{t | t ≠ 0}, isOpen_ne⟩

noncomputable instance (x : halfLines) : PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ) x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ ℝ)

theorem pseudoInner_eq (x : halfLines) (u v : ℝ) :
    pseudoInner ℝ (E := TangentSpace 𝓘(ℝ) x) u v = u * v :=
  (RCLike.inner_apply' u v).trans (by rw [conj_trivial])

theorem coindex_real : coindex ℝ = 1 := by
  rw [coindex_eq_of_negDef_of_posDef (V := (⊥ : Submodule ℝ ℝ)) (W := ⊤) (fun v hv h ↦ (h hv).elim)
    (fun w _ hw ↦ by
      rw [pseudoInner_eq_inner, RCLike.inner_apply', conj_trivial]
      exact mul_self_pos.2 hw)
    (by simp), finrank_top, Module.finrank_self]

instance : IsLorentzian 𝓘(ℝ) halfLines := ⟨fun _ ↦ coindex_real⟩

instance : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ) 0 ℝ (TangentSpace 𝓘(ℝ) : halfLines → Type _) :=
  (TopologicalSpace.Opens.isContMDiffPseudoRiemannianBundle_iff_contDiffOn
    (g := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) fun x u v ↦ pseudoInner_eq x u v).2 contDiffOn_const

/-- A continuous function is a continuous vector field of the half-lines. -/
theorem continuous_mk {f : halfLines → ℝ} (hf : Continuous f) :
    Continuous fun x : halfLines ↦ (⟨x, f x⟩ : TangentBundle 𝓘(ℝ) halfLines) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ (FiberBundle.continuousAt_totalSpace _ _).2
    ⟨continuousAt_id, hf.continuousAt.congr (Filter.Eventually.of_forall fun x ↦
      (halfLines.trivializationAt_snd x₀ x (f x)).symm)⟩

/-- The time orientation of the field `T`, timelike where it does not vanish. -/
noncomputable def orient (T : halfLines → ℝ) (hT : Continuous T) (h0 : ∀ x, T x ≠ 0) :
    TimeOrientation 𝓘(ℝ) halfLines :=
  TimeOrientation.ofField T (continuous_mk hT) fun x ↦
    isTimelike_def.2 ((pseudoInner_eq x (T x) (T x)).symm ▸ mul_self_pos.2 (h0 x))

theorem one_mem_orient_iff {T : halfLines → ℝ} {hT : Continuous T} {h0 : ∀ x, T x ≠ 0}
    (x : halfLines) : (1 : ℝ) ∈ (orient T hT h0).timecone x ↔ 0 < T x := by
  have h : (0 < pseudoInner ℝ (E := TangentSpace 𝓘(ℝ) x) (1 : ℝ) (1 : ℝ) ∧
      0 < pseudoInner ℝ (E := TangentSpace 𝓘(ℝ) x) (1 : ℝ) (T x)) ↔ 0 < T x := by
    rw [pseudoInner_eq x 1 1, pseudoInner_eq x 1 (T x)]
    simp
  exact h

/-- The sign `t / |t|`, continuous on the half-lines. -/
noncomputable def sgn (x : halfLines) : ℝ := (x : ℝ) / |(x : ℝ)|

theorem continuous_sgn : Continuous sgn :=
  continuous_subtype_val.div (continuous_abs.comp continuous_subtype_val) fun x ↦ abs_ne_zero.2 x.2

theorem sgn_ne_zero (x : halfLines) : sgn x ≠ 0 :=
  div_ne_zero x.2 (abs_ne_zero.2 x.2)

/-- The four time orientations `1`, `-1`, `t / |t|`, `-t / |t|`. -/
noncomputable def orientations : Fin 4 → TimeOrientation 𝓘(ℝ) halfLines
  | 0 => orient (fun _ ↦ 1) continuous_const fun _ ↦ one_ne_zero
  | 1 => orient (fun _ ↦ -1) continuous_const fun _ ↦ neg_ne_zero.2 one_ne_zero
  | 2 => orient sgn continuous_sgn sgn_ne_zero
  | 3 => orient (fun x ↦ -sgn x) continuous_sgn.neg fun x ↦ neg_ne_zero.2 (sgn_ne_zero x)

/-- The points `1` and `-1`, one on each half-line. -/
def pos : halfLines := ⟨1, one_ne_zero⟩

/-- The point `-1`. -/
def neg : halfLines := ⟨-1, neg_ne_zero.2 one_ne_zero⟩

theorem sgn_pos : sgn pos = 1 := by simp [sgn, pos]

theorem sgn_neg : sgn neg = -1 := by simp [sgn, neg]

/-- **The four time orientations are pairwise distinct**: they are told apart by whether `1` is
future at `1` and at `-1`. -/
theorem injective_orientations : Function.Injective orientations := by
  have key : ∀ i, ((1 : ℝ) ∈ (orientations i).timecone pos ↔ i = 0 ∨ i = 2) ∧
      ((1 : ℝ) ∈ (orientations i).timecone neg ↔ i = 0 ∨ i = 3) := by
    intro i
    fin_cases i <;> simp [orientations, one_mem_orient_iff, sgn_pos, sgn_neg]
  intro i j hij
  have h₁ := (key i).1
  have h₂ := (key i).2
  rw [hij, (key j).1] at h₁
  rw [hij, (key j).2] at h₂
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Connectedness is forced in `TimeOrientation.card_eq_two`**: the time-orientable Lorentzian
manifold `ℝ \ {0}`, with a continuous metric, does not have exactly two time orientations. -/
theorem not_card_eq_two : Nat.card (TimeOrientation 𝓘(ℝ) halfLines) ≠ 2 := by
  intro h
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 h
  have hmem : ∀ i, orientations i = a ∨ orientations i = b := fun i ↦ by
    simpa using (Set.ext_iff.1 hab (orientations i)).2 trivial
  have h01 : orientations 0 ≠ orientations 1 := injective_orientations.ne (by decide)
  have h02 : orientations 0 ≠ orientations 2 := injective_orientations.ne (by decide)
  have h12 : orientations 1 ≠ orientations 2 := injective_orientations.ne (by decide)
  rcases hmem 0 with h₀ | h₀ <;> rcases hmem 1 with h₁ | h₁ <;> rcases hmem 2 with h₂ | h₂ <;>
    first
    | exact h01 (h₀.trans h₁.symm)
    | exact h02 (h₀.trans h₂.symm)
    | exact h12 (h₁.trans h₂.symm)

theorem isTimeOrientable : IsTimeOrientable 𝓘(ℝ) halfLines := ⟨orientations 0⟩

theorem not_connectedSpace : ¬ ConnectedSpace halfLines := fun _ ↦
  not_card_eq_two (TimeOrientation.card_eq_two isTimeOrientable)

end Counterexample.TimeOrientationComponents
