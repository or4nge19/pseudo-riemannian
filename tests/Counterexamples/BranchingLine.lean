/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The branching line

A non-Hausdorff manifold: a copy of `ℝ` and a copy of `[0, ∞)`, the quotient `q` of two lines
glued along `(-∞, 0)`, topologized by `TopologicalSpace.coinduced`. It is a boundaryless `C^∞`
manifold modelled on `ℝ` (`instIsManifold`) with two charts, both reading a point by its coordinate
`c`, so every tangent coordinate change is the identity (`tangentCoordChange_eq`). The branch
points `left 0` and `right 0` have no disjoint neighbourhoods, so no open set containing both is
Hausdorff (`not_t2Space_of_mem`, `not_t2Space`).

It is the datum of `tests/Counterexamples/HausdorffWitness.lean`, which shows that the Stokes
formula fails on it.
-/

@[expose] public section

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Counterexample.BranchingLine

/-- **The branching line**: a copy of `ℝ` and a copy of `[0, ∞)`, topologized as the quotient
`q` of two lines glued along `(-∞, 0)`. -/
inductive X : Type
  /-- A point of the first copy. -/
  | left : ℝ → X
  /-- A point of the second copy, at a coordinate `≥ 0`. -/
  | right : Ici (0 : ℝ) → X

/-- The quotient map from two lines: the negative half of the second lands on the first. -/
def q : ℝ ⊕ ℝ → X
  | .inl t => .left t
  | .inr t => if h : 0 ≤ t then .right ⟨t, h⟩ else .left t

instance : TopologicalSpace X := TopologicalSpace.coinduced q inferInstance

/-- The coordinate of a point, on either copy. -/
def c : X → ℝ
  | .left t => t
  | .right t => t

theorem continuous_q : Continuous q := continuous_coinduced_rng

@[simp] theorem c_left (t : ℝ) : c (.left t) = t := rfl

@[simp] theorem c_right (t : Ici (0 : ℝ)) : c (.right t) = t := rfl

theorem q_inr_of_neg {t : ℝ} (h : t < 0) : q (.inr t) = .left t := dite_eq_right (not_le.2 h)

theorem q_inr_of_nonneg {t : ℝ} (h : 0 ≤ t) : q (.inr t) = .right ⟨t, h⟩ := dite_eq_left h

theorem c_q (z : ℝ ⊕ ℝ) : c (q z) = Sum.elim id id z := by
  rcases z with t | t
  · rfl
  · rcases lt_or_ge t 0 with h | h
    · rw [q_inr_of_neg h]
      rfl
    · rw [q_inr_of_nonneg h]
      rfl

theorem continuous_c : Continuous c :=
  continuous_coinduced_dom.2 ((continuous_id.sumElim continuous_id).congr fun z => (c_q z).symm)

theorem continuous_left : Continuous X.left := continuous_q.comp continuous_inl

theorem continuous_q_inr : Continuous fun t => q (.inr t) := continuous_q.comp continuous_inr

/-- The source of the second chart: the second copy and the negative half of the first. -/
def S₂ : Set X := X.left '' Iio 0 ∪ range X.right

theorem preimage_q_range_left :
    q ⁻¹' range X.left = range Sum.inl ∪ Sum.inr '' Iio 0 := by
  ext (t | t)
  · simp [q]
  · rcases lt_or_ge t 0 with h | h
    · simp [q_inr_of_neg h, h]
    · simp [q_inr_of_nonneg h, not_lt.2 h]

theorem preimage_q_S₂ : q ⁻¹' S₂ = Sum.inl '' Iio 0 ∪ range Sum.inr := by
  ext (t | t)
  · simp [q, S₂]
  · rcases lt_or_ge t 0 with h | h
    · simp [q_inr_of_neg h, S₂, h]
    · simp [q_inr_of_nonneg h, S₂]

theorem isOpen_range_left : IsOpen (range X.left) := isOpen_coinduced.2
  (preimage_q_range_left ▸ isOpen_range_inl.union (isOpenMap_inr _ isOpen_Iio))

theorem isOpen_S₂ : IsOpen S₂ := isOpen_coinduced.2
  (preimage_q_S₂ ▸ (isOpenMap_inl _ isOpen_Iio).union isOpen_range_inr)

/-- The chart of the first copy. -/
def chart₁ : OpenPartialHomeomorph X ℝ where
  toFun := c
  invFun := X.left
  source := range X.left
  target := univ
  map_source' _ _ := mem_univ _
  map_target' t _ := mem_range_self t
  left_inv' := by
    rintro _ ⟨t, rfl⟩
    rfl
  right_inv' _ _ := rfl
  open_source := isOpen_range_left
  open_target := isOpen_univ
  continuousOn_toFun := continuous_c.continuousOn
  continuousOn_invFun := continuous_left.continuousOn

/-- The chart of the second copy, through the negative half of the first. -/
def chart₂ : OpenPartialHomeomorph X ℝ where
  toFun := c
  invFun t := q (.inr t)
  source := S₂
  target := univ
  map_source' _ _ := mem_univ _
  map_target' t _ := by
    rcases lt_or_ge t 0 with h | h
    · rw [q_inr_of_neg h]
      exact Or.inl (mem_image_of_mem _ h)
    · rw [q_inr_of_nonneg h]
      exact Or.inr (mem_range_self _)
  left_inv' := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩)
    · exact q_inr_of_neg ht
    · exact q_inr_of_nonneg ht
  right_inv' t _ := c_q (.inr t)
  open_source := isOpen_S₂
  open_target := isOpen_univ
  continuousOn_toFun := continuous_c.continuousOn
  continuousOn_invFun := continuous_q_inr.continuousOn

instance : ChartedSpace ℝ X where
  atlas := {chart₁, chart₂}
  chartAt
    | .left _ => chart₁
    | .right _ => chart₂
  mem_chart_source
    | .left t => mem_range_self t
    | .right t => Or.inr (mem_range_self t)
  chart_mem_atlas
    | .left _ => Or.inl rfl
    | .right _ => Or.inr rfl

theorem coe_of_mem_atlas {e : OpenPartialHomeomorph X ℝ} (he : e ∈ atlas ℝ X) : ⇑e = c := by
  rcases he with rfl | rfl <;> rfl

theorem c_symm_of_mem_atlas {e : OpenPartialHomeomorph X ℝ} (he : e ∈ atlas ℝ X) (t : ℝ) :
    c (e.symm t) = t := by
  rcases he with rfl | rfl
  · rfl
  · exact c_q (.inr t)

instance instIsManifold : IsManifold 𝓘(ℝ, ℝ) ∞ X :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => contDiffOn_id.congr fun t _ => by
    simp [coe_of_mem_atlas he', c_symm_of_mem_atlas he]

theorem coe_extChartAt (x : X) : ⇑(extChartAt 𝓘(ℝ, ℝ) x) = c := by
  rw [extChartAt_coe, coe_of_mem_atlas (chart_mem_atlas ℝ x), modelWithCornersSelf_coe,
    Function.id_comp]

theorem c_extChartAt_symm (x : X) (t : ℝ) : c ((extChartAt 𝓘(ℝ, ℝ) x).symm t) = t := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  exact c_symm_of_mem_atlas (chart_mem_atlas ℝ x) t

/-- **Every tangent coordinate change is the identity**: both charts read a point by `c`. -/
theorem tangentCoordChange_eq (x y z : X) :
    tangentCoordChange 𝓘(ℝ, ℝ) x y z = ContinuousLinearMap.id ℝ ℝ := by
  rw [tangentCoordChange_def, coe_extChartAt y,
    (funext (c_extChartAt_symm x) : c ∘ ⇑(extChartAt 𝓘(ℝ, ℝ) x).symm = id),
    ModelWithCorners.range_eq_univ, fderivWithin_univ, fderiv_id]

theorem contMDiff_c : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c := fun x =>
  coe_extChartAt x ▸ contMDiffAt_extChartAt

/-- **No open set containing both branch points is Hausdorff**: for `t < 0` near `0`, the point
`t` of the first copy is near both `left 0` and `right 0`. -/
theorem not_t2Space_of_mem {U : Set X} (hU : IsOpen U) (hl : X.left 0 ∈ U)
    (hr : X.right ⟨0, le_rfl⟩ ∈ U) : ¬ T2Space U := by
  intro hT
  obtain ⟨u, v, hu, hv, hau, hav, huv⟩ := t2_separation (x := (⟨X.left 0, hl⟩ : U))
    (y := ⟨X.right ⟨0, le_rfl⟩, hr⟩) (by simp)
  have hlu : X.left ⁻¹' (Subtype.val '' u) ∈ 𝓝 0 :=
    continuous_left.continuousAt.preimage_mem_nhds
      ((hU.isOpenMap_subtype_val u hu).mem_nhds ⟨_, hau, rfl⟩)
  have hrv : (fun t => q (.inr t)) ⁻¹' (Subtype.val '' v) ∈ 𝓝 0 :=
    continuous_q_inr.continuousAt.preimage_mem_nhds (by
      rw [q_inr_of_nonneg le_rfl]
      exact (hU.isOpenMap_subtype_val v hv).mem_nhds ⟨_, hav, rfl⟩)
  obtain ⟨t, ht, htu, htv⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin (Iio (0 : ℝ))
    (inter_mem hlu hrv))
  rw [mem_preimage, q_inr_of_neg ht] at htv
  exact Set.disjoint_left.1 ((disjoint_image_iff Subtype.val_injective).2 huv) htu htv

/-- **The branching line is not Hausdorff.** -/
theorem not_t2Space : ¬ T2Space X := fun _ ↦
  not_t2Space_of_mem isOpen_univ (mem_univ _) (mem_univ _) inferInstance

end Counterexample.BranchingLine
