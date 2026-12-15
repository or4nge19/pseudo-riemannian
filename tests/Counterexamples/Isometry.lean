/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.IsometryRigidity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubmanifold
public import tests.Counterexamples.BranchingLine

/-!
# Hypotheses of local isometry and rigidity

The first coordinate inclusion separates isometric immersion from local isometry. On the
Euclidean line, reflection and the absolute value on the punctured line separate the
first-order and connectedness assumptions of O'Neill's Proposition 3.62. The two branches
of the branching line separate the Hausdorff hypothesis on the target.
-/

public noncomputable section

open Filter Set PseudoRiemannian Module
open scoped Manifold ContDiff Topology TopologicalSpace.Opens

namespace Counterexample.Isometry

attribute [local instance] tangentPseudoInnerProductSpace

/-- The isometric inclusion of the horizontal axis into the Euclidean plane. -/
@[expose] def inl : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometry.toSpanSingleton ℝ _ (v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (by simp [EuclideanSpace.single, PiLp.norm_single])

/-- Dropping only the dimension equality in `isLocalIsometryAt_of_finrank_eq` fails.
The horizontal inclusion is smooth and isometric everywhere but fails at the origin. -/
theorem inl_not_isLocalIsometryAt :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ inl 0 ∧
    (∀ᶠ y in 𝓝 (0 : ℝ), IsIsometricAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) inl y) ∧
    finrank ℝ ℝ ≠ finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
    ¬ IsLocalIsometryAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ inl 0 := by
  have hdim : finrank ℝ ℝ ≠ finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine ⟨(contMDiff_iff_contDiff.2 inl.toContinuousLinearMap.contDiff) 0,
    .of_forall fun x u v ↦ ?_, hdim, fun h ↦ hdim h.finrank_eq⟩
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) inl x = inl.toContinuousLinearMap :=
    (hasMFDerivAt_iff_hasFDerivAt.2 inl.toContinuousLinearMap.hasFDerivAt).mfderiv
  rw [hd]
  exact inl.inner_map_map u v

/-- Reflection of the line is a local isometry. -/
theorem isLocalIsometry_neg : IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ -t) := by
  let L : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hd (x : ℝ) : mfderiv 𝓘(ℝ) 𝓘(ℝ) L x = L :=
    (hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt).mfderiv
  refine (isLocalIsometry_iff_of_finrank_eq (f := ⇑L) rfl).2
    ⟨contMDiff_iff_contDiff.2 L.contDiff, fun x u v ↦ ?_⟩
  rw [hd]
  exact inner_neg_neg (𝕜 := ℝ) (E := ℝ) u v

/-- Without equality of the differentials in `IsLocalIsometry.eq_of_mfderiv_eq`, even on
the connected Euclidean line, the identity and reflection agree at zero alone. -/
theorem reflection :
    IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 (id : ℝ → ℝ) ∧
    IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ -t) ∧
    id (0 : ℝ) = -(0 : ℝ) ∧
    mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ) ≠ mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ -t) 0 ∧
    (id : ℝ → ℝ) ≠ (fun t ↦ -t) := by
  have hi := isLocalIsometry_id 𝓘(ℝ) 2 (M := ℝ)
  have he : id (0 : ℝ) = -(0 : ℝ) := neg_zero.symm
  have hn : (id : ℝ → ℝ) ≠ (fun t ↦ -t) := fun h ↦ by
    have := congrFun h 1
    norm_num at this
  exact ⟨hi, isLocalIsometry_neg, he,
    fun hd ↦ hn (hi.eq_of_mfderiv_eq isLocalIsometry_neg he hd), hn⟩

/-- Without equality of the values in `IsLocalIsometry.eq_of_mfderiv_eq`, a translation has
the same derivative as the identity everywhere and agrees with it nowhere. -/
theorem translation :
    let g : ℝ → ℝ := fun t ↦ t + 1
    IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 (id : ℝ → ℝ) ∧ IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 g ∧
    (∀ x, mfderiv 𝓘(ℝ) 𝓘(ℝ) id x = mfderiv 𝓘(ℝ) 𝓘(ℝ) g x) ∧
    (∀ x, id x ≠ g x) ∧ id ≠ g := by
  intro g
  have hd (x : ℝ) : mfderiv 𝓘(ℝ) 𝓘(ℝ) g x = ContinuousLinearMap.id ℝ ℝ :=
    (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id x).add_const (1 : ℝ))).mfderiv
  have hg : IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 g := by
    refine (isLocalIsometry_iff_of_finrank_eq rfl).2
      ⟨contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const), fun x u v ↦ ?_⟩
    rw [hd]
    rfl
  have hn : ∀ x, id x ≠ g x := by simp [g]
  exact ⟨isLocalIsometry_id _ _, hg, fun x ↦ mfderiv_id.trans (hd x).symm,
    hn, fun h ↦ hn 0 (congrFun h 0)⟩

/-- The punctured line, with the restricted Euclidean metric. -/
@[expose] def puncturedLine : TopologicalSpace.Opens ℝ :=
  ⟨{x | x ≠ 0}, isOpen_ne⟩

/-- Dropping only preconnectedness in `IsLocalIsometry.eq_of_mfderiv_eq` fails. Inclusion
and absolute value agree near one but differ on the other component of the punctured line. -/
theorem abs_puncturedLine :
    let f : puncturedLine → ℝ := Subtype.val
    let g : puncturedLine → ℝ := fun x ↦ |(x : ℝ)|
    let p : puncturedLine := ⟨1, one_ne_zero⟩
    IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 f ∧ IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 g ∧ f p = g p ∧
    mfderiv 𝓘(ℝ) 𝓘(ℝ) f p = mfderiv 𝓘(ℝ) 𝓘(ℝ) g p ∧ ¬ PreconnectedSpace puncturedLine ∧
    f ≠ g := by
  intro f g p
  have hf : IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 f :=
    ((puncturedLine.isIsometricImmersion_subtypeVal (I := 𝓘(ℝ))).isLocalIsometry rfl).of_le
      (by norm_num)
  have hpos (x : puncturedLine) (hx : 0 < (x : ℝ)) : g =ᶠ[𝓝 x] f :=
    (hf.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hy ↦ abs_of_pos hy
  have hg : IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 g := by
    intro x
    rcases lt_or_gt_of_ne (x.property : (x : ℝ) ≠ 0) with hx | hx
    · refine ((isLocalIsometry_neg.comp hf) x).congr_of_eventuallyEq ?_
      exact (hf.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun _ hy ↦ abs_of_neg hy
    · exact (hf x).congr_of_eventuallyEq (hpos x hx)
  have he := (hpos p one_pos).symm
  have hn : f ≠ g := fun h ↦ by
    have := congrFun h ⟨-1, neg_ne_zero.2 one_ne_zero⟩
    norm_num [f, g] at this
  refine ⟨hf, hg, he.eq_of_nhds, he.mfderiv_eq, ?_, hn⟩
  intro h
  exact hn (hf.eq_of_mfderiv_eq hg he.eq_of_nhds he.mfderiv_eq)

open Counterexample.BranchingLine

/-- The pullback of the standard pairing by the common coordinate of the branching line. -/
local instance branchingMetric (x : X) : PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ) x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ ℝ)

/-- Dropping only `T2Space N` in `IsLocalIsometry.eq_of_mfderiv_eq` fails. Two sections of
the branching line agree on the negative half-line and separate at zero. -/
theorem branchingLine :
    let f : ℝ → X := X.left
    let g : ℝ → X := fun t ↦ q (.inr t)
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ) 2 ℝ (TangentSpace 𝓘(ℝ) : X → Type) ∧
    IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 f ∧ IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 g ∧
    f (-1) = g (-1) ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ) f (-1) = mfderiv 𝓘(ℝ) 𝓘(ℝ) g (-1) ∧
    ¬ T2Space X ∧ f ≠ g := by
  intro f g
  have hd (x : X) : mfderiv 𝓘(ℝ) 𝓘(ℝ) c x = ContinuousLinearMap.id ℝ ℝ := by
    rw [← coe_extChartAt x, mfderiv_extChartAt_self]
    rfl
  have hc : ∀ x, IsIsometricAt 𝓘(ℝ) 𝓘(ℝ) c x := by
    intro x u v
    rw [hd]
    rfl
  have hs {b : ℝ → X} (hb : Continuous b) (he : c ∘ b = id) :
      IsLocalIsometry 𝓘(ℝ) 𝓘(ℝ) 2 b := by
    have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 b := by
      intro t
      refine contMDiffAt_iff_target.2 ⟨hb.continuousAt, ?_⟩
      rw [coe_extChartAt, he]
      exact contMDiffAt_id
    refine (isLocalIsometry_iff_of_finrank_eq rfl).2 ⟨h, fun t ↦ ?_⟩
    exact (hc (b t)).of_comp (f := b) (by rw [he]; exact isIsometricAt_id _)
      ((contMDiff_c _).mdifferentiableAt (by simp)) ((h t).mdifferentiableAt two_ne_zero)
  have he : f =ᶠ[𝓝 (-1 : ℝ)] g :=
    (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).mono fun _ ht ↦ (q_inr_of_neg ht).symm
  refine ⟨⟨pullbackForm 𝓘(ℝ) 𝓘(ℝ) c, ?_, ?_⟩, hs continuous_left rfl,
    hs continuous_q_inr (funext fun t ↦ c_q (.inr t)), he.eq_of_nhds, he.mfderiv_eq,
    not_t2Space, ?_⟩
  · have : IsManifold 𝓘(ℝ) (2 + 1) X := by norm_num; infer_instance
    exact contMDiff_pullbackForm (contMDiff_c.of_le (by norm_num))
  · intro x u v
    rw [pullbackForm_apply]
    exact (hc x u v).symm
  · intro h
    have hz := congrFun h 0
    simp only [f, g, q_inr_of_nonneg le_rfl] at hz
    cases hz

end Counterexample.Isometry
