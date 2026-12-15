/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Flat Killing rigidity and potentials

## Main statements

* `Convex.apply_sub_of_fderiv_skew` integrates the equation along chords.
  `eventually_eq_affine_of_fderiv_skew` varies an endpoint, giving automatic
  differentiability of the derivative.
* `fderiv_fderiv_eq_zero_of_skew` differentiates the skew equation and cycles its
  three arguments. Only the differential of the symmetric part needs to vanish.
* `IsOpen.exists_affine_of_fderiv_skew` gives a single affine expression on each
  connected open domain. The pairing may identify the target with any subspace of
  the dual, including via a constant indefinite metric.
* `IsOpen.exists_locally_hasFDerivAt_of_symmetric` and
  `Convex.exists_contDiffOn_two_of_fderiv_symmetric` distinguish local primitives
  from a single primitive on an open convex domain.
-/

public section

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {X : E → F}
  {B : F →L[ℝ] E →L[ℝ] ℝ}

/-- The diagonal skew equation propagates from tangent vectors to chords.
Only first derivatives are used, with no regularity of the derivative. -/
theorem Convex.apply_sub_of_fderiv_skew (hc : Convex ℝ s)
    (hX : ∀ x ∈ s, DifferentiableAt ℝ X x)
    (hk : ∀ x ∈ s, ∀ v, B (fderiv ℝ X x v) v = 0)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : B (X y - X x) (y - x) = 0 := by
  let L := B.flip (y - x)
  let c := (AffineMap.lineMap x y : ℝ → E)
  have hc' : Set.MapsTo c (Icc 0 1 : Set ℝ) s := hc.mapsTo_lineMap hx hy
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (L ∘ X ∘ c) 0 (Icc 0 1) t := by
    have h := (L.hasFDerivAt.comp (c t)
      (hX _ (hc' ht)).hasFDerivAt).comp_hasDerivAt t
        (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
    have hz : L (fderiv ℝ X (c t) (y - x)) = 0 := hk _ (hc' ht) _
    rw [ContinuousLinearMap.comp_apply, hz] at h
    exact h.hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun _ ↦ 0)
    (C := 0) hd (fun _ _ ↦ (norm_zero : ‖(0 : ℝ)‖ = 0).le)
  rw [map_sub B, sub_apply]
  simpa [L, c] using norm_le_zero_iff.mp h

/-- A differentiable field with skew derivative equals its first-order Taylor
polynomial locally. Vary one end of the chord while keeping the other fixed. -/
theorem eventually_eq_affine_of_fderiv_skew (hB : Function.Injective B) {x : E}
    (hX : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hk : ∀ᶠ y in 𝓝 x, ∀ v w, B (fderiv ℝ X y v) w + B (fderiv ℝ X y w) v = 0) :
    X =ᶠ[𝓝 x] fun y ↦ X x + fderiv ℝ X x (y - x) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hX.and hk)
  have h₀ (y) (hy : y ∈ Metric.ball x r) (v) : B (fderiv ℝ X y v) v = 0 := by
    linarith [(h hy).2 v v]
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have he : (fun z ↦ B (X y - X z) (y - z)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    exact (convex_ball x r).apply_sub_of_fderiv_skew (fun a ha ↦ (h ha).1) h₀ hz hy
  have h₁ := (B.hasFDerivAt.comp x
    (hX.self_of_nhds.hasFDerivAt.const_sub (X y))).clm_apply
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq he
  apply hB
  ext v
  have hv := DFunLike.congr_fun (h₁.unique h₂) v
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    id_eq, add_apply, zero_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg] at hv
  rw [map_sub B, sub_apply] at hv
  rw [map_add, add_apply]
  linarith [hk.self_of_nhds v (y - x)]

/-- A differentiable field with skew derivative is twice differentiable. -/
theorem differentiableAt_fderiv_of_skew (hB : Function.Injective B) {x : E}
    (hX : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hk : ∀ᶠ y in 𝓝 x, ∀ v w, B (fderiv ℝ X y v) w + B (fderiv ℝ X y w) v = 0) :
    DifferentiableAt ℝ (fderiv ℝ X) x := by
  refine (differentiableAt_const (fderiv ℝ X x)).congr_of_eventuallyEq ?_
  have he := eventually_eq_affine_of_fderiv_skew hB hX hk
  filter_upwards [he.eventuallyEq_nhds] with z hz
  rw [hz.fderiv_eq]
  simpa using (((fderiv ℝ X x).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)).const_add (X x)).fderiv

/-- **Flat Killing rigidity at a point**. Symmetry of the first two arguments of
the lowered second derivative and antisymmetry of the last two imply vanishing. -/
theorem fderiv_fderiv_eq_zero_of_skew (hB : Function.Injective B) {x : E}
    (hX : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hd : DifferentiableAt ℝ (fderiv ℝ X) x)
    (hk : ∀ v w, HasFDerivAt (𝕜 := ℝ)
      (fun y ↦ B (fderiv ℝ X y v) w + B (fderiv ℝ X y w) v) 0 x) :
    fderiv ℝ (fderiv ℝ X) x = 0 := by
  let D := fderiv ℝ (fderiv ℝ X) x
  have hs : ∀ u v, D u v = D v u :=
    second_derivative_symmetric_of_eventually (hX.mono fun _ hy ↦ hy.hasFDerivAt)
      hd.hasFDerivAt
  have h (u v w : E) : B (D u v) w + B (D u w) v = 0 := by
    let L (a b : E) := (B.flip b).comp (ContinuousLinearMap.apply ℝ F a)
    have h₁ := ((L v w + L w v).hasFDerivAt.comp x hd.hasFDerivAt)
    exact DFunLike.congr_fun (h₁.unique (hk v w)) u
  ext u v
  apply hB
  ext w
  have h₁ := h u v w
  have h₂ := h v w u
  have h₃ := h w u v
  rw [hs v u] at h₂
  rw [hs w u, hs w v] at h₃
  simp only [zero_apply, map_zero]
  dsimp only [D] at h₁ h₂ h₃
  linarith

/-- **Affine rigidity** for a flat Killing field. The derivative is constant and
skew on a connected open domain, without convexity or any regularity beyond differentiability. -/
theorem IsOpen.exists_affine_of_fderiv_skew (hs : IsOpen s) (hc : IsPreconnected s)
    (hB : Function.Injective B) (hX : DifferentiableOn ℝ X s)
    (hk : ∀ x ∈ s, ∀ v w, B (fderiv ℝ X x v) w + B (fderiv ℝ X x w) v = 0) :
    ∃ (A : E →L[ℝ] F) (b : F), (∀ v w, B (A v) w + B (A w) v = 0) ∧
      ∀ x ∈ s, fderiv ℝ X x = A ∧ X x = A x + b := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, 0, by simp⟩
  have hd : DifferentiableOn ℝ (fderiv ℝ X) s := by
    intro x hx
    have hs' : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
    exact (differentiableAt_fderiv_of_skew hB
      (hs'.mono fun y hy ↦ hX.differentiableAt (hs.mem_nhds hy))
      (hs'.mono fun y hy ↦ hk y hy)).differentiableWithinAt
  have hz : EqOn (fderiv ℝ (fderiv ℝ X)) 0 s := by
    intro x hx
    refine fderiv_fderiv_eq_zero_of_skew hB ?_ (hd.differentiableAt (hs.mem_nhds hx)) ?_
    · filter_upwards [hs.mem_nhds hx] with y hy using hX.differentiableAt (hs.mem_nhds hy)
    · intro v w
      refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hs.mem_nhds hx] with y hy using hk y hy v w
  let A := fderiv ℝ X p
  have hA (x) (hx : x ∈ s) : fderiv ℝ X x = A :=
    hs.is_const_of_fderiv_eq_zero hc hd hz hx hp
  obtain ⟨b, hb⟩ := hs.exists_eq_add_of_fderiv_eq hc hX A.differentiable.differentiableOn
    (fun x hx ↦ (hA x hx).trans A.fderiv.symm)
  exact ⟨A, b, hk p hp, fun x hx ↦ ⟨hA x hx, hb hx⟩⟩

variable {ω : E → E →L[ℝ] F} [CompleteSpace F]

/-- A differentiable closed one-form on an open set has a primitive near each point. -/
theorem IsOpen.exists_locally_hasFDerivAt_of_symmetric (hs : IsOpen s)
    (hω : DifferentiableOn ℝ ω s)
    (hd : ∀ a ∈ s, ∀ u v, fderiv ℝ ω a u v = fderiv ℝ ω a v u) (x : E) (hx : x ∈ s) :
    ∃ f : E → F, ∀ᶠ y in 𝓝 x, HasFDerivAt f (ω y) y := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  obtain ⟨f, hf⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hω.mono h) (fun a ha ↦ hd a (h ha))
  exact ⟨f, Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hf⟩

/-- A closed C¹ one-form on an open convex set has a global C² potential there. -/
theorem Convex.exists_contDiffOn_two_of_fderiv_symmetric (hc : Convex ℝ s) (hs : IsOpen s)
    (hω : ContDiffOn ℝ 1 ω s)
    (hd : ∀ a ∈ s, ∀ u v, fderiv ℝ ω a u v = fderiv ℝ ω a v u) :
    ∃ f : E → F, ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, HasFDerivAt f (ω x) x := by
  obtain ⟨f, hf⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hs
    (hω.differentiableOn one_ne_zero) hd
  refine ⟨f, ?_, hf⟩
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp,
    hω.congr fun x hx ↦ (hf x hx).fderiv⟩
