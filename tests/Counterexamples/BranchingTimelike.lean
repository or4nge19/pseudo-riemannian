/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.BranchingLine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimelikeField

/-!
# No continuous timelike selection on a branching three-manifold

On the product of the branching line with the plane, require positive time velocity
everywhere. Require positive spatial velocity on the left branch, negative on the right,
and impose no sign on the common stem. The total cone is open, but continuous real
functions agree at the two origins.

## Main statements

* `no_section` isolates Hausdorffness in timelike field selection.
-/

@[expose] public noncomputable section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold ContDiff Topology

namespace Counterexample.Timelike

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (U W : Set M)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ))
local notation "P" => M × (ℝ × ℝ)

/-- The last velocity is positive off `U` and negative off `W`. -/
def sectors (p : M) : ConvexCone ℝ (E × ℝ × ℝ) where
  carrier := {u | 0 < u.2.1 ∧ (p ∈ U ∨ 0 < u.2.2) ∧ (p ∈ W ∨ u.2.2 < 0)}
  smul_mem' a ha u hu :=
    ⟨mul_pos ha hu.1, hu.2.1.imp_right (mul_pos ha),
      hu.2.2.imp_right (mul_neg_of_pos_of_neg ha)⟩
  add_mem' u hu v hv := by
    refine ⟨add_pos hu.1 hv.1, or_iff_not_imp_left.mpr fun h ↦ ?_,
      or_iff_not_imp_left.mpr fun h ↦ ?_⟩
    · exact add_pos (hu.2.1.resolve_left h) (hv.2.1.resolve_left h)
    · exact add_neg (hu.2.2.resolve_left h) (hv.2.2.resolve_left h)

/-- The cone field determined by a two-set cover. -/
def cones : ConeStructure I P where
  cone p := sectors U W p.1
  blunt _ h := lt_irrefl (0 : ℝ) h.1

/-- Both components of velocity in the plane factor are continuous. -/
theorem continuous_velocity :
    Continuous (fun z : TangentBundle I P ↦ (id (α := E × ℝ × ℝ) z.2).2) := by
  have hc : ContMDiff I 𝓘(ℝ, ℝ × ℝ) 1 (@Prod.snd M (ℝ × ℝ)) := contMDiff_snd
  have h : Continuous (fun z : TangentBundle I P ↦
      mvfderiv I Prod.snd z.1 z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous).comp
      (hc.continuous_tangentMap le_rfl)
  exact h.congr fun z ↦ by rw [mvfderiv, mfderiv_snd]; rfl

/-- Openness of the two sets implies openness of the total cone. -/
theorem isOpen_cones (hu : IsOpen U) (hw : IsOpen W) :
    IsOpen (cones (E := E) U W).totalSet := by
  have hp : Continuous (fun z : TangentBundle I P ↦ z.1.1) :=
    continuous_fst.comp (FiberBundle.continuous_proj (E × ℝ × ℝ) (TangentSpace I))
  have hz : Continuous (fun _ : TangentBundle I P ↦ (0 : ℝ)) := continuous_const
  have hv := continuous_velocity (E := E) (M := M)
  exact (isOpen_lt hz hv.fst).inter
    (((hu.preimage hp).union (isOpen_lt hz hv.snd)).inter
      ((hw.preimage hp).union (isOpen_lt hv.snd hz)))

/-- Each open sector contains a vector whenever the two sets cover. -/
theorem sectors_nonempty (hu : IsOpen U) (hw : IsOpen W) (hc : ∀ x, x ∈ U ∨ x ∈ W)
    (p : P) : ((cones (E := E) U W).timelike.cone p : Set (TangentSpace I p)).Nonempty := by
  rcases hc p.1 with h | h
  · let u : TangentSpace I p := ((0, 1, -1) : E × ℝ × ℝ)
    refine ⟨u, ?_⟩
    suffices (⟨p, u⟩ : TangentBundle I P) ∈ interior (cones (E := E) U W).totalSet from this
    rw [(isOpen_cones (E := E) U W hu hw).interior_eq]
    exact ⟨one_pos, Or.inl h, Or.inr neg_one_lt_zero⟩
  · let u : TangentSpace I p := ((0, 1, 1) : E × ℝ × ℝ)
    refine ⟨u, ?_⟩
    suffices (⟨p, u⟩ : TangentBundle I P) ∈ interior (cones (E := E) U W).totalSet from this
    rw [(isOpen_cones (E := E) U W hu hw).interior_eq]
    exact ⟨one_pos, Or.inr one_pos, Or.inl h⟩

/-- A timelike section gives a continuous real function separating the two complements. -/
theorem separates {n : ℕ∞} (V : Cₛ^n⟮I; E × ℝ × ℝ, (TangentSpace I : P → Type _)⟯)
    (hV : ∀ p, V p ∈ (cones (E := E) U W).timelike.cone p) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ x ∉ U, 0 < f x) ∧ ∀ x ∉ W, f x < 0 := by
  let f (x : M) : ℝ := (id (α := E × ℝ × ℝ) (V (x, 0))).2.2
  have hf : Continuous f :=
    ((continuous_velocity (M := M) (E := E)).snd.comp V.contMDiff.continuous).comp
      (continuous_id.prodMk continuous_const)
  have h (x : M) : V (x, 0) ∈ (cones (E := E) U W).cone (x, 0) :=
    interior_subset (s := (cones (E := E) U W).totalSet) (hV (x, 0))
  exact ⟨f, hf, fun x hx ↦ (h x).2.1.resolve_left hx, fun x hx ↦ (h x).2.2.resolve_left hx⟩

end Counterexample.Timelike

namespace Counterexample.BranchingLine

open Counterexample.Timelike

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ))
local notation "P" => X × (ℝ × ℝ)
local notation "C" => (cones (E := ℝ) S₂ (range X.left))

/-- The branching line is a continuous image of two real lines. -/
theorem sigmaCompact : SigmaCompactSpace X := by
  have hs : Function.Surjective q := by
    rintro (t | ⟨t, ht⟩)
    · exact ⟨.inl t, rfl⟩
    · exact ⟨.inr t, q_inr_of_nonneg ht⟩
  exact ⟨hs.range_eq ▸ isSigmaCompact_range continuous_q⟩

/-- A continuous real function agrees at the two origins, by its common left limit. -/
theorem same_value {f : X → ℝ} (hf : Continuous f) :
    f (.left 0) = f (.right ⟨0, le_rfl⟩) := by
  have hl := ((hf.comp continuous_left).tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := Iio (0 : ℝ)))
  have hr := ((hf.comp continuous_q_inr).tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := Iio (0 : ℝ)))
  have he : f ∘ (fun t ↦ q (.inr t)) =ᶠ[𝓝[<] (0 : ℝ)] f ∘ X.left :=
    eventually_mem_nhdsWithin.mono fun _ ht ↦ congrArg f (q_inr_of_neg ht)
  simpa [Function.comp_def, q_inr_of_nonneg] using tendsto_nhds_unique hl (hr.congr' he)

/-- Hausdorffness in `exists_contMDiffSection_mem_timelike` is necessary, already for
continuous sections on a smooth σ-compact three-manifold. -/
theorem no_section (n : ℕ∞) :
    SigmaCompactSpace P ∧ ¬ T2Space P ∧
    (∀ p : P, ((C).timelike.cone p : Set (TangentSpace I p)).Nonempty) ∧
    ¬ ∃ V : Cₛ^n⟮I; ℝ × ℝ × ℝ, (TangentSpace I : P → Type _)⟯,
      ∀ p, V p ∈ (C).timelike.cone p := by
  have : SigmaCompactSpace X := sigmaCompact
  have hn : ¬ T2Space P := by
    intro ht
    exact not_t2Space (isEmbedding_prodMkLeft (0 : ℝ × ℝ)).t2Space
  have hc : ∀ x : X, x ∈ S₂ ∨ x ∈ range X.left := by
    rintro (t | t)
    · exact Or.inr (mem_range_self t)
    · exact Or.inl (Or.inr (mem_range_self t))
  refine ⟨inferInstance, hn,
    sectors_nonempty (E := ℝ) _ _ isOpen_S₂ isOpen_range_left hc, ?_⟩
  rintro ⟨V, hV⟩
  obtain ⟨f, hf, hl, hr⟩ := separates _ _ V hV
  have h₁ : 0 < f (.left 0) := by
    apply hl
    rintro (⟨t, ht, h⟩ | ⟨t, h⟩)
    · cases h
      exact lt_irrefl _ ht
    · cases h
  have h₂ : f (.right ⟨0, le_rfl⟩) < 0 := by
    apply hr
    rintro ⟨t, h⟩
    cases h
  exact h₁.not_ge ((same_value hf).trans_lt h₂).le

end Counterexample.BranchingLine
