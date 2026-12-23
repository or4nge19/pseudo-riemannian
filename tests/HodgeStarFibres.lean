/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Metric
import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Constructions

/-!
# The Hodge star on the fibres of vector bundles

The star elaborates on a tangent space `TangentSpace I x`, on a fibre of a pullback bundle and
with values in the fibre `𝒱 x` of any bundle, with no `@` and no `letI` beyond the metric, and it
takes `rw` and `simp` there. On normed spaces the same star takes the normed topology, the
operator norm and the normed calculus. Hausdorff is forced for the continuity of alternating maps
on finite-dimensional spaces: on the indiscrete real line the coordinate is not continuous.
-/

open Module Bundle ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace HodgeStarFibresTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {k l : ℕ}
  {𝒱 : X → Type*} [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)] [∀ x, TopologicalSpace (𝒱 x)]
  [∀ x, IsTopologicalAddGroup (𝒱 x)] [∀ x, ContinuousSMul ℝ (𝒱 x)]

/-- The star of a `C^n` metric on a tangent space, with values in the fibre of a bundle `𝒱`. -/
example [IsManifold I 1 X] {n : ℕ∞ω} (g : PseudoRiemannianMetric I n X) (x : X)
    (o : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (TangentSpace I x))))
    (hkl : l + k = finrank ℝ (TangentSpace I x)) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) →L[ℝ] TangentSpace I x [⋀^Fin l]→L[ℝ] 𝒱 x :=
  letI := g.toPseudoInnerProductSpace x
  hodgeStar o hkl

section Tangent

variable [∀ x : X, PseudoInnerProductSpace ℝ (TangentSpace I x)] (x : X)
  (o : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (TangentSpace I x))))

/-- `simp` reverses the orientation on a tangent space with values in `𝒱 x`. -/
example (hkl : l + k = finrank ℝ (TangentSpace I x)) (β : TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) :
    hodgeStar (-o) hkl β = -hodgeStar o hkl β := by
  simp

/-- `rw` computes `⋆1 = vol` on a tangent space with values in `𝒱 x`. -/
example (hkl : finrank ℝ (TangentSpace I x) + 0 = finrank ℝ (TangentSpace I x))
    (β : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝒱 x) (v : Fin _ → TangentSpace I x) :
    hodgeStar o hkl β v = volumeForm o v • β 0 := by
  rw [hodgeStar_fin_zero, smulRight_apply]

/-- `⋆⋆ = (-1)^(k l + s)` on a tangent space with values in `𝒱 x`. -/
example (hkl : l + k = finrank ℝ (TangentSpace I x)) (β : TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) :
    hodgeStar o (l := k) (by omega) (hodgeStar o hkl β) =
      (-1 : ℝ) ^ (k * l + index (TangentSpace I x)) • β :=
  hodgeStar_hodgeStar o hkl β

end Tangent

/-- The star on a fibre of a pullback bundle, the fibre of a time-dependent metric: the
pullback of `TX` along the projection `ℝ × X → X`, with values in `𝒱`. -/
example (b : ℝ × X)
    [PseudoInnerProductSpace ℝ (((Prod.snd : ℝ × X → X) *ᵖ (TangentSpace I : X → Type _)) b)]
    (o : Orientation ℝ (((Prod.snd : ℝ × X → X) *ᵖ (TangentSpace I : X → Type _)) b)
      (Fin (finrank ℝ (((Prod.snd : ℝ × X → X) *ᵖ (TangentSpace I : X → Type _)) b))))
    (hkl : l + k = finrank ℝ (((Prod.snd : ℝ × X → X) *ᵖ (TangentSpace I : X → Type _)) b))
    (β : ((Prod.snd : ℝ × X → X) *ᵖ (TangentSpace I : X → Type _)) b [⋀^Fin k]→L[ℝ] 𝒱 b.2) :
    hodgeStar (-o) hkl β = -hodgeStar o hkl β := by
  simp

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (o : Orientation ℝ V (Fin (finrank ℝ V))) (hkl : l + k = finrank ℝ V)

/-- The topology of uniform convergence on bounded sets is the norm topology, at the
transparency of instances. -/
example : (@UniformSpace.toTopologicalSpace _ PseudoMetricSpace.toUniformSpace :
      TopologicalSpace (V [⋀^Fin k]→L[ℝ] F)) =
    ContinuousAlternatingMap.instTopologicalSpace := by
  with_reducible_and_instances rfl

/-- On normed spaces the star is a normed continuous linear map: it has an operator norm and is
smooth. -/
example : ‖hodgeStar (F := F) o hkl‖ ≤ ‖hodgeStar (F := F) o hkl‖ ∧
    ContDiff ℝ ω (hodgeStar (F := F) o hkl) :=
  ⟨le_rfl, (hodgeStar (F := F) o hkl).contDiff⟩

/-- `rw` with a star lemma inside a normed statement, followed by a normed lemma. -/
example (c : ℝ) (β : V [⋀^Fin k]→L[ℝ] F) :
    ‖c • hodgeStar (-o) hkl β‖ = ‖c‖ * ‖hodgeStar o hkl β‖ := by
  rw [hodgeStar_neg_orientation, norm_smul, _root_.neg_apply, norm_neg]

end Normed

/-! ### Hausdorff is forced -/

/-- The real line with the indiscrete topology: a finite-dimensional topological vector space that
is not Hausdorff. -/
def IndiscreteLine : Type := ℝ

instance : AddCommGroup IndiscreteLine := inferInstanceAs (AddCommGroup ℝ)

instance : Module ℝ IndiscreteLine := inferInstanceAs (Module ℝ ℝ)

instance : FiniteDimensional ℝ IndiscreteLine := inferInstanceAs (FiniteDimensional ℝ ℝ)

instance : TopologicalSpace IndiscreteLine := ⊤

instance : IsTopologicalAddGroup IndiscreteLine where
  continuous_add := continuous_top
  continuous_neg := continuous_top

instance : ContinuousSMul ℝ IndiscreteLine := ⟨continuous_top⟩

/-- The coordinate of the indiscrete line. -/
def coord : IndiscreteLine →ₗ[ℝ] ℝ := LinearMap.id

/-- **Hausdorff is forced** in `AlternatingMap.continuous_of_finiteDimensional`, and so in
`Module.Basis.continuous_det`: on the indiscrete line the coordinate, an alternating map in one
variable, is not continuous. -/
theorem not_continuous_ofSubsingleton_coord :
    ¬ Continuous (AlternatingMap.ofSubsingleton ℝ IndiscreteLine ℝ (0 : Fin 1) coord) := by
  intro h
  have hc : Continuous coord := h.comp (continuous_pi fun _ ↦ continuous_id)
  rcases (TopologicalSpace.isOpen_top_iff _).1 ((isOpen_Ioi (a := (0 : ℝ))).preimage hc) with
    h0 | h1
  · have h1' : (1 : ℝ) ∈ coord ⁻¹' Set.Ioi 0 := Set.mem_preimage.2 (Set.mem_Ioi.2 one_pos)
    rw [h0] at h1'
    exact h1'
  · have h0' : (0 : ℝ) ∈ coord ⁻¹' Set.Ioi 0 := h1 ▸ Set.mem_univ _
    exact lt_irrefl _ (Set.mem_Ioi.1 (Set.mem_preimage.1 h0'))

end HodgeStarFibresTest
