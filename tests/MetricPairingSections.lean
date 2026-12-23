/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HodgeStar

/-!
# The metric pairing of bundle-valued forms on sections

The energy identity `F ∧ ⋆F = ⟪F, F⟫ vol` for a two-form with values in a normed space, stated on
sections with no cast; the Yang–Mills energy density of a curvature with values in a bundle with a
fibre metric, a `C^n` function whose density needs no orientation of the manifold.
-/

open Bundle Module ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace MetricPairingSectionsTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The energy identity** `F ∧ ⋆F = ⟪F, F⟫ vol` for a two-form with values in `V` on an oriented
pseudo-Riemannian four-manifold, the values paired by `B`. -/
example (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin (finrank ℝ E)))
    (h4 : 2 + 2 = finrank ℝ E) (B : V →L[ℝ] V →L[ℝ] ℝ) (F : DifferentialForm (M := X) I V 2 n)
    (x : X) :
    letI : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
    (DifferentialForm.Valued.wedge (Pairing.const B) F ((g.hodgeStar o h4).clmApply F)
        x).domDomCongr (finCongr h4) =
      (PseudoRiemannian.volumeForm g o x).smulRight (g.metricPairing (Pairing.const B) F F x) :=
  PseudoRiemannian.wedge_hodgeStar_apply g (Pairing.const B) o h4 F F x

variable {𝒱 : X → Type*} [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, TopologicalSpace (𝒱 x)]
  [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)] [∀ x, IsTopologicalAddGroup (𝒱 x)]
  [∀ x, ContinuousSMul ℝ (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle ℝ V 𝒱]

/-- The **Yang–Mills energy density** `⟪F, F⟫` of a curvature `F`, a two-form with values in a
bundle `𝒱` with a fibre metric `h`, for a metric `g`: a `C^n` function on `X`. -/
noncomputable def yangMillsEnergyDensity (g : PseudoRiemannianMetric I n X)
    (h : ContMDiffPseudoRiemannianMetric I n V 𝒱) (F : DifferentialForm.Valued I V 𝒱 2 n) :
    Cₛ^n⟮I; ℝ, Trivial X ℝ⟯ :=
  g.metricPairing h.toPairing F F

/-- **The Yang–Mills energy is a density with no orientation**: against every orientation field
`o`, the density of `F ∧ ⋆F` is the energy density times the metric volume density. -/
example [Fact (finrank ℝ E = 4)] (g : PseudoRiemannianMetric I n X)
    (h : ContMDiffPseudoRiemannianMetric I n V 𝒱) (h4 : 2 + 2 = finrank ℝ E)
    (F : DifferentialForm.Valued I V 𝒱 2 n) (o : X → Orientation ℝ E (Fin 4)) :
    DifferentialForm.orientedDensity I o (fun x ↦ (wedge (h.toPairing x).toLinearMap₁₂
        (VectorBundle.continuous_toLinearMap₁₂ V V ℝ (h.toPairing x)) (F x)
          (PseudoRiemannian.twistedHodgeStar g h4 F x (o x))).domDomCongr
            (finCongr (by rw [← (Fact.out : finrank ℝ E = 4)]; omega))) =
      fun x ↦ (yangMillsEnergyDensity g h F x : ℝ) • Manifold.volumeDensity I g.pseudoInner x :=
  PseudoRiemannian.orientedDensity_wedge_twistedHodgeStar g h.toPairing h4 F F o

/-- **Conformal invariance of the Yang–Mills energy in dimension four**, for every nowhere-zero
`C^n` conformal factor. -/
example [Fact (finrank ℝ E = 4)] (g : PseudoRiemannianMetric I n X) {c : X → ℝ}
    (hc : ContMDiff I 𝓘(ℝ) n c) (hc0 : ∀ x, c x ≠ 0)
    (h : ContMDiffPseudoRiemannianMetric I n V 𝒱) (h4 : 2 + 2 = finrank ℝ E)
    (F : DifferentialForm.Valued I V 𝒱 2 n) (o : X → Orientation ℝ E (Fin 4)) :
    DifferentialForm.orientedDensity I o (fun x ↦ (wedge (h.toPairing x).toLinearMap₁₂
        (VectorBundle.continuous_toLinearMap₁₂ V V ℝ (h.toPairing x)) (F x)
          (PseudoRiemannian.twistedHodgeStar (g.rescale hc hc0) h4 F x (o x))).domDomCongr
            (finCongr (by rw [← (Fact.out : finrank ℝ E = 4)]; omega))) =
      fun x ↦ (yangMillsEnergyDensity g h F x : ℝ) • Manifold.volumeDensity I g.pseudoInner x := by
  rw [PseudoRiemannian.orientedDensity_wedge_twistedHodgeStar_rescale g hc hc0 h.toPairing h4
    (Or.inr even_two)]
  exact PseudoRiemannian.orientedDensity_wedge_twistedHodgeStar g h.toPairing h4 F F o

end MetricPairingSectionsTest
