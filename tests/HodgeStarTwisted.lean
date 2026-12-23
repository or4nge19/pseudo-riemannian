/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Conformal.Metric
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HodgeStar

/-!
# The twisted star, Maxwell's second equation and conformal invariance

Maxwell's second equation `d̃(⋆F) = J` needs no orientation: the excitation `⋆F` of a one-form
field is a twisted form, and the current `J` a twisted top form whose total integral vanishes
for a compactly supported field. The star of a metric is conformally invariant in the middle
degree; for `c < 0` and `k` odd it changes sign, so the hypothesis `0 < c ∨ Even k` is forced.
-/

open Bundle Module ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace HodgeStarTwistedTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {n : ℕ∞ω} {k : ℕ}

/-- **Maxwell's second equation** `d̃(⋆F) = J` for a one-form field `F` and a twisted top form
`J`, on a manifold with no orientation. -/
def IsMaxwellSecond [Fact (finrank ℝ E = k + 1)] (g : PseudoRiemannianMetric I n X)
    (F : Π x : X, TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x)
    (J : Π x : X, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ]
      Trivial X ℝ x) : Prop :=
  DifferentialForm.twistedExtDeriv I
    (PseudoRiemannian.twistedHodgeStar g (Fact.out : finrank ℝ E = k + 1).symm F) = J

/-- **The total charge vanishes** for a compactly supported `C¹` field on a manifold without
boundary: Gauss's law. -/
theorem densityIntegral_eq_zero_of_isMaxwellSecond [MeasurableSpace E] [BorelSpace E]
    [IsManifold I 2 X] [T2Space X] [BoundarylessManifold I X] [Fact (finrank ℝ E = k + 1)]
    (hn : 1 ≤ n) {g : PseudoRiemannianMetric I n X}
    {F : Π x : X, TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x}
    {J : Π x : X, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ]
      Trivial X ℝ x} (h : IsMaxwellSecond g F J) {K : Set X} (hK : IsCompact K)
    (hFK : ∀ x ∉ K, F x = 0)
    (hF : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (F y)) x)
    (o : X → Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦ J x (o x)) = 0 := by
  rw [← h]
  exact PseudoRiemannian.densityIntegral_twistedExtDeriv_hodgeStar hn g F hK hFK hF o

/-- The conformal change `f • g` of a metric of a four-manifold leaves the star of two-forms
unchanged, as a section. -/
example (g : PseudoRiemannianMetric I n X) {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f)
    (hf0 : ∀ x, 0 < f x) (o : VectorBundleOrientation E (TangentSpace I : X → Type _)
      (Fin (finrank ℝ E))) (h4 : 2 + 2 = finrank ℝ E) :
    (g.rescale hf fun x ↦ (hf0 x).ne').hodgeStar (V := ℝ) (𝒱 := Trivial X ℝ) o h4 =
      g.hodgeStar o h4 :=
  g.hodgeStar_rescale hf _ o h4 (Or.inl hf0)

/-- **The hypothesis `0 < c ∨ Even k` is forced**: for `c = -1` and `k` odd the star of `k`-forms
in dimension `2 k` changes sign, on every nonzero form. -/
theorem hodgeStar_rescale_neg_one_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]
    [PseudoInnerProductSpace ℝ V] (o : Orientation ℝ V (Fin (finrank ℝ V))) {k : ℕ}
    (hkk : k + k = finrank ℝ V) (hk : Odd k) {β : V [⋀^Fin k]→L[ℝ] ℝ} (hβ : β ≠ 0) :
    (letI : NeZero (-1 : ℝ) := ⟨by norm_num⟩; letI := rescale (V := V) (-1 : ℝ);
      (hodgeStar o hkk : (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ)) ≠ hodgeStar o hkk := by
  let _ : NeZero (-1 : ℝ) := ⟨by norm_num⟩
  intro h
  have hc : √|(-1 : ℝ)| ^ finrank ℝ V * ((-1 : ℝ) ^ k)⁻¹ = -1 := by
    rw [abs_neg, abs_one, Real.sqrt_one, one_pow, one_mul, hk.neg_one_pow, inv_neg, inv_one]
  have hβ' := DFunLike.congr_fun h β
  rw [hodgeStar_rescale, _root_.smul_apply, hc, neg_one_smul] at hβ'
  have h2 : (2 : ℝ) • hodgeStar o hkk β = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hβ']
    exact neg_add_cancel _
  have h0 : hodgeStar o hkk β = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h3 := hodgeStar_hodgeStar o hkk β
  rw [h0, _root_.map_zero] at h3
  exact hβ ((smul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ (by norm_num)))

end HodgeStarTwistedTest
