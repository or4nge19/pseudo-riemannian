/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalLength
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.JT.DeSitter
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Normal-neighbourhood proper time

The comparison applies to the intrinsic de Sitter surface, for its spacetime metric `-g` (its
metric `g` has index one), with the native Levi-Civita connection. In Minkowski signature
`(+, -)` a bent polynomial curve starts timelike and ends with null velocity. A small copy fits
inside the constructed normal neighbourhood and satisfies the radial comparison.
-/

open Set Metric CovariantDerivative PseudoRiemannian NormedSpace
open scoped Manifold ContDiff

public noncomputable section

namespace NormalLengthTest

open PseudoRiemannian.JT in
/-- Every timelike competitor in a normal neighbourhood of a de Sitter point is bounded
by the radial exponential curve, for the spacetime metric `-g`. No extrinsic isometry is supplied
to the theorem. -/
example (p : dS₂) :
    letI := negMetric (𝓡 2) dS₂
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
        (EuclideanSpace ℝ (Fin 2)) dS₂ 2,
      Φ.source = ball 0 r ∧
      (Φ : EuclideanSpace ℝ (Fin 2) → dS₂) =
        (fun w ↦ (pseudoLeviCivitaConnection (𝓡 2) dS₂).exp ⟨p, w⟩) ∧
      ∀ (T : Π x : dS₂, TangentSpace (𝓡 2) x) (γ : ℝ → dS₂) (a b : ℝ),
        a < b → ContMDiff 𝓘(ℝ) (𝓡 2) 1 γ →
        (∀ s ∈ Icc a b, PseudoInnerProductSpace.IsFutureTimelike (T (γ s)) (velocity (𝓡 2) γ s).2) →
        γ a = p →
        MapsTo γ (Icc a b) Φ.target →
        PseudoInnerProductSpace.IsTimelike
          (show TangentSpace (𝓡 2) p from Φ.symm (γ b)) ∧
        lorentzianLength (𝓡 2) γ a b ≤
          lorentzianLength (𝓡 2) (fun t : ℝ ↦ Φ (t • Φ.symm (γ b))) 0 1 := by
  let _ := negMetric (𝓡 2) dS₂
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := dS₂) (𝓡 2)
  obtain ⟨r, hr, Φ, hΦs, hΦ, -, hcomp⟩ :=
    hcov.exists_partialDiffeomorph_exp_length_le_of_isTimelike (n := 2) (by norm_num) p
      (PseudoRiemannian.coindex_eq_one p)
  refine ⟨r, hr, Φ, hΦs, hΦ, fun T γ a b hab hγ h hγa hγU ↦ ?_⟩
  have hc := hcomp γ a b hab hγ hγa hγU (h a (left_mem_Icc.mpr hab.le)).1
    (fun s hs ↦ (h s (Ioo_subset_Icc_self hs)).isFutureCausal.1)
  exact ⟨hc.1 b (right_mem_Ioc.mpr hab), hc.2⟩

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

theorem inner_model (x : P) (u v : TangentSpace I x) :
    pseudoInner ℝ u v = (fromTangentSpace (𝕜 := ℝ) x u).1 *
      (fromTangentSpace (𝕜 := ℝ) x v).1 -
      (fromTangentSpace (𝕜 := ℝ) x u).2 * (fromTangentSpace (𝕜 := ℝ) x v).2 := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    (fromTangentSpace (𝕜 := ℝ) x u) (fromTangentSpace (𝕜 := ℝ) x v) = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

/-- The null endpoint tangent is allowed, and the competitor actually fits in the chart. -/
example (n : ℕ∞) (hn : 1 ≤ n) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph I I P P n,
      Φ.source = ball 0 r ∧
      (Φ : P → P) = (fun w ↦ (pseudoLeviCivitaConnection I P).exp ⟨(0 : P), w⟩) ∧
      ∃ c > (0 : ℝ),
        let γ : ℝ → P := fun s ↦ c • (s, s ^ 2 / 2)
        MapsTo γ (Icc 0 1) Φ.target ∧
        pseudoInner ℝ (velocity I γ 1).2 (velocity I γ 1).2 = 0 ∧
        lorentzianLength I γ 0 1 ≤
          lorentzianLength I (fun t : ℝ ↦ Φ (t • Φ.symm (γ 1))) 0 1 := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := n)
  have hp : PseudoInnerProductSpace.coindex (TangentSpace I (0 : P)) = 1 := by
    change PseudoInnerProductSpace.coindex P = 1
    rw [PseudoInnerProductSpace.coindex_prodDiff]
    simp
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := P) I
  obtain ⟨r, hr, Φ, hΦs, hΦ, -, hcomp⟩ :=
    hcov.exists_partialDiffeomorph_exp_length_le_of_isTimelike hn 0 hp
  have hΦ0 : Φ 0 = (0 : P) := (congrFun hΦ 0).trans ((pseudoLeviCivitaConnection I P).exp_zero 0)
  have h0 : (0 : P) ∈ Φ.source := by rw [hΦs]; exact mem_ball_self hr
  have htarget : (0 : P) ∈ Φ.target := hΦ0 ▸ Φ.map_source h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Φ.open_target 0 htarget
  let c := ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let γ : ℝ → P := fun s ↦ c • (s, s ^ 2 / 2)
  have hγ : ContMDiff 𝓘(ℝ) I 1 γ := (by fun_prop : ContDiff ℝ 1 γ).contMDiff
  have hd (s : ℝ) : HasDerivAt γ (c • (1, s)) s := by
    have h₁ : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
      convert ((hasDerivAt_id s).pow 2).div_const 2 using 1 <;>
        first | rfl | (dsimp; ring)
    exact (HasDerivAt.prodMk (hasDerivAt_id s) h₁).const_smul c
  have hnorm (s : ℝ) : pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 =
      c ^ 2 * (1 - s ^ 2) := by
    rw [velocity_model_space, (hd s).deriv, inner_model]
    simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_eq_mul]
    ring
  have hγU : MapsTo γ (Icc 0 1) Φ.target := by
    intro s hs
    apply hball
    rw [mem_ball_zero_iff]
    change ‖c • ((s, s ^ 2 / 2) : P)‖ < ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hunit : ‖((s, s ^ 2 / 2) : P)‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1,
        abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)]
      exact ⟨hs.2, by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]⟩
    exact (mul_le_mul_of_nonneg_left hunit hc.le).trans_lt (by dsimp [c]; linarith)
  have htime : PseudoInnerProductSpace.IsTimelike (velocity I γ 0).2 := by
    rw [PseudoInnerProductSpace.IsTimelike, hnorm]
    nlinarith [sq_pos_of_pos hc]
  have hcausal (s : ℝ) (hs : s ∈ Ioc 0 1) :
      PseudoInnerProductSpace.IsCausal (velocity I γ s).2 := by
    refine ⟨?_, ?_⟩
    · rw [hnorm]
      exact mul_nonneg (sq_nonneg c) (by nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)])
    · intro hv
      rw [velocity_model_space, (hd s).deriv] at hv
      have he := congrArg (fun v : TangentSpace I (γ s) ↦
        (fromTangentSpace (𝕜 := ℝ) (γ s) v).1) hv
      exact hc.ne' (by simpa using he)
  refine ⟨r, hr, Φ, hΦs, hΦ, c, hc, hγU, ?_, ?_⟩
  · rw [hnorm]; ring
  · exact (hcomp γ 0 1 zero_lt_one hγ (by simp [γ]) hγU htime
      (fun s hs ↦ hcausal s ⟨hs.1, hs.2.le⟩)).2

end NormalLengthTest
