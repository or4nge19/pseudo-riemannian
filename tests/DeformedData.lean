/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.FLRW.DeformedData

/-! # Deformed closed-FLRW data, non-vacuously

`PseudoRiemannian.FLRW.exists_deformedData_annulus` gives, for every annulus, seeds whose
deformed data are exact constraint data with strictly positive timelike dust for parameters near
`0`. This file checks that the family is not the FLRW data in disguise: for one seed there is a
parameter `(q, p)` with `q ≠ 0` at which all the conclusions hold and the metric differs from the
round metric somewhere. -/

public section

open Filter Set PseudoRiemannian PseudoRiemannian.FLRW
open scoped Manifold ContDiff Topology Real

namespace DeformedDataTest

/-- **A genuine deformation**: for every annulus `0 ≤ χ₀ < χ₁ ≤ π` of the closed FLRW slice
there are a smooth seed, a parameter `(q, p)` and a point `x` such that `γ(q) x ≠ γ̄ x` while the
deformed data are exact constraint data with `0 < ρ` and `|j|² < ρ²` everywhere. -/
theorem exists_deformed_ne_round {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀)
    (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) {Λ G H₀ ρ₀ : ℝ} (hG : G ≠ 0) (hρ₀ : 0 < ρ₀)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) :
    ∃ (ψ : Fin 1 → ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (qp : (Fin 1 → ℝ) × (Fin 1 → ℝ))
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (deformedMetric ha.ne' hψ qp.1).pseudoInner x ≠ (roundMetric ha.ne').pseudoInner x ∧
      letI := (deformedMetric ha.ne' hψ qp.1).toPseudoInnerProductSpace
      (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).SatisfiesConstraints
        (fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) +
            deformedShear ha.ne' hψ qp.1 qp.2 x)
        Λ (8 * π * G) (deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2)
        (deformedCurrent ha.ne' hψ G qp.1 qp.2) ∧
      ∀ y, 0 < deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2 y := by
  obtain ⟨ψ, hψ, hne, -, -, hev, -⟩ :=
    exists_deformedData_annulus ha h₀ h₀₁ h₁ hG hρ₀ hH₀ 1
  obtain ⟨x, hx⟩ := hne 0
  -- the line `t ↦ ((t), 0)` of parameters meets the eventual set at some `t ≠ 0`
  have hline : Tendsto (fun t : ℝ ↦ ((fun _ ↦ t : Fin 1 → ℝ), (0 : Fin 1 → ℝ))) (𝓝[≠] 0)
      (𝓝 0) := by
    refine (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds |>.trans ?_
    rfl
  obtain ⟨t, hqp, ht⟩ := ((hline.eventually hev).and eventually_mem_nhdsWithin).exists
  have ht : t ≠ 0 := ht
  refine ⟨ψ, hψ, ((fun _ ↦ t), 0), x, ?_, hqp.2.1, fun y ↦ (hqp.2.2 y).1⟩
  rw [hqp.1 x]
  intro h
  apply hx
  ext v w
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun h v) w
  change (roundMetric ha.ne').pseudoInner x v w + axialSum a ψ (fun _ ↦ t) x v w =
    (roundMetric ha.ne').pseudoInner x v w at h1
  rw [axialSum_apply, Fin.sum_univ_one] at h1
  have h2 : t * axialTT a (ψ 0) x v w = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left ht

end DeformedDataTest
