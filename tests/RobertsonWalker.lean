/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalker

/-! # Closed Robertson–Walker spacetimes, end to end

The Friedmann theorems of `PseudoRiemannian/WarpedProduct/Einstein.lean` quantify over any warped
product over a one-dimensional base. The library builds the closed Robertson–Walker spacetime
`-dt² + a(t)² g_{S³}` on `J × S³` (`PseudoRiemannian.RobertsonWalker.metric`); this file checks,
for an open time set `J ⊆ ℝ` and a `C²` scale factor `a > 0` on `J`, with the library's
`pseudoLeviCivitaConnection` on base, fibre and product, that the time axis has `⟪∂_t, ∂_t⟫ = -1`,
that `ȧ` and `ä` are the ordinary derivatives, and that Einstein's equation for a comoving perfect
fluid reads as the classical Friedmann equations `3 (a'² + 1) / a² - Λ = κ ρ` and
`-2 a'' / a - (a'² + 1) / a² + Λ = κ p`. Every hypothesis of the host theorem is discharged; the
sphere carries its global instance `PseudoRiemannian.sphere.metric`, the base and warped metrics
are `letI`s.
-/

public section

open NormedSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian TopologicalSpace Module
  PseudoRiemannian.RobertsonWalker
open scoped Manifold ContDiff Topology

namespace RobertsonWalkerTest

/-! ### The time axis -/

/-- `∂_t` is a unit timelike field of the time axis. -/
theorem inner_unitTime_eq (J : Opens ℝ) (b : J) :
    letI := (base J).toPseudoInnerProductSpace
    pseudoInner ℝ (unitTime J b) (unitTime J b) = -1 :=
  letI := (base J).toPseudoInnerProductSpace
  inner_unitTime_self (inner_base J) b

/-- `ȧ = da(∂_t)` is the ordinary derivative. -/
theorem mvfderiv_unitTime_eq (J : Opens ℝ) (a : ℝ → ℝ) (b : J) :
    mvfderiv 𝓘(ℝ, ℝ) (a ∘ Subtype.val) b (unitTime J b) = deriv a b :=
  mvfderiv_unitTime J a b

/-- `ä = H^a(∂_t, ∂_t)` is the ordinary second derivative, for the Levi-Civita connection of the
time axis. -/
theorem hessian_unitTime_eq (J : Opens ℝ) {a : ℝ → ℝ} (b : J) (hb : ContDiffAt ℝ 2 a b) :
    letI := (base J).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) J).hessian (trivial 𝓘(ℝ, ℝ) J ℝ) (a ∘ Subtype.val) b
        (unitTime J b) (unitTime J b) = deriv (deriv a) b := by
  let _ := (base J).toPseudoInnerProductSpace
  exact hessian_unitTime J (inner_base J)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) b hb

/-! ### Friedmann's equations -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 3 + 1)]

/-- **Friedmann's equations for the closed universe**: on the library's spacetime of a `C²` scale
factor, Einstein's equation `G + Λ g = κ T` for a perfect fluid comoving with `∂_t` holds iff
`3 (a'² + 1) / a² - Λ = κ ρ` and `-2 a'' / a - (a'² + 1) / a² + Λ = κ p` everywhere. -/
theorem satisfiesEinstein_perfectFluid_iff {J : Opens ℝ} {a : ℝ → ℝ}
    (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t) (ha0 : ∀ t ∈ J, 0 < a t) (Λ κ : ℝ)
    (ρ p : J × Metric.sphere (0 : V) 1 → ℝ) :
    letI := (base J).toPseudoInnerProductSpace
    letI := (metric J ha ha0 (V := V)).toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (1 + 1)
        (ℝ × EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) : J × Metric.sphere (0 : V) 1 → Type _) :=
      ⟨(metric J ha ha0).pseudoInner, (metric J ha ha0).contMDiff, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) 1
        (ℝ × EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) : J × Metric.sphere (0 : V) 1 → Type _) :=
      ⟨(metric J ha ha0).pseudoInner, (metric J ha ha0).contMDiff.of_le one_le_two,
        fun _ _ _ ↦ rfl⟩
    letI := contMDiffCovariantDerivative_pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
      (J × Metric.sphere (0 : V) 1) (n := 1)
    (pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
      (J × Metric.sphere (0 : V) 1)).SatisfiesEinstein
        Λ κ (perfectFluid ρ p (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := Metric.sphere (0 : V) 1) (unitTime J))) ↔
      ∀ x : J × Metric.sphere (0 : V) 1,
        3 * (deriv a x.1 ^ 2 + 1) / a x.1 ^ 2 - Λ = κ * ρ x ∧
          -2 * deriv (deriv a) x.1 / a x.1 - (deriv a x.1 ^ 2 + 1) / a x.1 ^ 2 + Λ = κ * p x :=
  RobertsonWalker.satisfiesEinstein_perfectFluid_iff ha ha0 le_rfl Λ κ ρ p

end RobertsonWalkerTest
