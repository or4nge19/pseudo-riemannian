/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.Measure.Density
import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.DiscreteProd

/-!
# The measure of a density: falsifiers

* `withDensity` forgets a function that is not measurable: on a two-point space with the trivial
  σ-algebra, the indicators of the two points have density measure `0`, and their sum has mass
  one. This is why `Manifold.ChartMeasurable` is part of integrability.
* On a disjoint union `D × E₀` of copies of the model, indexed by a discrete `D`, the measure of a
  density is the sum of its sheet measures, and it is not finite when uncountably many sheets carry
  mass: the supremum of chart measures sees every sheet, with no countable atlas.
-/

open MeasureTheory Set
open scoped ENNReal Manifold

section LowerIntegral

/-- On the trivial σ-algebra of `Bool`, a function vanishing at one point has density measure `0`
against every measure: its lower integral is `0`. -/
theorem withDensity_eq_zero_of_apply_eq_zero {f : Bool → ℝ≥0∞} {c : Bool} (hc : f c = 0)
    (μ : @Measure Bool ⊥) : @Measure.withDensity Bool ⊥ μ f = 0 := by
  let : MeasurableSpace Bool := ⊥
  have hφ : ∀ φ : SimpleFunc Bool NNReal, (∀ x, (φ x : ℝ≥0∞) ≤ f x) → φ = 0 := fun φ hφ ↦ by
    have hcφ : φ c = 0 := by
      have := hφ c
      rw [hc, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at this
      exact this
    have hfib := φ.measurableSet_fiber (φ c)
    rcases MeasurableSpace.measurableSet_bot_iff.1 hfib with h | h
    · exact ((eq_empty_iff_forall_notMem.1 h) c rfl).elim
    · refine SimpleFunc.ext fun x ↦ ?_
      have hx : x ∈ φ ⁻¹' {φ c} := h ▸ mem_univ x
      rw [FunLike.coe_zero, Pi.zero_apply, ← hcφ]
      exact hx
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, lintegral_eq_nnreal]
  refine (le_antisymm (iSup₂_le fun φ h ↦ ?_) zero_le).trans (by simp)
  have h0 : SimpleFunc.map ENNReal.ofNNReal (0 : SimpleFunc Bool NNReal) = 0 :=
    SimpleFunc.ext fun _ ↦ by simp
  rw [hφ φ h, h0, SimpleFunc.zero_lintegral]

/-- **Two densities of measure zero whose sum has mass one**: without measurability, the measure
of a density is not additive. -/
theorem withDensity_indicator_add :
    @Measure.withDensity Bool ⊥ (@Measure.dirac Bool ⊥ true) (({true} : Set Bool).indicator 1) = 0 ∧
      @Measure.withDensity Bool ⊥ (@Measure.dirac Bool ⊥ true)
        (({false} : Set Bool).indicator 1) = 0 ∧
      @Measure.withDensity Bool ⊥ (@Measure.dirac Bool ⊥ true)
        (({true} : Set Bool).indicator 1 + ({false} : Set Bool).indicator 1) =
          @Measure.dirac Bool ⊥ true := by
  let : MeasurableSpace Bool := ⊥
  refine ⟨withDensity_eq_zero_of_apply_eq_zero (c := false) (by simp) _,
    withDensity_eq_zero_of_apply_eq_zero (c := true) (by simp) _, ?_⟩
  have h1 : ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞) +
      ({false} : Set Bool).indicator 1 = 1 := by
    funext x
    cases x <;> simp
  rw [h1, withDensity_one]

end LowerIntegral

section Sheets

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {D : Type*} [TopologicalSpace D] [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D]
  [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 1 D]
  {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace D]
  [BorelSpace D] [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 1 D] in
/-- The chart of `D × E₀` at `(j, z)` is defined on the sheet of `j`. -/
theorem extChartAt_discrete_prod_source' (j : D) (z : E₀) :
    (extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ((j, z) : D × E₀)).source = {q | q.1 = j} := by
  rw [extChartAt_source, chartAt_discrete_prod_eq (F₀ := Fin 0 → ℝ),
    ← extChartAt_source (I := 𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)),
    extChartAt_discrete_prod_source (𝕜 := ℝ) (F₀ := Fin 0 → ℝ)]

/-- **On sheets the measure of a density is the sum of the sheet measures**, for any discrete `D`,
countable or not. -/
theorem densityMeasure_discrete_prod
    (ρ : Π x : D × E₀, Module.AbsDensity ℝ (TangentSpace (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) x) W ι)
    (b : Module.Basis ι ℝ ((Fin 0 → ℝ) × E₀)) :
    Manifold.densityMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ =
      Measure.sum fun j : D ↦
        Manifold.chartMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ ((j, 0) : D × E₀) b := by
  have hS : ∀ j : D, MeasurableSet {q : D × E₀ | q.1 = j} := fun j ↦
    (measurableSet_singleton j).preimage measurable_fst
  have hres : ∀ j : D, Manifold.chartMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ
      ((j, 0) : D × E₀) b =
        (Manifold.densityMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ).restrict
          {q : D × E₀ | q.1 = j} := fun j ↦ by
    rw [← extChartAt_discrete_prod_source' j (0 : E₀), Manifold.restrict_densityMeasure]
  refine le_antisymm (Manifold.densityMeasure_le_iff.2 fun x b' ↦ ?_)
    (Measure.le_iff.2 fun A hA ↦ ?_)
  · rw [← Manifold.restrict_densityMeasure x b', extChartAt_discrete_prod_source' x.1 x.2,
      ← hres]
    exact Measure.le_sum (fun j : D ↦
      Manifold.chartMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ ((j, 0) : D × E₀) b) x.1
  · rw [Measure.sum_apply _ hA]
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
    simp only [hres, Measure.restrict_apply hA]
    rw [← measure_biUnion_finset (f := fun j : D ↦ A ∩ {q : D × E₀ | q.1 = j})
      (fun i _ j _ hij ↦ disjoint_left.2 fun q hi hj ↦
      hij (hi.2.symm.trans hj.2)) fun j _ ↦ hA.inter (hS j)]
    exact measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)

/-- **A density carrying mass on uncountably many sheets has an infinite measure**, so it is not
integrable. -/
theorem not_isFiniteMeasure_densityMeasure_discrete_prod
    (ρ : Π x : D × E₀, Module.AbsDensity ℝ (TangentSpace (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) x) W ι)
    (b : Module.Basis ι ℝ ((Fin 0 → ℝ) × E₀))
    (h : ¬{j : D | Manifold.chartMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ ((j, 0) : D × E₀) b
      univ ≠ 0}.Countable) :
    ¬IsFiniteMeasure (Manifold.densityMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ) := fun hf ↦ by
  have hne := measure_ne_top (Manifold.densityMeasure (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ) univ
  rw [densityMeasure_discrete_prod ρ b, Measure.sum_apply _ MeasurableSet.univ] at hne
  exact h (Summable.countable_support_ennreal hne)

end Sheets
