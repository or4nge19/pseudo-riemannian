/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackWithin.Curvature
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricPullbackWithin
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.TrivialTangent
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Curves and maps at ends and corners

* At the end `0` of `[0, ∞)`, the velocity within of `t ↦ |t|` is `1`, while its velocity is `0`:
  the one-sided velocity sees what the two-sided one cannot.
* At the corner `(0, 0)` of the closed unit square, O'Neill 4.44 (1) and (2) hold for every map
  into the plane, and every vector field along it, `C²` within the square, with the flat
  connection.
* At the end `0` of `[0, 1]`, the Leibniz rule, the chain rule and metric compatibility along a
  curve apply: their hypothesis of unique differentiability holds there.
-/

public noncomputable section

open Set Bundle CovariantDerivative NormedSpace
open scoped Manifold ContDiff

namespace PullbackWithinRegression

/-- The one-sided velocity of `|t|` at the end of `[0, ∞)` is `1`. -/
theorem velocityWithin_abs : (velocityWithin 𝓘(ℝ) (fun t : ℝ ↦ |t|) (Ici 0) 0).2 =
    (fromTangentSpace (𝕜 := ℝ) |(0 : ℝ)|).symm 1 := by
  have h : derivWithin (fun t : ℝ ↦ |t|) (Ici 0) 0 = 1 := by
    rw [derivWithin_congr (f := fun t ↦ t) (fun t ht ↦ abs_of_nonneg ht) abs_zero]
    exact (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).derivWithin
      (uniqueDiffOn_Ici 0 0 (mem_Ici.2 le_rfl))
  rw [velocityWithin_model_space, h]

/-- The velocity of `|t|` at `0` is `0`: it is not differentiable there. -/
theorem velocity_abs : (velocity 𝓘(ℝ) (fun t : ℝ ↦ |t|) 0).2 = 0 := by
  rw [velocity_model_space]
  exact deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero

/-- At the end of `[0, ∞)` the velocity within and the velocity of `|t|` differ. -/
theorem velocityWithin_abs_ne_velocity :
    velocityWithin 𝓘(ℝ) (fun t : ℝ ↦ |t|) (Ici 0) 0 ≠ velocity 𝓘(ℝ) (fun t : ℝ ↦ |t|) 0 := by
  intro h
  have h2 : (velocityWithin 𝓘(ℝ) (fun t : ℝ ↦ |t|) (Ici 0) 0).2 =
      (velocity 𝓘(ℝ) (fun t : ℝ ↦ |t|) 0).2 := by
    rw [h]
  rw [velocityWithin_abs, velocity_abs] at h2
  exact one_ne_zero ((fromTangentSpace (𝕜 := ℝ) |(0 : ℝ)|).symm.injective
    (h2.trans (map_zero _).symm))

/-- The closed unit square. -/
abbrev square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem convex_square : Convex ℝ square := (convex_Icc 0 1).prod (convex_Icc 0 1)

theorem interior_square_nonempty : (interior square).Nonempty :=
  ⟨(1 / 2, 1 / 2), by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

theorem corner_mem_square : ((0 : ℝ), (0 : ℝ)) ∈ square :=
  ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩

/-- O'Neill 4.44 (1) at the corner of the unit square, for every map into the plane that is `C²`
within the square, with the flat connection. -/
theorem corner_comm (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 f square (0, 0)) (a b : ℝ × ℝ) :
    (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin 𝓘(ℝ, ℝ × ℝ) f square
        (fun y ↦ mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f square y
          ((fromTangentSpace (𝕜 := ℝ) y).symm a)) (0, 0)
        ((fromTangentSpace (𝕜 := ℝ) (0, 0)).symm b) =
      (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin 𝓘(ℝ, ℝ × ℝ) f square
        (fun y ↦ mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f square y
          ((fromTangentSpace (𝕜 := ℝ) y).symm b)) (0, 0)
        ((fromTangentSpace (𝕜 := ℝ) (0, 0)).symm a) :=
  pullbackWithin_mfderivWithin_comm_of_convex torsion_trivialTangent_eq_zero hf convex_square
    interior_square_nonempty corner_mem_square a b

/-- O'Neill 4.44 (2) at the corner of the unit square, for every vector field `Z` along a map into
the plane, both `C²` within the square, with the flat connection. -/
theorem corner_curvature (f : ℝ × ℝ → ℝ × ℝ) (Z : Π y, TangentSpace 𝓘(ℝ, ℝ × ℝ) (f y))
    (hZ : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 2
      (fun y ↦ (⟨f y, Z y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) square (0, 0))
    (a b : ℝ × ℝ) :
    (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin 𝓘(ℝ, ℝ × ℝ) f square
          (fun y ↦ (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin 𝓘(ℝ, ℝ × ℝ) f square Z y
            ((fromTangentSpace (𝕜 := ℝ) y).symm b)) (0, 0)
          ((fromTangentSpace (𝕜 := ℝ) (0, 0)).symm a) -
        (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin 𝓘(ℝ, ℝ × ℝ) f square
          (fun y ↦ (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin 𝓘(ℝ, ℝ × ℝ) f square Z y
            ((fromTangentSpace (𝕜 := ℝ) y).symm a)) (0, 0)
          ((fromTangentSpace (𝕜 := ℝ) (0, 0)).symm b) =
      (trivialTangent ℝ (ℝ × ℝ)).curvatureTensor (f (0, 0))
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f square (0, 0)
          ((fromTangentSpace (𝕜 := ℝ) (0, 0)).symm a))
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f square (0, 0)
          ((fromTangentSpace (𝕜 := ℝ) (0, 0)).symm b)) (Z (0, 0)) :=
  (trivialTangent ℝ (ℝ × ℝ)).pullbackWithin_pullbackWithin_sub_of_convex hZ convex_square
    interior_square_nonempty corner_mem_square a b

/-- The end `0` of `[0, 1]` is a point of unique differentiability. -/
theorem uniqueDiffWithinAt_Icc_zero : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
  uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : CovariantDerivative I F V) {γ : ℝ → M} {σ τ : Π t, V (γ t)}

omit [FiniteDimensional ℝ F] in
/-- The Leibniz rule at the end of `[0, 1]`. -/
theorem leibniz_at_end {a : ℝ → ℝ}
    (hσ : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) (Icc 0 1) 0)
    (ha : DifferentiableWithinAt ℝ a (Icc 0 1) 0) :
    cov.covDerivWithin γ (Icc 0 1) (fun u ↦ a u • σ u) 0 =
      a 0 • cov.covDerivWithin γ (Icc 0 1) σ 0 + derivWithin a (Icc 0 1) 0 • σ 0 :=
  cov.covDerivWithin_smul uniqueDiffWithinAt_Icc_zero hσ ha

/-- The chain rule at the end of `[0, 1]`: a section of `V` restricted to `γ` is differentiated in
the direction of the one-sided velocity. -/
theorem comp_at_end [ContMDiffVectorBundle 1 F V I] {ρ : Π x : M, V x}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc 0 1) 0) (hρ : MDiffAt (T% ρ) (γ 0)) :
    cov.covDerivWithin γ (Icc 0 1) (fun u ↦ ρ (γ u)) 0 =
      cov ρ (γ 0) (velocityWithin I γ (Icc 0 1) 0).2 :=
  cov.covDerivWithin_comp uniqueDiffWithinAt_Icc_zero hγ hρ

/-- Metric compatibility at the end of `[0, 1]`. -/
theorem metric_at_end [∀ x, PseudoInnerProductSpace ℝ (V x)] [ContMDiffVectorBundle 1 F V I]
    [IsContMDiffPseudoRiemannianBundle I 1 F V] (hcov : cov.IsPseudoMetricCompatible)
    (hσ : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) (Icc 0 1) 0)
    (hτ : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, τ u⟩ : TotalSpace F V)) (Icc 0 1) 0) :
    derivWithin (fun u ↦ pseudoInner ℝ (σ u) (τ u)) (Icc 0 1) 0 =
      pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 1) σ 0) (τ 0) +
        pseudoInner ℝ (σ 0) (cov.covDerivWithin γ (Icc 0 1) τ 0) :=
  hcov.derivWithin_inner_covDerivWithin uniqueDiffWithinAt_Icc_zero hσ hτ

end Endpoint

end PullbackWithinRegression
