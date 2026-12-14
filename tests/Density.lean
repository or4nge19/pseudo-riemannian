/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityForm
import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityLocal

/-!
# Normal forms for scalar densities and chart frames

Check rewriting in both directions for the scalar action and evaluation on model-space
frames without converting them to tangent frames first.
-/

open Module Bundle
open scoped Manifold

section Scalars

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] (a b : ℝ)
  (ρ : Module.AbsDensity ℝ V ℝ ι)

example : (0 : ℝ) • ρ = 0 := by rw [Module.AbsDensity.zero_smul]

example : a • (0 : Module.AbsDensity ℝ V ℝ ι) = 0 := by rw [Module.AbsDensity.smul_zero]

example : a • ρ + b • ρ = (a + b) • ρ := by simp only [Module.AbsDensity.add_smul]

example : a • ρ - b • ρ = (a - b) • ρ := by rw [← Module.AbsDensity.sub_smul]

example : a • ρ - b • ρ = (a - b) • ρ := by simp only [← Module.AbsDensity.sub_smul]

example : (a - b) • ρ + (0 : ℝ) • ρ = a • ρ - b • ρ := by simp

end Scalars

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]
  (o : M → Orientation ℝ E (Fin n))
  (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x)
  (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
  (x : M) (b : Fin n → E)

example : DifferentialForm.orientedDensity I o σ x b = (o x).frameSign b • σ x b := by
  rw [DifferentialForm.orientedDensity_apply_model]

example : DifferentialForm.absDensity I σ x b = ‖σ x b‖ := by simp

example : Manifold.volumeDensity I g x b = √|(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by
  rw [Manifold.volumeDensity_apply_model]

example : DifferentialForm.ofDensity I (DifferentialForm.orientedDensity I o σ) x (o x) b =
    σ x b := by simp only [DifferentialForm.ofDensity_orientedDensity]

end Frames
