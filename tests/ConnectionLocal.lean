/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Local
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski

/-! # Local connection regularity in the curvature commutator

The inner covariant derivative of a `C²` section along a differentiable field is differentiable
at the point, so it can be differentiated again. These checks use the constructed connection, finite
manifold regularity and an indefinite metric. The smooth case tests restriction to an open set.
-/

public section

open Bundle CovariantDerivative Filter PseudoRiemannian Set
open scoped Topology Manifold ContDiff

section FiniteRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

example {X σ : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hσ : CMDiffAt 2 (T% σ) x) :
    MDiffAt (T% (fun y ↦ pseudoLeviCivitaConnection I M σ y (X y))) x := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num
    infer_instance
  have : IsManifold I ((1 + 1) + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 :=
    contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M
  have hcov := (pseudoLeviCivitaConnection I M).contMDiffAt (n := 1) hσ
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  exact (hcov.mdifferentiableAt (by simp)).clm_bundle_apply hX

end FiniteRegularity

section Minkowski

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

example {X σ : ∀ x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x}
    (hX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% X) 0)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 2 (T% σ) 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (T% (fun y ↦ pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) σ y (X y))) 0 := by
  let : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) 1 :=
    contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
  have hcov := (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).contMDiffAt (n := 1) hσ
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  exact (hcov.mdifferentiableAt (by simp)).clm_bundle_apply hX

-- Smooth regularity on an open set is sufficient; global regularity of the fields is not used.
example {X σ : ∀ x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% X) (Metric.ball 0 1))
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% σ) (Metric.ball 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (T% (fun y ↦ pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) σ y (X y)))
        (Metric.ball 0 1) := by
  have h := (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).isCovariantDerivativeOnUniv
    |>.contMDiff_mono
      (contMDiffCovariantDerivative_pseudoLeviCivitaConnection_infty 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).contMDiff
      (subset_univ (Metric.ball 0 1)) Metric.isOpen_ball (by simp)
  exact (h.contMDiff (by simpa using hσ)).clm_bundle_apply hX

end Minkowski

section LocalSection

-- A field modified at 1 still has a global C² representative of its germ at 0.
example : ∃ τ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x, CMDiff 2 (T% τ) ∧
    ∀ᶠ y in 𝓝 (0 : ℝ), τ y = if y = 1 then 0 else y := by
  let σ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun y ↦ if y = 1 then 0 else y
  have hσ : CMDiffAt 2 (T% σ) (0 : ℝ) := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (by norm_num : (0 : ℝ) ≠ 1)] with y hy
    simp [σ, hy]
  exact hσ.exists_contMDiff_section_eq_nhds
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))

end LocalSection
