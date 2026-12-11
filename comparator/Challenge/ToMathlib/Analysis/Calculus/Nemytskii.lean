/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.Calculus.Nemytskii`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
open Filter Metric Set Topology
open scoped ContDiff
namespace ContinuousMap
variable {K : Type*} [TopologicalSpace K]
section Operator
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
open scoped Classical

/-- The Nemytskii (superposition) operator: postcomposition of continuous maps `γ : C(K, E)` by a
(possibly only partially regular) map `f : E → F`.  When `f ∘ γ` is continuous — for instance
when `f` is continuous on a set containing the range of `γ` — the value is `f ∘ γ` bundled as a
continuous map; otherwise the junk value `0` is returned.  For globally continuous `f` this is
`ContinuousMap.comp`; see `ContinuousMap.nemytskii_eq_comp`. -/
noncomputable def nemytskii (f : E → F) (γ : C(K, E)) : C(K, F) :=
  if h : Continuous (f ∘ γ) then ⟨f ∘ γ, h⟩ else 0

end Operator
end ContinuousMap
end
end

section
@[expose] public section
open Filter Metric Set Topology
open scoped ContDiff
namespace ContinuousMap
variable {K : Type*} [TopologicalSpace K]
section PointwiseApplication
variable [CompactSpace K] {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise application of a continuous family of continuous linear maps, as a continuous
bilinear map: `clmApplyL g h = fun t => g t (h t)` with `‖clmApplyL g h‖ ≤ ‖g‖ * ‖h‖`.
The derivative of the Nemytskii operator of `f` at `γ₀` is `clmApplyL` applied to the Nemytskii
operator of `fderiv 𝕜 f` at `γ₀`; see `ContinuousMap.hasFDerivAt_nemytskii`. -/
noncomputable def clmApplyL : C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun (g : C(K, E →L[𝕜] F)) (h : C(K, E)) =>
        (⟨fun t => g t (h t), g.continuous.clm_apply h.continuous⟩ : C(K, F)))
      (fun g₁ g₂ h => by ext t; simp) (fun c g h => by ext t; simp)
      (fun g h₁ h₂ => by ext t; simp) (fun c g h => by ext t; simp)) 1 fun g h => by
    simp only [one_mul, LinearMap.mk₂_apply]
    refine (norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg h))).2 fun t => ?_
    simp only [coe_mk]
    exact ((g t).le_opNorm (h t)).trans (mul_le_mul (g.norm_coe_le_norm t)
      (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

end PointwiseApplication
end ContinuousMap
end
end
