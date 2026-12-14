/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Map
public import tests.Counterexamples.CauchyHyperbolic

/-!
# Disjoint unions of Minkowski planes

The projection to the plane takes causal curves to causal curves and preserves their
inextendibility since a curve lies on one sheet. Global hyperbolicity follows from the
criterion by pairs of inextendible rays, including for uncountably many sheets.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold Topology

noncomputable section

namespace Counterexample.MinkowskiSum

attribute [local instance] ChartedSpace.ofDiscreteTopology IsManifold.of_discreteTopology

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ, Fin 0 → ℝ) I)

variable (D : Type*) [TopologicalSpace D] [DiscreteTopology D]

/-- Minkowski's cone on every sheet of a discrete family of planes. -/
def planes : ConeStructure J (D × P) where
  cone _ := minkowskiCone.comap (LinearMap.snd ℝ (Fin 0 → ℝ) P)
  blunt _ h := minkowskiCone_blunt h

/-- The tangent projection reads the full velocity since the discrete direction is zero. -/
theorem isClosedConeBundle : (planes D).IsClosedConeBundle := by
  have hf : ContMDiff J I 1 (Prod.snd : D × P → P) := contMDiff_snd
  have h := IsClosed.preimage (hf.continuous_tangentMap le_rfl)
    minkowski_isContinuous.isClosedConeBundle
  have he : (planes D).totalSet ∪ {v : TangentBundle J (D × P) | v.2 = 0} =
      tangentMap J I (Prod.snd : D × P → P) ⁻¹'
        (minkowski.totalSet ∪ {w : TangentBundle I P | w.2 = 0}) := by
    ext ⟨x, v⟩
    rw [mem_preimage, tangentMap_prodSnd]
    exact or_congr Iff.rfl ⟨fun hv ↦ congrArg Prod.snd hv,
      fun hv ↦ Prod.ext (Subsingleton.elim _ _) hv⟩
  rw [IsClosedConeBundle, he]
  exact h

/-- An arbitrary disjoint sum of Minkowski planes is globally hyperbolic. -/
theorem isGloballyHyperbolic : (planes D).IsGloballyHyperbolic := by
  have : ParacompactSpace (D × P) := by
    let := TopologicalSpace.metrizableSpaceMetric D
    infer_instance
  have hf : ContMDiff J I 1 (Prod.snd : D × P → P) := contMDiff_snd
  have hm : ∀ x, ∀ v ∈ (planes D).cone x, mfderiv J I Prod.snd x v ∈ minkowski.cone x.2 :=
    fun x v hv ↦ by rw [mfderiv_snd]; exact hv
  refine isGloballyHyperbolic_of_no_inextendible_pair (isClosedConeBundle D)
    fun α β hα hi hβ hj ↦ ?_
  have h₁ : IsFutureInextendibleOn (Prod.snd ∘ α) (Ici 0) := by
    intro x _ hx
    refine hi ((α 0).1, x) trivial ((tendsto_const_nhds.prodMk_nhds hx).congr fun t ↦ ?_)
    exact Prod.ext (isPreconnected_Ici.constant
      (continuous_fst.comp_continuousOn hα.continuousOn) le_rfl t.2) rfl
  have h₂ : IsPastInextendibleOn (Prod.snd ∘ β) (Iic 0) := by
    intro x _ hx
    refine hj ((β 0).1, x) trivial ((tendsto_const_nhds.prodMk_nhds hx).congr fun t ↦ ?_)
    exact Prod.ext (isPreconnected_Iic.constant
      (continuous_fst.comp_continuousOn hβ.continuousOn) le_rfl t.2) rfl
  obtain ⟨a, ha, b, hb, hab⟩ :=
    CauchyHyperbolic.minkowski_isGloballyHyperbolic_of_slice.forall_exists_notMem_closure
      _ _ (hα.map hf hm) h₁ (hβ.map hf hm) h₂
  have hJ : MapsTo (Prod.map Prod.snd Prod.snd)
      {z : (D × P) × (D × P) | (planes D).CausalLE z.1 z.2}
      {z : P × P | minkowski.CausalLE z.1 z.2} := fun _ hz ↦ CausalLE.map hf hm hz
  exact ⟨a, ha, b, hb, fun h ↦ hab (hJ.closure (continuous_snd.prodMap continuous_snd) h)⟩

/-- Global σ-compactness is unnecessary in
`isGloballyHyperbolic_of_no_inextendible_pair`. Projection would make the uncountable
discrete index space Lindelöf. -/
theorem not_sigmaCompactSpace [Uncountable D] : ¬ SigmaCompactSpace (D × P) := by
  intro h
  have hc := (isLindelof_range (continuous_fst (X := D) (Y := P))).countable_of_discrete
  have he : range (Prod.fst : D × P → D) = univ := range_eq_univ.2 fun i ↦ ⟨(i, 0), rfl⟩
  rw [he] at hc
  exact not_countable_univ hc

end Counterexample.MinkowskiSum
