/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import comparator.Challenge.ToMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
noncomputable section
open Bundle Set OpenPartialHomeomorph ContinuousLinearMap
open scoped Manifold Bundle Topology ContDiff Nat NNReal
variable {𝕜 B F₁ F₂ ι : Type*} [Fintype ι]
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {e₁ e₁' : Trivialization F₁ (π F₁ E₁)}
  {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}
local notation "AF" => F₁ [⋀^ι]→L[𝕜] F₂
local notation "AE" => fun (b : B) ↦ E₁ b [⋀^ι]→L[𝕜] E₂ b
variable {n : ℕ∞ω}
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- **The bundle of continuous alternating maps between `C^n` vector bundles is `C^n` whenever
alternating precomposition `g ↦ compContinuousLinearMapCLM g` on `F₁ →L[𝕜] F₁` is `C^n`**: the
condition that `Alt^ι` be a vector functor of class `C^n` (Bourbaki, *Variétés* 7.6.1–7.6.2).
It is the exact condition: `contDiff_compContinuousLinearMapCLM_of_contMDiffVectorBundle`
recovers it from the conclusion for the single pair built from `unitGluingCore` and a trivial
value bundle over a complete `F₁`. -/
theorem ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff
    (hΦ : ContDiff 𝕜 n fun g : F₁ →L[𝕜] F₁ ↦
      (ContinuousAlternatingMap.compContinuousLinearMapCLM g : AF →L[𝕜] AF))
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  sorry

end
end
end

section
@[expose] public section
noncomputable section
open Bundle Set OpenPartialHomeomorph ContinuousLinearMap
open scoped Manifold Bundle Topology ContDiff Nat NNReal
variable {𝕜 B F₁ F₂ ι : Type*} [Fintype ι]
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {e₁ e₁' : Trivialization F₁ (π F₁ E₁)}
  {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}
local notation "AF" => F₁ [⋀^ι]→L[𝕜] F₂
local notation "AE" => fun (b : B) ↦ E₁ b [⋀^ι]→L[𝕜] E₂ b
variable {n : ℕ∞ω}
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
open ContinuousAlternatingMap

/-- On a finite-dimensional model fibre over a complete field the bundle of continuous alternating
maps between `C^n` vector bundles is `C^n` for every `n`, `ω` included, in every characteristic:
the alternating maps are then complemented in the multilinear maps. -/
instance ContMDiffVectorBundle.continuousAlternatingMap_of_finiteDimensional [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F₁] [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  sorry

end
end
end

section
@[expose] public section
noncomputable section
open Bundle Set OpenPartialHomeomorph ContinuousLinearMap
open scoped Manifold Bundle Topology ContDiff Nat NNReal
variable {𝕜 B F₁ F₂ ι : Type*} [Fintype ι]
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {e₁ e₁' : Trivialization F₁ (π F₁ E₁)}
  {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}
local notation "AF" => F₁ [⋀^ι]→L[𝕜] F₂
local notation "AE" => fun (b : B) ↦ E₁ b [⋀^ι]→L[𝕜] E₂ b
variable {n : ℕ∞ω}
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
open ContinuousAlternatingMap

/-- When `(card ι)!` is nonzero in `𝕜`, in particular in characteristic zero, the bundle of
continuous alternating maps between `C^n` vector bundles is `C^n` for every `n`, `ω` included:
the normalised alternatization complements the alternating maps in the multilinear maps. As a
condition on `𝕜` and `ι` alone it is the exact one over all normed fibres: necessary by McCarthy,
github.com/Deicyde/alternating-analytic-characteristic-p, 2026, Theorem 6.1(1) (machine-checked
there, not formalised in this tree); for given fibres it is not necessary
(`contDiff_omega_compContinuousLinearMapCLM_laurentSeries`). -/
instance ContMDiffVectorBundle.continuousAlternatingMap_of_neZero [NeZero ((Fintype.card ι)! : 𝕜)]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  sorry

end
end
end

section
@[expose] public section
noncomputable section
open Bundle Set OpenPartialHomeomorph ContinuousLinearMap
open scoped Manifold Bundle Topology ContDiff Nat NNReal
variable {𝕜 B F₁ F₂ ι : Type*} [Fintype ι]
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {e₁ e₁' : Trivialization F₁ (π F₁ E₁)}
  {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}
local notation "AF" => F₁ [⋀^ι]→L[𝕜] F₂
local notation "AE" => fun (b : B) ↦ E₁ b [⋀^ι]→L[𝕜] E₂ b
variable {n : ℕ∞ω}
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- The bundle of continuous alternating maps between `C^n` vector bundles is `C^n` for every
`n ≤ ∞`, over every nontrivially normed field. -/
instance ContMDiffVectorBundle.continuousAlternatingMap_of_leInfty [ENat.LEInfty n]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  sorry

end
end
end

section
@[expose] public section
section Necessity
open Bundle Set
open scoped Manifold ContDiff
variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [CompleteSpace F₁]

/-- Two charts over the operator algebra of `F₁`, glued on the invertible operators by `b ↦ b`:
the base sets are the units and everything, and the transition out of the first chart is the
tautological one. -/
noncomputable def unitGluingCore : VectorBundleCore 𝕜 (F₁ →L[𝕜] F₁) F₁ Bool where
  baseSet i := match i with
    | false => {b : F₁ →L[𝕜] F₁ | IsUnit b}
    | true => univ
  isOpen_baseSet i := by cases i; exacts [Units.isOpen, isOpen_univ]
  indexAt _ := true
  mem_baseSet_at _ := mem_univ _
  coordChange i j b := match i, j with
    | false, true => b
    | true, false => Ring.inverse b
    | _, _ => (1 : F₁ →L[𝕜] F₁)
  coordChange_self i b _ v := by cases i <;> rfl
  continuousOn_coordChange i j := by
    have hinv : ContinuousOn (Ring.inverse : (F₁ →L[𝕜] F₁) → (F₁ →L[𝕜] F₁))
        {b : F₁ →L[𝕜] F₁ | IsUnit b} := (analyticOnNhd_inverse (𝕜 := 𝕜)).continuousOn
    cases i <;> cases j
    · exact continuousOn_const
    · exact continuous_id.continuousOn
    · exact hinv.mono fun b hb ↦ hb.2
    · exact continuousOn_const
  coordChange_comp i j k b hb v := by
    have hmul : ∀ f g : F₁ →L[𝕜] F₁, ∀ w : F₁, g (f w) = (g * f) w := fun _ _ _ ↦ rfl
    cases i <;> cases j <;> cases k
    · rfl
    · rfl
    · rw [hmul, Ring.inverse_mul_cancel _ hb.1.1]
    · rfl
    · rfl
    · rw [hmul, Ring.mul_inverse_cancel _ hb.1.2]
    · rfl
    · rfl

end Necessity
end
end

section
@[expose] public section
section Necessity
open Bundle Set
open scoped Manifold ContDiff
variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [CompleteSpace F₁]
variable {𝕜 F₁}
variable {F₂ ι : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [Fintype ι]

/-- **The `C^n` hypothesis on alternating precomposition is necessary.** If the bundle of
continuous alternating maps is `C^n` for every `C^n` pair — even only for the pair built from
`unitGluingCore` and a trivial value bundle over a complete `F₁` — then alternating precomposition
is `C^n` on the whole operator algebra. Below `ω` this is unconditional; at `ω` the hypothesis
supplies analyticity on the units, and the polynomial lift carries it everywhere. -/
theorem contDiff_compContinuousLinearMapCLM_of_contMDiffVectorBundle {n : ℕ∞ω}
    [ContMDiffVectorBundle n (F₁ [⋀^ι]→L[𝕜] F₂)
      (fun b ↦ (unitGluingCore 𝕜 F₁).Fiber b [⋀^ι]→L[𝕜] Bundle.Trivial (F₁ →L[𝕜] F₁) F₂ b)
      𝓘(𝕜, F₁ →L[𝕜] F₁)] :
    ContDiff 𝕜 n fun g : F₁ →L[𝕜] F₁ ↦
      (ContinuousAlternatingMap.compContinuousLinearMapCLM g :
        (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)) :=
  sorry

end Necessity
end
end
