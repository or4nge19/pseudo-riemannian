/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Symmetries
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.RicciSymmetry
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.Curvature
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.Trace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.NormNum

/-!
# Curvature identities and characteristic-three algebra

The connection and its regularity are constructed from a C² pseudo-metric on a C³ manifold.
These examples check that no independent regularity, metric-compatibility or torsion assumption
is needed when the identities are applied to the actual Levi-Civita construction.

A nonzero curvature operator over `ZMod 3` checks the two algebraic host theorems in
positive characteristic. No order, topology, or norm assumptions are used in that example.
-/

public section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

section FiniteRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

local instance : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num
    infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

example (x : M) (u v w : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).curvatureTensor x u v w +
      (pseudoLeviCivitaConnection I M).curvatureTensor x v w u +
      (pseudoLeviCivitaConnection I M).curvatureTensor x w u v = 0 :=
  (pseudoLeviCivitaConnection I M).curvatureTensor_firstBianchi
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x u v w

example (x : M) (u v w z : TangentSpace I x) :
    pseudoInner ℝ ((pseudoLeviCivitaConnection I M).curvatureTensor x u v w) z =
      pseudoInner ℝ ((pseudoLeviCivitaConnection I M).curvatureTensor x w z u) v :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).inner_curvatureTensor_pair_swap
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x u v w z

example (x : M) (u v : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).ricci x u v = (pseudoLeviCivitaConnection I M).ricci x v u :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).ricci_symm
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x u v

example (hdim : Module.finrank ℝ E = 2) (x : M) :
    (pseudoLeviCivitaConnection I M).ricci x =
      ((pseudoLeviCivitaConnection I M).scalarCurvature x / 2) •
        PseudoInnerProductSpace.pseudoInnerSL :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).ricci_eq_smul_of_finrank_eq_two hdim x

example (hdim : Module.finrank ℝ E = 2) (x : M) :
    (pseudoLeviCivitaConnection I M).scalarCurvature x = 0 ↔
      (pseudoLeviCivitaConnection I M).curvatureTensor x = 0 :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    |>.scalarCurvature_eq_zero_iff_of_finrank_eq_two hdim x

end FiniteRegularity

namespace CurvatureCharacteristicThree

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev K := ZMod 3
abbrev V := K × K

@[expose] public section

def form : LinearMap.BilinForm K V :=
  LinearMap.mk₂ K (fun u v ↦ u.1 * v.2 + u.2 * v.1)
    (by intro u u' v; dsimp; ring)
    (by intro c u v; dsimp; ring)
    (by intro u v v'; dsimp; ring)
    (by intro c u v; dsimp; ring)

def generator : V →ₗ[K] V :=
  (LinearMap.fst K K K).prod (-(LinearMap.snd K K K))

def curvature : V →ₗ[K] V →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K (fun u v ↦ (u.1 * v.2 - u.2 * v.1) • generator)
    (by intro u u' v; ext <;> simp [generator] <;> ring)
    (by intro c u v; ext <;> simp [generator] <;> ring)
    (by intro u v v'; ext <;> simp [generator] <;> ring)
    (by intro c u v; ext <;> simp [generator] <;> ring)

end

lemma form_isSymm : form.IsSymm := ⟨fun u v ↦ by simp [form]; ring⟩

lemma form_nondegenerate : form.Nondegenerate := by
  constructor
  · intro u hu
    have h₁ := hu (0, 1)
    have h₂ := hu (1, 0)
    apply Prod.ext
    · simpa [form] using h₁
    · simpa [form] using h₂
  · intro u hu
    have h₁ := hu (0, 1)
    have h₂ := hu (1, 0)
    apply Prod.ext
    · simpa [form] using h₁
    · simpa [form] using h₂

lemma generator_isSkewAdjoint : form.IsSkewAdjoint generator := by
  intro u v
  simp [form, generator]

example : LinearMap.trace K V generator = 0 :=
  LinearMap.IsSkewAdjoint.trace_eq_zero (K := K) (V := V)
    generator_isSkewAdjoint form_nondegenerate (by decide)

example : curvature (1, 0) (0, 1) (1, 0) = (1, 0) := by
  simp [curvature, generator]

example : ∃ κ : K, κ = 1 ∧ ∀ u v w,
    curvature u v w = κ • (form v w • u - form u w • v) := by
  let : Invertible (2 : K) := invertibleOfNonzero (a := (2 : K)) (by decide)
  obtain ⟨κ, hκ⟩ := form.exists_eq_constant_curvature_of_finrank_eq_two
    form_isSymm form_nondegenerate (by simp [V, K, Module.finrank_prod]) curvature
    (fun u ↦ by simp [curvature, mul_comm])
    (fun u v w z ↦ by simp [form, curvature, generator]; ring)
  refine ⟨κ, ?_, hκ⟩
  have h := congrArg Prod.fst (hκ (1, 0) (0, 1) (1, 0))
  simpa [curvature, generator, form] using h.symm

end CurvatureCharacteristicThree
