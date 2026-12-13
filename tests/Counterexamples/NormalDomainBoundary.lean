/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Convex
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.TrivialTangent
public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.FiberDerivative

/-!
# Normal domains need an interior point

`CovariantDerivative.exists_isNormalDomain` asks the centre to be an interior point of `M`. The
hypothesis cannot be dropped: on the closed half-line `EuclideanHalfSpace 1`, with its flat
connection, the boundary point `0` has no normal domain at all. A normal domain only exists at
interior points (`CovariantDerivative.IsNormalDomain.isInteriorPoint`): the outward vectors near
`0` leave the half-line at once, so no neighbourhood of `0` in `T_0M` lies in the domain of
`exp_0`.

## Main statements

* `Counterexample.NormalDomainBoundary.not_exists_unit_velocity_acceleration` rules out a
  two-sided curve with unit velocity and zero acceleration at the boundary.
* `Counterexample.NormalDomainBoundary.not_isInteriorPoint_zero`: `0` is a boundary point.
* `Counterexample.NormalDomainBoundary.not_exists_isNormalDomain`: the conclusion of
  `CovariantDerivative.exists_isNormalDomain` fails at `0`.
* `Counterexample.NormalDomainBoundary.not_exists_isConvexOpen`: the conclusion of
  `CovariantDerivative.exists_isConvexOpen_subset` (O'Neill, Proposition 5.7) fails at `0`.
-/

@[expose] public noncomputable section

open Set Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace Counterexample.NormalDomainBoundary

local notation "F" => EuclideanSpace ℝ (Fin 1)
local notation "M" => EuclideanHalfSpace 1

instance : T2Space M := inferInstanceAs (T2Space {x : F // 0 ≤ x 0})

/-- The trivialization of the tangent bundle of the half-line at `0` is global. -/
theorem baseSet_trivializationAt :
    (trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)).baseSet = univ := by
  rw [TangentBundle.trivializationAt_baseSet]
  rfl

/-- The flat connection on the tangent bundle of the closed half-line: the flat covariant
derivative of the global trivialization. -/
def flat : CovariantDerivative (𝓡∂ 1) F (TangentSpace (𝓡∂ 1) : M → Type _) where
  toFun := (trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)).flatCovariantDerivative
    (𝓡∂ 1)
  isCovariantDerivativeOnUniv := by
    let e := trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)
    exact baseSet_trivializationAt ▸ e.isCovariantDerivativeOn_flatCovariantDerivative (I := 𝓡∂ 1)

/-- The flat connection of the half-line is `C^n` for every `n`. -/
instance contMDiffCovariantDerivative_flat (n : ℕ∞ω) : ContMDiffCovariantDerivative flat n where
  contMDiff := by
    have : ContMDiffVectorBundle (n + 1) F (TangentSpace (𝓡∂ 1) : M → Type _) (𝓡∂ 1) :=
      ContMDiffVectorBundle.of_le (n := ω) le_top
    let e := trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)
    exact baseSet_trivializationAt ▸ e.contMDiffCovariantDerivativeOn_flatCovariantDerivative

/-- `0` is a boundary point of the closed half-line. -/
theorem not_isInteriorPoint_zero : ¬ (𝓡∂ 1).IsInteriorPoint (0 : M) := by
  simp [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
  exact le_rfl

/-- **The interior point is forced in `CovariantDerivative.exists_isNormalDomain`**: at the boundary
point `0` of the half-line no normal domain of the flat connection exists, inside any
neighbourhood. -/
theorem not_exists_isNormalDomain :
    ¬ ∃ U : Set (TangentSpace (𝓡∂ 1) (0 : M)), flat.IsNormalDomain 0 U ∧
      flat.expAt 0 '' U ⊆ univ :=
  fun ⟨_, hU, _⟩ ↦ not_isInteriorPoint_zero hU.isInteriorPoint

/-- **The interior point is forced in `CovariantDerivative.exists_isConvexOpen_subset`**: no convex
open set of the flat half-line contains the boundary point `0`. -/
theorem not_exists_isConvexOpen : ¬ ∃ U : Set M, (0 : M) ∈ U ∧ flat.IsConvexOpen U :=
  fun ⟨_, h0, hU⟩ ↦ not_isInteriorPoint_zero (hU.isInteriorPoint h0)

/-- The interior hypothesis in `CovariantDerivative.exists_curve_velocity_acceleration`.
Even zero acceleration cannot be prescribed together with unit velocity at the
endpoint of the flat half-line. The boundary coordinate has a local minimum. -/
theorem not_exists_unit_velocity_acceleration :
    ¬ ∃ γ : ℝ → M, ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) 2 γ 0 ∧
        velocity (𝓡∂ 1) γ 0 = ⟨0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟩ ∧
        (⟨γ 0, flat.accelerationWithin γ univ 0⟩ : TangentBundle (𝓡∂ 1) M) = ⟨0, 0⟩ := by
  rintro ⟨γ, hγ, hv, -⟩
  have hx : γ 0 = 0 := congrArg TotalSpace.proj hv
  let e := trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)
  let f := extChartAt (𝓡∂ 1) (0 : M) ∘ γ
  have hs : γ 0 ∈ (chartAt M (0 : M)).source := by rw [hx]; exact mem_chart_source M _
  have hf : DifferentiableAt ℝ f 0 := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_extChartAt hs).comp 0 (hγ.mdifferentiableAt two_ne_zero))
  have hd : deriv f 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    have hu := congrArg (fun z : TangentBundle (𝓡∂ 1) M ↦ (e z).2) hv
    rw [trivializationAt_velocity_snd hs (hγ.mdifferentiableAt two_ne_zero)] at hu
    exact hu.trans (TangentBundle.trivializationAt_self_snd
      (⟨0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟩ : TangentBundle (𝓡∂ 1) M))
  let coord := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hm : IsLocalMin (coord ∘ f) 0 := by
    have he : coord (f 0) = 0 := by unfold f; rw [Function.comp_apply, hx]; rfl
    exact Filter.Eventually.of_forall fun r ↦ he.le.trans (γ r).property
  have h := hm.hasDerivAt_eq_zero (coord.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt)
  rw [hd] at h
  simp [coord] at h

/-- The interior hypothesis in both `CovariantDerivative.exists_variation_in_chart` and
`CovariantDerivative.exists_piecewise_variation_with_endpoints`. Take the constant curve at
the boundary with zero acceleration field. The velocity field vanishes at both ends, where
the constant endpoint curves realise both jets. Its midpoint value prevents a variation. -/
theorem not_exists_variation_at_boundary :
    let c := fun _ : ℝ ↦ (0 : M)
    ∃ V : ℝ → TangentSpace (𝓡∂ 1) (0 : M),
      (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ (chartAt M (0 : M)).source) ∧
      ContMDiff 𝓘(ℝ) (𝓡∂ 1).tangent 1 (fun t ↦ (⟨0, V t⟩ : TangentBundle (𝓡∂ 1) M)) ∧
      ContMDiff 𝓘(ℝ) (𝓡∂ 1).tangent 1
        (fun _ : ℝ ↦ (⟨0, 0⟩ : TangentBundle (𝓡∂ 1) M)) ∧
      ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) 2 c 0 ∧
      velocity (𝓡∂ 1) c 0 = ⟨0, V 0⟩ ∧ velocity (𝓡∂ 1) c 0 = ⟨0, V 1⟩ ∧
      (⟨c 0, flat.accelerationWithin c univ 0⟩ : TangentBundle (𝓡∂ 1) M) = ⟨0, 0⟩ ∧
      ¬ ∃ Y : ℝ → ℝ → M, ∀ t ∈ Icc (0 : ℝ) 1,
        ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) 2 (fun r ↦ Y r t) 0 ∧
        velocity (𝓡∂ 1) (fun r ↦ Y r t) 0 = ⟨0, V t⟩ ∧
        (⟨Y 0 t, flat.accelerationWithin (fun r ↦ Y r t) univ 0⟩ :
          TangentBundle (𝓡∂ 1) M) = ⟨0, 0⟩ := by
  intro c
  let v : F := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let V (t : ℝ) : F := (4 * t * (1 - t)) • v
  have hV : ContDiff ℝ 1 V := by unfold V; fun_prop
  have hv : velocity (𝓡∂ 1) c 0 = ⟨0, 0⟩ := by simp only [c, velocity, mfderiv_const]; rfl
  refine ⟨V, fun _ _ ↦ mem_chart_source M _, ?_, contMDiff_const, contMDiffAt_const,
    ?_, ?_, ?_, ?_⟩
  · exact fun t ↦ (contMDiffAt_fiberInclusion_tangentBundle (I := 𝓡∂ 1) (0 : M) (V t)).comp t
      (contMDiffAt_iff_contDiffAt.mpr hV.contDiffAt)
  · simpa [V] using! hv
  · simpa [V] using! hv
  · exact TotalSpace.mk_inj.mpr ((isGeodesicOn_iff_accelerationWithin_eq_zero.mp
      (isGeodesicOn_const (cov := flat) (0 : M))).2 0 (mem_univ _))
  · rintro ⟨Y, hY⟩
    obtain ⟨hc, hd, ha⟩ := hY (1 / 2) (by constructor <;> norm_num)
    have he : V (1 / 2) = v := by norm_num [V]
    exact not_exists_unit_velocity_acceleration
      ⟨fun r ↦ Y r (1 / 2), hc,
        hd.trans (congrArg (fun z : F ↦ (⟨0, z⟩ : TangentBundle (𝓡∂ 1) M)) he), ha⟩

end Counterexample.NormalDomainBoundary
