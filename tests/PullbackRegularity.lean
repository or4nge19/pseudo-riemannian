/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.NativePullbackConnection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Smooth

/-!
# Pullback regularity at finite and smooth degrees

The nonflat line connection `∇s = ds + s dx` retains its regularity under the quadratic map.
The parameter section `σ(t) = t`, which does not descend through that map, has a regular
covariant derivative. A separate model-general check keeps the source dimension unrestricted.
-/

public noncomputable section

open Bundle CovariantDerivative NativePullbackConnectionRegression
open scoped Manifold ContDiff Topology

namespace PullbackRegularityRegression

local notation "I" => 𝓘(ℝ)
local notation "V" => Bundle.Trivial ℝ ℝ

instance lineConnection_regular (n : ℕ∞ω) :
    ContMDiffCovariantDerivative lineConnection n where
  contMDiff := ⟨fun {σ} hσ x _ ↦ by
    have hx := (contMDiffAt_section_iff x).mp (hσ.contMDiffAt Filter.univ_mem)
    have hd := CovariantDerivative.contMDiffAt_trivial («I» := I) (n := n) hx
    have hm : ContMDiffAt I ((I).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y
          (ContinuousLinearMap.mul ℝ ℝ (σ y))) x := by
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      have h := (ContinuousLinearMap.mul ℝ ℝ).contMDiffAt.comp x (hx.of_le le_self_add)
      convert! h using 1
      ext y
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
        ContinuousLinearMap.coe_comp, Function.comp_apply]
      rfl
    exact (hd.add_section hm).contMDiffWithinAt⟩

theorem squareMap_regular (n : ℕ∞ω) : ContMDiff I I n squareMap :=
  contMDiff_iff_contDiff.mpr (contDiff_id.mul contDiff_id)

theorem along_identity_regular (n : ℕ∞ω) :
    ContMDiff I ((I).prod I) n
      (fun t ↦ (⟨t, t⟩ : TotalSpace ℝ ((squareMap : ℝ → ℝ) *ᵖ V))) := by
  intro t
  apply (contMDiffAt_section_pullback_iff («I» := I) (I' := I) (F := ℝ) («V» := V)
    (f := squareMap) (σ := fun y ↦ y) (squareMap_regular n t)).mpr
  rw [contMDiffAt_totalSpace_iff]
  exact ⟨squareMap_regular n t, contMDiffAt_id⟩

-- Degree zero verifies that a C¹ map is enough for continuity of the pulled-back connection.
example : ContMDiffCovariantDerivative (lineConnection.pullback squareMap) 0 :=
  lineConnection.contMDiffCovariantDerivative_pullback squareMap (squareMap_regular _) (by simp)

-- A genuinely finite regularity degree is not silently replaced by smoothness.
example : ContMDiffCovariantDerivative (lineConnection.pullback squareMap) 2 :=
  lineConnection.contMDiffCovariantDerivative_pullback squareMap (squareMap_regular _) (by simp)

example : ContMDiffCovariantDerivative (lineConnection.pullback squareMap) ∞ :=
  lineConnection.contMDiffCovariantDerivative_pullback squareMap (squareMap_regular _) (by simp)

-- Analytic regularity is local here: the frame is global, so no bump localization is used.
example : ContMDiffCovariantDerivativeOn ℝ ω (lineConnection.pullback squareMap) Set.univ := by
  let e := trivializationAt ℝ V (0 : ℝ)
  have he : e.baseSet = Set.univ := rfl
  have : ContMDiffCovariantDerivativeOn ℝ ω lineConnection e.baseSet := by
    rw [he]
    exact (lineConnection_regular ω).contMDiff
  simpa only [he, Set.preimage_univ] using
    lineConnection.contMDiffCovariantDerivativeOn_pullback squareMap (squareMap_regular _) e

-- This section cannot be the restriction of an ambient section through the even curve.
example : ContMDiff I ((I).prod I) ∞
    (fun t ↦ TotalSpace.mk' ℝ t (lineConnection.covDerivAlong squareMap (fun y ↦ y) t)) :=
  lineConnection.contMDiff_covDerivAlong squareMap (squareMap_regular _) (by simp)
    (along_identity_regular _)

section ArbitrarySource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]

-- The source may be infinite-dimensional and need only have C¹ manifold structure.
example (f : C^1⟮J, M; I, ℝ⟯) (hf : ContMDiff J I 3 f) :
    ContMDiffCovariantDerivative (lineConnection.pullback f) 2 :=
  lineConnection.contMDiffCovariantDerivative_pullback f hf (by simp)

end ArbitrarySource

end PullbackRegularityRegression
