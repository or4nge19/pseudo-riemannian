/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Spray
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.InteriorBoundary
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.LocalFlow
public import PseudoRiemannian.ToMathlib.Topology.FiberBundle.T2

/-!
# Local geodesic flow on the tangent bundle

For a `C^n` connection, `1 ≤ n`, on a boundaryless Hausdorff `C^{n+2}` manifold, the geodesic
spray has a local flow near each `v₀ ∈ TM`
(`CovariantDerivative.exists_contMDiff_geodesicSpray_flow`): a map `F : ℝ × TM → TM`, `C^n`
everywhere, with `F (0, v) = v`, whose orbits through a neighbourhood of `v₀` are integral curves
of the geodesic spray on `(-ε, ε)`. Each such orbit is the velocity of its projection. No
completeness is assumed.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] {n : ℕ∞} [IsManifold I 2 M] [IsManifold I (n + 2) M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov n]

/-- The local geodesic flow on `TM`, jointly `C^n` in time and initial velocity. Each orbit is
the velocity of its projection on the whole flow interval. -/
theorem exists_contMDiff_geodesicSpray_flow (hn : 1 ≤ n) (v₀ : TangentBundle I M) :
    ∃ ε > (0 : ℝ), ∃ U : Set (TangentBundle I M), IsOpen U ∧ v₀ ∈ U ∧
      ∃ F : ℝ × TangentBundle I M → TangentBundle I M,
        ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent n F ∧ (∀ v, F (0, v) = v) ∧
        (∀ v ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, v)) cov.geodesicSpray (Ioo (-ε) ε)) ∧
        ∀ v ∈ U, ∀ t ∈ Ioo (-ε) ε,
          velocity I (fun s ↦ (F (s, v)).proj) t = F (t, v) := by
  have hle : (n : ℕ∞ω) + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le hle
  have : IsManifold I n M := IsManifold.of_le (le_self_add.trans hle)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  have hs := cov.contMDiff_geodesicSpray (n := n) (by simp)
  obtain ⟨ε, hε, U, hU, hv₀, F, hF, hF₀, hFc⟩ :=
    exists_contMDiff_isMIntegralCurveOn hn (Eventually.of_forall hs) (x₀ := v₀)
  refine ⟨ε, hε, U, hU, hv₀, F, hF, hF₀, hFc, fun v hv t ht ↦ ?_⟩
  exact (cov.velocity_proj_eventuallyEq
    ((hFc v hv).isMIntegralCurveAt (isOpen_Ioo.mem_nhds ht))).self_of_nhds

@[deprecated (since := "2026-12-12")] alias exists_contMDiff_geodVF_flow :=
  exists_contMDiff_geodesicSpray_flow

end CovariantDerivative
