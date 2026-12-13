/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackWithin.Torsion
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Variation

/-!
# Variations through geodesics

Let `∇` be a `C¹` connection on the tangent bundle and `Φ s`, for `s` near `s₀`, integral curves
of its geodesic spray on a common interval `[a, b]`, differentiable in `s`; for instance the
maximal integral curves through a `C¹` family of tangent vectors whose maximal geodesics reach
`[a, b]`. Their projections form a variation `x(s, t)` through geodesics, with longitudinal
velocity `T = x_t` and variation field `J = x_s`. The variation is only `C¹` in `s`, since the
spray is only `C¹`, so `x_{st}` and `x_{ts}` need not exist as second derivatives of a `C²` map.
Nevertheless `J` is differentiable along each geodesic, `T` is differentiable along each
transverse curve, and their derivatives agree in a chart, by the variational equation of the
spray (`CovariantDerivative.exists_hasDerivWithinAt_variation`). For a torsion-free connection
this is O'Neill's Proposition 4.44 (1), `D_t J = D_s T`, for this variation
(`CovariantDerivative.covDerivWithin_variation_eq`): the identity that the Gauss lemma and the
Jacobi equation rest on, here for a `C¹` connection, at the ends of `[a, b]` and with geodesics
that may run along the boundary.

The exponential map is `C^n` within its domain at each of its points for a `C^n` connection,
`1 ≤ n`, corners included (`CovariantDerivative.contMDiffWithinAt_exp`), and `exp_p` is `C^n` at
every interior point of its domain (`CovariantDerivative.contMDiffAt_expAt`).

## Main statements

* `CovariantDerivative.fst_writtenInExtChartAt_geodesicSpray`: the spray is second order in every
  chart of `TM`.
* `CovariantDerivative.contMDiffWithinAt_exp`, `CovariantDerivative.contMDiffAt_expAt`:
  regularity of `exp` on its domain, corners included.
* `CovariantDerivative.exists_hasDerivWithinAt_variation`: the mixed partial
  derivatives of a variation through geodesics agree in a chart.
* `CovariantDerivative.mdifferentiableWithinAt_velocity_variation`: the variation field is
  differentiable along the geodesics.
* `CovariantDerivative.covDerivWithin_variation_eq`: **`D_t J = D_s T`** (O'Neill,
  Proposition 4.44 (1)) for a variation through geodesics of a `C¹` torsion-free connection.

## Implementation notes

`CovariantDerivative.pullbackWithin_mfderivWithin_comm` asks the variation to be `C²`; a `C¹`
spray gives only `C¹` dependence on the initial vector, so it does not apply here. The
coordinate identity `∂_t (∂_s x) = ∂_s (∂_t x)` is read instead off the variational equation of
the spray in a chart of `TM` (`IsMIntegralCurveOn.exists_hasFDerivAt_extChartAt_variational`),
whose first component is `(δx, δv) ↦ δv` because the spray is second order. Beats O'Neill
(smooth variations of smooth metrics, open rectangles) and TauCeti (`C^∞` Riemannian) by asking
a `C¹` connection, any signature or none, and allowing corners.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 4.44.
-/

public section

open Bundle Set Filter Function
open scoped Manifold Topology ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-! ### The spray in a chart of the tangent bundle -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The spray is second order in every chart of `TM`**: its base component at the chart point
`z` is the fibre coordinate `z.2`. -/
theorem fst_writtenInExtChartAt_geodesicSpray (ξ₀ : TangentBundle I M) {z : E × E}
    (hz : z ∈ (extChartAt I.tangent ξ₀).target) :
    (VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray z).1 = z.2 := by
  set ψ := extChartAt I.tangent ξ₀ with hψ
  set ζ := ψ.symm z with hζ
  have hζs : ζ ∈ ψ.source := ψ.map_target hz
  have hζc : ζ ∈ (chartAt (ModelProd H E) ξ₀).source := by
    rwa [← extChartAt_source (I := I.tangent)]
  have hb : ζ.proj ∈ (chartAt H ξ₀.proj).source :=
    (TangentBundle.mem_chart_source_iff ζ ξ₀).1 hζc
  -- the chart field is the chart derivative of the spray
  have h1 : VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray z =
      mfderiv I.tangent 𝓘(ℝ, E × E) ψ ζ (cov.geodesicSpray ζ) := by
    rw [hψ, (hasMFDerivAt_extChartAt hζc).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hζc]
    rfl
  -- the base component of the chart is the base chart of the projection
  have hev : Prod.fst ∘ ψ =ᶠ[𝓝 ζ] extChartAt I ξ₀.proj ∘ π E (TangentSpace I : M → Type _) := by
    filter_upwards [(isOpen_extChartAt_source ξ₀).mem_nhds hζs] with ζ' hζ'
    have hb' : ζ'.proj ∈ (chartAt H ξ₀.proj).source := (TangentBundle.mem_chart_source_iff ζ' ξ₀).1
      (by rwa [← extChartAt_source (I := I.tangent)])
    exact congrArg Prod.fst (extChartAt_totalSpace_apply (IB := I) (p := ξ₀) (x := ζ') hb')
  have hfst : HasMFDerivAt I.tangent 𝓘(ℝ, E) (Prod.fst ∘ ψ) ζ
      ((ContinuousLinearMap.fst ℝ E E).comp (mfderiv I.tangent 𝓘(ℝ, E × E) ψ ζ)) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_fst (p := ψ ζ))).comp ζ
      (mdifferentiableAt_extChartAt hζc).hasMFDerivAt
  have hproj : HasMFDerivAt I.tangent 𝓘(ℝ, E) (Prod.fst ∘ ψ) ζ
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I ξ₀.proj) ζ.proj).comp
        (ContinuousLinearMap.fst ℝ E E)) :=
    ((mdifferentiableAt_extChartAt hb).hasMFDerivAt.comp ζ
      (Bundle.hasMFDerivAt_proj (IB := I) ζ)).congr_of_eventuallyEq hev
  have h2 : (mfderiv I.tangent 𝓘(ℝ, E × E) ψ ζ (cov.geodesicSpray ζ)).1 =
      mfderiv I 𝓘(ℝ, E) (extChartAt I ξ₀.proj) ζ.proj ζ.2 :=
    DFunLike.congr_fun (hfst.mfderiv.symm.trans hproj.mfderiv) (cov.geodesicSpray ζ)
  rw [h1, h2, VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hb,
    (trivializationAt E (TangentSpace I) ξ₀.proj).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hb, ← extChartAt_totalSpace_apply_snd (IB := I) ξ₀ ζ, hζ, ψ.right_inv hz]

variable [ContMDiffCovariantDerivative cov 1]

/-- The derivative within the model range of the spray in a chart of `TM`, at the chart point of
its centre, has base component `(δx, δv) ↦ δv`: the variational equation of a second-order field. -/
theorem fst_fderivWithin_writtenInExtChartAt_geodesicSpray (ξ₀ : TangentBundle I M) (z : E × E) :
    (fderivWithin ℝ (VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray)
      (range I.tangent) (extChartAt I.tangent ξ₀ ξ₀) z).1 = z.2 := by
  have hx₀ := (extChartAt I.tangent ξ₀).map_source (mem_extChartAt_source ξ₀)
  have hF : DifferentiableWithinAt ℝ (VectorField.writtenInExtChartAt I.tangent ξ₀
      cov.geodesicSpray) (range I.tangent) (extChartAt I.tangent ξ₀ ξ₀) :=
    (VectorField.contDiffWithinAt_writtenInExtChartAt (n := 1)
      (cov.contMDiff_geodesicSpray_one ξ₀)).differentiableWithinAt one_ne_zero
  have h1 : HasFDerivWithinAt
      (Prod.fst ∘ VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray)
      ((ContinuousLinearMap.fst ℝ E E).comp (fderivWithin ℝ (VectorField.writtenInExtChartAt
        I.tangent ξ₀ cov.geodesicSpray) (range I.tangent) (extChartAt I.tangent ξ₀ ξ₀)))
      (range I.tangent) (extChartAt I.tangent ξ₀ ξ₀) :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasFDerivWithinAt _ hF.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt
      (Prod.fst ∘ VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray)
      (ContinuousLinearMap.snd ℝ E E) (range I.tangent) (extChartAt I.tangent ξ₀ ξ₀) :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (eventually_of_mem (extChartAt_target_mem_nhdsWithin ξ₀) fun _ hz ↦
        fst_writtenInExtChartAt_geodesicSpray ξ₀ hz)
      (fst_writtenInExtChartAt_geodesicSpray ξ₀ hx₀)
  exact congrArg (fun L ↦ L z)
    ((I.tangent.uniqueDiffOn _ (extChartAt_target_subset_range ξ₀ hx₀)).eq h1 h2)

/-! ### The exponential map on its domain -/

omit [ContMDiffCovariantDerivative cov 1] in
variable (cov) in
/-- **`exp` is `C^n` within its domain** at every point of it, for a `C^n` connection on a
`C^{n+2}` manifold, `1 ≤ n`, corners included: the time-one map of the flow of the spray, by the
dependence of maximal integral curves on their initial point. -/
theorem contMDiffWithinAt_exp {n : ℕ∞} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hn : 1 ≤ n) {v : TangentBundle I M}
    (hv : v ∈ cov.expDomain) : ContMDiffWithinAt I.tangent I n cov.exp cov.expDomain v := by
  have hle : (n : ℕ∞ω) + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I n M := IsManifold.of_le (le_self_add.trans hle)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt.comp_contMDiffWithinAt v
    (contMDiffWithinAt_id.maximalIntegralCurve hn (cov.contMDiff_geodesicSpray (n := n) (by simp))
      hv (eventually_nhdsWithin_of_forall fun _ hw ↦ hw))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The inclusion of the tangent space at `p` into `TM` is smooth. -/
theorem _root_.TangentBundle.contMDiff_mk (p : M) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) I.tangent n (fun u : E ↦ (⟨p, u⟩ : TangentBundle I M)) := fun u ↦ by
  rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_const, contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    TangentBundle.trivializationAt_self_snd (⟨p, w⟩ : TangentBundle I M))⟩

omit [ContMDiffCovariantDerivative cov 1] in
variable (cov) in
/-- **`exp_p` is `C^n` at every interior point of its domain**, for a `C^n` connection on a
`C^{n+2}` manifold, `1 ≤ n`, corners included. -/
theorem contMDiffAt_expAt {n : ℕ∞} [IsManifold I (n + 2) M] [ContMDiffCovariantDerivative cov n]
    (hn : 1 ≤ n) {p : M} {v : E} (hv : v ∈ interior (cov.expDomainAt p)) :
    ContMDiffAt 𝓘(ℝ, E) I n (fun u : E ↦ cov.expAt p u) v :=
  ((cov.contMDiffWithinAt_exp hn (interior_subset hv : v ∈ cov.expDomainAt p)).comp v
    (TangentBundle.contMDiff_mk p).contMDiffAt.contMDiffWithinAt
    fun u hu ↦ (interior_subset hu : u ∈ cov.expDomainAt p)).contMDiffAt
      (isOpen_interior.mem_nhds hv)

/-! ### Variations through geodesics -/

variable {Φ : ℝ → ℝ → TangentBundle I M} {s₀ a b t : ℝ}

/-- **The mixed partial derivatives of a variation through geodesics agree in a chart.** Let
`Φ s`, for `s` near `s₀`, be integral curves of the spray on `[a, b]`, differentiable in `s` at
`s₀`, and `x(s, τ)` their projections. In the frame at `x(s₀, t)`, the coordinates of the
variation field `J(τ) = x_s(s₀, τ)` along the geodesic have a derivative within `[a, b]` at `t`,
and the coordinates of the velocity `x_t(s, t)` along the transverse curve have the same derivative
at `s₀`: `∂_t ∂_s x = ∂_s ∂_t x` in the chart, for a variation that is only `C¹`. -/
theorem exists_hasDerivWithinAt_variation
    (hΦ : ∀ᶠ s in 𝓝 s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) s₀)
    (ht : t ∈ Icc a b) :
    ∃ d : E,
      HasDerivWithinAt (fun τ ↦
        (trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt ℝ
          (Φ s₀ τ).proj (mfderiv 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) s₀
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1))) d (Icc a b) t ∧
      HasDerivAt (fun s ↦
        (trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt ℝ
          (Φ s t).proj (Φ s t).2) d s₀ := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  obtain ⟨Z, hZ, hZ'⟩ := IsMIntegralCurveOn.exists_hasFDerivAt_extChartAt_variational
    cov.contMDiff_geodesicSpray_one hΦ hd ht
  have hΦ₀ : IsMIntegralCurveOn (Φ s₀) cov.geodesicSpray (Icc a b) := hΦ.self_of_nhds
  -- the chart of `TM` at `Φ s₀ t` reads the base point and the frame coordinates
  have hsnd (ζ : TangentBundle I M) (hζ : ζ.proj ∈ (chartAt H (Φ s₀ t).proj).source) :
      (extChartAt I.tangent (Φ s₀ t) ζ).2 =
        (trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt ℝ ζ.proj
          ζ.2 :=
    (extChartAt_totalSpace_apply_snd (IB := I) (Φ s₀ t) ζ).trans
      ((trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hζ ζ.2).symm
  have hfst (ζ : TangentBundle I M) (hζ : ζ.proj ∈ (chartAt H (Φ s₀ t).proj).source) :
      (extChartAt I.tangent (Φ s₀ t) ζ).1 = extChartAt I (Φ s₀ t).proj ζ.proj :=
    congrArg Prod.fst (extChartAt_totalSpace_apply (IB := I) (p := Φ s₀ t) (x := ζ) hζ)
  -- transverse points near a point of the chart stay in the chart
  have hnear (τ : ℝ) (hτ : τ ∈ Icc a b)
      (hτq : (Φ s₀ τ).proj ∈ (chartAt H (Φ s₀ t).proj).source) :
      ∀ᶠ s in 𝓝 s₀, (Φ s τ).proj ∈ (chartAt H (Φ s₀ t).proj).source :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt.comp
      (hd τ hτ).continuousAt).preimage_mem_nhds
        ((chartAt H (Φ s₀ t).proj).open_source.mem_nhds hτq)
  -- the coordinates of the variation field are the base components of `Z`
  have hread (τ : ℝ) (hτ : τ ∈ Icc a b)
      (hτq : (Φ s₀ τ).proj ∈ (chartAt H (Φ s₀ t).proj).source)
      (hτZ : HasFDerivAt (fun s ↦ extChartAt I.tangent (Φ s₀ t) (Φ s τ)) (Z τ) s₀) :
      (trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt ℝ
        (Φ s₀ τ).proj (mfderiv 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) s₀
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)) = (Z τ 1).1 := by
    have hX : MDifferentiableAt 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) s₀ :=
      (Bundle.hasMFDerivAt_proj (IB := I) (Φ s₀ τ)).mdifferentiableAt.comp s₀ (hd τ hτ)
    have hev : (extChartAt I (Φ s₀ t).proj ∘ fun s ↦ (Φ s τ).proj) =ᶠ[𝓝 s₀]
        fun s ↦ (extChartAt I.tangent (Φ s₀ t) (Φ s τ)).1 := by
      filter_upwards [hnear τ hτ hτq] with s hs
      exact (hfst (Φ s τ) hs).symm
    have h1 := Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderivWithin
      (f := fun s ↦ (Φ s τ).proj) (y := s₀) (p := (Φ s₀ t).proj) (s := univ) hτq
      hX.mdifferentiableWithinAt (uniqueMDiffWithinAt_univ _)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
    rw [mfderivWithin_univ, mvfderivWithin_eq_fderivWithin, fderivWithin_univ,
      (hτZ.fst.congr_of_eventuallyEq hev).fderiv] at h1
    exact h1
  refine ⟨(Z t 1).2, ?_, ?_⟩
  · have hd1 : HasDerivWithinAt (fun τ ↦ (Z τ 1).1) (Z t 1).2 (Icc a b) t := by
      have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hZ' 1)
      rwa [ContinuousLinearMap.coe_fst', fst_fderivWithin_writtenInExtChartAt_geodesicSpray] at h
    have hcont : ∀ᶠ τ in 𝓝[Icc a b] t, (Φ s₀ τ).proj ∈ (chartAt H (Φ s₀ t).proj).source :=
      ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
        |>.comp_continuousWithinAt (hΦ₀.continuousWithinAt ht)).preimage_mem_nhdsWithin
          ((chartAt H (Φ s₀ t).proj).open_source.mem_nhds (mem_chart_source H _))
    refine hd1.congr_of_eventuallyEq ?_ (hread t ht (mem_chart_source H _)
      (hZ.self_of_nhdsWithin ht))
    filter_upwards [hZ, hcont, self_mem_nhdsWithin] with τ hτZ hτq hτ
    exact hread τ hτ hτq hτZ
  · refine (hZ.self_of_nhdsWithin ht).snd.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hnear t ht (mem_chart_source H _)] with s hs
    exact (hsnd (Φ s t) hs).symm

/-- **The variation field is differentiable along the geodesics**: for a variation through
geodesics as in `exists_hasDerivWithinAt_variation`, `τ ↦ x_s(s₀, τ)` is differentiable within
`[a, b]` as a curve in `TM`. -/
theorem mdifferentiableWithinAt_velocity_variation
    (hΦ : ∀ᶠ s in 𝓝 s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) s₀)
    (ht : t ∈ Icc a b) :
    MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun τ ↦ velocity I (fun s ↦ (Φ s τ).proj) s₀)
      (Icc a b) t := by
  obtain ⟨d, hJ, -⟩ := exists_hasDerivWithinAt_variation hΦ hd ht
  exact (Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt
    (f := fun τ ↦ (Φ s₀ τ).proj) (σ := fun τ ↦ mfderiv 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) s₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1))).2
    ⟨(hΦ.self_of_nhds.hasMFDerivWithinAt_proj ht).mdifferentiableWithinAt,
      mdifferentiableWithinAt_iff_differentiableWithinAt.2 hJ.differentiableWithinAt⟩

/-- **`D_t J = D_s T`** (O'Neill, Proposition 4.44 (1)) for a variation through geodesics of a
`C¹` torsion-free connection: let `Φ s`, for `s` near `s₀`, be integral curves of the spray on
`[a, b]`, `a < b`, differentiable in `s` at `s₀`, with projections `x(s, τ)`. The covariant
derivative within `[a, b]` along `x(s₀, ·)` of the variation field `J = x_s(s₀, ·)` is the
covariant derivative along `x(·, t)` of the velocity `T = x_t(·, t)`, at the ends of `[a, b]` as
well. The variation is only `C¹`. -/
theorem covDerivWithin_variation_eq (hcov : cov.torsion = 0)
    (hΦ : ∀ᶠ s in 𝓝 s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) s₀)
    (hab : a < b) (ht : t ∈ Icc a b) :
    cov.covDerivWithin (fun τ ↦ (Φ s₀ τ).proj) (Icc a b)
        (fun τ ↦ mfderiv 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) s₀
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)) t =
      cov.covDerivWithin (fun s ↦ (Φ s t).proj) univ (fun s ↦ (Φ s t).2) s₀ := by
  obtain ⟨d, hJ, hT⟩ := exists_hasDerivWithinAt_variation hΦ hd ht
  have hU : UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hab t ht
  have hvel : mfderivWithin 𝓘(ℝ) I (fun τ ↦ (Φ s₀ τ).proj) (Icc a b) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = (Φ s₀ t).2 := by
    rw [(hΦ.self_of_nhds.hasMFDerivWithinAt_proj ht).mfderivWithin hU.uniqueMDiffWithinAt]
    exact one_smul ℝ _
  have hJm : mvfderivWithin 𝓘(ℝ) (fun τ ↦
      (trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt ℝ
        (Φ s₀ τ).proj (mfderiv 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) s₀
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1))) (Icc a b) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = d := by
    rw [mvfderivWithin_eq_fderivWithin]
    exact hJ.derivWithin hU
  have hTm : mvfderivWithin 𝓘(ℝ) (fun s ↦
      (trivializationAt E (TangentSpace I) (Φ s₀ t).proj).continuousLinearMapAt ℝ
        (Φ s t).proj (Φ s t).2) univ s₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1) = d := by
    rw [mvfderivWithin_eq_fderivWithin, fderivWithin_univ]
    exact hT.deriv
  rw [covDerivWithin_def, covDerivWithin_def, pullbackWithin_eq_localConnectionForm,
    pullbackWithin_eq_localConnectionForm, add_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hvel, hJm, hTm, mfderivWithin_univ,
    localConnectionForm_comm cov hcov (mem_chart_source H _)]

end CovariantDerivative
