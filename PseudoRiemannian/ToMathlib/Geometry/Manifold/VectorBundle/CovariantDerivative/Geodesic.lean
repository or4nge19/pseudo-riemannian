/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Acceleration
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinates
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Geodesics of a connection

A geodesic of a connection `∇` on the tangent bundle is a curve of zero acceleration,
`cov.acceleration γ t = 0` (O'Neill, Chapter 3, "Geodesics"): the covariant derivative of the
actual velocity in the native pullback bundle. In the chart `φ = extChartAt I x₀` this is the
second-order system `(φ ∘ γ)'' + Γ((φ ∘ γ)', (φ ∘ γ)') = 0` with the connection coefficients
`Γ = cov.connectionCoeff x₀` (O'Neill, Corollary 3.21, for any connection; for a Levi-Civita
connection `Γ` is the Christoffel symbols of the metric,
`IsLeviCivitaConnection.acceleration_eq_zero_iff`). For a `C¹` connection on a `C³` boundaryless
manifold the system has a `C¹` right-hand side, so Picard–Lindelöf gives local existence
(O'Neill, Lemma 3.22) and Grönwall gives uniqueness of the velocity on every connected open
parameter domain (O'Neill, Lemma 3.23). No metric enters: these are statements about every
connection on the tangent bundle, and pseudo-Riemannian geodesics, of any causal character, are the
case of a Levi-Civita connection. Constancy of `⟪γ', γ'⟫` and of Killing momenta along geodesics is
`Mathlib/Geometry/Manifold/PseudoRiemannian/FirstIntegrals.lean`.

The curve type of `CovariantDerivative.acceleration` is a globally `C¹` map `ℝ → M`, while the
solution of the geodesic system lives on a short interval; the existence theorem extends it by a
smooth reparametrization that is the identity near the initial time
(`Real.exists_contDiff_eqOn_id_mapsTo_Ioo`), so the produced curve is `C²` on `ℝ` and has zero
acceleration on an interval around the initial time.

## Main statements

* `continuousLinearMapAt_velocity`, `symmL_deriv_eq_velocity`, `trivializationAt_velocity_snd`,
  `velocity_eq_mk_symmL`: velocity in a chart.
* `CovariantDerivative.continuousLinearMapAt_acceleration`: **the acceleration in a chart**,
  `(φ ∘ γ)'' + Γ((φ ∘ γ)', (φ ∘ γ)')`; `acceleration_eq_zero_iff` is the geodesic equation
  (O'Neill, Corollary 3.21).
* `CovariantDerivative.exists_acceleration_eq_zero`: **local existence** of a geodesic with given
  initial velocity (O'Neill, Lemma 3.22).
* `CovariantDerivative.velocity_eventuallyEq_of_acceleration_eq_zero`,
  `velocity_eqOn_of_acceleration_eq_zero`, `eqOn_of_acceleration_eq_zero`: **uniqueness**: two
  geodesics with the same velocity at one parameter agree, with their velocities, on every
  connected open parameter domain where both are geodesics (O'Neill, Lemmas 3.22 and 3.23).
* `CovariantDerivative.acceleration_comp_affine`, `acceleration_const`: affine reparametrizations
  of geodesics and constant curves are geodesics.
* `CovariantDerivative.hasDerivAt_extChartAt_of_acceleration_eq_zero`,
  `exists_acceleration_eq_zero_of_hasDerivAt`: **geodesics are the integral curves of the spray**
  `(z, w) ↦ (w, -Γ(z)(w, w))` in a chart, in both directions.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3, Corollary 3.21 and Lemmas 3.22, 3.23.
-/

open Bundle Set Filter Metric NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

/-! ### A smooth reparametrization that is the identity near `0` -/

namespace Real

public section

/-- For `δ > 0` there is a smooth map of `ℝ` into `(-δ, δ)` that is the identity on
`[-δ / 2, δ / 2]`: `s ↦ s ψ(s)` for a bump function `ψ` that is `1` on `[-δ / 2, δ / 2]` and
supported in `(-3δ / 4, 3δ / 4)`. -/
theorem exists_contDiff_eqOn_id_mapsTo_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ EqOn h id (Icc (-(δ / 2)) (δ / 2)) ∧
      ∀ s, h s ∈ Ioo (-δ) δ := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, by positivity, by linarith⟩
  refine ⟨fun s ↦ s * ψ s, contDiff_id.mul ψ.contDiff, fun s hs ↦ ?_, fun s ↦ ?_⟩
  · have hs' : s ∈ closedBall (0 : ℝ) ψ.rIn := by
      rw [Real.closedBall_eq_Icc]
      simpa using hs
    simp [ψ.one_of_mem_closedBall hs']
  · by_cases hs : s ∈ ball (0 : ℝ) ψ.rOut
    · rw [Real.ball_eq_Ioo] at hs
      have h0 := ψ.nonneg (x := s)
      have h1 := ψ.le_one (x := s)
      simp only [zero_sub, zero_add, ψ] at hs
      constructor <;> nlinarith [hs.1, hs.2]
    · have : ψ s = 0 := by
        rw [← Function.notMem_support, ψ.support_eq]
        exact hs
      simp [this, hδ]

end

end Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Velocity and acceleration in a chart -/

public section

omit [FiniteDimensional ℝ E] in
/-- **Velocity in a chart**: its readout in the tangent frame at `x₀` is the derivative of the
chart representative of the curve. -/
theorem continuousLinearMapAt_velocity [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t) (velocity I γ t).2 =
      deriv (extChartAt I x₀ ∘ γ) t := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt ht]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t)
    (mfderiv 𝓘(ℝ) I γ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1)) = _
  rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp t (mdifferentiableAt_extChartAt ht) hγ,
    mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The coordinate velocity, carried back by the tangent frame, is the velocity. -/
theorem symmL_deriv_eq_velocity [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) (deriv (extChartAt I x₀ ∘ γ) t) =
      (velocity I γ t).2 :=
  (congrArg ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t))
    (continuousLinearMapAt_velocity ht hγ).symm).trans
      (Trivialization.symmL_continuousLinearMapAt _ (by simpa using ht) _)

omit [FiniteDimensional ℝ E] in
/-- The frame readout of the velocity, as a point of the tangent bundle, is the coordinate
velocity. -/
theorem trivializationAt_velocity_snd [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    ((trivializationAt E (TangentSpace I) x₀) (velocity I γ t)).2 =
      deriv (extChartAt I x₀ ∘ γ) t :=
  ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_apply_of_mem ℝ
    (by simpa using ht) _).symm.trans (continuousLinearMapAt_velocity ht hγ)

omit [FiniteDimensional ℝ E] in
/-- Velocity in a chart, as a point of the tangent bundle. -/
theorem velocity_eq_mk_symmL [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    velocity I γ t = ⟨γ t, (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t)
      (deriv (extChartAt I x₀ ∘ γ) t)⟩ := by
  rw [symmL_deriv_eq_velocity ht hγ]
  rfl

end

namespace CovariantDerivative

section Chart

variable [IsManifold I 2 M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

public section

/-- **The acceleration in a chart**: its readout in the tangent frame at `x₀` is
`(φ ∘ γ)'' + Γ((φ ∘ γ)', (φ ∘ γ)')`, with `Γ` the connection coefficients of `cov` in the chart. -/
theorem continuousLinearMapAt_acceleration (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t)
        (cov.acceleration γ t) =
      deriv (deriv (extChartAt I x₀ ∘ γ)) t +
        cov.connectionCoeff x₀ (extChartAt I x₀ (γ t)) (deriv (extChartAt I x₀ ∘ γ) t)
          (deriv (extChartAt I x₀ ∘ γ) t) := by
  set eT := trivializationAt E (TangentSpace I) x₀
  have hT : γ t ∈ eT.baseSet := by simpa [eT] using ht
  have hd (u : ℝ) : MDiffAt γ u := (γ.contMDiff u).mdifferentiableAt one_ne_zero
  rw [acceleration_eq_localConnectionForm cov γ eT hT hγ, map_add,
    eT.continuousLinearMapAt_symmL hT]
  congr 1
  · refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H x₀).open_source.mem_nhds ht)] with u hu
    exact continuousLinearMapAt_velocity hu (hd u)
  · rw [connectionCoeff_apply cov ht hT, symmL_deriv_eq_velocity ht (hd t)]

/-- **The geodesic equation in a chart** (O'Neill, Corollary 3.21, for any connection): a curve
has zero acceleration at `t` exactly when its chart representative solves
`z'' + Γ(z', z') = 0` there. -/
theorem acceleration_eq_zero_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    cov.acceleration γ t = 0 ↔
      deriv (deriv (extChartAt I x₀ ∘ γ)) t +
        cov.connectionCoeff x₀ (extChartAt I x₀ (γ t)) (deriv (extChartAt I x₀ ∘ γ) t)
          (deriv (extChartAt I x₀ ∘ γ) t) = 0 := by
  have hT : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using ht
  rw [← cov.continuousLinearMapAt_acceleration γ ht hγ]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  rw [← Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hT (cov.acceleration γ t), h,
    map_zero]

/-- **A geodesic is an integral curve of the spray in a chart** (O'Neill, Proposition 3.28, in a
chart): where `γ` is `C²` with zero acceleration, its chart representative `z = φ ∘ γ` and chart
velocity `z'` have derivative `(z', -Γ(z)(z', z'))`, the quadratic spray of the connection
coefficients (`acceleration_eq_zero_iff`). Conversely, solutions of the spray are geodesics
(`exists_acceleration_eq_zero_of_hasDerivAt`). -/
theorem hasDerivAt_extChartAt_of_acceleration_eq_zero (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : cov.acceleration γ t = 0) :
    HasDerivAt (fun u ↦ (extChartAt I x₀ (γ u), deriv (extChartAt I x₀ ∘ γ) u))
      (deriv (extChartAt I x₀ ∘ γ) t, -cov.connectionCoeff x₀ (extChartAt I x₀ (γ t))
        (deriv (extChartAt I x₀ ∘ γ) t) (deriv (extChartAt I x₀ ∘ γ) t)) t := by
  have hz : ContDiffAt ℝ 2 (extChartAt I x₀ ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_extChartAt (n := 2)).contMDiffAt
      ((chartAt H x₀).open_source.mem_nhds ht)).comp t hγ)
  have hdd : DifferentiableAt ℝ (deriv (extChartAt I x₀ ∘ γ)) t :=
    ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have heq := (cov.acceleration_eq_zero_iff γ ht hγ).mp ha
  refine (hz.differentiableAt two_ne_zero).hasDerivAt.prodMk ?_
  convert hdd.hasDerivAt using 1
  exact (eq_neg_of_add_eq_zero_left heq).symm

end

end Chart

/-! ### Local existence -/

section Existence

variable [I.Boundaryless] [T2Space M] [IsManifold I 3 M]

public section

/-- **Local existence of geodesics** (O'Neill, Lemma 3.22): for a `C¹` connection on the tangent
bundle of a `C³` boundaryless manifold and every tangent vector `v`, there is a `C²` curve with
velocity `v` at `t₀` and zero acceleration on an interval around `t₀`. The curve solves the
geodesic system in the chart at the foot of `v` (Picard–Lindelöf for a `C¹` field). -/
theorem exists_acceleration_eq_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (v : TangentBundle I M) (t₀ : ℝ) :
    ∃ γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯, ContMDiff 𝓘(ℝ) I 2 γ ∧ velocity I γ t₀ = v ∧
      ∃ ε > 0, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), cov.acceleration γ t = 0 := by
  obtain ⟨x, w⟩ := v
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  set eT := trivializationAt E (TangentSpace I) x
  set Γ := cov.connectionCoeff x
  have hopen : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hsrc (z : E) (hz : z ∈ (extChartAt I x).target) :
      (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  have hΓ : ContDiffOn ℝ 1 Γ (extChartAt I x).target :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun z hz ↦
      ⟨hz, by simpa [eT] using hsrc z hz⟩
  set z₀ := extChartAt I x x
  set w₀ := eT.continuousLinearMapAt ℝ x w
  have hz₀ : z₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  -- the geodesic system as a first-order system on `E × E`
  let f : E × E → E × E := fun p ↦ (p.2, -(Γ p.1 p.2 p.2))
  have hf : ContDiffAt ℝ 1 f (z₀, w₀) :=
    contDiffAt_snd.prodMk ((((hΓ.contDiffAt (hopen.mem_nhds hz₀)).comp (z₀, w₀)
      contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  -- shrink the interval so that the solution stays in the chart
  have hcont : ContinuousAt α t₀ := (hα t₀ ⟨by linarith, by linarith⟩).continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, (α t).1 ∈ (extChartAt I x).target ∧ t ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    Filter.Eventually.and (show ∀ᶠ t in 𝓝 t₀, (α t).1 ∈ (extChartAt I x).target from
      hcont.fst.preimage_mem_nhds (hopen.mem_nhds (by rw [hα0]; exact hz₀)))
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set J := Ioo (t₀ - δ) (t₀ + δ)
  have hJ (t : ℝ) (ht : t ∈ J) : (α t).1 ∈ (extChartAt I x).target ∧ HasDerivAt α (f (α t)) t := by
    have h := hδs t (by rw [Real.ball_eq_Ioo]; exact ht)
    exact ⟨h.1, hα t h.2⟩
  set z : ℝ → E := fun t ↦ (α t).1
  set w' : ℝ → E := fun t ↦ (α t).2
  have hzd (t : ℝ) (ht : t ∈ J) : HasDerivAt z (w' t) t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hJ t ht).2
  have hwd (t : ℝ) (ht : t ∈ J) : HasDerivAt w' (-(Γ (z t) (w' t) (w' t))) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hJ t ht).2
  have hzc : ContinuousOn z J := fun t ht ↦ (hzd t ht).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w' J := fun t ht ↦ (hwd t ht).continuousAt.continuousWithinAt
  have hw1 : ContDiffOn ℝ 1 w' J := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hwd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ fun t ht ↦ (hwd t ht).deriv
    exact (((hΓ.continuousOn.comp hzc fun t ht ↦ (hJ t ht).1).clm_apply hwc).clm_apply hwc).neg
  have hz2 : ContDiffOn ℝ 2 z J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hzd t ht).differentiableAt.differentiableWithinAt, by simp,
      hw1.congr fun t ht ↦ (hzd t ht).deriv⟩
  -- extend by a reparametrization that is the identity near `t₀`
  obtain ⟨h, hh, hhid, hhJ⟩ := Real.exists_contDiff_eqOn_id_mapsTo_Ioo hδ
  set ρ : ℝ → ℝ := fun t ↦ t₀ + h (t - t₀)
  have hρJ (t : ℝ) : ρ t ∈ J := by
    have := hhJ (t - t₀)
    exact ⟨by simp only [ρ]; linarith [this.1], by simp only [ρ]; linarith [this.2]⟩
  have hρ : ContDiff ℝ 2 ρ :=
    contDiff_const.add ((hh.of_le (by norm_cast)).comp (contDiff_id.sub contDiff_const))
  have hzρ : ContDiff ℝ 2 (z ∘ ρ) := hz2.comp_contDiff hρ hρJ
  have hzρT (t : ℝ) : (z ∘ ρ) t ∈ (extChartAt I x).target := (hJ _ (hρJ t)).1
  have hγ : ContMDiff 𝓘(ℝ) I 2 ((extChartAt I x).symm ∘ (z ∘ ρ)) :=
    (contMDiffOn_extChartAt_symm (n := 2) x).comp_contMDiff hzρ.contMDiff hzρT
  let γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯ := ⟨(extChartAt I x).symm ∘ (z ∘ ρ), hγ.of_le one_le_two⟩
  have hγs (t : ℝ) : γ t ∈ (chartAt H x).source := hsrc _ (hzρT t)
  -- near the interval `|t - t₀| < δ / 2`, the curve is the solution read through the chart
  have hloc (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      extChartAt I x ∘ γ =ᶠ[𝓝 t] z := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hρu : ρ u = u := by
      have := hhid (show u - t₀ ∈ Icc (-(δ / 2)) (δ / 2) from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      simp only [ρ, this, id]
      ring
    change extChartAt I x ((extChartAt I x).symm (z (ρ u))) = z u
    rw [(extChartAt I x).right_inv (show z (ρ u) ∈ (extChartAt I x).target from hzρT u), hρu]
  have hJ' (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) : t ∈ J :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd1 (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      deriv (extChartAt I x ∘ γ) t = w' t :=
    ((hloc t ht).deriv_eq).trans (hzd t (hJ' t ht)).deriv
  have hd2 (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      deriv (deriv (extChartAt I x ∘ γ)) t = -(Γ (z t) (w' t) (w' t)) := by
    have hdev : deriv (extChartAt I x ∘ γ) =ᶠ[𝓝 t] w' := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hd1 u hu
    exact hdev.deriv_eq.trans (hwd t (hJ' t ht)).deriv
  have ht₀ : t₀ ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2) := ⟨by linarith, by linarith⟩
  refine ⟨γ, hγ, ?_, δ / 2, by positivity, fun t ht ↦ ?_⟩
  · have hρ0 : ρ t₀ = t₀ := by
      have := hhid (show (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) from ⟨by linarith, by linarith⟩)
      simp only [ρ, sub_self, this, id, add_zero]
    have hx : γ t₀ = x := by
      change (extChartAt I x).symm (z (ρ t₀)) = x
      rw [hρ0]
      simp only [z, hα0]
      exact (extChartAt I x).left_inv (mem_extChartAt_source x)
    rw [velocity_eq_mk_symmL (hγs t₀) ((hγ t₀).mdifferentiableAt two_ne_zero), hd1 t₀ ht₀]
    simp only [w', hα0]
    rw [hx, eT.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' x)]
  · have hzt : extChartAt I x (γ t) = z t := (hloc t ht).eq_of_nhds
    rw [cov.acceleration_eq_zero_iff γ (hγs t) (hγ t), hd2 t ht, hd1 t ht, hzt]
    exact neg_add_cancel _

end

end Existence

/-! ### Uniqueness -/

section Uniqueness

variable [I.Boundaryless] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

/-- **Local uniqueness of geodesics** (O'Neill, Lemma 3.22): two curves of zero acceleration near
`t₀` with the same velocity at `t₀` have the same velocity near `t₀`. In the chart at the common
foot point both solve the geodesic system, whose right-hand side is `C¹`, hence Lipschitz. -/
theorem velocity_eventuallyEq_of_acceleration_eq_zero {α β : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {t₀ : ℝ}
    (hα : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) I 2 α t ∧ cov.acceleration α t = 0)
    (hβ : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) I 2 β t ∧ cov.acceleration β t = 0)
    (h : velocity I α t₀ = velocity I β t₀) :
    velocity I α =ᶠ[𝓝 t₀] velocity I β := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  set x := α t₀
  have hβx : β t₀ = x := (congrArg Bundle.TotalSpace.proj h).symm
  set Γ := cov.connectionCoeff x
  have hopen : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hΓ : ContDiffOn ℝ 1 Γ (extChartAt I x).target :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun z hz ↦
      ⟨hz, by simpa using (extChartAt I x).map_target hz⟩
  let f : E × E → E × E := fun p ↦ (p.2, -(Γ p.1 p.2 p.2))
  -- the first-order system satisfied by a geodesic in the chart
  have hsys (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ0 : γ t₀ = x)
      (hγ : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) I 2 γ t ∧ cov.acceleration γ t = 0) :
      ∀ᶠ t in 𝓝 t₀, γ t ∈ (chartAt H x).source ∧
        HasDerivAt (fun u ↦ (extChartAt I x (γ u), deriv (extChartAt I x ∘ γ) u))
          (f (extChartAt I x (γ t), deriv (extChartAt I x ∘ γ) t)) t := by
    have hsrc : ∀ᶠ t in 𝓝 t₀, γ t ∈ (chartAt H x).source :=
      γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H x).open_source.mem_nhds (by rw [hγ0]; exact mem_chart_source H x))
    filter_upwards [hsrc, hγ] with t ht htγ
    refine ⟨ht, ?_⟩
    have hz : ContDiffAt ℝ 2 (extChartAt I x ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_extChartAt (n := 2)).contMDiffAt
        ((chartAt H x).open_source.mem_nhds ht)).comp t htγ.1)
    have hdd : DifferentiableAt ℝ (deriv (extChartAt I x ∘ γ)) t :=
      ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    have heq := (cov.acceleration_eq_zero_iff γ ht htγ.1).mp htγ.2
    refine (hz.differentiableAt two_ne_zero).hasDerivAt.prodMk ?_
    convert hdd.hasDerivAt using 1
    exact (eq_neg_of_add_eq_zero_left heq).symm
  obtain ⟨K, S, hS, hK⟩ := (show ContDiffAt ℝ 1 f
      (extChartAt I x x, deriv (extChartAt I x ∘ α) t₀) from
    contDiffAt_snd.prodMk ((((hΓ.contDiffAt (hopen.mem_nhds (mem_extChartAt_target x))).comp
      (extChartAt I x x, deriv (extChartAt I x ∘ α) t₀) contDiffAt_fst).clm_apply
        contDiffAt_snd).clm_apply contDiffAt_snd).neg).exists_lipschitzOnWith
  have hd0 : deriv (extChartAt I x ∘ α) t₀ = deriv (extChartAt I x ∘ β) t₀ := by
    have hαd := (α.contMDiff t₀).mdifferentiableAt one_ne_zero
    have hβd := (β.contMDiff t₀).mdifferentiableAt one_ne_zero
    rw [← trivializationAt_velocity_snd (γ := α) (mem_chart_source H x) hαd,
      ← trivializationAt_velocity_snd (γ := β) (hβx ▸ mem_chart_source H x) hβd, h]
  have hpα := hsys α rfl hα
  have hpβ := hsys β hβx hβ
  have hcα : ContinuousAt (fun u ↦ (extChartAt I x (α u), deriv (extChartAt I x ∘ α) u)) t₀ :=
    hpα.self_of_nhds.2.continuousAt
  have hcβ : ContinuousAt (fun u ↦ (extChartAt I x (β u), deriv (extChartAt I x ∘ β) u)) t₀ :=
    hpβ.self_of_nhds.2.continuousAt
  have hSα := hcα.preimage_mem_nhds hS
  have hSβ := hcβ.preimage_mem_nhds (by rw [hβx, ← hd0]; exact hS)
  have huniq := ODE_solution_unique_of_eventually (v := fun _ ↦ f) (s := fun _ ↦ S)
    (Filter.Eventually.of_forall fun _ ↦ hK)
    ((hpα.and hSα).mono fun t ht ↦ ⟨ht.1.2, ht.2⟩) ((hpβ.and hSβ).mono fun t ht ↦ ⟨ht.1.2, ht.2⟩)
    (by rw [hβx, hd0])
  filter_upwards [huniq, hpα, hpβ] with t ht hαt hβt
  have hz := congrArg Prod.fst ht
  have hd := congrArg Prod.snd ht
  simp only at hz hd
  have hαβ : α t = β t := (extChartAt I x).injOn (by rw [extChartAt_source]; exact hαt.1)
    (by rw [extChartAt_source]; exact hβt.1) hz
  rw [velocity_eq_mk_symmL hαt.1 ((α.contMDiff t).mdifferentiableAt one_ne_zero),
    velocity_eq_mk_symmL hβt.1 ((β.contMDiff t).mdifferentiableAt one_ne_zero), hd, hαβ]

/-- **Uniqueness of geodesics** (O'Neill, Lemma 3.23): two curves of zero acceleration on a
connected open parameter domain with the same velocity at one parameter have the same velocity
throughout. The set where the velocities agree near a point is open, and closed in the domain by
continuity of the curves and of their chart velocities. -/
theorem velocity_eqOn_of_acceleration_eq_zero {α β : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {s : Set ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hα : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 α t)
    (hβ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 β t) (hαa : ∀ t ∈ s, cov.acceleration α t = 0)
    (hβa : ∀ t ∈ s, cov.acceleration β t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : velocity I α t₀ = velocity I β t₀) :
    EqOn (velocity I α) (velocity I β) s := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hloc (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t)
      (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) (t : ℝ) (ht : t ∈ s) :
      ∀ᶠ u in 𝓝 t, ContMDiffAt 𝓘(ℝ) I 2 γ u ∧ cov.acceleration γ u = 0 := by
    filter_upwards [hs.mem_nhds ht] with u hu using ⟨hγ u hu, hγa u hu⟩
  have hu : IsOpen {t | velocity I α =ᶠ[𝓝 t] velocity I β} := isOpen_setOfPred_eventually_nhds
  have hsub : s ⊆ {t | velocity I α =ᶠ[𝓝 t] velocity I β} := by
    refine hsc.subset_of_closure_inter_subset hu ⟨t₀, ht₀,
      cov.velocity_eventuallyEq_of_acceleration_eq_zero (hloc α hα hαa t₀ ht₀)
        (hloc β hβ hβa t₀ ht₀) h⟩ ?_
    rintro t ⟨htc, hts⟩
    refine cov.velocity_eventuallyEq_of_acceleration_eq_zero (hloc α hα hαa t hts)
      (hloc β hβ hβa t hts) ?_
    have hfreq : ∃ᶠ t' in 𝓝 t, velocity I α t' = velocity I β t' :=
      (mem_closure_iff_frequently.mp htc).mono fun t' ht' ↦ ht'.eq_of_nhds
    have hαβ : α t = β t := tendsto_nhds_unique_of_frequently_eq
      α.contMDiff.continuous.continuousAt β.contMDiff.continuous.continuousAt
      (hfreq.mono fun t' ht' ↦ congrArg Bundle.TotalSpace.proj ht')
    have hsrc (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ : γ t = α t) :
        ∀ᶠ t' in 𝓝 t, γ t' ∈ (chartAt H (α t)).source :=
      γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H (α t)).open_source.mem_nhds (by rw [hγ]; exact mem_chart_source H (α t)))
    have hcont (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
        (hγx : γ t ∈ (chartAt H (α t)).source) :
        ContinuousAt (deriv (extChartAt I (α t) ∘ γ)) t := by
      have hz : ContDiffAt ℝ 2 (extChartAt I (α t) ∘ γ) t :=
        contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_extChartAt (n := 2)).contMDiffAt
          ((chartAt H (α t)).open_source.mem_nhds hγx)).comp t hγ)
      exact ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    have hαx : α t ∈ (chartAt H (α t)).source := mem_chart_source H (α t)
    have hβx : β t ∈ (chartAt H (α t)).source := hαβ ▸ hαx
    have hd : deriv (extChartAt I (α t) ∘ α) t = deriv (extChartAt I (α t) ∘ β) t :=
      tendsto_nhds_unique_of_frequently_eq (hcont α (hα t hts) hαx) (hcont β (hβ t hts) hβx)
        ((hfreq.and_eventually ((hsrc α rfl).and (hsrc β hαβ.symm))).mono
          fun t' ⟨hv, ha, hb⟩ ↦ by
            rw [← trivializationAt_velocity_snd (γ := α) ha
                ((α.contMDiff t').mdifferentiableAt one_ne_zero),
              ← trivializationAt_velocity_snd (γ := β) hb
                ((β.contMDiff t').mdifferentiableAt one_ne_zero), hv])
    rw [velocity_eq_mk_symmL hαx ((α.contMDiff t).mdifferentiableAt one_ne_zero),
      velocity_eq_mk_symmL hβx ((β.contMDiff t).mdifferentiableAt one_ne_zero), hd, hαβ]
  exact fun t ht ↦ (hsub ht).eq_of_nhds

/-- Two curves of zero acceleration on a connected open parameter domain with the same velocity
at one parameter coincide there (O'Neill, Lemma 3.23). -/
theorem eqOn_of_acceleration_eq_zero {α β : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {s : Set ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hα : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 α t)
    (hβ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 β t) (hαa : ∀ t ∈ s, cov.acceleration α t = 0)
    (hβa : ∀ t ∈ s, cov.acceleration β t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : velocity I α t₀ = velocity I β t₀) :
    EqOn α β s := fun _ ht ↦ congrArg Bundle.TotalSpace.proj
  (cov.velocity_eqOn_of_acceleration_eq_zero hs hsc hα hβ hαa hβa ht₀ h ht)

end

end Uniqueness

/-! ### Affine reparametrizations and constant curves -/

section Affine

variable [IsManifold I 2 M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

public section

/-- **Acceleration under an affine parameter change** (O'Neill, Lemma 3.26): for `φ t = a t + b`,
the acceleration of `γ ∘ φ` is `a²` times that of `γ` (`acceleration_comp` with `φ'' = 0`), so
affine reparametrizations of geodesics are geodesics. -/
theorem acceleration_comp_affine (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (φ : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)
    {a b : ℝ} (hφ : ∀ t, φ t = a * t + b) {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ (φ t)) :
    cov.acceleration (γ.comp φ) t = a ^ 2 • cov.acceleration γ (φ t) := by
  have hφf : (φ : ℝ → ℝ) = fun t ↦ a * t + b := funext hφ
  have hd : deriv (φ : ℝ → ℝ) = fun _ ↦ a := by
    rw [hφf]
    funext t
    exact (((hasDerivAt_id t).const_mul a).add_const b).deriv.trans (mul_one a)
  rw [cov.acceleration_comp γ φ hγ (by rw [hd]; exact differentiableAt_const _), hd,
    deriv_const', zero_smul, add_zero]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
theorem velocity_const (p : M) (t : ℝ) : velocity I (fun _ : ℝ ↦ p) t = ⟨p, 0⟩ := by
  simp only [velocity, mfderiv_const, zero_apply]

/-- **A constant curve has zero acceleration**, as the reparametrization of itself by a constant
(`acceleration_comp`). -/
theorem acceleration_const (p : M) (t : ℝ) :
    cov.acceleration (ContMDiffMap.const p : C^1⟮𝓘(ℝ), ℝ; I, M⟯) t = 0 := by
  have hc : ((ContMDiffMap.const (0 : ℝ) : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : ℝ → ℝ) = fun _ ↦ 0 := rfl
  have hcomp : (ContMDiffMap.const p : C^1⟮𝓘(ℝ), ℝ; I, M⟯).comp
      (ContMDiffMap.const (0 : ℝ) : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) = ContMDiffMap.const p := rfl
  have h := cov.acceleration_comp (ContMDiffMap.const p : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (ContMDiffMap.const (0 : ℝ) : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (t := t) contMDiffAt_const
    (by rw [hc, deriv_const']; exact differentiableAt_const _)
  rw [hcomp, hc, deriv_const', deriv_const'] at h
  rw [h, zero_smul, add_zero]
  exact smul_eq_zero_of_left (by simp) _

end

end Affine

/-! ### Geodesics from solutions in a chart -/

section Chart

variable [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

/-- **A solution of the geodesic system in a chart is a geodesic**: if `z' = w` and
`w' = -Γ(z)(w, w)` on `(-δ, δ)` in the chart at `x`, there is a `C²` curve on `ℝ`, a geodesic on
`(-δ / 2, δ / 2)`, that reads `z` in the chart with velocity `w` read in the frame at `x` there and
stays in the chart. It is `φ⁻¹ ∘ z` composed with a smooth reparametrization that is the identity
near `0`. -/
theorem exists_acceleration_eq_zero_of_hasDerivAt {x : M} {z w : ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ t ∈ Ioo (-δ) δ, z t ∈ (extChartAt I x).target)
    (hzd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt z (w t) t)
    (hwd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt w (-cov.connectionCoeff x (z t) (w t) (w t)) t) :
    ∃ γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯, ContMDiff 𝓘(ℝ) I 2 γ ∧ (∀ t, γ t ∈ (chartAt H x).source) ∧
      ∀ t ∈ Ioo (-(δ / 2)) (δ / 2), cov.acceleration γ t = 0 ∧ extChartAt I x (γ t) = z t ∧
          velocity I γ t = ⟨γ t, (trivializationAt E (TangentSpace I) x).symmL ℝ (γ t) (w t)⟩ := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  set Γ := cov.connectionCoeff x
  set J := Ioo (-δ) δ
  have hsrc (y : E) (hy : y ∈ (extChartAt I x).target) :
      (extChartAt I x).symm y ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hy
  have hΓ : ContinuousOn Γ (extChartAt I x).target :=
    ((cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun y hy ↦
      ⟨hy, by simpa using hsrc y hy⟩).continuousOn
  have hzc : ContinuousOn z J := fun t ht ↦ (hzd t ht).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w J := fun t ht ↦ (hwd t ht).continuousAt.continuousWithinAt
  have hw1 : ContDiffOn ℝ 1 w J := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hwd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ fun t ht ↦ (hwd t ht).deriv
    exact (((hΓ.comp hzc fun t ht ↦ hz t ht).clm_apply hwc).clm_apply hwc).neg
  have hz2 : ContDiffOn ℝ 2 z J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hzd t ht).differentiableAt.differentiableWithinAt, by simp,
      hw1.congr fun t ht ↦ (hzd t ht).deriv⟩
  -- extend by a reparametrization that is the identity near `0`
  obtain ⟨h, hh, hhid, hhJ⟩ := Real.exists_contDiff_eqOn_id_mapsTo_Ioo hδ
  have hρ : ContDiff ℝ 2 h := hh.of_le (by norm_cast)
  have hzρ : ContDiff ℝ 2 (z ∘ h) := hz2.comp_contDiff hρ hhJ
  have hzρT (t : ℝ) : (z ∘ h) t ∈ (extChartAt I x).target := hz _ (hhJ t)
  have hγ : ContMDiff 𝓘(ℝ) I 2 ((extChartAt I x).symm ∘ (z ∘ h)) :=
    (contMDiffOn_extChartAt_symm (n := 2) x).comp_contMDiff hzρ.contMDiff hzρT
  let γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯ := ⟨(extChartAt I x).symm ∘ (z ∘ h), hγ.of_le one_le_two⟩
  have hγs (t : ℝ) : γ t ∈ (chartAt H x).source := hsrc _ (hzρT t)
  set K := Ioo (-(δ / 2)) (δ / 2)
  have hKJ (t : ℝ) (ht : t ∈ K) : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- on `K` the curve is the solution read through the chart
  have hloc (t : ℝ) (ht : t ∈ K) : extChartAt I x ∘ γ =ᶠ[𝓝 t] z := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hhu : h u = u := hhid (show u ∈ Icc (-(δ / 2)) (δ / 2) from ⟨hu.1.le, hu.2.le⟩)
    change extChartAt I x ((extChartAt I x).symm (z (h u))) = z u
    rw [(extChartAt I x).right_inv (hz _ (hhJ u)), hhu]
  have hd1 (t : ℝ) (ht : t ∈ K) : deriv (extChartAt I x ∘ γ) t = w t :=
    ((hloc t ht).deriv_eq).trans (hzd t (hKJ t ht)).deriv
  have hd2 (t : ℝ) (ht : t ∈ K) :
      deriv (deriv (extChartAt I x ∘ γ)) t = -(Γ (z t) (w t) (w t)) := by
    have hdev : deriv (extChartAt I x ∘ γ) =ᶠ[𝓝 t] w := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hd1 u hu
    exact hdev.deriv_eq.trans (hwd t (hKJ t ht)).deriv
  refine ⟨γ, hγ, hγs, fun t ht ↦ ⟨?_, (hloc t ht).eq_of_nhds, ?_⟩⟩
  · have hzt : extChartAt I x (γ t) = z t := (hloc t ht).eq_of_nhds
    rw [cov.acceleration_eq_zero_iff γ (hγs t) (hγ t), hd2 t ht, hd1 t ht, hzt]
    exact neg_add_cancel _
  · rw [velocity_eq_mk_symmL (hγs t) ((hγ t).mdifferentiableAt two_ne_zero), hd1 t ht]

end

end Chart

end CovariantDerivative
