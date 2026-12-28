/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.Connected
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Interval

/-!
# Recovering the quadratic form from timelike separation

The coefficient of t² in a squared interval along a curve starting at p
depends only on its velocity. The two signs on small spheres also give
nontrivial null separations arbitrarily near p.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Filter Set Topology Metric Module
open scoped ContDiff

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : W → W → ℝ} {p : W}

theorem quadratic_limit {F : W → ℝ} (h : ContDiffAt ℝ 2 F p) (h0 : F p = 0)
    (h1 : fderiv ℝ F p = 0) {c : ℝ → W} (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0 = p)
    {v : W} (hv : HasDerivAt c v 0) :
    Tendsto (fun t => F (c t) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fderiv ℝ F) p v v / 2)) := by
  let u (t : ℝ) := fderiv ℝ c t 1
  have hu : ContDiffAt ℝ 1 u 0 :=
    (hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hu0 : u 0 = v := by simpa [u] using hv.deriv
  let f' (t : ℝ) := fderiv ℝ F (c t) (u t)
  have hf' : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => F (c t)) (f' t) t := by
    have ht : Tendsto c (𝓝 0) (𝓝 p) := hc0 ▸ hv.continuousAt.tendsto
    filter_upwards [hc.eventually (by simp), ht.eventually (h.eventually (by simp))] with t ht₁ ht₂
    exact (ht₂.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (ht₁.differentiableAt two_ne_zero).hasFDerivAt.hasDerivAt
  have ha : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (c 0) := by
    rw [hc0]
    exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hb : HasDerivAt f' (fderiv ℝ (fderiv ℝ F) p v v) 0 := by
    simpa only [Function.comp_apply, hu0, hc0, h1, zero_apply, add_zero] using
      (ha.comp_hasDerivAt 0 hv).clm_apply (hu.differentiableAt one_ne_zero).hasDerivAt
  have hz : f' 0 = 0 := by simp [f', hc0, h1]
  have hs := (hasDerivAt_iff_tendsto_slope.mp hb).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    simpa [sq, two_mul] using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  refine HasDerivAt.lhopital_zero_nhdsGT (hf'.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall hg) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero (ne_of_gt ht)
  · have e := hf'.self_of_nhds.continuousAt.tendsto
    simp only [hc0, h0] at e
    exact e.mono_left nhdsWithin_le_nhds
  · simpa using ((hg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  · refine (hs.div_const 2).congr fun t => ?_
    rw [slope_def_field, hz, sub_zero, sub_zero, mul_comm (2 : ℝ) t, ← div_div]

theorem IntervalAt.partial (S : IntervalAt σ p) : ContDiffAt ℝ 2 (fun x => σ x p) p :=
  ContDiffAt.comp (g := Function.uncurry σ) (f := fun x => (x,p)) p (S.smooth.of_le (by simp))
    (contDiffAt_id.prodMk contDiffAt_const)

theorem IntervalAt.symm_hessian (S : IntervalAt σ p) (v w : W) :
    hessian σ p v w = hessian σ p w v :=
  S.partial.isSymmSndFDerivAt (by simp) v w

theorem IntervalAt.limit (S : IntervalAt σ p) (v : W) :
    Tendsto (fun t : ℝ => σ (p + t • v) p / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (hessian σ p v v / 2)) :=
  quadratic_limit S.partial S.diag.self_of_nhds S.normal_diag.self_of_nhds
    (c := fun t => p + t • v) (by fun_prop) (by simp)
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)

/-- Unit here refers only to the ambient norm of the chart. -/
theorem on_sphere (S : IntervalAt σ p) {v : W} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => σ (p + t • (‖v‖⁻¹ • v)) p / t ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (‖v‖⁻¹ * (‖v‖⁻¹ * hessian σ p v v) / 2)) ∧
    ∀ t : ℝ, 0 < t → p + t • (‖v‖⁻¹ • v) ∈ sphere p t := by
  refine ⟨by simpa only [map_smul, smul_apply, smul_eq_mul] using S.limit (‖v‖⁻¹ • v), fun t ht => ?_⟩
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]

theorem IntervalAt.cone_nonempty (S : IntervalAt σ p) (hn : 3 ≤ finrank ℝ W)
    {v w : W} (hv : hessian σ p v v < 0) (hw : 0 < hessian σ p w w)
    {U : Set W} (hU : U ∈ 𝓝 p) : Nonempty (Cone σ U p) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨lv, sv⟩ := on_sphere S hv0
  obtain ⟨lw, sw⟩ := on_sphere S hw0
  have nv := norm_pos_iff.mpr hv0
  have nw := norm_pos_iff.mpr hw0
  have e : ∀ᶠ x in 𝓝 p, σ x p = σ p x :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p p).continuousAt.eventually S.symm
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 p, x ∈ U from hU).and (e.and (S.partial.eventually (by simp))))
  obtain ⟨t,ht,htv,htw⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 r from Ioo_mem_nhdsGT hr).and
    ((lv.eventually (eventually_lt_nhds (b := 0) (by
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (by positivity) hv)) two_pos))).and
      (lw.eventually (eventually_gt_nhds
        (div_pos (mul_pos (inv_pos.mpr nw) (mul_pos (inv_pos.mpr nw) hw)) two_pos))))).exists
  have sub : ∀ x ∈ sphere p t, dist x p < r := fun x hx => (mem_sphere.mp hx).trans_lt ht.2
  have hcont : ContinuousOn (fun x => σ x p) (sphere p t) := fun x hx =>
    (h (sub x hx)).2.2.continuousAt.continuousWithinAt
  have ht2 := pow_pos ht.1 2
  obtain ⟨q,hq,hq0⟩ := (isPreconnected_sphere (one_lt_rank_of_one_lt_finrank (by omega)) p t).intermediate_value
    (sv _ ht.1) (sw _ ht.1) hcont (show (0 : ℝ) ∈ Icc _ _ from
      ⟨(neg_of_div_neg_left htv ht2.le).le, (by linarith [(lt_div_iff₀ ht2).mp htw])⟩)
  exact ⟨⟨q, (h (sub q hq)).1, (h (sub q hq)).2.1.symm.trans hq0,
    fun he => ht.1.ne (by simpa [he] using mem_sphere.mp hq)⟩⟩

end PseudoRiemannian.ChronologicalIso
