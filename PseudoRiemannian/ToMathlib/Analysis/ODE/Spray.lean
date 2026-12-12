/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.ODE.LocalFlow

/-!
# The flow of a quadratic spray on any time interval

For a field `Γ : E → E →L E →L E` of bilinear maps on an open subset `U` of a Banach space, the
_quadratic spray_ is the vector field `(z, w) ↦ (w, -Γ(z)(w, w))` on `U × E`; its integral curves
are the solutions of the second-order system `z'' = -Γ(z)(z', z')`, the geodesic equation in a chart
when `Γ` is a connection's coefficients. Since `Γ` is quadratic in `w`, a solution from `(z, w)`
rescales: `t ↦ (z(c t), c w(c t))` solves the system from `(z, c w)`. Hence the local flow of the
spray (`ContDiffOn.exists_contDiffOn_isIntegralCurveOn`), defined for small times, gives a local
flow in the same sense, defined on any prescribed time interval `(-T, T)` near the zero velocity,
jointly `C^n` in time and initial data (`ContDiffOn.exists_contDiffOn_spray_flow`). This is the
analytic input of the exponential map of a connection.

## Main statements

* `ContDiffOn.exists_contDiffOn_spray_flow`: **the flow of a quadratic spray on `(-T, T)`**.
-/

public section

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The flow of a quadratic spray on a prescribed time interval: for `Γ` of class `C^n`
(`1 ≤ n`) on an open `U ∋ z₀` and any `T > 0`, there are an open `V ∋ (z₀, 0)` and a map `Φ`,
jointly `C^n` on `(-T, T) × V`, such that `t ↦ Φ (t, q)` solves `z' = w`, `w' = -Γ(z)(w, w)` on
`(-T, T)` from `Φ (0, q) = q`, with position in `U`. It is the local flow of the spray, run at the
speed `c = ε / T` from the initial velocity divided by `c`. -/
theorem ContDiffOn.exists_contDiffOn_spray_flow {n : ℕ∞} (hn : 1 ≤ n)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ n Γ U)
    {z₀ : E} (hz₀ : z₀ ∈ U) {T : ℝ} (hT : 0 < T) :
    ∃ V : Set (E × E), IsOpen V ∧ (z₀, 0) ∈ V ∧ ∃ Φ : ℝ × (E × E) → E × E,
      ContDiffOn ℝ n Φ (Ioo (-T) T ×ˢ V) ∧ (∀ p ∈ Ioo (-T) T ×ˢ V, (Φ p).1 ∈ U) ∧
      (∀ q ∈ V, Φ (0, q) = q) ∧
      ∀ q ∈ V, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun t ↦ Φ (t, q))
        ((Φ (t, q)).2, -Γ (Φ (t, q)).1 (Φ (t, q)).2 (Φ (t, q)).2) t := by
  set f : E × E → E × E := fun p ↦ (p.2, -Γ p.1 p.2 p.2) with hfdef
  have hf : ContDiffOn ℝ n f (U ×ˢ univ) :=
    contDiffOn_snd.prodMk ((((hΓ.comp contDiffOn_fst fun _ hp ↦ (mem_prod.1 hp).1).clm_apply
      contDiffOn_snd).clm_apply contDiffOn_snd).neg)
  obtain ⟨ε, hε, V₀, hV₀, hq₀, F, hF, hFU, hF0, hFc⟩ :=
    hf.exists_contDiffOn_isIntegralCurveOn hn (hU.prod isOpen_univ) (x₀ := (z₀, 0))
      ⟨hz₀, mem_univ _⟩
  set c : ℝ := ε / T with hc
  have hc0 : 0 < c := div_pos hε hT
  -- rescale the initial velocity by `c⁻¹` and the time by `c`
  set L : E × E → E × E := fun q ↦ (q.1, c⁻¹ • q.2) with hL
  have hLc : Continuous L := continuous_fst.prodMk (continuous_snd.const_smul _)
  set S : ℝ × (E × E) → ℝ × (E × E) := fun p ↦ (c * p.1, L p.2) with hS
  set Φ : ℝ × (E × E) → E × E := fun p ↦ ((F (S p)).1, c • (F (S p)).2) with hΦ
  have hSmaps : MapsTo S (Ioo (-T) T ×ˢ (L ⁻¹' V₀)) (Ioo (-ε) ε ×ˢ V₀) := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    refine ⟨⟨?_, ?_⟩, hq⟩
    · have : c * -T = -ε := by rw [hc, mul_neg, div_mul_cancel₀ _ hT.ne']
      nlinarith [ht.1]
    · have : c * T = ε := by rw [hc, div_mul_cancel₀ _ hT.ne']
      nlinarith [ht.2]
  refine ⟨L ⁻¹' V₀, hV₀.preimage hLc, by simpa [hL] using hq₀, Φ, ?_, ?_, ?_, ?_⟩
  · have hSd : ContDiff ℝ n S :=
      (contDiff_const.mul contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd |>.prodMk ((contDiff_snd.comp contDiff_snd).const_smul _))
    have hFS := hF.comp hSd.contDiffOn hSmaps
    exact (contDiff_fst.contDiffOn.comp hFS (mapsTo_univ _ _)).prodMk
      ((contDiff_snd.contDiffOn.comp hFS (mapsTo_univ _ _)).const_smul c)
  · intro p hp
    exact (hFU (hSmaps hp)).1
  · intro q hq
    have h0 : F (0, L q) = L q := hF0 _ hq
    change ((F (c * 0, L q)).1, c • (F (c * 0, L q)).2) = q
    rw [mul_zero, h0]
    simp [hL, smul_smul, mul_inv_cancel₀ hc0.ne']
  · intro q hq t ht
    have hst := hSmaps (show (t, q) ∈ Ioo (-T) T ×ˢ (L ⁻¹' V₀) from ⟨ht, hq⟩)
    have hcurve : HasDerivAt (fun s ↦ F (s, L q)) (f (F (c * t, L q))) (c * t) :=
      (hFc _ hq _ hst.1).hasDerivAt (isOpen_Ioo.mem_nhds hst.1)
    have hcomp : HasDerivAt (fun t ↦ F (c * t, L q)) (c • f (F (c * t, L q))) t := by
      have h := hcurve.scomp t ((hasDerivAt_id t).const_mul c)
      simpa [Function.comp_def] using h
    have hlin : HasDerivAt (fun t ↦ Φ (t, q))
        ((c • f (F (c * t, L q))).1, c • (c • f (F (c * t, L q))).2) t := by
      have h := ((ContinuousLinearMap.fst ℝ E E).prod
        (c • ContinuousLinearMap.snd ℝ E E)).hasFDerivAt.comp_hasDerivAt t hcomp
      simpa [hΦ, hS, Function.comp_def] using h
    convert hlin using 1
    simp only [hfdef, hΦ, hS, Prod.smul_mk, map_smul, smul_apply, smul_neg,
      smul_smul]
