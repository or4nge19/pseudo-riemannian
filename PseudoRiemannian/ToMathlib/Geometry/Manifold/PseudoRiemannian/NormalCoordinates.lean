/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Gradient
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Radial geometry in normal coordinates

Let `Φ` be `exp_p` restricted to a ball around `0` in `T_pM` on which it is a partial
diffeomorphism, and `Q = ⟪Φ⁻¹ ·, Φ⁻¹ ·⟫` the signed squared radius on its image. In every
signature, null directions included, the gradient of `Q` is twice the radial vector field,
`grad Q (Φ v) = 2 dΦ_v v` (O'Neill, Corollary 5.3), its square is `⟪grad Q, grad Q⟫ = 4 Q`, and
its only zero is `p`. Off the null cone the radius `ρ = √|Q|` is as regular as `exp_p` and
satisfies the signed **eikonal equation** `⟪grad ρ, grad ρ⟫ = sign Q`.

## Main statements

* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_gradient`:
  `grad Q = 2 P` for the radial field `P` (O'Neill, Corollary 5.3), `⟪grad Q, grad Q⟫ = 4 Q`, and
  `grad Q` vanishes only at `p`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_radius`: the
  radial eikonal equation off the null cone.

## Implementation notes

Normal coordinates have no definition here: both statements provide `r > 0` and a partial
diffeomorphism `Φ` defined on `ball 0 r` that agrees with `exp_p`, and hold on that ball, where
the Gauss lemma (`CovariantDerivative.IsPseudoLeviCivitaConnection.exists_inner_mfderiv_exp`) holds.
O'Neill states Corollary 5.3 on every normal neighbourhood.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 5.1 and Corollary 5.3.
-/

open Set Filter Metric ContinuousLinearMap NormedSpace PseudoRiemannian
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

/-- The gradient of the signed squared radius `Q` is twice the radial vector (O'Neill,
Corollary 5.3, on a ball): `exp_p` is a partial diffeomorphism `Φ` on some `ball 0 r`, and on it
`grad Q (Φ v) = 2 dΦ_v v`, `⟪grad Q, grad Q⟫ = 4 Q` and `grad Q (Φ v) = 0 ↔ v = 0`, in every
signature, null cone included. -/
theorem exists_partialDiffeomorph_exp_gradient (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : 2 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n,
      Φ.source = ball 0 r ∧ (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧
      let Q : M → ℝ := fun q ↦
        inner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
      ContMDiffOn I 𝓘(ℝ) n Q Φ.target ∧
        ∀ v ∈ Φ.source,
          gradient I Q (Φ v) = (2 : ℝ) • mfderiv 𝓘(ℝ, E) I Φ v v ∧
          inner ℝ (gradient I Q (Φ v)) (gradient I Q (Φ v)) = 4 * Q (Φ v) ∧
          (gradient I Q (Φ v) = 0 ↔ v = 0) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (le_trans (by norm_num) hn)
  have hn0 : (n : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  obtain ⟨r₁, hr₁, Φ₁, hΦ₁s, hΦ₁⟩ :=
    cov.exists_partialDiffeomorph_exp (le_trans (by norm_num) hn) p
  obtain ⟨r₂, hr₂, hGauss⟩ := hcov.exists_inner_mfderiv_exp hn p
  let r := min r₁ r₂
  let Φ := Φ₁.restrOpen (ball 0 r) isOpen_ball
  have hΦs : Φ.source = ball 0 r := by
    change Φ₁.source ∩ ball 0 r = ball 0 r
    rw [hΦ₁s, inter_eq_right]
    exact ball_subset_ball (min_le_left _ _)
  have hΦ : (Φ : E → M) = fun w : E ↦ cov.exp ⟨p, w⟩ := hΦ₁
  let B := metricInChart I p (extChartAt I p p)
  have hB (u w : E) :
      B u w = inner ℝ (show TangentSpace I p from u) (show TangentSpace I p from w) := by
    rw [inner_eq_metricInChart (mem_chart_source H p)]
    have hT (z : E) :
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
          (show TangentSpace I p from z) = z := by
      rw [(trivializationAt E (TangentSpace I) p).continuousLinearMapAt_apply_of_mem
        (R := ℝ) (by simp)]
      exact TangentBundle.trivializationAt_mk_self_snd (I := I) p z
    rw [hT, hT]
  let Q : M → ℝ := fun q ↦
    inner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
  have hQ : Q = fun q ↦ B (Φ.symm q) (Φ.symm q) := by
    funext q
    exact (hB _ _).symm
  have hBn : ContDiff ℝ n (fun w : E ↦ B w w) :=
    B.contDiff.clm_apply contDiff_id
  have hQn : ContMDiffOn I 𝓘(ℝ) n Q Φ.target := by
    rw [hQ]
    exact hBn.contMDiff.comp_contMDiffOn Φ.symm.contMDiffOn
  refine ⟨r, lt_min hr₁ hr₂, Φ, hΦs, hΦ, hQn, fun v hv ↦ ?_⟩
  have hΦd := Φ.mdifferentiableAt hn0 hv
  have hQd := (hQn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hv))).mdifferentiableAt hn0
  have hev : Q ∘ Φ =ᶠ[𝓝 v] fun w ↦ B w w := by
    filter_upwards [Φ.open_source.mem_nhds hv] with w hw
    simp only [Function.comp_apply, hQ]
    rw [show Φ.symm (Φ w) = w from Φ.left_inv hw]
  have hder : fderiv ℝ (fun w : E ↦ B w w) v =
      B v + (B.flip v) := by
    convert (B.hasFDerivAt_of_bilinear (hasFDerivAt_id v) (hasFDerivAt_id v)).fderiv using 1 <;>
      ext w <;> simp
  have hgrad : gradient I Q (Φ v) = (2 : ℝ) • mfderiv 𝓘(ℝ, E) I Φ v v := by
    apply (gradient_eq_iff (f := Q)).mpr
    intro w
    have hlocal := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I n Φ hv
    obtain ⟨u, hu⟩ := (hlocal.mfderivToContinuousLinearEquiv hn0).surjective w
    change mfderiv 𝓘(ℝ, E) I Φ v u = w at hu
    rw [← hu, PseudoInnerProductSpace.inner_smul_left]
    -- Transport the base-point-dependent metric together with the map.
    have hg := (congrArg (fun F : E → M ↦
      inner ℝ (mfderiv 𝓘(ℝ, E) I F v v) (mfderiv 𝓘(ℝ, E) I F v u)) hΦ).trans
      (hGauss v (ball_subset_ball (min_le_right r₁ r₂) (hΦs ▸ hv)) u)
    calc
      _ = 2 * inner ℝ (show TangentSpace I p from v)
          (show TangentSpace I p from u) := congrArg (fun z : ℝ ↦ 2 * z) hg
      _ = _ := by
        have hc := mvfderiv_comp_apply (g := Q) (f := Φ) v hQd hΦd u
        rw [mvfderiv_eq_fderiv, hev.fderiv_eq, hder] at hc
        rw [← hc]
        let a : E := fromTangentSpace (𝕜 := ℝ) v u
        change 2 * inner ℝ (show TangentSpace I p from v)
          (show TangentSpace I p from a) = B v a + B a v
        have hsym := PseudoInnerProductSpace.inner_comm
          (show TangentSpace I p from v) (show TangentSpace I p from a)
        linear_combination -(hB v a) - (hB a v) + hsym

  have hQv : Q (Φ v) = inner ℝ (show TangentSpace I p from v)
      (show TangentSpace I p from v) := by
    change inner ℝ (show TangentSpace I p from Φ.symm (Φ v))
      (show TangentSpace I p from Φ.symm (Φ v)) = _
    rw [show Φ.symm (Φ v) = v from Φ.left_inv hv]
  refine ⟨hgrad, ?_, ?_⟩
  · have hg := (congrArg (fun F : E → M ↦
      inner ℝ (mfderiv 𝓘(ℝ, E) I F v v) (mfderiv 𝓘(ℝ, E) I F v v)) hΦ).trans
      (hGauss v (ball_subset_ball (min_le_right r₁ r₂) (hΦs ▸ hv)) v)
    rw [hgrad, PseudoInnerProductSpace.inner_smul_left,
      PseudoInnerProductSpace.inner_smul_right]
    calc
      _ = 2 * (2 * inner ℝ (show TangentSpace I p from v)
          (show TangentSpace I p from v)) := congrArg (fun z : ℝ ↦ 2 * (2 * z)) hg
      _ = _ := by linear_combination -4 * hQv
  · have hlocal := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I n Φ hv
    let he := hlocal.mfderivToContinuousLinearEquiv hn0
    rw [hgrad, smul_eq_zero]
    change ((2 : ℝ) = 0 ∨ he v = 0) ↔ v = 0
    simp only [OfNat.ofNat_ne_zero, false_or]
    exact he.map_eq_zero_iff

/-- The radial **eikonal equation**: off the null cone, the absolute radius `ρ = √|Q|` has
gradient `sign(Q) / ρ` times the radial vector and `⟪grad ρ, grad ρ⟫ = sign(Q)`, on the same
ball as `exists_partialDiffeomorph_exp_gradient`. Thus the unit radial normal is spacelike on
`Q > 0` and timelike on `Q < 0`. -/
theorem exists_partialDiffeomorph_exp_radius (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : 2 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n,
      Φ.source = ball 0 r ∧ (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧
      let Q : M → ℝ := fun q ↦
        inner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
      let ρ : M → ℝ := fun q ↦ √|Q q|
      ContMDiffOn I 𝓘(ℝ) n ρ (Φ.target ∩ {q | Q q ≠ 0}) ∧
      ∀ v ∈ Φ.source, Q (Φ v) ≠ 0 →
        gradient I ρ (Φ v) =
          ((SignType.sign (Q (Φ v)) : ℝ) / ρ (Φ v)) • mfderiv 𝓘(ℝ, E) I Φ v v ∧
        inner ℝ (gradient I ρ (Φ v)) (gradient I ρ (Φ v)) =
          (SignType.sign (Q (Φ v)) : ℝ) := by
  obtain ⟨r, hr, Φ, hΦs, hΦ, hQn, hgrad⟩ := hcov.exists_partialDiffeomorph_exp_gradient hn p
  let Q : M → ℝ := fun q ↦
    inner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (le_trans (by norm_num) hn)
  have hn0 : (n : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  refine ⟨r, hr, Φ, hΦs, hΦ, ?_, ?_⟩
  · intro q hq
    have hQq := hQn.contMDiffAt (Φ.open_target.mem_nhds hq.1)
    exact (((Real.contDiffAt_sqrt (abs_ne_zero.mpr hq.2)).comp _
      (contDiffAt_abs hq.2)).contMDiffAt.comp q hQq).contMDiffWithinAt
  intro v hv hq
  change Q (Φ v) ≠ 0 at hq
  have hQd : MDifferentiableAt I 𝓘(ℝ) Q (Φ v) :=
    (hQn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hv))).mdifferentiableAt hn0
  have hchain := gradient_sqrt_abs hQd hq
  have hs : √|Q (Φ v)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hq)).ne'
  constructor
  · rw [hchain, (hgrad v hv).1, smul_smul]
    congr 1
    change ((SignType.sign (Q (Φ v)) : ℝ) / (2 * √|Q (Φ v)|)) * 2 =
      (SignType.sign (Q (Φ v)) : ℝ) / √|Q (Φ v)|
    field_simp
  · rw [hchain, PseudoInnerProductSpace.inner_smul_left,
      PseudoInnerProductSpace.inner_smul_right, (hgrad v hv).2.1]
    change ((SignType.sign (Q (Φ v)) : ℝ) / (2 * √|Q (Φ v)|)) *
      (((SignType.sign (Q (Φ v)) : ℝ) / (2 * √|Q (Φ v)|)) * (4 * Q (Φ v))) =
        (SignType.sign (Q (Φ v)) : ℝ)
    have hsq := Real.sq_sqrt (abs_nonneg (Q (Φ v)))
    rcases hq.lt_or_gt with hneg | hpos
    · simp only [sign_neg hneg, SignType.coe_neg_one]
      have hsq' := hsq.trans (abs_of_neg hneg)
      field_simp
      nlinarith
    · simp only [sign_pos hpos, SignType.coe_one]
      have hsq' := hsq.trans (abs_of_pos hpos)
      field_simp
      nlinarith

end CovariantDerivative.IsPseudoLeviCivitaConnection
