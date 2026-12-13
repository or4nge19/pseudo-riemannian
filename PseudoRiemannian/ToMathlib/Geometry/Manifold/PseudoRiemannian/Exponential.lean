/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Coordinates

/-!
# The Gauss lemma

For the Levi-Civita connection of a pseudo-Riemannian manifold of any signature, the differential
of `exp_p` preserves the pairing with the radial direction on a ball around `0` in `T_pM`:
`⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.exists_inner_mfderiv_exp`). In particular `exp_p`
preserves the length of radial vectors, in every causal character.

The proof is O'Neill's two-parameter variation `exp_p (t (v + s w))`, read in the chart at `p`,
where `exp_p` is `G = X(φ p, ·)` (`CovariantDerivative.exists_exp_eq_extChartAt_symm`) and the
metric is `g = metricInChart I p` with Christoffel symbols `Γ`. The coordinate statement
`PseudoRiemannian.apply_fderiv_self_fderiv_eq` needs only that the rays `t ↦ G(t y)` solve the
geodesic equations `d²G(y)(y, y) = -Γ(dG(y) y, dG(y) y)`, that `dG(0) = id`, and metric
compatibility of `Γ`, `∂_u g(a, b) = g(Γ(u, a), b) + g(a, Γ(u, b))`. Along a ray the speed
`g(dG(t y) y, dG(t y) y)` is constant; differentiating that identity across rays, and using the
symmetry of `Γ` and of `d²G`, the derivative of `t ↦ t g(dG(t y) y, dG(t y) w)` is `g(y, w)`.

## Main statements

* `PseudoRiemannian.hasDerivAt_apply_apply`,
  `PseudoRiemannian.fderiv_apply_eq_apply_christoffel_add`,
  `PseudoRiemannian.hasDerivAt_apply_apply_christoffel`: metric compatibility of the Christoffel
  symbols, pointwise and along a curve.
* `PseudoRiemannian.apply_fderiv_self_fderiv_eq`: the **Gauss lemma** in coordinates.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_extChartAt_exp`: `exp_p` read in the
  chart at `p` on a ball, with its geodesic equations and the readout of `d(exp_p)`;
  `exists_extChartAt_exp_of_mem_nhds` on a ball mapped into a given neighbourhood of `p`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_inner_mfderiv_exp`: the **Gauss lemma**
  (O'Neill, Lemma 5.1) on a ball around `0` in `T_pM`.

## Implementation notes

Normal neighbourhoods and their radius have no definition here: the statements provide some
`r > 0` and hold on `ball 0 r`. O'Neill proves Lemma 5.1 on the whole domain of `exp_p`; here it
is proved only on a ball on which `exp_p` is read in the chart at `p`. O'Neill's metric is smooth;
here the connection is `C^n`, `2 ≤ n`, on a `C^(n + 2)` manifold, and the metric `C¹`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 5.1.
-/

open Set Filter Metric ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

/-! ### The Gauss lemma in a vector space -/

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

public section

/-- The derivative of `t ↦ g(c t)(u t, w t)` for a differentiable field of bilinear maps. -/
theorem hasDerivAt_apply_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → V →L[ℝ] V →L[ℝ] W} {c u w : ℝ → V} {c' u' w' : V}
    {t : ℝ} (hg : DifferentiableAt ℝ g (c t)) (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t ↦ g (c t) (u t) (w t))
      (fderiv ℝ g (c t) c' (u t) (w t) + g (c t) u' (w t) + g (c t) (u t) w') t := by
  have h0 : HasDerivAt (g ∘ c) (fderiv ℝ g (c t) c') t :=
    HasFDerivAt.comp_hasDerivAt (l := g) (l' := fderiv ℝ g (c t)) t hg.hasFDerivAt hc
  convert (h0.clm_apply hu).clm_apply hw using 1
  · rfl
  · rw [Function.comp_apply, add_apply]

/-- Metric compatibility of the Christoffel symbols: for `g` symmetric near `x` and invertible
at `x`, `∂_u g(a, b) = g(Γ(u, a), b) + g(a, Γ(u, b))`. -/
theorem fderiv_apply_eq_apply_christoffel_add {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (hx : (g x).IsInvertible) (u a b : V) :
    fderiv ℝ g x u a b = g x (christoffel g x u a) b + g x a (christoffel g x u b) := by
  rw [hs.self_of_nhds a (christoffel g x u b), apply_christoffel hx, apply_christoffel hx,
    fderiv_comm_of_eventually_symm hs u b a]
  ring

/-- Metric compatibility along a curve: for fields `X`, `Y` along a curve `c` in the domain of
a field of forms `g`, symmetric near `c t` and invertible at `c t`, the derivative of
`g(X, Y)` is `g(∇X, Y) + g(X, ∇Y)` with `∇X = X' + Γ(c', X)`. -/
theorem hasDerivAt_apply_apply_christoffel {g : V → V →L[ℝ] V →L[ℝ] ℝ} {c X Y : ℝ → V}
    {c' X' Y' : V} {t : ℝ} (hg : DifferentiableAt ℝ g (c t))
    (hs : ∀ᶠ z in 𝓝 (c t), ∀ u w, g z u w = g z w u) (hi : (g (c t)).IsInvertible)
    (hc : HasDerivAt c c' t) (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun t ↦ g (c t) (X t) (Y t))
      (g (c t) (X' + christoffel g (c t) c' (X t)) (Y t) +
        g (c t) (X t) (Y' + christoffel g (c t) c' (Y t))) t := by
  refine (hasDerivAt_apply_apply hg hc hX hY).congr_deriv ?_
  rw [fderiv_apply_eq_apply_christoffel_add hs hi, map_add, add_apply, map_add]
  ring

/-- The **Gauss lemma** in coordinates: let `G` be `C²` on a ball around `0`, with `dG(0) = id`,
whose rays `t ↦ G(t y)` solve the geodesic equations `d²G(y)(y, y) = -Γ(dG(y) y, dG(y) y)` of a
field of forms `g`, symmetric and invertible along `G`. Then `g(dG(y) y, dG(y) a) = g(G 0)(y, a)`
on the ball. This is O'Neill's variation argument (Lemma 5.1) with the variation
`(t, s) ↦ G(t (y + s a))`. -/
theorem apply_fderiv_self_fderiv_eq {g : V → V →L[ℝ] V →L[ℝ] ℝ} {G : V → V} {r : ℝ}
    (hG : ContDiffOn ℝ 2 G (ball 0 r))
    (hg : ∀ y ∈ ball (0 : V) r, DifferentiableAt ℝ g (G y))
    (hgs : ∀ y ∈ ball (0 : V) r, ∀ᶠ z in 𝓝 (G y), ∀ u v, g z u v = g z v u)
    (hgi : ∀ y ∈ ball (0 : V) r, (g (G y)).IsInvertible)
    (hG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ V)
    (hray : ∀ y ∈ ball (0 : V) r, fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y))
    {y : V} (hy : y ∈ ball (0 : V) r) (a : V) :
    g (G y) (fderiv ℝ G y y) (fderiv ℝ G y a) = g (G 0) y a := by
  have hBo : IsOpen (ball (0 : V) r) := isOpen_ball
  have h0B : (0 : V) ∈ ball (0 : V) r := mem_ball_self (pos_of_mem_ball hy)
  -- regularity of `G` on the ball
  have hGd (z : V) (hz : z ∈ ball (0 : V) r) : ContDiffAt ℝ 2 G z := hG.contDiffAt (hBo.mem_nhds hz)
  have hD1 (z : V) (hz : z ∈ ball (0 : V) r) : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hGd z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 (z : V) (hz : z ∈ ball (0 : V) r) :
      HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
    (((hGd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym (z : V) (hz : z ∈ ball (0 : V) r) (u v : V) :
      fderiv ℝ (fderiv ℝ G) z u v = fderiv ℝ (fderiv ℝ G) z v u :=
    (hGd z hz).isSymmSndFDerivAt (by simp) u v
  have hcompat (z : V) (hz : z ∈ ball (0 : V) r) :=
    fderiv_apply_eq_apply_christoffel_add (hgs z hz) (hgi z hz)
  have hΓs (z : V) (hz : z ∈ ball (0 : V) r) (u v : V) :
      christoffel g (G z) u v = christoffel g (G z) v u := christoffel_comm (hgs z hz) u v
  have hgsym (z : V) (hz : z ∈ ball (0 : V) r) (u v : V) : g (G z) u v = g (G z) v u :=
    (hgs z hz).self_of_nhds u v
  -- segments `[0, b]` stay in the ball
  have hseg (b : V) (hb : b ∈ ball (0 : V) r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • b ∈ ball (0 : V) r := by
    rw [mem_ball_zero_iff] at hb ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖b‖ ≤ 1 * ‖b‖ := by gcongr; exact ht.2
      _ < r := by rwa [one_mul]
  have hline (b : V) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t • b) b t := by
    simpa using (hasDerivAt_id t).smul_const b
  have hcurve (b : V) (t : ℝ) (h : t • b ∈ ball (0 : V) r) :
      HasDerivAt (fun t : ℝ ↦ G (t • b)) (fderiv ℝ G (t • b) b) t :=
    (hD1 _ h).comp_hasDerivAt t (hline b t)
  have hvel (b w : V) (t : ℝ) (h : t • b ∈ ball (0 : V) r) :
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • b) w) (fderiv ℝ (fderiv ℝ G) (t • b) b w) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • b)) (fderiv ℝ (fderiv ℝ G) (t • b) b) t :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) (t • b)) t
        (hD2 _ h) (hline b t)
    simpa using h1.clm_apply (hasDerivAt_const t w)
  -- the geodesic equation along segments
  have hray' (b : V) (hb : b ∈ ball (0 : V) r) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      fderiv ℝ (fderiv ℝ G) (t • b) b b =
        -christoffel g (G (t • b)) (fderiv ℝ G (t • b) b) (fderiv ℝ G (t • b) b) := by
    have h := hray (t • b) (hseg b hb t ⟨ht.1.le, ht.2.le⟩)
    simp only [map_smul, smul_apply, smul_smul, ← smul_neg] at h
    exact smul_right_injective V (mul_ne_zero ht.1.ne' ht.1.ne') h
  -- the speed is constant along rays
  have hspeed (b : V) (hb : b ∈ ball (0 : V) r) :
      g (G b) (fderiv ℝ G b b) (fderiv ℝ G b b) = g (G 0) b b := by
    set σ : ℝ → ℝ := fun t ↦ g (G (t • b)) (fderiv ℝ G (t • b) b) (fderiv ℝ G (t • b) b)
      with hσ
    have hσd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivAt_apply_apply (hg _ (hseg b hb t ht))
      (hcurve b t (hseg b hb t ht)) (hvel b b t (hseg b hb t ht)) (hvel b b t (hseg b hb t ht))
    have hσ0 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt σ 0 t := by
      convert hσd t ⟨ht.1.le, ht.2.le⟩ using 1
      rw [hcompat _ (hseg b hb t ⟨ht.1.le, ht.2.le⟩), hray' b hb t ht, map_neg, neg_apply,
        map_neg]
      ring
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope σ (fun _ ↦ (0 : ℝ)) zero_lt_one
      (fun t ht ↦ (hσd t ht).continuousAt.continuousWithinAt) hσ0
    have h10 : σ 1 = σ 0 := by
      rw [sub_zero, div_one] at hc'
      linarith
    simpa [hσ, hG0] using h10
  -- the speed identity, differentiated across rays
  have hI1 (b : V) (hb : b ∈ ball (0 : V) r) (a : V) :
      fderiv ℝ g (G b) (fderiv ℝ G b a) (fderiv ℝ G b b) (fderiv ℝ G b b) +
          g (G b) (fderiv ℝ (fderiv ℝ G) b a b + fderiv ℝ G b a) (fderiv ℝ G b b) +
          g (G b) (fderiv ℝ G b b) (fderiv ℝ (fderiv ℝ G) b a b + fderiv ℝ G b a) =
        g (G 0) a b + g (G 0) b a := by
    have e : b + (0 : ℝ) • a = b := by simp
    have hp : HasDerivAt (fun s : ℝ ↦ b + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add b
    have hc : HasDerivAt (fun s : ℝ ↦ G (b + s • a)) (fderiv ℝ G b a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := G) (l' := fderiv ℝ G b) 0 (hD1 b hb) hp e.symm
    have hd : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (b + s • a))
        (fderiv ℝ (fderiv ℝ G) b a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) b) 0
        (hD2 b hb) hp e.symm
    have hu : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (b + s • a) (b + s • a))
        (fderiv ℝ (fderiv ℝ G) b a b + fderiv ℝ G b a) 0 := by
      convert hd.clm_apply hp using 1
      rw [e]
    have hQ := hasDerivAt_apply_apply (g := g) (by rw [e]; exact hg b hb) hc hu hu
    have hq₀ := hasDerivAt_apply_apply (g := g) (c := fun _ : ℝ ↦ G 0) (c' := 0)
      (hg 0 h0B) (hasDerivAt_const 0 (G 0)) hp hp
    have hev : (fun s : ℝ ↦ g (G (b + s • a)) (fderiv ℝ G (b + s • a) (b + s • a))
        (fderiv ℝ G (b + s • a) (b + s • a))) =ᶠ[𝓝 0]
        fun s ↦ g (G 0) (b + s • a) (b + s • a) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ b + s • a) 0 := hp.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (by rw [e]; exact hBo.mem_nhds hb)] with s hs
      exact hspeed _ hs
    have h := hQ.unique (hq₀.congr_of_eventuallyEq hev)
    simpa [e] using h
  -- the derivative of `t ↦ t g(dG(t y) y, dG(t y) a)` is `g(G 0)(y, a)`
  set f : ℝ → ℝ := fun t ↦ t * g (G (t • y)) (fderiv ℝ G (t • y) y) (fderiv ℝ G (t • y) a)
    with hf
  have hfd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hasDerivAt_id t).mul
    (hasDerivAt_apply_apply (hg _ (hseg y hy t ht)) (hcurve y t (hseg y hy t ht))
      (hvel y y t (hseg y hy t ht)) (hvel y a t (hseg y hy t ht)))
  have hf' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (g (G 0) y a) t := by
    have hz := hseg y hy t ⟨ht.1.le, ht.2.le⟩
    have hI := hI1 (t • y) hz a
    simp only [map_smul, smul_apply, map_add, add_apply, smul_eq_mul] at hI
    rw [hcompat _ hz] at hI
    refine (hfd t ⟨ht.1.le, ht.2.le⟩).congr_deriv ?_
    rw [hcompat _ hz, hray' y hy t ht, map_neg, neg_apply]
    set z := t • y
    set T := fderiv ℝ G z y
    set A := fderiv ℝ G z a
    have e1 : g (G z) (christoffel g (G z) A T) T = g (G z) T (christoffel g (G z) T A) := by
      rw [hgsym z hz, hΓs z hz A T]
    have e2 : g (G z) T (christoffel g (G z) A T) = g (G z) T (christoffel g (G z) T A) := by
      rw [hΓs z hz A T]
    have e3 : g (G z) (fderiv ℝ (fderiv ℝ G) z a y) T =
        g (G z) T (fderiv ℝ (fderiv ℝ G) z y a) := by
      rw [hgsym z hz, hsym z hz a y]
    have e4 : g (G z) T (fderiv ℝ (fderiv ℝ G) z a y) =
        g (G z) T (fderiv ℝ (fderiv ℝ G) z y a) := by
      rw [hsym z hz a y]
    have e5 : g (G z) A T = g (G z) T A := hgsym z hz A T
    have e6 : g (G 0) a y = g (G 0) y a := hgsym 0 h0B a y
    apply mul_left_cancel₀ ht.1.ne'
    simp only [id]
    linear_combination (1 / 2) * hI - (1 / 2) * t ^ 2 * e1 - (1 / 2) * t ^ 2 * e2 -
      (1 / 2) * t ^ 2 * e3 - (1 / 2) * t * e5 - (1 / 2) * t ^ 2 * e4 + (1 / 2) * t * e6
  obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ g (G 0) y a) zero_lt_one
    (fun t ht ↦ (hfd t ht).continuousAt.continuousWithinAt) hf'
  have hf1 : f 1 = g (G y) (fderiv ℝ G y y) (fderiv ℝ G y a) := by simp [hf]
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf1, hf0, sub_zero, sub_zero, div_one] at hc'
  exact hc'.symm

end

end VectorSpace

end PseudoRiemannian

/-! ### The Gauss lemma for the exponential map -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

public section

/-- `exp_p` read in the chart at `p`: for the Levi-Civita connection of a pseudo-Riemannian
manifold, `C^n` on a `C^(n+2)` manifold (`2 ≤ n`), there are `r > 0` and a `C^n` map `G` on
`ball 0 r ⊆ T_pM = E`, with values in the chart target, such that `exp_p = φ⁻¹ ∘ G` on the ball,
`G 0 = φ p` and `dG(0) = id`; the rays of `G` solve the geodesic equations
`d²G(y)(y, y) = -Γ(dG(y) y, dG(y) y)` of the metric in the chart, and the chart readout of
`d(exp_p)_v` is `dG(v)`. Here `G = X(φ p, ·)` (`CovariantDerivative.exists_exp_eq_extChartAt_symm`)
and the rays are geodesics (`CovariantDerivative.exp_smul_velocity`). -/
theorem exists_extChartAt_exp (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 2 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∃ G : E → E, ContDiffOn ℝ n G (ball 0 r) ∧
      (∀ y ∈ ball (0 : E) r, G y ∈ (extChartAt I p).target ∧
        cov.exp ⟨p, y⟩ = (extChartAt I p).symm (G y)) ∧
      G 0 = extChartAt I p p ∧ fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ y ∈ ball (0 : E) r, fderiv ℝ (fderiv ℝ G) y y y =
        -christoffel (metricInChart I p) (G y) (fderiv ℝ G y y) (fderiv ℝ G y y)) ∧
      ∀ v ∈ ball (0 : E) r, ∀ u : E,
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (cov.exp ⟨p, v⟩)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v u) = fderiv ℝ G v u := by
  have hn1' : 1 ≤ n := le_trans (by norm_num) hn
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn1'
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (show (1 : ℕ∞ω) ≤ 2 by norm_num) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  obtain ⟨V, hV, hV0, X, hX, hXT, hexp⟩ :=
    cov.exists_exp_eq_extChartAt_symm hn1' (p := p) BoundarylessManifold.isInteriorPoint
  set φ := extChartAt I p with hφ
  set eT := trivializationAt E (TangentSpace I) p with heT
  set z₀ := φ p with hz₀
  set G : E → E := fun w ↦ X (z₀, w) with hGdef
  set Vf : Set E := (fun w : E ↦ (z₀, w)) ⁻¹' V with hVf
  have hVfo : IsOpen Vf := hV.preimage (continuous_const.prodMk continuous_id)
  have h0Vf : (0 : E) ∈ Vf := hV0
  have hpw (w : E) : (eT ⟨p, w⟩).2 = w := TangentBundle.trivializationAt_mk_self_snd (I := I) p w
  have hexpV (w : E) (hw : w ∈ Vf) := hexp ⟨p, w⟩ (mem_chart_source H p) (by rw [hpw]; exact hw)
  have hGT (w : E) (hw : w ∈ Vf) : G w ∈ φ.target := hXT hw
  have hrep (w : E) (hw : w ∈ Vf) : cov.exp ⟨p, w⟩ = φ.symm (G w) := by
    rw [(hexpV w hw).2, hpw]
  have hGn : ContDiffOn ℝ n G Vf :=
    hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw ↦ hw
  have hGd : ContDiffOn ℝ 2 G Vf :=
    hGn.of_le (by simpa using (WithTop.coe_le_coe.mpr hn : ((2 : ℕ∞) : ℕ∞ω) ≤ n))
  -- `dG(0) = id` and `G 0 = φ p`
  have hφexp : (fun w : E ↦ φ (cov.exp ⟨p, w⟩)) =ᶠ[𝓝 0] G := by
    filter_upwards [hVfo.mem_nhds h0Vf] with w hw
    rw [hrep w hw]
    exact φ.right_inv (hGT w hw)
  have hG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E :=
    ((cov.hasFDerivAt_extChartAt_exp (p := p) BoundarylessManifold.isInteriorPoint)
      |>.congr_of_eventuallyEq hφexp.symm).fderiv
  have hGz : G 0 = z₀ := by
    rw [← hφexp.eq_of_nhds]
    exact congrArg φ (cov.exp_zero p)
  -- a ball inside `Vf`
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hVfo 0 h0Vf
  -- the metric in the chart
  set g := metricInChart I p with hgdef
  have hgopen : IsOpen φ.target := isOpen_extChartAt_target p
  -- the rays of `G` are geodesics
  have hray (y : E) (hy : y ∈ ball (0 : E) r) : fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y) := by
    have hyV := hrB hy
    obtain ⟨γ, hvel, s, hs, hsc, hs01, hgeo⟩ := (hexpV y hyV).1
    have h0s : (0 : ℝ) ∈ s := hs01 ⟨le_rfl, zero_le_one⟩
    have h1s : (1 : ℝ) ∈ s := hs01 ⟨zero_le_one, le_rfl⟩
    -- along `s`, `γ` is the ray of `exp_p` through `y`
    have hexpγ (t : ℝ) (ht : t ∈ s) : cov.exp ⟨p, t • y⟩ = γ t := by
      have h := cov.exp_smul_velocity hs hsc h0s (fun t ht ↦ (hgeo t ht).1)
        (fun t ht ↦ (hgeo t ht).2) ht
      have hpt : (⟨γ 0, t • (velocity I γ 0).2⟩ : TangentBundle I M) = ⟨p, t • y⟩ := by
        change (⟨(velocity I γ 0).proj, t • (velocity I γ 0).2⟩ : TangentBundle I M) = _
        rw [hvel]
        rfl
      rwa [hpt] at h
    set J := s ∩ (fun t : ℝ ↦ t • y) ⁻¹' Vf with hJdef
    have hJ : IsOpen J := hs.inter (hVfo.preimage (continuous_id.smul continuous_const))
    have h1J : (1 : ℝ) ∈ J := ⟨h1s, by simpa using hyV⟩
    have hloc : (φ ∘ γ) =ᶠ[𝓝 1] fun t ↦ G (t • y) := by
      filter_upwards [hJ.mem_nhds h1J] with t ht
      rw [Function.comp_apply, ← hexpγ t ht.1, hrep _ ht.2, φ.right_inv (hGT _ ht.2)]
    have hγs : γ 1 ∈ (chartAt H p).source := by
      rw [← hexpγ 1 h1s, one_smul, hrep y hyV, ← extChartAt_source (I := I)]
      exact φ.map_target (hGT y hyV)
    have hode := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 1
      (cov.hasDerivAt_extChartAt_of_acceleration_eq_zero γ hγs (hgeo 1 h1s).1 (hgeo 1 h1s).2)
    -- the chart velocity of `γ` near `1` is `dG(t y) y`
    have hcurve (t : ℝ) (ht : t ∈ J) :
        HasDerivAt (fun t : ℝ ↦ G (t • y)) (fderiv ℝ G (t • y) y) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G (t • y)) t
        ((hGd.differentiableOn (by norm_num) _ ht.2).differentiableAt
          (hVfo.mem_nhds ht.2)).hasFDerivAt
        (by simpa using (hasDerivAt_id t).smul_const y)
    have hdev : deriv (φ ∘ γ) =ᶠ[𝓝 1] fun t ↦ fderiv ℝ G (t • y) y := by
      filter_upwards [hloc.deriv, hJ.mem_nhds h1J] with t h1 h2
      rw [h1, (hcurve t h2).deriv]
    have hode' : HasDerivAt (deriv (φ ∘ γ))
        (-cov.connectionCoeff p (φ (γ 1)) (deriv (φ ∘ γ) 1) (deriv (φ ∘ γ) 1)) 1 := hode
    have h2 := hode'.congr_of_eventuallyEq hdev.symm
    have hGy2 : ContDiffAt ℝ 2 G y := hGd.contDiffAt (hVfo.mem_nhds hyV)
    have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • y) y)
        (fderiv ℝ (fderiv ℝ G) y y y) 1 := by
      have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y) ((1 : ℝ) • y) := by
        rw [one_smul]
        exact ((hGy2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • y)) (fderiv ℝ (fderiv ℝ G) y y) 1 :=
        HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) y) 1 hD2
          (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)
      simpa using h1.clm_apply (hasDerivAt_const (1 : ℝ) y)
    have hz1 : φ (γ 1) = G y := by simpa using hloc.eq_of_nhds
    have hd1 : deriv (φ ∘ γ) 1 = fderiv ℝ G y y := by simpa using hdev.eq_of_nhds
    rw [h3.unique h2, hz1, hd1, hcov.connectionCoeff_eq_christoffel (hGT y hyV)]
  refine ⟨r, hr, G, hGn.mono hrB, fun y hy ↦ ⟨hGT y (hrB hy), hrep y (hrB hy)⟩, hGz, hG0, hray,
    fun v hv u ↦ ?_⟩
  have hvV := hrB hv
  set f : E → M := fun u ↦ cov.exp ⟨p, u⟩ with hf
  have hxs : f v ∈ (chartAt H p).source := by
    change cov.exp ⟨p, v⟩ ∈ _
    rw [hrep v hvV, ← extChartAt_source (I := I)]
    exact φ.map_target (hGT v hvV)
  -- the chart readout of `d(exp_p)_v` is `dG(v)`
  have hfeq : f =ᶠ[𝓝 v] φ.symm ∘ G := by
    filter_upwards [hVfo.mem_nhds hvV] with u hu using hrep u hu
  have hφf : φ ∘ f =ᶠ[𝓝 v] G := by
    filter_upwards [hVfo.mem_nhds hvV] with u hu
    change φ (cov.exp ⟨p, u⟩) = G u
    rw [hrep u hu, φ.right_inv (hGT u hu)]
  have hGv : DifferentiableAt ℝ G v :=
    (hGd.differentiableOn (by norm_num) _ hvV).differentiableAt (hVfo.mem_nhds hvV)
  have hfm : MDifferentiableAt 𝓘(ℝ, E) I f v := by
    have hs : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (G v) :=
      (mdifferentiableOn_extChartAt_symm (I := I) (x := p) (G v) (hGT v hvV)).mdifferentiableAt
        (hgopen.mem_nhds (hGT v hvV))
    exact (hs.comp v hGv.mdifferentiableAt).congr_of_eventuallyEq hfeq
  have hc := mfderiv_comp v (mdifferentiableAt_extChartAt (I := I) hxs) hfm
  rw [hφf.mfderiv_eq, mfderiv_eq_fderiv] at hc
  rw [← VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hxs]
  exact (ContinuousLinearMap.ext_iff.mp hc u).symm

/-- `exp_p` read in the chart at `p`, on a small ball: `exists_extChartAt_exp` with the ball
shrunk so that `exp_p` maps it into a prescribed neighbourhood `s` of `p`. -/
theorem exists_extChartAt_exp_of_mem_nhds (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 2 ≤ n)
    (p : M) {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ r > (0 : ℝ), ∃ G : E → E, ContDiffOn ℝ n G (ball 0 r) ∧
      (∀ y ∈ ball (0 : E) r, G y ∈ (extChartAt I p).target ∧
        cov.exp ⟨p, y⟩ = (extChartAt I p).symm (G y) ∧ (extChartAt I p).symm (G y) ∈ s) ∧
      G 0 = extChartAt I p p ∧ fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ y ∈ ball (0 : E) r, fderiv ℝ (fderiv ℝ G) y y y =
        -christoffel (metricInChart I p) (G y) (fderiv ℝ G y y) (fderiv ℝ G y y)) ∧
      ∀ v ∈ ball (0 : E) r, ∀ u : E,
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (cov.exp ⟨p, v⟩)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v u) = fderiv ℝ G v u := by
  obtain ⟨r, hr, G, hGn, hGT, hGz, hG0, hray, hread⟩ := hcov.exists_extChartAt_exp hn p
  have hGc : ContinuousAt G 0 := hGn.continuousOn.continuousAt (ball_mem_nhds _ hr)
  have hc : ContinuousAt ((extChartAt I p).symm ∘ G) 0 :=
    ContinuousAt.comp (by rw [hGz]; exact continuousAt_extChartAt_symm p) hGc
  have hs' : s ∈ 𝓝 (((extChartAt I p).symm ∘ G) 0) := by
    rw [Function.comp_apply, hGz, extChartAt_to_inv]
    exact hs
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : E) hr) (hc.preimage_mem_nhds hs'))
  refine ⟨ρ, hρ, G, hGn.mono fun y hy ↦ (hρs hy).1, fun y hy ↦
    ⟨(hGT y (hρs hy).1).1, (hGT y (hρs hy).1).2, (hρs hy).2⟩, hGz, hG0,
    fun y hy ↦ hray y (hρs hy).1, fun v hv ↦ hread v (hρs hv).1⟩

/-- The **Gauss lemma** (O'Neill, Lemma 5.1, on a ball): for a `C^n` Levi-Civita connection,
`2 ≤ n`, of a metric of any signature on a `C^(n+2)` manifold, there is a ball around `0` in
`T_pM = E` on which the differential of `exp_p` preserves the pairing with the radial direction,
`⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`. O'Neill states it on the whole domain of `exp_p`. It is
the coordinate statement
`PseudoRiemannian.apply_fderiv_self_fderiv_eq` for `exp_p` read in the chart at `p`, whose rays are
geodesics (`CovariantDerivative.exp_smul_velocity`). -/
theorem exists_inner_mfderiv_exp (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 2 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∀ v ∈ ball (0 : E) r, ∀ w : E,
      pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v v)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v w) =
        pseudoInner ℝ (show TangentSpace I p from v) (show TangentSpace I p from w) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  obtain ⟨r, hr, G, hGn, hGT, hGz, hG0, hray, hread⟩ := hcov.exists_extChartAt_exp hn p
  set φ := extChartAt I p with hφ
  set eT := trivializationAt E (TangentSpace I) p with heT
  set g := metricInChart I p with hgdef
  have hgopen : IsOpen φ.target := isOpen_extChartAt_target p
  have hg (y : E) (hy : y ∈ ball (0 : E) r) : DifferentiableAt ℝ g (G y) :=
    ((contDiffOn_metricInChart (n := 1) p).differentiableOn one_ne_zero).differentiableAt
      (hgopen.mem_nhds (hGT y hy).1)
  have hgs (y : E) (hy : y ∈ ball (0 : E) r) : ∀ᶠ z in 𝓝 (G y), ∀ u v, g z u v = g z v u := by
    filter_upwards [hgopen.mem_nhds (hGT y hy).1] with z hz using metricInChart_comm hz
  have hgi (y : E) (hy : y ∈ ball (0 : E) r) : (g (G y)).IsInvertible :=
    isInvertible_metricInChart (hGT y hy).1
  refine ⟨r, hr, fun v hv w ↦ ?_⟩
  have hxs : cov.exp ⟨p, v⟩ ∈ (chartAt H p).source := by
    rw [(hGT v hv).2, ← extChartAt_source (I := I)]
    exact φ.map_target (hGT v hv).1
  have hfv : φ (cov.exp ⟨p, v⟩) = G v := by
    rw [(hGT v hv).2, φ.right_inv (hGT v hv).1]
  have hp0 (u : E) : eT.continuousLinearMapAt ℝ p (show TangentSpace I p from u) = u := by
    rw [eT.continuousLinearMapAt_apply_of_mem (R := ℝ) (by simp [heT])]
    exact TangentBundle.trivializationAt_mk_self_snd (I := I) p u
  rw [inner_eq_metricInChart hxs, inner_eq_metricInChart (mem_chart_source H p), hread v hv,
    hread v hv, hfv, hp0, hp0]
  have h := apply_fderiv_self_fderiv_eq (g := g) (G := G) (r := r)
    (hGn.of_le (by simpa using (WithTop.coe_le_coe.mpr hn : ((2 : ℕ∞) : ℕ∞ω) ≤ n))) hg hgs hgi
    hG0 hray hv w
  rw [hGz] at h
  exact h

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

end Manifold
