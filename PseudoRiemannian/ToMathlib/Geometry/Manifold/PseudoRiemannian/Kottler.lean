/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.Einstein

/-!
# Static vacua: Schwarzschild, Kottler, Tangherlini and topological black holes

The Kottler spacetime (Schwarzschild–de Sitter for `Λ > 0`, Schwarzschild–anti-de Sitter for
`Λ < 0`) is the warped product of the static base `-F(r) dt² + dr² / F(r)` with a surface `F`,
warped by the radial coordinate `r`, with
`F(r) = k - 2m / r - Λ r² / 3`.
When the surface is Einstein, `Ric^F = k g_F` (the unit sphere for `k = 1`; flat and hyperbolic
surfaces for `k = 0, -1`), it solves the vacuum equation `G + Λ g = 0` for every mass `m`,
wherever `r > 0` and `F(r) ≠ 0`. This is the classical family of static black holes of general
relativity with a cosmological constant, spherical, planar and hyperbolic horizons included. The
statements hold for every Levi-Civita connection of the metric, so they are Einstein's vacuum
equation of the metric, `PseudoRiemannian.SatisfiesEinstein _ _ Λ 1 0`
(`IsLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). The hypotheses force
`F ≠ 0` on the base (`ne_zero_of_static_opens`), so for parameters with `F ≡ 0` on `r > 0`, which
for the Kottler lapse are `k = m = Λ = 0` alone (`exists_kottler_ne_zero_iff`), only the empty
base qualifies.

The same holds in every spacetime dimension `n + 3 ≥ 3`, with an Einstein fibre of dimension
`n + 1`, `Ric^F = n k g_F`, and the Tangherlini lapse
`F(r) = k - 2m / rⁿ - 2Λ r² / ((n + 1)(n + 2))`; for `n = 0` this is the static BTZ black hole,
whose lapse `k - 2m - Λ r²` vanishes identically for `k = 2m`, `Λ = 0`.

The proof is the reduction of the vacuum equation over a two-dimensional base
(`IsWarpedProduct.einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two`) evaluated on the
static base, where the radial coordinate has, for any lapse `f`,
* `H^r = (f' / 2) g`: `r` is concircular;
* `Δr = f'` and `⟪grad r, grad r⟫ = f`;
and `scal = -f''` (`IsLeviCivitaConnection.scalarCurvature_of_static_opens`). The three
conditions of the reduction then read `f' = n (k - f) / r - 2Λ r / (n + 1)`, which the
Tangherlini lapse solves, and a second-order equation that its mass terms satisfy through
`-n(n - 1) + 2n² - n(n + 1) = 0`.

## Main statements

* `PseudoRiemannian.gradient_snd_of_static_opens`, `inner_gradient_snd_of_static_opens`: the
  gradient of the radial coordinate is `f ∂_r`, of square `f`.
* `CovariantDerivative.IsLeviCivitaConnection.hessian_snd_of_static_opens`: **`H^r = (f' / 2) g`**;
  `laplacian_snd_of_static_opens`: `Δr = f'`.
* `PseudoRiemannian.IsWarpedProduct.isEinsteinVacuum_of_tangherlini`: **the static black hole with
  an Einstein horizon solves the vacuum equation with cosmological constant `Λ`**, in every
  dimension `≥ 3`.
* `PseudoRiemannian.IsWarpedProduct.isEinsteinVacuum_of_kottler`: the four-dimensional case,
  Schwarzschild–(anti-)de Sitter with spherical, planar or hyperbolic horizon.
* `PseudoRiemannian.exists_kottler_ne_zero_iff`: the Kottler lapse vanishes identically on
  `r > 0` only for `k = m = Λ = 0`.

## References

* Friedrich Kottler, *Über die physikalischen Grundlagen der Einsteinschen Gravitationstheorie*,
  Annalen der Physik 361 (1918) 401–462.
* Frank R. Tangherlini, *Schwarzschild field in n dimensions and the dimensionality of space
  problem*, Il Nuovo Cimento 27 (1963) 636–651.
* Danny Birmingham, *Topological black holes in anti-de Sitter space*, Classical and Quantum
  Gravity 16 (1999) 1197–1205.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 13 (Schwarzschild spacetime as a warped product).
-/

open NormedSpace PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian
  TopologicalSpace TopologicalSpace.Opens Module
open scoped Manifold ContDiff Topology

/-! ### The radial coordinate of the static base -/

section StaticBase

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {f : ℝ → ℝ}
  (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), inner ℝ u v =
    g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
  (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2)

include hg hgs

namespace PseudoRiemannian

public section

/-- **The gradient of the radial coordinate** of `-f(r) dt² + dr² / f(r)` is `f ∂_r`. -/
theorem gradient_snd_of_static_opens (p : U) :
    gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm (0, f p.1.2) := by
  have h0 := ne_zero_of_static_opens hg hgs p
  rw [gradient_eq_iff]
  intro w
  rw [hg, mvfderiv_comp_val, ContinuousLinearEquiv.apply_symm_apply, hgs p p.2, fderiv_snd]
  simp only [mul_zero, zero_mul, neg_zero, zero_add, coe_snd']
  field_simp

/-- **The radial coordinate has gradient square `f`**: `⟪grad r, grad r⟫ = f(r)`. -/
theorem inner_gradient_snd_of_static_opens (p : U) :
    inner ℝ (gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p)
        (gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p) = f p.1.2 := by
  have h0 := ne_zero_of_static_opens hg hgs p
  rw [gradient_snd_of_static_opens hg hgs p, hg, ContinuousLinearEquiv.apply_symm_apply,
    hgs p p.2]
  simp only [mul_zero, neg_zero, zero_add]
  field_simp

end

end PseudoRiemannian

variable (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p.2)
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}

include hf

namespace CovariantDerivative.IsLeviCivitaConnection

public section

/-- **The radial coordinate of `-f(r) dt² + dr² / f(r)` is concircular**: `H^r = (f' / 2) g`. -/
theorem hessian_snd_of_static_opens (hcov : cov.IsLeviCivitaConnection) (p : U) :
    (cov.hessian (trivial 𝓘(ℝ, ℝ × ℝ) U ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p :
        TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) =
      (deriv f p.1.2 / 2) • PseudoInnerProductSpace.innerSL := by
  have h0 (q : ℝ × ℝ) (hq : q ∈ U) : f q.2 ≠ 0 := ne_zero_of_static_opens hg hgs ⟨q, hq⟩
  have hd : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun _ ↦ fderiv_snd
  ext u w
  have h := hcov.hessian_coord_opens hg (φ := Prod.snd) (x := p) contDiffAt_snd
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hi : (PseudoInnerProductSpace.innerSL : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) u w = inner ℝ u w := innerSL_apply u w
  simp only [smul_apply, smul_eq_mul, hi]
  rw [h, christoffel_of_static hgs U.isOpen hf h0 p.2, hd, fderiv_const_apply, hg, hgs p p.2]
  simp only [zero_apply, coe_snd', zero_sub]
  field_simp
  ring

/-- **The Laplacian of the radial coordinate** of `-f(r) dt² + dr² / f(r)` is `Δr = f'`. -/
theorem laplacian_snd_of_static_opens (hcov : cov.IsLeviCivitaConnection) (p : U) :
    cov.laplacian (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p = deriv f p.1.2 := by
  have hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  rw [hcov.isMetricCompatible.laplacian_eq_trace_hessian hr]
  change PseudoInnerProductSpace.metricTrace (cov.hessian (trivial 𝓘(ℝ, ℝ × ℝ) U ℝ)
    (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) = _
  rw [hcov.hessian_snd_of_static_opens hg hgs hf p, PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_innerSL,
    show finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) = 2 from
      (by simp [Module.finrank_prod] : finrank ℝ (ℝ × ℝ) = 2)]
  push_cast
  ring

@[deprecated (since := "2026-10-15")] alias waveOperator_snd_of_static_opens :=
  laplacian_snd_of_static_opens

end

end CovariantDerivative.IsLeviCivitaConnection

end StaticBase

/-! ### The Kottler lapse -/

namespace PseudoRiemannian

public section

/-- **The Kottler lapse `F(r) = k - 2m / r - Λ r² / 3` vanishes on all of `r > 0` only for
`k = m = Λ = 0`**: its values at `r = 1, 2, 3` are three independent linear forms in `(k, m, Λ)`.
So the region `{r > 0, F(r) ≠ 0}` of `IsWarpedProduct.isEinsteinVacuum_of_kottler` is nonempty
for all other parameters. -/
theorem exists_kottler_ne_zero_iff {k m Λ : ℝ} :
    (∃ r, 0 < r ∧ k - 2 * m / r - Λ * r ^ 2 / 3 ≠ 0) ↔ ¬(k = 0 ∧ m = 0 ∧ Λ = 0) := by
  refine ⟨fun ⟨r, _, hr⟩ ⟨hk, hm, hΛ⟩ ↦ hr (by simp [hk, hm, hΛ]), fun h ↦ ?_⟩
  by_contra! hF
  have h1 := hF 1 (by norm_num)
  have h2 := hF 2 (by norm_num)
  have h3 := hF 3 (by norm_num)
  norm_num at h1 h2 h3
  exact h ⟨by linarith, by linarith, by linarith⟩

end

end PseudoRiemannian

/-! ### The Kottler spacetime -/

section Kottler

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _) (𝓘(ℝ, ℝ × ℝ).prod IF)]
  [∀ q : F, PseudoInnerProductSpace ℝ (TangentSpace IF q)]
  [∀ x : U × F, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod IF) 1 ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _)]
  {cov : CovariantDerivative (𝓘(ℝ, ℝ × ℝ).prod IF) ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _)}
  {covB : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}
  {covF : CovariantDerivative IF EF (TangentSpace IF : F → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covB 1]
  [ContMDiffCovariantDerivative covF 1]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}

namespace PseudoRiemannian.IsWarpedProduct

public section

/-- **The static black holes of general relativity are vacua with cosmological constant `Λ`**, in
every spacetime dimension `n + 3 ≥ 3`: the warped product of the static base
`-F(r) dt² + dr² / F(r)` on `U ⊆ {r > 0}` with an Einstein manifold `F` of dimension `n + 1`,
`Ric^F = n k g_F`, warped by `r`, with lapse
`F(r) = k - 2m / rⁿ - 2Λ r² / ((n + 1)(n + 2))`, solves `G + Λ g = 0` for every Levi-Civita
connection, which is Einstein's vacuum equation of the metric
(`PseudoRiemannian.SatisfiesEinstein`). For the unit sphere (`k = 1`) this is the
Schwarzschild–Tangherlini black hole with cosmological constant; any Einstein horizon is
allowed, flat and hyperbolic ones included. For `n = 0` the fibre is a line or a circle, its
Ricci curvature vanishes for every `k`, and the lapse `F(r) = (k - 2m) - Λ r²` is the static BTZ
black hole for `Λ < 0`. The hypotheses force `F ≠ 0` on `U` (`ne_zero_of_static_opens`): where
`F ≡ 0` (`k = m = Λ = 0`; for `n = 0` also `k = 2m`, `Λ = 0`) only `U = ∅` qualifies, and the
statement is vacuous. -/
theorem isEinsteinVacuum_of_tangherlini {n : ℕ} {m k Λ : ℝ}
    (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), inner ℝ u v =
      g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
    (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v =
      -((k - 2 * m / p.2 ^ n - 2 * Λ * p.2 ^ 2 / ((n + 1) * (n + 2))) * (u.1 * v.1)) +
        u.2 * v.2 / (k - 2 * m / p.2 ^ n - 2 * Λ * p.2 ^ 2 / ((n + 1) * (n + 2))))
    (hW : IsWarpedProduct 𝓘(ℝ, ℝ × ℝ) IF F (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)))
    (hcov : cov.IsLeviCivitaConnection) (hcovB : covB.IsLeviCivitaConnection)
    (hcovF : covF.IsLeviCivitaConnection) (hd : finrank ℝ EF = n + 1)
    (hRicF : ∀ q : F, covF.ricci q = (n * k) • PseudoInnerProductSpace.innerSL) :
    cov.IsEinsteinVacuum Λ := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  set L : ℝ → ℝ := fun r ↦ k - 2 * m / r ^ n - 2 * Λ * r ^ 2 / ((n + 1) * (n + 2)) with hL
  have hgs' : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(L p.2 * (u.1 * v.1)) + u.2 * v.2 / L p.2 :=
    hgs
  have hpos (q : ℝ × ℝ) (hq : q ∈ U) : 0 < q.2 := hW.pos ⟨q, hq⟩
  have hL1 (r : ℝ) (hr : r ≠ 0) :
      HasDerivAt L (2 * m * n / r ^ (n + 1) - 4 * Λ * r / ((n + 1) * (n + 2))) r := by
    have hnr : (n : ℝ) * r ^ (n - 1) = n * r ^ n / r := by
      rcases n with _ | j
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
    have h := ((hasDerivAt_const r k).sub
      (((hasDerivAt_pow n r).inv (pow_ne_zero n hr)).const_mul (2 * m))).sub
      ((hasDerivAt_pow 2 r).const_mul (2 * Λ / ((n + 1) * (n + 2))))
    convert h using 1
    · funext s
      simp only [hL, div_eq_mul_inv, Pi.sub_apply, Pi.inv_apply]
      ring
    · rw [hnr]
      field_simp
      ring
  have hL2 (r : ℝ) (hr : r ≠ 0) :
      deriv (deriv L) r = -2 * m * n * (n + 1) / r ^ (n + 2) - 4 * Λ / ((n + 1) * (n + 2)) := by
    have hev : deriv L =ᶠ[𝓝 r]
        fun s ↦ 2 * m * n / s ^ (n + 1) - 4 * Λ * s / ((n + 1) * (n + 2)) := by
      filter_upwards [isOpen_ne.mem_nhds hr] with s hs using (hL1 s hs).deriv
    rw [hev.deriv_eq]
    have h := (((hasDerivAt_pow (n + 1) r).inv (pow_ne_zero _ hr)).const_mul (2 * m * n)).sub
      ((hasDerivAt_id r).const_mul (4 * Λ / ((n + 1) * (n + 2))))
    convert h.deriv using 1
    · congr 1
      funext s
      simp only [div_eq_mul_inv, id, Pi.sub_apply, Pi.inv_apply]
      ring
    · simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  have hLC (q : ℝ × ℝ) (hq : q ∈ U) : ContDiffAt ℝ 2 L q.2 := by
    have hq0 := (hpos q hq).ne'
    have hp (j : ℕ) : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ j) q.2 := contDiffAt_id.pow j
    exact (contDiffAt_const.sub (contDiffAt_const.div (hp n) (pow_ne_zero n hq0))).sub
      ((contDiffAt_const.mul (hp 2)).div_const _)
  have h0 (q : ℝ × ℝ) (hq : q ∈ U) : L q.2 ≠ 0 := ne_zero_of_static_opens hg hgs' ⟨q, hq⟩
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) :=
    (isContMDiffPseudoRiemannianBundle_iff_contDiffOn hg).mpr (contDiffOn_of_static hgs' hLC h0)
  have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
  refine isEinsteinVacuum_iff.2 fun x ↦ ?_
  have hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) x.1 :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  have hx0 := (hpos x.1.1 x.1.2).ne'
  rw [hW.einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two hcov hcovB hcovF
    (by simp [Module.finrank_prod]) (hRicF x.2) hr Λ,
    hcovB.hessian_snd_of_static_opens hg hgs' hLC x.1,
    hcovB.laplacian_snd_of_static_opens hg hgs' hLC x.1,
    inner_gradient_snd_of_static_opens hg hgs' x.1,
    hcovB.scalarCurvature_of_static_opens hg hgs' hLC x.1, (hL1 _ hx0).deriv, hL2 _ hx0, hd]
  refine ⟨rfl, ?_, ?_⟩ <;> · simp only [Function.comp_apply, hL]; push_cast; field_simp; ring

/-- **The Kottler spacetime is a vacuum with cosmological constant `Λ`**: the warped product of
the static base `-F(r) dt² + dr² / F(r)` on `U ⊆ {r > 0}` with a surface `F` satisfying
`Ric^F = k g_F`, warped by `r`, with lapse `F(r) = k - 2m / r - Λ r² / 3`, solves
`G + Λ g = 0` for every Levi-Civita connection, Einstein's vacuum equation of the metric
(`PseudoRiemannian.SatisfiesEinstein`). For `k = 1` and the unit sphere this is
Schwarzschild–de Sitter (`Λ > 0`), Schwarzschild (`Λ = 0`) and Schwarzschild–anti-de Sitter
(`Λ < 0`); `k = 0, -1` give the planar and hyperbolic black holes. At `k = m = Λ = 0` the lapse
vanishes identically and only `U = ∅` qualifies (`ne_zero_of_static_opens`); for all other
parameters the region `{r > 0, F(r) ≠ 0}` is nonempty (`exists_kottler_ne_zero_iff`). -/
theorem isEinsteinVacuum_of_kottler {m k Λ : ℝ}
    (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), inner ℝ u v =
      g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
    (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v =
      -((k - 2 * m / p.2 - Λ * p.2 ^ 2 / 3) * (u.1 * v.1)) +
        u.2 * v.2 / (k - 2 * m / p.2 - Λ * p.2 ^ 2 / 3))
    (hW : IsWarpedProduct 𝓘(ℝ, ℝ × ℝ) IF F (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)))
    (hcov : cov.IsLeviCivitaConnection) (hcovB : covB.IsLeviCivitaConnection)
    (hcovF : covF.IsLeviCivitaConnection) (hd : finrank ℝ EF = 2)
    (hRicF : ∀ q : F, covF.ricci q = k • PseudoInnerProductSpace.innerSL) :
    cov.IsEinsteinVacuum Λ := by
  have e (r : ℝ) : k - 2 * m / r - Λ * r ^ 2 / 3 =
      k - 2 * m / r ^ 1 - 2 * Λ * r ^ 2 / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2)) := by
    push_cast
    ring
  refine isEinsteinVacuum_of_tangherlini (n := 1) hg (fun p hp u v ↦ by rw [hgs p hp, e]) hW hcov
    hcovB hcovF hd fun q ↦ ?_
  rw [hRicF q, Nat.cast_one, one_mul]

end

end PseudoRiemannian.IsWarpedProduct

end Kottler
