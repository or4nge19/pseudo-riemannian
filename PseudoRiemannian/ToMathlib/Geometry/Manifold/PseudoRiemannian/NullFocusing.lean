/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.ODE.SturmComparison
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.NullFrame
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullConvergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullCutArea
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Focusing and the clock inequality of a null geodesic congruence

For an affinely parametrized null geodesic field `X` of a metric, torsion-free connection, with
expansion `θ = div X`, this file owns the consequences of the Raychaudhuri equation along one
generator `γ`, for a cut of any dimension `n = card ι` (a spacetime of dimension `n + 2`):

* `CovariantDerivative.hasDerivAt_expansion`: `(θ ∘ γ)' = X θ`.
* `CovariantDerivative.affine_duration_lt_of_negative_expansion`: **focusing**. A twist-free
  congruence under null convergence, converging at `γ a`, is regular for an affine duration less
  than `(dim M - 2) / |θ(γ a)|`.
* `CovariantDerivative.hasDerivAt_arealRadius`: **area transport**. For `n` Lie-transported
  connecting fields `e` with Gram matrix `G` (`cutGram`), the areal radius
  `ρ = (det G)^{1/(2n)}` (`arealRadius`) has `ρ' = ρ θ / n`.
* `CovariantDerivative.hasDerivAt_arealRadius_velocity`: **the per-ray Jacobi equation**
  `(ρ θ / n)' = -ρ (tr σ² + Ric(X, X)) / n`.
* `CovariantDerivative.clock_comparison_arealRadius`: **the clock inequality**
  `ρ(b) - ρ(a) ≤ ρ'(a) (b - a)`, with equality exactly when the shear and the null Ricci
  curvature vanish on `(a, b)`. The product of areal radius and affine time is the clock of
  Chandrasekaran's null-cone quantization (arXiv:2611.34924, §3; section number not checked
  against the source).

In dimension four (`ι = Fin 2`) the areal radius is `√√det G`, and the three statements are
`CovariantDerivative.hasDerivAt_cutRadius`, `hasDerivAt_cutRadius_velocity` and
`clock_comparison_of_null_congruence`, corollaries of the general ones.

The connecting fields determine the area per unit reference solid angle, and their coordinates
may deform; the shear is evaluated in a second, pointwise orthonormal screen frame. Neither
angular frame is required to be differentiable in the affine time. The cut is nondegenerate,
`det G ≠ 0`, because the frame `c` is adapted to `X` (`det_cutGram_ne_zero`, in
`NullCutArea.lean`); against the orthonormal screen frame `o` it is positive, `det G = (det M)²`
for the screen coordinates `M` of the connecting fields
(`PseudoInnerProductSpace.gram_eq_transpose_mul`). So no optical theorem of this file or of
`NullCutArea.lean` assumes a condition on `det G`; only the matrix lemma
`Matrix.hasDerivAt_sqrt_det_of_deformation` asks `det G ≠ 0`, FORCED there. The one-variable
comparison is `sub_le_mul_sub_and_eq_iff_of_hasDerivAt`.

Junk values. `arealRadius` is a `Real.rpow`; the derivative identities hold for either sign of
`det G`. For an empty cut (`n = 0`, dimension two) `ρ = 1`, the divisions by `n` are `x / 0 = 0`,
both sides of the two derivative identities are `0`, and the rigidity clause of the clock
inequality is the vanishing of `Ric(X, X)`, which holds because `θ` is the trace of an empty
matrix.

## Hypotheses

All conditions are imposed on the open segment `(a, b)` only, so a vertex of a cone may sit at an
endpoint: there the radius `r` and its slope `p` enter through continuity, and `r` need equal
the areal radius only inside.

* `hab : a ≤ b`. FORCED in the clock inequality: for `b < a` the segment is empty, no condition
  constrains `p a`, and `r b - r a ≤ p a * (b - a)` fails for large `p a`. The focusing bound
  needs none: for `b < a` it holds because `-(dim M - 2) / θ(γ a) > 0`.
* `hRic`, null convergence `0 ≤ Ric(X, X)`. FORCED: on a shear-free ray with `Ric(X, X) < 0` the
  per-ray equation `ρ'' = -ρ (tr σ² + Ric(X, X)) / n` gives `ρ'' > 0`, hence
  `ρ(b) - ρ(a) > ρ'(a) (b - a)` for `a < b`.
* `htwist` (symmetry of `∇X` on the orthonormal screen). FORCED: Robinson's congruence of
  Minkowski space (I. Robinson, J. Math. Phys. 2 (1961); Penrose–Rindler, *Spinors and
  Space-Time* vol. 2, §7.3; sections not checked against the sources) is a shear-free, twisting
  null geodesic congruence. Its trace-free optical matrix is `ω J`, `J` the rotation by `π / 2`,
  so `tr σ² = -2 ω² < 0` while `Ric = 0`; the per-ray equation then gives `ρ'' > 0` and the clock
  inequality fails for `a < b`. Symmetry is what makes `tr σ² ≥ 0` with equality iff `σ = 0`
  (`Matrix.IsSymm.traceFreePart_sq_nonneg_eq_zero_iff`). It holds for hypersurface-orthogonal
  congruences, in particular for light cones.
* `hfields`: the geodesic condition `∇_X X = 0` near `γ t` is FORCED. On the outgoing light cone
  of the origin of Minkowski space the field `X = r (∂_t + ∂_r)` is null, pregeodesic and not
  affine (`∇_X X = X`); the rotations are Lie-transported, the areal radius along an integral
  curve is `r = e^s`, strictly convex, and `Ric = 0`, `σ = 0`, so the clock inequality fails.
  The integral-curve condition `(velocity I γ t).2 = X (γ t)` is FORCED: on the converging
  Minkowski cone of `tests/MinkowskiCone.lean`, whose generator `gen R` has areal radius `R - t`,
  the curve `t ↦ gen R (-t²)` has areal radius `R + t²`, strictly convex. In the focusing bound
  `hc` is FORCED: `θ(γ a)` enters the conclusion and is otherwise unrelated to the segment.
* `hm`, metric compatibility. FORCED in the transport statements `hasDerivAt_det_cutGram`,
  `hasDerivAt_cutArea`, `hasDerivAt_arealRadius`, `hasDerivAt_arealRadius_velocity` and their
  dimension-four forms: on Minkowski space `∇'_v Y = ∇_v Y + ⟪v, Y⟫ Z`, `Z` constant, is
  torsion-free and not metric, keeps every affine null geodesic field geodesic
  (`∇'_X X = ⟪X, X⟫ Z = 0`), and has `div' X = div X + ⟪X, Z⟫`, while `G` and the Lie transport
  do not see the connection. On the cone of `tests/MinkowskiCone.lean` (`ρ = R - t`), with
  `⟪X, Z⟫ = κ ≠ 0` along the generator, `ρ' = -1 ≠ ρ div' X / 2 = -1 + κ (R - t) / 2`; the
  screen block of `∇' X` is that of `∇ X`, `Ric'(X, X) = -κ²`, and `(ρ div' X / 2)' = -κ / 2 ≠
  (R - t) κ² / 2`. ROUTE in `clock_comparison_arealRadius`, `clock_comparison_of_null_congruence`
  and `affine_duration_lt_of_negative_expansion` (the witness above breaks `hRic`).
* The remaining conditions are ROUTE: they are the hypotheses of the Raychaudhuri equation
  `CovariantDerivative.raychaudhuri_null` and of `CovariantDerivative.hasDerivAt_det_cutGram`,
  proved for a metric, torsion-free connection and a `C²` field: `cov.torsion (γ t) = 0`;
  nullity of `X` on a neighbourhood of `γ t`; `CMDiffAt 2 (T% X) (γ t)`; and `hind` in the
  focusing bound. `docs/FidelityAudit.md` records, for each, the statement that would remove
  it.
* `hcut`, `hframe`: data. `c` and `o` are the frames the conclusions are read in; the conditions
  say they are adapted to `X`, that `c` has the connecting fields as screen, and that `o` has an
  orthonormal screen (the shear is read in `o`). The Lie transport `[X, eᵢ] = 0` is FORCED: on the
  converging Minkowski cone of `tests/MinkowskiCone.lean`, with areal radius `R - t`, the fields
  `e^t eᵢ` have areal radius `e^t (R - t)`, strictly convex for `t < R - 2`.
* `2 < finrank ℝ E` in the focusing bound. FORCED: in dimension two the screen is trivial, the
  bound `(dim M - 2) / |θ|` is `0`, and the strict inequality fails at `a = b`.

Every hypothesis is checked on the converging light cone of Minkowski space in
`tests/MinkowskiCone.lean`.
-/

public section

open Bundle FiberBundle Filter Set Module
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {X : Π x : M, TangentSpace I x} {γ : ℝ → M}
  {a b : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The derivative of expansion along a generator is the directional derivative
of the divergence of the generating field. -/
theorem hasDerivAt_expansion {t : ℝ} (hx : CMDiffAt 2 (T% X) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hv : (velocity I γ t).2 = X (γ t)) :
    HasDerivAt (cov.divergence X ∘ γ) (mvfderiv I (cov.divergence X) (γ t) (X (γ t))) t := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hd : MDifferentiableAt I 𝓘(ℝ) (cov.divergence X) (γ t) :=
    ((cov.contMDiffAt (n := 1) hx hreg).mdifferentiableAt one_ne_zero).trace_bundle
  simpa only [hv] using hasDerivAt_comp_velocity hd hγ

/-- An initially converging, twist-free null congruence cannot remain regular for an
affine duration of `(dim M - 2) / |θ(a)|` under null convergence. This is an upper bound
on a regular segment, with endpoint continuity of expansion. For `b < a` the bound holds
because its right side is positive. -/
theorem affine_duration_lt_of_negative_expansion (hDim : 2 < Module.finrank ℝ E)
    (hm : cov.IsMetricCompatible) (hc : ContinuousOn (cov.divergence X ∘ γ) (Icc a b))
    (ha : cov.divergence X (γ a) < 0)
    (hfields : ∀ t ∈ Ioo a b, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0) ∧ X (γ t) ≠ 0)
    (hind : ∀ t ∈ Ioo a b, PseudoInnerProductSpace.index (TangentSpace I (γ t)) = 1)
    (hRic : ∀ t ∈ Ioo a b, 0 ≤ cov.ricci (γ t) (X (γ t)) (X (γ t)))
    (htwist : ∀ t ∈ Ioo a b, ∀ v w : PseudoInnerProductSpace.orthogonalHyperplane (X (γ t)),
      inner ℝ (cov X (γ t) v) (w : TangentSpace I (γ t)) =
        inner ℝ (v : TangentSpace I (γ t)) (cov X (γ t) w)) :
    b-a < -((Module.finrank ℝ E - 2 : ℕ) : ℝ) / cov.divergence X (γ a) := by
  let d : ℝ := (Module.finrank ℝ E - 2 : ℕ)
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.sub_pos_of_lt hDim
  rcases lt_or_ge b a with hba | hab
  · exact (sub_neg.mpr hba).trans (div_pos_of_neg_of_neg (neg_neg_of_pos hd) ha)
  apply (sub_lt_neg_div_of_deriv_le_neg_sq_div hab hd hc _ _ ha).2.2
  · intro t ht
    obtain ⟨hx, hγ, hv, -⟩ := hfields t ht
    exact (hasDerivAt_expansion (cov := cov) hx hγ hv).differentiableAt
  · intro t ht
    obtain ⟨hx, hγ, hv, htor, hg, hn, hne⟩ := hfields t ht
    have hl : PseudoInnerProductSpace.IsNull (X (γ t)) := ⟨hn.self_of_nhds, hne⟩
    have h := cov.raychaudhuri_nullScreen_le hm htor hx hg hn hne (hind t ht)
      (hRic t ht) ((cov.isSelfAdjoint_opticalEndomorphism_iff hm
        (hx.mdifferentiableAt two_ne_zero) hn _).mpr (htwist t ht))
    have he := h.1
    rw [PseudoInnerProductSpace.finrank_nullScreen hl] at he
    rw [(hasDerivAt_expansion (cov := cov) hx hγ hv).deriv]
    exact he

/-- **Area transport of the areal radius** for a cut of any dimension `n = card ι`: for
Lie-transported connecting fields of an affine null geodesic congruence, the areal radius
`ρ = (det G)^{1/(2n)}` satisfies `ρ' = ρ θ / n` along the generator. No sign of `det G` is assumed;
`det G ≠ 0` because `c` is adapted (`det_cutGram_ne_zero`). For `n = 0` both sides are `0`. -/
theorem hasDerivAt_arealRadius (hm : cov.IsMetricCompatible) {t : ℝ}
    (e : ι → Π x : M, TangentSpace I x)
    (c : Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0) :
    HasDerivAt (fun s ↦ arealRadius e (γ s))
      (arealRadius e (γ t) * cov.divergence X (γ t) / Fintype.card ι) t := by
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
  obtain ⟨hl, hnormal, hE⟩ := hcut
  have hD := cov.hasDerivAt_det_cutGram hm htor hx hg hn hγ hv e (fun i ↦ (hE i).2.1)
    (fun i ↦ (hE i).2.2) c hl hnormal (fun i ↦ (hE i).1)
  have h0 := det_cutGram_ne_zero e c hl hnormal fun i ↦ (hE i).1
  refine (hD.rpow_const (p := 1 / (2 * Fintype.card ι : ℝ)) (Or.inl h0)).congr_deriv ?_
  rw [Real.rpow_sub_one h0, arealRadius]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hι | hι
  · simp [hι]
  · field_simp

/-- **The per-ray Jacobi equation** for a cut of any dimension `n = card ι`:
`(ρ θ / n)' = -ρ (tr σ² + Ric(X, X)) / n`, with `σ` the trace-free screen block of the optical
matrix in any frame `o` adapted to the generator; it is the geometric shear when the screen
vectors of `o` are orthonormal. With `hasDerivAt_arealRadius` this is the equation
`ρ'' = -ρ (tr σ² + Ric(X, X)) / n` of each ray. For `n = 0` both sides are `0`. -/
theorem hasDerivAt_arealRadius_velocity (hm : cov.IsMetricCompatible) {t : ℝ}
    (e : ι → Π x : M, TangentSpace I x)
    (c o : Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : o none = X (γ t) ∧ ∀ v, o.repr v (some none) = -inner ℝ (X (γ t)) v) :
    let σ := Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix o o (cov X (γ t)).toLinearMap))
    HasDerivAt (fun s ↦ arealRadius e (γ s) * cov.divergence X (γ s) / Fintype.card ι)
      (-arealRadius e (γ t) *
        ((σ ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t))) / Fintype.card ι) t := by
  intro σ
  have hρ := hasDerivAt_arealRadius hm e c hfields hcut
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
  have hθ : HasDerivAt (cov.divergence X ∘ γ) (-(cov.divergence X (γ t) ^ 2) / Fintype.card ι -
      ((σ ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t)))) t := by
    apply (hasDerivAt_expansion (cov := cov) hx hγ hv).congr_deriv
    rw [(cov.raychaudhuri_null hm htor hx hg hn o hframe.1 hframe.2).2]
    simp only [σ]
    ring
  exact hρ.mul_div_of_riccati hθ

/-- **Normalized affine travel time to a cut**, for a cut of any dimension `n = card ι`. Let `r`
be continuous on `[a, b]` and equal to the areal radius `(det G)^{1/(2n)}` on `(a, b)`, and `p`
continuous with `p = r'` on `(a, b)`. Then `r(b) - r(a) ≤ p(a) (b - a)`; with `r(a) = ε r(b)` the
left side is `(1 - ε) r(b)`. Under null convergence equality holds iff the shear and the null Ricci
curvature vanish everywhere inside the segment; in vacuum only the shear condition remains. The
values of `r` and `p` at the endpoints are their continuous extensions, so a vertex may sit there.
The cut is positive inside, `det G > 0`: it is nondegenerate (`det_cutGram_ne_zero`) and equal to
`(det M)²` against the orthonormal screen of `o` (`PseudoInnerProductSpace.det_gram_nonneg`). -/
theorem clock_comparison_arealRadius (hab : a ≤ b) (hm : cov.IsMetricCompatible)
    (e : ι → Π x : M, TangentSpace I x)
    (c o : ∀ t : ℝ, Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (hfields : ∀ t ∈ Ioo a b, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0))
    (hcut : ∀ t ∈ Ioo a b, (c t) none = X (γ t) ∧
      (∀ v, (c t).repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i, (c t) (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : ∀ t ∈ Ioo a b, (o t) none = X (γ t) ∧
      (∀ v, (o t).repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i v, (o t).repr v (some (some i)) = inner ℝ ((o t) (some (some i))) v)
    (htwist : ∀ t ∈ Ioo a b, ∀ i j : ι,
      inner ℝ (o t (some (some i))) (cov X (γ t) (o t (some (some j)))) =
      inner ℝ (o t (some (some j))) (cov X (γ t) (o t (some (some i)))))
    (hRic : ∀ t ∈ Ioo a b, 0 ≤ cov.ricci (γ t) (X (γ t)) (X (γ t))) :
    let σ := fun t ↦ Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix (o t) (o t) (cov X (γ t)).toLinearMap))
    ∀ r p : ℝ → ℝ, (∀ t ∈ Ioo a b, r t = arealRadius e (γ t)) → ContinuousOn r (Icc a b) →
      ContinuousOn p (Icc a b) → (∀ t ∈ Ioo a b, p t = deriv r t) →
      r b - r a ≤ p a * (b - a) ∧ (r b - r a = p a * (b - a) ↔
        ∀ t ∈ Ioo a b, σ t = 0 ∧ cov.ricci (γ t) (X (γ t)) (X (γ t)) = 0) := by
  intro σ r p hr hrc hpc hp
  let θ := cov.divergence X ∘ γ
  let q := fun t ↦ ((σ t) ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t))
  have hrev (t : ℝ) (ht : t ∈ Ioo a b) : (fun s ↦ arealRadius e (γ s)) =ᶠ[𝓝 t] r := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hr s hs).symm
  have hρ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt r (r t * θ t / Fintype.card ι) t := by
    rw [hr t ht]
    exact (hasDerivAt_arealRadius hm e (c t) (hfields t ht) (hcut t ht)).congr_of_eventuallyEq
      (hrev t ht).symm
  have hσ (t : ℝ) (ht : t ∈ Ioo a b) :
      0 ≤ ((σ t) ^ 2).trace ∧ (((σ t) ^ 2).trace = 0 ↔ σ t = 0) := by
    apply Matrix.IsSymm.traceFreePart_sq_nonneg_eq_zero_iff
    ext i j
    simp only [Matrix.transpose_apply, Matrix.screenBlock, Matrix.submatrix_apply,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, (hframe t ht).2.2]
    exact htwist t ht j i
  have heq (t : ℝ) (ht : t ∈ Ioo a b) : p t = r t * θ t / Fintype.card ι :=
    (hp t ht).trans (hρ t ht).deriv
  have ha (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt p (-r t * (2 * q t / Fintype.card ι) / 2) t := by
    refine ((hasDerivAt_arealRadius_velocity hm e (c t) (o t) (hfields t ht) (hcut t ht)
      ⟨(hframe t ht).1, (hframe t ht).2.1⟩).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [heq u hu, hr u hu]
      rfl
    · rw [hr t ht]
      ring
  have hpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < (cutGram e (γ t)).det := by
    obtain ⟨hl, hnormal, hE⟩ := hcut t ht
    obtain ⟨hol, hon, hos⟩ := hframe t ht
    refine lt_of_le_of_ne ?_ (det_cutGram_ne_zero e (c t) hl hnormal fun i ↦ (hE i).1).symm
    have hw (i : ι) : inner ℝ ((o t) none) (e i (γ t)) = 0 := by
      have h := hnormal ((c t) (some (some i)))
      simp only [Basis.repr_self, Finsupp.single_apply, Option.some.injEq, reduceCtorEq,
        ↓reduceIte] at h
      rw [hol, ← (hE i).1]
      linarith
    exact PseudoInnerProductSpace.det_gram_nonneg (o t) (fun v ↦ by rw [hol]; exact hon v) hos hw
  have hrpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < r t := by
    rw [hr t ht]
    exact Real.rpow_pos_of_pos (hpos t ht) _
  have hq (t : ℝ) (ht : t ∈ Ioo a b) : 0 ≤ 2 * q t / Fintype.card ι :=
    div_nonneg (mul_nonneg zero_le_two (add_nonneg (hσ t ht).1 (hRic t ht))) (Nat.cast_nonneg _)
  have h := sub_le_mul_sub_and_eq_iff_of_hasDerivAt hab hrc hpc
    (fun t ht ↦ (hρ t ht).congr_deriv (heq t ht).symm) ha hrpos hq
  refine ⟨h.1, h.2.trans ?_⟩
  rcases eq_or_ne (Fintype.card ι) 0 with hι | hι
  · -- an empty cut: `σ` is an empty matrix and `θ = 0`, so Raychaudhuri gives `Ric(X, X) = 0`
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have hθ0 (s : ℝ) (hs : s ∈ Ioo a b) : cov.divergence X (γ s) = 0 := by
      obtain ⟨hx, -, -, htor, hg, hn⟩ := hfields s hs
      rw [(cov.raychaudhuri_null hm htor hx hg hn (o s) (hframe s hs).1 (hframe s hs).2.1).1]
      simp [Matrix.trace]
    refine ⟨fun _ t ht ↦ ⟨Subsingleton.elim _ _, ?_⟩, fun _ t _ ↦ by simp⟩
    obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields t ht
    have h0 : HasDerivAt (cov.divergence X ∘ γ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hθ0 s hs)
    have h1 := (hasDerivAt_expansion (cov := cov) hx hγ hv).unique h0
    rw [(cov.raychaudhuri_null hm htor hx hg hn (o t) (hframe t ht).1 (hframe t ht).2.1).2,
      hθ0 t ht] at h1
    simpa [Matrix.trace] using h1
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι
    apply forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    rw [div_eq_zero_iff, or_iff_left hn, mul_eq_zero, or_iff_right two_ne_zero,
      show q t = _ from rfl, add_eq_zero_iff_of_nonneg (hσ t ht).1 (hRic t ht), (hσ t ht).2]

/-! ### Dimension four -/

/-- **Area transport of the areal radius** in dimension four: for two Lie-transported connecting
fields of an affine null geodesic congruence, `ρ = (det G)^{1/4}` satisfies `ρ' = ρ θ / 2` along
the generator. It is `hasDerivAt_arealRadius` where `det G > 0`; where `det G < 0` both sides
vanish (`√` of a negative number is `0`). -/
theorem hasDerivAt_cutRadius (hm : cov.IsMetricCompatible) {t : ℝ}
    (e : Fin 2 → Π x : M, TangentSpace I x)
    (c : Basis (Option (Option (Fin 2))) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0) :
    HasDerivAt (fun s ↦ √(√((cutGram e (γ s)).det)))
      (√(√((cutGram e (γ t)).det)) * cov.divergence X (γ t) / 2) t := by
  have h0 := det_cutGram_ne_zero e c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1
  have hD : ContinuousAt (fun s ↦ (cutGram e (γ s)).det) t := by
    obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
    exact (cov.hasDerivAt_det_cutGram hm htor hx hg hn hγ hv e (fun i ↦ (hcut.2.2 i).2.1)
      (fun i ↦ (hcut.2.2 i).2.2) c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1).continuousAt
  rcases h0.lt_or_gt with hneg | hpos
  · rw [Real.sqrt_eq_zero'.mpr hneg.le, Real.sqrt_zero, zero_mul, zero_div]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (gt_mem_nhds hneg)] with s hs
    rw [Real.sqrt_eq_zero'.mpr hs.le, Real.sqrt_zero]
  · have h := hasDerivAt_arealRadius hm e c hfields hcut
    rw [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hpos.le, Fintype.card_fin,
      Nat.cast_ofNat] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (lt_mem_nhds hpos)] with s hs
    exact (arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hs.le).symm

/-- **The per-ray Jacobi equation** in dimension four, `(ρ θ / 2)' = -ρ (tr σ² + Ric(ℓ, ℓ)) / 2`,
with `σ` the trace-free screen block of the optical matrix in any frame `o` adapted to the
generator: `hasDerivAt_arealRadius_velocity` for `ι = Fin 2`, where `det G > 0`, and `0 = 0` where
`det G < 0`. With `hasDerivAt_cutRadius` this is the equation `ρ'' = -ρ (tr σ² + Ric(ℓ, ℓ)) / 2`
of each ray. -/
theorem hasDerivAt_cutRadius_velocity (hm : cov.IsMetricCompatible) {t : ℝ}
    (e : Fin 2 → Π x : M, TangentSpace I x)
    (c o : Basis (Option (Option (Fin 2))) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : o none = X (γ t) ∧ ∀ v, o.repr v (some none) = -inner ℝ (X (γ t)) v) :
    let σ := Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix o o (cov X (γ t)).toLinearMap))
    HasDerivAt (fun s ↦ √(√((cutGram e (γ s)).det)) * cov.divergence X (γ s) / 2)
      (-√(√((cutGram e (γ t)).det)) *
        ((σ ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t))) / 2) t := by
  intro σ
  have h0 := det_cutGram_ne_zero e c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1
  have hD : ContinuousAt (fun s ↦ (cutGram e (γ s)).det) t := by
    obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
    exact (cov.hasDerivAt_det_cutGram hm htor hx hg hn hγ hv e (fun i ↦ (hcut.2.2 i).2.1)
      (fun i ↦ (hcut.2.2 i).2.2) c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1).continuousAt
  rcases h0.lt_or_gt with hneg | hpos
  · rw [Real.sqrt_eq_zero'.mpr hneg.le, Real.sqrt_zero, neg_zero, zero_mul, zero_div]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (gt_mem_nhds hneg)] with s hs
    rw [Real.sqrt_eq_zero'.mpr hs.le, Real.sqrt_zero, zero_mul, zero_div]
  · have h := hasDerivAt_arealRadius_velocity hm e c o hfields hcut hframe
    simp only [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hpos.le, Fintype.card_fin,
      Nat.cast_ofNat] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (lt_mem_nhds hpos)] with s hs
    rw [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hs.le]

/-- **Normalized affine travel time to a cut** in dimension four: `clock_comparison_arealRadius`
for `ι = Fin 2` and `r = √√det G`. With `ρ(a) = ε ρ(b)` the LHS is `(1-ε)ρ(b)`. Under null
convergence equality requires vanishing shear and null Ricci curvature everywhere inside the
segment. In vacuum only the shear condition remains. The initial slope can be prescribed by its
continuous extension at a vertex. -/
theorem clock_comparison_of_null_congruence (hab : a ≤ b) (hm : cov.IsMetricCompatible)
    (e : Fin 2 → Π x : M, TangentSpace I x)
    (c o : ∀ t : ℝ, Basis (Option (Option (Fin 2))) ℝ (TangentSpace I (γ t)))
    (hfields : ∀ t ∈ Ioo a b, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), inner ℝ (X y) (X y) = 0))
    (hcut : ∀ t ∈ Ioo a b, (c t) none = X (γ t) ∧
      (∀ v, (c t).repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i, (c t) (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : ∀ t ∈ Ioo a b, (o t) none = X (γ t) ∧
      (∀ v, (o t).repr v (some none) = -inner ℝ (X (γ t)) v) ∧
      ∀ i v, (o t).repr v (some (some i)) = inner ℝ ((o t) (some (some i))) v)
    (htwist : ∀ t ∈ Ioo a b, ∀ i j : Fin 2,
      inner ℝ (o t (some (some i))) (cov X (γ t) (o t (some (some j)))) =
      inner ℝ (o t (some (some j))) (cov X (γ t) (o t (some (some i)))))
    (hRic : ∀ t ∈ Ioo a b, 0 ≤ cov.ricci (γ t) (X (γ t)) (X (γ t))) :
    let ρ := fun t ↦ √(√((cutGram e (γ t)).det))
    let σ := fun t ↦ Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix (o t) (o t) (cov X (γ t)).toLinearMap))
    ∀ p : ℝ → ℝ, ContinuousOn ρ (Icc a b) → ContinuousOn p (Icc a b) →
      (∀ t ∈ Ioo a b, p t = deriv ρ t) →
      ρ b - ρ a ≤ p a * (b - a) ∧ (ρ b - ρ a = p a * (b - a) ↔
        ∀ t ∈ Ioo a b, σ t = 0 ∧ cov.ricci (γ t) (X (γ t)) (X (γ t)) = 0) := by
  intro ρ σ p hρc hpc hp
  refine clock_comparison_arealRadius hab hm e c o hfields hcut hframe htwist hRic ρ p
    (fun t ht ↦ ?_) hρc hpc hp
  obtain ⟨-, hnormal, hE⟩ := hcut t ht
  obtain ⟨hol, hon, hos⟩ := hframe t ht
  have hw (i : Fin 2) : inner ℝ ((o t) none) (e i (γ t)) = 0 := by
    have h := hnormal ((c t) (some (some i)))
    simp only [Basis.repr_self, Finsupp.single_apply, Option.some.injEq, reduceCtorEq,
      ↓reduceIte] at h
    rw [hol, ← (hE i).1]
    linarith
  exact (arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2)
    (PseudoInnerProductSpace.det_gram_nonneg (o t) (fun v ↦ by rw [hol]; exact hon v) hos hw)).symm

end CovariantDerivative
