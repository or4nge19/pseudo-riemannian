/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinScalar
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityFundamentalLemma

/-!
# The action principle of the Einstein–scalar system

The relative scalar-field action of `EinsteinScalar.lean`,
`S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`, is relative to the
background `(g, φ)`. Varying the field at the metric, `S_φ[g; φ + s ψ]` integrates
`(½ ⟪∇(φ + s ψ), ∇(φ + s ψ)⟫ + V(φ + s ψ)) - (½ ⟪∇φ, ∇φ⟫ + V(φ))`, which vanishes off the support
of `ψ`: no integrability at infinity is asked. Its first variation is
`-∫ (⟪∇φ, ∇ψ⟫ + V'(φ) ψ) dvol_g` (the weak form, on manifolds with corners), and by Green's
identity `∫ ψ (□φ - V'(φ)) dvol_g`, with `□ = div grad` the Laplacian of the Levi-Civita
connection (the d'Alembertian in Lorentzian signature, `CovariantDerivative.laplacian`). By the
fundamental lemma, stationarity under every compactly supported `ψ` is the Klein–Gordon equation
`□φ = V'(φ)`.

## Main statements

* `PseudoRiemannian.hasDerivAt_scalarFieldAction_add_smul`: **the first variation in the field,
  weak form**, `d/ds S_φ[g; φ + s ψ] = -∫ (⟪∇φ, ∇ψ⟫ + V'(φ) ψ) dvol_g`, for `φ`, `ψ`, `V` of class
  `C¹`, a continuous metric, on manifolds with corners.
* `CovariantDerivative.IsLeviCivitaConnection.densityIntegral_mul_laplacian_mul_volumeDensity`:
  **Green's first identity** `∫ ψ Δφ dvol_g = -∫ ⟪∇φ, ∇ψ⟫ dvol_g`, and its form with a potential
  term `densityIntegral_mul_laplacian_sub_mul_volumeDensity`.
* `IsLeviCivitaConnection.hasDerivAt_scalarFieldAction_add_smul_laplacian`: **the first
  variation in the field is the Klein–Gordon operator**,
  `d/ds S_φ[g; φ + s ψ] = ∫ ψ (□φ - V'(φ)) dvol_g`.
* `IsLeviCivitaConnection.forall_hasDerivAt_scalarFieldAction_add_smul_iff`: **stationarity in
  the field is the Klein–Gordon equation** `□φ = V'(φ)`.
* `IsLeviCivitaConnection.action_stationary_einsteinScalar_iff`: **the action principle of the
  Einstein–scalar system**: the total action `S_rel + 2κ S` is stationary in the metric under
  every compactly supported variation and in the field under every compactly supported test
  field exactly when `(g, φ)` solves `IsEinsteinScalarSolution`.
* `IsLeviCivitaConnection.laplacian_eq`: all Levi-Civita connections give the same Laplacian.
* Real-variable bricks: `hasDerivAt_mul_add_sq_div_two_mul_add_sub`,
  `abs_mul_add_sq_div_two_mul_add_sub_le` (the Lagrangian along a line of fields and its
  Lipschitz bound).

## Hypotheses

Each was deleted, and each class weakened one step, in a compiled census; every variant fails.

Of `hasDerivAt_scalarFieldAction_add_smul`.
* `ψ` vanishing off a compact set: FORCED. On flat `ℝ` with `φ = x`, `V = 0` and a `C¹` field `ψ`
  whose derivative is integrable and not square integrable (spikes of height `m` and width `m⁻³`)
  with `ψ(∞) - ψ(-∞) = 1`, the integrand `s ψ' + s²/2 ψ'²` is not integrable for `s ≠ 0`: the action
  is the junk `0`, while `-∫ ψ' dx = -1`. Argued, not compiled.
* `V` of class `C¹`: continuity alone is FORCED (`φ ≡ 0`, `V = |·|`, `ψ ≥ 0` a nonzero bump: the
  action `-(s²/2 ∫ ⟪∇ψ, ∇ψ⟫ + |s| ∫ ψ) dvol` is not differentiable at `0`; argued);
  differentiability alone is ROUTE (the domination uses a Lipschitz constant of `V` on a compact
  interval).
* `φ` and `ψ` of class `C¹`: ROUTE (continuity of `⟪∇φ, ∇ψ⟫` and `⟪∇ψ, ∇ψ⟫` gives the uniform
  bound).
* The metric continuous, `T2Space M`, `IsManifold I 1 M`: ROUTE (the volume density and the
  signatures of the density integral). No boundarylessness: no derivative moves onto `ψ`.

Of Green's identity and `hasDerivAt_scalarFieldAction_add_smul_laplacian`.
* `∇` Levi-Civita: FORCED, both halves. On flat `ℝ²` the metric connection `∇ = d + A`,
  `A(v) = ⟪v, e₂⟫ J` (`J` the rotation), has `div_∇ X = div X + ⟪X, e₁⟫`, so `φ = x` has
  `Δ_∇ φ = 1` and `∫ ψ Δ_∇ φ = ∫ ψ ≠ 0 = -∫ ∂ₓψ`; the torsion-free connection with
  `Γ(e₁, e₁) = e₁` does the same. Argued.
* `ψ` vanishing off a compact set: FORCED (the flux at infinity: flat `ℝ`, `φ = x`, `ψ = tanh`,
  `∫ ψ Δφ = 0` while `-∫ ⟪∇φ, ∇ψ⟫ = -2`; argued).
* `I.Boundaryless`: FORCED (the half-line, `φ = x`, `ψ = 1` near `0`: `∫ ψ φ'' = 0` while
  `-∫ φ' ψ' = ψ(0)`; argued). `IsManifold I 2 M` and a `C¹` metric: ROUTE (the divergence
  theorem). `φ` of class `C²` and `ψ` of class `C¹`: ROUTE (`ψ ∇φ` of class `C¹` for the divergence
  theorem). `f` continuous: ROUTE (integrability of `f ψ`).

Of `forall_hasDerivAt_scalarFieldAction_add_smul_iff`.
* `1 ≤ r`: FORCED. At `r = 0`, a compactly supported `ψ` nowhere differentiable on `(0, 1)` makes
  `∇(φ + s ψ)` the junk `0` there for `s ≠ 0`; on flat `ℝ` with `φ = x`, `V = 0`, which solve
  `□φ = V'(φ)`, the action is `½` for `s ≠ 0` and `0` at `s = 0`. Argued.
* `r ≤ ∞`: FORCED (at `r = ω` every compactly supported analytic test field on `ℝ` vanishes, so
  `φ ≡ 0`, `V(φ) = φ` is stationary; argued, as for the fundamental lemma).
* `IsManifold I r M`: ROUTE (bump functions of class `C^r` in the fundamental lemma). The rest as
  above.

Of `action_stationary_einsteinScalar_iff`: those of `action_stationary_scalarField_iff`
(`IsManifold I ∞ M` among them, ROUTE there) and of the Klein–Gordon readout, and `κ ≠ 0`: FORCED,
compiled (`EinsteinScalarTest.action_stationary_einsteinScalar_zero_coupling`: at `κ = 0` the
action does not see the field; a pseudo-Euclidean space with `φ ≡ 0`, `V(φ) = φ` is stationary in
both while `□φ = 0 ≠ 1 = V'(φ)`).

Of `laplacian_eq`: `∇'` Levi-Civita FORCED (the connections above); the gradient differentiable
at the point FORCED (a covariant derivative is unconstrained on sections not differentiable
there, `IsLeviCivitaConnection.uniqueness`; argued).

## References

* Robert M. Wald, *General Relativity*, University of Chicago Press (1984), Appendix E.1.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (gradient, divergence, Laplacian).
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

/-! ### The Lagrangian along a line of fields -/

section Line

/-- **The change of the scalar-field Lagrangian along a line, on the real line**:
`s a + s²/2 c + (V (p + s q) - V p)` has derivative `a + V'(p) q` at `s = 0`, for `V`
differentiable at `p`. -/
theorem hasDerivAt_mul_add_sq_div_two_mul_add_sub {V : ℝ → ℝ} {p : ℝ}
    (hV : DifferentiableAt ℝ V p) (a c q : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * a + s ^ 2 / 2 * c + (V (p + s * q) - V p)) (a + deriv V p * q)
      0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p + s * q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
  have h2 : HasDerivAt (fun s : ℝ ↦ s * a + s ^ 2 / 2 * c) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).fun_add
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const c)
  exact h2.fun_add ((hV.hasDerivAt.comp_of_eq 0 h1 (by ring)).sub_const (V p))

/-- **A Lipschitz bound for the change of the scalar-field Lagrangian along a line**: for
`|s| ≤ 1`, `|a| ≤ A`, `|c| ≤ B`, `|p| ≤ R`, `|q| ≤ P`, and `V` `L`-Lipschitz on the ball of
radius `R + P`, `|s a + s²/2 c + (V (p + s q) - V p)| ≤ (A + B + L P) |s|`. -/
theorem abs_mul_add_sq_div_two_mul_add_sub_le {V : ℝ → ℝ} {R P A B : ℝ} {L : NNReal}
    (hL : LipschitzOnWith L V (Metric.closedBall 0 (R + P))) {s a c p q : ℝ} (hs : |s| ≤ 1)
    (ha : |a| ≤ A) (hc : |c| ≤ B) (hp : |p| ≤ R) (hq : |q| ≤ P) :
    |s * a + s ^ 2 / 2 * c + (V (p + s * q) - V p)| ≤ (A + B + L * P) * |s| := by
  have hm1 : p + s * q ∈ Metric.closedBall (0 : ℝ) (R + P) := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    calc |p + s * q| ≤ |p| + |s| * |q| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ R + 1 * P := by gcongr
      _ = R + P := by ring
  have hm2 : p ∈ Metric.closedBall (0 : ℝ) (R + P) := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith [abs_nonneg q]
  have hV := hL.dist_le_mul _ hm1 _ hm2
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul] at hV
  have hs2 : |s ^ 2 / 2| ≤ |s| := by
    rw [abs_div, abs_pow, abs_two]
    nlinarith [abs_nonneg s]
  calc |s * a + s ^ 2 / 2 * c + (V (p + s * q) - V p)|
      ≤ |s| * A + |s| * B + L * (|s| * P) := by
        refine (abs_add_three _ _ _).trans (add_le_add_three ?_ ?_ (hV.trans ?_))
        · rw [abs_mul]
          gcongr
        · rw [abs_mul]
          exact mul_le_mul hs2 hc (abs_nonneg _) (abs_nonneg _)
        · gcongr
    _ = (A + B + L * P) * |s| := by ring

end Line

namespace PseudoRiemannian

/-! ### The kinetic term along a line of fields -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The gradient along `φ + s ψ`, at a point where both are differentiable. -/
theorem gradient_add_smul {φ ψ : M → ℝ} {x : M} (hφ : MDiffAt φ x) (hψ : MDiffAt ψ x) (s : ℝ) :
    gradient I (φ + s • ψ) x = gradient I φ x + s • gradient I ψ x := by
  rw [gradient_add hφ (hψ.const_smul s), gradient_smul]

/-- **The kinetic term along `φ + s ψ`** is a quadratic polynomial in `s`:
`⟪∇(φ + s ψ), ∇(φ + s ψ)⟫ = ⟪∇φ, ∇φ⟫ + 2 s ⟪∇φ, ∇ψ⟫ + s² ⟪∇ψ, ∇ψ⟫`. -/
theorem inner_gradient_add_smul {φ ψ : M → ℝ} {x : M} (hφ : MDiffAt φ x) (hψ : MDiffAt ψ x)
    (s : ℝ) :
    inner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) =
      inner ℝ (gradient I φ x) (gradient I φ x) +
        2 * s * inner ℝ (gradient I φ x) (gradient I ψ x) +
          s ^ 2 * inner ℝ (gradient I ψ x) (gradient I ψ x) := by
  rw [gradient_add_smul hφ hψ, PseudoInnerProductSpace.inner_add_left,
    PseudoInnerProductSpace.inner_add_right, PseudoInnerProductSpace.inner_add_right,
    PseudoInnerProductSpace.real_inner_smul_left, PseudoInnerProductSpace.real_inner_smul_left,
    PseudoInnerProductSpace.inner_smul_right, PseudoInnerProductSpace.inner_smul_right,
    PseudoInnerProductSpace.inner_comm (gradient I ψ x) (gradient I φ x)]
  ring

/-- **The scalar-field Lagrangian along `φ + s ψ` is local**: it does not move at a point near
which `ψ` vanishes. -/
theorem lagrangian_add_smul_eq_of_eventuallyEq {φ ψ : M → ℝ} {V : ℝ → ℝ} {x : M}
    (hψ : ψ =ᶠ[𝓝 x] 0) (s : ℝ) :
    2⁻¹ * inner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) + V ((φ + s • ψ) x) =
      2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x) := by
  have h : φ + s • ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hψ] with y hy
    rw [Pi.add_apply, Pi.smul_apply, hy, Pi.zero_apply, smul_zero, add_zero]
  rw [gradient, gradient, h.mvfderiv_eq, h.eq_of_nhds]

/-- At the metric, the inverse form on the differential is the square of the gradient:
`df (g⁻¹ df) = ⟪∇f, ∇f⟫`. -/
theorem mvfderiv_inverse_flatEquiv_apply (f : M → ℝ) (x : M) :
    mvfderiv I f x (((flatEquiv (TangentSpace I x) :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)).inverse (mvfderiv I f x)) =
        inner ℝ (gradient I f x) (gradient I f x) := by
  rw [inverse_flatEquiv, inner_gradient_left]
  rfl

end Gradient

/-! ### The first variation in the field -/

section FieldVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- **The first variation of the scalar-field action in the field, weak form**, in every
dimension and signature, on manifolds with corners, for a continuous metric: for `φ` and `ψ` of
class `C¹`, `ψ` vanishing off a compact set, and `V` of class `C¹`, the relative action
`S_φ[g; φ + s ψ] = -∫ ((½ ⟪∇(φ + s ψ), ∇(φ + s ψ)⟫ + V(φ + s ψ)) - (½ ⟪∇φ, ∇φ⟫ + V(φ))) dvol_g`
has derivative `-∫ (⟪∇φ, ∇ψ⟫ + V'(φ) ψ) dvol_g` at `s = 0`. The integrand is
`s ⟪∇φ, ∇ψ⟫ + s²/2 ⟪∇ψ, ∇ψ⟫ + (V(φ + s ψ) - V(φ))`, zero off the compact set and `O(|s|)` on it
(`abs_mul_add_sq_div_two_mul_add_sub_le`), so the integral is differentiated under the sign
(`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`). -/
theorem hasDerivAt_scalarFieldAction_add_smul {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    {K : Set M} (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x b ↦
        (2⁻¹ * inner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) * dvol x b -
          (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b))
      (-Manifold.densityIntegral I (fun x b ↦
        (inner ℝ (gradient I φ x) (gradient I ψ x) + deriv V (φ x) * ψ x) * dvol x b)) 0 := by
  have hlaw (f : M → ℝ) :
      ∀ x (L : E →L[ℝ] E) b, f x * dvol x (⇑L ∘ b) = |L.det| • (f x * dvol x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hv (x : M) (b : Fin n → TangentSpace I x) : 0 ≤ dvol x b :=
    Manifold.volumeDensity_nonneg I _ x b
  have hga : Continuous fun x ↦ inner ℝ (gradient I φ x) (gradient I ψ x) :=
    ((hφ.gradient (n := 0)).inner_bundle (hψ.gradient (n := 0))).continuous
  have hgc : Continuous fun x ↦ inner ℝ (gradient I ψ x) (gradient I ψ x) :=
    ((hψ.gradient (n := 0)).inner_bundle (hψ.gradient (n := 0))).continuous
  have hs1 (s : ℝ) : ContMDiff I 𝓘(ℝ) 1 (φ + s • ψ) := hφ.add (contMDiff_const.mul hψ)
  set f : ℝ → M → ℝ := fun s x ↦
    2⁻¹ * inner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) + V ((φ + s • ψ) x) -
      (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) with hf
  have hfe (s : ℝ) (x : M) : f s x = s * inner ℝ (gradient I φ x) (gradient I ψ x) +
      s ^ 2 / 2 * inner ℝ (gradient I ψ x) (gradient I ψ x) + (V (φ x + s * ψ x) - V (φ x)) := by
    simp only [hf, inner_gradient_add_smul ((hφ x).mdifferentiableAt one_ne_zero)
      ((hψ x).mdifferentiableAt one_ne_zero), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfK (s : ℝ) (x : M) (hx : x ∉ K) : f s x = 0 := by
    simp only [hf, lagrangian_add_smul_eq_of_eventuallyEq
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hψK) s, sub_self]
  have hfc (s : ℝ) : Continuous (f s) :=
    ((continuous_const.mul (((hs1 s).gradient (n := 0)).inner_bundle
      ((hs1 s).gradient (n := 0))).continuous).add (hV.continuous.comp (hs1 s).continuous)).sub
      ((continuous_const.mul ((hφ.gradient (n := 0)).inner_bundle
        (hφ.gradient (n := 0))).continuous).add (hV.continuous.comp hφ.continuous))
  have hf0 (x : M) : f 0 x = 0 := by
    rw [hfe, zero_mul, zero_mul, add_zero, sub_self]
    ring
  -- One constant on the compact set: `|f s| ≤ C |s|` for `|s| ≤ 1`.
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hga.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hgc.continuousOn
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨L, hL⟩ := (hV.contDiffOn (s := Metric.closedBall 0 (|R| + |P|))).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 _) (isCompact_closedBall 0 _)
  have hbound (s : ℝ) (hs : |s| ≤ 1) (x : M) (hx : x ∈ K) :
      |f s x| ≤ (|A| + |B| + L * |P|) * |s| := by
    rw [hfe]
    exact abs_mul_add_sq_div_two_mul_add_sub_le hL hs ((hA x hx).trans (le_abs_self A))
      ((hB x hx).trans (le_abs_self B)) ((hR x hx).trans (le_abs_self R))
      ((hP x hx).trans (le_abs_self P))
  -- The dominating density `χ dvol`, `χ = 1` on `K`.
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have hρ₀ : Manifold.DensityIntegrable I (fun x b ↦ χ x * dvol x b) :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b, ‖f s x * dvol x b - f 0 x * dvol x b‖ ≤
      (|A| + |B| + L * |P|) * |s - 0| * ‖χ x * dvol x b‖ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs x b
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    rw [hf0, zero_mul, sub_zero, sub_zero, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs (dvol x b), abs_of_nonneg (hv x b)]
    by_cases hx : x ∈ K
    · rw [hχK hx, Pi.one_apply, norm_one, one_mul]
      exact mul_le_mul_of_nonneg_right (hbound s hs x hx) (hv x b)
    · rw [hfK s x hx, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
        (mul_nonneg (norm_nonneg _) (hv x b))
  obtain ⟨-, hD⟩ := Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    (ρ := fun s x b ↦ f s x * dvol x b) (fun s ↦ hlaw (f s)) (hlaw _)
    (Eventually.of_forall fun s ↦ Manifold.densityIntegrable_mul_volumeDensity I hK (hfK s)
      (fun x _ ↦ (hfc s).continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
    hρ₀ hdom (N := ∅) (fun _ ↦ by simp) fun x _ b ↦
      ((hasDerivAt_mul_add_sq_div_two_mul_add_sub
        ((hV.differentiable one_ne_zero) (φ x)) _ _ (ψ x)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ hfe s x)).mul_const (dvol x b)
  refine hD.neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  beta_reduce
  congr 2
  funext x b
  rw [← sub_mul]

end FieldVariation

end PseudoRiemannian

namespace CovariantDerivative.IsLeviCivitaConnection

open PseudoRiemannian

/-! ### Green's identity and the Klein–Gordon equation -/

section FieldEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [Fact (finrank ℝ E = k + 1)] in
/-- **All Levi-Civita connections give the same Laplacian** at a point where the gradient is
differentiable (`eq_of_isMetricCompatible_of_torsion_eq_zero`). -/
theorem laplacian_eq [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsLeviCivitaConnection) (hcov' : cov'.IsLeviCivitaConnection) {f : M → ℝ}
    {x : M} (hf : MDiffAt (T% (gradient I f)) x) : cov.laplacian f x = cov'.laplacian f x := by
  rw [laplacian_apply, laplacian_apply, eq_of_isMetricCompatible_of_torsion_eq_zero
    hcov.isMetricCompatible hcov'.isMetricCompatible hcov.torsion hcov'.torsion hf]

/-- **Green's first identity with a potential term**: for a Levi-Civita connection, `φ` of class
`C²`, `ψ` of class `C¹` vanishing off a compact set and `f` continuous,
`∫ ψ (Δφ - f) dvol_g = -∫ (⟪∇φ, ∇ψ⟫ + f ψ) dvol_g`, in every signature. The integrands differ by
`div (ψ ∇φ) = ψ Δφ + ⟪∇φ, ∇ψ⟫` (`divergence_smul`), which integrates to zero
(`densityIntegral_divergence_mul_volumeDensity_eq_zero`). -/
theorem densityIntegral_mul_laplacian_sub_mul_volumeDensity (hcov : cov.IsLeviCivitaConnection)
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) {K : Set M}
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) {f : M → ℝ} (hf : Continuous f) :
    Manifold.densityIntegral I (fun x b ↦ ψ x * (cov.laplacian φ x - f x) * dvol x b) =
      -Manifold.densityIntegral I (fun x b ↦
        (inner ℝ (gradient I φ x) (gradient I ψ x) + f x * ψ x) * dvol x b) := by
  have hlaw (g : M → ℝ) :
      ∀ x (L : E →L[ℝ] E) b, g x * dvol x (⇑L ∘ b) = |L.det| • (g x * dvol x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hXK : ∀ x ∉ K, (ψ • gradient I φ) x = 0 := fun x hx ↦ by
    rw [Pi.smul_apply', hψK x hx, zero_smul]
  have hX : ∀ x ∈ K, CMDiffAt 1 (T% (ψ • gradient I φ)) x := fun x _ ↦
    (hψ x).smul_section ((hφ x).gradient (n := 1))
  have hdiv (x : M) : cov.divergence (ψ • gradient I φ) x =
      ψ x * cov.laplacian φ x + inner ℝ (gradient I φ x) (gradient I ψ x) := by
    rw [cov.divergence_smul ((hφ x).mdifferentiableAt_gradient)
      ((hψ x).mdifferentiableAt one_ne_zero), laplacian, ← inner_gradient_left,
      PseudoInnerProductSpace.inner_comm]
  have hc : Continuous fun x ↦ inner ℝ (gradient I φ x) (gradient I ψ x) + f x * ψ x :=
    (((hφ.of_le one_le_two).gradient (n := 0)).inner_bundle
      (hψ.gradient (n := 0))).continuous.add (hf.mul hψ.continuous)
  have hcK : ∀ x ∉ K, inner ℝ (gradient I φ x) (gradient I ψ x) + f x * ψ x = 0 := fun x hx ↦ by
    rw [gradient_eq_zero_of_isClosed hK.isClosed hψK hx, PseudoInnerProductSpace.inner_zero_right,
      hψK x hx, mul_zero, add_zero]
  obtain ⟨-, h⟩ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hlaw _) (hlaw _)
    (hcov.densityIntegrable_divergence_mul_volumeDensity (k := k) hK hXK hX)
    (Manifold.densityIntegrable_mul_volumeDensity (n := k + 1) I hK hcK
      (fun x _ ↦ hc.continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
  rw [hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero hK hXK hX, zero_sub] at h
  rw [← h]
  congr 1
  funext x b
  rw [Pi.sub_apply, Pi.sub_apply, hdiv]
  ring

/-- **Green's first identity** (O'Neill; the integrated product rule for `div (ψ ∇φ)`): for a
Levi-Civita connection, `φ` of class `C²` and `ψ` of class `C¹` vanishing off a compact set,
`∫ ψ Δφ dvol_g = -∫ ⟪∇φ, ∇ψ⟫ dvol_g`, in every signature. -/
theorem densityIntegral_mul_laplacian_mul_volumeDensity (hcov : cov.IsLeviCivitaConnection)
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) {K : Set M}
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    Manifold.densityIntegral I (fun x b ↦ ψ x * cov.laplacian φ x * dvol x b) =
      -Manifold.densityIntegral I (fun x b ↦
        inner ℝ (gradient I φ x) (gradient I ψ x) * dvol x b) := by
  simpa using hcov.densityIntegral_mul_laplacian_sub_mul_volumeDensity hφ hψ hK hψK
    continuous_zero

/-- **The first variation of the scalar-field action in the field is the Klein–Gordon
operator**, in every dimension and signature: for a Levi-Civita connection, `φ` of class `C²`,
`V` of class `C¹` and `ψ` of class `C¹` vanishing off a compact set,
`d/ds S_φ[g; φ + s ψ] = ∫ ψ (□φ - V'(φ)) dvol_g` at `s = 0`, with
`S_φ[g; φ'] = -∫ ((½ ⟪∇φ', ∇φ'⟫ + V(φ')) - (½ ⟪∇φ, ∇φ⟫ + V(φ))) dvol_g` the relative scalar action
at the metric. The weak form (`hasDerivAt_scalarFieldAction_add_smul`) and Green's identity
(`densityIntegral_mul_laplacian_sub_mul_volumeDensity`). -/
theorem hasDerivAt_scalarFieldAction_add_smul_laplacian (hcov : cov.IsLeviCivitaConnection)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) {K : Set M} (hK : IsCompact K)
    (hψK : ∀ x ∉ K, ψ x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x b ↦
        (2⁻¹ * inner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) * dvol x b -
          (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b))
      (Manifold.densityIntegral I (fun x b ↦
        ψ x * (cov.laplacian φ x - deriv V (φ x)) * dvol x b)) 0 := by
  refine (hasDerivAt_scalarFieldAction_add_smul (hφ.of_le one_le_two) hV hψ hK hψK).congr_deriv ?_
  exact (hcov.densityIntegral_mul_laplacian_sub_mul_volumeDensity hφ hψ hK hψK
    (f := fun x ↦ deriv V (φ x)) ((hV.continuous_deriv le_rfl).comp hφ.continuous)).symm

/-- **Stationarity of the scalar-field action in the field is the Klein–Gordon equation**, in
every dimension and signature: for a Levi-Civita connection of a `C¹` metric, `φ` of class `C²`
and `V` of class `C¹`, the relative action `S_φ[g; φ + s ψ]` is stationary at `s = 0` for every
test field `ψ` of class `C^r` (`1 ≤ r ≤ ∞`) vanishing off a compact set exactly when
`□φ = V'(φ)` everywhere. The first variation is `∫ ψ (□φ - V'(φ)) dvol_g`
(`hasDerivAt_scalarFieldAction_add_smul_laplacian`), and the fundamental lemma
(`Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero`) applies to the continuous
`□φ - V'(φ)`. -/
theorem forall_hasDerivAt_scalarFieldAction_add_smul_iff (hcov : cov.IsLeviCivitaConnection)
    {r : ℕ∞ω} (hr₁ : 1 ≤ r) (hr : r ≤ ∞) [IsManifold I r M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) :
    (∀ (ψ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) r ψ → IsCompact K → (∀ x ∉ K, ψ x = 0) →
      HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x b ↦
        (2⁻¹ * inner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) * dvol x b -
          (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b)) 0 0) ↔
      ∀ x, cov.laplacian φ x = deriv V (φ x) := by
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  have hf : Continuous fun x ↦ cov.laplacian φ x - deriv V (φ x) :=
    (contMDiff_zero_iff.1 (cov.contMDiff_laplacian (n := 0) hφ)).sub
      ((hV.continuous_deriv le_rfl).comp hφ.continuous)
  refine ⟨fun hst x ↦ sub_eq_zero.1
    (Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero (n := k + 1) I hr
      (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)) hf (fun h hh hhc ↦ ?_)
      fun v hv ↦ innerSL_nondegenerate v hv), fun hKG ψ K hψ hK hψK ↦ ?_⟩
  · rw [← (hcov.hasDerivAt_scalarFieldAction_add_smul_laplacian hφ hV (hh.of_le hr₁) hhc
      fun _ ↦ image_eq_zero_of_notMem_tsupport).unique
      (hst h (tsupport h) hh hhc fun _ ↦ image_eq_zero_of_notMem_tsupport)]
    congr 1
    funext y b
    rw [smul_eq_mul]
    ring
  · refine (hcov.hasDerivAt_scalarFieldAction_add_smul_laplacian hφ hV (hψ.of_le hr₁) hK
      hψK).congr_deriv ?_
    simp only [hKG, sub_self, mul_zero, zero_mul]
    exact Manifold.densityIntegral_zero I

end FieldEquation

/-! ### The action principle in the metric and the field -/

section ActionPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The metric instance as a field of forms. -/
local notation "g%" => fun y : M ↦ (flatEquiv (TangentSpace I y) :
  TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)

/-- **The action principle of the Einstein–scalar system**, in every dimension and signature:
for a `C²` metric `g` with Levi-Civita connection `∇` on a smooth boundaryless manifold, a
coupling `κ ≠ 0`, a field `φ` of class `C²` and a potential `V` of class `C¹`, the total action
`A(G, φ') = ∫ ((scal_G - 2Λ) dvol_G - (scal_g - 2Λ) dvol_g) + 2κ S(G, φ')`, with the relative
scalar action `S(G, φ') = -∫ ((½ G⁻¹(dφ', dφ') + V(φ')) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`, is
stationary along every family `gₛ = g + s h` of `C²` metrics with Levi-Civita connections, for
every symmetric `C²` field `h` vanishing off a compact set, and along every line `φ + s ψ` at the
metric, for every test field `ψ` of class `C^r` (`1 ≤ r ≤ ∞`) vanishing off a compact set, exactly
when `(g, φ)` solves the Einstein–scalar system (`PseudoRiemannian.IsEinsteinScalarSolution`). In
the metric it is `action_stationary_scalarField_iff`; along `φ + s ψ` the gravitational term is
the constant `∫ 0 = 0` (`S_rel` does not see the field) and the matter term is the Klein–Gordon
variation (`forall_hasDerivAt_scalarFieldAction_add_smul_iff`). -/
theorem action_stationary_einsteinScalar_iff (hcov : cov.IsLeviCivitaConnection) (Λ : ℝ)
    {κ : ℝ} (hκ : κ ≠ 0) {r : ℕ∞ω} (hr₁ : 1 ≤ r) (hr : r ≤ ∞) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) :
    ((∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x =
          (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x b ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
                Manifold.volumeDensity (n := k + 1) I (gs s).metric x b -
              (cov.scalarCurvature x - 2 * Λ) * dvol x b) +
            2 * κ * -Manifold.densityIntegral I (fun x b ↦
              (2⁻¹ * mvfderiv I φ x (((gs s).metric x).inverse (mvfderiv I φ x)) + V (φ x)) *
                  Manifold.volumeDensity (n := k + 1) I (gs s).metric x b -
                (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b)) 0 0) ∧
      ∀ (ψ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) r ψ → IsCompact K → (∀ x ∉ K, ψ x = 0) →
        HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x b ↦
            (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := k + 1) I g% x b -
              (cov.scalarCurvature x - 2 * Λ) * dvol x b) +
            2 * κ * -Manifold.densityIntegral I (fun x b ↦
              (2⁻¹ * mvfderiv I (φ + s • ψ) x ((g% x).inverse (mvfderiv I (φ + s • ψ) x)) +
                  V ((φ + s • ψ) x)) * Manifold.volumeDensity (n := k + 1) I g% x b -
                (2⁻¹ * inner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) * dvol x b)) 0 0) ↔
      IsEinsteinScalarSolution I M Λ κ φ V := by
  have : IsManifold I r M := IsManifold.of_le hr
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have hvol : Manifold.volumeDensity (n := k + 1) I g% = dvol := by
    simp only [coe_flatEquiv]
  have hrel : Manifold.densityIntegral I (fun x b ↦
      (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := k + 1) I g% x b -
        (cov.scalarCurvature x - 2 * Λ) * dvol x b) = 0 := by
    simp only [hvol, sub_self]
    exact Manifold.densityIntegral_zero I
  have key (F : ℝ → ℝ) : HasDerivAt (fun s ↦ 0 + 2 * κ * F s) 0 0 ↔ HasDerivAt F 0 0 :=
    ⟨fun hd ↦ ((hd.const_mul (2 * κ)⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by beta_reduce; rw [zero_add, inv_mul_cancel_left₀ h2κ]),
      fun hd ↦ ((hd.const_mul (2 * κ)).const_add 0).congr_deriv (by rw [mul_zero])⟩
  have hKG := hcov.forall_hasDerivAt_scalarFieldAction_add_smul_iff (k := k) hr₁ hr hφ hV
  have hLC (x : M) : cov.laplacian φ x = (leviCivitaConnection I M).laplacian φ x :=
    hcov.laplacian_eq (isLeviCivitaConnection_leviCivitaConnection I)
      (hφ x).mdifferentiableAt_gradient
  rw [hcov.action_stationary_scalarField_iff Λ κ (hφ.of_le one_le_two)
    (hV.continuous.comp hφ.continuous), hrel]
  simp only [mvfderiv_inverse_flatEquiv_apply, hvol]
  refine (and_congr_right fun _ ↦ (forall_congr' fun ψ ↦ forall_congr' fun K ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ key _).trans hKG).trans ?_
  rw [IsEinsteinScalarSolution]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ⟨hφ x, ?_⟩, fun h x ↦ ?_⟩
  · rw [← hLC, h x]
    exact (hV.differentiable one_ne_zero (φ x)).hasDerivAt
  · rw [hLC]
    exact (h x).2.deriv.symm

end ActionPrinciple

end CovariantDerivative.IsLeviCivitaConnection
