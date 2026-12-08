/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.FLRW.Spacetime
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.Deriv.Inverse
public import PseudoRiemannian.ToMathlib.Analysis.ODE.SturmComparison
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullConvergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalkerCone

/-!
# The light cone of the central observer on the closed Einstein–dust background

In the spacetime used for the cap construction the null Ricci curvature is the Friedmann
density at the event times the squared frequency measured by the comoving observer
(`ricci_null_flrw`).

**The round clock** of `II.prop:dustclock` (CausalReconstructionNote) concerns the radius
`r = s sin χ` (`roundCutRadius`) and the affine velocity `p = (s' sin χ + cos χ) / s`
(`roundCutVelocity`), with `dλ = s dt` and `χ(t) = η(t) - η(u)`. They satisfy the radial optical
system in cosmic time (`hasDerivAt_roundCut`): its first equation `dr/dt = s p` is kinematics,
true for every scale (`hasDerivAt_roundCutRadius`, from
`RobertsonWalker.hasDerivAt_mul_sin_conformalAngle`); its second, `dp/dt = -4πG ρ sin χ`, is the
Friedmann half (`hasDerivAt_roundCutVelocity`), whose source is the null Ricci curvature of
`flrwMetric` on every affinely normalized null vector (`hasDerivAt_roundCutVelocity_ricci`).

**The cone.** These are the areal radius and its slope on the future light cone of the event
`(u, pole)` of the central worldline in `flrwMetric`. Everything about the cone except its Ricci
curvature holds in every closed Robertson–Walker spacetime and is proved in the host layer
(`ToMathlib/.../WarpedProduct/RobertsonWalkerCone.lean`), for a convex time set, a positive
continuous (for the clock, `C²`) scale and any sphere dimension:

1. *The radial field of `S³`.* The polar field `P = grad arccos ⟪e₀, ·⟫` is a unit geodesic field
   off the poles (`PseudoRiemannian.inner_gradient_arccos_inner_sphere`,
   `cov_gradient_arccos_inner_sphere_self`), with `∇_K P = cot χ K` on the rotations fixing the
   pole (`cov_gradient_arccos_inner_sphere_rotationField`).
2. *The null lift.* `k = s⁻¹ ∂̃_t + s⁻² P̃` (`RobertsonWalker.radialNull`) is null and geodesic
   for `flrwMetric` (`isNull_and_cov_radialNull_self`), by O'Neill 7.35 with a base coefficient
   (`IsWarpedProduct.cov_nullLift_self`); `⟪∂̃_t, k⟫ = -1 / s`.
3. *The generators.* `RobertsonWalker.coneTime` inverts the affine parameter `λ(t) = ∫_u^t s`
   (`RobertsonWalker.coneTime_mem_Icc`), and `RobertsonWalker.coneGenerator`, at cosmic time
   `coneTime` and at the point `cos χ e₀ + sin χ e₁` of `S³`, starts at `(u, pole)`
   (`RobertsonWalker.coneGenerator_zero`) and is an integral curve of `k`
   (`RobertsonWalker.velocity_coneGenerator`).
4. *The connecting fields.* The lifted rotations of the planes `(e₁, e₂)`, `(e₁, e₃)`
   (`RobertsonWalker.radialCutField`) commute with `k`
   (`RobertsonWalker.mlieBracket_radialNull_liftF_rotationField`); their Gram matrix along the
   generator is `(s sin χ)²` times the identity, so **the areal radius of the cone is
   `s sin χ`** (`sqrt_sqrt_det_cutGram_coneGenerator`, from
   `RobertsonWalker.sqrt_sqrt_det_cutGram_radialCutField`).
5. *Frames, shear and twist.* In the frames of `RobertsonWalker.exists_basis_radialNull` the
   optical deformation is the scalar `s⁻² (cot χ + ṡ)` on the screen
   (`RobertsonWalker.cov_radialNull_smul_radialCutField`), so the cone is shear- and twist-free,
   and `CovariantDerivative.clock_comparison_arealRadius` applies
   (`RobertsonWalker.clock_comparison_coneGenerator`; on `flrwMetric`,
   `round_clock_comparison_of_cone`).

**`II.prop:dustclock`.** The comparison holds past every antipode, which is stronger than the
note's `χ(v) ≤ π`: along the cone `r'' = -q r` in the affine parameter with
`q = 4πG ρ₀ a³ / s⁵ ≥ 0` nonincreasing (`ṡ = √(friedmannRHS) ≥ 0`), so the energy `p² + q r²`
does not increase (`antitoneOn_sq_add_mul_sq_of_hasDerivAt`) and the affine velocity is bounded
by its value at the vertex, `|p| ≤ 1 / s(u)` (`abs_roundCutVelocity_le`). Hence
`round_clock_comparison`: `r(v) ≤ L(u) / s(u)` for every `u < v`, with equality iff `G ρ₀ = 0`;
and `cone_clock_comparison`: the areal radius `√√det G = |s sin χ|` of the cut of the cone at
cosmic time `v` obeys the same bound, for every `u < v`. For `χ(v) ≤ 2π` the comparison is also
derived from the clock inequality of null congruences (`round_clock_comparison_of_cone`): the host
theorem on the cone of any closed Robertson–Walker spacetime,
`RobertsonWalker.clock_comparison_coneGenerator`, asks null convergence only before the first
antipode, where the generator is off the poles and `Ric(k, k) = 8πG ρ / s² ≥ 0`
(`ricci_radialNull`). So for `G ρ₀ ≥ 0`, `flrwMetric` meets its hypotheses up to the first antipode,
and that is all the theorem asks. Up to the antipode it is the clock inequality of the cone; between
`π` and `2π` the inequality is `sin χ(v) ≤ 0`. At the poles `radialNull` is the junk value
`s⁻¹ ∂̃_t`, with `Ric(s⁻¹ ∂̃_t, s⁻¹ ∂̃_t) = (4πG ρ - Λ) / s² = -3 s̈ / s³`: a condition asked at the
pole crossings would be `s̈ ≤ 0` there, which fails where the universe accelerates. The per-ray
Jacobi equation of the shear-free cone
(`RobertsonWalker.hasDerivAt_deriv_mul_sin_radialNull`), read in cosmic time, is the dust optical
equation `dp/dt = -4πG ρ sin χ` (`hasDerivAt_roundCutVelocity_of_cone`), and the identity for the
areal radius of the cone follows (`cone_clock_deficit`, through
`round_clock_deficit_of_hasDerivAt`). The Friedmann equations (through
`satisfiesEinstein_flrwMetric`) enter the cone statements only through `ricci_radialNull`; the
cone statements also use the regularity and positivity of the scale, `h.pos` and
`h.contDiffOn` (itself derived from the Friedmann ODE), and `0 < a = s t₀` (`h.init`, `h.lt`).
The energy statements use `h.hasDerivAt` (`ṡ = √(friedmannRHS)`) and the two Friedmann
equations, through `hasDerivAt_roundCut`.

`round_clock_deficit` also holds beyond the first antipode, for the signed radius `s sin χ`.
There it is a statement about the radial optical system `hasDerivAt_roundCut`, proved from the
two Friedmann equations, and not about the cone: the generators focus at the antipode `-e₀`,
where the congruence is singular and the areal radius is `|s sin χ|`. The cone form beyond the
antipode is owed (`docs/FidelityAudit.md`): the same host theorem with the frame
`(-e₀, -e₁, e₂, e₃)` gives the optical equation there, and a fundamental theorem of calculus off
the focal times would make the whole signed identity a corollary of the cone.

## Hypotheses of the cone statements

* `hu : t₁ < u`: the vertex lies on the time axis; data of the model.
* `hπ : conformalTime s u v ≤ π`, up to the first antipode; the note's hypothesis. FORCED for
  the areal radius in `sqrt_sqrt_det_cutGram_coneGenerator`, `inner_sq_coneGenerator_lt_one` and
  `cone_clock_deficit`: for `π < χ(v) < 2π` the Gram determinant gives `|s sin χ| = -s sin χ`,
  not `roundCutRadius`, and the generator has crossed the antipode. ROUTE in
  `hasDerivAt_roundCutVelocity_of_cone`: its statement holds for every `t > u`
  (`hasDerivAt_roundCutVelocity`); the theorem is the cone's derivation of it, regular only
  before the generators focus at `-e₀`, and `docs/FidelityAudit.md` records the cone form beyond
  the antipode. `round_clock_comparison` and `cone_clock_comparison` take no `hπ`. In
  `round_clock_comparison_of_cone`, `hπ : conformalTime s u v ≤ 2π` is the range of the host
  theorem (FORCED and sharp in `RobertsonWalker.clock_comparison_coneGenerator`) and ROUTE: the
  statement without it is `round_clock_comparison`.
* `hG : 0 ≤ G * ρ₀`, the note's hypothesis: it is null convergence along the cone
  (`ricci_radialNull`), FORCED in `CovariantDerivative.clock_comparison_arealRadius`, and it makes
  `q ≥ 0` nonincreasing in `abs_roundCutVelocity_le`. FORCED in `round_clock_comparison`,
  `round_clock_comparison_of_cone`, `cone_clock_comparison` and `abs_roundCutVelocity_le`: take
  `G ρ₀ < 0` and `Λ > 0`. Then `friedmannRHS` is increasing in `σ > 0`, negative near `0` and
  positive for large `σ`; from any `a` with `friedmannRHS a > 0` the quadrature gives an
  `IsFriedmannScale` on `(t₁, ∞)` with `s → σ₀ > 0` as `t → t₁` (`friedmannRHS σ₀ = 0`). Near the
  vertex `dp/dt = -4πG ρ sin χ > 0`, so `|p(t)| > p(u) = 1 / s(u)` for `t` slightly after `u`;
  and the integrand of `round_clock_deficit` is negative for `χ ∈ (0, π)`, so
  `|r(v)| ≥ r(v) > L(u) / s(u)` for `v` slightly after `u`.
* `huv : u < v` in the comparisons. FORCED for the equality clause: at `u = v` both sides vanish
  for every `G ρ₀`.
* `huv : u ≤ v` elsewhere, the future segment of the cone. FORCED in `cone_clock_deficit`: for
  `v < u` the cut at affine parameter `L < 0` lies on the past cone, at `χ(v) < 0`, where
  `√√det G = |s sin χ| = -s sin χ ≠ roundCutRadius`. In `sqrt_sqrt_det_cutGram_coneGenerator`
  and `inner_sq_coneGenerator_lt_one` it follows from `hl` (for `v < u` the segment `[0, L]` is
  empty). ROUTE in `round_clock_deficit_of_hasDerivAt`, `round_clock_deficit`,
  `intervalIntegrable_roundClock` and `roundCutRadius_eq_integral`: the integrals are oriented,
  and the identities should hold for `t₁ < v < u` as well; `docs/FidelityAudit.md` records the
  owed statements. In `abs_roundCutVelocity_le`, `ht : u ≤ t` is FORCED: towards an initial
  singularity (`s → 0` and `ṡ / s → ∞` as `t → t₁`) the velocity `p = (ṡ sin χ + cos χ) / s` is
  unbounded wherever `sin χ ≠ 0`; before the vertex the energy bound runs the wrong way.
-/

public section

open MeasureTheory Set Real TopologicalSpace PseudoRiemannian
open scoped Manifold ContDiff Topology EuclideanSpace

namespace PseudoRiemannian.FLRW.IsFriedmannScale

local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "I₄" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)

variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ} (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)

/-- The exact null Ricci term in the spacetime of the reconstruction theorem. -/
theorem ricci_null_flrw {x : timeAxis t₁ × S³} (v : TangentSpace I₄ x) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    let U := liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁))
    inner ℝ v v = 0 → (CovariantDerivative.leviCivitaConnection I₄ (timeAxis t₁ × S³)).ricci
      x v v = 8 * π * G * (ρ₀ * (a / s x.1) ^ 3) * inner ℝ (U x) v ^ 2 := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  intro U hn
  simpa using h.satisfiesEinstein_flrwMetric.ricci_null_perfectFluid hn

include h

/-- Conformal angle measured from any vertex on the time axis: an instance of
`RobertsonWalker.hasDerivAt_conformalAngle`. -/
theorem hasDerivAt_conformalTime_from {u t : ℝ} (hu : t₁ < u) (ht : t₁ < t) :
    HasDerivAt (conformalTime s u) (s t)⁻¹ t :=
  RobertsonWalker.hasDerivAt_conformalAngle (J := timeAxis t₁) (convex_Ioi t₁)
    h.contDiffOn.continuousOn h.pos hu ht

omit h

/-- The radius `r(t) = s(t) sin χ(t)` of `II.prop:dustclock`, for the polar angle
`χ(t) = η(t) - η(u)` from a vertex at time `u` anywhere on the time axis. Up to the first antipode
it is the areal radius of the round light cone of `flrwMetric`
(`sqrt_sqrt_det_cutGram_coneGenerator`). -/
@[expose] noncomputable def roundCutRadius (s : ℝ → ℝ) (u t : ℝ) : ℝ :=
  s t * sin (conformalTime s u t)

/-- The affine radial velocity `p = (s' sin χ + cos χ) / s` of `II.prop:dustclock`, the
derivative of `roundCutRadius` in the normalization `dλ = s(t) dt` (`hasDerivAt_roundCut`). -/
@[expose] noncomputable def roundCutVelocity (s : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (deriv s t * sin (conformalTime s u t) + cos (conformalTime s u t)) / s t

include h

/-- **The kinematic half of the radial optical system**: `dr/dt = s p` for `r = s sin χ`. Only
regularity and positivity of `s` are used (`RobertsonWalker.hasDerivAt_mul_sin_conformalAngle`). -/
theorem hasDerivAt_roundCutRadius {u t : ℝ} (hu : t₁ < u) (ht : t₁ < t) :
    HasDerivAt (roundCutRadius s u) (s t * roundCutVelocity s u t) t := by
  refine (RobertsonWalker.hasDerivAt_mul_sin_conformalAngle (J := timeAxis t₁) (convex_Ioi t₁)
    h.contDiffOn.continuousOn h.pos hu ht (h.hasDerivAt t ht).differentiableAt).congr_deriv ?_
  have := (h.pos t ht).ne'
  simp only [roundCutVelocity, conformalTime]
  field_simp

/-- **The Friedmann half of the radial optical system**: the derivative of the affine radial
velocity contains just the dust density. The cosmological constant cancels. -/
theorem hasDerivAt_roundCutVelocity {u t : ℝ} (hu : t₁ < u) (ht : t₁ < t) :
    HasDerivAt (roundCutVelocity s u)
      (-4 * π * G * (ρ₀ * (a / s t) ^ 3) * sin (conformalTime s u t)) t := by
  let χ := conformalTime s u
  have hs := h.pos t ht
  have hd : HasDerivAt s (deriv s t) t := (h.hasDerivAt t ht).differentiableAt.hasDerivAt
  have hdd : HasDerivAt (deriv s) (deriv (deriv s) t) t :=
    ((h.contDiffOn.deriv_of_isOpen isOpen_Ioi (by simp : 1 + 1 ≤ (∞ : ℕ∞ω))).contDiffAt
      (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero |>.hasDerivAt
  have hχ : HasDerivAt χ (s t)⁻¹ t := h.hasDerivAt_conformalTime_from hu ht
  refine (((hdd.mul hχ.sin).add hχ.cos).div hd hs.ne').congr_deriv ?_
  have hF := h.friedmann ht
  have hA := h.friedmann_accel ht
  simp only [χ, Pi.add_apply, Pi.mul_apply]
  field_simp at hF hA ⊢
  linear_combination -sin (conformalTime s u t) * (hF + s t * hA) / 2

/-- The radial optical system in cosmic time: `hasDerivAt_roundCutRadius` (kinematics) and
`hasDerivAt_roundCutVelocity` (Friedmann). -/
theorem hasDerivAt_roundCut {u t : ℝ} (hu : t₁ < u) (ht : t₁ < t) :
    HasDerivAt (roundCutRadius s u) (s t * roundCutVelocity s u t) t ∧
    HasDerivAt (roundCutVelocity s u)
      (-4 * π * G * (ρ₀ * (a / s t) ^ 3) * sin (conformalTime s u t)) t :=
  ⟨h.hasDerivAt_roundCutRadius hu ht, h.hasDerivAt_roundCutVelocity hu ht⟩

/-- **The round optical source is the null Ricci curvature of `flrwMetric`.** For every null vector
`k` at an event of cosmic time `t` in the affine normalization `⟪∂_t, k⟫ = -1 / s(t)`
(`dλ = s dt`), the affine velocity obeys `dp/dt = s (-r Ric(k, k) / 2)`, i.e.
`dp/dλ = -r Ric(k, k) / 2`: the shear-free per-ray Jacobi equation. -/
theorem hasDerivAt_roundCutVelocity_ricci {u : ℝ} (hu : t₁ < u) {x : timeAxis t₁ × S³}
    (k : TangentSpace I₄ x) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    let U := liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁))
    inner ℝ k k = 0 → inner ℝ (U x) k = -(s x.1)⁻¹ →
    HasDerivAt (roundCutVelocity s u) (s x.1 * (-roundCutRadius s u x.1 *
      (CovariantDerivative.leviCivitaConnection I₄ (timeAxis t₁ × S³)).ricci x k k / 2)) x.1 := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  intro U hk hU
  have hs := h.pos x.1 x.1.2
  have hR := h.ricci_null_flrw k hk
  rw [hR, hU]
  refine (h.hasDerivAt_roundCutVelocity hu x.1.2).congr_deriv ?_
  simp only [roundCutRadius]
  field_simp
  ring

/-- The remaining normalized affine distance as a function of emission time. -/
theorem hasDerivAt_affineRemaining {t v : ℝ} (ht : t₁ < t) (hv : t₁ < v) :
    HasDerivAt (fun t ↦ ∫ z in t..v, s z) (-s t) t := by
  have hc := h.contDiffOn.continuousOn
  apply intervalIntegral.integral_hasDerivAt_left
  · apply (hc.mono _).intervalIntegrable
    exact (Set.ordConnected_Ioi : Set.OrdConnected (Set.Ioi t₁)).uIcc_subset ht hv
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioi t ht
  · exact hc.continuousAt (isOpen_Ioi.mem_nhds ht)

/-- The weighted dust integrand of the round clock deficit is integrable on every segment that
starts after the initial singularity `t₁`. -/
theorem intervalIntegrable_roundClock {u v : ℝ} (hu : t₁ < u) (huv : u ≤ v) :
    IntervalIntegrable (fun t ↦ (∫ z in t..v, s z) *
      (4 * π * G * (ρ₀ * (a / s t)^3) * sin (conformalTime s u t))) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le huv]
  intro t ht
  have ht' := hu.trans_le ht.1
  have hs := h.pos t ht'
  have hχ := (h.hasDerivAt_conformalTime_from hu ht').sin.continuousAt
  have hscale := (h.hasDerivAt t ht').continuousAt
  have hL := (h.hasDerivAt_affineRemaining ht' (hu.trans_le huv)).continuousAt
  exact (hL.mul ((continuousAt_const.mul (continuousAt_const.mul
    ((continuousAt_const.div hscale hs.ne').pow 3))).mul hχ)).continuousWithinAt

/-- The affine velocity is continuous on the time axis (`s` is `C¹`). -/
theorem continuousAt_roundCutVelocity {u t : ℝ} (hu : t₁ < u) (ht : t₁ < t) :
    ContinuousAt (roundCutVelocity s u) t := by
  have hd : ContinuousAt (deriv s) t :=
    ((h.contDiffOn.deriv_of_isOpen isOpen_Ioi (by simp : 1 + 1 ≤ (∞ : ℕ∞ω))).contDiffAt
      (isOpen_Ioi.mem_nhds ht)).continuousAt
  have hχ := (h.hasDerivAt_conformalTime_from hu ht).continuousAt
  exact ((hd.mul (Real.continuous_sin.continuousAt.comp hχ)).add
    (Real.continuous_cos.continuousAt.comp hχ)).div (h.hasDerivAt t ht).continuousAt
    (h.pos t ht).ne'

/-- **The clock delay from the optical equation**: if the affine velocity satisfies
`dp/dt = -4πG ρ sin χ` on `(u, v)`, then `L(u) / s(u) - r(v) = ∫ L 4πG ρ sin χ`, with
`L(t) = ∫_t^v s`. The equation comes from the Friedmann equations
(`hasDerivAt_roundCutVelocity`, `round_clock_deficit`) or, up to the first antipode, from the
Raychaudhuri equation of the light cone (`hasDerivAt_roundCutVelocity_of_cone`,
`cone_clock_deficit`). -/
theorem round_clock_deficit_of_hasDerivAt {u v : ℝ} (hu : t₁ < u) (huv : u ≤ v)
    (hp : ∀ t ∈ Ioo u v, HasDerivAt (roundCutVelocity s u)
      (-4 * π * G * (ρ₀ * (a / s t) ^ 3) * sin (conformalTime s u t)) t) :
    (∫ t in u..v, s t) / s u - roundCutRadius s u v =
      ∫ t in u..v, (∫ z in t..v, s z) *
        (4 * π * G * (ρ₀ * (a / s t)^3) * sin (conformalTime s u t)) := by
  let L := fun t ↦ ∫ z in t..v, s z
  let f := fun t ↦ 4 * π * G * (ρ₀ * (a / s t)^3) * sin (conformalTime s u t)
  have hR (t) (ht : t ∈ Icc u v) := h.hasDerivAt_roundCutRadius hu (hu.trans_le ht.1)
  have hL (t) (ht : t ∈ Icc u v) := h.hasDerivAt_affineRemaining (hu.trans_le ht.1)
      (hu.trans_le huv)
  have H := add_mul_sub_eq_integral_of_hasDerivAt (L := L) (v := s) (f := f) huv
    (fun t ht ↦ (hR t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h.continuousAt_roundCutVelocity hu (hu.trans_le ht.1)).continuousWithinAt)
    (fun t ht ↦ (hL t ht).continuousAt.continuousWithinAt) (intervalIntegral.integral_same)
    (fun t ht ↦ ⟨hR t (Ioo_subset_Icc_self ht), hL t (Ioo_subset_Icc_self ht),
      (hp t ht).congr_deriv (by dsimp [f]; ring)⟩)
    (h.intervalIntegrable_roundClock hu huv)
  simpa [L, f, roundCutVelocity, roundCutRadius, conformalTime, div_eq_mul_inv] using H

/-- **`II.prop:dustclock`, the identity**: for `r = s sin χ` the normalized affine clock delay
`L(u) / s(u) - r(v)`, `L(t) = ∫_t^v s`, is exactly a weighted dust integral in cosmic time. It also
holds beyond the first antipode for the signed radius, where the optical equation is the
Friedmann form `hasDerivAt_roundCut`; up to the antipode it is `cone_clock_deficit`. -/
theorem round_clock_deficit {u v : ℝ} (hu : t₁ < u) (huv : u ≤ v) :
    (∫ t in u..v, s t) / s u - roundCutRadius s u v =
      ∫ t in u..v, (∫ z in t..v, s z) *
        (4 * π * G * (ρ₀ * (a / s t)^3) * sin (conformalTime s u t)) :=
  h.round_clock_deficit_of_hasDerivAt hu huv fun _ ht ↦
    h.hasDerivAt_roundCutVelocity hu (hu.trans ht.1)

end PseudoRiemannian.FLRW.IsFriedmannScale

open CovariantDerivative

namespace PseudoRiemannian.FLRW.IsFriedmannScale

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "I₄" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)

variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ} (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s) {u v : ℝ}
include h

/-- The conformal angle from a vertex is strictly increasing on the time axis: an instance of
`RobertsonWalker.strictMonoOn_conformalParameter`. -/
theorem strictMonoOn_conformalTime_from (hu : t₁ < u) :
    StrictMonoOn (conformalTime s u) (Ioi t₁) :=
  RobertsonWalker.strictMonoOn_conformalAngle (J := timeAxis t₁) (convex_Ioi t₁)
    h.contDiffOn.continuousOn h.pos hu

/-- **The radial field from the pole is a null geodesic congruence of `flrwMetric`**: off the
poles `±e₀` it is null and `∇_k k = 0`. Its generators through the central worldline are
`RobertsonWalker.coneGenerator` (`RobertsonWalker.velocity_coneGenerator`): it is the congruence
of the future light cones of the central observer. -/
theorem isNull_and_cov_radialNull_self {x : timeAxis t₁ × S³}
    (hx : inner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (x.2 : ℝ⁴) ^ 2 < 1) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    let k := RobertsonWalker.radialNull (timeAxis t₁) 3 s (EuclideanSpace.single 0 1 : ℝ⁴)
    inner ℝ (k x) (k x) = 0 ∧ leviCivitaConnection I₄ (timeAxis t₁ × S³) k x (k x) = 0 := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have he : ‖(EuclideanSpace.single 0 1 : ℝ⁴)‖ = 1 := by simp
  exact ⟨RobertsonWalker.inner_radialNull (RobertsonWalker.inner_base _) hW he hx,
    RobertsonWalker.cov_radialNull_self (RobertsonWalker.inner_base _) hW
      (isLeviCivitaConnection_leviCivitaConnection _) he
      ((h.hasDerivAt x.1 x.1.2).differentiableAt) hx⟩

/-- **The areal radius of the round light cone is `s sin χ`** (`II.prop:dustclock`): along the
generator `RobertsonWalker.coneGenerator` of the event `(u, pole)`, up to the first antipode, the
fourth root of the Gram determinant of the Lie-transported connecting fields
`RobertsonWalker.radialCutField` in `flrwMetric` is `roundCutRadius s u` at the cosmic time
`RobertsonWalker.coneTime` of the affine parameter. -/
theorem sqrt_sqrt_det_cutGram_coneGenerator {l : ℝ} (hu : t₁ < u) (huv : u ≤ v)
    (hπ : conformalTime s u v ≤ π) (hl : l ∈ Icc 0 (∫ z in u..v, s z)) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    √(√((cutGram (RobertsonWalker.radialCutField (timeAxis t₁)
      (fun i : Fin 4 ↦ (EuclideanSpace.single i 1 : ℝ⁴)))
      (RobertsonWalker.coneGenerator (timeAxis t₁) s (⟨u, hu⟩, pole)
        (EuclideanSpace.single 1 1 : ℝ⁴) l)).det)) =
      roundCutRadius s u (RobertsonWalker.coneTime (timeAxis t₁) s u l) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hv := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
  have hv' : t₁ < v := hu.trans_le huv
  obtain ⟨h1, h2⟩ := RobertsonWalker.coneGenerator_apply (J := timeAxis t₁) (convex_Ioi t₁)
    h.contDiffOn.continuousOn h.pos (x₀ := (⟨u, hu⟩, pole)) (hv.1 1) (hv.2 (by decide)) hv' huv hl
  rw [RobertsonWalker.sqrt_sqrt_det_cutGram_radialCutField hW hv h2
    (RobertsonWalker.sin_conformalAngle_nonneg (J := timeAxis t₁) (convex_Ioi t₁)
      h.contDiffOn.continuousOn h.pos hu hv' hπ
      (RobertsonWalker.coneTime_mem_Icc (J := timeAxis t₁) (convex_Ioi t₁)
        h.contDiffOn.continuousOn h.pos hu hv' huv hl).1), h1, roundCutRadius]
  rfl

/-- **The null Ricci curvature along the light cone** is the dust density over `s²`:
`Ric(k, k) = 8πG ρ₀ (a / s)³ / s²` for the radial null field `k` off the poles. -/
theorem ricci_radialNull {x : timeAxis t₁ × S³}
    (hx : inner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (x.2 : ℝ⁴) ^ 2 < 1) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    let k := RobertsonWalker.radialNull (timeAxis t₁) 3 s (EuclideanSpace.single 0 1 : ℝ⁴)
    (leviCivitaConnection I₄ (timeAxis t₁ × S³)).ricci x (k x) (k x) =
      8 * π * G * (ρ₀ * (a / s x.1) ^ 3) / s x.1 ^ 2 := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  intro k
  rw [h.ricci_null_flrw (k x) (h.isNull_and_cov_radialNull_self hx).1,
    RobertsonWalker.inner_liftB_unitTime_radialNull (RobertsonWalker.inner_base _) hW]
  have hs := (h.pos x.1 x.1.2).ne'
  field_simp

/-- Off the poles along the generator: inside the segment, before the first antipode, the point
of the cone has height `⟪e₀, ·⟫² < 1`. -/
theorem inner_sq_coneGenerator_lt_one {l : ℝ} (hu : t₁ < u) (huv : u ≤ v)
    (hπ : conformalTime s u v ≤ π) (hl : l ∈ Ioo 0 (∫ z in u..v, s z)) :
    inner ℝ (EuclideanSpace.single 0 1 : ℝ⁴)
      ((RobertsonWalker.coneGenerator (timeAxis t₁) s (⟨u, hu⟩, pole)
        (EuclideanSpace.single 1 1 : ℝ⁴) l).2 : ℝ⁴) ^ 2 < 1 := by
  have hv := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
  have hv' : t₁ < v := hu.trans_le huv
  rw [(RobertsonWalker.coneGenerator_apply (J := timeAxis t₁) (convex_Ioi t₁)
    h.contDiffOn.continuousOn h.pos (x₀ := (⟨u, hu⟩, pole)) (hv.1 1) (hv.2 (by decide)) hv' huv
    (Ioo_subset_Icc_self hl)).2]
  exact InnerProductGeometry.inner_cos_smul_add_sin_smul_sq_lt_one (hv.1 0) (hv.2 (by decide))
    (RobertsonWalker.sin_conformalAngle_pos (J := timeAxis t₁) (convex_Ioi t₁)
      h.contDiffOn.continuousOn h.pos hu hv' hπ
      (RobertsonWalker.coneTime_mem_Ioo (J := timeAxis t₁) (convex_Ioi t₁)
        h.contDiffOn.continuousOn h.pos hu hv' huv hl)).ne'

/-- **The dust optical equation is the per-ray Jacobi equation of the light cone**: before the
first antipode, `dp/dt = -4πG ρ sin χ` for the affine velocity `p` of the areal radius. It is
`RobertsonWalker.hasDerivAt_deriv_mul_sin_radialNull` on `RobertsonWalker.coneGenerator` (the
Raychaudhuri equation of the shear-free cone) with `Ric(k, k) = 8πG ρ / s²` (`ricci_radialNull`),
read in cosmic time through `dλ = s dt` and the kinematic half `hasDerivAt_roundCutRadius`. The
Friedmann half `hasDerivAt_roundCutVelocity` is the same statement, proved there from the two
Friedmann equations and valid beyond the antipode. -/
theorem hasDerivAt_roundCutVelocity_of_cone {t : ℝ} (hu : t₁ < u)
    (hπ : conformalTime s u v ≤ π) (ht : t ∈ Ioo u v) :
    HasDerivAt (roundCutVelocity s u)
      (-4 * π * G * (ρ₀ * (a / s t) ^ 3) * sin (conformalTime s u t)) t := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hv := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
  have huv : u ≤ v := (ht.1.trans ht.2).le
  have ht₁ : t₁ < t := hu.trans ht.1
  have hv' : t₁ < v := hu.trans_le huv
  have hJ : Convex ℝ ((timeAxis t₁ : Set ℝ)) := convex_Ioi t₁
  have hc : ContinuousOn s (timeAxis t₁) := h.contDiffOn.continuousOn
  set L := ∫ z in u..v, s z with hL
  -- the affine parameter of `t`
  set l := ∫ z in u..t, s z with hl
  have hτt : RobertsonWalker.coneTime (timeAxis t₁) s u l = t :=
    RobertsonWalker.coneTime_integral hJ hc h.pos hu ht₁
  have hlm : l ∈ Ioo 0 L := by
    refine ⟨?_, ?_⟩
    · exact intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hc.mono (ordConnected_Ioi.uIcc_subset hu ht₁)).intervalIntegrable (μ := volume))
        (fun z hz ↦ h.pos z (hu.trans hz.1)) ht.1
    · have hpos : 0 < ∫ z in t..v, s z := intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hc.mono (ordConnected_Ioi.uIcc_subset ht₁ hv')).intervalIntegrable (μ := volume))
        (fun z hz ↦ h.pos z (ht₁.trans hz.1)) ht.2
      have := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (ordConnected_Ioi.uIcc_subset hu ht₁)).intervalIntegrable (μ := volume))
        ((hc.mono (ordConnected_Ioi.uIcc_subset ht₁ hv')).intervalIntegrable (μ := volume))
      linarith
  have hτ (r : ℝ) (hr : r ∈ Icc 0 L) := RobertsonWalker.coneTime_mem_Icc hJ hc h.pos hu hv' huv hr
  have hτ₁ (r : ℝ) (hr : r ∈ Icc 0 L) : t₁ < RobertsonWalker.coneTime (timeAxis t₁) s u r :=
    hu.trans_le (hτ r hr).1.1
  have key := RobertsonWalker.hasDerivAt_deriv_mul_sin_radialNull (RobertsonWalker.inner_base _)
    hW (cov := leviCivitaConnection I₄ (timeAxis t₁ × S³))
    (isLeviCivitaConnection_leviCivitaConnection _) (e := (EuclideanSpace.single 0 1 : ℝ⁴))
    (n := (EuclideanSpace.single 1 1 : ℝ⁴))
    (γ := RobertsonWalker.coneGenerator (timeAxis t₁) s (⟨u, hu⟩, pole) (EuclideanSpace.single 1 1))
    (τ := RobertsonWalker.coneTime (timeAxis t₁) s u)
    (χ := fun r ↦ conformalTime s u (RobertsonWalker.coneTime (timeAxis t₁) s u r))
    (fun r hr ↦ RobertsonWalker.coneGenerator_apply hJ hc h.pos (x₀ := (⟨u, hu⟩, pole)) (hv.1 1)
      (hv.2 (by decide)) hv' huv (Ioo_subset_Icc_self hr))
    (fun r hr ↦ (hτ r (Ioo_subset_Icc_self hr)).2.2)
    (fun r hr ↦ RobertsonWalker.hasDerivAt_conformalAngle_coneTime hJ hc h.pos hu hv' huv
      (Ioo_subset_Icc_self hr))
    (fun r hr ↦ RobertsonWalker.sin_conformalAngle_pos hJ hc h.pos hu hv' hπ
      (RobertsonWalker.coneTime_mem_Ioo hJ hc h.pos hu hv' huv hr)) hlm
  rw [h.ricci_radialNull (h.inner_sq_coneGenerator_lt_one hu huv hπ hlm),
    (RobertsonWalker.coneGenerator_apply hJ hc h.pos (x₀ := (⟨u, hu⟩, pole)) (hv.1 1)
      (hv.2 (by decide)) hv' huv (Ioo_subset_Icc_self hlm)).1, hτt] at key
  -- the slope of the areal radius in the affine parameter is `roundCutVelocity`
  have hp : (deriv fun r ↦ s (RobertsonWalker.coneTime (timeAxis t₁) s u r) *
      sin (conformalTime s u (RobertsonWalker.coneTime (timeAxis t₁) s u r)))
      =ᶠ[𝓝 l] fun r ↦ roundCutVelocity s u (RobertsonWalker.coneTime (timeAxis t₁) s u r) := by
    filter_upwards [Ioo_mem_nhds hlm.1 hlm.2] with r hr
    have hr' := Ioo_subset_Icc_self hr
    have hd := (h.hasDerivAt_roundCutRadius hu (hτ₁ r hr')).comp r (hτ r hr').2.2
    have hs' := (h.pos _ (hτ₁ r hr')).ne'
    exact hd.deriv.trans (by field_simp)
  have key' := (hp.symm.hasDerivAt_iff.mpr key).comp t
    (RobertsonWalker.hasDerivAt_affineParameter hJ hc hu ht₁)
  have hs := (h.pos t ht₁).ne'
  refine (key'.congr_of_eventuallyEq ?_).congr_deriv (by field_simp; ring)
  filter_upwards [isOpen_Ioi.mem_nhds ht₁] with x hx
  simp only [Function.comp_apply]
  rw [RobertsonWalker.coneTime_integral hJ hc h.pos hu hx]

/-- **`II.prop:dustclock`, the identity, on the light cone**: up to the first antipode the
normalized affine clock delay of the future light cone of `(u, pole)`, with the areal radius of
its cut at the affine parameter `∫_u^v s` (cosmic time `v`), is the weighted dust integral. It
follows from the per-ray Jacobi equation of the cone (`hasDerivAt_roundCutVelocity_of_cone`). -/
theorem cone_clock_deficit (hu : t₁ < u) (huv : u ≤ v) (hπ : conformalTime s u v ≤ π) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    (∫ t in u..v, s t) / s u -
        √(√((cutGram (RobertsonWalker.radialCutField (timeAxis t₁)
          (fun i : Fin 4 ↦ (EuclideanSpace.single i 1 : ℝ⁴)))
          (RobertsonWalker.coneGenerator (timeAxis t₁) s (⟨u, hu⟩, pole)
            (EuclideanSpace.single 1 1 : ℝ⁴) (∫ z in u..v, s z))).det)) =
      ∫ t in u..v, (∫ z in t..v, s z) *
        (4 * π * G * (ρ₀ * (a / s t) ^ 3) * sin (conformalTime s u t)) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hL : (0 : ℝ) ≤ ∫ z in u..v, s z :=
    intervalIntegral.integral_nonneg huv fun z hz ↦ (h.pos z (hu.trans_le hz.1)).le
  rw [h.sqrt_sqrt_det_cutGram_coneGenerator hu huv hπ (right_mem_Icc.mpr hL),
    RobertsonWalker.coneTime_integral (J := timeAxis t₁) (convex_Ioi t₁)
      h.contDiffOn.continuousOn h.pos hu (hu.trans_le huv)]
  exact h.round_clock_deficit_of_hasDerivAt hu huv fun t ht ↦
    h.hasDerivAt_roundCutVelocity_of_cone hu hπ ht

/-- **The radius of the round cone is the integral of its affine velocity** in cosmic time:
`r(v) = ∫_u^v s p`, since `r(u) = 0` and `dr/dt = s p` (`hasDerivAt_roundCutRadius`). -/
theorem roundCutRadius_eq_integral (hu : t₁ < u) (huv : u ≤ v) :
    roundCutRadius s u v = ∫ t in u..v, s t * roundCutVelocity s u t := by
  have hsub (x : ℝ) (hx : x ∈ Icc u v) : t₁ < x := hu.trans_le hx.1
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (fun x hx ↦ (h.hasDerivAt_roundCutRadius hu (hsub x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ h.hasDerivAt_roundCutRadius hu (hsub x (Ioo_subset_Icc_self hx)))
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le huv]
      exact fun x hx ↦ ((h.hasDerivAt x (hsub x hx)).continuousAt.mul
        (h.continuousAt_roundCutVelocity hu (hsub x hx))).continuousWithinAt))
  rw [hI]
  simp [roundCutRadius, conformalTime]

/-- **The affine velocity of the round cone is bounded by its value at the vertex**: for
`0 ≤ G ρ₀` and `u ≤ t`, `|p(t)| ≤ 1 / s(u)`, past any number of antipodes. In cosmic time
`dr/dt = s p` and `dp/dt = -s q r` with `q = 4πG ρ₀ a³ / s⁵` (`hasDerivAt_roundCut`), and `q` is
nonincreasing because `ṡ = √(friedmannRHS) ≥ 0`; so the energy `p² + q r²` is nonincreasing
(`antitoneOn_sq_add_mul_sq_of_hasDerivAt`), and `r(u) = 0`, `p(u) = 1 / s(u)`
(`abs_le_abs_of_hasDerivAt_neg_mul_of_eq_zero`). -/
theorem abs_roundCutVelocity_le {t : ℝ} (hu : t₁ < u) (hG : 0 ≤ G * ρ₀) (ht : u ≤ t) :
    |roundCutVelocity s u t| ≤ (s u)⁻¹ := by
  have ha : 0 < a := h.init ▸ h.pos t₀ h.lt
  have hsub (x : ℝ) (hx : x ∈ Icc u t) : t₁ < x := hu.trans_le hx.1
  have hc0 : 0 ≤ 4 * π * (G * ρ₀) * a ^ 3 :=
    mul_nonneg (mul_nonneg (by positivity) hG) (pow_nonneg ha.le 3)
  let Q : ℝ → ℝ := fun x ↦ 4 * π * (G * ρ₀) * a ^ 3 * (s x ^ 5)⁻¹
  let Q' : ℝ → ℝ := fun x ↦
    -(4 * π * (G * ρ₀) * a ^ 3 * (5 * s x ^ 4 * deriv s x / (s x ^ 5) ^ 2))
  have hds (x : ℝ) (hx : t₁ < x) : HasDerivAt s (deriv s x) x :=
    (h.hasDerivAt x hx).differentiableAt.hasDerivAt
  have hQ (x : ℝ) (hx : t₁ < x) : HasDerivAt Q (Q' x) x := by
    refine ((((hds x hx).pow 5).inv (pow_ne_zero 5 (h.pos x hx).ne')).const_mul
      (4 * π * (G * ρ₀) * a ^ 3)).congr_deriv ?_
    simp only [Q', Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
    ring
  have hpu : roundCutVelocity s u u = (s u)⁻¹ := by simp [roundCutVelocity, conformalTime]
  have h0 := abs_le_abs_of_hasDerivAt_neg_mul_of_eq_zero (a := u) (b := t)
    (r := roundCutRadius s u) (p := roundCutVelocity s u) (q := Q) (q' := Q') (w := s)
    (fun x hx ↦ (h.hasDerivAt_roundCutRadius hu (hsub x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h.continuousAt_roundCutVelocity hu (hsub x hx)).continuousWithinAt)
    (fun x hx ↦ (hQ x (hsub x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ h.hasDerivAt_roundCutRadius hu (hsub x (Ioo_subset_Icc_self hx)))
    (fun x hx ↦ (h.hasDerivAt_roundCutVelocity hu (hsub x (Ioo_subset_Icc_self hx))).congr_deriv
      (by
        have := (h.pos x (hsub x (Ioo_subset_Icc_self hx))).ne'
        simp only [Q, roundCutRadius]
        field_simp))
    (fun x hx ↦ hQ x (hsub x (Ioo_subset_Icc_self hx)))
    (fun x hx ↦ by
      have hx₁ := hsub x (Ioo_subset_Icc_self hx)
      have hd : 0 ≤ deriv s x := by
        rw [(h.hasDerivAt x hx₁).deriv]
        exact Real.sqrt_nonneg _
      have := h.pos x hx₁
      exact neg_nonpos.mpr (mul_nonneg hc0
        (div_nonneg (mul_nonneg (by positivity) hd) (by positivity))))
    (fun x hx ↦ mul_nonneg hc0 (inv_nonneg.mpr (pow_nonneg (h.pos x (hsub x hx)).le 5)))
    (by simp [roundCutRadius, conformalTime]) ⟨ht, le_rfl⟩
  rwa [hpu, abs_of_pos (inv_pos.mpr (h.pos u hu))] at h0

/-- **`II.prop:dustclock`, the comparison, past every antipode**: for `u < v`,
`r(v) ≤ L(u) / s(u)`, strictly whenever the gravitational dust density is positive; equality
characterizes vacuum coupling. The note asks `χ(v) ≤ π`; this is stronger. The affine velocity
is bounded by its value at the vertex, `|p| ≤ 1 / s(u)` (`abs_roundCutVelocity_le`, the energy of
`r'' = -q r` with `q` nonincreasing), so `r(v) = ∫_u^v s p ≤ L(u) / s(u)`
(`roundCutRadius_eq_integral`). If `G ρ₀ > 0`, `p` decreases strictly before the first antipode,
so the inequality is strict; if `G ρ₀ = 0` the deficit `round_clock_deficit` vanishes. -/
theorem round_clock_comparison (hu : t₁ < u) (huv : u < v) (hG : 0 ≤ G * ρ₀) :
    roundCutRadius s u v ≤ (∫ t in u..v, s t) / s u ∧
      (roundCutRadius s u v = (∫ t in u..v, s t) / s u ↔ G * ρ₀ = 0) := by
  have ha : 0 < a := h.init ▸ h.pos t₀ h.lt
  have hsub (x : ℝ) (hx : x ∈ Icc u v) : t₁ < x := hu.trans_le hx.1
  have hsc : ContinuousOn s (Icc u v) := fun x hx ↦
    (h.hasDerivAt x (hsub x hx)).continuousAt.continuousWithinAt
  have hpc : ContinuousOn (roundCutVelocity s u) (Icc u v) := fun x hx ↦
    (h.continuousAt_roundCutVelocity hu (hsub x hx)).continuousWithinAt
  have hfc : ContinuousOn (fun t ↦ s t * roundCutVelocity s u t) (Icc u v) := hsc.mul hpc
  have hgc : ContinuousOn (fun t ↦ s t * (s u)⁻¹) (Icc u v) := hsc.mul continuousOn_const
  have hle (x : ℝ) (hx : x ∈ Icc u v) : s x * roundCutVelocity s u x ≤ s x * (s u)⁻¹ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.abs_roundCutVelocity_le hu hG hx.1))
      (h.pos x (hsub x hx)).le
  have hR : (∫ t in u..v, s t) / s u = ∫ t in u..v, s t * (s u)⁻¹ := by
    rw [intervalIntegral.integral_mul_const, div_eq_mul_inv]
  have hpu : roundCutVelocity s u u = (s u)⁻¹ := by simp [roundCutVelocity, conformalTime]
  rw [h.roundCutRadius_eq_integral hu huv.le, hR]
  refine ⟨intervalIntegral.integral_mono_on huv.le (hfc.intervalIntegrable_of_Icc huv.le)
    (hgc.intervalIntegrable_of_Icc huv.le) hle, ⟨fun H ↦ ?_, fun H ↦ ?_⟩⟩
  · -- for `G ρ₀ > 0` the inequality is strict
    by_contra hne
    have hGp : 0 < G * ρ₀ := lt_of_le_of_ne hG (Ne.symm hne)
    -- a time `t₂ ∈ (u, v)` before the first antipode
    have hχ0 : conformalTime s u u = 0 := by simp [conformalTime]
    have hχπ : conformalTime s u u < π := by rw [hχ0]; exact pi_pos
    obtain ⟨t₂, hχt₂, ht₂⟩ := ((((h.hasDerivAt_conformalTime_from hu hu).continuousAt.eventually
      (gt_mem_nhds hχπ)).filter_mono (nhdsWithin_le_nhds (s := Ioi u))).and
      (Ioo_mem_nhdsGT huv)).exists
    have hmono := h.strictMonoOn_conformalTime_from hu
    have hanti : StrictAntiOn (roundCutVelocity s u) (Icc u t₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc u t₂)
        (hpc.mono (Icc_subset_Icc_right ht₂.2.le)) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx₁ : t₁ < x := hu.trans hx.1
      rw [(h.hasDerivAt_roundCutVelocity hu hx₁).deriv]
      have hχx : 0 < conformalTime s u x := by
        have := hmono hu hx₁ hx.1
        rwa [hχ0] at this
      have hχx' : conformalTime s u x < π :=
        (hmono hx₁ (hu.trans ht₂.1) hx.2).trans hχt₂
      have hsin := Real.sin_pos_of_pos_of_lt_pi hχx hχx'
      have hsx := h.pos x hx₁
      have hform : -4 * π * G * (ρ₀ * (a / s x) ^ 3) * sin (conformalTime s u x) =
          -(4 * π * (G * ρ₀) * (a / s x) ^ 3 * sin (conformalTime s u x)) := by ring
      rw [hform]
      exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos (by positivity) hGp)
        (pow_pos (div_pos ha hsx) 3)) hsin)
    have hlt : roundCutVelocity s u t₂ < (s u)⁻¹ := by
      have := hanti (left_mem_Icc.mpr ht₂.1.le) (right_mem_Icc.mpr ht₂.1.le) ht₂.1
      rwa [hpu] at this
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huv hfc hgc
      (fun x hx ↦ hle x (Ioc_subset_Icc_self hx))
      ⟨t₂, Ioo_subset_Icc_self ht₂, mul_lt_mul_of_pos_left hlt (h.pos t₂ (hu.trans ht₂.1))⟩
    exact this.ne H
  · -- in vacuum the deficit vanishes
    have hdef := h.round_clock_deficit hu huv.le
    have hz (t : ℝ) : (∫ z in t..v, s z) *
        (4 * π * G * (ρ₀ * (a / s t) ^ 3) * sin (conformalTime s u t)) = 0 := by
      have hform : 4 * π * G * (ρ₀ * (a / s t) ^ 3) = 4 * π * (G * ρ₀) * (a / s t) ^ 3 := by
        ring
      rw [hform, H]
      ring
    simp only [hz, intervalIntegral.integral_zero, sub_eq_zero] at hdef
    rw [← h.roundCutRadius_eq_integral hu huv.le, ← hR, hdef]

/-- **`II.prop:dustclock`, the comparison, from the clock inequality of null congruences**: for
`u < v` with `χ(v) ≤ 2π`, `r(v) ≤ L(u) / s(u)`, with equality iff `G ρ₀ = 0`. It is
`RobertsonWalker.clock_comparison_coneGenerator` on the future light cone of `(u, pole)` in
`flrwMetric`, along its generator in the direction `e₁`, and `flrwMetric` meets its hypotheses:
null convergence is asked only before the first antipode, where the generator is off the poles
and `Ric(k, k) = 8πG ρ / s² ≥ 0` (`ricci_radialNull`), with equality iff `G ρ₀ = 0`. Up to the
first antipode the inequality is the clock inequality of the cone
(`CovariantDerivative.clock_comparison_arealRadius`); between `π` and `2π` it is
`sin χ(v) ≤ 0`. `round_clock_comparison` is the same statement for every `u < v`, by the energy
of `r'' = -q r`. -/
theorem round_clock_comparison_of_cone (hu : t₁ < u) (huv : u < v)
    (hπ : conformalTime s u v ≤ 2 * π) (hG : 0 ≤ G * ρ₀) :
    roundCutRadius s u v ≤ (∫ t in u..v, s t) / s u ∧
      (roundCutRadius s u v = (∫ t in u..v, s t) / s u ↔ G * ρ₀ = 0) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hv := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
  have ha : 0 < a := h.init ▸ h.pos t₀ h.lt
  have hJ : Convex ℝ ((timeAxis t₁ : Set ℝ)) := convex_Ioi t₁
  have hc : ContinuousOn s (timeAxis t₁) := h.contDiffOn.continuousOn
  have hv' : t₁ < v := hu.trans huv
  set L := ∫ z in u..v, s z with hL
  set γ := RobertsonWalker.coneGenerator (timeAxis t₁) s (⟨u, hu⟩, pole)
    (EuclideanSpace.single 1 1 : ℝ⁴) with hγ
  have hs (l : ℝ) : 0 < s (γ l).1 := h.pos _ (γ l).1.2
  -- before the first antipode the generator is off the poles, where `Ric(k, k) = 8πG ρ / s²`
  have hRic (l : ℝ) (hl : l ∈ Ioo 0 L)
      (hχ : conformalTime s u (RobertsonWalker.coneTime (timeAxis t₁) s u l) < π) :
      (leviCivitaConnection I₄ (timeAxis t₁ × S³)).ricci (γ l)
        (RobertsonWalker.radialNull (timeAxis t₁) 3 s (EuclideanSpace.single 0 1 : ℝ⁴) (γ l))
        (RobertsonWalker.radialNull (timeAxis t₁) 3 s (EuclideanSpace.single 0 1 : ℝ⁴) (γ l)) =
      8 * π * G * (ρ₀ * (a / s (γ l).1) ^ 3) / s (γ l).1 ^ 2 := by
    obtain ⟨-, h2⟩ := RobertsonWalker.coneGenerator_apply hJ hc h.pos (x₀ := (⟨u, hu⟩, pole))
      (hv.1 1) (hv.2 (by decide)) hv' huv.le (Ioo_subset_Icc_self hl)
    have hτ := RobertsonWalker.coneTime_mem_Ioo hJ hc h.pos hu hv' huv.le hl
    have hχ0 : 0 < conformalTime s u (RobertsonWalker.coneTime (timeAxis t₁) s u l) := by
      have := h.strictMonoOn_conformalTime_from hu hu (hu.trans hτ.1) hτ.1
      simpa [conformalTime] using this
    refine h.ricci_radialNull ?_
    rw [h2]
    exact InnerProductGeometry.inner_cos_smul_add_sin_smul_sq_lt_one (hv.1 0) (hv.2 (by decide))
      (Real.sin_pos_of_pos_of_lt_pi hχ0 hχ).ne'
  have key := RobertsonWalker.clock_comparison_coneGenerator (m := 2)
    (RobertsonWalker.inner_base _) hW two_ne_zero
    (cov := leviCivitaConnection I₄ (timeAxis t₁ × S³))
    (isLeviCivitaConnection_leviCivitaConnection _) hJ (x₀ := (⟨u, hu⟩, pole)) (hv.1 1)
    (hv.2 (by decide)) hv' huv.le hπ
    (fun l hl hχ ↦ by
      have := hs l
      have h1 : 0 ≤ 8 * π * (G * ρ₀) := by positivity
      have h2 : 0 ≤ (a / s (γ l).1) ^ 3 / s (γ l).1 ^ 2 := by positivity
      exact (mul_nonneg h1 h2).trans_eq ((by ring : 8 * π * (G * ρ₀) *
        ((a / s (γ l).1) ^ 3 / s (γ l).1 ^ 2) = _).trans (hRic l hl hχ).symm))
  refine ⟨key.1, key.2.trans ⟨fun H ↦ ?_, fun H l hl hχ ↦ ?_⟩⟩
  · -- the Ricci curvature vanishes at a time `t₂ ∈ (u, v)` before the first antipode
    have hχπ : conformalTime s u u < π := by simp [conformalTime, pi_pos]
    obtain ⟨t₂, hχt₂, ht₂⟩ := ((((h.hasDerivAt_conformalTime_from hu hu).continuousAt.eventually
      (gt_mem_nhds hχπ)).filter_mono (nhdsWithin_le_nhds (s := Ioi u))).and
      (Ioo_mem_nhdsGT huv)).exists
    have ht₂₁ : t₁ < t₂ := hu.trans ht₂.1
    set l := ∫ z in u..t₂, s z with hl_def
    have hτ : RobertsonWalker.coneTime (timeAxis t₁) s u l = t₂ :=
      RobertsonWalker.coneTime_integral hJ hc h.pos hu ht₂₁
    have hl : l ∈ Ioo 0 L := by
      refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hc.mono (ordConnected_Ioi.uIcc_subset hu ht₂₁)).intervalIntegrable (μ := volume))
        (fun z hz ↦ h.pos z (hu.trans hz.1)) ht₂.1, ?_⟩
      have hpos : 0 < ∫ z in t₂..v, s z := intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hc.mono (ordConnected_Ioi.uIcc_subset ht₂₁ hv')).intervalIntegrable (μ := volume))
        (fun z hz ↦ h.pos z (ht₂₁.trans hz.1)) ht₂.2
      have := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (ordConnected_Ioi.uIcc_subset hu ht₂₁)).intervalIntegrable (μ := volume))
        ((hc.mono (ordConnected_Ioi.uIcc_subset ht₂₁ hv')).intervalIntegrable (μ := volume))
      linarith
    have hχl : conformalTime s u (RobertsonWalker.coneTime (timeAxis t₁) s u l) < π := by
      rw [hτ]
      exact hχt₂
    have h2 : (leviCivitaConnection I₄ (timeAxis t₁ × S³)).ricci (γ l)
        (RobertsonWalker.radialNull (timeAxis t₁) 3 s (EuclideanSpace.single 0 1 : ℝ⁴) (γ l))
        (RobertsonWalker.radialNull (timeAxis t₁) 3 s (EuclideanSpace.single 0 1 : ℝ⁴) (γ l)) =
        0 := H l hl hχl
    rw [hRic l hl hχl] at h2
    have hsm := hs l
    have h3 : 8 * π * G * (ρ₀ * (a / s (γ l).1) ^ 3) = 0 := by
      rcases div_eq_zero_iff.mp h2 with h4 | h4
      · exact h4
      · exact absurd h4 (pow_ne_zero 2 hsm.ne')
    have h5 : (a / s (γ l).1) ^ 3 ≠ 0 := pow_ne_zero 3 (div_pos ha hsm).ne'
    have h6 : 8 * π * (G * ρ₀) * (a / s (γ l).1) ^ 3 = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp h6 with h7 | h7
    · rcases mul_eq_zero.mp h7 with h8 | h8
      · exact absurd h8 (by positivity)
      · exact h8
    · exact absurd h7 h5
  · refine (hRic l hl hχ).trans ?_
    have : G * ρ₀ * (a / s (γ l).1) ^ 3 = 0 := by rw [H, zero_mul]
    have h3 : 8 * π * G * (ρ₀ * (a / s (γ l).1) ^ 3) = 0 := by
      linear_combination 8 * π * this
    rw [h3, zero_div]

/-- **`II.prop:dustclock`, the comparison, for the Gram determinant of the cone**: for `u < v`,
past every antipode, the areal radius `√√det G` of the cut of the future light cone of
`(u, pole)` at cosmic time `v` is at most `L(u) / s(u)`, with equality iff `G ρ₀ = 0`. The
Gram determinant of the connecting fields `RobertsonWalker.radialCutField` along
`RobertsonWalker.coneGenerator` is `(s sin χ)⁴` (`RobertsonWalker.cutGram_radialCutField`), so
`√√det G = |s sin χ|`; and `|r(v)| = |∫_u^v s p| ≤ L(u) / s(u)` (`abs_roundCutVelocity_le`),
strictly where `r(v) < 0` because `p(u) = 1 / s(u) > -1 / s(u)`. -/
theorem cone_clock_comparison (hu : t₁ < u) (huv : u < v) (hG : 0 ≤ G * ρ₀) :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    let r := √(√((cutGram (RobertsonWalker.radialCutField (timeAxis t₁)
      (fun i : Fin 4 ↦ (EuclideanSpace.single i 1 : ℝ⁴)))
      (RobertsonWalker.coneGenerator (timeAxis t₁) s (⟨u, hu⟩, pole)
        (EuclideanSpace.single 1 1 : ℝ⁴) (∫ z in u..v, s z))).det))
    r ≤ (∫ t in u..v, s t) / s u ∧ (r = (∫ t in u..v, s t) / s u ↔ G * ρ₀ = 0) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hv := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
  have hv' : t₁ < v := hu.trans huv
  have hL : (0 : ℝ) ≤ ∫ z in u..v, s z :=
    intervalIntegral.integral_nonneg huv.le fun z hz ↦ (h.pos z (hu.trans_le hz.1)).le
  intro r
  -- the areal radius of the cut at cosmic time `v` is `|s sin χ|`
  have hr : r = |roundCutRadius s u v| := by
    obtain ⟨h1, h2⟩ := RobertsonWalker.coneGenerator_apply (J := timeAxis t₁) (convex_Ioi t₁)
      h.contDiffOn.continuousOn h.pos (x₀ := (⟨u, hu⟩, pole)) (hv.1 1) (hv.2 (by decide)) hv'
      huv.le (right_mem_Icc.mpr hL)
    simp only [r]
    rw [RobertsonWalker.cutGram_radialCutField (m := 2) hW hv h2, Matrix.det_smul, Matrix.det_one,
      mul_one, Fintype.card_fin, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs, h1,
      RobertsonWalker.coneTime_integral (J := timeAxis t₁) (convex_Ioi t₁)
        h.contDiffOn.continuousOn h.pos hu hv', roundCutRadius]
    rfl
  have hsub (x : ℝ) (hx : x ∈ Icc u v) : t₁ < x := hu.trans_le hx.1
  have hsu := h.pos u hu
  have hsc : ContinuousOn s (Icc u v) := fun x hx ↦
    (h.hasDerivAt x (hsub x hx)).continuousAt.continuousWithinAt
  have hpc : ContinuousOn (roundCutVelocity s u) (Icc u v) := fun x hx ↦
    (h.continuousAt_roundCutVelocity hu (hsub x hx)).continuousWithinAt
  have hgc : ContinuousOn (fun t ↦ s t * (s u)⁻¹) (Icc u v) := hsc.mul continuousOn_const
  have hR : (∫ t in u..v, s t) / s u = ∫ t in u..v, s t * (s u)⁻¹ := by
    rw [intervalIntegral.integral_mul_const, div_eq_mul_inv]
  have hpu : roundCutVelocity s u u = (s u)⁻¹ := by simp [roundCutVelocity, conformalTime]
  have hrI := h.roundCutRadius_eq_integral hu huv.le
  have hab (x : ℝ) (hx : x ∈ Icc u v) : |s x * roundCutVelocity s u x| ≤ s x * (s u)⁻¹ := by
    rw [abs_mul, abs_of_pos (h.pos x (hsub x hx))]
    exact mul_le_mul_of_nonneg_left (h.abs_roundCutVelocity_le hu hG hx.1)
      (h.pos x (hsub x hx)).le
  have habs : |roundCutRadius s u v| ≤ (∫ t in u..v, s t) / s u := by
    rw [hrI, hR]
    exact (intervalIntegral.abs_integral_le_integral_abs huv.le).trans
      (intervalIntegral.integral_mono_on huv.le
        ((continuous_abs.comp_continuousOn (hsc.mul hpc)).intervalIntegrable_of_Icc huv.le)
        (hgc.intervalIntegrable_of_Icc huv.le) hab)
  rw [hr]
  refine ⟨habs, ⟨fun H ↦ ?_, fun H ↦ ?_⟩⟩
  · rcases le_or_gt 0 (roundCutRadius s u v) with h0 | h0
    · rw [abs_of_nonneg h0] at H
      exact (h.round_clock_comparison hu huv hG).2.mp H
    · -- a negative radius has `-r(v) = ∫ s (-p) < L(u) / s(u)`, since `-p(u) < 1 / s(u)`
      exfalso
      rw [abs_of_neg h0, hrI, hR, ← intervalIntegral.integral_neg] at H
      have hfn : ContinuousOn (fun t ↦ -(s t * roundCutVelocity s u t)) (Icc u v) :=
        (hsc.mul hpc).neg
      have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huv hfn hgc
        (fun x hx ↦ (neg_le_abs _).trans (hab x (Ioc_subset_Icc_self hx)))
        ⟨u, left_mem_Icc.mpr huv.le, by
          rw [hpu, mul_inv_cancel₀ hsu.ne']
          norm_num⟩
      exact this.ne H
  · rw [(h.round_clock_comparison hu huv hG).2.mpr H]
    exact abs_of_nonneg (div_nonneg hL hsu.le)

end PseudoRiemannian.FLRW.IsFriedmannScale
