/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinHilbert
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WeightedEinsteinHilbert
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.FundamentalLemma
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita

/-!
# The action principle of general relativity with matter

On a boundaryless manifold of any dimension `k + 1`, with a `C²` pseudo-Riemannian metric `g` of
any signature, a cosmological constant `Λ` and a coupling `κ`, the total action is the relative
Einstein–Hilbert action plus `2κ` times a matter action,
`S(gₛ) = ∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ S_m(gₛ)`,
along metrics `gₛ = g + s h`. The matter action enters only through its first variation, which
defines the stress tensor: `d/ds S_m(g + s h) = ½ ∫ ⟨h, T⟩_g dvol_g` at `s = 0` (Hilbert's stress
tensor `T^{ab} = (2/√|g|) δS_m/δg_{ab}`; vacuum energy `ρ` has `T = -ρ g`, the perfect fluid of
`StressEnergy.lean` with pressure `-ρ`). The relative action asks nothing of `g` at
infinity, so noncompact solutions such as de Sitter space are covered.

**The action is stationary under every compactly supported variation exactly when `g` solves
Einstein's equation `G + Λ g = κ T`** (`PseudoRiemannian.SatisfiesEinstein`). The first variation
of the total action is `-∫ ⟨h, G + Λ g⟩ dvol + κ ∫ ⟨h, T⟩ dvol` (Hilbert's variation,
`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two`); it vanishes on a
solution, and conversely the fundamental lemma for symmetric two-tensors
(`eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`, localized rank-one tests and
polarization, valid in every signature) recovers the equation from the integrals.

The normalization `S_rel + 2κ S_m` needs no `κ ≠ 0`: at `κ = 0` it is pure gravity. The textbook
action `(2κ)⁻¹ S_rel + S_m` is `(2κ)⁻¹` times it, and gives the same equation for `κ ≠ 0`.

## Main statements

* `PseudoRiemannian.hasDerivAt_densityIntegral_metricInner_sub_innerSL`: **every field `T` is the
  stress tensor of a matter action**, `S_m(G) = ½ ∫ ⟨G - g, T⟩_g dvol_g`: the matter hypothesis is
  never vacuous.
* `CovariantDerivative.IsLeviCivitaConnection.action_stationary_iff`: **the action principle**,
  `δ (S_rel + 2κ S_m) = 0 ↔ G + Λ g = κ T`, at every `κ`.
* `IsLeviCivitaConnection.action_stationary_iff_of_ne_zero`: the textbook normalization
  `(2κ)⁻¹ S_rel + S_m`, for `κ ≠ 0`.
* `IsLeviCivitaConnection.action_stationary_vacuum_iff`: **without matter, the relative
  Einstein–Hilbert action is stationary exactly at the solutions of `G + Λ g = 0`**.
* `IsLeviCivitaConnection.action_stationary_vacuumEnergy_iff`: **vacuum energy**: the matter
  action `-ρ ∫ (dvol_G - dvol_g)` has `T = -ρ g`
  (`hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`), and the action is stationary
  exactly at the solutions of `G + (Λ + κ ρ) g = 0`; on a solution of `G + Λ₀ g = 0` it is
  stationary exactly when `Λ + κ ρ = Λ₀` (`action_stationary_vacuumEnergy_iff_eq`).
* `CovariantDerivative.SatisfiesEinstein.cosmologicalConstant_eq`: the cosmological constant of a
  solution is unique wherever a tangent space is nonzero.

## Hypotheses

Of `action_stationary_iff`.
* `∇` a Levi-Civita connection (`hcov`): FORCED. It names the background term `scal_g` of the
  relative action. For the Levi-Civita connection `∇` of the conformally flat metric `e^{2a} η`
  on a pseudo-Euclidean space of dimension `n ≥ 3`, `a` a covector with `η(a, a) ≠ 0` (the
  carrier of `tests/EinsteinCountermodels.lean`), the scalar curvature of `∇` against `η` is the
  constant `-(n - 1)(n - 2) η(a, a) ≠ 0`; every relative integrand is then `(n - 1)(n - 2) η(a, a)
  dvol` off a compact set, not integrable, so every relative action is `0` and the action is
  stationary, while flat space fails `G + g = 0` (`Λ = 1`, `S_m = 0`, `T = 0`).
* `T` continuous (`hTc`): FORCED, compiled (`ActionPrincipleTest.Flat.hTc_forced_flat`,
  `tests/ActionPrinciple.lean`). A symmetric field nonzero at one point only pairs to zero with
  every `h`, so `S_m = 0` satisfies `hT`; flat space with `Λ = 0` is stationary, while `0 ≠ κ T`
  for `κ ≠ 0`.
* `T` symmetric (`hTs`): FORCED, compiled (`ActionPrincipleTest.hTs_forced` on every vacuum
  solution, closed on the Euclidean plane by `ActionPrincipleTest.Flat.hTs_forced_flat`). An
  antisymmetric continuous `T ≠ 0` pairs to zero with every symmetric `h`
  (`metricInner_eq_zero_of_symm_of_antisymm`), with the same conclusion.
* `hT`: the definition of the stress tensor (model data), satisfiable for every `T`
  (`hasDerivAt_densityIntegral_metricInner_sub_innerSL`).
* The variations `h` vanish off a compact set: FORCED. On flat `ℝ³`, which solves `G = 0`, the
  conformal variation `h = f g` with `f = 1/|x|` off a ball has relative action `∫ scal_{gₛ}
  dvol_{gₛ}`, of derivative `-2 ∫ Δf dvol = 8π`, the flux at infinity
  (`EinsteinHilbert.lean`, hypotheses of the relative variation).
* The variations and the metric of class `C²`: the textbook regularity, at which the curvature of
  `g + s h` is named and the test fields `X♭ ⊗ X♭` of the fundamental lemma are admissible.
* `IsManifold I 3 M`: the class of the canonical predicate, whose `C¹` Levi-Civita connection of
  a `C²` metric lives there (at `IsManifold I 2 M` the statement does not elaborate). The families
  `g + s h` (`exists_leviCivitaConnection_family_add_smul_of_two`) and the fundamental lemma (at
  `IsManifold I (2 + 1) M`) ask no more: bump functions are `C^n` at class `n`.
* `I.Boundaryless`, `T2Space M`: ROUTE (the divergence theorem in Hilbert's variation; the density
  integral and the fundamental lemma).
* No `κ ≠ 0`; in `action_stationary_iff_of_ne_zero` it is FORCED, compiled
  (`ActionPrincipleTest.textbook_kappa_forced`: `(2 · 0)⁻¹ = 0`, so the action is `S_m`,
  stationary for `S_m = 0` and `T = 0` whatever the metric, which would solve `G + Λ g = 0` for
  both `Λ = 0` and `Λ = 1` on every nonempty manifold of positive dimension).

Of `SatisfiesEinstein.cosmologicalConstant_eq` and `action_stationary_vacuumEnergy_iff_eq`: the
nonzero tangent vector is FORCED (on the empty manifold every `Λ` solves `G + Λ g = 0`, and every
action is stationary).

## References

* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)*, Göttinger Nachrichten (1915).
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984), Appendix E.1.
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973), §3.3.
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]

/-- **Every field of bilinear forms is the stress tensor of a matter action**: the linear action
`S_m(G) = ½ ∫ ⟨G - g, T⟩_g dvol_g` has first variation `½ ∫ ⟨h, T⟩_g dvol_g` along `g + s h`, for
every `T` and every `h`; it is `s` times that integral. So the matter hypothesis of
`IsLeviCivitaConnection.action_stationary_iff` is satisfiable for every stress tensor. -/
theorem hasDerivAt_densityIntegral_metricInner_sub_innerSL
    (T h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2⁻¹ * Manifold.densityIntegral I (fun x b ↦
        metricInner ((flatEquiv (TangentSpace I x) :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x -
            PseudoInnerProductSpace.innerSL) (T x) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
            x b))
      (2⁻¹ * Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (T x) *
        Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x b)) 0 := by
  refine (hasDerivAt_mul_const (2⁻¹ * Manifold.densityIntegral I (fun x b ↦
    metricInner (h x) (T x) * Manifold.volumeDensity (n := k + 1) I
      (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  beta_reduce
  rw [mul_left_comm, ← smul_eq_mul s, ← Manifold.densityIntegral_const_smul I (fun x L b ↦ by
    rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm])]
  congr 2
  funext x b
  rw [metricInner_comm, metricInner_sub_right, metricInner_add_right, metricInner_smul_right,
    coe_flatEquiv, metricInner_comm (T x) (h x), Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- **The cosmological constant of a solution is unique**: `G + Λ₁ g = κ T` and `G + Λ₂ g = κ T`
force `Λ₁ = Λ₂` at a point with a nonzero tangent vector, where the metric pairs it nontrivially.
On the empty manifold or in dimension zero every `Λ` solves the vacuum equation. -/
theorem SatisfiesEinstein.cosmologicalConstant_eq {Λ₁ Λ₂ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h₁ : cov.SatisfiesEinstein Λ₁ κ T) (h₂ : cov.SatisfiesEinstein Λ₂ κ T) {x : M}
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ₁ = Λ₂ := by
  by_contra hΛ
  refine hv (PseudoInnerProductSpace.eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have e₁ := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w) (h₁ x)
  have e₂ := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w) (h₂ x)
  beta_reduce at e₁ e₂
  rw [add_apply, add_apply] at e₁ e₂
  simp only [smul_apply, smul_eq_mul] at e₁ e₂
  rw [PseudoInnerProductSpace.innerSL_apply] at e₁ e₂
  exact (mul_eq_zero.1 (by linear_combination e₁ - e₂ : (Λ₁ - Λ₂) * inner ℝ v w = 0)).resolve_left
    (sub_ne_zero.2 hΛ)

end CovariantDerivative

namespace CovariantDerivative.IsLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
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

/-- **The action principle of general relativity with matter** (Hilbert; Wald, *General
Relativity*, Appendix E.1), in every dimension and signature and at every coupling `κ`: for a `C²`
metric `g` with Levi-Civita connection `∇` on a `C³` boundaryless manifold, a cosmological
constant `Λ`, and a continuous symmetric stress tensor `T` defined by a matter action `S_m` (its
first variation along `g + s h` is `½ ∫ ⟨h, T⟩_g dvol_g`), the total action
`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ S_m(gₛ)` is stationary at `s = 0`
along every family of `C²` metrics `gₛ = g + s h` with Levi-Civita connections, for every
symmetric `C²` field `h` vanishing off a compact set, exactly when `g` solves Einstein's equation
`G + Λ g = κ T`. The first variation is `-∫ ⟨h, G + Λ g⟩ dvol_g + κ ∫ ⟨h, T⟩ dvol_g`
(`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two`); the families
exist (`exists_leviCivitaConnection_family_add_smul_of_two`), and the fundamental lemma for
symmetric two-tensors (`eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`) applies
to the continuous symmetric fields `G + Λ g` (`contMDiff_einsteinTensor_of_two`) and `κ T`. -/
theorem action_stationary_iff (hcov : cov.IsLeviCivitaConnection) (Λ κ : ℝ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (T x) * dvol x b)) 0) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
            2 * κ * Smatter (gs s).metric) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ T := by
  have : IsManifold I (((2 : ℕ) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have hlaw (f : M → ℝ) :
      ∀ x (L : E →L[ℝ] E) b, f x * dvol x (⇑L ∘ b) = |L.det| • (f x * dvol x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  -- `∫ ⟨h, κ T⟩ = κ ∫ ⟨h, T⟩`.
  have hκ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
      Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (κ • T x) * dvol x b) =
        κ * Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (T x) * dvol x b) := by
    rw [← smul_eq_mul, ← Manifold.densityIntegral_const_smul I (hlaw _)]
    congr 1
    funext x b
    simp only [Pi.smul_apply, smul_eq_mul, metricInner_smul_right]
    ring
  -- The first variation of the total action: Hilbert's, and the matter's by definition of `T`.
  have htot : ∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
            2 * κ * Smatter (gs s).metric)
          (-Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (cov.einsteinTensor x +
              (Λ • PseudoInnerProductSpace.innerSL :
                TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) * dvol x b) +
            2 * κ * (2⁻¹ * Manifold.densityIntegral I (fun x b ↦
              metricInner (h x) (T x) * dvol x b))) 0 := by
    intro h K hh hsymm hK hhK gs covs _ hgs hcovs
    refine (hcov.hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two
      (k := k) hh hK hhK Λ gs hgs covs hcovs).add
      (((hT h hh hsymm K hK hhK).congr_of_eventuallyEq ?_).const_mul (2 * κ))
    filter_upwards [hgs] with s hs
    exact congrArg Smatter (funext hs)
  constructor
  · intro hst
    have hEq : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
        ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
          Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (cov.einsteinTensor x +
            (Λ • PseudoInnerProductSpace.innerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) * dvol x b) =
          Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (κ • T x) * dvol x b) := by
      intro h hh hsymm K hK hhK
      obtain ⟨gs, covs, hc, hgs, hLC⟩ :=
        exists_leviCivitaConnection_family_add_smul_of_two hh hsymm hK hhK
      rw [hκ]
      linarith [(htot h K hh hsymm hK hhK gs covs hgs (Eventually.of_forall hLC)).unique
        (hst h K hh hsymm hK hhK gs covs hgs (Eventually.of_forall hLC))]
    have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% fun x ↦
        cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.innerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
      hcov.contMDiff_einsteinTensor_of_two.add_section
        ((contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).const_smul_section (a := Λ))
    refine hcov.satisfiesEinstein_iff.1 fun x ↦ congrFun
      (eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq (n := 2) (k := k) hA
        (hTc.const_smul_section (a := κ)) (fun x a b ↦ ?_) (fun x a b ↦ ?_) hEq) x
    · simp only [add_apply, smul_apply, PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ),
        smul_eq_mul]
      rw [hcov.isMetricCompatible.einsteinTensor_comm hcov.torsion x a b,
        PseudoInnerProductSpace.inner_comm a b]
    · simp only [Pi.smul_apply, smul_apply, smul_eq_mul, hTs x a b]
  · intro hE h K hh hsymm hK hhK gs covs _ hgs hcovs
    refine (htot h K hh hsymm hK hhK gs covs hgs hcovs).congr_deriv ?_
    have hG : ∀ x, cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x :=
      hcov.satisfiesEinstein_iff.2 hE
    simp only [hG, hκ]
    ring

/-- **The action principle in the textbook normalization** `(2κ)⁻¹ S_rel + S_m`, for `κ ≠ 0`: it
is `(2κ)⁻¹` times the action of `action_stationary_iff`, so it is stationary exactly at the
solutions of `G + Λ g = κ T`. -/
theorem action_stationary_iff_of_ne_zero (hcov : cov.IsLeviCivitaConnection) (Λ : ℝ) {κ : ℝ}
    (hκ : κ ≠ 0) {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            (flatEquiv (TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (T x) * dvol x b)) 0) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
        HasDerivAt (fun s ↦ (2 * κ)⁻¹ * Manifold.densityIntegral I (fun x b ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
                Manifold.volumeDensity (n := k + 1) I (gs s).metric x b -
              (cov.scalarCurvature x - 2 * Λ) * dvol x b) +
            Smatter (gs s).metric) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ T := by
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have key (F G : ℝ → ℝ) : HasDerivAt (fun s ↦ (2 * κ)⁻¹ * F s + G s) 0 0 ↔
      HasDerivAt (fun s ↦ F s + 2 * κ * G s) 0 0 :=
    ⟨fun hd ↦ ((hd.const_mul (2 * κ)).congr_deriv (mul_zero _)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by beta_reduce; rw [mul_add, mul_inv_cancel_left₀ h2κ]),
      fun hd ↦ ((hd.const_mul (2 * κ)⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by beta_reduce; rw [mul_add, inv_mul_cancel_left₀ h2κ])⟩
  rw [← hcov.action_stationary_iff Λ κ hTc hTs Smatter hT]
  exact forall_congr' fun h ↦ forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun gs ↦ forall_congr' fun covs ↦
      forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ key _ _

/-- **The action principle with vacuum energy**: the matter action `S_m(G) = -ρ ∫ (dvol_G - dvol_g)`
of a vacuum energy density `ρ` has stress tensor `T = -ρ g` (the relative weighted volume,
`hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`), a perfect fluid with pressure `-ρ`,
so the total action is stationary under every compactly supported variation exactly when `g`
solves the vacuum equation with the effective cosmological constant `Λ + κ ρ`
(`satisfiesEinstein_smul_innerSL_iff`). -/
theorem action_stationary_vacuumEnergy_iff (hcov : cov.IsLeviCivitaConnection) (Λ κ ρ : ℝ) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
            2 * κ * Manifold.densityIntegral I (fun x b ↦
              -ρ * Manifold.volumeDensity (n := k + 1) I (gs s).metric x b - -ρ * dvol x b))
          0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * ρ) 1 0 := by
  have hlaw (f : M → ℝ) :
      ∀ x (L : E →L[ℝ] E) b, f x * dvol x (⇑L ∘ b) = |L.det| • (f x * dvol x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% fun x : M ↦
      ((-ρ) • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
    (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).const_smul_section (a := -ρ)
  refine (hcov.action_stationary_iff Λ κ hTc (fun x a b ↦ ?_)
    (fun G ↦ Manifold.densityIntegral I (fun x b ↦
      -ρ * Manifold.volumeDensity (n := k + 1) I G x b - -ρ * dvol x b))
    fun h hh _ K hK hhK ↦ ?_).trans ?_
  · simp only [smul_apply, PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ), smul_eq_mul]
    rw [PseudoInnerProductSpace.inner_comm a b]
  · refine (hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul (k := k)
      (hh.of_le zero_le_two) hK hhK (f := fun _ ↦ -ρ) continuous_const).congr_deriv ?_
    rw [← smul_eq_mul (2⁻¹ : ℝ) (Manifold.densityIntegral I _),
      ← Manifold.densityIntegral_const_smul I (hlaw _)]
    congr 1
    funext x b
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [metricInner_smul_right, metricInner_innerSL]
    ring
  · exact satisfiesEinstein_smul_innerSL_iff.trans (by rw [mul_neg, sub_neg_eq_add])

/-- **The vacuum action principle**: without matter, the relative Einstein–Hilbert action with
cosmological constant `Λ` is stationary under every compactly supported variation exactly when
`g` solves the vacuum equation `G + Λ g = 0`: `action_stationary_vacuumEnergy_iff` at `κ = 0`,
`ρ = 0`. -/
theorem action_stationary_vacuum_iff (hcov : cov.IsLeviCivitaConnection) (Λ : ℝ) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
              (cov.scalarCurvature x - 2 * Λ) * dvol x b)) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ 1 0 := by
  simpa only [mul_zero, zero_mul, add_zero] using hcov.action_stationary_vacuumEnergy_iff Λ 0 0

/-- **The action with vacuum energy reads off the cosmological constant**: on a solution of
`G + Λ₀ g = 0` with a nonzero tangent vector, the action `S_rel + 2κ S_vac` is stationary under
every compactly supported variation exactly when `Λ + κ ρ = Λ₀`
(`action_stationary_vacuumEnergy_iff`; the cosmological constant of a solution is unique,
`SatisfiesEinstein.cosmologicalConstant_eq`). -/
theorem action_stationary_vacuumEnergy_iff_eq (hcov : cov.IsLeviCivitaConnection) {Λ₀ : ℝ}
    (hvac : PseudoRiemannian.SatisfiesEinstein I M Λ₀ 1 0) {x : M} {v : TangentSpace I x}
    (hv : v ≠ 0) (Λ κ ρ : ℝ) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
            2 * κ * Manifold.densityIntegral I (fun x b ↦
              -ρ * Manifold.volumeDensity (n := k + 1) I (gs s).metric x b - -ρ * dvol x b))
          0 0) ↔
      Λ + κ * ρ = Λ₀ :=
  (hcov.action_stationary_vacuumEnergy_iff Λ κ ρ).trans
    ⟨fun h ↦ SatisfiesEinstein.cosmologicalConstant_eq h hvac hv, fun h ↦ by rw [h]; exact hvac⟩

end CovariantDerivative.IsLeviCivitaConnection
