/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinHilbert
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ActionPrinciple
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinScalar

/-!
# Four-dimensional de Sitter space

The background spacetime of the papers: de Sitter space of radius `ℓ`, the pseudosphere
`⟪x, x⟫ = ℓ²` in five-dimensional Minkowski space `F × ℝ` (`PseudoInnerProductSpace.prodDiff`,
signature `(-, +, +, +, +)`), solves the vacuum Einstein equation `G + Λ g = 0` with `Λ = 3 / ℓ²`.
This is the case `n = 4`, `c = ℓ²` of the host theorem
`PseudoRiemannian.isEinsteinVacuum_coe_pseudosphere` (`Λ = (n - 1)(n - 2) / (2c)`), for every
Levi-Civita connection of the induced metric (the global instance `pseudosphere.metric`). That the
induced metric is Lorentzian is `PseudoRiemannian.isLorentzian_deSitter`.

## The relative action

De Sitter space is a critical point of the relative Einstein–Hilbert action
`∫ ((scal_{g + s h} - 2Λ) dvol_{g + s h} - (scal_g - 2Λ) dvol_g)`, `Λ = 3 / ℓ²`, under every
compactly supported variation `h`. The action `∫ (scal - 2Λ) dvol = (6 / ℓ²) vol` itself diverges
(de Sitter space has infinite volume; not formalized here), so the first variation of the absolute
action, which asks it to be integrable, does not apply; the relative one asks nothing at infinity.

* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_pseudosphere`: **the first variation of the
  relative Einstein–Hilbert action of a pseudosphere** of `c`, in dimension `k + 1` and every
  signature, is `(k (k - 1) / (2c) - Λ) ∫ tr_g h dvol_g`.
* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_deSitter_four`: **four-dimensional de Sitter
  space is a critical point of the relative Einstein–Hilbert action with `Λ = 3 / ℓ²`**.
* `PseudoRiemannian.action_stationary_vacuumEnergy_deSitter_four`: **de Sitter space is a critical
  point of the action with vacuum energy** `ρ` whenever `Λ + κ ρ = 3 / ℓ²`, for instance with
  `Λ = 0` and the vacuum energy alone
  (`IsLeviCivitaConnection.action_stationary_vacuumEnergy_iff`).
* `PseudoRiemannian.isEinsteinScalarSolution_const_deSitter_four`,
  `action_stationary_scalarField_const_deSitter_four`: **de Sitter space with a constant scalar
  field at a critical point `c` of its potential solves the Einstein–scalar system**, and is a
  critical point of the action with the scalar field (for every potential), whenever
  `Λ + κ V(c) = 3 / ℓ²`
  (`isEinsteinScalarSolution_const`, `IsLeviCivitaConnection.action_stationary_scalarField_iff`).

## Main statements

* `PseudoRiemannian.satisfiesEinstein_deSitter_four`: **four-dimensional de Sitter space of
  radius `ℓ` solves Einstein's equation `G + (3 / ℓ²) g = 0`**, as a statement about its metric
  (`PseudoRiemannian.SatisfiesEinstein`).
* `PseudoRiemannian.isEinsteinVacuum_deSitter_four`,
  `isEinsteinVacuum_leviCivitaConnection_deSitter_four`: the same equation for every Levi-Civita
  connection of the induced metric, and for the library's.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.29 and Definition 12.1.
-/

public section

open Bundle Filter Module CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

/-- The model of an `(k + 1)`-dimensional pseudosphere has dimension `k + 1`, the degree of
noether's densities on it. -/
scoped instance instFactFinrankEuclideanSpaceFinSucc (k : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {k : ℕ} [Fact (finrank ℝ V = k + 1 + 1)]

/-- **The first variation of the relative Einstein–Hilbert action of a pseudosphere**: on the
pseudosphere `⟪v, v⟫ = c` of a `(k + 2)`-dimensional pseudo-inner product space, of any signature
and any `c ≠ 0`, for every symmetric `C²` variation `h` vanishing off a compact set and every
family of metrics `gₛ = g + s h` with Levi-Civita connections `∇ˢ`,
`d/ds ∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g)` is
`(k (k - 1) / (2c) - Λ) ∫ tr_g h dvol_g` at `s = 0`: the relative first variation
(`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two` in
`IsLeviCivitaConnection`) with `G = -(k (k - 1) / (2c)) g` (`isEinsteinVacuum_coe_pseudosphere`).
No integrability of `(scal - 2Λ) dvol_g` is asked, so noncompact pseudospheres are covered. -/
theorem hasDerivAt_densityIntegral_sub_pseudosphere
    {cov : CovariantDerivative (𝓡 (k + 1)) (EuclideanSpace ℝ (Fin (k + 1)))
      (TangentSpace (𝓡 (k + 1)) : pseudosphere V c → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection)
    {h : Π x : pseudosphere V c,
      TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 (k + 1)) ((𝓡 (k + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)) 2 fun y ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)
        (E := fun y : pseudosphere V c ↦
          TangentSpace (𝓡 (k + 1)) y →L[ℝ] TangentSpace (𝓡 (k + 1)) y →L[ℝ] ℝ) y (h y))
    {K : Set (pseudosphere V c)} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 (k + 1)) 2 (EuclideanSpace ℝ (Fin (k + 1)))
      (TangentSpace (𝓡 (k + 1)) : pseudosphere V c → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x = (flatEquiv (TangentSpace (𝓡 (k + 1)) x) :
      TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 (k + 1)) (EuclideanSpace ℝ (Fin (k + 1)))
      (TangentSpace (𝓡 (k + 1)) : pseudosphere V c → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 (k + 1)) (fun x b ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
            Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (gs s).metric x b -
          (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1))
            (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ)
              (E := TangentSpace (𝓡 (k + 1)) y)) x b))
      ((k * (k - 1) / (2 * c) - Λ) * Manifold.densityIntegral (𝓡 (k + 1)) (fun x b ↦
        metricTrace (h x) * Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (fun y ↦
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 (k + 1)) y)) x b)) 0 := by
  have hG (x : pseudosphere V c) : metricInner (h x) (cov.einsteinTensor x +
      (Λ • PseudoInnerProductSpace.innerSL :
        TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ)) =
      (Λ - k * (k - 1) / (2 * c)) * metricTrace (h x) :=
    calc metricInner (h x) (cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.innerSL :
          TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ))
        = metricInner (h x) (cov.einsteinTensor x +
            (((((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / (2 * c)) •
              PseudoInnerProductSpace.innerSL :
            TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ)) +
          (Λ - (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / (2 * c)) *
            metricTrace (h x) := by
          rw [metricInner_add_right, metricInner_add_right, metricInner_smul_right,
            metricInner_smul_right, metricInner_innerSL]
          ring
      _ = metricInner (h x) ((1 : ℝ) • (0 : Π x : pseudosphere V c,
            TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ) x) +
          (Λ - (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / (2 * c)) *
            metricTrace (h x) := by
          rw [isEinsteinVacuum_coe_pseudosphere hcov x]
      _ = (Λ - k * (k - 1) / (2 * c)) * metricTrace (h x) := by
          rw [Pi.zero_apply, metricInner_smul_right]
          simp only [metricInner, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.toLinearMap_zero, map_zero]
          push_cast
          ring
  refine (hcov.hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two
    hh hK hhK Λ gs hgs covs hcovs).congr_deriv ?_
  calc -Manifold.densityIntegral (𝓡 (k + 1)) (fun x b ↦ metricInner (h x)
          (cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.innerSL :
            TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ)) *
        Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (fun y ↦
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 (k + 1)) y)) x b)
      = -Manifold.densityIntegral (𝓡 (k + 1)) ((Λ - k * (k - 1) / (2 * c)) • fun x b ↦
        metricTrace (h x) * Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (fun y ↦
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 (k + 1)) y)) x b) := by
        congr 2
        funext x b
        rw [hG x, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := by
        rw [Manifold.densityIntegral_const_smul (𝓡 (k + 1)) (fun x L b ↦ by
          rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]), smul_eq_mul]
        ring

end Pseudosphere

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **Four-dimensional de Sitter space of radius `ℓ` solves the vacuum Einstein equation with
`Λ = 3 / ℓ²`**: the pseudosphere of `ℓ²` in five-dimensional Minkowski space. -/
theorem isEinsteinVacuum_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) :
    cov.IsEinsteinVacuum (3 / ℓ ^ 2) := by
  convert isEinsteinVacuum_coe_pseudosphere (V := F × ℝ) (c := ℓ ^ 2) (n := 4) hcov using 1
  field_simp
  norm_num

/-- **Four-dimensional de Sitter space is a critical point of the relative Einstein–Hilbert
action with `Λ = 3 / ℓ²`**: for every symmetric `C²` variation `h` vanishing off a compact set
and every family of metrics `gₛ = g + s h` with Levi-Civita connections `∇ˢ` (they exist,
`exists_leviCivitaConnection_family_add_smul_of_two`),
`d/ds ∫ ((scal_{gₛ} - 6 / ℓ²) dvol_{gₛ} - (scal_g - 6 / ℓ²) dvol_g) = 0` at `s = 0`. The case
`k = 3`, `c = ℓ²` of `hasDerivAt_densityIntegral_sub_pseudosphere`. -/
theorem hasDerivAt_densityIntegral_sub_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection)
    {h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
      fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
          TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y))
    {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x = (flatEquiv (TangentSpace (𝓡 4) x) :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x b ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) -
              2 * (3 / ℓ ^ 2)) * Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
          (cov.scalarCurvature x - 2 * (3 / ℓ ^ 2)) * Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
            (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y)) x b))
      0 0 :=
  (hasDerivAt_densityIntegral_sub_pseudosphere (k := 3) hcov hh hK hhK (3 / ℓ ^ 2) gs hgs covs
    hcovs).congr_deriv (mul_eq_zero_of_left (by field_simp; norm_num) _)

/-- **Four-dimensional de Sitter space of radius `ℓ` solves `G + (3 / ℓ²) g = 0`**, for its
Levi-Civita connection. -/
theorem isEinsteinVacuum_leviCivitaConnection_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ] :
    (leviCivitaConnection (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2))).IsEinsteinVacuum (3 / ℓ ^ 2) :=
  isEinsteinVacuum_deSitter_four F (isLeviCivitaConnection_leviCivitaConnection _)

/-- **Four-dimensional de Sitter space of radius `ℓ` solves Einstein's equation** with
`Λ = 3 / ℓ²` and no matter, as a statement about its metric. -/
theorem satisfiesEinstein_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ] :
    SatisfiesEinstein (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) (3 / ℓ ^ 2) 1 0 :=
  isEinsteinVacuum_leviCivitaConnection_deSitter_four F


/-- **Four-dimensional de Sitter space is a critical point of the action with vacuum energy**: for
`Λ + κ ρ = 3 / ℓ²` (for instance `Λ = 0`, the curvature carried by the vacuum energy alone), the
total action `S_rel + 2κ S_vac` with `S_vac(G) = -ρ ∫ (dvol_G - dvol_g)` is stationary along every
compactly supported variation (`IsLeviCivitaConnection.action_stationary_vacuumEnergy_iff`, with
`satisfiesEinstein_deSitter_four`). -/
theorem action_stationary_vacuumEnergy_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) {Λ κ ρ : ℝ}
    (hΛ : Λ + κ * ρ = 3 / ℓ ^ 2)
    {h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
      fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
          TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y))
    (hsymm : ∀ x a b, h x a b = h x b a)
    {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x = (flatEquiv (TangentSpace (𝓡 4) x) :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x b ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
            Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
          (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
            (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y)) x b) +
        2 * κ * Manifold.densityIntegral (𝓡 4) (fun x b ↦
          -ρ * Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
            -ρ * Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
              (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y)) x b))
      0 0 :=
  (hcov.action_stationary_vacuumEnergy_iff Λ κ ρ).2
    (by rw [hΛ]; exact satisfiesEinstein_deSitter_four F) h K hh hsymm hK hhK gs covs hgs hcovs

/-- **De Sitter space with a constant scalar field solves the Einstein–scalar system**: `φ ≡ c`
at a critical point of the potential, `V'(c) = 0`, with `Λ + κ V(c) = 3 / ℓ²`; the potential
energy `V(c)` acts as a cosmological constant (`isEinsteinScalarSolution_const`). -/
theorem isEinsteinScalarSolution_const_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ] {Λ κ c : ℝ} {V : ℝ → ℝ} (hc : deriv V c = 0)
    (hΛ : Λ + κ * V c = 3 / ℓ ^ 2) :
    IsEinsteinScalarSolution (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) Λ κ (fun _ ↦ c) V :=
  isEinsteinScalarSolution_const (by rw [hΛ]; exact satisfiesEinstein_deSitter_four F) hc

/-- **De Sitter space with a constant scalar field is a critical point of the Einstein–scalar
action**: for `φ ≡ c` and any potential with `Λ + κ V(c) = 3 / ℓ²`, the total action
`S_rel + 2κ S_φ` is stationary along every compactly supported variation of the metric
(`IsLeviCivitaConnection.action_stationary_scalarField_iff` with
`isEinsteinScalarSolution_const_deSitter_four`; criticality of `c` is not needed for the metric
variation). -/
theorem action_stationary_scalarField_const_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) {Λ κ c : ℝ}
    {V : ℝ → ℝ} (hΛ : Λ + κ * V c = 3 / ℓ ^ 2)
    {h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
      fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
          TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y))
    (hsymm : ∀ x a b, h x a b = h x b a)
    {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x = (flatEquiv (TangentSpace (𝓡 4) x) :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x b ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
            Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
          (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
            (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y)) x b) +
        2 * κ * -Manifold.densityIntegral (𝓡 4) (fun x b ↦
          (2⁻¹ * mvfderiv (𝓡 4) (fun _ ↦ c) x (((gs s).metric x).inverse
              (mvfderiv (𝓡 4) (fun _ ↦ c) x)) + V c) *
              Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
            (2⁻¹ * inner ℝ (gradient (𝓡 4) (fun _ ↦ c) x) (gradient (𝓡 4) (fun _ ↦ c) x) + V c) *
              Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
                (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y))
                  x b))
      0 0 :=
  (hcov.action_stationary_scalarField_iff Λ κ contMDiff_const continuous_const).2
    ((satisfiesEinstein_scalarFieldStress_const_iff c V).2
      (by rw [hΛ]; exact satisfiesEinstein_deSitter_four F)) h K hh hsymm hK hhK gs covs hgs hcovs

/-- **Four-dimensional de Sitter space is not empty**: it contains `(ℓ u / ‖u‖, 0)` for every
`u ≠ 0` in the four-dimensional space `F`. -/
theorem nonempty_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] (ℓ : ℝ) :
    Nonempty (pseudosphere (F × ℝ) (ℓ ^ 2)) := by
  have : FiniteDimensional ℝ (F × ℝ) := .of_fact_finrank_eq_succ 4
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (LinearMap.fst ℝ F ℝ) Prod.fst_surjective
  have hF := (Module.finrank_prod (R := ℝ) (M := F) (M' := ℝ)).symm.trans
    (Fact.out : finrank ℝ (F × ℝ) = 4 + 1)
  rw [Module.finrank_self] at hF
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ (Nat.add_right_cancel hF)
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  refine ⟨⟨((ℓ / ‖u‖) • u, 0), ?_⟩⟩
  rw [mem_pseudosphere, prodDiff_inner]
  dsimp only
  rw [_root_.real_inner_smul_left, _root_.real_inner_smul_right, real_inner_self_eq_norm_sq,
    _root_.inner_zero_left, sub_zero]
  field_simp [norm_ne_zero_iff.2 hu]

/-- **The vacuum-energy readout of de Sitter space is an iff**: four-dimensional de Sitter space
of radius `ℓ` is a critical point of `S_rel + 2κ S_vac`, `S_vac(G) = -ρ ∫ (dvol_G - dvol_g)`,
under every compactly supported variation exactly when `Λ + κ ρ = 3 / ℓ²`
(`IsLeviCivitaConnection.action_stationary_vacuumEnergy_iff_eq` with
`satisfiesEinstein_deSitter_four`; sufficiency is `action_stationary_vacuumEnergy_deSitter_four`).
-/
theorem action_stationary_vacuumEnergy_deSitter_four_iff [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsLeviCivitaConnection) (Λ κ ρ : ℝ) :
    (∀ (h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
        TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ)
      (K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))),
      ContMDiff (𝓡 4) ((𝓡 4).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
        (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
          (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
            TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y)) →
      (∀ x a b, h x a b = h x b a) → IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
          (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
          (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).metric x = (flatEquiv (TangentSpace (𝓡 4) x) :
          TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x b ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
                Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
              (cov.scalarCurvature x - 2 * Λ) * Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
                (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ)
                  (E := TangentSpace (𝓡 4) y)) x b) +
            2 * κ * Manifold.densityIntegral (𝓡 4) (fun x b ↦
              -ρ * Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).metric x b -
                -ρ * Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
                  (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ)
                    (E := TangentSpace (𝓡 4) y)) x b))
          0 0) ↔
      Λ + κ * ρ = 3 / ℓ ^ 2 := by
  obtain ⟨x⟩ := nonempty_deSitter_four F ℓ
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  exact hcov.action_stationary_vacuumEnergy_iff_eq (satisfiesEinstein_deSitter_four F) (x := x)
    (v := v) hv Λ κ ρ

end PseudoRiemannian
