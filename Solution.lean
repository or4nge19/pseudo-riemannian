/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.StokesHausdorff
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ActionPrinciple
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose

/-!
# Solution file for the pseudo-Riemannian library

`Challenge.lean` states the capstone theorems over verbatim copies of the library's definitions.
This file imports the library and proves the same statements using the following results.

* `levi_civita` combines
  `CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection`,
  `CovariantDerivative.IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative` and
  `CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness`.
* `einstein_conservation` applies
  `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_eq_zero_iff` to
  `CovariantDerivative.divergenceBilin_einsteinTensor` and
  `PseudoRiemannian.SatisfiesEinstein.divergenceBilin_eq_zero`.
* The connection-independence lemma `einstein_equation` uses
  `CovariantDerivative.IsPseudoLeviCivitaConnection.einsteinTensor_eq`.
* `einstein_hilbert` uses `CovariantDerivative.IsPseudoLeviCivitaConnection.action_stationary_iff`
  and reads the field equation on the given connection via `einstein_equation`.
* `stokes` combines `DifferentialForm.densityIntegrable_ite_twistedExtDeriv`,
  `Manifold.densityIntegral_ite_mem_eq_of_interior_subset`,
  `DifferentialForm.densityIntegrable_pullback_of_regularBoundary` and
  `DifferentialForm.densityIntegral_ofTwisted_twistedExtDeriv_eq_densityIntegral_pullback`.
* `orientable_iff_volume_form` is `VectorBundleOrientation.nonempty_iff_exists_smooth_ne_zero`.
* `index_locally_constant` is `Bundle.isLocallyConstant_index_of_continuous`.
* `penrose` uses `PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier`
  for both formulations. The time-function hypothesis is converted to a noncompact Cauchy
  hypersurface by `Manifold.ConeStructure.IsTimeFunction`'s properness criterion.
-/

-- BEGIN STATEMENTS
public section Statements

open Bundle CovariantDerivative Filter Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

/-- **The fundamental theorem of pseudo-Riemannian geometry** (O'Neill, Theorem 3.11). Let `M` be a
`C^{n+2}` manifold with corners, modelled on a finite-dimensional real space, with a `C^{n+1}`
pseudo-Riemannian metric of any signature, `n ∈ ℕ∞ω`. The connection
`pseudoLeviCivitaConnection I M` given by the Koszul formula is torsion-free and metric-compatible;
every torsion-free metric-compatible connection `∇` is `C^n`, and `∇_X Y` is its value at every
point where `Y` is differentiable (a Mathlib connection is unconstrained on fields that are not).
The `C²` manifold and the `C¹` metric are implied by the `C^{n+2}` manifold and the `C^{n+1}`
metric; the definitions need them to be stated. O'Neill takes a smooth metric of constant index on
a manifold without boundary, where connections are smooth by definition. -/
theorem levi_civita {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {n : ℕ∞ω} [IsManifold I (n + 2) M]
    [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)] :
    (pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection ∧
      ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
        cov.IsPseudoLeviCivitaConnection →
          ContMDiffCovariantDerivative cov n ∧
          ∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
            cov Y x = pseudoLeviCivitaConnection I M Y x :=
  -- PROOF
  ⟨isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I, fun _ hcov ↦
    ⟨hcov.contMDiffCovariantDerivative, fun _ _ hY ↦ ContinuousLinearMap.ext
      (hcov.uniqueness I (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hY)⟩⟩
  -- END PROOF

/-- **Einstein's equation is an equation on the metric** (O'Neill, 12.1 and 12.3).
`PseudoRiemannian.SatisfiesEinstein I M Λ κ T` is Einstein's equation `G + Λ g = κ T`, with
cosmological constant `Λ`, coupling `κ` and stress-energy `T` any field of bilinear forms, read on
the library's Levi-Civita connection `pseudoLeviCivitaConnection I M`. It is the same equation for
the Einstein tensor `G = Ric - (scal / 2) g` of every `C¹` torsion-free metric-compatible connection
`∇`. The metric is `C¹`, of any signature and dimension, on a Hausdorff `C²` manifold with corners
with a `C²` tangent bundle, and its Levi-Civita connection is `C¹`, the regularity at which its
curvature is defined; `levi_civita` provides this connection for a `C²` metric on a `C³` manifold.
The regularity of `∇` follows from that of the metric's connection, since the two agree on
differentiable fields; it is a hypothesis because `G_∇` is defined with it.
O'Neill states `G = 8πT` on a spacetime, a smooth time-oriented four-dimensional Lorentz
manifold. -/
theorem einstein_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ T ↔
      ∀ x : M, cov.einsteinTensor x +
        (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x := by
  -- PROOF
  rw [hcov.einsteinTensor_eq]
  rfl
  -- END PROOF

open PseudoInnerProductSpace in
/-- **Twice-contracted Bianchi identity and conservation of stress-energy.**
Write `J = (B(V, ·))♯`. For a differentiable bilinear field `B`, vanishing divergence
is equivalent to `div J = tr_g B(∇V, ·)` for every field `V` differentiable at the point.
This holds for the Einstein tensor of every `C²` Levi-Civita connection and for the
stress-energy of every solution with nonzero coupling. Differentiability of both tensors
is a conclusion. Each `C¹` witness supplies the regularity used to define curvature. -/
theorem einstein_conservation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] :
    let conserved (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
      ∀ x : M, MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (B y)) x ∧
        ∀ V : Π y : M, TangentSpace I y, MDiffAt (T% V) x →
          cov.divergence (fun y ↦ sharpL (TangentSpace I y) (B y (V y))) x =
            LinearMap.trace ℝ (TangentSpace I x)
              ((sharpL (TangentSpace I x)).comp ((B x).comp (cov V x))).toLinearMap
    (∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      ∀ [ContMDiffCovariantDerivative cov 2], cov.IsPseudoLeviCivitaConnection →
        ∃ _h₁ : ContMDiffCovariantDerivative cov 1, conserved cov cov.einsteinTensor) ∧
    (∀ [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2],
      ∃ _h₁ : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1,
        ∀ (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
          PseudoRiemannian.SatisfiesEinstein I M Λ κ T → κ ≠ 0 →
            conserved (pseudoLeviCivitaConnection I M) T) := by
  -- PROOF
  intro conserved
  constructor
  · intro cov _ hcov
    refine ⟨inferInstance, fun x ↦ ?_⟩
    have hg := mdifferentiableAt_einsteinTensor (cov := cov) x
    exact ⟨hg, (hcov.isPseudoMetricCompatible.divergenceBilin_eq_zero_iff hg).mp
      (divergenceBilin_einsteinTensor hcov.isPseudoMetricCompatible hcov.torsion x)⟩
  · intro _
    refine ⟨inferInstance, fun Λ κ T he hκ x ↦ ?_⟩
    have hg := mdifferentiableAt_einsteinTensor (cov := pseudoLeviCivitaConnection I M) x
    have hΛ := (mdifferentiableAt_const (I := I) (c := Λ)).smul_section
      (mdifferentiableAt_pseudoInnerSL (I := I) x)
    have hT := (mdifferentiableAt_const (I := I) (c := κ⁻¹)).smul_section
      (mdifferentiableAt_add_section hg hΛ)
    have hEq : (fun _ : M ↦ κ⁻¹) •
        ((pseudoLeviCivitaConnection I M).einsteinTensor + (fun _ : M ↦ Λ) •
          fun y ↦ (pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) = T := by
      funext y
      rw [Pi.smul_apply', Pi.add_apply, Pi.smul_apply', he y, smul_smul,
        inv_mul_cancel₀ hκ, one_smul]
    rw [hEq] at hT
    exact ⟨hT, ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).divergenceBilin_eq_zero_iff
      hT).mp (he.divergenceBilin_eq_zero hκ x)⟩
  -- END PROOF

section EinsteinHilbert

open PseudoInnerProductSpace

-- Use the vector space instance for the basis in both import environments.
attribute [local instance high] Module.Free.of_divisionRing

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

/-- The underlying field of bilinear forms of the metric being varied. -/
local notation "g₀" => fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)

/-- **The Einstein–Hilbert action principle with matter.** Let `g` be a `C²` metric of any
signature on a Hausdorff, boundaryless `C³` manifold of positive finite dimension. Suppose the
first variation of `Smatter` in each compactly supported symmetric `C²` direction `h` is
`½ ∫ ⟨h, T⟩_g dvol_g`, where `T` is continuous and symmetric. Write `gₛ = g + s h` near zero.
Then the derivative at zero of
`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ Smatter(gₛ)`
vanishes for all such variations if and only if `G + Λ g = κ T` pointwise. Here `G` is computed
with the given Levi-Civita connection, as in `einstein_equation`. Subtraction takes place inside
the integral. Neither an orientation nor integrability of `scal_g` is assumed, and `κ` may be
zero. -/
theorem einstein_hilbert (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ : ℝ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ) :
    let dvol (g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M) :=
      let b : Basis (Fin (k + 1)) ℝ (TangentSpace I x) :=
        finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
      Module.Density.ofBasis (χ := MulChar.abs ℝ) b √|(Matrix.of fun i j ↦ g x (b i) (b j)).det|
    (∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
              TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x ↦
            LinearMap.trace ℝ (TangentSpace I x)
              (((sharpL (TangentSpace I x)).comp (h x)).comp
                ((sharpL (TangentSpace I x)).comp (T x))).toLinearMap • dvol g₀ x)) 0) →
    ((∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                dvol (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol g₀ x) +
            2 * κ * Smatter (gs s).pseudoInner) 0 0) ↔
      ∀ x : M, cov.einsteinTensor x +
        (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x) := by
  -- PROOF
  intro dvol hT
  have hvol : dvol = Manifold.volumeDensity (M := M) (n := k + 1) I := by
    funext g x
    let b : Basis (Fin (k + 1)) ℝ (TangentSpace I x) :=
      finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
    have : Nonempty (Basis (Fin (k + 1)) ℝ (TangentSpace I x)) := ⟨b⟩
    apply Module.Density.ext_basis b
    exact (Module.Density.ofBasis_apply_self (χ := MulChar.abs ℝ) b _).trans
      (Manifold.volumeDensity_apply I g x b).symm
  rw [hvol] at hT ⊢
  refine (hcov.action_stationary_iff (k := k) Λ κ hTc hTs Smatter ?_).trans
    (einstein_equation hcov Λ κ T)
  intro h hh hs K hK hsupp
  have hpair (x : M) := metricInner_eq_trace_sharpL (h x) (k := T x) ⟨hTs x⟩
  simp only [hpair]
  exact hT h hh hs K hK hsupp
  -- END PROOF

end EinsteinHilbert

open Classical in
/-- **Stokes's formula** (Bourbaki, *Variétés* 11.3.4), for twisted forms, so that no orientation
is assumed. `M` is a `C²` manifold with corners of dimension `k + 1`; `A ⊆ M` is locally polyhedral
at the points of `A ∩ K` off a set `Z` whose chart images are `H^k`-null, `K` is closed and `A ∩ K`
is compact; `η` is a twisted `k`-form (odd in the orientation) with values in a real normed space
`W`, vanishing off `K` and `C¹` at the points of `A ∩ K`; an open `U ⊇ A ∩ K` is Hausdorff. The
boundary is read along a map `f : M₀ → M` from a `k`-manifold, `C¹` at the points of `f ⁻¹' K` and
injective on it, which lands in the regular boundary `∂A` there and covers `∂A ∩ K` up to an
`H^k`-null set. For `y ∈ f ⁻¹' K` outside a chart-null subset of `M₀`, `ĩ y` sends each orientation
of `T_y M₀` to the orientation of `T_{f y} M` obtained by putting an outward vector first. Write
`ρ B` for the intrinsic density of `dη` restricted to `B` and `τ` for that of the boundary
pullback. Then
1. `dη` is integrable over every `B` between the interior of `A` and `A`, with the same integral;
2. when `A` is polyhedral at every point of `A ∩ K`, the boundary side is integrable;
3. when the boundary side is integrable, `∫_A dη = ∫_{M₀} f^* η`.
Integrals are Bochner integrals, so both sides are `0` when `W` is not complete. Bourbaki asks `M`
Hausdorff and without boundary, `A` locally polyhedral at every point and `η` of class `C¹` on all
of `M`. On an open set oriented by `o`, an ordinary form `σ` is the twisted form `η x o' = ± σ x`
according as `o' = o x`, which gives `∫_A dσ = ∫_{∂A} σ` (11.2.3 (ii)). -/
theorem stokes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
    {A K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) :
    let ρ : Set M → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1)) :=
      fun B x ↦ if x ∈ B then
        Module.Density.ofTwisted (V := TangentSpace I x) (W := W)
          (fun ξ ↦ (DifferentialForm.twistedExtDeriv I η x ξ).toAlternatingMap) else 0
    let τ : Π y : M₀, Module.AbsDensity ℝ (TangentSpace I₀ y) W (Fin k) :=
      fun y ↦ Module.Density.ofTwisted (V := TangentSpace I₀ y) (W := W) fun ξ ↦
        (DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y ξ)) y).toAlternatingMap
    (∀ B : Set M, interior A ⊆ B → B ⊆ A →
      Manifold.DensityIntegrable I (ρ B) ∧
        Manifold.densityIntegral I (ρ B) = Manifold.densityIntegral I (ρ A)) ∧
    ((∀ x ∈ A ∩ K, Manifold.IsLocallyPolyhedralAt I 1 A x) →
      Manifold.DensityIntegrable I₀ τ) ∧
    (Manifold.DensityIntegrable I₀ τ →
      Manifold.densityIntegral I (ρ A) = Manifold.densityIntegral I₀ τ) := by
  -- PROOF
  intro ρ τ
  have hZ' : ∀ x₀ : M, Measure.addHaar (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0 :=
    fun x₀ ↦ Measure.addHaar_eq_zero_of_hausdorffMeasure_eq_zero _
      (by rw [(Fact.out : finrank ℝ E = k + 1)]; push_cast; linarith) (hZ x₀)
  let o : M → Orientation ℝ E (Fin (k + 1)) := fun _ ↦
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation
  let δ := DifferentialForm.orientedDensity I o fun x ↦
    DifferentialForm.twistedExtDeriv I η x (o x)
  have he := DifferentialForm.ofTwisted_eq_orientedDensity I
    (DifferentialForm.twistedExtDeriv_neg I hodd) o
  have hite (S : Set M) : ρ S = fun x ↦ if x ∈ S then δ x else 0 := by
    funext x
    exact congrArg (fun d ↦ if x ∈ S then d else 0) (congrFun he x)
  refine ⟨fun B hB hBA ↦ ?_, fun hA' ↦ ?_,
    DifferentialForm.densityIntegral_ofTwisted_twistedExtDeriv_eq_densityIntegral_pullback
      I hK hodd hηK hA hc hZ hη hU hUD hf hfi hfr hcov hout⟩
  · rw [hite, hite]
    constructor
    · convert DifferentialForm.densityIntegrable_ite_twistedExtDeriv I hK hodd hηK hA
        hc hZ' hη hB hBA o using 1
      funext x
      by_cases hx : x ∈ B <;> ext b <;> simp [δ, DifferentialForm.orientedDensity_apply, hx]
    · have hδ : ∀ x ∉ K, δ x = 0 := by
        intro x hx
        have htw : DifferentialForm.twistedExtDeriv I η x (o x) = 0 :=
          DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
            (fun y hy ↦ congrFun (hηK y hy) _) hx
        exact Module.Density.ext fun b ↦ by
          simp [δ, DifferentialForm.orientedDensity_apply, htw]
      exact Manifold.densityIntegral_ite_mem_eq_of_interior_subset I hδ hA hZ' hB hBA
  · let o₀ : M₀ → Orientation ℝ E₀ (Fin k) := fun _ ↦
      (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).orientation
    have hi := DifferentialForm.densityIntegrable_pullback_of_regularBoundary I hodd hηK hA' hc
      hη hU hUD hf hfi hfr hout o₀
    obtain ⟨N, hN, hdir⟩ := hout
    exact hi.congr I₀ hN fun y hy ↦
      (DifferentialForm.ofTwisted_pullback_eq_of_outward I (f := f) (y := y) (hodd _) (hηK _)
        (hfr y) (fun h ↦ hdir y h hy) (o₀ y)).symm
  -- END PROOF

/-- **Orientable iff a volume form exists** (Bourbaki, *Variétés* 10.2.4): a Hausdorff,
`σ`-compact `C^∞` manifold with corners of dimension `n` has an orientation, a pointwise orientation
of its tangent spaces continuous against every chart, exactly when it carries a nowhere-vanishing
`C^∞` `n`-form. -/
theorem orientable_iff_volume_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)] :
    Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) ↔
      ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x, μ x ≠ 0 :=
  -- PROOF
  VectorBundleOrientation.nonempty_iff_exists_smooth_ne_zero I
  -- END PROOF

/-- **The index of a pseudo-Riemannian metric is locally constant** (Sylvester's law of inertia
in families): on a vector bundle `E` over any topological space, a fibrewise nondegenerate
symmetric form that is a continuous section of the bundle of bilinear forms has a locally constant
index, the largest dimension of a negative definite subspace of the fibre. Nothing is assumed of
the base, and the metric is only continuous. On a manifold this applies to the tangent bundle of a
metric of any regularity. In infinite dimension the index is `0` by definition, and the statement
is empty there. O'Neill assumes a constant index in the definition of a metric tensor
(Definition 3.1) and observes, for a smooth metric, that a connected manifold makes the assumption
superfluous (Exercise 3.10 (b)). -/
theorem index_locally_constant {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ)
    (hg : Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x (g x))
    (hgE : ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w) :
    IsLocallyConstant fun x ↦ PseudoInnerProductSpace.index (E x) :=
  -- PROOF
  Bundle.isLocallyConstant_index_of_continuous g hg hgE
  -- END PROOF

open PseudoRiemannian Manifold PseudoInnerProductSpace in
/-- **Penrose's singularity theorem.** On a connected boundaryless Hausdorff `C³` spacetime
with a time-oriented `C²` Lorentzian metric, let a closed future trapped surface satisfy
null convergence on the boundary of its causal future. A noncompact Cauchy hypersurface or
a time function with Cauchy levels that is nonproper onto its image forces future null
incompleteness. A future null normal with expansion minus the surface dimension generates
that boundary throughout its maximal forward interval `[0,b)`, where `0 < b ≤ 1`. Its tangent
lift escapes every compact set. As affine time approaches `b`, the geodesic itself leaves
the causal past of every compact set. -/
theorem penrose {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [T2Space M] [PreconnectedSpace M] [IsManifold I 3 M] [IsManifold J 2 N]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] [BoundarylessManifold I M]
    (o : TimeOrientation I M) {ι : N → M}
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci y))
    (hglobal : (∃ S, o.coneStructure.IsCauchyHypersurface S ∧ ¬ IsCompact S) ∨
      ∃ T, o.coneStructure.IsTimeFunction T ∧ o.coneStructure.HasCauchyLevels T ∧
        ¬ o.coneStructure.IsProperTimeFunction T) :
    let D := pseudoLeviCivitaConnection I M
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric (by decide)).toPseudoInnerProductSpace
    ¬ o.IsFutureNullComplete ∧
      ∃ x k, o.IsFutureNullNormal J ι x k ∧
        (hi.isIsometricImmersion (by decide)).nullExpansion D x k = -(finrank ℝ F : ℝ) ∧
        (⟨ι x, k⟩ : TangentBundle I M) ∉ D.expDomain ∧
        ∃ b ∈ Ioc (0 : ℝ) 1, D.geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
          MapsTo (D.maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
            (frontier (o.coneStructure.causalFuture (range ι))) ∧
          Tendsto (velocity I (D.maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
            (cocompact (TangentBundle I M)) ∧
          ∀ K : Set M, IsCompact K →
            ∀ᶠ t in 𝓝[<] b, D.maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  -- PROOF
  let D := pseudoLeviCivitaConnection I M
  have : SigmaCompactSpace M := D.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc := o.isContinuous_coneStructure.toIsProper
  obtain ⟨S, hS, hnc⟩ := hglobal.elim id fun ⟨_, ht, hl, hn⟩ ↦
    (ht.not_isProperTimeFunction_iff_exists_noncompact_cauchy hc.isClosedConeBundle
      (fun y ↦ ⟨closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoPast y⟩,
        closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoFuture y⟩⟩)
      o.isCausallyPlain_coneStructure hl).mp hn
  obtain ⟨x, k, hk, hθ, b, hb, he, hfront, hlim, hpast⟩ :=
    o.exists_futureNullNormal_generating_frontier hS hnc hP hRic
  have hd : (⟨ι x, k⟩ : TangentBundle I M) ∉ D.expDomain := by
    intro hm
    have h1 : (1 : ℝ) ∈ D.geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 := ⟨hm, zero_le_one⟩
    rw [he] at h1
    exact hb.2.not_gt h1.2
  refine ⟨fun h ↦ hd ?_, x, k, hk, hθ, hd, b, hb, he, hfront, hlim, hpast⟩
  exact h ⟨ι x, k⟩ hk.mem_cone ⟨hk.pseudoInner_self, hk.ne_zero⟩ zero_le_one
  -- END PROOF

end Statements
-- END STATEMENTS
