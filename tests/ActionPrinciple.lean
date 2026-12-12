/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ActionPrinciple

/-! # The hypotheses of the action principle are forced

`CovariantDerivative.IsPseudoLeviCivitaConnection.action_stationary_iff` and its textbook
normalization `action_stationary_iff_of_ne_zero` (`PseudoRiemannian/ActionPrinciple.lean`), each
with one hypothesis deleted, are false:

* `textbook_kappa_forced`: without `κ ≠ 0` the textbook action `(2κ)⁻¹ S_rel + S_m` is `S_m` at
  `κ = 0`; with `S_m = 0` and `T = 0` it is stationary for both `Λ = 0` and `Λ = 1`, which no
  metric on a nonempty manifold of positive dimension solves together
  (`CovariantDerivative.SatisfiesEinstein.cosmologicalConstant_eq`).
* `hTs_forced`: without the symmetry of `T`, a continuous antisymmetric `T` pairs to zero with
  every symmetric variation (`metricInner_eq_zero_of_symm_of_antisymm`), so `S_m = 0` has stress
  tensor `T`, and on a vacuum solution the principle would force `T = 0`.
  `hTs_forced_flat` closes it on the Euclidean plane with `T = dx⁰ ∧ dx¹`.
* `hTc_forced_flat`: without the continuity of `T`, the symmetric field `dx⁰ ⊗ dx⁰` at the origin
  and `0` elsewhere pairs to an integral zero with every variation (a point is null in the chart),
  so `S_m = 0` has stress tensor `T`, and the flat plane would solve `G = T`.
-/

public section

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

namespace ActionPrincipleTest

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The left-hand side of `action_stationary_iff_of_ne_zero` (textbook normalization). -/
def LHSText (Λ κ : ℝ) (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ) :
    Prop :=
  ∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
        HasDerivAt (fun s ↦ (2 * κ)⁻¹ * Manifold.densityIntegral I (fun x b ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x b -
              (cov.scalarCurvature x - 2 * Λ) * dvol x b) +
            Smatter (gs s).pseudoInner) 0 0

/-- The left-hand side of `action_stationary_iff`. -/
def LHS (Λ κ : ℝ) (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ) :
    Prop :=
  ∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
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
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x b ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x b -
              (cov.scalarCurvature x - 2 * Λ) * dvol x b) +
            2 * κ * Smatter (gs s).pseudoInner) 0 0

/-- The matter hypothesis `hT`: `T` is the stress tensor of `S_m`. -/
def MatterHyp (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ) : Prop :=
  ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
              TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (T x) * dvol x b)) 0

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] in
/-- The zero matter action has stress tensor `T` whenever `T` pairs to zero with every symmetric
field. -/
theorem matterHyp_zero {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      (∀ x a b, h x a b = h x b a) → Manifold.densityIntegral I (fun x b ↦
        metricInner (h x) (T x) * dvol x b) = 0) :
    MatterHyp (k := k) T fun _ ↦ 0 := by
  intro h _ hsymm K _ _
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv ?_
  rw [hT h hsymm, mul_zero]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] in
/-- The zero matter action has stress tensor `0`. -/
theorem matterHyp_zero_zero :
    MatterHyp (k := k) (0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      fun _ ↦ 0 :=
  matterHyp_zero fun h _ ↦ by
    rw [← Manifold.densityIntegral_zero I (M := M) (n := k + 1) (W := ℝ)]
    congr 1
    funext x b
    simp

/-- The library theorem matches `LHS` (a check of the restatement). -/
theorem lhs_iff (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ : ℝ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a) (Smatter) (hT : MatterHyp (k := k) T Smatter) :
    LHS (k := k) (cov := cov) Λ κ Smatter ↔ PseudoRiemannian.SatisfiesEinstein I M Λ κ T :=
  hcov.action_stationary_iff Λ κ hTc hTs Smatter hT

omit [I.Boundaryless] in
/-- **The textbook `κ ≠ 0` is forced.** If `action_stationary_iff_of_ne_zero` held without `hκ` on
a nonempty manifold, then at `κ = 0`, `T = 0`, `S_m = 0` both `Λ = 0` and `Λ = 1` would be vacuum
solutions. -/
theorem textbook_kappa_forced [Nonempty M]
    (Hdel : ∀ (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T) → (∀ x a b, T x a b = T x b a) →
      ∀ Smatter, MatterHyp (k := k) T Smatter →
        (LHSText (k := k) (cov := cov) Λ κ Smatter ↔
          PseudoRiemannian.SatisfiesEinstein I M Λ κ T)) :
    False := by
  have hz : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (TB% (0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
    contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
  have hL (Λ : ℝ) : LHSText (k := k) (cov := cov) Λ 0 (fun _ ↦ 0) := by
    intro h K _ _ _ _ gs covs _ _ _
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = k + 1)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact zero_ne_one (SatisfiesEinstein.cosmologicalConstant_eq (x := x₀) (v := v)
    ((Hdel 0 0 0 hz (fun _ _ _ ↦ rfl) _ matterHyp_zero_zero).1 (hL 0))
    ((Hdel 1 0 0 hz (fun _ _ _ ↦ rfl) _ matterHyp_zero_zero).1 (hL 1)) hv)

/-- On a vacuum solution, a field `T` that is the stress tensor of the zero matter action and
solves the deleted action principle vanishes: the action is stationary (`lhs_iff` at `T = 0`), so
`G + Λ₀ g = T` and `G + Λ₀ g = 0`. -/
theorem eq_zero_of_lhs_imp (hcov : cov.IsPseudoLeviCivitaConnection) {Λ₀ : ℝ}
    (hvac : PseudoRiemannian.SatisfiesEinstein I M Λ₀ 1 0)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (H : LHS (k := k) (cov := cov) Λ₀ 1 (fun _ ↦ 0) → PseudoRiemannian.SatisfiesEinstein I M Λ₀ 1 T)
    (x₀ : M) : T x₀ = 0 := by
  have hz : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (TB% (0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
    contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
  have hE := hcov.satisfiesEinstein_iff.2
    (H ((lhs_iff hcov Λ₀ 1 hz (fun _ _ _ ↦ rfl) _ matterHyp_zero_zero).2 hvac)) x₀
  have hV := hcov.satisfiesEinstein_iff.2 hvac x₀
  ext a b
  have e1 := congrArg (fun L : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ ↦ L a b) hE
  have e2 := congrArg (fun L : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ ↦ L a b) hV
  simp only [add_apply, smul_apply, smul_eq_mul, one_mul] at e1 e2
  rw [zero_apply, zero_apply]
  simp only [Pi.zero_apply, zero_apply] at e2
  linarith

/-- **`hTs` is forced.** On a vacuum solution `G + Λ₀ g = 0` carrying a continuous antisymmetric
field `T` with `T x₀ ≠ 0`, the matter action `S_m = 0` has stress tensor `T` in the sense of `hT`
(`⟨h, T⟩ = 0` for symmetric `h`), so `action_stationary_iff` without `hTs` would give
`G + Λ₀ g = T`, whence `T = 0`. -/
theorem hTs_forced (hcov : cov.IsPseudoLeviCivitaConnection) {Λ₀ : ℝ}
    (hvac : PseudoRiemannian.SatisfiesEinstein I M Λ₀ 1 0)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTa : ∀ x a b, T x a b = -T x b a) {x₀ : M} (hT0 : T x₀ ≠ 0)
    (Hdel : ∀ (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T) →
      ∀ Smatter, MatterHyp (k := k) T Smatter →
        (LHS (k := k) (cov := cov) Λ κ Smatter ↔ PseudoRiemannian.SatisfiesEinstein I M Λ κ T)) :
    False :=
  hT0 (eq_zero_of_lhs_imp hcov hvac (Hdel Λ₀ 1 T hTc _ (matterHyp_zero fun h hsymm ↦ by
    rw [← Manifold.densityIntegral_zero I (M := M) (n := k + 1) (W := ℝ)]
    congr 1
    funext x b
    rw [metricInner_eq_zero_of_symm_of_antisymm (hsymm x) (hTa x), zero_mul]
    rfl)).1 x₀)

end ActionPrincipleTest

namespace ActionPrincipleTest.Flat

open PseudoRiemannian ActionPrincipleTest MeasureTheory

/-- The Euclidean plane. -/
abbrev V2 := EuclideanSpace ℝ (Fin 2)

attribute [local instance] tangentPseudoInnerProductSpace

instance : Fact (finrank ℝ V2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The coordinate functions. -/
noncomputable abbrev ℓ (i : Fin 2) : V2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- `dx⁰ ∧ dx¹`, built from differentials, as a field of forms on the flat plane. -/
noncomputable def wedge01 (x : V2) :
    TangentSpace 𝓘(ℝ, V2) x →L[ℝ] TangentSpace 𝓘(ℝ, V2) x →L[ℝ] ℝ :=
  (mvfderiv 𝓘(ℝ, V2) (ℓ 0) x).smulRight (mvfderiv 𝓘(ℝ, V2) (ℓ 1) x) -
    (mvfderiv 𝓘(ℝ, V2) (ℓ 1) x).smulRight (mvfderiv 𝓘(ℝ, V2) (ℓ 0) x)

theorem mvfderiv_ℓ (i : Fin 2) (x : V2) : mvfderiv 𝓘(ℝ, V2) (ℓ i) x = ℓ i := by
  rw [mvfderiv_eq_fderiv, (ℓ i).fderiv]
  rfl

/-- **Closed falsifier of `hTs`**: on the flat Euclidean plane (a vacuum solution, `Λ = 0`) with
the continuous antisymmetric field `dx⁰ ∧ dx¹`, `action_stationary_iff` without `hTs` is false. -/
theorem hTs_forced_flat :
    ¬ (∀ (Λ κ : ℝ) (T : Π x : V2,
        TangentSpace 𝓘(ℝ, V2) x →L[ℝ] TangentSpace 𝓘(ℝ, V2) x →L[ℝ] ℝ),
      ContMDiff 𝓘(ℝ, V2) (𝓘(ℝ, V2).prod 𝓘(ℝ, V2 →L[ℝ] V2 →L[ℝ] ℝ)) 0
        (fun y ↦ TotalSpace.mk' (V2 →L[ℝ] V2 →L[ℝ] ℝ)
          (E := fun y : V2 ↦ TangentSpace 𝓘(ℝ, V2) y →L[ℝ] TangentSpace 𝓘(ℝ, V2) y →L[ℝ] ℝ)
          y (T y)) →
      ∀ Smatter, MatterHyp (I := 𝓘(ℝ, V2)) (k := 1) T Smatter →
        (LHS (k := 1) (cov := trivialTangent ℝ V2) Λ κ Smatter ↔
          PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V2) V2 Λ κ T)) := by
  intro Hdel
  have hd (i : Fin 2) : ContMDiff 𝓘(ℝ, V2) (𝓘(ℝ, V2).prod 𝓘(ℝ, V2 →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (V2 →L[ℝ] ℝ) (E := fun y : V2 ↦ TangentSpace 𝓘(ℝ, V2) y →L[ℝ] ℝ)
        y (mvfderiv 𝓘(ℝ, V2) (ℓ i) y)) :=
    fun x ↦ contMDiffAt_trivial (n := 0) ((ℓ i).contDiff.contMDiff (n := 1) x)
  have hTc : ContMDiff 𝓘(ℝ, V2) (𝓘(ℝ, V2).prod 𝓘(ℝ, V2 →L[ℝ] V2 →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (V2 →L[ℝ] V2 →L[ℝ] ℝ)
        (E := fun y : V2 ↦ TangentSpace 𝓘(ℝ, V2) y →L[ℝ] TangentSpace 𝓘(ℝ, V2) y →L[ℝ] ℝ)
        y (wedge01 y)) :=
    ContMDiff.sub_section (fun x ↦ (hd 0 x).smulRight_bundle (hd 1 x))
      (fun x ↦ (hd 1 x).smulRight_bundle (hd 0 x))
  have hw : wedge01 0 = ((ℓ 0).smulRight (ℓ 1) - (ℓ 1).smulRight (ℓ 0) :
      V2 →L[ℝ] V2 →L[ℝ] ℝ) := by
    simp only [wedge01, mvfderiv_ℓ]
    rfl
  have h1 : ((ℓ 0).smulRight (ℓ 1) - (ℓ 1).smulRight (ℓ 0) : V2 →L[ℝ] V2 →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 := by
    simp [ℓ]
  refine hTs_forced isPseudoLeviCivitaConnection_trivialTangent
    (satisfiesEinstein_vectorSpace V2) hTc
    (fun x a b ↦ by simp only [wedge01, sub_apply, smulRight_apply, smul_apply, smul_eq_mul]; ring)
    (x₀ := 0) (fun h ↦ by rw [hw] at h; rw [h] at h1; exact zero_ne_one h1) Hdel

/-- `dx⁰ ⊗ dx⁰` at the origin and `0` elsewhere: symmetric, not continuous. -/
noncomputable def pointForm (x : V2) :
    TangentSpace 𝓘(ℝ, V2) x →L[ℝ] TangentSpace 𝓘(ℝ, V2) x →L[ℝ] ℝ :=
  if x = 0 then (mvfderiv 𝓘(ℝ, V2) (ℓ 0) x).smulRight (mvfderiv 𝓘(ℝ, V2) (ℓ 0) x) else 0

/-- **Closed falsifier of `hTc`**: on the flat Euclidean plane, the symmetric field `pointForm`
pairs to an integral zero with every variation (the origin is null in the chart), so `S_m = 0` has
stress tensor `pointForm`; `action_stationary_iff` without `hTc` would make the plane solve
`G = pointForm`, while `G = 0 ≠ pointForm 0`. -/
theorem hTc_forced_flat :
    ¬ (∀ (Λ κ : ℝ) (T : Π x : V2,
        TangentSpace 𝓘(ℝ, V2) x →L[ℝ] TangentSpace 𝓘(ℝ, V2) x →L[ℝ] ℝ),
      (∀ x a b, T x a b = T x b a) →
      ∀ Smatter, MatterHyp (I := 𝓘(ℝ, V2)) (k := 1) T Smatter →
        (LHS (k := 1) (cov := trivialTangent ℝ V2) Λ κ Smatter ↔
          PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V2) V2 Λ κ T)) := by
  intro Hdel
  have hs : ∀ x a b, pointForm x a b = pointForm x b a := fun x a b ↦ by
    unfold pointForm
    split_ifs <;> simp only [smulRight_apply, smul_apply, smul_eq_mul, zero_apply, mul_comm]
  have hN : ∀ x₀ : V2, Measure.addHaar ((extChartAt 𝓘(ℝ, V2) x₀).target ∩
      (extChartAt 𝓘(ℝ, V2) x₀).symm ⁻¹' {0}) = 0 := fun x₀ ↦
    measure_mono_null inter_subset_right (by simp [chartAt_self_eq])
  have hT : MatterHyp (I := 𝓘(ℝ, V2)) (k := 1) pointForm fun _ ↦ 0 :=
    matterHyp_zero fun h _ ↦ by
      rw [Manifold.densityIntegral_congr 𝓘(ℝ, V2) (fun x L b ↦ by
          rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]) hN
          (ρ' := 0) fun x hx ↦ ?_, Manifold.densityIntegral_zero]
      funext b
      simp [pointForm, Set.mem_singleton_iff.not.1 hx]
  have h1' : ((ℓ 0).smulRight (ℓ 0) : V2 →L[ℝ] V2 →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 1 := by
    simp [ℓ]
  have h1 : pointForm 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 1 := by
    simp only [pointForm, ↓reduceIte, mvfderiv_ℓ]
    exact h1'
  have h0 := eq_zero_of_lhs_imp isPseudoLeviCivitaConnection_trivialTangent
    (satisfiesEinstein_vectorSpace V2) (Hdel 0 1 pointForm hs _ hT).1 0
  rw [h0] at h1
  exact zero_ne_one h1

end ActionPrincipleTest.Flat
