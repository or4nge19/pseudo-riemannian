/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Conformal.Transformation
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Conformal.NullGeodesic
import tests.Counterexamples.Minkowski
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Penrose's hypotheses on two spatially flat Robertson–Walker spacetimes

The exponents `-t` and `-sin t` give the same null expansions at time zero. A round
sphere there is strictly future trapped exactly when its dimension is positive
and its radius exceeds one. The time-zero slice is noncompact and Cauchy for both.

The first metric satisfies null convergence and is future null incomplete. In the
second metric every null geodesic extends to arbitrary affine times, and Ricci
curvature is negative on a null vector on the frontier of the causal future.
The final example instantiates all of Penrose's hypotheses in 2+1 dimensions.
-/

open Filter Set Manifold PseudoRiemannian TimeOrientation CovariantDerivative
open NormedSpace Bundle Module PseudoInnerProductSpace Counterexample.NullIndex
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Counterexample.Contracting

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local notation "I₀" => 𝓘(ℝ, ℝ × F)
local notation "τ" => ((1, 0) : ℝ × F)
local notation "φ" => (fun x : ℝ × F ↦ -(Prod.fst x))
local notation "D₀" => trivialTangent ℝ (ℝ × F)
local notation "V₀" => (TangentSpace I₀ : ℝ × F → Type _)

local instance : IsLorentzian I₀ (ℝ × F) := isLorentzian_prodDiff F
local instance : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) V₀ := by
  unfold tangentPseudoInnerProductSpace
  infer_instance

/-- The conformally rescaled flat metric. -/
noncomputable abbrev metric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : ℝ × F → ℝ) : ∀ x : ℝ × F, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × F) x) :=
  rescaleBy (TangentSpace 𝓘(ℝ, ℝ × F)) (fun x : ℝ × F ↦ Real.exp (2 * ψ x))
    (fun _ ↦ (Real.exp_pos _).ne')

omit [FiniteDimensional ℝ F] in
/-- The conformal exponent is linear. -/
theorem exponent_smooth : ContMDiff I₀ 𝓘(ℝ) 2 φ := by
  rw [contMDiff_iff_contDiff]
  fun_prop

omit [FiniteDimensional ℝ F] in
/-- The rescaled metric is twice continuously differentiable. -/
theorem metric_smooth {ψ : ℝ × F → ℝ} (hψ : ContMDiff I₀ 𝓘(ℝ) 2 ψ) :
    letI := metric F ψ
    IsContMDiffPseudoRiemannianBundle I₀ 2 (ℝ × F) V₀ :=
  isContMDiffPseudoRiemannianBundle_rescaleBy (F := ℝ × F) V₀
    (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hψ)

/-- The conformal factor preserves the Lorentzian signature. -/
theorem lorentzian (ψ : ℝ × F → ℝ) :
    letI := metric F ψ
    IsLorentzian I₀ (ℝ × F) := by
  have h (x : ℝ × F) := coindex_eq_one (I := I₀) x
  have hp (x : ℝ × F) : (letI := metric F ψ; PseudoRiemannian.coindex I₀ x) = 1 := by
    have hc : 0 < Real.exp (2 * ψ x) := Real.exp_pos _
    let _ : NeZero (Real.exp (2 * ψ x)) := ⟨hc.ne'⟩
    exact (coindex_rescale_of_pos (V := TangentSpace I₀ x) hc).trans (h x)
  let _ := metric F ψ
  exact ⟨hp⟩

omit [FiniteDimensional ℝ F] in
/-- A tangent pairing in terms of the flat one. -/
theorem pairing {ψ : ℝ × F → ℝ} (x : ℝ × F) (u v : TangentSpace I₀ x) :
    (letI := metric F ψ; pseudoInner ℝ u v) = Real.exp (2 * ψ x) * pseudoInner ℝ u v :=
  rfl

omit [FiniteDimensional ℝ F] in
/-- The differential is minus the time coordinate. -/
theorem exponent_deriv (x : ℝ × F) (v : TangentSpace I₀ x) :
    mvfderiv I₀ φ x v = -(v : ℝ × F).1 := by
  rw [mvfderiv_eq_fderiv]
  exact DFunLike.congr_fun (-(ContinuousLinearMap.fst ℝ ℝ F)).hasFDerivAt.fderiv v

/-- The flat Hessian of the exponent vanishes. -/
theorem exponent_hessian (x : ℝ × F) (v : TangentSpace I₀ x) :
    (D₀).hessian (trivial I₀ (ℝ × F) ℝ) φ x v v = 0 := by
  let Y : ∀ y : ℝ × F, TangentSpace I₀ y := fun _ ↦ v
  have hY := (TangentBundle.mdifferentiableAt_section_model_space_iff
    (Y := Y) (x := x)).mpr (differentiableAt_const (v : ℝ × F))
  have he := (D₀).hessian_trivial_apply (exponent_smooth x) hY v
  have hz : (D₀) Y x = 0 := by
    ext u
    rw [trivialTangent_apply]
    have h : (fun y ↦ fromTangentSpace (𝕜 := ℝ) y (Y y)) =
        fun _ ↦ fromTangentSpace (𝕜 := ℝ) x v := rfl
    rw [h, fderiv_fun_const]
    rfl
  simp only [exponent_deriv, hz, zero_apply] at he
  simp [Y, mvfderiv_eq_fderiv] at he
  exact he.trans rfl

/-- The null Ricci curvature is the spatial dimension minus one times the square
of the time component. -/
theorem ricci_null (x : ℝ × F) (v : TangentSpace I₀ x) (hv : pseudoInner ℝ v v = 0) :
    letI := metric F φ
    letI := metric_smooth (F := F) exponent_smooth
    (pseudoLeviCivitaConnection I₀ (ℝ × F)).ricci x v v =
      ((finrank ℝ F : ℝ) - 1) * ((v : ℝ × F).1)^2 := by
  have hc : (D₀).IsPseudoLeviCivitaConnection := isPseudoLeviCivitaConnection_trivialTangent
  let D := letI := metric F φ
           letI := metric_smooth (F := F) exponent_smooth
           pseudoLeviCivitaConnection I₀ (ℝ × F)
  have hD : letI := metric F φ
            letI := metric_smooth (F := F) exponent_smooth
            D.IsPseudoLeviCivitaConnection := by
    let _ := metric F φ
    let _ := metric_smooth (F := F) exponent_smooth
    exact isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₀
  let _ : ContMDiffCovariantDerivative D 1 := by
    let _ := metric F φ
    let _ := metric_smooth (F := F) exponent_smooth
    unfold D
    infer_instance
  have he := hc.ricci_exp_two_mul exponent_smooth hD x v v
  rw [(D₀).ricci_eq_zero_of_curvatureTensor_eq_zero (curvatureTensor_trivialTangent x),
    schoutenCorrection_apply, hv, exponent_hessian, exponent_deriv, finrank_prod,
    Module.finrank_self, zero_apply, zero_apply] at he
  refine he.trans ?_
  push_cast
  ring

local notation "O₀" => ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ)
  (fun _ ↦ time_timelike)

variable {n : ℕ} [Fact (finrank ℝ F = n + 1)] {R : ℝ}

/-- The normal field with time component `a` and spatial component `c x` on time zero. -/
noncomputable def radial (a c : ℝ) (x : ℝ × F) : TangentSpace I₀ x :=
  ((a, 0) : ℝ × F) + c • x

omit [FiniteDimensional ℝ F] [Fact (finrank ℝ F = n + 1)] in
/-- The extension is affine on spacetime. -/
theorem radial_diff (a c : ℝ) (x : ℝ × F) :
    MDifferentiableAt I₀ (I₀).tangent
      (fun y ↦ (⟨y, radial a c y⟩ : TangentBundle I₀ (ℝ × F))) x := by
  apply TangentBundle.mdifferentiableAt_section_model_space_iff.mpr
  exact (differentiableAt_const ((a, 0) : ℝ × F)).add (differentiableAt_id.const_smul c)

omit [FiniteDimensional ℝ F] in
/-- Orthogonality to every tangent vector of the round sphere. -/
theorem radial_normal (a c : ℝ) (p : Metric.sphere (0 : F) 1) (u : TangentSpace (𝓡 n) p) :
    pseudoInner ℝ (radial a c (roundSphere R p)) (mfderiv (𝓡 n) I₀ (roundSphere R) p u) = 0 := by
  let w := mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) p u
  have hw : w ∈ (ℝ ∙ (p : F))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := n) p]
    exact ⟨u, rfl⟩
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  unfold w at ho
  rw [mfderiv_roundSphere]
  have h : pseudoInner ℝ ((a, c • R • (p : F)) : ℝ × F)
      (0, R • mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) p u) = 0 := by
    simp [prodDiff_pseudoInner, real_inner_smul_left, real_inner_smul_right, ho]
  simp only [radial, roundSphere, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  exact h

variable {ψ : ℝ × F → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ) 2 ψ)
  (hdψ : ∀ x : ℝ × F, x.1 = 0 → ∀ v : TangentSpace 𝓘(ℝ, ℝ × F) x,
    mvfderiv 𝓘(ℝ, ℝ × F) ψ x v = -(v : ℝ × F).1)

include hψ hdψ in
/-- On a round sphere, conformal contraction subtracts the time component from
the radial dilation rate. -/
theorem cov_radial (a c : ℝ) (p : Metric.sphere (0 : F) 1) (u : TangentSpace (𝓡 n) p) :
    letI := metric F ψ
    letI := metric_smooth (F := F) (ψ := ψ) hψ
    pseudoLeviCivitaConnection I₀ (ℝ × F) (radial a c) (roundSphere R p)
        (mfderiv (𝓡 n) I₀ (roundSphere R) p u) =
      (c - a) • mfderiv (𝓡 n) I₀ (roundSphere R) p u := by
  let x := roundSphere R p
  let v := mfderiv (𝓡 n) I₀ (roundSphere R) p u
  have hd := radial_diff a c x
  have he := pseudoLeviCivitaConnection_exp_two_mul_apply (hψ.of_le one_le_two)
    (Y := radial a c) hd v
  have ht : pseudoLeviCivitaConnection I₀ (ℝ × F) (radial a c) x v = c • v := by
    have hu := IsPseudoLeviCivitaConnection.uniqueness I₀
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₀)
      isPseudoLeviCivitaConnection_trivialTangent (Y := radial a c) hd v
    rw [hu, trivialTangent_apply]
    have h : (fun y : ℝ × F ↦ fromTangentSpace (𝕜 := ℝ) y (radial a c y)) =
        fun y ↦ ((a, 0) : ℝ × F) + c • y := rfl
    have hd' : HasFDerivAt (fun y ↦ ((a, 0) : ℝ × F) + c • y)
        (0 + c • ContinuousLinearMap.id ℝ (ℝ × F)) x :=
      (hasFDerivAt_const _ _).add ((hasFDerivAt_id x).const_smul c)
    rw [h, hd'.fderiv, zero_add]
    rfl
  have hv : (v : ℝ × F).1 = 0 := by unfold v; rw [mfderiv_roundSphere]
  have hx : (radial a c x : ℝ × F).1 = a := by simp [radial, x, roundSphere]
  have ho : pseudoInner ℝ v (radial a c x) = 0 :=
    (real_pseudoInner_comm _ _).trans (radial_normal a c p u)
  rw [ht, hdψ x rfl, hdψ x rfl, hv, hx, ho, neg_zero, zero_smul, zero_smul,
    zero_add, sub_zero, neg_smul, ← sub_eq_add_neg, ← sub_smul] at he
  exact he

omit [FiniteDimensional ℝ F] in
/-- The nonzero future null normals to a sphere of radius greater than one
are radial, and their spatial dilation rate is smaller than their time component. -/
theorem normal_radial (hR : 1 < R) (p : Metric.sphere (0 : F) 1) (k : ℝ × F)
    (ht : 0 < k.1) (hk : pseudoInner ℝ k k = 0)
    (ho : ∀ u, pseudoInner ℝ k (mfderiv (𝓡 n) I₀ (roundSphere R) p u) = 0) :
    ∃ c : ℝ, c < k.1 ∧ radial k.1 c (roundSphere R p) = k := by
  have hr : 0 < R := zero_lt_one.trans hR
  have hs : k.2 ∈ ℝ ∙ (p : F) := by
    rw [← (ℝ ∙ (p : F)).orthogonal_orthogonal]
    intro y hy
    rw [← range_mvfderiv_subtypeVal (n := n) p] at hy
    obtain ⟨u, rfl⟩ := hy
    have hu := ho u
    rw [mfderiv_roundSphere] at hu
    simp [prodDiff_pseudoInner, real_inner_smul_right, hr.ne'] at hu
    exact (real_inner_comm _ _).trans hu
  obtain ⟨r, heq⟩ := Submodule.mem_span_singleton.mp hs
  have hn : k.1 ^ 2 = r ^ 2 := by
    simpa [prodDiff_pseudoInner, ← heq, norm_smul, sq, sub_eq_zero] using hk
  have hl : r ≤ k.1 := le_of_sq_le_sq hn.ge ht.le
  refine ⟨r / R, (div_lt_iff₀ hr).mpr (hl.trans_lt (lt_mul_of_one_lt_right ht hR)), ?_⟩
  apply Prod.ext
  · simp [radial, roundSphere]
  simp [radial, roundSphere, smul_smul, div_mul_cancel₀ _ hr.ne', heq]

omit [FiniteDimensional ℝ F] in
/-- Positive conformal rescaling preserves spacelikeness. -/
theorem spacelike (hR : 0 < R) :
    letI := metric F ψ
    IsSpacelikeImmersion (𝓡 n) I₀ 2 (roundSphere (F := F) R) := by
  have hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
  obtain ⟨hcont, hneg⟩ := isSpacelikeImmersion_iff.mp hi
  let _ := metric F ψ
  refine isSpacelikeImmersion_iff.mpr ⟨hcont, fun p u hu ↦ ?_⟩
  rw [pairing]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hneg p u hu)

include hψ hdψ in
/-- Expansion in every radial normal, including the two null directions
`c = ±a / R`. The time component contributes `-n a` through the conformal connection. -/
theorem expansion (hR : 0 < R) (p : Metric.sphere (0 : F) 1) (a c : ℝ) :
    letI := metric F ψ
    letI := metric_smooth (F := F) (ψ := ψ) hψ
    let hi := spacelike (ψ := ψ) (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (hi.isIsometricImmersion one_le_two).nullExpansion (pseudoLeviCivitaConnection I₀ (ℝ × F))
      p (radial a c (roundSphere R p)) = n * (c - a) := by
  let _ := metric F ψ
  let _ := metric_smooth (F := F) (ψ := ψ) hψ
  let hi := spacelike (ψ := ψ) (F := F) (n := n) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  let σ : ∀ y : ℝ × F, TangentSpace I₀ y := radial a c
  have hσ : ∀ y (w : TangentSpace (𝓡 n) y),
      pseudoInner ℝ (σ (roundSphere R y)) (mfderivAlong (𝓡 n) I₀ (roundSphere R) y w) = 0 := by
    intro y w
    exact (pairing (ψ := ψ) _ (σ (roundSphere R y)) _).trans
      (mul_eq_zero_of_right _ (radial_normal a c y w))
  let D := pseudoLeviCivitaConnection I₀ (ℝ × F)
  have hm := isPseudoMetricCompatible_pseudoLeviCivitaConnection I₀ (M := ℝ × F)
  refine (h.nullExpansion_of_cov_normal_eq_smul hm (Z := σ) hσ
    (radial_diff a c (roundSphere R p)) (cov_radial hψ hdψ a c p)).trans ?_
  rw [finrank_euclideanSpace_fin, mul_comm]

include hψ hdψ in
/-- Every expansion in a future null direction is negative outside the unit radius. -/
theorem trapped (hn : 0 < n) (hR : 1 < R) (o :
    letI := metric F ψ
    TimeOrientation I₀ (ℝ × F))
    (ho : (letI := metric F ψ; letI := lorentzian (F := F) ψ; o.coneStructure) =
      (O₀).coneStructure) :
    letI := metric F ψ
    letI := metric_smooth (F := F) (ψ := ψ) hψ
    letI := lorentzian (F := F) ψ
    o.IsClosedFutureTrappedSurface (𝓡 n) (roundSphere R) := by
  have hdim := Fact.out (p := finrank ℝ F = n + 1)
  have hd : 0 < finrank ℝ F := by omega
  let _ : Nontrivial F := Module.finrank_pos_iff.mp hd
  have hflat (x : ℝ × F) (k : TangentSpace I₀ x) (hk : k ∈ (O₀).coneStructure.cone x) :
      0 < (k : ℝ × F).1 := by
    have h := (mem_coneStructure_ofField_cone.mp hk).2
    have ht (w : ℝ × F) : 0 < pseudoInner ℝ w τ → 0 < w.1 := by simp
    exact ht k h
  let _ := metric F ψ
  let _ := metric_smooth (F := F) (ψ := ψ) hψ
  let _ := lorentzian (F := F) ψ
  let hi := spacelike (ψ := ψ) (F := F) (n := n) (zero_lt_one.trans hR)
  refine ⟨(NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype,
    inferInstance, inferInstance, ?_, hi, ?_⟩
  · rw [finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, hdim]
    omega
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  intro p k hk
  have ht := hflat _ k (ho ▸ hk.mem_cone)
  have hk₀ := (pairing (ψ := ψ) (roundSphere R p) k k).symm.trans hk.pseudoInner_self
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hk₀
  obtain ⟨c, hc, he⟩ := normal_radial (n := n) hR p k ht hk₀ (fun u ↦ by
    have hku := (pairing (ψ := ψ) (roundSphere R p) k
      (mfderiv (𝓡 n) I₀ (roundSphere R) p u)).symm.trans
      (hk.pseudoInner_mfderiv u)
    rwa [mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hku)
  have ht' := expansion hψ hdψ (n := n) (zero_lt_one.trans hR) p (k : ℝ × F).1 c
  have he' : radial (k : ℝ × F).1 c (roundSphere R p) = k := he
  rw [he'] at ht'
  exact ht'.trans_lt (mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.mpr hc))

include hψ hdψ in
/-- Both bounds are sharp. The outward null normal `(R, R p)` has expansion
`n (1 - R)`, so neither the unit sphere nor a zero-dimensional sphere is trapped. -/
theorem trapped_iff (hR : 0 < R) (o :
    letI := metric F ψ
    TimeOrientation I₀ (ℝ × F))
    (ho : (letI := metric F ψ; letI := lorentzian (F := F) ψ; o.coneStructure) =
      (O₀).coneStructure) :
    letI := metric F ψ
    letI := metric_smooth (F := F) (ψ := ψ) hψ
    letI := lorentzian (F := F) ψ
    o.IsClosedFutureTrappedSurface (𝓡 n) (roundSphere R) ↔ 0 < n ∧ 1 < R := by
  have hdim := Fact.out (p := finrank ℝ F = n + 1)
  have hd : 0 < finrank ℝ F := by omega
  let _ : Nontrivial F := Module.finrank_pos_iff.mp hd
  obtain ⟨p⟩ : Nonempty (Metric.sphere (0 : F) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let x := roundSphere R p
  let k := radial R 1 x
  have he : k = ((R, R • (p : F)) : ℝ × F) := by
    simp [k, radial, x, roundSphere]
    rfl
  have hk : pseudoInner ℝ ((R, R • (p : F)) : ℝ × F) (R, R • (p : F)) = 0 := by
    simp [norm_smul, sq]
  have hn : pseudoInner ℝ k k = 0 := by rw [he]; exact hk
  have ht : k ∈ (O₀).coneStructure.cone x := by
    refine mem_coneStructure_ofField_cone.mpr ⟨⟨hn.ge, ?_⟩, ?_⟩
    · exact fun hz ↦ hR.ne' (congrArg Prod.fst (he.symm.trans hz))
    have ht' : 0 < pseudoInner ℝ ((R, R • (p : F)) : ℝ × F) τ := by simpa using hR
    rw [he]
    exact ht'
  let _ := metric F ψ
  let _ := metric_smooth (F := F) (ψ := ψ) hψ
  let _ := lorentzian (F := F) ψ
  refine ⟨fun hP ↦ ?_, fun ⟨hn, hr⟩ ↦ trapped hψ hdψ hn hr o ho⟩
  have hnk : o.IsFutureNullNormal (𝓡 n) (roundSphere R) p k :=
    isFutureNullNormal_iff.mpr ⟨ho.symm ▸ ht,
      (pairing (ψ := ψ) x k k).trans (mul_eq_zero_of_right _ hn),
      fun u ↦ (pairing (ψ := ψ) x k _).trans (mul_eq_zero_of_right _ (radial_normal R 1 p u))⟩
  have hlt : (n : ℝ) * (1 - R) < 0 :=
    (expansion hψ hdψ (n := n) hR p R 1).symm.trans_lt
      (hP.nullExpansion_neg (spacelike (ψ := ψ) hR) hnk)
  have hpos : 1 - R < 0 := by
    by_contra! h
    exact hlt.not_ge (mul_nonneg (Nat.cast_nonneg n) h)
  refine ⟨Nat.pos_of_ne_zero (fun hz ↦ ?_), sub_neg.mp hpos⟩
  simp [hz] at hlt

omit [FiniteDimensional ℝ F] in
/-- A positive conformal rescaling preserves future causal vectors. -/
theorem future_iff (x : ℝ × F) (t v : TangentSpace I₀ x) :
    (letI := metric F ψ; IsFutureCausal t v) ↔ IsFutureCausal t v := by
  simp only [IsFutureCausal, IsCausal, pairing, mul_nonneg_iff_of_pos_left (Real.exp_pos _),
    mul_pos_iff_of_pos_left (Real.exp_pos _)]

include hψ hdψ in
/-- The first derivative of the conformal exponent on the initial slice suffices
for trapping. Its values elsewhere affect affine completeness. -/
theorem trapped_sphere (hn : 0 < n) (hR : 1 < R) :
    letI := metric F ψ
    letI := metric_smooth (F := F) (ψ := ψ) hψ
    letI := lorentzian (F := F) ψ
    ∃ o : TimeOrientation I₀ (ℝ × F),
      o.coneStructure.IsCauchyHypersurface {x : ℝ × F | x.1 = 0} ∧
      ¬ IsCompact {x : ℝ × F | x.1 = 0} ∧
      o.IsClosedFutureTrappedSurface (𝓡 n) (roundSphere R) := by
  have hdim := Fact.out (p := finrank ℝ F = n + 1)
  have hd : 1 ≤ finrank ℝ F := by omega
  let _ : Nontrivial F := Module.finrank_pos_iff.mp hd
  let C₀ := (O₀).coneStructure
  have hS : C₀.IsCauchyHypersurface {x : ℝ × F | x.1 = 0} :=
    (Minkowski.time_coordinate (F := F)).isCauchyHypersurface 0
  have hnS := Minkowski.not_isCompact_slice (F := F) 0
  have hτ : ∀ x : ℝ × F, (letI := metric F ψ; IsTimelike (E := TangentSpace I₀ x) τ) := by
    intro x
    exact mul_pos (Real.exp_pos (2 * ψ x)) (time_timelike (F := F))
  have he (x : ℝ × F) (v : TangentSpace I₀ x) :
      (letI := metric F ψ; IsFutureCausal (E := TangentSpace I₀ x) τ v) ↔
        v ∈ C₀.cone x := by
    have he₀ := mem_coneStructure_ofField_cone (I := I₀) (x := x) (v := v)
      (T := fun _ ↦ τ) (hT := continuous_mk_const τ) (hTt := fun _ ↦ time_timelike)
    exact (future_iff (ψ := ψ) x τ v).trans he₀.symm
  let _ := metric F ψ
  let _ := metric_smooth (F := F) (ψ := ψ) hψ
  let _ := lorentzian (F := F) ψ
  let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) hτ
  have ho : o.coneStructure = C₀ := by
    ext x v
    exact mem_coneStructure_ofField_cone.trans (he x v)
  have hs : o.coneStructure.IsCauchyHypersurface {x : ℝ × F | x.1 = 0} := ho.symm ▸ hS
  exact ⟨o, hs, hnS, trapped hψ hdψ hn hR o ho⟩

/-- The noncompact Cauchy slice, null convergence and a closed strictly trapped
sphere occur together. The spacetime is future null incomplete. -/
theorem contracting_sphere (hn : 0 < n) (hR : 1 < R) :
    letI := metric F φ
    letI := metric_smooth (F := F) exponent_smooth
    letI := lorentzian φ
    ∃ o : TimeOrientation I₀ (ℝ × F),
      o.coneStructure.IsCauchyHypersurface {x : ℝ × F | x.1 = 0} ∧
      ¬ IsCompact {x : ℝ × F | x.1 = 0} ∧ NullConvergence I₀ (ℝ × F) ∧
      o.IsClosedFutureTrappedSurface (𝓡 n) (roundSphere R) ∧ ¬ o.IsFutureNullComplete := by
  obtain ⟨o, hs, hnS, hP⟩ := trapped_sphere (F := F) (ψ := φ) exponent_smooth
    (fun x _ ↦ exponent_deriv x) hn hR
  let _ := metric F φ
  let _ := metric_smooth (F := F) exponent_smooth
  let _ := lorentzian (F := F) φ
  have hdim := Fact.out (p := finrank ℝ F = n + 1)
  have hd : 1 ≤ finrank ℝ F := by omega
  have hRic : NullConvergence I₀ (ℝ × F) := by
    intro x v hv
    have hv₀ := (pairing (ψ := φ) x v v).symm.trans hv
    rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hv₀
    rw [ricci_null x v hv₀]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) (sq_nonneg _)
  exact ⟨o, hs, hnS, hRic, hP, o.penrose hs hnS hP (fun y _ ↦ hRic y)⟩

local notation "ψ₀" => (fun x : ℝ × F ↦ Real.sin (-(Prod.fst x)))

omit [FiniteDimensional ℝ F] in
/-- Smoothness of the oscillating exponent. -/
theorem oscillating_smooth : ContMDiff I₀ 𝓘(ℝ) 2 ψ₀ := by
  rw [contMDiff_iff_contDiff]
  fun_prop

omit [FiniteDimensional ℝ F] in
/-- The two exponents have the same first derivative at time zero. -/
theorem oscillating_deriv (x : ℝ × F) (hx : x.1 = 0) (v : TangentSpace I₀ x) :
    mvfderiv I₀ ψ₀ x v = -(v : ℝ × F).1 := by
  rw [mvfderiv_comp_apply_eq_deriv_mul Real.differentiableAt_sin
    ((exponent_smooth x).mdifferentiableAt two_ne_zero), Real.deriv_sin, exponent_deriv]
  simp [hx]

/-- Without frontier null convergence Penrose's conclusion fails. The oscillating
metric has a noncompact Cauchy slice and the same strictly trapped spheres, but its
null geodesics are complete. Some null vector on the frontier has negative Ricci. -/
theorem oscillating_sphere (hn : 0 < n) (hR : 1 < R) :
    letI := metric F ψ₀
    letI := metric_smooth (F := F) oscillating_smooth
    letI := lorentzian (F := F) ψ₀
    ∃ o : TimeOrientation I₀ (ℝ × F),
      o.coneStructure.IsCauchyHypersurface {x : ℝ × F | x.1 = 0} ∧
      ¬ IsCompact {x : ℝ × F | x.1 = 0} ∧
      o.IsClosedFutureTrappedSurface (𝓡 n) (roundSphere R) ∧ o.IsFutureNullComplete ∧
      ∃ y ∈ frontier (o.coneStructure.causalFuture (range (roundSphere R))),
        ∃ v : TangentSpace I₀ y, IsNull v ∧
          (pseudoLeviCivitaConnection I₀ (ℝ × F)).ricci y v v < 0 := by
  obtain ⟨o, hs, hnS, hP⟩ := trapped_sphere (F := F) (ψ := ψ₀) oscillating_smooth
    oscillating_deriv hn hR
  have hc (x v : ℝ × F) (hv : pseudoInner ℝ v v = 0) :=
    geodesicDomain_eq_univ_exp_two_mul_of_null
      ((oscillating_smooth (F := F)).of_le one_le_two) x v hv
      (b := -1) (fun _ ↦ Real.neg_one_le_sin _)
  let _ := metric F ψ₀
  let _ := metric_smooth (F := F) oscillating_smooth
  let _ := lorentzian (F := F) ψ₀
  have hC : o.IsFutureNullComplete := by
    rintro ⟨x, v⟩ _ hv t _
    have hv₀ := (pairing (ψ := ψ₀) x v v).symm.trans hv.1
    rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hv₀
    exact (hc x v hv₀).symm ▸ mem_univ t
  refine ⟨o, hs, hnS, hP, hC, ?_⟩
  by_contra! h
  refine o.penrose hs hnS hP (fun y hy v hv ↦ ?_) hC
  by_cases hv' : v = 0
  · simp [hv']
  exact h y hy v ⟨hv, hv'⟩

section

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- A concrete trapped circle of radius two in 2+1 dimensions. -/
theorem contracting_circle :
    letI := metric P (fun x ↦ -x.1)
    letI := metric_smooth (F := P) exponent_smooth
    letI := lorentzian (F := P) (fun x ↦ -x.1)
    ∃ o : TimeOrientation 𝓘(ℝ, ℝ × P) (ℝ × P),
      o.coneStructure.IsCauchyHypersurface {x : ℝ × P | x.1 = 0} ∧
      ¬ IsCompact {x : ℝ × P | x.1 = 0} ∧ NullConvergence 𝓘(ℝ, ℝ × P) (ℝ × P) ∧
      o.IsClosedFutureTrappedSurface (𝓡 1) (roundSphere 2) ∧ ¬ o.IsFutureNullComplete := by
  let _ : Fact (finrank ℝ P = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contracting_sphere (F := P) (n := 1) (R := 2) one_pos one_lt_two

end

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``metric, ``exponent_smooth, ``metric_smooth, ``lorentzian, ``pairing,
      ``exponent_deriv, ``exponent_hessian, ``ricci_null, ``radial, ``radial_diff, ``radial_normal,
      ``cov_radial, ``normal_radial, ``spacelike, ``expansion, ``trapped, ``trapped_iff,
      ``future_iff, ``trapped_sphere, ``contracting_sphere,
      ``oscillating_smooth, ``oscillating_deriv, ``oscillating_sphere, ``contracting_circle,
      ``Continuous.exists_hasDerivAt_inv_comp, ``rescaledConstField,
      ``mdifferentiableAt_rescaledConstField, ``rescaledConstField_parallel_of_null,
      ``geodesicDomain_eq_univ_exp_two_mul_of_null] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"

end Counterexample.Contracting
