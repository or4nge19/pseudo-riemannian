/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Tensor
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricDual
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Killing tensors and polynomial first integrals

## Main definitions

* `CovariantDerivative.symmTensorDeriv` averages the covariant derivative over
  all slots, including the direction of differentiation.
* `CovariantDerivative.IsKillingTensor` is the kernel equation on differentiable
  symmetric covariant tensors, with no restriction on the rank.
* `CovariantDerivative.IsConformalKillingTensorWith` requires divisibility by the
  metric in the symmetric algebra. The quotient has rank one less than the field.

## Main statements

* `isKillingTensor_one_iff_isKilling_sharpL` identifies rank one with the Killing
  equation for the dual vector field.
* `isKillingTensor_iff_diagonal` and `isConformalKillingTensorWith_iff_diagonal`
  recover the full equations by polarization.
* `IsConformalKillingTensorWith.unique` proves uniqueness of the associated tensor
  when the quadratic form is nonzero.
* `IsKillingTensor.eq_of_isGeodesicOn` and
  `IsConformalKillingTensorWith.eq_of_isGeodesicOn` prove conservation along
  geodesics and null geodesics respectively. The parameter set may include either
  endpoint. No local extension of the velocity to a vector field is needed.
* `isKillingTensor_iff_conserved` gives the converse on a boundaryless manifold.
-/

public noncomputable section

open Bundle Filter NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ} {K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}

/-- The Killing operator, with the normalization for which the associated
homogeneous polynomial is the directional derivative on parallel arguments. -/
@[expose] def symmTensorDeriv (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) (x : M) :
    (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ :=
  (LinearMap.uncurryLeft (M := fun _ ↦ TangentSpace I x) (cov.tensor K x)).symmetrize

/-- Symmetrization leaves a repeated argument unchanged. -/
@[simp] theorem symmTensorDeriv_diag (x : M) (v : TangentSpace I x) :
    cov.symmTensorDeriv K x (fun _ ↦ v) = cov.tensor K x v (fun _ ↦ v) := by
  rw [symmTensorDeriv, MultilinearMap.symmetrize_diag]
  rfl

/-- The Killing tensor equation for an affine connection, including rank zero. -/
@[expose] def IsKillingTensor (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) : Prop :=
  (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
    ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x) ∧
  (∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) ∧
  ∀ x, cov.symmTensorDeriv K x = 0

/-- Polarization detects the vanishing of the entire Killing operator, including
the terms with distinct directions. -/
theorem isKillingTensor_iff_diagonal :
    cov.IsKillingTensor K ↔
      (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
        ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x) ∧
      (∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) ∧
      ∀ x v, cov.tensor K x v (fun _ ↦ v) = 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨?_, ?_⟩
  · intro h v
    rw [← symmTensorDeriv_diag, h, zero_apply]
  · intro h
    exact MultilinearMap.ext_of_diagonal
      (MultilinearMap.domDomCongr_symmetrize _) (fun _ ↦ rfl)
      (fun v ↦ (symmTensorDeriv_diag x v).trans (h v))

variable {γ : ℝ → M} {s : Set ℝ} {a b t : ℝ}

/-- **Transport identity on a geodesic.** The derivative of the polynomial in
the velocity is evaluation of the Killing operator on the velocity. Symmetry of
the original field is unnecessary. -/
theorem IsGeodesicOn.hasDerivWithinAt_tensor (hγ : cov.IsGeodesicOn γ s) (ht : t ∈ s)
    (hK : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ t)).tensorCoordinates K) (γ t)) :
    HasDerivWithinAt (fun u ↦ K (γ u) (fun _ ↦ (velocityWithin I γ s u).2))
      (cov.symmTensorDeriv K (γ t) (fun _ ↦ (velocityWithin I γ s t).2)) s t := by
  by_cases hacc : AccPt t (𝓟 s)
  · obtain ⟨hv, ha⟩ := isGeodesicOn_iff_accelerationWithin_eq_zero.mp hγ
    let V : Π u, TangentSpace I (γ u) := fun u ↦ (velocityWithin I γ s u).2
    have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hacc.uniqueDiffWithinAt
    obtain ⟨hd, h⟩ := cov.mvfderivWithin_tensor_apply (v := fun _ ↦ V) hu
      (hγ.mdifferentiableWithinAt ht) hK (fun _ ↦ hv t ht)
      ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
    have hz (i : Fin n) : K (γ t) (Function.update (fun _ ↦ V t) i
        (cov.accelerationWithin γ s t)) = 0 :=
      (K (γ t)).map_coord_zero i (by rw [Function.update_self, ha t ht])
    have he : derivWithin (fun u ↦ K (γ u) (fun _ ↦ V u)) s t =
        cov.tensor K (γ t) (V t) (fun _ ↦ V t) +
          ∑ i, K (γ t) (Function.update (fun _ ↦ V t) i (cov.accelerationWithin γ s t)) := by
      rw [mvfderivWithin_eq_fderivWithin] at h
      exact h
    rw [Finset.sum_eq_zero (fun i _ ↦ hz i), add_zero] at he
    have h' := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hd).hasDerivWithinAt
    rw [he, ← symmTensorDeriv_diag] at h'
    exact h'
  · exact HasFDerivWithinAt.of_not_accPt hacc

/-- Constancy needs only the diagonal equation on the lifted curve itself. -/
theorem IsGeodesicOn.tensor_eq_of_symmTensorDeriv_eq_zero (hγ : cov.IsGeodesicOn γ s)
    (hs : IsPreconnected s)
    (hK : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ t)).tensorCoordinates K) (γ t))
    (hz : ∀ t ∈ s, cov.symmTensorDeriv K (γ t) (fun _ ↦ (velocityWithin I γ s t).2) = 0)
    (ha : a ∈ s) (hb : b ∈ s) :
    K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) := by
  refine hs.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun u ↦ K (γ u) (fun _ ↦ (velocityWithin I γ s u).2))
    (fun t ht ↦ (hγ.hasDerivWithinAt_tensor ht (hK t ht)).differentiableWithinAt) ?_ ha hb
  intro t ht
  by_cases hacc : AccPt t (𝓟 s)
  · have h := hγ.hasDerivWithinAt_tensor ht (hK t ht)
    rw [hz t ht] at h
    rw [← norm_eq_zero, ← norm_derivWithin_eq_norm_fderivWithin,
      h.derivWithin hacc.uniqueDiffWithinAt, norm_zero]
  · exact fderivWithin_zero_of_not_accPt hacc

/-- **Polynomial first integral** of a Killing tensor of any rank on an affinely
parametrized geodesic. This includes stationary velocities and closed intervals. -/
theorem IsKillingTensor.eq_of_isGeodesicOn (hK : cov.IsKillingTensor K)
    (hγ : cov.IsGeodesicOn γ s) (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) :
    K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) :=
  hγ.tensor_eq_of_symmTensorDeriv_eq_zero hs (fun t _ ↦ hK.1 (γ t))
    (fun t _ ↦ DFunLike.congr_fun (hK.2.2 (γ t)) _) ha hb

section Converse

variable [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1]

/-- At every interior point, conservation along all local geodesics recovers
the entire symmetrized derivative there. The tensor need only be differentiable
at that point and may be nonsymmetric. -/
theorem symmTensorDeriv_eq_zero_of_conserved {x : M} (hx : I.IsInteriorPoint x)
    (hd : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (h : ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
      ∀ a ∈ s, ∀ b ∈ s, K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
        K (γ b) (fun _ ↦ (velocityWithin I γ s b).2)) :
    cov.symmTensorDeriv K x = 0 := by
  refine MultilinearMap.ext_of_diagonal (MultilinearMap.domDomCongr_symmetrize _)
    (fun _ ↦ rfl) fun v ↦ ?_
  obtain ⟨γ, hv, hγ⟩ := cov.exists_isGeodesicAt (v := ⟨x, v⟩) hx 0
  obtain ⟨s, hs, hg⟩ := isGeodesicAt_iff.mp hγ
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let b := Metric.ball (0 : ℝ) r
  have hb : b ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
  have h₀ := mem_of_mem_nhds hb
  have hg' := hg.mono hsub Metric.isOpen_ball.uniqueDiffOn
  have he : γ 0 = x := congrArg Bundle.TotalSpace.proj hv
  have hd' : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ 0)).tensorCoordinates K) (γ 0) := he.symm ▸ hd
  have hp := (hg'.hasDerivWithinAt_tensor h₀ hd').hasDerivAt hb
  have hconst := h γ b hg' (convex_ball _ _).isPreconnected
  let P := fun q : TangentBundle I M ↦ cov.symmTensorDeriv K q.1 (fun _ ↦ q.2)
  have hc : P (velocityWithin I γ b 0) = 0 := hp.unique
    ((hasDerivAt_const (0 : ℝ) (K (γ 0) (fun _ ↦ (velocityWithin I γ b 0).2))).congr_of_eventuallyEq
      (Filter.mem_of_superset hb fun t ht ↦ hconst t ht 0 h₀))
  rw [velocityWithin_of_mem_nhds hb, hv] at hc
  exact hc

/-- **Converse to conservation.** On a boundaryless manifold, a differentiable
symmetric tensor is Killing iff its velocity polynomial is constant along every
affinely parametrized geodesic on a connected parameter set. -/
theorem isKillingTensor_iff_conserved [BoundarylessManifold I M]
    (hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (hs : ∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) :
    cov.IsKillingTensor K ↔
      ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
        ∀ a ∈ s, ∀ b ∈ s, K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
          K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) :=
  ⟨fun h _ _ hg hc _ ha _ hb ↦ h.eq_of_isGeodesicOn hg hc ha hb,
    fun h ↦ ⟨hd, hs, fun x ↦ symmTensorDeriv_eq_zero_of_conserved
      BoundarylessManifold.isInteriorPoint (hd x) h⟩⟩

end Converse

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {L : Π x : M, (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ}
  {A B : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}

section RankOne

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- A one-form is a Killing tensor for the Levi-Civita connection precisely when its
metric dual is a Killing field. Regularity of the section is part of both predicates. -/
theorem isKillingTensor_one_iff_isKilling_sharpL (hc : cov.IsPseudoLeviCivitaConnection)
    {α : Π y : M, TangentSpace I y →L[ℝ] ℝ} :
    cov.IsKillingTensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _
      (0 : Fin 1) (α y).toLinearMap) ↔
      PseudoRiemannian.IsKilling I (fun y ↦ sharpL (TangentSpace I y) (α y)) := by
  let X := fun y ↦ sharpL (TangentSpace I y) (α y)
  have he : (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (X y)) = α :=
    funext fun _ ↦ pseudoInnerSL_sharpL _
  rw [isKillingTensor_iff_diagonal,
    PseudoRiemannian.isKilling_iff_cov hc.isPseudoMetricCompatible hc.torsion]
  simp only [mdifferentiableAt_tensorCoordinates_one_iff]
  constructor
  · rintro ⟨hd, -, hz⟩
    refine ⟨fun x ↦ (hd x).sharpL_bundle, fun x u v ↦ ?_⟩
    have h (w : TangentSpace I x) : pseudoInner ℝ (cov X x w) w = 0 := by
      have hw := hz x w
      rw [cov.tensor_one_eq_homBundle (hd x)] at hw
      exact (hc.isPseudoMetricCompatible.inner_cov_sharpL (hd x) w w).trans hw
    have huv := h (u + v)
    rw [map_add, pseudoInner_add_left, pseudoInner_add_right, pseudoInner_add_right,
      h u, h v, zero_add, add_zero, real_pseudoInner_comm u (cov X x v)] at huv
    exact huv
  · rintro ⟨hd, hk⟩
    have hα (x : M) : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)) x := by
      rw [← he]
      exact (hd x).pseudoInnerSL_bundle
    refine ⟨hα, fun x σ ↦ ?_, fun x v ↦ ?_⟩
    · have hσ : σ = 1 := Equiv.ext fun i ↦ Subsingleton.elim _ _
      rw [hσ]
      rfl
    · rw [cov.tensor_one_eq_homBundle (hα x)]
      have h := hk x v v
      rw [← real_pseudoInner_comm v, hc.isPseudoMetricCompatible.inner_cov_sharpL (hα x)] at h
      exact add_self_eq_zero.mp h

end RankOne

/-- The conformal Killing equation with associated symmetric tensor `A`.
The metric enters only as a pointwise quadratic factor. -/
@[expose] def IsConformalKillingTensorWith
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (L : Π x : M, (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ)
    (A : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) : Prop :=
  (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
    ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x) ∧
  (∀ x (σ : Equiv.Perm (Fin (n + 1))), (L x).domDomCongr σ = L x) ∧
  (∀ x (σ : Equiv.Perm (Fin n)), (A x).domDomCongr σ = A x) ∧
  ∀ x, cov.symmTensorDeriv L x = (A x).symmMulBilin metricForm

/-- The conformal equation is equivalent to the diagonal polynomial identity. -/
theorem isConformalKillingTensorWith_iff_diagonal :
    cov.IsConformalKillingTensorWith L A ↔
      (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
        ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x) ∧
      (∀ x (σ : Equiv.Perm (Fin (n + 1))), (L x).domDomCongr σ = L x) ∧
      (∀ x (σ : Equiv.Perm (Fin n)), (A x).domDomCongr σ = A x) ∧
      ∀ x v, cov.tensor L x v (fun _ ↦ v) = pseudoInner ℝ v v * A x (fun _ ↦ v) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_
  exact MultilinearMap.symmetrize_eq_iff
    (T := LinearMap.uncurryLeft (M := fun _ ↦ TangentSpace I x) (cov.tensor L x))
    (U := (A x).mulBilin metricForm)

/-- A zero quotient gives precisely the Killing equation. -/
@[simp] theorem isConformalKillingTensorWith_zero :
    cov.IsConformalKillingTensorWith L (0 : Π x, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) ↔
      cov.IsKillingTensor L := by
  rw [isConformalKillingTensorWith_iff_diagonal, isKillingTensor_iff_diagonal]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x v ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.2 x v
  · exact ⟨fun _ _ ↦ rfl, fun x v ↦ by simp [h]⟩

/-- Uniqueness of the associated tensor. In dimension zero a scalar factor of
the zero metric would be arbitrary. -/
theorem IsConformalKillingTensorWith.unique [Nontrivial E]
    (hA : cov.IsConformalKillingTensorWith L A)
    (hB : cov.IsConformalKillingTensorWith L B) : A = B := by
  funext x
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  exact MultilinearMap.symmMulBilin_inj
    (B := metricForm) (exists_inner_self_ne_zero (E := TangentSpace I x))
    (hA.2.2.1 x) (hB.2.2.1 x) ((hA.2.2.2 x).symm.trans (hB.2.2.2 x))

/-- For ranks at least two the associated tensor is unique even on a point. -/
theorem IsConformalKillingTensorWith.unique_of_pos (hn : 0 < n)
    (hA : cov.IsConformalKillingTensorWith L A)
    (hB : cov.IsConformalKillingTensorWith L B) : A = B := by
  cases subsingleton_or_nontrivial E with
  | inr h => exact hA.unique hB
  | inl h =>
    funext x
    have : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
    ext v
    exact ((A x).map_coord_zero ⟨0, hn⟩ (Subsingleton.elim _ _)).trans
      ((B x).map_coord_zero ⟨0, hn⟩ (Subsingleton.elim _ _)).symm

/-- **Null geodesic first integral** of a conformal Killing tensor of positive rank.
The null equation is used exactly at the evaluation of the symmetric product. -/
theorem IsConformalKillingTensorWith.eq_of_isGeodesicOn
    (hL : cov.IsConformalKillingTensorWith L A)
    (hγ : cov.IsGeodesicOn γ s) (hs : IsPreconnected s)
    (hn : ∀ t ∈ s, pseudoInner ℝ (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 = 0)
    (ha : a ∈ s) (hb : b ∈ s) :
    L (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      L (γ b) (fun _ ↦ (velocityWithin I γ s b).2) := by
  refine hγ.tensor_eq_of_symmTensorDeriv_eq_zero hs (fun t _ ↦ hL.1 (γ t)) ?_ ha hb
  intro t ht
  let v : TangentSpace I (γ t) := (velocityWithin I γ s t).2
  have he := (isConformalKillingTensorWith_iff_diagonal.mp hL).2.2.2 (γ t) v
  have hv : pseudoInner ℝ v v = 0 := hn t ht
  rw [hv, zero_mul, ← symmTensorDeriv_diag] at he
  exact he

end CovariantDerivative
