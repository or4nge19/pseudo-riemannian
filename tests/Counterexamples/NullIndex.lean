/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalGenerator
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Null
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential

/-!
# Inward null rays of a Minkowski sphere

The ray from `(0,x)` with velocity `(R,-x)`, for `‖x‖ = R > 0`, reaches the vertex `(R,0)` at
parameter one. The vertex is in the future horismos of the whole sphere. At every later
parameter the ray lies in the chronological future of the antipodal point.
-/

public section

open Bundle Set Filter CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open PseudoRiemannian.TimeOrientation
open scoped Manifold ContDiff Topology

namespace Counterexample.NullIndex

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every parameter of the affine segment belongs to the maximal domain of the flat
connection, and the maximal geodesic is the given affine line. -/
theorem maximalGeodesic_trivialTangent (p v : V) (t : ℝ) :
    t ∈ (trivialTangent ℝ V).geodesicDomain ⟨p, v⟩ ∧
      (trivialTangent ℝ V).maximalGeodesic ⟨p, v⟩ t = p + t • v := by
  let γ : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ, V), V⟯ :=
    ⟨fun u ↦ p + u • v, contMDiff_iff_contDiff.mpr (by fun_prop)⟩
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, V) 2 γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hd : deriv γ = fun _ ↦ v := by
    funext u
    exact (((hasDerivAt_const u p).add ((hasDerivAt_id u).smul_const v)).deriv).trans
      (by simp)
  have hg : (trivialTangent ℝ V).IsGeodesicOn γ univ := by
    refine ((trivialTangent ℝ V).isGeodesicOn_univ_iff_acceleration_eq_zero _
      ((hc.velocity (m := 1) (by norm_num)).mdifferentiable one_ne_zero)).mpr fun u ↦ ?_
    rw [acceleration_trivialTangent _ (hc u), hd]
    simp
  have h0 : velocityWithin 𝓘(ℝ, V) γ univ 0 = ⟨p, v⟩ := by
    rw [velocityWithin_univ, velocity_model_space, hd]
    have he : γ 0 = p := by simp [γ]
    exact congrArg (fun y : V ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, V) V)) he
  have hs := hg.subset_geodesicDomain isPreconnected_univ (mem_univ 0)
  have ht := hg.eqOn_maximalGeodesic isPreconnected_univ (mem_univ 0) (mem_univ t)
  rw [h0] at hs ht
  exact ⟨hs (mem_univ t), ht.symm⟩

end Flat

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {R : ℝ} {x : F}

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

local notation "τ" => ((1, 0) : ℝ × F)

omit [FiniteDimensional ℝ F] in
/-- The positive time direction is timelike in the product difference metric. -/
theorem time_timelike : IsTimelike τ := by
  simp [IsTimelike]

/-- The vertex is in the horismos even when the initial point can vary over the whole sphere. -/
theorem vertex_mem_horismosFuture (hR : 0 < R) (hx : ‖x‖ = R) :
    letI := isLorentzian_prodDiff F
    let o := ofField (I := 𝓘(ℝ, ℝ × F)) (fun _ ↦ τ) (continuous_mk_const τ)
      fun _ ↦ time_timelike
    ((R, 0) : ℝ × F) ∈ o.coneStructure.horismosFuture
      (Prod.mk (0 : ℝ) '' Metric.sphere (0 : F) R) := by
  let _ := isLorentzian_prodDiff F
  have hd : PseudoInnerProductSpace.coindex (ℝ × F) = 1 := by rw [coindex_prodDiff]; simp
  have hn (y : F) (hy : ‖y‖ = R) :
      pseudoInner ℝ ((R, 0) - (0, y)) ((R, 0) - (0, y)) = 0 := by
    simp [hy, sq]
  constructor
  · refine ⟨(0, x), ⟨x, by simpa using hx, rfl⟩,
      (causalLE_ofField_const_iff hd time_timelike).mpr (.inr ⟨⟨(hn x hx).ge, ?_⟩, ?_⟩)⟩
    · exact fun h ↦ hR.ne' (by simpa using congrArg Prod.fst h)
    · simpa using hR
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    have ht := ((chronoLT_ofField_const_iff hd time_timelike).mp h).1
    exact (hn y (by simpa using hy)).not_gt ht

/-- At time one the inward ray reaches the vertex. At every strictly later time it is
chronologically related to the antipodal point of the sphere. -/
theorem inward_sphere_ray (hR : 0 < R) (hx : ‖x‖ = R) :
    letI := isLorentzian_prodDiff F
    let o := ofField (I := 𝓘(ℝ, ℝ × F)) (fun _ ↦ τ) (continuous_mk_const τ)
      fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let v : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F) := ⟨(0, x), (R, -x)⟩
    let P := Prod.mk (0 : ℝ) '' Metric.sphere (0 : F) R
    IsNull v.2 ∧ 1 ∈ D.geodesicDomain v ∧ D.maximalGeodesic v 1 = (R, 0) ∧
      D.maximalGeodesic v 1 ∈ o.coneStructure.horismosFuture P ∧
      ∀ t : ℝ, 1 < t → t ∈ D.geodesicDomain v ∧
        D.maximalGeodesic v t ∈ o.coneStructure.chronoFuture P := by
  let _ := isLorentzian_prodDiff F
  have hd : PseudoInnerProductSpace.coindex (ℝ × F) = 1 := by rw [coindex_prodDiff]; simp
  have h := maximalGeodesic_trivialTangent (0, x) (R, -x)
  have he : (trivialTangent ℝ (ℝ × F)).maximalGeodesic ⟨(0, x), (R, -x)⟩ 1 =
      (R, 0) := (h 1).2.trans (by simp)
  refine ⟨?_, (h 1).1, he, he.symm ▸ vertex_mem_horismosFuture hR hx, fun t ht ↦ ?_⟩
  · have hn : IsNull ((R, -x) : ℝ × F) := by
      refine ⟨?_, fun hzero ↦ hR.ne' (congrArg Prod.fst hzero)⟩
      simp [hx, sq]
    exact hn
  · refine ⟨(h t).1, (0, -x), ⟨-x, by simpa using hx, rfl⟩, ?_⟩
    apply (chronoLT_ofField_const_iff hd time_timelike).mpr
    rw [(h t).2]
    have hv : (0, x) + t • (R, -x) - (0, -x) = (t * R, (2 - t) • x) := by
      ext <;> simp [sub_smul, two_smul]
      abel
    rw [hv]
    refine ⟨?_, ?_⟩
    · unfold IsTimelike
      simp only [prodDiff_pseudoInner, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        norm_smul, hx, mul_pow, sq_abs]
      nlinarith [mul_pos (sub_pos.mpr ht) (sq_pos_of_pos hR)]
    · simpa using mul_pos (zero_lt_one.trans ht) hR

open Module NormedSpace
open scoped InnerProductSpace RealInnerProductSpace

section Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ G H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J 2 N]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] {ι : N → V}

/-- On an immersion for which the inward radius is normal, its derivative is minus the
differential of the immersion. Weingarten's formula gives the induced form as the normal
component of the second fundamental form. -/
theorem inner_shapeTensor_radial
    {D : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : V → Type _)}
    (hD : D.IsPseudoLeviCivitaConnection)
    (h : IsIsometricImmersion J 𝓘(ℝ, V) 2 ι) {q : V}
    (hn : ∀ y u, pseudoInner ℝ (q - ι y) (mfderiv J 𝓘(ℝ, V) ι y u) = 0)
    {p : N} (u v : TangentSpace J p) :
    pseudoInner ℝ (h.shapeTensor D p u v) (q - ι p) =
      pseudoInner ℝ u v := by
  let σ : ∀ y : V, TangentSpace 𝓘(ℝ, V) y := fun y ↦ q - y
  have hd : MDiffAt (T% σ) (ι p) :=
    TangentBundle.mdifferentiableAt_section_model_space_iff.mpr
      (differentiableAt_const q |>.sub differentiableAt_id)
  have hσ : ∀ y (w : TangentSpace J y),
      pseudoInner ℝ (σ (ι y)) (mfderivAlong J 𝓘(ℝ, V) ι y w) = 0 := hn
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) ω V
      (TangentSpace 𝓘(ℝ, V) : V → Type _) := by
    unfold tangentPseudoInnerProductSpace
    infer_instance
  have hdσ (x : V) (w : TangentSpace 𝓘(ℝ, V) x) :
      trivialTangent ℝ V σ x w = -w := by
    rw [trivialTangent_apply]
    have he : (fun y ↦ fromTangentSpace (𝕜 := ℝ) y (σ y)) = fun y ↦ q - y := rfl
    rw [he, fderiv_const_sub, fderiv_fun_id]
    rfl
  have hW := h.inner_pullback_normal hD.isPseudoMetricCompatible
    (ξ := fun y ↦ σ (ι y)) hσ
    (hd.pullback_section (f := h.toContMDiffMap) (σ := σ) (x := p)
      ((h.contMDiff p).mdifferentiableAt two_ne_zero)) u v
  have hpb := D.pullback_apply_section h.toContMDiffMap
    (x := p) (σ := σ) hd
  have hp : D.pullback h.toContMDiffMap (fun y ↦ σ (ι y)) p u =
      -mfderiv J 𝓘(ℝ, V) ι p u :=
    (DFunLike.congr_fun hpb u).trans ((IsPseudoLeviCivitaConnection.uniqueness
      𝓘(ℝ, V) hD isPseudoLeviCivitaConnection_trivialTangent hd _).trans (hdσ (ι p) _))
  have he (w : TangentSpace 𝓘(ℝ, V) (ι p)) :
      pseudoInner ℝ (-mfderiv J 𝓘(ℝ, V) ι p u) (mfderiv J 𝓘(ℝ, V) ι p v) =
        -pseudoInner ℝ (σ (ι p)) w → pseudoInner ℝ w (σ (ι p)) = pseudoInner ℝ u v := by
    rw [pseudoInner_neg_left, neg_inj, h.inner_mfderiv, real_pseudoInner_comm w]
    exact Eq.symm
  exact he _ ((congrArg (fun z : TangentSpace 𝓘(ℝ, V) (ι p) ↦
    pseudoInner ℝ z (mfderiv J 𝓘(ℝ, V) ι p v)) hp.symm).trans hW)

end Radial

variable {n : ℕ} [Fact (finrank ℝ F = n + 1)]

/-- Parametrize the round radius-`R` sphere using Mathlib's manifold of unit vectors. -/
@[expose] noncomputable def roundSphere (R : ℝ) (p : Metric.sphere (0 : F) 1) : ℝ × F :=
  (0, R • (p : F))

local notation "I₀" => 𝓘(ℝ, ℝ × F)

omit [FiniteDimensional ℝ F] in
/-- The round immersion sends the spherical derivative to the spatial slice. -/
theorem mfderiv_roundSphere (p : Metric.sphere (0 : F) 1) (u : TangentSpace (𝓡 n) p) :
    mfderiv (𝓡 n) I₀ (roundSphere R) p u =
      ((0, R • mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) p u) : ℝ × F) := by
  let L : F →L[ℝ] ℝ × F := (0 : F →L[ℝ] ℝ).prod (R • ContinuousLinearMap.id ℝ F)
  have he : (roundSphere R : Metric.sphere (0 : F) 1 → ℝ × F) =
      L ∘ Subtype.val := rfl
  rw [he, mfderiv_comp p (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt)
    ((contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero), ContinuousLinearMap.comp_apply,
    mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  rfl

omit [FiniteDimensional ℝ F] in
/-- The radius-`R` sphere in the zero time slice is spacelike. -/
theorem isSpacelikeImmersion_roundSphere (hR : 0 < R) :
    IsSpacelikeImmersion (𝓡 n) I₀ 2 (roundSphere (F := F) R) := by
  refine isSpacelikeImmersion_iff.mpr ⟨?_, fun p u hu ↦ ?_⟩
  · have hc : ContMDiff 𝓘(ℝ, F) I₀ 2 (fun x : F ↦ ((0 : ℝ), R • x)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    exact hc.comp contMDiff_coe_sphere
  · let w := mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) p u
    have hw : w ≠ 0 := fun h ↦ hu ((injective_mvfderiv_subtypeVal_sphere (n := n) p)
      (h.trans (map_zero _).symm))
    rw [mfderiv_roundSphere]
    have he : pseudoInner ℝ ((0, R • w) : ℝ × F) (0, R • w) < 0 := by
      simpa using sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero hR.ne' hw))
    exact he

omit [FiniteDimensional ℝ F] in
/-- Orthogonality to the inward radial velocity in the spacetime metric. -/
theorem roundSphere_normal (p : Metric.sphere (0 : F) 1) (u : TangentSpace (𝓡 n) p) :
    pseudoInner ℝ (((R, 0) : ℝ × F) - roundSphere R p)
      (mfderiv (𝓡 n) I₀ (roundSphere R) p u) = 0 := by
  let w := mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) p u
  have hw : w ∈ (ℝ ∙ (p : F))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := n) p]
    exact ⟨u, rfl⟩
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  unfold w at ho
  rw [mfderiv_roundSphere]
  simp [roundSphere, prodDiff_pseudoInner, real_inner_smul_left, real_inner_smul_right,
    ho]

/-- The spatial sphere has exactly the inward normalization `θ = -n` at velocity
`(R,-R p)`. This tests the initial boundary sign and scale for every radius. -/
theorem roundSphere_normalized (hR : 0 < R) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    (⟨p, (R, -(R • (p : F)))⟩ :
      TotalSpace (ℝ × F) (roundSphere R *ᵖ (TangentSpace I₀ : ℝ × F → Type _))) ∈
        o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two)
          (trivialTangent ℝ (ℝ × F)) := by
  let _ := isLorentzian_prodDiff F
  let _ : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  let k := ((R, -(R • (p : F))) : ℝ × F)
  have he : k = (R, 0) - roundSphere R p := by simp [k, roundSphere]
  have hnorm : ‖(p : F)‖ = 1 := by simp
  have hn : pseudoInner ℝ k k = 0 := by simp [k, norm_smul, hnorm, sq]
  refine (mem_normalizedFutureNullNormals _ _).mpr ⟨isFutureNullNormal_iff.mpr
    ⟨mem_coneStructure_ofField_cone.mpr ⟨⟨hn.ge, ?_⟩, ?_⟩, hn, ?_⟩, ?_⟩
  · exact fun hz ↦ hR.ne' (congrArg Prod.fst hz)
  · have hh : 0 < pseudoInner ℝ k τ := by simpa [k] using hR
    exact hh
  · intro u
    exact (congrArg (fun z : ℝ × F ↦ pseudoInner ℝ z
      (mfderiv (𝓡 n) I₀ (roundSphere R) p u)) he).trans (roundSphere_normal p u)
  · obtain ⟨e, he'⟩ := exists_basis_pseudoInner_eq_neg_one
      (V := TangentSpace (𝓡 n) p) (fun u hu ↦ hi.pseudoInner_metric_neg one_le_two hu)
    have hsum : h.nullExpansion (trivialTangent ℝ (ℝ × F)) p k =
        -(finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
      refine (h.nullExpansion_eq_sum (trivialTangent ℝ (ℝ × F)) e he' k).trans ?_
      have hs (i : Fin (finrank ℝ (TangentSpace (𝓡 n) p))) :
          pseudoInner ℝ (h.shapeTensor (trivialTangent ℝ (ℝ × F)) p (e i) (e i)) k = -1 := by
        have hN := inner_shapeTensor_radial isPseudoLeviCivitaConnection_trivialTangent
          h (q := (R, 0)) (roundSphere_normal (n := n)) (e i) (e i)
        exact (congrArg (fun z : ℝ × F ↦ pseudoInner ℝ
          (h.shapeTensor (trivialTangent ℝ (ℝ × F)) p (e i) (e i)) z) he).trans
            (hN.trans ((he' i i).trans (ite_eq_left rfl)))
      refine (Finset.sum_congr rfl fun i _ ↦ hs i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
      rfl
    exact hsum

omit [FiniteDimensional ℝ F] [Fact (finrank ℝ F = n + 1)] in
/-- The round immersion covers the entire spatial sphere. -/
theorem range_roundSphere (hR : 0 < R) :
    range (roundSphere (F := F) R) = Prod.mk (0 : ℝ) '' Metric.sphere (0 : F) R := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨R • (p : F), by simp [norm_smul, abs_of_pos hR], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hn : ‖x‖ = R := by simpa using hx
    have hu : R⁻¹ • x ∈ Metric.sphere (0 : F) 1 := by
      simp [norm_smul, hn, abs_of_pos hR, hR.ne']
    exact ⟨⟨_, hu⟩, congrArg (Prod.mk (0 : ℝ)) (smul_inv_smul₀ hR.ne' x)⟩

/-- Sharpness of the normalized comparison time for inward normals. The velocity is
expansion-normalized for the actual induced metric, the vertex belongs to the horismos
at time one, and every later point lies in the chronological future. -/
theorem normalized_generator_roundSphere (hR : 0 < R) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let k := ((R, -(R • (p : F))) : ℝ × F)
    let v : TangentBundle I₀ (ℝ × F) := ⟨roundSphere R p, k⟩
    let P := range (roundSphere (F := F) R)
    D.IsPseudoLeviCivitaConnection ∧
      (∀ y : ℝ × F, D.ricci y = 0) ∧
      (⟨p, k⟩ : TotalSpace (ℝ × F) (roundSphere R *ᵖ (TangentSpace I₀ : ℝ × F → Type _))) ∈
        o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) D ∧
      1 ∈ D.geodesicDomain v ∧ D.maximalGeodesic v 1 = (R, 0) ∧
      D.maximalGeodesic v 1 ∈ o.coneStructure.horismosFuture P ∧
      ∀ t : ℝ, 1 < t → t ∈ D.geodesicDomain v ∧
        D.maximalGeodesic v t ∈ o.coneStructure.chronoFuture P := by
  have hn : ‖R • (p : F)‖ = R := by simp [norm_smul, abs_of_pos hR]
  have hray := (inward_sphere_ray hR hn).2
  rw [← range_roundSphere hR] at hray
  exact ⟨isPseudoLeviCivitaConnection_trivialTangent, fun y ↦
    (trivialTangent ℝ (ℝ × F)).ricci_eq_zero_of_curvatureTensor_eq_zero
      (curvatureTensor_trivialTangent y), roundSphere_normalized (n := n) hR p, hray⟩

/-- The hypothesis `f b = 0` of `integral_ricci_le_of_horismos` cannot be dropped. On the
normal ray to a positive-dimensional round sphere, the constant test function gives the
false inequality `0 ≤ -n` at the vertex. All geometric data are those of the flat
Levi-Civita connection, including the expansion of the induced metric. -/
theorem constant_test_roundSphere (hR : 0 < R) (hn : 0 < n) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let h := hi.isIsometricImmersion one_le_two
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let k := ((R, -(R • (p : F))) : ℝ × F)
    let v : TangentBundle I₀ (ℝ × F) := ⟨roundSphere R p, k⟩
    let γ := D.maximalGeodesic v
    let S := Icc (0 : ℝ) 1
    let T := velocityWithin I₀ γ S
    let f : ℝ → ℝ := fun _ ↦ 1
    D.IsPseudoLeviCivitaConnection ∧ finrank ℝ (ℝ × F) = n + 2 ∧
      (𝓡 n).IsInteriorPoint p ∧ (∀ t ∈ S, (I₀).IsInteriorPoint (γ t)) ∧
      D.IsGeodesicOn γ S ∧ o.IsFutureNullNormal (𝓡 n) (roundSphere R) p k ∧ T 0 = v ∧
      γ 1 ∈ o.coneStructure.horismosFuture (range (roundSphere (F := F) R)) ∧
      ContDiffOn ℝ 1 f S ∧ f 1 ≠ 0 ∧
      f 0 ^ 2 * h.nullExpansion D p k +
        (n : ℝ) * (∫ t in (0 : ℝ)..1, derivWithin f S t ^ 2) <
          ∫ t in (0 : ℝ)..1, f t ^ 2 * D.ricci (γ t) (T t).2 (T t).2 := by
  let _ := isLorentzian_prodDiff F
  let _ : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨hlc, hflat, hz, hdom, -, hq, -⟩ := normalized_generator_roundSphere (n := n) hR p
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  obtain ⟨hg, h0⟩ := (trivialTangent ℝ (ℝ × F)).isGeodesicOn_maximalGeodesic_Icc
    zero_lt_one hdom
  refine ⟨hlc, ?_, BoundarylessManifold.isInteriorPoint, fun _ _ ↦
    BoundarylessManifold.isInteriorPoint, hg, hk, h0, hq, contDiffOn_const, one_ne_zero, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, Fact.out (p := finrank ℝ F = n + 1)]
    omega
  · have hneg := hθ.trans_lt (neg_neg_of_pos (by simpa using hn))
    simp [hflat]
    refine lt_of_lt_of_eq hneg ?_
    exact (intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume) (E := ℝ)).symm

/-- Strict negativity of the expansion is needed even at zero Ricci curvature.
In one spatial dimension the two-point sphere has zero expansion. Its vertex is
still on the horismos at affine time one, whereas Lean's quotient gives zero. -/
theorem zero_expansion_roundSphere [Fact (finrank ℝ F = 0 + 1)]
    (hR : 0 < R) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := 0) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let h := hi.isIsometricImmersion one_le_two
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let k := ((R, -(R • (p : F))) : ℝ × F)
    let v : TangentBundle I₀ (ℝ × F) := ⟨roundSphere R p, k⟩
    let γ := D.maximalGeodesic v
    let S := Icc (0 : ℝ) 1
    let T := velocityWithin I₀ γ S
    D.IsPseudoLeviCivitaConnection ∧ finrank ℝ (ℝ × F) = 0 + 2 ∧
      (𝓡 0).IsInteriorPoint p ∧ (∀ t ∈ S, (I₀).IsInteriorPoint (γ t)) ∧
      D.IsGeodesicOn γ S ∧ o.IsFutureNullNormal (𝓡 0) (roundSphere R) p k ∧ T 0 = v ∧
      γ 1 ∈ o.coneStructure.horismosFuture (range (roundSphere (F := F) R)) ∧
      (∀ y : ℝ × F, D.ricci y = 0) ∧ h.nullExpansion D p k = 0 ∧
      -(0 : ℝ) / h.nullExpansion D p k < 1 := by
  let _ := isLorentzian_prodDiff F
  let _ : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let hi := isSpacelikeImmersion_roundSphere (F := F) (n := 0) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨hlc, hflat, hz, hdom, -, hq, -⟩ := normalized_generator_roundSphere (n := 0) hR p
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  obtain ⟨hg, h0⟩ := (trivialTangent ℝ (ℝ × F)).isGeodesicOn_maximalGeodesic_Icc
    zero_lt_one hdom
  refine ⟨hlc, ?_, BoundarylessManifold.isInteriorPoint, fun _ _ ↦
    BoundarylessManifold.isInteriorPoint, hg, hk, h0, hq, hflat, ?_, by simp⟩
  · rw [Module.finrank_prod, Module.finrank_self, Fact.out (p := finrank ℝ F = 0 + 1)]
  · simpa using hθ

/-- Beyond the vertex the same null normal is in the chronological future.
The linear test now violates both the weighted estimate and the affine bound. -/
theorem beyond_vertex_roundSphere (hR : 0 < R) (hn : 0 < n) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let h := hi.isIsometricImmersion one_le_two
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let k := ((R, -(R • (p : F))) : ℝ × F)
    let v : TangentBundle I₀ (ℝ × F) := ⟨roundSphere R p, k⟩
    let γ := D.maximalGeodesic v
    let S := Icc (0 : ℝ) 2
    let T := velocityWithin I₀ γ S
    let f : ℝ → ℝ := fun t ↦ 1 - t / 2
    D.IsPseudoLeviCivitaConnection ∧ finrank ℝ (ℝ × F) = n + 2 ∧
      (𝓡 n).IsInteriorPoint p ∧ (∀ t ∈ S, (I₀).IsInteriorPoint (γ t)) ∧
      D.IsGeodesicOn γ S ∧ o.IsFutureNullNormal (𝓡 n) (roundSphere R) p k ∧ T 0 = v ∧
      γ 2 ∉ o.coneStructure.horismosFuture (range (roundSphere (F := F) R)) ∧
      ContDiffOn ℝ 1 f S ∧ f 2 = 0 ∧ (∀ y : ℝ × F, D.ricci y = 0) ∧
      h.nullExpansion D p k < 0 ∧ -(n : ℝ) / h.nullExpansion D p k < 2 ∧
      f 0 ^ 2 * h.nullExpansion D p k +
        (n : ℝ) * (∫ t in (0 : ℝ)..2, derivWithin f S t ^ 2) <
          ∫ t in (0 : ℝ)..2, f t ^ 2 * D.ricci (γ t) (T t).2 (T t).2 := by
  let _ := isLorentzian_prodDiff F
  let _ : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨hlc, hflat, hz, -, -, -, hafter⟩ := normalized_generator_roundSphere (n := n) hR p
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  obtain ⟨hdom, hq⟩ := hafter 2 one_lt_two
  obtain ⟨hg, h0⟩ := (trivialTangent ℝ (ℝ × F)).isGeodesicOn_maximalGeodesic_Icc
    zero_lt_two hdom
  have he : (hi.isIsometricImmersion one_le_two).nullExpansion (trivialTangent ℝ (ℝ × F)) p
      (R, -(R • (p : F))) = -(n : ℝ) := by simpa using hθ
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨hlc, ?_, BoundarylessManifold.isInteriorPoint, fun _ _ ↦
    BoundarylessManifold.isInteriorPoint, hg, hk, h0, fun hh ↦ hh.2 hq, by fun_prop,
    by norm_num, hflat, he.trans_lt (neg_neg_of_pos hn'), ?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, Fact.out (p := finrank ℝ F = n + 1)]
    omega
  · rw [he, div_self (neg_ne_zero.mpr hn'.ne')]
    exact one_lt_two
  · rw [integral_sq_derivWithin_one_sub_div zero_lt_two, he]
    let D := trivialTangent ℝ (ℝ × F)
    let γ := D.maximalGeodesic ⟨roundSphere R p, (R, -(R • (p : F)))⟩
    let T := velocityWithin I₀ γ (Icc 0 2)
    have hzero : (∫ t in (0 : ℝ)..2, (1 - t / 2) ^ 2 *
        D.ricci (γ t) (T t).2 (T t).2) = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_)
        intervalIntegral.integral_zero
      have hh : D.ricci (γ t) = 0 := hflat _
      rw [hh]
      exact mul_zero _
    refine lt_of_lt_of_eq ?_ hzero.symm
    norm_num
    linarith

/-- A parallel unit timelike field scaled by `a * t * (1 - t)` has index `a² / 3`
and is orthogonal to the ray exactly when `a = 0`. Both endpoints vanish, yet no
timelike variation from the sphere ends at the vertex. -/
theorem index_fields_roundSphere (hR : 0 < R) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let h := hi.isIsometricImmersion one_le_two
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let k := ((R, -(R • (p : F))) : ℝ × F)
    let v : TangentBundle I₀ (ℝ × F) := ⟨roundSphere R p, k⟩
    let γ := D.maximalGeodesic v
    let S := Icc (0 : ℝ) 1
    let T := velocityWithin I₀ γ S
    D.IsPseudoLeviCivitaConnection ∧ finrank ℝ (ℝ × F) = n + 2 ∧
      (𝓡 n).IsInteriorPoint p ∧ (∀ t ∈ S, (I₀).IsInteriorPoint (γ t)) ∧
      D.IsGeodesicOn γ S ∧ o.IsFutureNullNormal (𝓡 n) (roundSphere R) p k ∧ T 0 = v ∧
      γ 1 ∈ o.coneStructure.horismosFuture (range (roundSphere (F := F) R)) ∧
      (¬∃ X : ℝ → ℝ → ℝ × F, ∀ᶠ r in 𝓝[≠] (0 : ℝ),
        X r 0 ∈ range (roundSphere R) ∧ X r 1 = γ 1 ∧
          o.coneStructure.IsTimelikeCurveOn (X r) S) ∧
      ∀ a : ℝ, ∃ V : ∀ t, TangentSpace I₀ (γ t),
        ContMDiffOn 𝓘(ℝ) (I₀).tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I₀ (ℝ × F))) S ∧
        (⟨γ 0, V 0⟩ : TangentBundle I₀ (ℝ × F)) =
          ⟨roundSphere R p, mfderiv (𝓡 n) I₀ (roundSphere R) p 0⟩ ∧ V 1 = 0 ∧
        ((∀ t ∈ S, pseudoInner ℝ (V t) (T t).2 = 0) ↔ a = 0) ∧
        h.submanifoldIndexForm D p k γ 0 1 0 0 V V = a ^ 2 / 3 := by
  let _ := isLorentzian_prodDiff F
  let _ : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨hlc, -, hz, hdom, -, hq, -⟩ := normalized_generator_roundSphere (n := n) hR p
  obtain ⟨hk, -⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  obtain ⟨hg, h0⟩ := (trivialTangent ℝ (ℝ × F)).isGeodesicOn_maximalGeodesic_Icc
    zero_lt_one hdom
  refine ⟨hlc, ?_, BoundarylessManifold.isInteriorPoint, fun _ _ ↦
    BoundarylessManifold.isInteriorPoint, hg, hk, h0, hq, ?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, Fact.out (p := finrank ℝ F = n + 1)]
    omega
  · rintro ⟨X, hX⟩
    exact hq.2 (Manifold.ConeStructure.mem_chronoFuture_of_timelike_variation zero_lt_one hX)
  intro a
  let D := trivialTangent ℝ (ℝ × F)
  let k := ((R, -(R • (p : F))) : ℝ × F)
  let γ := D.maximalGeodesic ⟨roundSphere R p, k⟩
  let S := Icc (0 : ℝ) 1
  let T := velocityWithin I₀ γ S
  have hm := hlc.isPseudoMetricCompatible
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hc : ContMDiffOn 𝓘(ℝ) I₀ 1 γ S := hg.contMDiffOn_one hu
  have hstart : (0 : ℝ) ∈ S := left_mem_Icc.mpr zero_le_one
  obtain ⟨Z, hZ, hz⟩ := D.exists_isParallelOn ordConnected_Icc hc hstart
    (τ : TangentSpace I₀ (γ 0))
  have hz1 (t : ℝ) (ht : t ∈ S) : pseudoInner ℝ (Z t) (Z t) = 1 := by
    rw [hm.inner_eq_of_isParallelOn ordConnected_Icc hZ hZ hstart ht, hz]
    exact (by simp : pseudoInner ℝ τ τ = 1)
  have hzt (t : ℝ) (ht : t ∈ S) : pseudoInner ℝ (Z t) (T t).2 ≠ 0 := by
    rw [hm.inner_eq_of_isParallelOn ordConnected_Icc hZ hg.isParallelOn_velocityWithin hstart ht]
    have htimelike : IsTimelike (Z 0) := zero_lt_one.trans_eq (hz1 0 hstart).symm
    apply htimelike.inner_ne_zero (coindex_eq_one _)
    exact (congrArg (fun z : TangentBundle I₀ (ℝ × F) ↦ IsCausal z.2) h0).mpr
      ⟨hk.pseudoInner_self.ge, hk.ne_zero⟩
  let f : ℝ → ℝ := fun t ↦ a * t * (1 - t)
  have hpair (t : ℝ) : pseudoInner ℝ (f t • Z t) (T t).2 =
      f t * pseudoInner ℝ (Z t) (T t).2 := real_pseudoInner_smul_left ..
  refine ⟨fun t ↦ f t • Z t, ?_, ?_, by simp [f], ?_, ?_⟩
  · have hreg : ContMDiffOn 𝓘(ℝ) (I₀).tangent 1
        (fun t ↦ (⟨γ t, Z t⟩ : TangentBundle I₀ (ℝ × F))) S := by
      simpa using hZ.contMDiffOn (r := 0) ordConnected_Icc (by simpa using hc)
    intro t ht
    have hf : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) 1 f S t :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr (by unfold f; fun_prop)
    exact hf.smul_section_along (hreg t ht)
  · simp only [f, mul_zero, zero_mul, zero_smul, map_zero]
    exact congrArg (fun z : TangentBundle I₀ (ℝ × F) ↦
      (⟨z.proj, 0⟩ : TangentBundle I₀ (ℝ × F))) h0
  · constructor
    · intro h
      have ht : (1 / 2 : ℝ) ∈ S := by norm_num [S]
      have hmid : pseudoInner ℝ (f (1/2) • Z (1/2)) (T (1/2)).2 = 0 := h _ ht
      rw [hpair] at hmid
      have he := (mul_eq_zero.mp hmid).resolve_right (hzt _ ht)
      unfold f at he
      linarith
    · rintro rfl
      intro t _
      have hzero : pseudoInner ℝ (f t • Z t) (T t).2 = 0 := by
        rw [hpair]
        simp [f]
      exact hzero
  · have hd (t : ℝ) : HasDerivAt f (a * (1 - 2 * t)) t := by
      convert (((hasDerivAt_id' t).const_mul a).mul
        ((hasDerivAt_id' t).const_sub 1)) using 1
      ring
    suffices (hi.isIsometricImmersion one_le_two).submanifoldIndexForm D p k γ 0 1 0 0
        (fun t ↦ f t • Z t) (fun t ↦ f t • Z t) = a ^ 2 / 3 from this
    unfold IsIsometricImmersion.submanifoldIndexForm
    rw [map_zero, sub_zero, indexForm, uIcc_of_le zero_le_one]
    trans ∫ t in (0 : ℝ)..1, (a * (1 - 2 * t)) ^ 2
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hflat : D.curvatureTensor (γ t) (Z t) (T t).2 (T t).2 = 0 := by
        unfold D
        rw [curvatureTensor_trivialTangent]
        rfl
      rw [indexFormIntegrand_smul_parallel ht (hu t ht) hZ
        (hd t).differentiableAt.differentiableWithinAt, hz1 t ht,
        (hd t).hasDerivWithinAt.derivWithin (hu t ht), hflat, mul_one]
      have hzero : pseudoInner ℝ (0 : TangentSpace I₀ (γ t)) (Z t) = 0 := pseudoInner_zero_left _
      rw [hzero, mul_zero, sub_zero]
    · let g : ℝ → ℝ := fun t ↦ a ^ 2 * (2 * t - 1) ^ 3 / 6
      have hd' (t : ℝ) : HasDerivAt g ((a * (1 - 2 * t)) ^ 2) t := by
        convert ((((((hasDerivAt_id' t).const_mul 2).sub_const 1).pow 3).const_mul
          (a ^ 2)).div_const 6) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd' t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      unfold g
      ring

/-- Reparametrizing the inward null ray by `1 - exp (-t)` leaves the initial
velocity unchanged and all positive times on the horismos. At time two the
comparison fails even though the curve is smooth, future null and Ricci flat. -/
theorem nonaffine_roundSphere (hR : 0 < R) (hn : 0 < n) (p : Metric.sphere (0 : F) 1) :
    letI := isLorentzian_prodDiff F
    letI : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
      by unfold tangentPseudoInnerProductSpace; infer_instance
    let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let h := hi.isIsometricImmersion one_le_two
    let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
    let D := trivialTangent ℝ (ℝ × F)
    let k := ((R, -(R • (p : F))) : ℝ × F)
    let v : TangentBundle I₀ (ℝ × F) := ⟨roundSphere R p, k⟩
    let γ := fun t : ℝ ↦ roundSphere R p + (1 - Real.exp (-t)) • k
    let S := Icc (0 : ℝ) 2
    D.IsPseudoLeviCivitaConnection ∧ finrank ℝ (ℝ × F) = n + 2 ∧
      (𝓡 n).IsInteriorPoint p ∧ (∀ t ∈ S, (I₀).IsInteriorPoint (γ t)) ∧
      ContDiff ℝ ω γ ∧ o.IsFutureNullNormal (𝓡 n) (roundSphere R) p k ∧
      velocityWithin I₀ γ S 0 = v ∧
      (∀ t, IsFutureCausal τ (deriv γ t) ∧ IsNull (deriv γ t)) ∧
      (∀ t : ℝ, 0 < t → γ t ∈ o.coneStructure.horismosFuture (range (roundSphere (F := F) R))) ∧
      (∀ y : ℝ × F, D.ricci y = 0) ∧ h.nullExpansion D p k < 0 ∧
      -(n : ℝ) / h.nullExpansion D p k < 2 ∧ ¬D.IsGeodesicOn γ S := by
  let _ := isLorentzian_prodDiff F
  let _ : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F) (TangentSpace I₀ : ℝ × F → Type _) :=
    by unfold tangentPseudoInnerProductSpace; infer_instance
  let hi := isSpacelikeImmersion_roundSphere (F := F) (n := n) hR
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let D := trivialTangent ℝ (ℝ × F)
  let x := R • (p : F)
  let k := ((R, -x) : ℝ × F)
  let γ := fun t : ℝ ↦ roundSphere R p + (1 - Real.exp (-t)) • k
  let S := Icc (0 : ℝ) 2
  obtain ⟨hlc, hflat, hz, -, -, -, hafter⟩ := normalized_generator_roundSphere (n := n) hR p
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  have he : (hi.isIsometricImmersion one_le_two).nullExpansion D p k = -(n : ℝ) := by
    simpa using hθ
  have hn' : 0 < (n : ℝ) := by positivity
  have hdim : finrank ℝ (ℝ × F) = n + 2 := by
    rw [Module.finrank_prod, Module.finrank_self, Fact.out (p := finrank ℝ F = n + 1)]
    omega
  have hx : ‖x‖ = R := by simp [x, norm_smul, hR.le]
  have hco : PseudoInnerProductSpace.coindex (ℝ × F) = 1 := by rw [coindex_prodDiff]; simp
  have hd (t : ℝ) : HasDerivAt γ (Real.exp (-t) • k) t := by
    convert (hasDerivAt_const t (roundSphere R p)).add
      (((hasDerivAt_id' t).neg.exp.const_sub 1).smul_const k) using 1
    simp
  have h0 : velocityWithin I₀ γ S 0 = ⟨roundSphere R p, k⟩ := by
    rw [velocityWithin_model_space, (hd 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_two 0 (left_mem_Icc.mpr zero_le_two))]
    have heq : γ 0 = roundSphere R p := by simp [γ]
    rw [neg_zero, Real.exp_zero, one_smul]
    exact congrArg (fun y : ℝ × F ↦ (⟨y, k⟩ : TangentBundle I₀ (ℝ × F))) heq
  have hf (a : ℝ) (ha : 0 < a) : IsFutureCausal τ (a • k) ∧ IsNull (a • k) := by
    have hz : pseudoInner ℝ (a • k) (a • k) = 0 := by
      rw [real_pseudoInner_smul_left, pseudoInner_smul_right]
      simp [k, hx, sq]
    have hnz : a • k ≠ 0 := smul_ne_zero ha.ne' (fun h ↦ hR.ne' (congrArg Prod.fst h))
    exact ⟨⟨⟨hz.ge, hnz⟩, by simpa [k] using mul_pos ha hR⟩, hz, hnz⟩
  let o := ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ time_timelike
  have hq (t : ℝ) (ht : 0 < t) :
      γ t ∈ o.coneStructure.horismosFuture (range (roundSphere (F := F) R)) := by
    have ht' : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    constructor
    · refine ⟨roundSphere R p, ⟨p, rfl⟩,
        (causalLE_ofField_const_iff hco time_timelike).mpr (.inr ?_)⟩
      unfold γ
      rw [add_sub_cancel_left]
      exact (hf _ ht').1
    · rw [range_roundSphere hR]
      rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      have hh := ((chronoLT_ofField_const_iff hco time_timelike).mp h).1
      have heq : γ t - (0, y) =
          ((1 - Real.exp (-t)) * R, Real.exp (-t) • x - y) := by
        ext <;> simp [γ, roundSphere, k, x, sub_smul]
        ring
      rw [heq] at hh
      unfold IsTimelike at hh
      simp only [prodDiff_pseudoInner, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hh
      have hle := norm_sub_norm_le y (Real.exp (-t) • x)
      rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hx,
        (by simpa using hy : ‖y‖ = R)] at hle
      have hle' : (1 - Real.exp (-t)) * R ≤ ‖Real.exp (-t) • x - y‖ := by linarith
      exact (sub_nonpos.mpr (pow_le_pow_left₀ (mul_pos ht' hR).le hle' 2)).not_gt hh
  have hneg := he.trans_lt (neg_neg_of_pos hn')
  have hgt : -(n : ℝ) / (hi.isIsometricImmersion one_le_two).nullExpansion D p k < 2 := by
    rw [he, div_self (neg_ne_zero.mpr hn'.ne')]
    exact one_lt_two
  refine ⟨hlc, hdim, BoundarylessManifold.isInteriorPoint, fun _ _ ↦
    BoundarylessManifold.isInteriorPoint, by fun_prop, hk, h0, fun t ↦ ?_, hq, hflat, hneg,
    hgt, fun hg ↦ ?_⟩
  · rw [(hd t).deriv]
    exact hf _ (Real.exp_pos _)
  · have hγ := hg.eqOn_maximalGeodesic isPreconnected_Icc
      (left_mem_Icc.mpr zero_le_two) (right_mem_Icc.mpr zero_le_two)
    rw [h0] at hγ
    apply (hq 2 zero_lt_two).2
    exact (congrArg (fun y ↦ y ∈ o.coneStructure.chronoFuture (range (roundSphere R))) hγ).mpr
      (hafter 2 one_lt_two).2

end Counterexample.NullIndex
