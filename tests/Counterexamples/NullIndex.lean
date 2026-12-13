/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalGenerator
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex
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

open Bundle Set CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open PseudoRiemannian.TimeOrientation
open scoped Manifold ContDiff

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
    (h : IsIsometricImmersion J 𝓘(ℝ, V) 2 ι) {q : V}
    (hn : ∀ y u, pseudoInner ℝ (q - ι y) (mfderiv J 𝓘(ℝ, V) ι y u) = 0)
    {p : N} (u v : TangentSpace J p) :
    pseudoInner ℝ (h.shapeTensor (trivialTangent ℝ V) p u v) (q - ι p) =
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
  have hD (x : V) (w : TangentSpace 𝓘(ℝ, V) x) :
      trivialTangent ℝ V σ x w = -w := by
    rw [trivialTangent_apply]
    have he : (fun y ↦ fromTangentSpace (𝕜 := ℝ) y (σ y)) = fun y ↦ q - y := rfl
    rw [he, fderiv_const_sub, fderiv_fun_id]
    rfl
  have hW := h.inner_pullback_normal isPseudoMetricCompatible_trivialTangent
    (ξ := fun y ↦ σ (ι y)) hσ
    (hd.pullback_section (f := h.toContMDiffMap) (σ := σ) (x := p)
      ((h.contMDiff p).mdifferentiableAt two_ne_zero)) u v
  have hpb := (trivialTangent ℝ V).pullback_apply_section h.toContMDiffMap
    (x := p) (σ := σ) hd
  have hp : (trivialTangent ℝ V).pullback h.toContMDiffMap (fun y ↦ σ (ι y)) p u =
      -mfderiv J 𝓘(ℝ, V) ι p u :=
    (DFunLike.congr_fun hpb u).trans (hD (ι p) _)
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
        have hN := inner_shapeTensor_radial h (q := (R, 0))
          (roundSphere_normal (n := n)) (e i) (e i)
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

end Counterexample.NullIndex
