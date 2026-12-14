/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CausalCompactness
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.GeodesicEscape
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullGenerator
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Horismos

/-!
# The Penrose singularity theorem

In a connected spacetime with a noncompact Cauchy hypersurface, every nonempty compact
source has noncompact future horismos. The normalized future null normals of a trapped
surface form a compact family even for a non-Hausdorff parameter manifold. If they all entered
the chronological future, the geodesic spray would sweep out a compact set up to first entry.
Thus some normal generates the horismos throughout its maximal forward domain. This part of
the argument needs no curvature condition.

For a compact source in a globally hyperbolic spacetime the causal future is closed,
so its boundary equals the future horismos. Null convergence on this boundary alone
bounds the forward lifetime by one after normalization to initial expansion minus the
surface dimension. The right endpoint is excluded. The tangent lift escapes compact sets
and the geodesic eventually leaves the causal past of every compact set
(`PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier`).
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PseudoRiemannian.TimeOrientation

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : N → M} {o : TimeOrientation I M} {p q : M}

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "C" => TimeOrientation.coneStructure o

/-- At every interior preimage of a source point causally related to a distinct
event outside the chronological future of the source, there is a normal generator
to that event. Differentiability at that preimage suffices. -/
theorem exists_normal_expAt_of_notMem_chronoFuture [IsManifold J 1 N] {x : N}
    (hi : MDifferentiableAt J I ι x) (hx : J.IsInteriorPoint x)
    {P : Set M} (hP : ∀ᶠ z in 𝓝 x, ι z ∈ P)
    (hc : (C).CausalLE (ι x) q) (hn : q ∉ (C).chronoFuture P) (hne : ι x ≠ q) :
    ∃ k : TangentSpace I (ι x), o.IsFutureNullNormal J ι x k ∧
      k ∈ (Dg).expDomainAt (ι x) ∧ (Dg).expAt (ι x) k = q := by
  have hh : (C).Horismos (ι x) q := ⟨hc, fun h ↦ hn ⟨_, hP.self_of_nhds, h⟩⟩
  obtain ⟨k, hk, hnull, hd, he⟩ := exists_null_expAt_of_horismos hh hne
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc (v := ⟨ι x, k⟩) zero_lt_one hd
  refine ⟨k, ?_, hd, he⟩
  exact isFutureNullNormal_of_notMem_chronoFuture
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hi hx hP
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hg hk hnull h0
    ((congrArg (· ∉ (C).chronoFuture P) he).mpr hn)

variable [IsManifold J 2 N]

/-- Every event on the future horismos off the immersed source is reached
normally by a maximal null geodesic. -/
theorem exists_normal_maximalGeodesic_of_mem_horismosFuture
    (hi : IsSpacelikeImmersion J I 2 ι) [BoundarylessManifold J N]
    (hq : q ∈ (C).horismosFuture (range ι)) (hne : q ∉ range ι) :
    ∃ (x : N) (k : TangentSpace I (ι x)) (b : ℝ),
      o.IsFutureNullNormal J ι x k ∧ 0 < b ∧ b ∈ (Dg).geodesicDomain ⟨ι x, k⟩ ∧
        (Dg).maximalGeodesic ⟨ι x, k⟩ b = q := by
  obtain ⟨_, ⟨x, rfl⟩, hc⟩ := hq.1
  obtain ⟨k, hk, hd, he⟩ := exists_normal_expAt_of_notMem_chronoFuture
    ((hi.contMDiff x).mdifferentiableAt two_ne_zero) BoundarylessManifold.isInteriorPoint
    (P := range ι) (Eventually.of_forall fun z ↦ ⟨z, rfl⟩) hc hq.2 (fun h ↦ hne ⟨x, h⟩)
  exact ⟨x, k, 1, hk, zero_lt_one, hd, he⟩

variable [FiniteDimensional ℝ F]

/-- For a trapped surface the same generator can be parametrized by the normal
whose initial expansion is minus the dimension of the surface. -/
theorem exists_normalized_generator_of_mem_horismosFuture
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hq : q ∈ (C).horismosFuture (range ι)) (hne : q ∉ range ι) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      ∃ b : ℝ, 0 < b ∧ b ∈ (Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∧
        (Dg).maximalGeodesic ⟨ι z.proj, z.2⟩ b = q := by
  let _ := hP.boundarylessManifold
  obtain ⟨x, k, b, hk, hb, hdom, he⟩ :=
    exists_normal_maximalGeodesic_of_mem_horismosFuture hi hq hne
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨z, hz, t, ht, hdom', he'⟩ := hP.exists_normalized_generator hi hk hb hdom
  exact ⟨z, hz, t, ht, hdom', he'.trans he⟩

/-- A noncompact future horismos of a trapped surface contains a whole maximal
forward normal geodesic. No curvature, Cauchy or completeness hypothesis is needed.
If every normal entered the chronological future, compactness of the normal data
would make the union of all their initial segments up to entry compact. -/
theorem exists_normalizedFutureNullNormal_mapsTo_horismosFuture
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hnc : ¬ IsCompact ((C).horismosFuture (range ι))) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      MapsTo ((Dg).maximalGeodesic ⟨ι z.proj, z.2⟩)
        ((Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∩ Ici 0) ((C).horismosFuture (range ι)) := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  let K := o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
  let L : Set (TangentBundle I M) := Pullback.lift ι '' K
  let A := (TotalSpace.proj : TangentBundle I M → M) ⁻¹' ((C).chronoFuture (range ι))ᶜ
  have hK : IsCompact K := hP.isCompact_normalizedFutureNullNormals hi
  have hL : IsCompact L := hK.image (Pullback.continuous_lift E (TangentSpace I) ι)
  have hc := FiberBundle.continuous_proj E (TangentSpace I : M → Type _)
  have ho := (C).isOpen_chronoFuture (range ι)
  have hA : IsClosed A := ho.isClosed_compl.preimage hc
  have hγ (v : TangentBundle I M) (hv : v ∈ L) :
      (C).IsCausalCurveOn ((Dg).maximalGeodesic v) ((Dg).geodesicDomain v) := by
    obtain ⟨z, hz, rfl⟩ := hv
    exact (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).isCausalCurveOn_maximalGeodesic
      ((mem_normalizedFutureNullNormals _ _).mp hz).1.mem_cone
  have hJ (v : TangentBundle I M) (hv : v ∈ L) {t : ℝ} (hd : t ∈ (Dg).geodesicDomain v)
      (ht : 0 ≤ t) : (Dg).maximalGeodesic v t ∈ (C).causalFuture (range ι) := by
    have hr := (hγ v hv).causalLE_of_le ((Dg).zero_mem_geodesicDomain v) hd ht
    rw [maximalGeodesic_zero] at hr
    obtain ⟨z, -, rfl⟩ := hv
    exact ⟨_, ⟨z.proj, rfl⟩, hr⟩
  by_contra hn
  have hex (v : TangentBundle I M) (hv : v ∈ L) :
      ∃ t ∈ (Dg).geodesicDomain v, 0 ≤ t ∧ maximalIntegralCurve (Dg).geodesicSpray v t ∉ A := by
    by_contra! hstay
    apply hn
    obtain ⟨z, hz, rfl⟩ := hv
    exact ⟨z, hz, fun t ht ↦ ⟨hJ _ (mem_image_of_mem _ hz) ht.1 ht.2, hstay t ht.1 ht.2⟩⟩
  have hR := isCompact_image_maximalIntegralCurve_of_forall_exit
    (Dg).contMDiff_geodesicSpray_one (isTangentToBoundary_of_boundaryless _) hL hA hex
  apply hnc
  refine Eq.mp (congrArg IsCompact ?_) ((hP.isCompact_range.diff ho).union (hR.image hc))
  apply Subset.antisymm
  · rintro y (⟨hy, hn⟩ | ⟨_, ⟨⟨t, v⟩, ⟨⟨ht, hv⟩, hd, hs⟩, rfl⟩, rfl⟩)
    · exact ⟨⟨_, hy, (C).causalLE_refl _⟩, hn⟩
    · exact ⟨hJ v hv hd ht, hs (right_mem_Icc.mpr ht)⟩
  intro y hy
  by_cases h : y ∈ range ι
  · exact Or.inl ⟨h, hy.2⟩
  obtain ⟨z, hz, t, ht, hd, rfl⟩ :=
    exists_normalized_generator_of_mem_horismosFuture hP hi hy h
  let v : TangentBundle I M := Pullback.lift ι z
  have hv : v ∈ L := mem_image_of_mem _ hz
  refine Or.inr ⟨_, ⟨(t, v), ⟨⟨ht.le, hv⟩, hd, ?_⟩, rfl⟩, rfl⟩
  intro s hs
  have hdom := ((Dg).ordConnected_geodesicDomain v).out
    ((Dg).zero_mem_geodesicDomain v) hd hs
  rintro ⟨x, hx, hxs⟩
  exact hy.2 ⟨x, hx, hxs.trans_causalLE o.isCausallyPlain_coneStructure
    ((hγ v hv).causalLE_of_le hdom hd hs.2)⟩

/-- A normalized generator staying on the horismos cannot reach time one if
null convergence holds there. Otherwise its open domain would include a later time. -/
theorem notMem_expDomain_of_mapsTo_horismosFuture
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))}
    (hz : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
          z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg)
    (hγ : MapsTo ((Dg).maximalGeodesic ⟨ι z.proj, z.2⟩)
      ((Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∩ Ici 0) ((C).horismosFuture (range ι)))
    (hRic : ∀ y ∈ (C).horismosFuture (range ι), NonnegOnNullCone ((Dg).ricci y)) :
    (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  intro hd
  have h1 : (1 : ℝ) ∈ (Dg).geodesicDomain v := hd
  obtain ⟨b, hb, ht⟩ := ((((Dg).isOpen_geodesicDomain v).eventually_mem h1).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin |>.exists
  have hlt : 1 < b := ht
  apply hlt.not_ge
  refine affine_time_le_one_of_nonnegOnNullCone hP hi hz hb
    (hγ ⟨hb, zero_le_one.trans hlt.le⟩) fun t h ↦ hRic _ (hγ ⟨?_, h.1.le⟩)
  exact ((Dg).ordConnected_geodesicDomain v).out ((Dg).zero_mem_geodesicDomain v) hb
    (Ioo_subset_Icc_self h)

/-- Under null convergence the entire future horismos is compact if the
normalized null normals exist up to affine time one. No causality assumption
or completeness away from those segments enters. -/
theorem isCompact_horismosFuture_of_normalizedFutureNullNormals_subset_expDomain
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hRic : NullConvergence I M)
    (hd : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
          Pullback.lift ι '' o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
            ⊆ (Dg).expDomain) :
    IsCompact ((C).horismosFuture (range ι)) := by
  by_contra hn
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi hn
  exact notMem_expDomain_of_mapsTo_horismosFuture hP hi hz hγ (fun y _ ↦ hRic y)
    (hd (mem_image_of_mem _ hz))

section Incompleteness

variable [PreconnectedSpace M] {S : Set M}

/-- The future horismos of any nonempty compact source is noncompact if a
Cauchy hypersurface is noncompact. The source need not be a submanifold. -/
theorem not_isCompact_horismosFuture (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    {A : Set M} (hne : A.Nonempty) (hA : IsCompact A) :
    ¬ IsCompact (o.coneStructure.horismosFuture A) := by
  intro hE
  have : SigmaCompactSpace M := (Dg).sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hGH := hS.isGloballyHyperbolic o.isContinuous_coneStructure.toIsProper
    o.isCausallyPlain_coneStructure
  have hJ := hGH.isCausallySimple.isClosed_causalFuture hA
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone 1
  apply hnc
  exact hS.isCompact_of_isFutureTrapped T.contMDiff (isTangentToBoundary_of_boundaryless _)
    (fun x ↦ o.timecone_subset_timelike _ (hT x)) hne hA
    (closure_minimal (o.coneStructure.chronoFuture_subset_causalFuture _) hJ) hE.closure

/-- Even completeness restricted to normalized trapped normals up to time one
is incompatible with a noncompact Cauchy hypersurface under null convergence. -/
theorem exists_normalizedFutureNullNormal_notMem_expDomain
    (hS : (C).IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hRic : NullConvergence I M) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi
    (o.not_isCompact_horismosFuture hS hnc hP.nonempty_range hP.isCompact_range)
  exact ⟨z, hz, notMem_expDomain_of_mapsTo_horismosFuture hP hi hz hγ (fun y _ ↦ hRic y)⟩

/-- Some future null normal to the trapped surface fails to reach affine time one. -/
theorem exists_futureNullNormal_notMem_expDomain (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hRic : NullConvergence I M) :
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (⟨ι x, k⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  have hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨z, hz, hd⟩ :=
    exists_normalizedFutureNullNormal_notMem_expDomain hS hnc hP hi hRic
  exact ⟨z.proj, z.2, ((mem_normalizedFutureNullNormals _ _).mp hz).1, hd⟩

/-- **Quantitative Penrose theorem.** Normalize the initial expansion to minus the
dimension of the immersed surface. Null convergence on the boundary of its causal
future suffices. Some normal generates this boundary for its whole forward
affine lifetime at most one. Its tangent lift escapes every compact set at that endpoint.
The geodesic itself eventually leaves the causal past of every compact set. -/
theorem exists_futureNullNormal_generating_frontier (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((Dg).ricci y)) :
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k = -(Module.finrank ℝ F : ℝ) ∧
      ∃ b ∈ Ioc (0 : ℝ) 1, (Dg).geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
        MapsTo ((Dg).maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
          (frontier (o.coneStructure.causalFuture (range ι))) ∧
        Tendsto (velocity I ((Dg).maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
          (cocompact (TangentBundle I M)) ∧
        ∀ K : Set M, IsCompact K →
          ∀ᶠ t in 𝓝[<] b, (Dg).maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  let hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : SigmaCompactSpace M := (Dg).sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc := o.isContinuous_coneStructure.toIsProper
  have hGH := hS.isGloballyHyperbolic hc o.isCausallyPlain_coneStructure
  have hfront := o.coneStructure.horismosFuture_eq_frontier o.isCausallyPlain_coneStructure
    hc.mem_closure_chronoPast (hGH.isCausallySimple.isClosed_causalFuture hP.isCompact_range)
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi
    (o.not_isCompact_horismosFuture hS hnc hP.nonempty_range hP.isCompact_range)
  rw [← hfront] at hRic
  have hd := notMem_expDomain_of_mapsTo_horismosFuture hP hi hz hγ hRic
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  obtain ⟨b, hb, he, hlim⟩ :=
    (Dg).exists_geodesicDomain_endpoint_of_notMem (v := v) zero_lt_one hd
  refine ⟨z.proj, z.2, hk, hθ, b, hb, he, ?_, hlim, fun K hK ↦ ?_⟩
  · rw [← he, ← hfront]
    exact hγ
  refine hGH.eventually_notMem_causalPast_of_geodesic hb.1 he ?_ hK
  exact ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).isCausalCurveOn_maximalGeodesic
    (o := o) (v := v) hk.mem_cone).mono (he ▸ inter_subset_left) ordConnected_Ico

/-- Global null convergence gives a finite forward interval with escape in the tangent
bundle and escape from the causal past of every compact set. -/
theorem exists_futureNullNormal_finite_endpoint (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hRic : NullConvergence I M) :
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k = -(Module.finrank ℝ F : ℝ) ∧
      ∃ b ∈ Ioc (0 : ℝ) 1, (Dg).geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
        Tendsto (velocity I ((Dg).maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
          (cocompact (TangentBundle I M)) ∧
        ∀ K : Set M, IsCompact K →
          ∀ᶠ t in 𝓝[<] b, (Dg).maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  obtain ⟨x, k, hk, hθ, b, hb, he, -, hlim, hpast⟩ :=
    o.exists_futureNullNormal_generating_frontier hS hnc hP (fun y _ ↦ hRic y)
  exact ⟨x, k, hk, hθ, b, hb, he, hlim, hpast⟩

end Incompleteness

/-- **Penrose singularity theorem.** A spacetime with a noncompact Cauchy hypersurface
and a closed future trapped surface satisfying the ambient null convergence condition
is future null geodesically incomplete. -/
theorem penrose [PreconnectedSpace M]
    (o : TimeOrientation I M) {S : Set M}
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hRic : NullConvergence I M) :
    ¬ o.IsFutureNullComplete := by
  obtain ⟨x, k, hk, hd⟩ := o.exists_futureNullNormal_notMem_expDomain hS hnc hP hRic
  exact fun hc ↦ hd (hc ⟨ι x, k⟩ hk.mem_cone ⟨hk.pseudoInner_self, hk.ne_zero⟩ zero_le_one)

/-- Penrose's conclusion for a time function with Cauchy levels. Properness is
tested in the image so that a bounded reparametrization cannot create a spurious
noncompact slice. The time coordinate need not be smooth or surjective. -/
theorem penrose_of_not_isProperTimeFunction [PreconnectedSpace M]
    (o : TimeOrientation I M) {T : M → ℝ}
    (ht : o.coneStructure.IsTimeFunction T) (hl : o.coneStructure.HasCauchyLevels T)
    (hn : ¬ o.coneStructure.IsProperTimeFunction T)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hRic : NullConvergence I M) :
    ¬ o.IsFutureNullComplete := by
  have : SigmaCompactSpace M := (Dg).sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc := o.isContinuous_coneStructure.toIsProper
  obtain ⟨_, hs, hnc⟩ := (ht.not_isProperTimeFunction_iff_exists_noncompact_cauchy
    hc.isClosedConeBundle (fun y ↦ ⟨closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoPast y⟩,
      closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoFuture y⟩⟩)
    o.isCausallyPlain_coneStructure hl).mp hn
  exact o.penrose hs hnc hP hRic

end PseudoRiemannian.TimeOrientation
