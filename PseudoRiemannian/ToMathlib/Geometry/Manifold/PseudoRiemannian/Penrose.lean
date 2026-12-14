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

A null generator from a trapped surface starts normally. After rescaling
the initial expansion to minus the dimension of the surface, the index
inequality bounds its affine time on the horismos by one. If every such
normal reaches time one, the horismos is a closed subset of a compact
set swept out by the geodesic flow together with the original surface.
Properness of the normalized normal projection gives compactness even
when the parameter manifold of the immersion is non-Hausdorff.

A Cauchy hypersurface gives closedness of the causal future of the compact
source. Projection along a timelike flow would then make the hypersurface
compact. Thus some normalized future null normal already fails to reach
time one. Its maximal forward interval is `[0,b)` for some `0 < b ≤ 1`. Its tangent
lift leaves every compact set and the geodesic itself eventually leaves the causal past
of every compact set as affine time approaches `b`
(`PseudoRiemannian.TimeOrientation.exists_futureNullNormal_finite_endpoint`).
In particular the spacetime is future null incomplete
(`PseudoRiemannian.TimeOrientation.penrose`).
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
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  let K := o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
  let L : Set (TangentBundle I M) := Pullback.lift ι '' K
  let G := fun z : ℝ × TangentBundle I M ↦ (Dg).maximalGeodesic z.2 z.1
  let B := range ι ∪ G '' (Icc 0 1 ×ˢ L)
  have hK : IsCompact K := hP.isCompact_normalizedFutureNullNormals hi
  have hL : IsCompact L := hK.image (Pullback.continuous_lift E (TangentSpace I) ι)
  have hG : ContinuousOn G (Icc 0 1 ×ˢ L) := by
    refine (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn
      ((continuousOn_maximalIntegralCurve (Dg).contMDiff_geodesicSpray_one
        (isTangentToBoundary_of_boundaryless _)).mono ?_)
    exact fun z hz ↦ (Dg).Icc_subset_geodesicDomain (hd hz.2) hz.1
  have hB : IsCompact B := hP.isCompact_range.union
    ((isCompact_Icc.prod hL).image_of_continuousOn hG)
  have he : (C).horismosFuture (range ι) = B \ (C).chronoFuture (range ι) := by
    apply Subset.antisymm
    · intro y hy
      refine ⟨?_, hy.2⟩
      by_cases h : y ∈ range ι
      · exact Or.inl h
      obtain ⟨z, hz, t, ht, hdom, rfl⟩ :=
        exists_normalized_generator_of_mem_horismosFuture hP hi hy h
      have ht' := affine_time_le_one_of_mem_horismosFuture hP hi hRic hz hdom hy
      exact Or.inr ⟨(t, Pullback.lift ι z), ⟨⟨ht.le, ht'⟩, mem_image_of_mem _ hz⟩, rfl⟩
    · rintro y ⟨hy, hn⟩
      refine ⟨?_, hn⟩
      rcases hy with he | ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      · exact ⟨_, he, (C).causalLE_refl _⟩
      have hv' := hd hv
      obtain ⟨z, hz, rfl⟩ := hv
      obtain ⟨hk, -⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
      obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc zero_lt_one hv'
      have : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
      have hc := hg.isCausalCurveOn (o := o)
        (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).isPseudoMetricCompatible
        ordConnected_Icc (left_mem_Icc.mpr zero_le_one)
        ((congrArg (fun u : TangentBundle I M ↦ u.2 ∈ (C).cone u.proj) h0).mpr hk.mem_cone)
      have hr := hc.causalLE_of_le (left_mem_Icc.mpr zero_le_one) ht ht.1
      rw [maximalGeodesic_zero] at hr
      exact ⟨_, ⟨z.proj, rfl⟩, hr⟩
  rw [he]
  exact hB.diff ((C).isOpen_chronoFuture _)

section Incompleteness

variable [PreconnectedSpace M] {S : Set M}

/-- Even completeness restricted to normalized trapped normals up to time one
is incompatible with a noncompact Cauchy hypersurface under null convergence. -/
theorem exists_normalizedFutureNullNormal_notMem_expDomain
    (hS : (C).IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hRic : NullConvergence I M) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  by_contra! h
  have hE := isCompact_horismosFuture_of_normalizedFutureNullNormals_subset_expDomain
    hP hi hRic (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
  have : SigmaCompactSpace M := (Dg).sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hGH := hS.isGloballyHyperbolic o.isContinuous_coneStructure.toIsProper
    o.isCausallyPlain_coneStructure
  have hJ := hGH.isCausallySimple.isClosed_causalFuture hP.isCompact_range
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone 1
  apply hnc
  exact hS.isCompact_of_isFutureTrapped T.contMDiff (isTangentToBoundary_of_boundaryless _)
    (fun x ↦ o.timecone_subset_timelike _ (hT x)) hP.nonempty_range hP.isCompact_range
    (closure_minimal ((C).chronoFuture_subset_causalFuture _) hJ) hE.closure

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
dimension of the immersed surface. Some such future null normal has a finite forward
affine lifetime at most one. Its tangent lift escapes every compact set at that endpoint.
The geodesic itself eventually leaves the causal past of every compact set. -/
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
  let hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨z, hz, hd⟩ :=
    exists_normalizedFutureNullNormal_notMem_expDomain hS hnc hP hi hRic
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  obtain ⟨b, hb, he, hlim⟩ :=
    (Dg).exists_geodesicDomain_endpoint_of_notMem (v := v) zero_lt_one hd
  refine ⟨z.proj, z.2, hk, hθ, b, hb, he, hlim, fun K hK ↦ ?_⟩
  have : SigmaCompactSpace M := (Dg).sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hGH := hS.isGloballyHyperbolic o.isContinuous_coneStructure.toIsProper
    o.isCausallyPlain_coneStructure
  refine hGH.eventually_notMem_causalPast_of_geodesic hb.1 he ?_ hK
  have hsub : Ico 0 b ⊆ (Dg).geodesicDomain v := he ▸ inter_subset_left
  obtain ⟨u, hu, hub⟩ := exists_between hb.1
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic v
    ⟨0, (Dg).zero_mem_geodesicDomain v, u, hsub ⟨hu.le, hub⟩, hu.ne⟩
  have : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
  exact (hg.isCausalCurveOn (o := o)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).isPseudoMetricCompatible
    ((Dg).ordConnected_geodesicDomain v) ((Dg).zero_mem_geodesicDomain v)
    ((congrArg (fun w : TangentBundle I M ↦ w.2 ∈ o.coneStructure.cone w.proj) h0).mpr
      hk.mem_cone)).mono hsub ordConnected_Ico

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
