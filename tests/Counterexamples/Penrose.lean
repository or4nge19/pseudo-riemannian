/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalLength
import tests.Counterexamples.NullIndex
import tests.Counterexamples.Projection
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Null generators and completeness in the Minkowski plane

Use the same metric connection and cone structure as the Penrose theorem.
Identify the spray with the flat spray and the cones with the constant cones
for which the Cauchy property of time slices is known. The two-point sphere
also shows why normalization needs nonzero expansion.
-/

open Bundle Set Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff
open PseudoRiemannian.TimeOrientation CausalEngineTest Counterexample.NullIndex

namespace Counterexample.Penrose

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace
local notation "I₁" => 𝓘(ℝ, ℝ × ℝ)
local notation "τ" => ((1, 0) : ℝ × ℝ)

local instance : IsLorentzian I₁ (ℝ × ℝ) := isLorentzian_prodDiff ℝ

local instance : IsContMDiffPseudoRiemannianBundle I₁ ω (ℝ × ℝ)
    (TangentSpace I₁ : ℝ × ℝ → Type _) := by
  unfold tangentPseudoInnerProductSpace
  infer_instance

local notation "O" => ofField (I := I₁) (fun _ ↦ τ) (continuous_mk_const τ)
  (fun _ ↦ time_timelike)
local notation "D" => pseudoLeviCivitaConnection I₁ (ℝ × ℝ)

/-- The exponential of the plane with its constant Lorentzian metric is translation. -/
theorem expAt_plane (p k : ℝ × ℝ) : (D).expAt p k = p + k := by
  have hs : (D).geodesicSpray = (trivialTangent ℝ (ℝ × ℝ)).geodesicSpray :=
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₁).geodesicSpray_eq
      isPseudoLeviCivitaConnection_trivialTangent
  unfold expAt CovariantDerivative.exp maximalGeodesic
  rw [hs]
  exact (maximalGeodesic_trivialTangent p k 1).2.trans (by rw [one_smul])

/-- Distinctness in `exists_null_expAt_of_horismos` cannot be dropped. The diagonal
lies on the horismos but no null velocity returns to the origin at time one. -/
theorem diagonal :
    (O).coneStructure.Horismos 0 0 ∧
      ¬∃ k : ℝ × ℝ, IsNull k ∧ (D).expAt 0 k = 0 := by
  have hd : PseudoInnerProductSpace.coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff]; simp
  refine ⟨⟨(O).coneStructure.causalLE_refl _, fun h ↦ ?_⟩, ?_⟩
  · have hh := ((chronoLT_ofField_const_iff hd time_timelike).mp h).1
    simp [IsTimelike] at hh
  · rintro ⟨k, hk, he⟩
    exact hk.2 (by simpa [expAt_plane] using he)

/-- Dropping exclusion of the chronological future admits a distinct causal pair
that cannot be joined by a null geodesic. -/
theorem timelike_pair :
    (O).coneStructure.CausalLE 0 (2, 0) ∧ (0 : ℝ × ℝ) ≠ (2, 0) ∧
      ¬∃ k : ℝ × ℝ, IsNull k ∧ (D).expAt 0 k = (2, 0) := by
  have hd : PseudoInnerProductSpace.coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff]; simp
  refine ⟨ConeStructure.ChronoLT.causalLE ?_, fun h ↦ (by norm_num : (0 : ℝ) ≠ 2)
    (congrArg Prod.fst h), ?_⟩
  · apply (chronoLT_ofField_const_iff hd time_timelike).mpr
    norm_num [IsFutureTimelike, IsTimelike]
  · rintro ⟨k, hk, he⟩
    have e : k = (2, 0) := by simpa [expAt_plane] using he
    rw [e] at hk
    norm_num [IsNull] at hk

/-- Without causal reachability, distinct spacelike separated points satisfy
the exclusion of chronological shortcuts but admit no null generator. -/
theorem spacelike_pair :
    ¬(O).coneStructure.CausalLE 0 (0, 1) ∧ ¬(O).coneStructure.ChronoLT 0 (0, 1) ∧
      (0 : ℝ × ℝ) ≠ (0, 1) ∧ ¬∃ k : ℝ × ℝ, IsNull k ∧ (D).expAt 0 k = (0, 1) := by
  have hd : PseudoInnerProductSpace.coindex (ℝ × ℝ) = 1 := by rw [coindex_prodDiff]; simp
  have hne : (0 : ℝ × ℝ) ≠ (0, 1) := fun h ↦ zero_ne_one (congrArg Prod.snd h)
  have hc : ¬(O).coneStructure.CausalLE 0 (0, 1) := by
    intro h
    have hh := ((causalLE_ofField_const_iff hd time_timelike).mp h).resolve_left hne.symm
    norm_num [IsFutureCausal, IsCausal] at hh
  refine ⟨hc, fun h ↦ hc h.causalLE, hne, ?_⟩
  rintro ⟨k, hk, he⟩
  have e : k = (0, 1) := by simpa [expAt_plane] using he
  rw [e] at hk
  norm_num [IsNull] at hk

/-- In the absence of the trapped surface hypothesis the Minkowski plane satisfies
null convergence and has a noncompact Cauchy slice, yet is future null complete. -/
theorem complete_plane :
    (O).coneStructure.IsCauchyHypersurface Projection.slice ∧
      ¬ IsCompact Projection.slice ∧ NullConvergence I₁ (ℝ × ℝ) ∧
        (O).IsFutureNullComplete := by
  refine ⟨?_, Projection.not_isCompact_slice, ?_, ?_⟩
  · have hc : (O).coneStructure = minkowski := by
      apply ConeStructure.cone_injective
      funext x
      ext v
      refine mem_coneStructure_ofField_cone.trans ?_
      suffices ∀ w : ℝ × ℝ, IsFutureCausal τ w ↔ |w.2| ≤ w.1 ∧ 0 < w.1 from this v
      intro w
      simp [IsFutureCausal, IsCausal]
      intro hw
      have hn : w ≠ 0 := fun h ↦ hw.ne' (congrArg Prod.fst h)
      rw [and_iff_left hn, sq_le_sq, abs_of_pos hw]
    rw [hc]
    exact Projection.minkowski_isCauchyHypersurface_slice
  · apply (nullConvergence_iff_of_isPseudoLeviCivitaConnection
      (cov := trivialTangent ℝ (ℝ × ℝ)) isPseudoLeviCivitaConnection_trivialTangent).mpr
    intro x v _
    rw [(trivialTangent ℝ _).ricci_eq_zero_of_curvatureTensor_eq_zero
      (curvatureTensor_trivialTangent x)]
    exact le_rfl
  · intro v _ _ t _
    have hs : (D).geodesicSpray = (trivialTangent ℝ (ℝ × ℝ)).geodesicSpray :=
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₁).geodesicSpray_eq
        isPseudoLeviCivitaConnection_trivialTangent
    unfold geodesicDomain
    rw [hs]
    exact (maximalGeodesic_trivialTangent v.proj v.2 t).1

/-- Nonvanishing of the expansion in `isProperMap_proj_normalizedFutureNullNormals`
cannot be dropped. On the two-point sphere in the Minkowski plane, the expansion
and the dimension are both zero. Every positive rescaling stays normalized. -/
theorem not_isProperMap_proj_roundSphere :
    letI : Fact (Module.finrank ℝ ℝ = 0 + 1) := ⟨by simp⟩
    let hi := isSpacelikeImmersion_roundSphere (F := ℝ) (n := 0) zero_lt_one
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let h := hi.isIsometricImmersion one_le_two
    let K := (O).normalizedFutureNullNormals h (trivialTangent ℝ (ℝ × ℝ))
    (∃ p k, (O).IsFutureNullNormal (𝓡 0) (roundSphere 1) p k ∧
      h.nullExpansion (trivialTangent ℝ (ℝ × ℝ)) p k = 0) ∧
    ¬ IsCompact K ∧ ¬ IsProperMap (fun z : K ↦ z.val.proj) := by
  let : Fact (Module.finrank ℝ ℝ = 0 + 1) := ⟨by simp⟩
  let hi := isSpacelikeImmersion_roundSphere (F := ℝ) (n := 0) zero_lt_one
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  let D₀ := trivialTangent ℝ (ℝ × ℝ)
  let K := (O).normalizedFutureNullNormals h D₀
  let p : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  let k := ((1, -((1 : ℝ) • (p : ℝ))) : ℝ × ℝ)
  obtain ⟨_, _, hz, _⟩ := normalized_generator_roundSphere (n := 0) zero_lt_one p
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  have he : h.nullExpansion D₀ p k = 0 := by simpa [k, h, hi, D₀] using hθ
  have hn : ¬ IsCompact K := by
    intro hK
    have hc := (continuous_fst.comp
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph I₁).continuous)).comp
      (Pullback.continuous_lift (ℝ × ℝ) (TangentSpace I₁) (roundSphere (F := ℝ) 1))
    obtain ⟨b, hb⟩ := hK.bddAbove_image hc.continuousOn
    let t := max b 0 + 1
    have ht : 0 < t := by unfold t; positivity
    have hm : (⟨p, t • k⟩ : TotalSpace (ℝ × ℝ)
        (roundSphere 1 *ᵖ (TangentSpace I₁ : ℝ × ℝ → Type _))) ∈ K := by
      refine (mem_normalizedFutureNullNormals h D₀).mpr ⟨hk.smul ht, ?_⟩
      have he' : h.nullExpansion D₀ p (t • k) = t * h.nullExpansion D₀ p k :=
        h.nullExpansion_smul D₀ t k
      exact he'.trans (by simp [he])
    have htb : t * 1 ≤ b := hb (mem_image_of_mem _ hm)
    exact (not_le_of_gt (lt_add_of_le_of_pos (le_max_left b 0) zero_lt_one))
      (by simpa only [mul_one] using htb)
  refine ⟨⟨p, k, hk, he⟩, hn, fun hp ↦ hn ?_⟩
  have hK := hp.isCompact_preimage isCompact_univ
  rw [preimage_univ] at hK
  exact isCompact_iff_compactSpace.mpr (isCompact_univ_iff.mp hK)

end Counterexample.Penrose

-- The separation hypothesis belongs to the ambient spacetime. In particular,
-- the source of the immersion need not admit global bump functions.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [T2Space M] [PreconnectedSpace M] [IsManifold I 3 M] [IsManifold J 2 N]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] [BoundarylessManifold I M]
    (o : TimeOrientation I M) {ι : N → M} {S : Set M}
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hRic : NullConvergence I M) :
    ¬ o.IsFutureNullComplete :=
  o.penrose hS hnc hP hRic

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [T2Space M] [PreconnectedSpace M] [IsManifold I 3 M] [IsManifold J 2 N]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] [BoundarylessManifold I M]
    (o : TimeOrientation I M) {ι : N → M} {T : M → ℝ}
    (ht : o.coneStructure.IsTimeFunction T) (hl : o.coneStructure.HasCauchyLevels T)
    (hn : ¬ o.coneStructure.IsProperTimeFunction T)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hRic : NullConvergence I M) :
    ¬ o.IsFutureNullComplete :=
  o.penrose_of_not_isProperTimeFunction ht hl hn hP hRic

open Lean Elab Command CovariantDerivative.IsPseudoLeviCivitaConnection in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``accPt_of_velocityWithin_ne_zero,
    ``mdifferentiableWithinAt_of_velocityWithin_eq,
    ``Manifold.ConeStructure.IsCausalCurveOn.monotoneOn_comp,
    ``Manifold.ConeStructure.IsCausalCurveOn.monotoneOn_comp_of_ae,
    ``Manifold.ConeStructure.IsCausalCurveOn.strictMonoOn_comp,
    ``Manifold.ConeStructure.IsCausalCurveOn.strictMonoOn_comp_of_ae,
    ``CovariantDerivative.contMDiffCovariantDerivativeOn_pullback_of_subset,
    ``CovariantDerivative.contMDiffCovariantDerivativeOn_pullback,
    ``CovariantDerivative.contMDiffCovariantDerivativeOn_pullback_of_isOpen,
    ``CovariantDerivative.contMDiffCovariantDerivative_pullback,
    ``PseudoRiemannian.IsIsometricImmersion.continuousOn_nullExpansion,
    ``PseudoRiemannian.IsIsometricImmersion.continuousOn_nullExpansion_symm,
    ``TimeOrientation.isClosed_setOf_isFutureNullNormal_or_eq_zero,
    ``TimeOrientation.existsUnique_pos_smul_mem_normalizedFutureNullNormals,
    ``TimeOrientation.isProperMap_proj_normalizedFutureNullNormals,
    ``PseudoRiemannian.TimeOrientation.isCompact_normalizedFutureNullNormals,
    ``TimeOrientation.IsClosedFutureTrappedSurface.isCompact_normalizedFutureNullNormals,
    ``PseudoRiemannian.TimeOrientation.IsClosedFutureTrappedSurface.isSpacelikeImmersion,
    ``PseudoRiemannian.TimeOrientation.IsClosedFutureTrappedSurface.nonempty_range,
    ``PseudoRiemannian.TimeOrientation.IsClosedFutureTrappedSurface.isCompact_range,
    ``CovariantDerivative.sigmaCompactSpace,
    ``CovariantDerivative.IsNormalDomain.pseudoInner_gradient_radialQuadric,
    ``CovariantDerivative.IsNormalDomain.gradient_radialQuadric_eq_zero_iff,
    ``CovariantDerivative.IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_gradient,
    ``CovariantDerivative.IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_radius,
    ``exists_partialDiffeomorph_exp_length_le_of_isTimelike,
    ``CovariantDerivative.IsPseudoLeviCivitaConnection.geodesicSpray_eq,
    ``CovariantDerivative.IsNormalDomain.contMDiffOn_radialQuadric,
    ``CovariantDerivative.IsNormalDomain.gradient_radialQuadric,
    ``CovariantDerivative.IsNormalDomain.velocityWithin_one_radial,
    ``CovariantDerivative.IsParallelOn.mem_cone,
    ``CovariantDerivative.IsParallelOn.mem_timecone,
    ``CovariantDerivative.IsGeodesicOn.isCausalCurveOn,
    ``CovariantDerivative.IsGeodesicOn.isTimelikeCurveOn,
    ``CovariantDerivative.IsNormalDomain.radialField_mem_timecone,
    ``CovariantDerivative.IsNormalDomain.chronoLT_of_logAt_mem_timecone,
    ``CovariantDerivative.IsNormalDomain.strictMonoOn_radialQuadric,
    ``CovariantDerivative.IsNormalDomain.logAt_mem_timecone_of_isCausalCurveOn,
    ``CovariantDerivative.IsConvexOpen.displacement_swap,
    ``CovariantDerivative.IsConvexOpen.displacement_mem_of_isCausalCurveOn,
    ``PseudoInnerProductSpace.IsFutureCausal.exists_pos_smul_of_not_isTimelike_add,
    ``PseudoRiemannian.TimeOrientation.exists_pos_smul_of_not_chronoLT,
    ``CovariantDerivative.IsPseudoMetricCompatible.maximalGeodesic_add_of_not_chronoLT,
    ``CovariantDerivative.IsPseudoLeviCivitaConnection.exists_expAt_of_isCausalCurveOn,
    ``PseudoRiemannian.TimeOrientation.IsFutureNullComplete,
    ``PseudoRiemannian.TimeOrientation.isFutureNullComplete_iff,
    ``PseudoRiemannian.TimeOrientation.exists_null_expAt_of_horismos,
    ``PseudoRiemannian.TimeOrientation.exists_normal_expAt_of_notMem_chronoFuture,
    ``PseudoRiemannian.TimeOrientation.exists_normal_maximalGeodesic_of_mem_horismosFuture,
    ``PseudoRiemannian.TimeOrientation.exists_normalized_generator_of_mem_horismosFuture,
    ``isCompact_horismosFuture_of_normalizedFutureNullNormals_subset_expDomain,
    ``PseudoRiemannian.TimeOrientation.exists_normalizedFutureNullNormal_notMem_expDomain,
    ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_notMem_expDomain,
    ``PseudoRiemannian.TimeOrientation.penrose,
    ``PseudoRiemannian.TimeOrientation.penrose_of_not_isProperTimeFunction,
    ``Counterexample.Penrose.expAt_plane,
    ``Counterexample.Penrose.diagonal,
    ``Counterexample.Penrose.timelike_pair,
    ``Counterexample.Penrose.spacelike_pair,
    ``Counterexample.Penrose.not_isProperMap_proj_roundSphere,
    ``Counterexample.Penrose.complete_plane] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
