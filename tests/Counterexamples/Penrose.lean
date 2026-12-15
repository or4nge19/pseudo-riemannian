/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalLength
import tests.Counterexamples.Minkowski
import tests.Counterexamples.Projection
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Null generators and completeness in the Minkowski plane

Use the same metric connection and cone structure as the Penrose theorem.
Specialize the affine geodesics and Cauchy time of Minkowski space to one spatial
dimension. The two-point sphere and the empty manifold isolate strict negativity and
nonemptiness in the trapped surface condition.
-/

open Bundle Set Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff
open PseudoRiemannian.TimeOrientation Counterexample.NullIndex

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
  exact (Minkowski.geodesic p k 1).2.trans (by rw [one_smul])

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

/-- The noncompact slice is a level of a time function with Cauchy levels. The same
complete plane therefore tests the time-function version of Penrose's theorem. -/
theorem time_coordinate :
    (O).coneStructure.IsTimeFunction Prod.fst ∧
    (O).coneStructure.HasCauchyLevels Prod.fst ∧
    ¬ (O).coneStructure.IsProperTimeFunction Prod.fst := by
  have ht := Minkowski.time_coordinate (F := ℝ)
  exact ⟨ht.1, ht.hasCauchyLevels, fun h ↦ Projection.not_isCompact_slice (h.isCompact_level 0)⟩

/-- In the absence of the trapped surface hypothesis the Minkowski plane satisfies
null convergence and has a noncompact Cauchy slice, yet is future null complete. -/
theorem complete_plane :
    (O).coneStructure.IsCauchyHypersurface Projection.slice ∧
      ¬ IsCompact Projection.slice ∧ NullConvergence I₁ (ℝ × ℝ) ∧
        (O).IsFutureNullComplete := by
  exact ⟨time_coordinate.2.1 0 ⟨0, rfl⟩, Projection.not_isCompact_slice, Minkowski.flat⟩

/-- Allowing zero expansion in Penrose's theorem fails even with a nonempty compact
boundaryless spacelike immersion of codimension two. All null expansions of the two-point
sphere vanish, while the ambient plane is future null complete. -/
theorem complete_plane_zero_expansion :
    letI : Fact (Module.finrank ℝ ℝ = 0 + 1) := ⟨by simp⟩
    (O).coneStructure.IsCauchyHypersurface Projection.slice ∧
    ¬ IsCompact Projection.slice ∧ NullConvergence I₁ (ℝ × ℝ) ∧ (O).IsFutureNullComplete ∧
    Nonempty (Metric.sphere (0 : ℝ) 1) ∧ CompactSpace (Metric.sphere (0 : ℝ) 1) ∧
    BoundarylessManifold (𝓡 0) (Metric.sphere (0 : ℝ) 1) ∧
    Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 2 ∧
    ∃ hi : IsSpacelikeImmersion (𝓡 0) I₁ 2 (roundSphere (F := ℝ) 1),
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ p k, (hi.isIsometricImmersion one_le_two).nullExpansion D p k = 0 := by
  let : Fact (Module.finrank ℝ ℝ = 0 + 1) := ⟨by simp⟩
  obtain ⟨hc, hn, hr, hg⟩ := complete_plane
  let hi := isSpacelikeImmersion_roundSphere (F := ℝ) (n := 0) zero_lt_one
  refine ⟨hc, hn, hr, hg, ⟨⟨1, by simp⟩⟩, inferInstance, inferInstance, by simp, hi, ?_⟩
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  intro p k
  by_contra h
  have hp := (hi.isIsometricImmersion one_le_two).finrank_pos_of_nullExpansion_ne_zero D h
  simp at hp

local notation "U" => (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0)))

/-- Deleting nonemptiness alone makes the strict expansion condition vacuous.
The empty open submanifold of the zero-dimensional model has codimension two in the plane. -/
theorem complete_plane_empty_source :
    (O).coneStructure.IsCauchyHypersurface Projection.slice ∧
    ¬ IsCompact Projection.slice ∧ NullConvergence I₁ (ℝ × ℝ) ∧ (O).IsFutureNullComplete ∧
    IsEmpty U ∧ CompactSpace U ∧ BoundarylessManifold (𝓡 0) U ∧
    Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 2 ∧
    ∃ (ι : U → ℝ × ℝ) (hi : IsSpacelikeImmersion (𝓡 0) I₁ 2 ι),
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ p k, (O).IsFutureNullNormal (𝓡 0) ι p k →
        (hi.isIsometricImmersion one_le_two).nullExpansion D p k < 0 := by
  obtain ⟨hc, hn, hr, hg⟩ := complete_plane
  have : IsEmpty U := ⟨fun p ↦ p.property⟩
  refine ⟨hc, hn, hr, hg, this, inferInstance, inferInstance, by simp, fun _ ↦ 0, ?_, ?_⟩
  · exact isSpacelikeImmersion_iff.mpr ⟨contMDiff_const, fun p ↦ isEmptyElim p⟩
  · exact fun p ↦ isEmptyElim p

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

/-- The strict margin above `-d` in the averaged focusing test is necessary for the
scalar estimate. This smooth profile on the forward ray has integrals above the threshold on
every finite interval starting at zero and respects the affine index bound. -/
theorem critical_integral_profile {d : ℝ} (hd : 0 < d) :
    ∃ R : ℝ → ℝ, ContDiffOn ℝ ∞ R (Ici 0) ∧ ∀ b : ℝ, 0 < b →
      (-d < ∫ t in (0 : ℝ)..b, R t) ∧
      (-d < ∫ t in (0 : ℝ)..b, (1 - t / b)^2 * R t) ∧
      (∫ t in (0 : ℝ)..b, (1 - t / b)^2 * R t) ≤ -d + d / b := by
  let R (t : ℝ) := -3 * d / (1 + t)^4
  have hr : ContDiffOn ℝ ∞ R (Ici 0) := by
    refine contDiffOn_const.div (by fun_prop) fun t ht ↦ ?_
    have h : 0 ≤ t := ht
    exact pow_ne_zero _ (by positivity)
  refine ⟨R, hr, fun b hb ↦ ?_⟩
  have hR : ContinuousOn R (Icc 0 b) := hr.continuousOn.mono Icc_subset_Ici_self
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) b) : 0 < 1 + t := by
    rw [Set.uIcc_of_le hb.le] at ht
    exact add_pos_of_pos_of_nonneg one_pos ht.1
  have hI : (∫ t in (0 : ℝ)..b, R t) = d / (1 + b)^3 - d := by
    have hg (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) b) :
        HasDerivAt (fun s : ℝ ↦ d / (1 + s)^3) (R t) t := by
      have ht' := hpos t ht
      convert (hasDerivAt_const t d).div (((hasDerivAt_id' t).const_add 1).pow 3)
        (pow_ne_zero _ ht'.ne') using 1
      simp only [Pi.pow_apply]
      unfold R
      field_simp [ht'.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hR.intervalIntegrable_of_Icc hb.le)]
    simp
  have hw : (∫ t in (0 : ℝ)..b, (1 - t / b)^2 * R t) = -d + d / (1 + b) := by
    let P (t : ℝ) := d / (b^2 * (1 + b)) * ((b - t) / (1 + t))^3
    have hp (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) b) :
        HasDerivAt P ((1 - t / b)^2 * R t) t := by
      have ht' := hpos t ht
      have hi := hasDerivAt_id' t
      convert ((((hi.const_sub b).div (hi.const_add 1) ht'.ne').pow 3).const_mul
        (d / (b^2 * (1 + b)))) using 1
      simp only [Pi.div_apply, div_pow]
      unfold R
      field_simp [ht'.ne']
      ring
    have hc : ContinuousOn (fun t ↦ (1 - t / b)^2 * R t) (Icc 0 b) :=
      ((continuous_const.sub (continuous_id.div_const b)).pow 2).continuousOn.mul hR
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hc.intervalIntegrable_of_Icc hb.le)]
    unfold P
    field_simp
    ring
  rw [hI, hw]
  have h : 0 < d / (1 + b)^3 := by positivity
  exact ⟨by linarith, lt_add_of_pos_right _ (by positivity),
    add_le_add_right (div_le_div_of_nonneg_left hd.le hb (le_add_of_nonneg_left zero_le_one)) _⟩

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
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci y)) :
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
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci y)) :
    ¬ o.IsFutureNullComplete :=
  o.penrose_of_not_isProperTimeFunction ht hl hn hP hRic

-- The potential of a real scalar field makes no contribution on the null cone.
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
    (hP : o.IsClosedFutureTrappedSurface J ι)
    {Λ κ : ℝ} (hκ : 0 ≤ κ) {φ : M → ℝ} {V : ℝ → ℝ}
    (he : SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V)) :
    ¬ o.IsFutureNullComplete :=
  o.penrose_of_nullEnergy hS hnc hP he hκ fun _ _ ↦ nonnegOnNullCone_scalarFieldStress φ V

open Lean Elab Command CovariantDerivative.IsPseudoLeviCivitaConnection in
open Manifold.ConeStructure in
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
    ``PseudoRiemannian.IsIsometricImmersion.nullExpansion_eq_of_inner_shapeTensor,
    ``PseudoRiemannian.IsIsometricImmersion.nullExpansion_of_cov_normal_eq_smul,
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
    ``CovariantDerivative.IsPseudoMetricCompatible.isCausalCurveOn_maximalGeodesic,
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
    ``Manifold.ConeStructure.IsTimeFunction.not_isProperTimeFunction_iff_exists_noncompact_cauchy,
    ``CovariantDerivative.mem_geodesicDomain_of_tendsto_nhdsLT,
    ``CovariantDerivative.isFutureInextendibleOn_maximalGeodesic,
    ``Manifold.ConeStructure.IsGloballyHyperbolic.eventually_notMem_causalPast_of_geodesic,
    ``PseudoRiemannian.TimeOrientation.exists_normalizedFutureNullNormal_mapsTo_horismosFuture,
    ``PseudoRiemannian.TimeOrientation.notMem_expDomain_of_mapsTo_horismosFuture,
    ``refinement_of_locallyCompact_paracompact_of_nhds_basis_set,
    ``CovariantDerivative.isSigmaCompact_connectedComponent,
    ``CovariantDerivative.paracompactSpace,
    ``Manifold.ConeStructure.CausalLE.connectedComponent_eq,
    ``IsCauchyHypersurface.isCompact_inter_connectedComponent_of_isCompact_frontier,
    ``IsCauchyHypersurface.isCompact_inter_connectedComponent_of_isFutureTrapped,
    ``PseudoRiemannian.TimeOrientation.not_isCompact_horismosFuture,
    ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier,
    ``PseudoRiemannian.TimeOrientation.penrose_quantitative,
    ``intervalIntegral.integral_one_sub_div_sq_mul,
    ``intervalIntegral.exists_le_integral_one_sub_div_sq_mul,
    ``PseudoRiemannian.affine_time_le_of_integral_ricci_ge,
    ``exists_futureNullNormal_generating_frontier_of_integral_ricci_ge,
    ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier_of_nullEnergy,
    ``PseudoRiemannian.TimeOrientation.penrose_of_nullEnergy,
    ``PseudoRiemannian.TimeOrientation.penrose_of_integral_ricci_gt,
    ``PseudoRiemannian.TimeOrientation.penrose_of_eventually_le_integral_ricci,
    ``Counterexample.Penrose.critical_integral_profile,
    ``PseudoRiemannian.TimeOrientation.penrose,
    ``PseudoRiemannian.TimeOrientation.penrose_of_not_isProperTimeFunction,
    ``Counterexample.Penrose.expAt_plane,
    ``Counterexample.Penrose.diagonal,
    ``Counterexample.Penrose.timelike_pair,
    ``Counterexample.Penrose.spacelike_pair,
    ``Counterexample.Penrose.not_isProperMap_proj_roundSphere,
    ``Counterexample.Penrose.time_coordinate,
    ``Counterexample.Penrose.complete_plane_zero_expansion,
    ``Counterexample.Penrose.complete_plane_empty_source,
    ``Counterexample.Penrose.complete_plane] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
