/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Geometry.Manifold.Instances.Icc
import tests.Counterexamples.Minkowski
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Compactness and boundarylessness in Penrose's theorem

In Minkowski space the past branch of the unit hyperbola in a timelike plane has a
normal through every point of the spatial orthogonal complement of that plane.
The resulting radial fields determine the expansion in every future null direction.
With two spatial dimensions this gives a properly embedded, noncompact trapped curve
in a future null complete spacetime with noncompact Cauchy slices. Restriction to a
nondegenerate compact interval preserves strict trapping up to the endpoints. This
separates the compactness and boundarylessness hypotheses on the source.
-/

open Filter Set Manifold PseudoRiemannian TimeOrientation CovariantDerivative
open NormedSpace Bundle Module PseudoInnerProductSpace Counterexample.NullIndex
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Counterexample.Hyperbola

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local notation "I₀" => 𝓘(ℝ, ℝ × F)
local notation "τ" => ((1, 0) : ℝ × F)

local instance : IsLorentzian I₀ (ℝ × F) := isLorentzian_prodDiff F
local instance : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F)
    (TangentSpace I₀ : ℝ × F → Type _) := by
  unfold tangentPseudoInnerProductSpace
  infer_instance

local notation "O" => ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ)
  (fun _ ↦ time_timelike)

variable {e : F}

/-- The past branch of the unit hyperbola in the plane spanned by time and a unit vector. -/
noncomputable def pastHyperbola (e : F) (x : ℝ) : ℝ × F := (-Real.cosh x, Real.sinh x • e)

omit [FiniteDimensional ℝ F] in
/-- The velocity in the rapidity parameter, evaluated on a tangent scalar. -/
theorem derivative (x u : ℝ) :
    mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x u =
      (u • (-Real.sinh x, Real.cosh x • e) : ℝ × F) := by
  have hd : HasDerivAt (pastHyperbola e) (-Real.sinh x, Real.cosh x • e) x :=
    (Real.hasDerivAt_cosh x).neg.prodMk ((Real.hasDerivAt_sinh x).smul_const e)
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  rfl

omit [FiniteDimensional ℝ F] in
/-- The rapidity parameter gives unit spacelike velocity. -/
theorem spacelike (he : ‖e‖ = 1) :
    IsSpacelikeImmersion 𝓘(ℝ) I₀ 2 (pastHyperbola e) := by
  refine isSpacelikeImmersion_iff.mpr ⟨contMDiff_iff_contDiff.mpr ?_, ?_⟩
  · unfold pastHyperbola
    fun_prop
  suffices ∀ x u : ℝ, u ≠ 0 → pseudoInner ℝ
      (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x u : ℝ × F)
      (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x u : ℝ × F) < 0 from this
  intro x u hu
  rw [derivative]
  suffices pseudoInner ℝ (u • (-Real.sinh x, Real.cosh x • e) : ℝ × F)
      (u • (-Real.sinh x, Real.cosh x • e)) < 0 from this
  rw [pseudoInner_smul_left, pseudoInner_smul_right]
  have h : pseudoInner ℝ ((-Real.sinh x, Real.cosh x • e) : ℝ × F)
      ((-Real.sinh x, Real.cosh x • e) : ℝ × F) = -1 := by
    simp only [prodDiff_pseudoInner, real_inner_self_eq_norm_sq, norm_smul, he,
      mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
    linarith [Real.cosh_sq_sub_sinh_sq x]
  simp [h]
  nlinarith [sq_pos_of_ne_zero hu]

omit [FiniteDimensional ℝ F] in
/-- Spatial projection followed by inverse hyperbolic sine recovers the parameter. -/
theorem isClosedEmbedding_pastHyperbola (he : ‖e‖ = 1) :
    Topology.IsClosedEmbedding (pastHyperbola e) := by
  let f : ℝ × F → ℝ := fun y ↦ Real.arsinh (inner ℝ y.2 e)
  have hl : Function.LeftInverse f (pastHyperbola e) := by
    intro x
    simp [f, pastHyperbola, real_inner_smul_left, he]
  have hf : Continuous f := Real.continuous_arsinh.comp (continuous_snd.inner continuous_const)
  have hg : Continuous (pastHyperbola e) := by unfold pastHyperbola; fun_prop
  exact hl.isClosedEmbedding hf hg

omit [FiniteDimensional ℝ F] in
/-- The position vector is orthogonal to the velocity. -/
theorem radial (he : ‖e‖ = 1) (x u : ℝ) :
    pseudoInner ℝ (E := ℝ × F) (pastHyperbola e x) (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x u) = 0 := by
  rw [derivative, pseudoInner_smul_right]
  simp [pastHyperbola, prodDiff_pseudoInner, real_inner_smul_left,
    real_inner_smul_right, he, mul_comm]

omit [FiniteDimensional ℝ F] in
/-- Every normal with positive time component meets the time-zero plane at a center
whose radius is normal along the entire curve. -/
theorem normal_center (he : ‖e‖ = 1) (x : ℝ) (k : ℝ × F) (hk : 0 < k.1)
    (hn : ∀ u : ℝ, pseudoInner ℝ (E := ℝ × F) k (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x u) = 0) :
    ∃ (q : ℝ × F) (a : ℝ), 0 < a ∧ q.1 = 0 ∧ q - pastHyperbola e x = a • k ∧
      ∀ y u : ℝ, pseudoInner ℝ (E := ℝ × F) (q - pastHyperbola e y)
        (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) y u) = 0 := by
  let a := Real.cosh x / k.1
  let q := pastHyperbola e x + a • k
  have hq : q.1 = 0 := by simp [q, pastHyperbola, a, hk.ne']
  have hv : pseudoInner ℝ (E := ℝ × F) q (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x (1 : ℝ)) = 0 := by
    have hr := radial he x 1
    have hh := hn 1
    rw [derivative] at hr hh ⊢
    dsimp only [q]
    rw [pseudoInner_add_left, pseudoInner_smul_left, hr, hh]
    simp
  have ho : inner ℝ q.2 e = 0 := by
    rw [derivative, one_smul, prodDiff_pseudoInner, hq, inner_zero_left,
      real_inner_smul_right] at hv
    exact (mul_eq_zero.mp (sub_eq_zero.mp hv).symm).resolve_left (Real.cosh_pos _).ne'
  refine ⟨q, a, div_pos (Real.cosh_pos x) hk, hq, add_sub_cancel_left _ _, fun y u ↦ ?_⟩
  have hr := radial he y u
  rw [derivative] at hr ⊢
  rw [pseudoInner_sub_left, hr, sub_zero, pseudoInner_smul_right,
    prodDiff_pseudoInner, hq, inner_zero_left, real_inner_smul_right, ho]
  simp

local notation "Dg" => pseudoLeviCivitaConnection I₀ (ℝ × F)

section Parametrization

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ G H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J 2 N]
  {f : N → ℝ}

/-- The expansion is independent of the rapidity parametrization, including at a
boundary point where the tangent space is still the full line. -/
theorem expansion_comp (he : ‖e‖ = 1) (hf : ContMDiff J 𝓘(ℝ) 2 f)
    (hi : IsSpacelikeImmersion J I₀ 2 (pastHyperbola e ∘ f))
    (x : N) (hs : Function.Surjective (mfderiv J 𝓘(ℝ) f x))
    (k : ℝ × F) (hk : (O).IsFutureNullNormal J (pastHyperbola e ∘ f) x k) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let θ := (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k
    θ = -k.1 / Real.cosh (f x) ∧ θ < 0 := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  have ht : 0 < k.1 := by
    have hg : 0 < pseudoInner ℝ k τ := (mem_coneStructure_ofField_cone.mp hk.mem_cone).2
    simpa using hg
  have hd (y : N) := mfderiv_comp y
    (((spacelike he).contMDiff (f y)).mdifferentiableAt two_ne_zero)
    ((hf y).mdifferentiableAt two_ne_zero)
  have hn (u : ℝ) :
      pseudoInner ℝ (E := ℝ × F) k (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) (f x) u) = 0 := by
    obtain ⟨v, hv⟩ := hs u
    have hh : pseudoInner ℝ (E := ℝ × F) k (mfderiv J I₀ (pastHyperbola e ∘ f) x v) = 0 :=
      hk.pseudoInner_mfderiv v
    rwa [hd x, ContinuousLinearMap.comp_apply, hv] at hh
  obtain ⟨q, a, -, hq, heq, hnormal⟩ := normal_center he (f x) k ht hn
  have hN (y : N) (u : TangentSpace J y) : pseudoInner ℝ (E := ℝ × F)
      (q - (pastHyperbola e ∘ f) y) (mfderiv J I₀ (pastHyperbola e ∘ f) y u) = 0 := by
    rw [hd y, ContinuousLinearMap.comp_apply]
    exact hnormal _ _
  have hinj : Function.Injective (mfderiv J 𝓘(ℝ) f x) := by
    intro u v huv
    apply hi.injective_mfderiv x
    rw [hd x, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv]
  have hdim : finrank ℝ G = 1 :=
    (LinearEquiv.ofBijective (mfderiv J 𝓘(ℝ) f x).toLinearMap
      ⟨hinj, hs⟩).finrank_eq.trans (finrank_self ℝ)
  have he' : h.nullExpansion Dg x (a • k) = -1 := by
    refine (h.nullExpansion_eq_of_inner_shapeTensor Dg (a • k) (a := 1) ?_).trans ?_
    · intro u v
      rw [one_mul]
      have hrad := inner_shapeTensor_radial
        (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₀) h (q := q) hN u v
      exact (congrArg (fun z : ℝ × F ↦ pseudoInner ℝ (h.shapeTensor Dg x u v) z)
        heq.symm).trans hrad
    · simp [hdim]
  have hscale : a * h.nullExpansion Dg x k = -1 :=
    (h.nullExpansion_smul Dg a (p := x) k).symm.trans he'
  have ht' : a * k.1 = Real.cosh (f x) := by
    have hqk := congrArg Prod.fst heq
    simpa [pastHyperbola, hq] using hqk.symm
  suffices hθ : h.nullExpansion Dg x k = -k.1 / Real.cosh (f x) from
    ⟨hθ, hθ.trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (Real.cosh_pos _))⟩
  apply (eq_div_iff (Real.cosh_pos _).ne').mpr
  rw [← ht', ← mul_assoc, mul_comm _ a, hscale, neg_one_mul]

end Parametrization

/-- A unit spatial vector orthogonal to the plane gives a future null normal everywhere. -/
theorem future_normal (he : ‖e‖ = 1) {w : F} (hw : ‖w‖ = 1) (ho : inner ℝ w e = 0)
    (x : ℝ) :
    (O).IsFutureNullNormal 𝓘(ℝ) (pastHyperbola e) x ((0, w) - pastHyperbola e x : ℝ × F) := by
  let k := ((0, w) - pastHyperbola e x : ℝ × F)
  have kt : 0 < k.1 := by simpa [k, pastHyperbola] using Real.cosh_pos x
  have hn : pseudoInner ℝ k k = 0 := by
    rw [prodDiff_pseudoInner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [k, pastHyperbola, Prod.fst_sub, Prod.snd_sub, zero_sub, neg_neg,
      norm_sub_sq_real, real_inner_smul_right, ho, hw, norm_smul, he, Real.norm_eq_abs, sq_abs,
      mul_one]
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have ht : 0 < pseudoInner ℝ k τ := by simpa using kt
  refine isFutureNullNormal_iff.mpr ⟨mem_coneStructure_ofField_cone.mpr
    ⟨⟨hn.ge, fun hk ↦ kt.ne' (congrArg Prod.fst hk)⟩, ht⟩, hn, ?_⟩
  suffices ∀ u : ℝ, pseudoInner ℝ (E := ℝ × F) k
      (mfderiv 𝓘(ℝ) I₀ (pastHyperbola e) x u) = 0 from this
  intro u
  have hr := radial he x u
  rw [derivative] at hr ⊢
  dsimp only [k]
  rw [pseudoInner_sub_left, hr, sub_zero, pseudoInner_smul_right, prodDiff_pseudoInner,
    real_inner_smul_right, ho]
  simp

section Three
local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓘(ℝ, ℝ × P)
local notation "u₀" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
local notation "u₁" => (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
local notation "O₃" => ofField (I := I₃) (fun _ ↦ ((1, 0) : ℝ × P))
  (continuous_mk_const _) (fun _ ↦ time_timelike)

/-- In three-dimensional Minkowski space the past unit hyperbola in a timelike plane
satisfies all the trapped surface requirements except compactness. Every future null
normal has strictly negative expansion, yet the spacetime is future null complete. -/
theorem complete_noncompact_source :
    (O₃).coneStructure.IsCauchyHypersurface {p : ℝ × P | p.1 = 0} ∧
    ¬ IsCompact {p : ℝ × P | p.1 = 0} ∧ NullConvergence I₃ (ℝ × P) ∧
    (O₃).coneStructure.IsCauchyTimeFunction Prod.fst ∧
    ¬ (O₃).coneStructure.IsProperTimeFunction Prod.fst ∧
    (O₃).IsFutureNullComplete ∧ Nonempty ℝ ∧ ¬ CompactSpace ℝ ∧
    BoundarylessManifold 𝓘(ℝ) ℝ ∧ finrank ℝ (ℝ × P) = finrank ℝ ℝ + 2 ∧
    Topology.IsClosedEmbedding (pastHyperbola u₀) ∧ IsProperMap (pastHyperbola u₀) ∧
    ¬ IsCompact (range (pastHyperbola u₀)) ∧
    (∀ x, ∃ k, (O₃).IsFutureNullNormal 𝓘(ℝ) (pastHyperbola u₀) x k) ∧
    ∃ hi : IsSpacelikeImmersion 𝓘(ℝ) I₃ 2 (pastHyperbola u₀),
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ p k, (O₃).IsFutureNullNormal 𝓘(ℝ) (pastHyperbola u₀) p k →
        (hi.isIsometricImmersion one_le_two).nullExpansion
          (pseudoLeviCivitaConnection I₃ (ℝ × P)) p k < 0 := by
  have he : ‖u₀‖ = 1 := by simp
  have hn := Minkowski.not_isCompact_slice (F := P) 0
  have htime := Minkowski.time_coordinate (F := P)
  obtain ⟨hr, hg⟩ := Minkowski.flat (F := P)
  have hc := isClosedEmbedding_pastHyperbola he
  have hrange : ¬ IsCompact (range (pastHyperbola u₀)) := by
    intro h
    exact noncompact_univ ℝ (by simpa using hc.isCompact_preimage h)
  let hi := spacelike he
  have hw : ‖u₁‖ = 1 := by simp
  have ho : inner ℝ u₁ u₀ = 0 := by simp [EuclideanSpace.inner_single_left]
  refine ⟨htime.isCauchyHypersurface 0, hn, hr, htime, fun h ↦ hn (h.isCompact_level 0), hg,
    inferInstance, fun h ↦ noncompact_univ ℝ (isCompact_univ_iff.mpr h), inferInstance, by simp,
    hc, hc.isProperMap, hrange, fun x ↦ ⟨_, future_normal he hw ho x⟩, hi, ?_⟩
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  intro x k hk
  have hs : Function.Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) id x) := by
    rw [mfderiv_id]
    exact Function.surjective_id
  exact (expansion_comp he (f := id) contMDiff_id hi x hs k hk).2

local notation "J₁" => 𝓡∂ 1

/-- A compact arc of the past hyperbola isolates the boundaryless-source assumption
of Penrose's theorem. Its endpoints have the same strict expansion inequality as
the interior points. It is embedded, with a future null normal everywhere. -/
theorem complete_source_with_boundary {a b : ℝ} [Fact (a < b)] :
    let ι := pastHyperbola u₀ ∘ (Subtype.val : Icc a b → ℝ)
    (O₃).coneStructure.IsCauchyHypersurface {p : ℝ × P | p.1 = 0} ∧
    ¬ IsCompact {p : ℝ × P | p.1 = 0} ∧ NullConvergence I₃ (ℝ × P) ∧
    (O₃).coneStructure.IsCauchyTimeFunction Prod.fst ∧
    ¬ (O₃).coneStructure.IsProperTimeFunction Prod.fst ∧
    (O₃).IsFutureNullComplete ∧ Nonempty (Icc a b) ∧ CompactSpace (Icc a b) ∧
    ¬ BoundarylessManifold J₁ (Icc a b) ∧
    finrank ℝ (ℝ × P) = finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 2 ∧
    Topology.IsClosedEmbedding ι ∧ IsCompact (range ι) ∧
    (∀ x, ∃ k, (O₃).IsFutureNullNormal J₁ ι x k) ∧
    ∃ hi : IsSpacelikeImmersion J₁ I₃ 2 ι,
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ p k, (O₃).IsFutureNullNormal J₁ ι p k →
        (hi.isIsometricImmersion one_le_two).nullExpansion
          (pseudoLeviCivitaConnection I₃ (ℝ × P)) p k < 0 := by
  let f := (Subtype.val : Icc a b → ℝ)
  let ι := pastHyperbola u₀ ∘ f
  have he : ‖u₀‖ = 1 := by simp
  have hf : ContMDiff J₁ 𝓘(ℝ) 2 f := contMDiff_subtypeVal_Icc
  have hd (x : Icc a b) := mfderiv_comp x
    (((spacelike he).contMDiff (f x)).mdifferentiableAt two_ne_zero)
    ((hf x).mdifferentiableAt two_ne_zero)
  have hinj (x : Icc a b) : Function.Injective (mfderiv J₁ 𝓘(ℝ) f x) :=
    isImmersionOfComplement_subtypeVal_Icc.mfderiv_injective two_ne_zero x
  have hi : IsSpacelikeImmersion J₁ I₃ 2 ι := by
    refine isSpacelikeImmersion_iff.mpr ⟨(spacelike he).contMDiff.comp hf, ?_⟩
    intro x u hu
    unfold ι
    rw [hd x, ContinuousLinearMap.comp_apply]
    exact (spacelike he).pseudoInner_mfderiv_neg
      (fun hz ↦ hu (hinj x (hz.trans (map_zero _).symm)))
  have : Fact (a ≤ b) := ⟨(Fact.out : a < b).le⟩
  have hb : ¬ BoundarylessManifold J₁ (Icc a b) := by
    intro h
    exact ((J₁).isInteriorPoint_iff_not_isBoundaryPoint (⊥ : Icc a b)).mp
      BoundarylessManifold.isInteriorPoint Icc_isBoundaryPoint_bot
  obtain ⟨hS, hn, hr, htime, hnp, hg, -, -, -, -, hc, -, -, hnormal, -⟩ :=
    complete_noncompact_source
  refine ⟨hS, hn, hr, htime, hnp, hg, ⟨⊥⟩, inferInstance, hb, by simp,
    hc.comp isClosed_Icc.isClosedEmbedding_subtypeVal, isCompact_range hi.contMDiff.continuous,
    ?_, hi, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := hnormal (f x)
    refine ⟨k, isFutureNullNormal_iff.mpr ⟨hk.mem_cone, hk.pseudoInner_self, ?_⟩⟩
    intro u
    have hh : pseudoInner ℝ (E := ℝ × P) k (mfderiv J₁ I₃ ι x u) = 0 := by
      unfold ι
      rw [hd x, ContinuousLinearMap.comp_apply]
      exact hk.pseudoInner_mfderiv _
    exact hh
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  intro x k hk
  have hs : Function.Surjective (mfderiv J₁ 𝓘(ℝ) f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv J₁ 𝓘(ℝ) f x).toLinearMap)
      (finrank_euclideanSpace_fin.trans (finrank_self ℝ).symm)).mp (hinj x)
  exact (expansion_comp he hf hi x hs k hk).2

end Three

open Lean in
run_cmd do
  for n in [``Counterexample.NullIndex.inner_shapeTensor_radial,
      ``Counterexample.NullIndex.roundSphere_normalized, ``pastHyperbola,
      ``derivative, ``spacelike, ``isClosedEmbedding_pastHyperbola, ``radial, ``normal_center,
      ``IsIsometricImmersion.nullExpansion_eq_of_inner_shapeTensor, ``expansion_comp,
      ``future_normal, ``complete_noncompact_source, ``complete_source_with_boundary] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.Hyperbola
