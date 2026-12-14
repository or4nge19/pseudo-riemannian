/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib.Analysis.SpecialFunctions.Arsinh
import tests.Counterexamples.Minkowski
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Compactness in Penrose's theorem

In Minkowski space the past branch of the unit hyperbola in a timelike plane has a
normal through every point of the spatial orthogonal complement of that plane.
The resulting radial fields determine the expansion in every future null direction.
With two spatial dimensions this gives a properly embedded, noncompact trapped curve
in a future null complete spacetime with noncompact Cauchy slices.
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

/-- Along each future null normal the expansion equals minus the time component
of the normal divided by the positive time component of the inward radius. -/
theorem expansion (he : ‖e‖ = 1) (hi : IsSpacelikeImmersion 𝓘(ℝ) I₀ 2 (pastHyperbola e))
    (x : ℝ) (k : ℝ × F) (hk : (O).IsFutureNullNormal 𝓘(ℝ) (pastHyperbola e) x k) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k = -k.1 / Real.cosh x := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  have ht : 0 < k.1 := by
    have hg : 0 < pseudoInner ℝ k τ := (mem_coneStructure_ofField_cone.mp hk.mem_cone).2
    simpa using hg
  obtain ⟨q, a, -, hq, heq, hn⟩ := normal_center he x k ht (fun u ↦ hk.pseudoInner_mfderiv u)
  obtain ⟨b, hb⟩ := exists_basis_pseudoInner_eq_neg_one
    (V := TangentSpace 𝓘(ℝ) x) (fun u hu ↦ hi.pseudoInner_metric_neg one_le_two hu)
  have he' : h.nullExpansion Dg x (a • k) = -1 := by
    refine (h.nullExpansion_eq_sum Dg b hb (a • k)).trans ?_
    have hs (i : Fin (finrank ℝ (TangentSpace 𝓘(ℝ) x))) :
        pseudoInner ℝ (h.shapeTensor Dg x (b i) (b i)) (a • k) = -1 := by
      have hN := inner_shapeTensor_radial
        (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₀) h (q := q)
        hn (b i) (b i)
      exact (congrArg (fun z : ℝ × F ↦ pseudoInner ℝ (h.shapeTensor Dg x (b i) (b i)) z)
        heq.symm).trans (hN.trans ((hb i i).trans (ite_eq_left rfl)))
    refine (Finset.sum_congr rfl fun i _ ↦ hs i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
    have hdim : finrank ℝ (TangentSpace 𝓘(ℝ) x) = 1 := finrank_self ℝ
    rw [hdim]
    norm_num
  have hscale : a * h.nullExpansion Dg x k = -1 :=
    (h.nullExpansion_smul Dg a (p := x) k).symm.trans he'
  have ht' : a * k.1 = Real.cosh x := by
    have hqk := congrArg Prod.fst heq
    simpa [pastHyperbola, hq] using hqk.symm
  apply (eq_div_iff (Real.cosh_pos _).ne').mpr
  rw [← ht', ← mul_assoc, mul_comm _ a, hscale, neg_one_mul]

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
  let w : ℝ × P := k
  have ht : 0 < w.1 := by
    have hh : 0 < pseudoInner ℝ w ((1, 0) : ℝ × P) :=
      (mem_coneStructure_ofField_cone.mp hk.mem_cone).2
    simpa using hh
  exact (expansion he hi x w hk).trans_lt
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (Real.cosh_pos _))

end Three

open Lean in
run_cmd do
  for n in [``Counterexample.NullIndex.inner_shapeTensor_radial,
      ``Counterexample.NullIndex.roundSphere_normalized, ``pastHyperbola,
      ``derivative, ``spacelike, ``isClosedEmbedding_pastHyperbola, ``radial, ``normal_center,
      ``expansion, ``future_normal, ``complete_noncompact_source] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.Hyperbola
