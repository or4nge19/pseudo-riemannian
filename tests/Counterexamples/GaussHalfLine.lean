/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.GeodesicSpray
public import tests.Counterexamples.HalfSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The Gauss lemma at the edge of the exponential domain

For the Euclidean metric on the closed half-line the geodesic starting at one with velocity
minus one reaches the boundary at time one. The unrestricted derivative of any map into the
half-line vanishes at a point sent to zero. This computes the two sides of the unrestricted
Gauss identity and separates membership in the exponential domain from interior membership.
-/

@[expose] public section

open Set Filter Manifold Bundle FiberBundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology

noncomputable section

namespace Counterexample.GaussHalfLine

local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "H" => EuclideanHalfSpace 1
local notation "𝓗" => 𝓡∂ 1

/-- The subspace topology is Hausdorff. -/
local instance hausdorff : T2Space H := by unfold EuclideanHalfSpace; infer_instance

/-- The sole coordinate on the model line. -/
def coord : StrongDual ℝ V := EuclideanSpace.proj 0

/-- A vector is determined by its one component. -/
theorem coord_injective : Function.Injective coord := by
  intro u v h
  ext i
  fin_cases i
  exact h

/-- The Euclidean metric `ds²` in the unique coordinate. -/
local instance metric (x : H) : PseudoInnerProductSpace ℝ (TangentSpace 𝓗 x) :=
  ({
    pseudoInnerSL := coord.smulRight coord
    pseudoInner_conj_symm a b := by rw [conj_trivial]; exact mul_comm _ _
    pseudoInner_nondegenerate v h := by
      apply coord_injective
      have he : coord v * 1 = 0 := h !₂[1]
      rwa [map_zero, ← mul_one (coord v)] } : PseudoInnerProductSpace ℝ V)

/-- The global coordinate frame has identity transition maps. -/
theorem frame (x y : H) :
    (trivializationAt V (TangentSpace 𝓗) x).symmL ℝ y = ContinuousLinearMap.id ℝ V := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by trivial),
    tangentBundleCore_coordChange_model_space]

/-- The constant metric is smooth up to the endpoint. -/
local instance regular (n : ℕ∞ω) :
    IsContMDiffPseudoRiemannianBundle 𝓗 n V (TangentSpace 𝓗 : H → Type _) := by
  refine ⟨fun _ ↦ coord.smulRight coord, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  refine (contMDiffAt_const (c := coord.smulRight coord)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [inCoordinates_apply_eq₂ (by trivial) (by trivial) (by trivial)]
  have he (z : V) : (trivializationAt V (TangentSpace 𝓗) x).symm y z = z := by
    rw [← Trivialization.symmL_apply (R := ℝ) _ (by trivial), frame]
    rfl
  simp [he]
  rfl

local notation "D" => pseudoLeviCivitaConnection 𝓗 H

/-- The point with coordinate one. -/
def p : H := ⟨!₂[1], zero_le_one⟩

/-- The incoming unit velocity. -/
def v : V := !₂[-1]

/-- The comparison direction. -/
def w : V := !₂[1]

/-- A unit field on a metric line is parallel. In particular the vertical component of the
spray vanishes at the incoming unit velocity. -/
theorem snd_spray (x : H) : ((D).geodesicSpray ⟨x, v⟩).2 = 0 := by
  let Y : ∀ y : H, TangentSpace 𝓗 y := fun _ ↦ v
  have hd : MDiffAt (T% Y) x := by
    rw [mdifferentiableAt_section]
    simp only [trivializationAt_model_space_apply]
    exact mdifferentiableAt_const
  have hm := (isPseudoMetricCompatible_pseudoLeviCivitaConnection 𝓗 (M := H)).mvfderiv_inner_eq
    Y hd hd
  have hh : (fun y ↦ pseudoInner ℝ (Y y) (Y y)) = fun _ : H ↦ coord v * coord v := rfl
  rw [hh, mvfderiv_const, zero_apply] at hm
  have hz : (0 : ℝ) = coord ((D) Y x v) * (-1) + (-1) * coord ((D) Y x v) := hm
  have he : (D) Y x v = 0 := coord_injective
    (Eq.trans (b := (0 : ℝ)) (by linarith) (map_zero coord).symm)
  rw [snd_geodesicSpray]
  simp only [frame]
  exact (congrArg Neg.neg he).trans neg_zero

/-- The straight segment is an actual spray trajectory all the way to the boundary. -/
theorem expAt_boundary : v ∈ (D).expDomainAt p ∧ (D).expAt p v = 0 := by
  let f : ℝ → V := fun t ↦ w + t • v
  let c : ℝ → TangentBundle 𝓗 H := fun t ↦ ⟨(𝓗).symm (f t), v⟩
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 𝓗 (c t).proj = f t := by
    have h : 0 ≤ f t 0 := by simpa [f, v, w, sub_eq_add_neg] using sub_nonneg.mpr ht.2
    exact (𝓗).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h)
  have h0 : c 0 = ⟨p, v⟩ := by
    have he : f 0 = 𝓗 p := by simp [f, w, p]
    exact congrArg (fun x : H ↦ (⟨x, v⟩ : TangentBundle 𝓗 H))
      ((congrArg (𝓗).symm he).trans ((𝓗).left_inv p))
  have h1 : (c 1).proj = 0 := by
    apply (𝓗).injective
    rw [hf 1 (right_mem_Icc.mpr zero_le_one), modelWithCornersEuclideanHalfSpace_zero]
    apply coord_injective
    simp [f, w, v, coord]
  refine And.imp_right (fun h ↦ h.trans h1) (expAt_of_hasDerivWithinAt (D) c h0 ?_)
  intro t ht
  have hd : HasDerivAt f v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add w
  have hs : (D).geodesicSpray (c t) = (v, (0 : V)) := Prod.ext rfl (snd_spray _)
  rw [hs]
  exact (hd.prodMk (hasDerivAt_const t v)).hasDerivWithinAt.congr
    (fun u hu ↦ Prod.ext (hf u hu) rfl) (Prod.ext (hf t ht) rfl)

/-- A map from a vector space to the half-line has zero unrestricted derivative at a zero:
the sole coordinate there has a local minimum. -/
theorem mfderiv_eq_zero {f : V → H} {u : V} (hu : f u = 0) : mfderiv 𝓘(ℝ, V) 𝓗 f u = 0 := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, V) 𝓗 f u
  · have hm : IsLocalMin (coord ∘ ⇑𝓗 ∘ f) u := by
      refine Eventually.of_forall fun x ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, hu, modelWithCornersEuclideanHalfSpace_zero,
        map_zero]
      exact (f x).2
    have he : mfderiv 𝓗 𝓘(ℝ, V) (⇑𝓗) (f u) = ContinuousLinearMap.id ℝ V :=
      mfderiv_extChartAt_self (I := 𝓗) (x := f u)
    have h := ((HalfSpace.contMDiff_val.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp u
      hd.hasMFDerivAt)
    rw [he] at h
    have hk := hm.hasFDerivAt_eq_zero
      (coord.hasFDerivAt.comp u (hasMFDerivAt_iff_hasFDerivAt.1 h))
    exact ContinuousLinearMap.ext fun z ↦ coord_injective
      ((DFunLike.congr_fun hk z).trans (map_zero coord).symm)
  exact mfderiv_zero_of_not_mdifferentiableAt hd

/-- Interiority is necessary in `inner_mfderiv_expAt_radial`. The two sides at the endpoint
velocity are respectively zero and minus one. -/
theorem gauss_fails :
    v ∈ (D).expDomainAt p ∧ v ∉ interior ((D).expDomainAt p) ∧
    pseudoInner ℝ (mfderiv 𝓘(ℝ, V) 𝓗 (fun u : V ↦ (D).expAt p u) v v)
      (mfderiv 𝓘(ℝ, V) 𝓗 (fun u : V ↦ (D).expAt p u) v w) = 0 ∧
    pseudoInner ℝ (E := TangentSpace 𝓗 p) v w = -1 := by
  have he := mfderiv_eq_zero (f := fun u : V ↦ (D).expAt p u) expAt_boundary.2
  have hr : pseudoInner ℝ (E := TangentSpace 𝓗 p) v w = -1 := mul_one (-1 : ℝ)
  have hz : pseudoInner ℝ (E := TangentSpace 𝓗 ((D).expAt p v)) 0 0 = 0 := by
    suffices coord 0 * coord 0 = 0 from this
    simp
  refine ⟨expAt_boundary.1, fun h ↦ ?_, by rw [he]; exact hz, hr⟩
  have hbad := PseudoRiemannian.inner_mfderiv_expAt_radial h w
  rw [he, hr] at hbad
  exact (by norm_num : (0 : ℝ) ≠ -1) (hz.symm.trans hbad)

end Counterexample.GaussHalfLine
