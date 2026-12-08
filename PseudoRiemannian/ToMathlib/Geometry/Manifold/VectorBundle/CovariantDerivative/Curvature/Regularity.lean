/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth

/-!
# Regularity of the curvature tensor

A `C²` connection on a `C³` bundle over a `C³` manifold has a `C¹` curvature tensor (the
connection is then also `C¹`, `ContMDiffCovariantDerivative.instOfTwo`). Local
frames read the tensor as the actual commutator of frame fields, whose regularity follows from
the native connection regularity class on open sets. A `C¹` curvature section is exactly what
the induced Hom connections need to differentiate curvature.

The regularity of a hom section is stated through its action on regular sections
(`contMDiffAt_hom_section_of_apply` in `Mathlib/Geometry/Manifold/VectorBundle/Hom.lean`). At this
pin, the norm on a three-fold nested space of continuous linear maps is not found by instance
search, so the model `E →L E →L F →L F` of the curvature section is never written: the frame
criteria build it generically, and the induced Hom connections accept the result.

## Main statements

* `CovariantDerivative.contMDiffOn_curvature`: the commutator of `C²` fields on a `C³` section is
  `C¹` on any open set.
* `CovariantDerivative.contMDiffOn_curvatureTensor_apply`: inserting a `C²` field into the
  curvature tensor gives a `C¹` section of `Hom(TM, End V)`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (curvature tensor).
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 3 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 2]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle 3 F V I] in
/-- **The curvature commutator is `C¹`** for `C²` direction fields and a `C³` section, on any
open set. The two inner derivatives use the `C²` connection and the outer one its `C¹` class;
the bracket of `C²` fields on a `C³` manifold is `C¹`. Fibres of any rank are allowed, so the
`C¹` class is a hypothesis here (on a finite-rank `C³` bundle it follows from the `C²` one,
`ContMDiffCovariantDerivative.instOfTwo`). -/
theorem contMDiffOn_curvature [ContMDiffCovariantDerivative cov 1] {t : Set M} (ht : IsOpen t)
    {X Y : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} (hX : CMDiff[t] 2 (T% X)) (hY : CMDiff[t] 2 (T% Y))
    (hσ : CMDiff[t] 3 (T% σ)) : CMDiff[t] 1 (T% (cov.curvature X Y σ)) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  have h1 : ContMDiffCovariantDerivativeOn F 1 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have h2 : ContMDiffCovariantDerivativeOn F 2 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have hDσ := h2.contMDiff (σ := σ) hσ
  have hDY : CMDiff[t] 2 (T% (fun y ↦ cov σ y (Y y))) := hDσ.clm_bundle_apply hY
  have hDX : CMDiff[t] 2 (T% (fun y ↦ cov σ y (X y))) := hDσ.clm_bundle_apply hX
  have hbr : CMDiff[t] 1 (T% (VectorField.mlieBracket I X Y)) := by
    intro y hy
    have hXy := (hX.contMDiffAt (ht.mem_nhds hy))
    have hYy := (hY.contMDiffAt (ht.mem_nhds hy))
    exact (hXy.mlieBracket_vectorField (m := 1) (n := 2) hYy (by norm_num)).contMDiffWithinAt
  have hA : CMDiff[t] 1 (T% (fun y ↦ cov (fun z ↦ cov σ z (Y z)) y (X y))) :=
    (h1.contMDiff (σ := fun z ↦ cov σ z (Y z))
      (by rw [one_add_one_eq_two]; exact hDY)).clm_bundle_apply
      (hX.of_le (by norm_num))
  have hB : CMDiff[t] 1 (T% (fun y ↦ cov (fun z ↦ cov σ z (X z)) y (Y y))) :=
    (h1.contMDiff (σ := fun z ↦ cov σ z (X z))
      (by rw [one_add_one_eq_two]; exact hDX)).clm_bundle_apply
      (hY.of_le (by norm_num))
  have hC : CMDiff[t] 1 (T% (fun y ↦ cov σ y (VectorField.mlieBracket I X Y y))) :=
    (hDσ.of_le (by norm_num)).clm_bundle_apply hbr
  exact (hA.sub_section hB).sub_section hC

/-- **Inserting a `C²` field into curvature gives a `C¹` section** of `Hom(TM, End V)`, on any
open set. Frames read the section as the commutator of the field with frame fields. -/
theorem contMDiffOn_curvatureTensor_apply {t : Set M} (ht : IsOpen t)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[t] 2 (T% Y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) t := by
  intro x hx
  let eT := trivializationAt E (TangentSpace I : M → Type _) x
  let eV := trivializationAt F V x
  let s := t ∩ (eT.baseSet ∩ eV.baseSet)
  have hs : IsOpen s := ht.inter (eT.open_baseSet.inter eV.open_baseSet)
  have hxs : x ∈ s := ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x,
    FiberBundle.mem_baseSet_trivializationAt F V x⟩
  have hsT : s ⊆ eT.baseSet := inter_subset_right.trans inter_subset_left
  have hsV : s ⊆ eV.baseSet := inter_subset_right.trans inter_subset_right
  have h : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) s := by
    refine eT.contMDiffOn_hom_section_of_symmL_of_subset hs hsT _ fun a ↦ ?_
    refine eV.contMDiffOn_hom_section_of_symmL_of_subset hs hsV _ fun c ↦ ?_
    have ha : CMDiff[s] 2 (T% (fun y ↦ eT.symmL ℝ y a)) :=
      (eT.contMDiffOn_symmL_const a).mono hsT
    have hc : CMDiff[s] 3 (T% (fun y ↦ eV.symmL ℝ y c)) :=
      (eV.contMDiffOn_symmL_const c).mono hsV
    refine (cov.contMDiffOn_curvature hs (hY.mono inter_subset_left) ha hc).congr fun y hy ↦ ?_
    have hy' := hs.mem_nhds hy
    rw [cov.curvatureTensor_apply
      (((hY.mono inter_subset_left).contMDiffAt hy').mdifferentiableAt (by simp))
      ((ha.contMDiffAt hy').mdifferentiableAt (by simp))
      ((hc.contMDiffAt hy').of_le (by norm_num))]
  exact (h.contMDiffAt (hs.mem_nhds hxs)).contMDiffWithinAt

end CovariantDerivative
