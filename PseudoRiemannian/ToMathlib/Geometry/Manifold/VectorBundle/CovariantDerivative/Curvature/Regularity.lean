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

A `C²` connection on a finite-rank `C³` bundle over a `C³` manifold has a `C¹` curvature tensor
(the connection is then also `C¹`, by
`CovariantDerivative.ContMDiffCovariantDerivative.instOfTwo`). Local frames read the tensor as
the commutator of frame fields, whose regularity follows from that of the connection on open
sets. A `C¹` curvature section is what the induced Hom connections need to differentiate
curvature. The same frame argument one derivative lower makes the curvature tensor of a `C¹`
connection, on a `C²` bundle over a `C²` manifold, a continuous section, which is what the
curvature term of an index form needs along a curve; the coordinate formula
`CovariantDerivative.continuousLinearMapAt_curvatureTensor` asks a boundaryless model, the frame
argument does not.

## Main statements

* `CovariantDerivative.contMDiffOn_curvature`: the commutator of `C²` fields on a `C³` section is
  `C¹` on any open set.
* `CovariantDerivative.contMDiffOn_curvatureTensor_apply`: inserting a `C²` field into the
  curvature tensor gives a `C¹` section of `Hom(TM, End V)`.
* `CovariantDerivative.continuousOn_curvature`,
  `CovariantDerivative.continuousOn_curvatureTensor_apply`: one derivative lower, a `C¹`
  connection on a `C²` bundle over a `C²` manifold has a continuous curvature tensor, corners
  included.
* `CovariantDerivative.continuousOn_curvatureTensor_apply_apply_apply`: curvature evaluated on
  continuous sections is continuous.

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
/-- The curvature commutator is `C¹` for `C²` direction fields and a `C³` section, on any
open set. The two inner derivatives use the `C²` connection and the outer one its `C¹` class;
the bracket of `C²` fields on a `C³` manifold is `C¹`. Fibres of any rank are allowed, so the
`C¹` class is a hypothesis here (on a finite-rank `C³` bundle it follows from the `C²` one,
`CovariantDerivative.ContMDiffCovariantDerivative.instOfTwo`). -/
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

/-- Inserting a `C²` field into curvature gives a `C¹` section of `Hom(TM, End V)`, on any open
set. Frames read the section as the commutator of the field with frame fields. -/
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

namespace CovariantDerivative

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

/-- The curvature commutator is continuous for `C¹` direction fields and a `C²` section, for a
`C¹` connection, on any open set: the two inner derivatives use the `C¹` connection, the outer
one its `C⁰` class, and the bracket of `C¹` fields on a `C²` manifold is continuous. -/
theorem continuousOn_curvature {t : Set M} (ht : IsOpen t) {X Y : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} (hX : CMDiff[t] 1 (T% X)) (hY : CMDiff[t] 1 (T% Y))
    (hσ : CMDiff[t] 2 (T% σ)) : CMDiff[t] 0 (T% (cov.curvature X Y σ)) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : IsManifold I (0 + 1) M := by norm_num; infer_instance
  have : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have : ContMDiffCovariantDerivative cov 0 :=
    ContMDiffCovariantDerivative.of_le cov (n := 1) (by norm_num) (by norm_num)
  have h0 : ContMDiffCovariantDerivativeOn F 0 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have h1 : ContMDiffCovariantDerivativeOn F 1 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have hDσ := h1.contMDiff (σ := σ) (by rw [one_add_one_eq_two]; exact hσ)
  have hDY : CMDiff[t] 1 (T% (fun y ↦ cov σ y (Y y))) := hDσ.clm_bundle_apply hY
  have hDX : CMDiff[t] 1 (T% (fun y ↦ cov σ y (X y))) := hDσ.clm_bundle_apply hX
  have hbr : CMDiff[t] 0 (T% (VectorField.mlieBracket I X Y)) := by
    intro y hy
    have hXy := (hX.contMDiffAt (ht.mem_nhds hy))
    have hYy := (hY.contMDiffAt (ht.mem_nhds hy))
    exact (hXy.mlieBracket_vectorField (m := 0) (n := 1) hYy (by norm_num)).contMDiffWithinAt
  have hA : CMDiff[t] 0 (T% (fun y ↦ cov (fun z ↦ cov σ z (Y z)) y (X y))) :=
    (h0.contMDiff (σ := fun z ↦ cov σ z (Y z)) (by rw [zero_add]; exact hDY)).clm_bundle_apply
      (hX.of_le (by norm_num))
  have hB : CMDiff[t] 0 (T% (fun y ↦ cov (fun z ↦ cov σ z (X z)) y (Y y))) :=
    (h0.contMDiff (σ := fun z ↦ cov σ z (X z)) (by rw [zero_add]; exact hDX)).clm_bundle_apply
      (hY.of_le (by norm_num))
  have hC : CMDiff[t] 0 (T% (fun y ↦ cov σ y (VectorField.mlieBracket I X Y y))) :=
    (hDσ.of_le (by norm_num)).clm_bundle_apply hbr
  exact (hA.sub_section hB).sub_section hC

/-- Inserting a `C¹` field into the curvature of a `C¹` connection gives a continuous section of
`Hom(TM, End V)`, on any open set. -/
theorem continuousOn_curvatureTensor_apply {t : Set M} (ht : IsOpen t)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[t] 1 (T% Y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 0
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
  have h : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) s := by
    refine eT.contMDiffOn_hom_section_of_symmL_of_subset hs hsT _ fun a ↦ ?_
    refine eV.contMDiffOn_hom_section_of_symmL_of_subset hs hsV _ fun c ↦ ?_
    have ha : CMDiff[s] 1 (T% (fun y ↦ eT.symmL ℝ y a)) :=
      (eT.contMDiffOn_symmL_const a).mono hsT
    have hc : CMDiff[s] 2 (T% (fun y ↦ eV.symmL ℝ y c)) :=
      (eV.contMDiffOn_symmL_const c).mono hsV
    refine (cov.continuousOn_curvature hs (hY.mono inter_subset_left) ha hc).congr fun y hy ↦ ?_
    have hy' := hs.mem_nhds hy
    rw [cov.curvatureTensor_apply
      (((hY.mono inter_subset_left).contMDiffAt hy').mdifferentiableAt (by simp))
      ((ha.contMDiffAt hy').mdifferentiableAt (by simp))
      ((hc.contMDiffAt hy').of_le (by norm_num))]
  exact (h.contMDiffAt (hs.mem_nhds hxs)).contMDiffWithinAt

/-- **Curvature evaluated on continuous sections is continuous**: for continuous fields `X`, `Y`
and a continuous section `σ` on `t`, the section `x ↦ R(X x, Y x) σ x` is continuous on `t`, for a
`C¹` connection on a `C²` bundle over a `C²` manifold with corners. In a frame `eᵢ` of `TM`,
`R(X, Y)σ = Σᵢ Yⁱ R(X, eᵢ)σ` with continuous coefficients, and `R(·, eᵢ)` is continuous
(`CovariantDerivative.continuousOn_curvatureTensor_apply`). -/
theorem continuousOn_curvatureTensor_apply_apply_apply {t : Set M}
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} (hX : CMDiff[t] 0 (T% X))
    (hY : CMDiff[t] 0 (T% Y)) (hσ : CMDiff[t] 0 (T% σ)) :
    CMDiff[t] 0 (T% (fun x ↦ cov.curvatureTensor x (X x) (Y x) (σ x))) := by
  intro x₀ hx₀
  let eT := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis ℝ E
  have hU : eT.baseSet ∈ 𝓝 x₀ :=
    eT.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀)
  -- the coordinates of `Y` in the frame at `x₀` are continuous within `t` at `x₀`
  have hc (i : Fin (Module.finrank ℝ E)) :
      ContMDiffWithinAt I 𝓘(ℝ) 0 (fun x ↦ b.repr (eT ⟨x, Y x⟩).2 i) t x₀ :=
    ContMDiffAt.comp_contMDiffWithinAt x₀
      ((LinearMap.toContinuousLinearMap (b.coord i)).contMDiff _)
      ((contMDiffWithinAt_section_iff ..).mp (hY x₀ hx₀))
  -- `R(eᵢ)` on the frame field `eᵢ` is continuous near `x₀`
  have hR (i : Fin (Module.finrank ℝ E)) :
      CMDiffAt[t] 0 (T% (fun x ↦ cov.curvatureTensor x (eT.symmL ℝ x (b i)) (X x) (σ x))) x₀ :=
    ((((cov.continuousOn_curvatureTensor_apply eT.open_baseSet
      (eT.contMDiffOn_symmL_const (b i))).contMDiffAt hU).contMDiffWithinAt
        (s := t)).clm_bundle_apply (hX x₀ hx₀)).clm_bundle_apply (hσ x₀ hx₀)
  have hsum := ContMDiffWithinAt.sum_section (s := Finset.univ)
    (t := fun i x ↦ (b.repr (eT ⟨x, Y x⟩).2 i) • -cov.curvatureTensor x (eT.symmL ℝ x (b i))
      (X x) (σ x)) fun i _ ↦ (hc i).smul_section (hR i).neg_section
  -- the expansion of `R(X, Y)σ` in the frame, on its domain
  have key (x : M) (hx : x ∈ eT.baseSet) : cov.curvatureTensor x (X x) (Y x) (σ x) =
      ∑ i, b.repr (eT ⟨x, Y x⟩).2 i • -cov.curvatureTensor x (eT.symmL ℝ x (b i)) (X x) (σ x) := by
    have hYx : Y x = ∑ i, b.repr (eT ⟨x, Y x⟩).2 i • eT.symmL ℝ x (b i) := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr, eT.symmL_apply hx, eT.symm_apply_apply_mk hx]
    conv_lhs => rw [hYx, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, cov.curvatureTensor_swap x (X x), neg_apply]
  refine hsum.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with x hx
    rw [key x hx]
  · rw [key x₀ (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀)]

end Continuous

end CovariantDerivative
