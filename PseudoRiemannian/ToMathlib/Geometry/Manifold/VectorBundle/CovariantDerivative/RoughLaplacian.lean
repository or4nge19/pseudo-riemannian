/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricContraction
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HomTrace

/-!
# Rough Laplacian of a bundle section

The base connection differentiates tangent vectors and the bundle connection differentiates
sections. Only the tangent spaces carry a metric. Its inverse contracts the two tangent slots
of the covariant Hessian, leaving the value in the original fibre, even in infinite rank.

The contraction uses the algebraic bilinear map underlying the Hessian. It requires no
choice of norm on the fibres.

## Main definitions

* `CovariantDerivative.roughLaplacian` is the positive trace convention `tr_g ∇²`.

## Main statements

* `roughLaplacian_map_of_commute` gives naturality for a morphism intertwining the connections.
* `roughLaplacian_map_of_parallel` uses vanishing covariant derivative in the Hom bundle.
* `roughLaplacian_trace` commutes the operator through the trace of an endomorphism.

The proofs work with differentiability of the first derivative at a single point. This permits
connections of low regularity. The first derivative identities are used on a neighbourhood
because connections are only constrained on differentiable germs.
-/

open Bundle FiberBundle Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

public noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)
  {s t : Π y, V y} {x : M}

/-- The first derivative as a section of the Hom bundle. -/
local notation "TD% " A => fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
  (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (A y)

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The rough Laplacian of a section is its covariant Hessian traced in the base metric. -/
@[expose] def roughLaplacian (s : Π y, V y) (x : M) : V x :=
  metricContraction (D.hessian cov s x).toLinearMap₁₂

/-- In algebraic form the rough Laplacian contracts the two derivative slots. -/
theorem roughLaplacian_apply (s : Π y, V y) (x : M) :
    D.roughLaplacian cov s x = metricContraction (D.hessian cov s x).toLinearMap₁₂ :=
  rfl

/-- In a basis and its metric dual each diagonal term occurs once. -/
theorem roughLaplacian_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I x)) (s : Π y, V y) :
    D.roughLaplacian cov s x =
      ∑ i, D.hessian cov s x (b i) (metricForm.dualBasis toBilinForm_nondegenerate b i) :=
  metricContraction_eq_sum b _

/-- The rough Laplacian kills the zero section. -/
@[simp] theorem roughLaplacian_zero : D.roughLaplacian cov 0 = 0 := by
  funext x
  rw [roughLaplacian_apply, hessian, cov.zero, CovariantDerivative.zero, Pi.zero_apply]
  exact metricContraction_zero

/-- A section parallel near a point has vanishing rough Laplacian there. -/
theorem roughLaplacian_eq_zero_of_parallel (h : ∀ᶠ y in 𝓝 x, cov s y = 0) :
    D.roughLaplacian cov s x = 0 := by
  have hd : MDiffAt (TD% (cov s)) x := by
    refine (mdifferentiableAt_zeroSection ℝ
      (fun y : M ↦ TangentSpace I y →L[ℝ] V y)).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy]
    rfl
  rw [roughLaplacian_apply, hessian,
    (D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd
      (mdifferentiableAt_zeroSection ℝ _) univ_mem (σ' := 0) h,
    CovariantDerivative.zero, Pi.zero_apply]
  exact metricContraction_zero

/-- Equality of differentiable germs propagates through both derivatives. -/
theorem roughLaplacian_congr_of_eventuallyEq (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y)
    (hds : MDiffAt (TD% (cov s)) x) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    D.roughLaplacian cov s x = D.roughLaplacian cov t x := by
  have hd : ∀ᶠ y in 𝓝 x, cov s y = cov t y := by
    filter_upwards [hs, eventually_eventually_nhds.mpr hst] with y hsy he
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsy
      (hsy.congr_of_eventuallyEq ?_) univ_mem he
    filter_upwards [he] with z hz using congrArg (TotalSpace.mk' F z) hz.symm
  have hdt : MDiffAt (TD% (cov t)) x := by
    refine hds.congr_of_eventuallyEq ?_
    filter_upwards [hd] with z hz
    rw [hz]
  exact congrArg (fun h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x ↦
      metricContraction h.toLinearMap₁₂)
    ((D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hds hdt univ_mem hd)


section Algebra

variable [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
  [ContMDiffCovariantDerivative cov 1]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The derivative of a twice differentiable section for a `C¹` connection is differentiable. -/
theorem mdifferentiableAt_covariantDerivative (hs : CMDiffAt 2 (T% s) x) :
    MDiffAt (TD% (cov s)) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  exact (cov.contMDiffAt (n := 1) hs
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))).mdifferentiableAt one_ne_zero

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The Hessian commutator on tangent vectors, with the full torsion correction. -/
theorem hessian_sub_hessian_eq_curvatureTensor_sub_torsion [FiniteDimensional ℝ F]
    (hs : CMDiffAt 2 (T% s) x) (u v : TangentSpace I x) :
    D.hessian cov s x u v - D.hessian cov s x v u =
      cov.curvatureTensor x u v (s x) - cov s x (D.torsion x u v) := by
  have hu := mdifferentiableAt_extend I E u
  have hv := mdifferentiableAt_extend I E v
  have h := D.hessian_sub_hessian_eq_curvature_sub_torsion cov s
    (cov.mdifferentiableAt_covariantDerivative hs) hu hv
  rw [← cov.curvatureTensor_apply hu hv hs] at h
  simpa only [extend_apply_self] using h

/-- Additivity of the rough Laplacian on twice differentiable germs. -/
theorem roughLaplacian_add (hs : CMDiffAt 2 (T% s) x) (ht : CMDiffAt 2 (T% t) x) :
    D.roughLaplacian cov (s + t) x = D.roughLaplacian cov s x + D.roughLaplacian cov t x := by
  have hd := cov.mdifferentiableAt_covariantDerivative hs
  have he := cov.mdifferentiableAt_covariantDerivative ht
  have ha := (D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (cov.mdifferentiableAt_covariantDerivative (hs.add_section ht))
    (mdifferentiableAt_add_section hd he) univ_mem
  rw [roughLaplacian, roughLaplacian, roughLaplacian, ← map_add, ← map_add]
  apply congrArg _
  refine congrArg _ ((ha ?_).trans ((D.homBundle cov).isCovariantDerivativeOnUniv.add hd he))
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs,
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp ht] with y hsy hty
  exact cov.isCovariantDerivativeOnUniv.add (hsy.mdifferentiableAt two_ne_zero)
    (hty.mdifferentiableAt two_ne_zero)

/-- Constant scalar multiples pass through the rough Laplacian. -/
theorem roughLaplacian_const_smul (c : ℝ) (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (c • s) x = c • D.roughLaplacian cov s x := by
  have hd := cov.mdifferentiableAt_covariantDerivative hs
  have he : MDiffAt (TD% (c • cov s)) x := mdifferentiableAt_const.smul_section hd
  have ha := (D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (cov.mdifferentiableAt_covariantDerivative (s := c • s) hs.const_smul_section) he univ_mem
  rw [roughLaplacian, roughLaplacian, ← map_smul, ← map_smul]
  apply congrArg _
  refine congrArg _ ((ha ?_).trans
    ((D.homBundle cov).isCovariantDerivativeOnUniv.smul_const c hd))
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs] with y hsy
  exact cov.isCovariantDerivativeOnUniv.smul_const c (hsy.mdifferentiableAt two_ne_zero)

/-- The rough Laplacian respects negation. -/
theorem roughLaplacian_neg (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (-s) x = -D.roughLaplacian cov s x := by
  simpa using D.roughLaplacian_const_smul cov (-1) hs

/-- The rough Laplacian respects subtraction. -/
theorem roughLaplacian_sub (hs : CMDiffAt 2 (T% s) x) (ht : CMDiffAt 2 (T% t) x) :
    D.roughLaplacian cov (s - t) x = D.roughLaplacian cov s x - D.roughLaplacian cov t x := by
  rw [sub_eq_add_neg, D.roughLaplacian_add cov hs ht.neg_section,
    D.roughLaplacian_neg cov ht, sub_eq_add_neg]

/-- The rough Laplacian distributes over finite sums of twice differentiable sections. -/
theorem roughLaplacian_sum {ι : Type*} {a : Finset ι} {σ : ι → Π y, V y}
    (hσ : ∀ i ∈ a, CMDiffAt 2 (T% (σ i)) x) :
    D.roughLaplacian cov (∑ i ∈ a, σ i) x = ∑ i ∈ a, D.roughLaplacian cov (σ i) x := by
  classical
  suffices CMDiffAt 2 (T% (∑ i ∈ a, σ i)) x ∧
      D.roughLaplacian cov (∑ i ∈ a, σ i) x = ∑ i ∈ a, D.roughLaplacian cov (σ i) x from this.2
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, roughLaplacian_zero]
    exact ⟨contMDiffAt_zeroSection ℝ V, rfl⟩
  | insert i a hi ih =>
    obtain ⟨ha, he⟩ := ih fun j hj ↦ hσ j (Finset.mem_insert_of_mem hj)
    have h := hσ i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, D.roughLaplacian_add cov h ha, he]
    exact ⟨h.add_section ha, rfl⟩

end Algebra

section Naturality

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  (cov' : CovariantDerivative I G W)

/-- First derivatives with values in the target bundle. -/
local notation "TW% " A => fun y ↦ TotalSpace.mk' (E →L[ℝ] G)
  (E := fun y ↦ TangentSpace I y →L[ℝ] W y) y (A y)

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- A fibrewise linear map intertwining first derivatives intertwines Hessians. -/
theorem hessian_map_of_commute (L : Π y, V y →ₗ[ℝ] W y)
    (hL : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      cov' (fun z ↦ L z (t z)) y u = L y (cov t y u))
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hds : MDiffAt (TD% (cov s)) x)
    (hdt : MDiffAt (TW% (cov' (fun z ↦ L z (s z)))) x) (u v : TangentSpace I x) :
    D.hessian cov' (fun z ↦ L z (s z)) x u v = L x (D.hessian cov s x u v) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have he : ∀ᶠ y in 𝓝 x, cov' (fun z ↦ L z (s z)) y (Y y) = L y (cov s y (Y y)) :=
    (hL.and hs).mono fun _ h ↦ h.1 s h.2 _
  have hd := hdt.clm_bundle_apply hY
  have hd' : MDiffAt (T% (fun y ↦ L y (cov s y (Y y)))) x := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    rw [hy]
  have h := cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd' univ_mem he
  rw [← extend_apply_self E v, hessian_apply D cov' _ hdt hY, hessian_apply D cov _ hds hY,
    h, hL.self_of_nhds _ (hds.clm_bundle_apply hY), hL.self_of_nhds s hs.self_of_nhds, map_sub]

/-- Naturality under every fibrewise linear map commuting with covariant differentiation. -/
theorem roughLaplacian_map_of_commute (L : Π y, V y →ₗ[ℝ] W y)
    (hL : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      cov' (fun z ↦ L z (t z)) y u = L y (cov t y u))
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hds : MDiffAt (TD% (cov s)) x)
    (hdt : MDiffAt (TW% (cov' (fun z ↦ L z (s z)))) x) :
    D.roughLaplacian cov' (fun z ↦ L z (s z)) x = L x (D.roughLaplacian cov s x) := by
  rw [roughLaplacian_apply, roughLaplacian_apply, map_metricContraction]
  congr 1
  ext u v
  exact D.hessian_map_of_commute cov cov' L hL hs hds hdt u v

/-- For a differentiable parallel Hom section only the source derivative needs regularity. -/
theorem roughLaplacian_map_of_parallel [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    {L : Π y, V y →L[ℝ] W y}
    (hL : ∀ᶠ y in 𝓝 x, MDiffAt (fun z ↦ TotalSpace.mk' (F →L[ℝ] G)
      (E := fun z ↦ V z →L[ℝ] W z) z (L z)) y)
    (hp : ∀ᶠ y in 𝓝 x, cov.homBundle cov' L y = 0)
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hds : MDiffAt (TD% (cov s)) x) :
    D.roughLaplacian cov' (fun z ↦ L z (s z)) x = L x (D.roughLaplacian cov s x) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      cov' (fun z ↦ L z (t z)) y u = L y (cov t y u) := by
    filter_upwards [hL, hp] with y hy hpy
    intro t ht u
    apply sub_eq_zero.mp
    rw [← cov.homBundle_apply cov' hy ht, hpy, zero_apply, zero_apply]
  refine D.roughLaplacian_map_of_commute cov cov' (fun y ↦ (L y).toLinearMap) h hs hds ?_
  refine (hL.self_of_nhds.clm_comp_bundle hds).congr_of_eventuallyEq ?_
  filter_upwards [h, hs] with y hy hsy
  have he : cov' (fun z ↦ L z (s z)) y = (L y).comp (cov s y) :=
    ContinuousLinearMap.ext (hy s hsy)
  exact congrArg (TotalSpace.mk' (E →L[ℝ] G)
    (E := fun z ↦ TangentSpace I z →L[ℝ] W z) y) he

end Naturality


/-- Contraction of a bundle endomorphism commutes with the rough Laplacian. -/
theorem roughLaplacian_trace [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    {A : Π y, V y →L[ℝ] V y}
    (hA : ∀ᶠ y in 𝓝 x, MDiffAt (fun z ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) z (A z)) y)
    (hdA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) y (cov.homBundle cov A y)) x)
    (ht : CMDiffAt 2 (fun y ↦ LinearMap.trace ℝ (V y) (A y).toLinearMap) x) :
    D.roughLaplacian (trivial I M ℝ) (fun y ↦ LinearMap.trace ℝ (V y) (A y).toLinearMap) x =
      LinearMap.trace ℝ (V x) (D.roughLaplacian (cov.homBundle cov) A x).toLinearMap :=
  D.roughLaplacian_map_of_commute (cov.homBundle cov) (trivial I M ℝ)
    (fun y ↦ (LinearMap.trace ℝ (V y)).comp (ContinuousLinearMap.coeLM ℝ))
    (.of_forall fun _ _ h u ↦ cov.mvfderiv_trace h u) hA hdA
    ((contMDiffAt_trivial (n := 1) ht).mdifferentiableAt one_ne_zero)

end CovariantDerivative
