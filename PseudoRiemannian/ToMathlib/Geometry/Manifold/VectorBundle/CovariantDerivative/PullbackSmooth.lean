/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackLocal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.TrivializationSmooth

/-!
# Regularity of pullback connections

The fixed-frame formula proves regularity for arbitrary sections along a map. The local
result works over any complete scalar field and does not require a finite-dimensional base.
For a finite-dimensional real Hausdorff target, connection locality gives the global native
regularity class. The source manifold remains arbitrary.
-/

public noncomputable section

open Bundle FiberBundle Set ContinuousLinearMap
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I']

namespace CovariantDerivative

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {n : ℕ∞ω} [ContMDiffVectorBundle (n + 1) F V I']

/-- **Regularity of the native pullback connection on a frame domain.** Only the model fibre
must be finite-dimensional. The section need not be the pullback of an ambient section. -/
theorem contMDiffCovariantDerivativeOn_pullback (cov : CovariantDerivative I' F V)
    (f : C^1⟮I, M; I', M'⟯) (hf : ContMDiff I I' (n + 1) f)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    [ContMDiffCovariantDerivativeOn F n cov e.baseSet] :
    ContMDiffCovariantDerivativeOn F n (cov.pullback f) (f ⁻¹' e.baseSet) where
  contMDiff {σ} hσ := by
    have : ContMDiffVectorBundle (n + 1) F ((f : M → M') *ᵖ V) I :=
      ContMDiffVectorBundle.pullback_of_contMDiff hf
    have : ContMDiffVectorBundle n F V I' :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have : ContMDiffVectorBundle n F ((f : M → M') *ᵖ V) I :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have hopen : IsOpen (f ⁻¹' e.baseSet) := e.open_baseSet.preimage f.contMDiff.continuous
    have hflat := (e.pullback f).contMDiffCovariantDerivativeOn_flatCovariantDerivative
      (I := I) (n := n)
    have hflatσ := hflat.contMDiff hσ
    intro x hx
    have hσx := hσ.contMDiffAt (hopen.mem_nhds hx)
    have hσlift := (contMDiffAt_section_pullback_iff ((hf x).of_le le_self_add)).mp
      (hσx.of_le le_self_add)
    have hΓ := (contMDiffAt_localConnectionForm I' e cov.isCovariantDerivativeOn hx).comp x
      ((hf x).of_le (show n ≤ n + 1 from le_self_add))
    have hA := hΓ.clm_bundle_apply (F₂ := E' →L[𝕜] F)
      (E₂ := fun y ↦ TangentSpace I' y →L[𝕜] V y) hσlift
    rw [contMDiffAt_hom_bundle] at hA
    have hdf := (hf x).mfderiv_const (m := n) le_rfl
    let A (y : M) : TangentSpace I' (f y) →L[𝕜] V (f y) :=
      localConnectionForm I' e cov.isCovariantDerivativeOn (f y) (σ y)
    let C (y : M) : TangentSpace I y →L[𝕜] ((f : M → M') *ᵖ V) y :=
      (A y).comp (mfderiv I I' f y)
    have hC : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
        (fun y ↦ TotalSpace.mk' (E →L[𝕜] F) y (C y)) x := by
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, (hA.2.clm_comp hdf).congr_of_eventuallyEq ?_⟩
      filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((trivializationAt E' (TangentSpace I') (f x)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E' (TangentSpace I') (f x)))] with y hy
      change inCoordinates E (TangentSpace I) F V x y (f x) (f y)
        ((A y).comp (mfderiv I I' f y)) = _
      exact inCoordinates_comp x (f x) (f x) hy (mfderiv I I' f y) (A y)
    refine ((hflatσ.contMDiffAt (hopen.mem_nhds hx)).add_section hC).contMDiffWithinAt.congr
      (fun y hy ↦ ?_) ?_
    · exact congrArg (TotalSpace.mk' (E →L[𝕜] F) y)
        (cov.pullback_eq_flat_add_localConnectionForm f e hy
          ((hσ.contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp)))
    · exact congrArg (TotalSpace.mk' (E →L[𝕜] F) x)
        (cov.pullback_eq_flat_add_localConnectionForm f e hx
          (hσx.mdifferentiableAt (by simp)))

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I'] [IsManifold I' 1 M']
  {n : ℕ∞ω} [ContMDiffVectorBundle (n + 1) F V I'] [IsManifold I' (n + 1) M']

namespace CovariantDerivative

/-- **Native regularity passes to pullback connections.** Localizing the original connection
uses real bump functions on the target; no finite-dimensionality of the source is needed. -/
theorem contMDiffCovariantDerivative_pullback (cov : CovariantDerivative I' F V)
    [hreg : ContMDiffCovariantDerivative cov n] (f : C^1⟮I, M; I', M'⟯)
    (hf : ContMDiff I I' (n + 1) f) (hn : n + 1 ≤ ∞) :
    ContMDiffCovariantDerivative (cov.pullback f) n where
  contMDiff := ⟨fun {σ} hσ x _ ↦ by
    let e := trivializationAt F V (f x)
    have : ContMDiffCovariantDerivativeOn F n cov e.baseSet :=
      cov.isCovariantDerivativeOnUniv.contMDiff_mono hreg.contMDiff (subset_univ _)
        e.open_baseSet hn
    have hlocal := (cov.contMDiffCovariantDerivativeOn_pullback f hf e).contMDiff
      (hσ.mono (subset_univ _))
    have hx : x ∈ f ⁻¹' e.baseSet := mem_baseSet_trivializationAt F V (f x)
    have hpoint := hlocal.contMDiffAt
      ((e.open_baseSet.preimage f.contMDiff.continuous).mem_nhds hx)
    exact hpoint.contMDiffWithinAt⟩

end CovariantDerivative

end Real
