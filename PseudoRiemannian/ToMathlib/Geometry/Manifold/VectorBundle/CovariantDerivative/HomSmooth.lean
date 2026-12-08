/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Local
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Regularity of induced Hom connections

Two frame evaluations reduce smoothness to the defining Leibniz identity. Over a complete field
this gives regularity on common frame domains. Over the reals, the proved locality theorem
removes the frame restrictions and yields the native connection regularity class, including
finite degrees and smoothness.

The local frame argument is adapted from AutoFormalizer
`e6a5f970c556ae61c99c185707630ee983eb3065`,
`Noether/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/HomSmooth.lean`.
It uses the existing frame criterion and native connection locality, without the source's
local-connection-form stack. Analytic locality is not asserted.
-/

public section

open Bundle Function Set NormedSpace ContinuousLinearMap FiberBundle
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x : M, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle G W] [VectorBundle 𝕜 G W]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]

/-- Local notation for a section of `Hom(V, W)` seen as a map into the total space. -/
local notation "TH% " A => fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ V x →L[𝕜] W x) y (A y)

/-- Local notation for a section of `Hom(TM, Hom(V, W))` seen as a map into the total space. -/
local notation "TTH% " B => fun y ↦ TotalSpace.mk' (E →L[𝕜] F →L[𝕜] G)
  (E := fun x ↦ TangentSpace I x →L[𝕜] V x →L[𝕜] W x) y (B y)

namespace CovariantDerivative

/-- Smoothness of an induced Hom connection follows from the Leibniz identity, tested
on the source and tangent frames of an open common frame domain. -/
theorem contMDiffOn_homBundle_of_subset
    [ContMDiffVectorBundle (n + 1) F V I]
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {t : Set M} (htopen : IsOpen t) (hte : t ⊆ e.baseSet) (htf : t ⊆ f.baseSet)
    [ContMDiffCovariantDerivativeOn F n covV t]
    [ContMDiffCovariantDerivativeOn G n covW t]
    {A : Π x : M, V x →L[𝕜] W x}
    (hA : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1) (TH% A) t) :
    ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] F →L[𝕜] G)) n
      (TTH% fun x ↦ (covV.homBundle covW) A x) t := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n F V I :=
    ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
  have hAn : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n (TH% A) t := hA.of_le le_self_add
  -- Outer readout: against a frame of the tangent bundle.
  refine e.contMDiffOn_hom_section_of_symmL_of_subset htopen hte _ fun w ↦ ?_
  -- Inner readout: against a frame of `V`.
  refine f.contMDiffOn_hom_section_of_symmL_of_subset htopen htf _ fun w' ↦ ?_
  -- The `e`-parallel vector field and the `f`-parallel section of `V`.
  have hX : ContMDiffOn I (I.prod 𝓘(𝕜, E)) n (T% fun y ↦ e.symmL 𝕜 y w) t :=
    (e.contMDiffOn_symmL_const w).mono hte
  have hσ : ContMDiffOn I (I.prod 𝓘(𝕜, F)) (n + 1) (T% fun y ↦ f.symmL 𝕜 y w') t :=
    (f.contMDiffOn_symmL_const w').mono htf
  have hAσ : ContMDiffOn I (I.prod 𝓘(𝕜, G)) (n + 1)
      (T% fun y ↦ A y (f.symmL 𝕜 y w')) t := hA.clm_bundle_apply hσ
  -- The two summands of the readout.
  have h1 : ContMDiffOn I (I.prod 𝓘(𝕜, G)) n
      (T% fun x ↦ covW (fun y ↦ A y (f.symmL 𝕜 y w')) x (e.symmL 𝕜 x w)) t :=
    (ContMDiffCovariantDerivativeOn.contMDiff (F := G) (k := n) (u := t) (cov := covW)
      hAσ).clm_bundle_apply hX
  have h2 : ContMDiffOn I (I.prod 𝓘(𝕜, G)) n
      (T% fun x ↦ A x (covV (fun y ↦ f.symmL 𝕜 y w') x (e.symmL 𝕜 x w))) t :=
    hAn.clm_bundle_apply
      ((ContMDiffCovariantDerivativeOn.contMDiff (F := F) (k := n) (u := t) (cov := covV)
        hσ).clm_bundle_apply hX)
  refine (h1.sub_section h2).congr fun x hx ↦ ?_
  have hAx : MDiffAt (TH% A) x :=
    (hA.contMDiffAt (htopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hσx : MDiffAt (T% fun y ↦ f.symmL 𝕜 y w') x :=
    (hσ.contMDiffAt (htopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have := covV.homBundle_apply covW hAx hσx (e.symmL 𝕜 x w)
  simp only [Pi.sub_apply, TotalSpace.mk'] at *
  rw [this]


end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [ContMDiffVectorBundle (n + 1) F V I]

namespace CovariantDerivative

/-- The induced Hom connection preserves native regularity on every open set.
Real bump locality restricts both input connections to the frames used in the proof. -/
theorem contMDiffCovariantDerivativeOn_homBundle
    (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
    {s : Set M} (hs : IsOpen s) (hn : n + 1 ≤ ∞)
    (hV : ContMDiffCovariantDerivativeOn F n covV s)
    (hW : ContMDiffCovariantDerivativeOn G n covW s) :
    ContMDiffCovariantDerivativeOn (F →L[ℝ] G) n (covV.homBundle covW) s where
  contMDiff {A} hA := by
    intro x hx
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    let f := trivializationAt F V x
    let t := s ∩ (e.baseSet ∩ f.baseSet)
    have ht : IsOpen t := hs.inter (e.open_baseSet.inter f.open_baseSet)
    have hts : t ⊆ s := inter_subset_left
    have hte : t ⊆ e.baseSet := inter_subset_right.trans inter_subset_left
    have htf : t ⊆ f.baseSet := inter_subset_right.trans inter_subset_right
    have hxt : x ∈ t := ⟨hx, mem_baseSet_trivializationAt E (TangentSpace I) x,
      mem_baseSet_trivializationAt F V x⟩
    have : ContMDiffCovariantDerivativeOn F n covV t :=
      covV.isCovariantDerivativeOn.contMDiff_mono hV hts ht hn
    have : ContMDiffCovariantDerivativeOn G n covW t :=
      covW.isCovariantDerivativeOn.contMDiff_mono hW hts ht hn
    have h := covV.contMDiffOn_homBundle_of_subset covW e f ht hte htf (hA.mono hts)
    exact ((h x hxt).contMDiffAt (ht.mem_nhds hxt)).contMDiffWithinAt

/-- Finite and smooth regularity pass from two native connections to their Hom connection. -/
theorem contMDiffCovariantDerivative_homBundle
    (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
    [hV : ContMDiffCovariantDerivative covV n] [hW : ContMDiffCovariantDerivative covW n]
    (hn : n + 1 ≤ ∞) : ContMDiffCovariantDerivative (covV.homBundle covW) n :=
  ⟨covV.contMDiffCovariantDerivativeOn_homBundle covW isOpen_univ hn hV.contMDiff hW.contMDiff⟩

end CovariantDerivative

end Real
