/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Local regularity of covariant derivatives

On finite-dimensional real Hausdorff manifolds, the native regularity condition on a set
restricts to open subsets. Cutting off a local section supplies the globally regular test section
required by that condition; locality of a covariant derivative identifies the two outputs near
the point. Thus no extra local regularity assumption on the connection is needed.
-/

public section

open Bundle Filter Set
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)}
  {s t : Set M}

/-- Regularity of a connection restricts to open subsets, using real bump functions. -/
theorem IsCovariantDerivativeOn.contMDiff_mono (hcov : IsCovariantDerivativeOn F cov s)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) (hts : t ⊆ s) (ht : IsOpen t)
    (hn : n + 1 ≤ ∞) : ContMDiffCovariantDerivativeOn F n cov t where
  contMDiff {σ} hσ := by
    intro x hx
    obtain ⟨τ, hτ, _, heq⟩ := hσ.exists_contMDiff_section_eq_nhds ht hx hn
    have hlocal := (hreg.contMDiff hτ.contMDiffOn x (hts hx)).contMDiffAt
      (mem_of_superset (ht.mem_nhds hx) hts)
    apply ContMDiffAt.contMDiffWithinAt
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [ht.mem_nhds hx, eventually_eventually_nhds.mpr heq] with y hy hτeq
    congr 1
    exact (hcov.mono hts).congr_of_eventuallyEq
      ((hσ y hy).contMDiffAt (ht.mem_nhds hy) |>.mdifferentiableAt (by simp))
      ((hτ y).mdifferentiableAt (by simp)) (ht.mem_nhds hy) (hτeq.mono fun _ h ↦ h.symm)

/-- Finite-regularity germs are valid tests for the native connection regularity class. -/
theorem IsCovariantDerivativeOn.contMDiffAt [ContMDiffVectorBundle (n + 1) F V I]
    (hcov : IsCovariantDerivativeOn F cov s)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) {x : M} (hs : s ∈ 𝓝 x)
    {σ : Π x : M, V x} (hσ : CMDiffAt (n + 1) (T% σ) x) (hn : n + 1 < ∞) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
      (fun z ↦ TangentSpace I z →L[ℝ] V z))) x := by
  obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds hn.ne).mp hσ
  obtain ⟨t, htu, ht, hxt⟩ := mem_nhds_iff.mp (inter_mem hu hs)
  have hts : t ⊆ s := htu.trans inter_subset_right
  have hσt := hσu.mono (htu.trans inter_subset_left)
  exact ((hcov.contMDiff_mono hreg hts ht hn.le).contMDiff hσt x hxt).contMDiffAt
    (ht.mem_nhds hxt)

/-- A regular bundled connection preserves the expected finite regularity of germs. -/
theorem CovariantDerivative.contMDiffAt [ContMDiffVectorBundle (n + 1) F V I]
    (cov : CovariantDerivative I F V) [hreg : ContMDiffCovariantDerivative cov n]
    {x : M} {σ : Π x : M, V x} (hσ : CMDiffAt (n + 1) (T% σ) x) (hn : n + 1 < ∞) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
      (fun z ↦ TangentSpace I z →L[ℝ] V z))) x :=
  cov.isCovariantDerivativeOnUniv.contMDiffAt hreg.contMDiff Filter.univ_mem hσ hn
