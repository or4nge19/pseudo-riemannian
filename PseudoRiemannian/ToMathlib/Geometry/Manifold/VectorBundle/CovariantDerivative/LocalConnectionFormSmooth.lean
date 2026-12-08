/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Local
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalConnectionForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.TrivializationSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Regularity of local connection forms

The connection form evaluated on a frame section is its covariant derivative. The native
frame criterion therefore turns connection regularity into regularity of the connection form.
Only the model fibre must be finite-dimensional in this local argument. Over finite-dimensional
real Hausdorff manifolds, connection locality derives the required frame-domain regularity
from the global native regularity class, including finite degrees and smoothness.

Adapted from `AutoFormalizer@e6a5f970c556ae61c99c185707630ee983eb3065`,
`Noether/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LocalConnectionFormSmooth.lean`.
Pin adaptations: public modules, native imports, reuse of the existing frame criterion, and
the real global corollaries via the proved locality theorem. The flat-frame identity is from
`noether@0c6658be97fefc99e8fadcb08239fe88eb287601`,
`Noether/FromMathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Lift.lean`, with public
modules, native imports, and omission of unused topological group and scalar action hypotheses.
Neither source's transformation-law or lift stack is needed.

The same frame decomposition `∇σ = d^e σ + Γ_e σ` lowers connection regularity:
`CovariantDerivative.ContMDiffCovariantDerivative.of_le` proves the statement announced in the
docstring of Mathlib's `ContMDiffCovariantDerivativeOn`, and the instances
`ContMDiffCovariantDerivative.instOfTwo` (`2 ⇒ 1`) and `instOfThree` (`3 ⇒ 2`) remove the
separate lower-degree connection binders from statements about curvature and its derivative.
-/

public section

open Bundle Function Set ContinuousLinearMap
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace Bundle.Trivialization

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- **A frame is parallel for its own flat derivative.** -/
theorem flatCovariantDerivative_symmL_const (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (w : F) {x : M} (hx : x ∈ e.baseSet) :
    e.flatCovariantDerivative I (fun y ↦ e.symmL 𝕜 y w) x = 0 := by
  ext u
  simp only [flatCovariantDerivative, mvfderiv, Filter.EventuallyEq.mfderiv_eq
    (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
      e.continuousLinearMapAt_symmL (R := 𝕜) hy w :
      (fun y ↦ e.continuousLinearMapAt 𝕜 y (e.symmL 𝕜 y w)) =ᶠ[𝓝 x] fun _ ↦ w),
    mfderiv_const, ContinuousLinearMap.comp_apply, zero_apply]
  exact map_zero (e.symmL 𝕜 x)

end Bundle.Trivialization

namespace CovariantDerivative

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (hcov : IsCovariantDerivativeOn F cov e.baseSet)

variable (I) in
/-- **Connection coefficients are covariant derivatives of the frame.** -/
theorem localConnectionForm_symmL {x : M} (hx : x ∈ e.baseSet) (w : F) :
    localConnectionForm I e hcov x (e.symmL 𝕜 x w) = cov (fun y ↦ e.symmL 𝕜 y w) x := by
  have hσ := ((e.contMDiffOn_symmL_const (I := I) (n := 1) w).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt one_ne_zero
  rw [localConnectionForm_apply e hcov hx hσ, e.flatCovariantDerivative_symmL_const w hx,
    sub_zero]

variable {n : ℕ∞ω} [IsManifold I 1 M] [ContMDiffVectorBundle (n + 1) F V I]

variable (I) in
/-- **Regular connection coefficients on an open frame domain** are detected by their
evaluations on frame sections, which have the extra derivative required by the connection. -/
theorem contMDiffOn_localConnectionForm_of_subset {t : Set M} (ht : IsOpen t)
    (hte : t ⊆ e.baseSet) [ContMDiffCovariantDerivativeOn F n cov t] :
    ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x
        (localConnectionForm I e hcov x)) t := by
  have : ContMDiffVectorBundle n F V I :=
    ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
  refine e.contMDiffOn_hom_section_of_symmL_of_subset ht hte _ fun w ↦ ?_
  refine (ContMDiffCovariantDerivativeOn.contMDiff (F := F) (k := n) (u := t) (cov := cov)
    ((e.contMDiffOn_symmL_const w).mono hte)).congr fun x hx ↦ ?_
  rw [localConnectionForm_symmL I e hcov (hte hx) w]

variable (I) in
/-- **The local connection form inherits connection regularity** on its frame domain. -/
theorem contMDiffOn_localConnectionForm [ContMDiffCovariantDerivativeOn F n cov e.baseSet] :
    ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x
        (localConnectionForm I e hcov x)) e.baseSet :=
  contMDiffOn_localConnectionForm_of_subset I e hcov e.open_baseSet subset_rfl

variable (I) in
/-- Regularity of connection coefficients at each point of the open frame domain. -/
theorem contMDiffAt_localConnectionForm [ContMDiffCovariantDerivativeOn F n cov e.baseSet]
    {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun y ↦ V y →L[𝕜] TangentSpace I y →L[𝕜] V y) y
        (localConnectionForm I e hcov y)) x :=
  (contMDiffOn_localConnectionForm I e hcov).contMDiffAt (e.open_baseSet.mem_nhds hx)

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [ContMDiffVectorBundle (n + 1) F V I]

namespace CovariantDerivative

/-- **Global connection regularity gives regular local coefficients.** Real bump locality
supplies the frame-domain hypothesis from the native global regularity class. -/
theorem contMDiffOn_localConnectionForm_of_contMDiff
    (cov : CovariantDerivative I F V) [hreg : ContMDiffCovariantDerivative cov n]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (hn : n + 1 ≤ ∞) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
        (E := fun x ↦ V x →L[ℝ] TangentSpace I x →L[ℝ] V x) x
        (localConnectionForm I e cov.isCovariantDerivativeOn x)) e.baseSet := by
  have : ContMDiffCovariantDerivativeOn F n cov e.baseSet :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono hreg.contMDiff (subset_univ _)
      e.open_baseSet hn
  exact contMDiffOn_localConnectionForm I e cov.isCovariantDerivativeOn

/-- Pointwise regularity of the local coefficients of a globally regular connection. -/
theorem contMDiffAt_localConnectionForm_of_contMDiff
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (hn : n + 1 ≤ ∞)
    {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
        (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) y
        (localConnectionForm I e cov.isCovariantDerivativeOn y)) x :=
  (cov.contMDiffOn_localConnectionForm_of_contMDiff e hn).contMDiffAt
    (e.open_baseSet.mem_nhds hx)

/-- **A `C^n` connection is `C^m` for every `m ≤ n`**, the lowering announced in the docstring
of Mathlib's `ContMDiffCovariantDerivativeOn`. In a frame `e`, `∇σ` is the flat derivative of the
coordinates of `σ`, which loses one derivative of the `C^{m+1}` section, plus the connection form
of `e` applied to `σ`, whose coefficients have the regularity `C^n` of the connection. The bundle
must be `C^{n+1}`, so that `C^{n+1}` frames exist to test the connection on; real bump locality
uses `n + 1 ≤ ∞`. -/
theorem ContMDiffCovariantDerivative.of_le (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov n] {m : ℕ∞ω} (hmn : m ≤ n) (hn : n + 1 ≤ ∞) :
    ContMDiffCovariantDerivative cov m := by
  have : ContMDiffVectorBundle (m + 1) F V I :=
    ContMDiffVectorBundle.of_le (n := n + 1) (add_le_add_left hmn 1)
  refine ⟨⟨fun {σ} hσ x _ ↦ ?_⟩⟩
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  have hU : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  have hσ' (y : M) : CMDiffAt (m + 1) (T% σ) y := (hσ y (mem_univ y)).contMDiffAt Filter.univ_mem
  have hflat : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y
        (e.flatCovariantDerivative I σ y)) x :=
    ((e.contMDiffCovariantDerivativeOn_flatCovariantDerivative (I := I) (n := m)).contMDiff
      (hσ.mono (subset_univ _)) x hx).contMDiffAt hU
  have hΓσ := ((cov.contMDiffAt_localConnectionForm_of_contMDiff e hn hx).of_le
    hmn).clm_bundle_apply ((hσ' x).of_le le_self_add)
  refine ((hflat.add_section hΓσ).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU] with y hy
  rw [eq_flatCovariantDerivative_add_localConnectionForm e cov.isCovariantDerivativeOn hy
    ((hσ' y).mdifferentiableAt (by simp))]
  rfl

end CovariantDerivative

end Real

section Lowering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] (cov : CovariantDerivative I F V)

namespace CovariantDerivative

/-- A `C²` connection on a `C³` bundle over a `C³` manifold is `C¹`. -/
instance ContMDiffCovariantDerivative.instOfTwo [IsManifold I 3 M] [ContMDiffVectorBundle 3 F V I]
    [ContMDiffCovariantDerivative cov 2] : ContMDiffCovariantDerivative cov 1 := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (2 + 1) F V I := by norm_num; infer_instance
  exact ContMDiffCovariantDerivative.of_le cov (n := 2) (by norm_num) (by norm_num)

/-- A `C³` connection on a `C⁴` bundle over a `C⁴` manifold is `C²`. -/
instance ContMDiffCovariantDerivative.instOfThree [IsManifold I 4 M] [ContMDiffVectorBundle 4 F V I]
    [ContMDiffCovariantDerivative cov 3] : ContMDiffCovariantDerivative cov 2 := by
  have : IsManifold I (3 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (3 + 1) F V I := by norm_num; infer_instance
  exact ContMDiffCovariantDerivative.of_le cov (n := 3) (by norm_num) (by norm_num)

end CovariantDerivative

end Lowering
