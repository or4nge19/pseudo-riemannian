/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Pullback

/-!
# The cotangent bundle and its tautological one-form

`CotangentBundle I M` is Mathlib's hom bundle `Hom(TM, M × 𝕜)`: the total space of
`fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x`, a manifold modelled on
`I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)`. There is no new carrier: `T_x M →L[𝕜] 𝕜` **is** the cotangent space,
so the hom bundle is the object, not a bundle canonically isomorphic to it. The bundle of
`1`-forms is a different bundle, isomorphic by `ofSubsingleton`, and choosing it would define
`T*M` by a theorem.

`instTopologicalSpaceCotangentBundle` is the file's one named shortcut instance, and it is
load-bearing: without it the *second*-level search fails, on the bundle of one-forms over `T*M`,
which is an alternating bundle whose base is itself a hom bundle. Delete-tested: the
`FiberBundle`, `VectorBundle`, `ChartedSpace`, `IsManifold` and `ContMDiffVectorBundle` shortcuts
are found without help, so they are not here, and no `set_option synthInstance.maxSize` is used or
needed. The fibre family is written out as a lambda wherever an instance is involved; a named
`abbrev` for it also resolves once the manifold class is in scope, so that is a choice of
spelling and not a workaround.

This file owns:

* `CotangentBundle`, with the shortcut instance for its topology;
* `tautologicalOneForm`, `θ_z = z.2 ∘ T_z π`, with `tautologicalOneForm_apply` (`rfl`);
* `chartRepr_tautologicalOneForm`, "`θ = p dq`" **as a theorem**: in the preferred chart at any
  point, `θ` is the constant-coefficient model form `w ↦ w.2 ∘ pr₁`. Canonical coordinates are a
  readout of the intrinsic definition, never the definition;
* `contMDiffAt_tautologicalOneForm` and the bundled `tautologicalForm`.

Each declaration carries the regularity its own proof consumes: `θ` and its defining identity need
`IsManifold I 1 M`, which is what Mathlib's tangent-bundle instance costs; the chart theorem needs
`IsManifold I 2 M`; only the `C^∞` statements need `IsManifold I ∞ M`. No finite dimension, no
`ℝ`, no completeness, no boundarylessness, no reflexivity.
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {HM : Type*} [TopologicalSpace HM]

/-- The cotangent bundle of `M`: the hom bundle `Hom(TM, M × 𝕜)`, whose fibre at `x` is
`T_x M →L[𝕜] 𝕜`. -/
abbrev CotangentBundle (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] : Type _ :=
  TotalSpace (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)

section OneOrder

variable (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I 1 M]

instance instTopologicalSpaceCotangentBundle :
    TopologicalSpace (TotalSpace (E →L[𝕜] 𝕜)
      (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) :=
  inferInstance

/-- The tautological one-form of `T*M`, fibrewise: `θ_z = z.2 ∘ T_z π`. -/
def tautologicalOneForm (z : CotangentBundle I M) :
    TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z [⋀^Fin 1]→L[𝕜]
      Trivial (CotangentBundle I M) 𝕜 z :=
  (ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I z.proj) (Trivial M 𝕜 z.proj)
      (0 : Fin 1) z.2).compContinuousLinearMap
    (mfderiv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) I
      (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) z)

/-- The defining identity of `θ`, on the nose. -/
theorem tautologicalOneForm_apply (z : CotangentBundle I M)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z) :
    tautologicalOneForm I M z v =
      z.2 (mfderiv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) I
        (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) z (v 0)) :=
  rfl

end OneOrder

section TwoOrder

variable (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I 2 M]

/-- **`θ = p dq`, as a theorem.** In the preferred chart at any `z₀` the representative of `θ` is
the constant-coefficient model one-form `w ↦ w.2 ∘ pr₁` on `E × E^*`. The canonical coordinates
are read off the intrinsic definition; they are not part of it. -/
theorem chartRepr_tautologicalOneForm (z₀ : CotangentBundle I M) {w : E × (E →L[𝕜] 𝕜)}
    (hw : w ∈ (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).target) :
    DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z₀ w =
      ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × (E →L[𝕜] 𝕜)) 𝕜 (0 : Fin 1)
        (w.2.comp (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜))) := by
  have hzs : (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w ∈
      (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).source :=
    (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).map_target hw
  have hzc : (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w ∈
      (chartAt (ModelProd HM (E →L[𝕜] 𝕜)) z₀).source := by
    simpa [extChartAt_source] using hzs
  have hbase := hzc
  rw [FiberBundle.chartedSpace_chartAt] at hbase
  have hb : ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj ∈
      (trivializationAt (E →L[𝕜] 𝕜)
        (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj).baseSet :=
    (trivializationAt (E →L[𝕜] 𝕜)
      (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj).mem_source.mp hbase.1
  have hproj : ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj ∈
      (chartAt HM z₀.proj).source := by
    have h2 : ((trivializationAt (E →L[𝕜] 𝕜)
        (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj)
        ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w)).1 ∈
          (chartAt HM z₀.proj).source := hbase.2.1
    rwa [Trivialization.coe_fst' _ hb] at h2
  have hw2 : ContinuousLinearMap.inCoordinates E (TangentSpace I) 𝕜 (Trivial M 𝕜)
      z₀.proj ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj z₀.proj
      ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj
      ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).2 = w.2 := by
    have h := extChartAt_totalSpace_apply (IB := I) (p := z₀)
      (x := (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w) hb
    rw [(extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).right_inv hw] at h
    exact (congrArg Prod.snd h).symm
  have hcoord := DifferentialForm.coord_compContinuousLinearMap_mfderiv
    (I := I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (I' := I)
    (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x))
    (fun z : CotangentBundle I M ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜
      (TangentSpace I z.proj) (Trivial M 𝕜 z.proj) (0 : Fin 1) z.2) hproj
  have halt := ContinuousAlternatingMap.inCoordinates_ofSubsingleton
    (E₁ := (TangentSpace I : M → Type _)) (E₂ := (Trivial M 𝕜 : M → Type _))
    (F₁ := E) (F₂ := 𝕜) (0 : Fin 1) (x₀ := z₀.proj)
    (x := ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj) (y₀ := z₀.proj)
    (y := ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj)
    ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).2
  have hchart : DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (tautologicalOneForm I M) z₀ w =
      DifferentialForm.coord (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z₀
        ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w) := by
    simp only [DifferentialForm.chartRepr, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq]
  rw [hchart]
  refine hcoord.trans ?_
  rw [Bundle.inTangentCoordinates_mfderiv_proj hzc, halt, hw2,
    ContinuousAlternatingMap.ofSubsingleton_compContinuousLinearMap]

end TwoOrder

section Smooth

variable (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M]

/-- `θ` is `C^∞`. The lift `z ↦ z.2` along `π` is the identity of `T*M`, so the fibre half of
`Bundle.contMDiffAt_totalSpace` for the identity is already the coordinate expression of `θ`:
no chart computation is needed. -/
theorem contMDiffAt_tautologicalOneForm (z₀ : CotangentBundle I M) :
    ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        ((I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)).prod 𝓘(𝕜, (E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜)) ∞
        (fun z ↦ TotalSpace.mk' ((E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜) z
          (tautologicalOneForm I M z)) z₀ := by
  have hf : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) I ∞
      (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) z₀ :=
    Bundle.contMDiffAt_proj _
  refine DifferentialForm.contMDiffAt_compContinuousLinearMap_mfderiv le_rfl (by simp) hf
    (ψ := fun z ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I z.proj)
      (Trivial M 𝕜 z.proj) (0 : Fin 1) z.2) ?_
  have hsnd : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜, E →L[𝕜] 𝕜) ∞
      (fun z ↦ (trivializationAt (E →L[𝕜] 𝕜)
        (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj z).2) z₀ :=
    (Bundle.contMDiffAt_totalSpace.mp contMDiffAt_id).2
  have hpt : ∀ z : CotangentBundle I M,
      ContinuousAlternatingMap.inCoordinates E 𝕜 z₀.proj z.proj z₀.proj z.proj
          (ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I z.proj)
            (Trivial M 𝕜 z.proj) (0 : Fin 1) z.2) =
        ContinuousAlternatingMap.ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)
          (trivializationAt (E →L[𝕜] 𝕜)
            (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj z).2 := fun z ↦
    ContinuousAlternatingMap.inCoordinates_ofSubsingleton (E₁ := (TangentSpace I : M → Type _))
      (E₂ := (Trivial M 𝕜 : M → Type _)) (F₁ := E) (F₂ := 𝕜) (0 : Fin 1) (x₀ := z₀.proj)
      (x := z.proj) (y₀ := z₀.proj) (y := z.proj) z.2
  simp only [hpt]
  exact (ContinuousLinearMap.contMDiff
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := 𝕜)
      (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap).contMDiffAt.comp z₀ hsnd

/-- The tautological one-form as a bundled `C^∞` one-form on `T*M`. -/
def tautologicalForm : DifferentialForm (M := CotangentBundle I M)
    (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 1 ∞ :=
  ⟨tautologicalOneForm I M, fun z₀ ↦ contMDiffAt_tautologicalOneForm I M z₀⟩

end Smooth

end
