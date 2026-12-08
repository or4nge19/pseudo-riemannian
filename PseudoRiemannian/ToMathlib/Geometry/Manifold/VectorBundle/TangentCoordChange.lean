/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.VerticalLift
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.CoordChange

/-!
# Tangent-bundle trivialization coordinate changes

Two identifications of the tangent bundle's trivialization coordinate change with the manifold's
`tangentCoordChange`. Both are statements about an arbitrary charted space and its tangent bundle:
no jets, no local jet coordinates, no first-order cocycle.

## Main results

* `TangentBundle.tangentCoordChange_eq_tangentBundleCore_coordChange` —
  `tangentCoordChange` *is* `(tangentBundleCore I M).coordChange` between the preferred charts.
* `TangentBundle.coordChangeL_trivializationAt_eq_tangentCoordChange`
  — at an overlap point, the tangent trivializations' `coordChangeL` is `tangentCoordChange`.

These live in Mathlib's `TangentBundle` namespace. The `coordChangeL` rewrite lemmas they use
are on `Trivialization` (`FromMathlib.Topology.VectorBundle.CoordChange`).

## The tangent cocycle of `TM`

The chart transition of the manifold `TM` is `(y, z) ↦ (φ y, Dφ y z)` for the base transition
`φ` (`extChartAt_tangentBundle_comp_symm_apply`), so its derivative sends `(a, b)` to
`(Dφ a, D²φ (a, z) + Dφ b)` (`tangentCoordChange_tangentBundle_apply`, `C²` transitions). Schwarz
on the base transition (`isSymmSndFDerivWithinAt_extChartAt_comp_symm`, corners included through
`range_subset_closure_interior`) makes the fibre block symmetric in the two fibre values
(`tangentCoordChange_tangentBundle_apply_snd_swap`): the canonical flip of `TTM`, in charts. Every
point of the fibre over `x` is read in the chart at any point of that fibre as `(φ_x x, w)`
(`extChartAt_tangentBundle_mk`, `extChartAt_tangentBundle_symm_mk`), and the chart of `TM` at
`p₀` depends on `p₀.proj` alone (`tangentCoordChange_tangentBundle_congr`). Mathlib has neither
`D²φ` in the tangent cocycle nor the flip (grep of the pin for `tangentMap_tangentMap`,
`canonicalFlip`, `tangentCoordChange (I.prod`: no hit).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2013], Ch. 3 (the tangent bundle).
-/

@[expose] public section

open Bundle
open scoped Manifold Topology

namespace TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]

/-- The manifold tangent coordinate change is the tangent bundle core's `coordChange` between the
preferred atlas charts. -/
theorem tangentCoordChange_eq_tangentBundleCore_coordChange {x₀ x₁ x : M} :
    tangentCoordChange I x₀ x₁ x =
      (tangentBundleCore I M).coordChange (achart H x₀) (achart H x₁) x := by
  rfl

/-- At any overlap point `z`, the tangent-bundle trivialization coordinate change from the chart
centered at `x₀` to the chart centered at `x₁` is the manifold tangent coordinate change
`tangentCoordChange I x₀ x₁ z`. -/
theorem coordChangeL_trivializationAt_eq_tangentCoordChange
    {x₀ x₁ z : M} (hz₀ : z ∈ (chartAt H x₀).source) (hz₁ : z ∈ (chartAt H x₁).source) :
    (((trivializationAt E (TangentSpace I) x₀).coordChangeL 𝕜
      (trivializationAt E (TangentSpace I) x₁) z : E →L[𝕜] E)) =
      tangentCoordChange I x₀ x₁ z := by
  have hzT₀ : z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hz₀
  have hzT₁ : z ∈ (trivializationAt E (TangentSpace I) x₁).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hz₁
  rw [Trivialization.coordChangeL_eq_continuousLinearMapAt_comp_symmL
    (𝕜 := 𝕜)
    (e := trivializationAt E (TangentSpace I) x₀)
    (e' := trivializationAt E (TangentSpace I) x₁)
    (x := z) ⟨hzT₀, hzT₁⟩]
  apply ContinuousLinearMap.ext
  intro v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (I := I) (M := M) (b₀ := x₁) (b := z) hz₁]
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (I := I) (M := M) (b₀ := x₀) (b := z) hz₀]
  change tangentCoordChange I z x₁ z (tangentCoordChange I x₀ z z v) =
    tangentCoordChange I x₀ x₁ z v
  simpa using
    (tangentCoordChange_comp (I := I) (w := x₀) (x := z) (y := x₁) (z := z) (v := v)
      (by
        simpa [extChartAt_source (I := I)] using
          (show z ∈ (chartAt H x₀).source ∩ (chartAt H z).source ∩ (chartAt H x₁).source from
            ⟨⟨hz₀, mem_chart_source H z⟩, hz₁⟩)))

/-- On a boundaryless model, `tangentCoordChange` is the unrestricted Fréchet derivative of the
extended-chart transition. -/
theorem tangentCoordChange_eq_fderiv [I.Boundaryless] {x₀ x z : M} :
    fderiv 𝕜 (extChartAt I x ∘ (extChartAt I x₀).symm) (extChartAt I x₀ z) =
      tangentCoordChange I x₀ x z := by
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]

end TangentBundle

section TangentCocycle

open Set
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The chart transition of `TM` is `(y, z) ↦ (φ y, Dφ y z)` for the base transition `φ`. -/
theorem extChartAt_tangentBundle_comp_symm_apply [IsManifold I 1 M] {p p₀ : TangentBundle I M}
    {y : E} (hy : y ∈ (extChartAt I p.proj).target)
    (hy₀ : (extChartAt I p.proj).symm y ∈ (chartAt H p₀.proj).source) (z : E) :
    (extChartAt (I.prod 𝓘(𝕜, E)) p₀ ∘ (extChartAt (I.prod 𝓘(𝕜, E)) p).symm) (y, z) =
      ((extChartAt I p₀.proj ∘ (extChartAt I p.proj).symm) y,
        fderivWithin 𝕜 (extChartAt I p₀.proj ∘ (extChartAt I p.proj).symm) (range I) y z) :=
  Prod.ext rfl ((tangentCoordChange_comp (I := I) ⟨⟨(extChartAt I p.proj).map_target hy,
    mem_extChartAt_source _⟩, by rwa [extChartAt_source]⟩).trans
    (congrArg (fun x ↦ fderivWithin 𝕜 (extChartAt I p₀.proj ∘ (extChartAt I p.proj).symm)
      (range I) x z) ((extChartAt I p.proj).right_inv hy)))

/-- **The tangent cocycle of `TM`**: the derivative of the chart transition `(y, z) ↦ (φ y, Dφ y z)`
at `p` sends `(a, b)` to `(Dφ a, D²φ (a, p) + Dφ b)`. -/
theorem tangentCoordChange_tangentBundle_apply [IsManifold I 2 M] {p p₀ : TangentBundle I M}
    (hp : p.proj ∈ (chartAt H p₀.proj).source) (a b : E) :
    tangentCoordChange (I.prod 𝓘(𝕜, E)) p p₀ p (a, b) =
      (tangentCoordChange I p.proj p₀.proj p.proj a,
        fderivWithin 𝕜 (fderivWithin 𝕜 (extChartAt I p₀.proj ∘ (extChartAt I p.proj).symm)
          (range I)) (range I) (extChartAt I p.proj p.proj) a p.2 +
          tangentCoordChange I p.proj p₀.proj p.proj b) := by
  have hs : extChartAt I p.proj p.proj ∈ range I :=
    extChartAt_target_subset_range _ (mem_extChartAt_target _)
  have hφ := contDiffWithinAt_ext_coord_change (I := I) (n := 2) p₀.proj p.proj
    ⟨mem_extChartAt_target p.proj, by simp [hp]⟩
  have heq : extChartAt (I.prod 𝓘(𝕜, E)) p₀ ∘ (extChartAt (I.prod 𝓘(𝕜, E)) p).symm =ᶠ[
      𝓝[range I ×ˢ univ] extChartAt (I.prod 𝓘(𝕜, E)) p p]
      fun yz : E × E ↦ ((extChartAt I p₀.proj ∘ (extChartAt I p.proj).symm) yz.1,
        fderivWithin 𝕜 (extChartAt I p₀.proj ∘ (extChartAt I p.proj).symm) (range I) yz.1
          yz.2) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.mem_of_superset (Filter.prod_mem_prod (Filter.inter_mem
      (extChartAt_target_mem_nhdsWithin _) (mem_nhdsWithin_of_mem_nhds
        (extChartAt_preimage_mem_nhds' (mem_extChartAt_source _)
          ((chartAt H p₀.proj).open_source.mem_nhds hp)))) Filter.univ_mem)
      fun yz hyz ↦ extChartAt_tangentBundle_comp_symm_apply hyz.1.1 hyz.1.2 yz.2
  rw [tangentCoordChange_def,
    (by rw [ModelWithCorners.range_prod]; simp : range (I.prod 𝓘(𝕜, E)) = range I ×ˢ univ)]
  exact (DFunLike.congr_fun (((((hφ.differentiableWithinAt two_ne_zero).hasFDerivWithinAt.comp
    (extChartAt (I.prod 𝓘(𝕜, E)) p p) hasFDerivWithinAt_fst
      (mapsTo_fst_prod (s := range I) (t := univ))).prodMk
    ((((hφ.fderivWithin_right I.uniqueDiffOn (m := 1) (by norm_num) hs).differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt.comp (extChartAt (I.prod 𝓘(𝕜, E)) p p)
        hasFDerivWithinAt_fst (mapsTo_fst_prod (s := range I) (t := univ))).clm_apply
      hasFDerivWithinAt_snd)).congr_of_eventuallyEq heq
    (heq.eq_of_nhdsWithin ⟨hs, mem_univ _⟩)).fderivWithin
      (I.uniqueDiffOn.prod uniqueDiffOn_univ _ ⟨hs, mem_univ _⟩)) (a, b)).trans
    (Prod.ext rfl ((add_comm _ _).trans (congrArg₂ HAdd.hAdd (congrArg _
      (tangentCoordChange_self (I := I) (mem_extChartAt_source p.proj))) rfl)))

/-- Schwarz for a chart transition of a `C^{minSmoothness 𝕜 2}` manifold: corners are accumulated
by interior points (`range_subset_closure_interior`). -/
theorem isSymmSndFDerivWithinAt_extChartAt_comp_symm [IsManifold I (minSmoothness 𝕜 2) M]
    {x x₀ : M} (hx : x ∈ (chartAt H x₀).source) :
    IsSymmSndFDerivWithinAt 𝕜 (extChartAt I x₀ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) :=
  (contDiffWithinAt_ext_coord_change (n := minSmoothness 𝕜 2) x₀ x
    ⟨mem_extChartAt_target x, by simp [hx]⟩).isSymmSndFDerivWithinAt le_rfl I.uniqueDiffOn
    (I.range_subset_closure_interior (extChartAt_target_subset_range _ (mem_extChartAt_target _)))
    (extChartAt_target_subset_range _ (mem_extChartAt_target _))

/-- **The flip symmetry of the tangent cocycle of `TM`**: at two points of one fibre, the fibre
block of the transition swaps the two fibre values (Schwarz on the base transition). -/
theorem tangentCoordChange_tangentBundle_apply_snd_swap [IsManifold I (minSmoothness 𝕜 2) M]
    {p₀ : TangentBundle I M} {x : M} (hx : x ∈ (chartAt H p₀.proj).source) (u u' b : E) :
    (tangentCoordChange (I.prod 𝓘(𝕜, E)) (⟨x, u⟩ : TangentBundle I M) p₀ ⟨x, u⟩ (u', b)).2 =
      (tangentCoordChange (I.prod 𝓘(𝕜, E)) (⟨x, u'⟩ : TangentBundle I M) p₀ ⟨x, u'⟩ (u, b)).2 := by
  rw [tangentCoordChange_tangentBundle_apply hx, tangentCoordChange_tangentBundle_apply hx]
  exact congrArg (· + _) (isSymmSndFDerivWithinAt_extChartAt_comp_symm hx u' u)

/-- The chart of `TM` at `p₀` depends on `p₀.proj` alone. -/
theorem tangentCoordChange_tangentBundle_congr [IsManifold I 2 M] {p₀ p₀' : TangentBundle I M}
    (h : p₀.proj = p₀'.proj) (p : TangentBundle I M) :
    tangentCoordChange (I.prod 𝓘(𝕜, E)) p p₀ = tangentCoordChange (I.prod 𝓘(𝕜, E)) p p₀' := by
  obtain ⟨x, u⟩ := p₀
  obtain ⟨x', u'⟩ := p₀'
  obtain rfl : x = x' := h
  rfl

/-- A point of the fibre over `x` is read in the chart at any point of that fibre as
`(φ_x x, w')`. -/
theorem extChartAt_tangentBundle_mk [IsManifold I 1 M] (x : M) (w w' : E) :
    extChartAt (I.prod 𝓘(𝕜, E)) (⟨x, w⟩ : TangentBundle I M) ⟨x, w'⟩ = (extChartAt I x x, w') :=
  Prod.ext (by rw [FiberBundle.extChartAt]; simp)
    ((extChartAt_totalSpace_apply_snd _ _).trans
      (TangentBundle.trivializationAt_self_snd (⟨x, w'⟩ : TangentBundle I M)))

/-- The inverse chart of `TM` at a point over `x` sends `(φ_x x, u)` to `⟨x, u⟩`. -/
theorem extChartAt_tangentBundle_symm_mk [IsManifold I 1 M] (x : M) (w u : E) :
    (extChartAt (I.prod 𝓘(𝕜, E)) (⟨x, w⟩ : TangentBundle I M)).symm (extChartAt I x x, u) =
      ⟨x, u⟩ :=
  (congrArg (extChartAt (I.prod 𝓘(𝕜, E)) (⟨x, w⟩ : TangentBundle I M)).symm
    (extChartAt_tangentBundle_mk x w u).symm).trans
    ((extChartAt (I.prod 𝓘(𝕜, E)) (⟨x, w⟩ : TangentBundle I M)).left_inv
      (mem_extChartAt_source (⟨x, u⟩ : TangentBundle I M)))

end TangentCocycle
