/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.Orientation.FrameSign
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Density

/-!
# The twisted top form of a density

Bourbaki, *Variétés* 10.3.3: a density with the `|det|` law is a twisted top form, the inverse of
`DifferentialForm.orientedDensity`. No density carrier: a density stays a function of tangent
frames (`Density.lean`). This file owns:

* `DifferentialForm.ofDensity` (definition): against an orientation `o` of the model, at `x`,
  `o.frameSign e • ρ x e • det_e` on the model basis `e = finBasisOfFinrankEq`; the witness of
  `Orientation.exists_eq_frameSign_smul`. Odd in `o` (`DifferentialForm.ofDensity_neg`).
* `DifferentialForm.orientedDensity_ofDensity`: its oriented density is `ρ`, for every
  orientation field.
* `Manifold.chartDensity_extChartAt`: the chart density at the chart image of `y` is `ρ y e`
  scaled by `|det|` of the chart transition.
* `DifferentialForm.chartRepr_ofDensity_ite`: carried along the charts from `x`, its chart
  representative at `x` is `o.frameSign e • det_e` times the chart density of `ρ` at `x`
  (`Orientation.frameSign_ite_comp` and the law).
* `DifferentialForm.contMDiffAt_ofDensity_iff`, `DifferentialForm.contMDiffAt_ofDensity`
  (**regularity**): the carried form is `C^m` at `x` iff the chart density of `ρ` at `x` is `C^m`
  within `range I` at the chart centre.

**Hypotheses.**
* The `|det|` law of `ρ` in `orientedDensity_ofDensity`: FORCED (without it `ρ` is not
  determined by its value on one frame; `ρ x b = (b 0)²` on `ℝ` is not `orientedDensity` of any
  top form).
* The `|det|` law in the regularity theorems: FORCED (paper: `M = ℝ` with the atlas `{id, 2x}`,
  `chartAt y = id` for `y < 0` and `2x` for `y ≥ 0`, `ρ y b = a(y) (b 0)²` with `a = 4` on
  `y < 0` and `1` on `y ≥ 0`: the chart density at `0` is `1`, while the carried form reads
  `2 dx` left of `0` and `dx` right of it).
* `IsManifold I 1 M`, `FiniteDimensional ℝ E`, `finrank ℝ E = n`: ROUTE/definition
  (`chartDensity`, `Orientation ℝ E (Fin n)`, the model basis).
* Regularity of the chart density at the centre: FORCED (it is the converse,
  `contMDiffAt_ofDensity_iff`).
-/

@[expose] public section

open Set Module Function Bundle Filter
open scoped Manifold Topology ContDiff

noncomputable section

section OfDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The model basis on which a density is read. -/
local notation "𝐞" => finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)

/-- **The twisted top form of a density** (Bourbaki, *Variétés* 10.3.3): at `x` and against the
orientation `o`, `o.frameSign e • ρ x e • det_e` on the model basis `e`; odd in `o`
(`ofDensity_neg`), and for `ρ` with the `|det|` law its oriented density is `ρ` again
(`orientedDensity_ofDensity`), for every orientation field. -/
def DifferentialForm.ofDensity (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x : M)
    (o : Orientation ℝ E (Fin n)) : TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x :=
  o.frameSign (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) •
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).detCLM.smulRight
      (ρ x (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

/-- The twisted top form of a density is odd in the orientation. -/
theorem DifferentialForm.ofDensity_neg (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x : M)
    (o : Orientation ℝ E (Fin n)) :
    DifferentialForm.ofDensity I ρ x (-o) = -DifferentialForm.ofDensity I ρ x o := by
  unfold DifferentialForm.ofDensity
  rw [Orientation.frameSign_neg]
  exact neg_smul _ _

/-- The twisted top form of a density on a frame: `o.frameSign e * det_e v` times `ρ x e`. -/
theorem DifferentialForm.ofDensity_apply (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x : M)
    (o : Orientation ℝ E (Fin n)) (v : Fin n → TangentSpace I x) :
    DifferentialForm.ofDensity I ρ x o v =
      (o.frameSign 𝐞 * 𝐞.det v) • ρ x 𝐞 := by
  rw [← smul_smul]
  rfl

/-- **Densities are twisted top forms**: the oriented density of `ofDensity ρ` is `ρ`, for every
orientation field, when `ρ` has the `|det|` law. -/
theorem DifferentialForm.orientedDensity_ofDensity
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (o : M → Orientation ℝ E (Fin n)) :
    DifferentialForm.orientedDensity I o (fun x ↦ DifferentialForm.ofDensity I ρ x (o x)) =
      ρ := by
  funext x b
  have hb : ⇑(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)) ∘ 𝐞 = b :=
    funext fun i ↦ 𝐞.constr_basis ℝ b i
  calc DifferentialForm.orientedDensity I o (fun x ↦ DifferentialForm.ofDensity I ρ x (o x)) x b
      = (o x).frameSign b • DifferentialForm.ofDensity I ρ x (o x) b := rfl
    _ = |(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)).det| •
          ((o x).frameSign 𝐞 • DifferentialForm.ofDensity I ρ x (o x) 𝐞) :=
      (congrArg (fun c ↦ (o x).frameSign c • DifferentialForm.ofDensity I ρ x (o x) c)
        hb).symm.trans ((o x).frameSign_comp_smul _ 𝐞 _)
    _ = |(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)).det| • ρ x 𝐞 :=
      congrArg (|(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)).det| • ·)
        ((congrArg ((o x).frameSign 𝐞 • ·) (DifferentialForm.ofDensity_apply I ρ x (o x) 𝐞)).trans
          (by rw [smul_smul, ← mul_assoc, Orientation.frameSign_mul_frameSign_basis, one_mul,
            𝐞.det_self, one_smul]))
    _ = ρ x b := (hρ x _ 𝐞).symm.trans (congrArg (ρ x) hb)

variable [IsManifold I 1 M]

/-- The chart density at `x` of a density with the `|det|` law, at the chart image of `y`: the
density at `y` on the model basis, scaled by `|det|` of the chart transition. -/
theorem Manifold.chartDensity_extChartAt {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    Manifold.chartDensity I ρ x (extChartAt I x y) =
      |(tangentCoordChange I x y y).det| • ρ y 𝐞 := by
  rw [Manifold.chartDensity, (extChartAt I x).left_inv hy]
  exact hρ y _ 𝐞

/-- **The chart reading of the carried twisted top form**: carried along the charts from `x`,
`ofDensity ρ` reads in the chart at `x` as `o.frameSign e • det_e` times the chart density of
`ρ` at `x`. -/
theorem DifferentialForm.chartRepr_ofDensity_ite {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) (o : Orientation ℝ E (Fin n))
    {x y : M} (hy : y ∈ (extChartAt I x).source) :
    DifferentialForm.chartRepr I (fun y ↦ DifferentialForm.ofDensity I ρ y
        (if 0 < (tangentCoordChange I x y y).det then o else -o)) x (extChartAt I x y) =
      o.frameSign 𝐞 • 𝐞.detCLM.smulRight (Manifold.chartDensity I ρ x (extChartAt I x y)) := by
  ext v
  have hd : 𝐞.det (fun i ↦ tangentCoordChange I x y y (v i)) =
      (tangentCoordChange I x y y).det * 𝐞.detCLM v :=
    𝐞.det_comp _ v
  rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ hy]
  refine (DifferentialForm.ofDensity_apply I ρ y _ _).trans ?_
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply,
    Manifold.chartDensity_extChartAt I hρ hy, smul_smul, smul_smul,
    (o.frameSign_ite_comp (Manifold.det_tangentCoordChange_ne_zero I
      ⟨hy, mem_extChartAt_source y⟩) 𝐞).symm.trans (Orientation.frameSign_comp _ _ 𝐞)]
  congr 1
  linear_combination
    (if 0 < (tangentCoordChange I x y y).det then o else -o).frameSign 𝐞 * hd -
      (if 0 < (tangentCoordChange I x y y).det then o else -o).frameSign 𝐞 * 𝐞.detCLM v *
        sign_mul_abs (tangentCoordChange I x y y).det

/-- **Regularity of the twisted top form, both ways**: carried along the charts from `x`, the
twisted top form of a density with the `|det|` law is `C^m` at `x` iff its chart density at `x`
is `C^m` within `range I` at the centre. -/
theorem DifferentialForm.contMDiffAt_ofDensity_iff
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x : M} {m : ℕ∞ω}
    (o : Orientation ℝ E (Fin n)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin n]→L[ℝ] W) y (DifferentialForm.ofDensity I ρ y
        (if 0 < (tangentCoordChange I x y y).det then o else -o))) x ↔
      ContDiffWithinAt ℝ m (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x) := by
  have heq : DifferentialForm.chartRepr I (fun y ↦ DifferentialForm.ofDensity I ρ y
      (if 0 < (tangentCoordChange I x y y).det then o else -o)) x =ᶠ[𝓝[range I] extChartAt I x x]
        fun z ↦ o.frameSign 𝐞 • 𝐞.detCLM.smulRight (Manifold.chartDensity I ρ x z) :=
    eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun z hz ↦
      (congrArg _ ((extChartAt I x).right_inv hz).symm).trans
        ((DifferentialForm.chartRepr_ofDensity_ite I hρ o ((extChartAt I x).map_target hz)).trans
          (congrArg (fun w ↦ o.frameSign 𝐞 • 𝐞.detCLM.smulRight (Manifold.chartDensity I ρ x w))
            ((extChartAt I x).right_inv hz)))
  have hx : extChartAt I x x ∈ range I := extChartAt_target_subset_range x
    (mem_extChartAt_target x)
  have hev : ∀ w : W, (o.frameSign 𝐞 • ContinuousAlternatingMap.apply ℝ E W 𝐞)
      (o.frameSign 𝐞 • 𝐞.detCLM.smulRight w) = w := fun w ↦ by
    rw [_root_.smul_apply, ContinuousAlternatingMap.apply_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply, smul_smul,
      smul_smul, Orientation.frameSign_mul_frameSign_basis, one_mul,
      Module.Basis.detCLM_apply, 𝐞.det_self, one_smul]
  rw [DifferentialForm.contMDiffAt_iff_contDiffWithinAt_chartRepr I]
  refine ⟨fun h ↦ ((h.congr_of_eventuallyEq_of_mem heq.symm hx).continuousLinearMap_comp
    (o.frameSign 𝐞 • ContinuousAlternatingMap.apply ℝ E W 𝐞)).congr (fun z _ ↦ (hev _).symm)
      (hev _).symm, fun h ↦ (h.continuousLinearMap_comp (o.frameSign 𝐞 •
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ W (Fin n)).flip
          𝐞.detCLM).comp (ContinuousLinearMap.toSpanSingletonCLE :
            W ≃L[ℝ] (ℝ →L[ℝ] W)).toContinuousLinearMap)).congr_of_eventuallyEq_of_mem
      (heq.trans (Eventually.of_forall fun w ↦ ContinuousAlternatingMap.ext fun v ↦ rfl)) hx⟩

/-- **Regularity of the twisted top form**: a density with the `|det|` law whose chart density at
`x` is `C^m` at the centre within the model range has a `C^m` reading against any orientation
carried along the charts from `x`. -/
theorem DifferentialForm.contMDiffAt_ofDensity
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x : M} {m : ℕ∞ω}
    (hc : ContDiffWithinAt ℝ m (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x))
    (o : Orientation ℝ E (Fin n)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin n]→L[ℝ] W) y (DifferentialForm.ofDensity I ρ y
        (if 0 < (tangentCoordChange I x y y).det then o else -o))) x :=
  (DifferentialForm.contMDiffAt_ofDensity_iff I hρ o).2 hc

end OfDensity
