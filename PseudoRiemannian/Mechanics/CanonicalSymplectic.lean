/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.MinSmoothness
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.CotangentBundle
public import PseudoRiemannian.Mechanics.Hamiltonian

/-!
# The canonical symplectic manifold

`ω := -dθ` on `T*M` is a closed nondegenerate two-form (`isSymplectic_canonicalTwoForm`): the
witness that `DifferentialForm.IsSymplectic` and the Hamiltonian layer above it are about
something. It is the canonical structure, not a model-space example — `M` is an arbitrary
manifold with corners over an arbitrary nontrivially normed field, at the regularity `d` needs.

The whole computation is one identity. `chartRepr_tautologicalOneForm` says that in the preferred
chart at any point `θ` is the *constant-coefficient* linear map `modelLiouville`, `w ↦ w.2 ∘ pr₁`;
so its chartwise derivative is `modelLiouville` itself, at every point of the chart target
(`fderivWithin_chartRepr_tautologicalOneForm_of_mem`), and the value of `ω`, its nondegeneracy and
its closedness are three readouts of that. The value is read at the chart centre. Closedness is
read off the whole target: there `chartRepr_extDeriv_eventuallyEq` makes the chart representative
of `dθ` the *constant* `alternatizeUncurryFin modelLiouville`, so `d(dθ) = 0` is `fderivWithin` of
a constant — it does **not** go through `d ∘ d = 0`, whose regularity hypothesis is the field
class this file does not assume. In particular `ω_z((v, β), (w, γ)) = γ v - β w`, which is
Darboux's normal form at every point, obtained rather than assumed.

Hypotheses, and what each is for: `IsManifold I (minSmoothness 𝕜 ∞) M` is what `d` costs — `C^∞`
over `ℝ` and `ℂ`, analytic otherwise, since `minSmoothness` is Mathlib's name for the regularity
at which the second derivative is symmetric, which is what makes `d` chart-independent;
`SeparatingDual 𝕜 E` is what nondegeneracy costs, and it sits on the nondegeneracy theorem and its
consumers alone, never on a definition. There is **no** `IsRCLikeNormedField`, no finite dimension,
no `ℝ`, no `CompleteSpace`, no boundarylessness and no reflexivity: nondegeneracy here is
injectivity of `ω♭` (McDuff–Salamon), and only the `♯` direction would need more.

This file owns:

* `modelLiouville`, the constant model one-form on `E × E^*`, with its two `rfl` readouts;
* `instIsManifoldMinSmoothnessTwoCotangentBundle`, the one place `IsRCLikeNormedField 𝕜` is
  cased on, and `instIsManifoldInftyOfMinSmoothness`;
* `fderivWithin_chartRepr_tautologicalOneForm_of_mem`, its value at the centre
  `fderivWithin_chartRepr_tautologicalOneForm`, and `extDeriv_tautologicalOneForm_apply`;
* `canonicalTwoForm` (`ω = -dθ`), `canonicalTwoForm_apply`,
  `chartRepr_extDeriv_tautologicalOneForm_eventuallyEq` and
  `extDeriv_extDeriv_tautologicalOneForm` (the chart route to closedness),
  `extDeriv_canonicalTwoForm` and `extDerivₗ_canonicalTwoForm` (closedness),
  `isNondegenerate_canonicalTwoForm`, and `isSymplectic_canonicalTwoForm`;
* the consumers that stop being vacuous: `isHamiltonian_canonicalTwoForm_unique`
  (`IsHamiltonian.unique` at `ω`, consuming nondegeneracy alone) and
  `lieDeriv_canonicalTwoForm_eq_zero` (`θ_X ω = 0` at `ω`, consuming closedness alone).
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The model Liouville one-form on `E × E^*`: at `(q, p)` it is `p ∘ pr₁`. It is a continuous
*linear* function of the base point, which is why `d` of it is constant. -/
def modelLiouville (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : (E × (E →L[𝕜] 𝕜)) →L[𝕜] ((E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E × (E →L[𝕜] 𝕜)) (F := 𝕜)
        (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.compL 𝕜 (E × (E →L[𝕜] 𝕜)) E 𝕜).flip
      (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜))) ∘L
    ContinuousLinearMap.snd 𝕜 E (E →L[𝕜] 𝕜)

/-- `modelLiouville` as a one-slot alternating map. -/
theorem modelLiouville_apply (u : E × (E →L[𝕜] 𝕜)) :
    modelLiouville 𝕜 E u = ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × (E →L[𝕜] 𝕜)) 𝕜
      (0 : Fin 1) (u.2.comp (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜))) := rfl

/-- `λ_(q, p)(v) = p v_q`. -/
theorem modelLiouville_apply_apply (u : E × (E →L[𝕜] 𝕜)) (a : Fin 1 → E × (E →L[𝕜] 𝕜)) :
    modelLiouville 𝕜 E u a = u.2 (a 0).1 := rfl

variable {HM : Type*} [TopologicalSpace HM]
  (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [hM : IsManifold I (minSmoothness 𝕜 ∞) M]

/-- `minSmoothness 𝕜 n` is `n` over `ℝ` and `ℂ` and `ω` otherwise, so it is never below `n`: the
regularity `d` asks for implies the `C^∞` one the bundled statements below are stated at. -/
instance instIsManifoldInftyOfMinSmoothness : IsManifold I ∞ M := hM.of_le le_minSmoothness

/-- `T*M` carries the regularity `d` asks for. This is the one declaration that cases on
`IsRCLikeNormedField 𝕜`: under it `minSmoothness 𝕜 2` is `2` and Mathlib's hom-bundle chain
applies, and without it every `minSmoothness 𝕜 m` is `ω`, where the hypothesis on `M` is
analyticity and the chain applies at `ω`. -/
instance instIsManifoldMinSmoothnessTwoCotangentBundle :
    IsManifold (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (minSmoothness 𝕜 2) (CotangentBundle I M) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · have := h
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  · have hω : ∀ m : ℕ∞ω, minSmoothness 𝕜 m = ω := fun m ↦ by simp [minSmoothness, h]
    have : IsManifold I ω M := by rw [← hω ∞]; exact hM
    rw [hω 2]
    infer_instance

/-- The chartwise derivative of `θ` is the constant model `modelLiouville` at **every** point of
the chart target: there `θ` *is* that linear map, by `chartRepr_tautologicalOneForm`. -/
theorem fderivWithin_chartRepr_tautologicalOneForm_of_mem (z₀ : CotangentBundle I M)
    {w : E × (E →L[𝕜] 𝕜)} (hw : w ∈ (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).target) :
    fderivWithin 𝕜 (DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (tautologicalOneForm I M) z₀) (range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))) w
      = modelLiouville 𝕜 E := by
  have heq : DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (tautologicalOneForm I M) z₀ =ᶠ[𝓝[range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))] w]
        ⇑(modelLiouville 𝕜 E) :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hw)
      fun _ hy ↦ chartRepr_tautologicalOneForm I M z₀ hy
  rw [heq.fderivWithin_eq (chartRepr_tautologicalOneForm I M z₀ hw)]
  exact ContinuousLinearMap.fderivWithin _
    ((I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)).uniqueDiffOn _ (extChartAt_target_subset_range z₀ hw))

/-- The same at the chart centre, which is the point `extDeriv` differentiates at. -/
theorem fderivWithin_chartRepr_tautologicalOneForm (z₀ : CotangentBundle I M) :
    fderivWithin 𝕜 (DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (tautologicalOneForm I M) z₀) (range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)))
        (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀ z₀) = modelLiouville 𝕜 E :=
  fderivWithin_chartRepr_tautologicalOneForm_of_mem I M z₀ (mem_extChartAt_target z₀)

/-- `dθ_z((v, β), (w, γ)) = β w - γ v`: the alternatization of the constant model. -/
theorem extDeriv_tautologicalOneForm_apply (z : CotangentBundle I M)
    (v w : E × (E →L[𝕜] 𝕜)) :
    DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z ![v, w] =
      v.2 w.1 - w.2 v.1 := by
  have hd : DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z =
      ContinuousAlternatingMap.alternatizeUncurryFin (modelLiouville 𝕜 E) := by
    rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) _ z,
      fderivWithin_chartRepr_tautologicalOneForm I M z]
  have hv : ContinuousAlternatingMap.alternatizeUncurryFin (modelLiouville 𝕜 E) ![v, w] =
      v.2 w.1 - w.2 v.1 := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp [Fin.sum_univ_two, Fin.removeNth, modelLiouville_apply_apply, sub_eq_add_neg]
  exact (congrArg (fun g ↦ g ![v, w]) hd).trans hv

/-- The canonical symplectic form `ω = -dθ` of `T*M`. -/
def canonicalTwoForm : DifferentialForm (M := CotangentBundle I M)
    (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 2 ∞ :=
  -(DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (m := ∞) (n := ∞) (by simp)
    (tautologicalForm I M))

/-- `ω_z((v, β), (w, γ)) = γ v - β w`, at every point of every `T*M`: Darboux's normal form,
obtained and not assumed. -/
theorem canonicalTwoForm_apply (z : CotangentBundle I M) (v w : E × (E →L[𝕜] 𝕜)) :
    canonicalTwoForm I M z ![v, w] = w.2 v.1 - v.2 w.1 := by
  have h : canonicalTwoForm I M z ![v, w] =
      -(DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z
        ![v, w]) := rfl
  rw [h, extDeriv_tautologicalOneForm_apply]
  ring

/-- In the preferred chart at any centre, `dθ` is the **constant** alternating map
`alternatizeUncurryFin (modelLiouville 𝕜 E)`: `chartRepr_extDeriv_eventuallyEq` reads the chart
representative of `dθ` off the chartwise derivative of `θ`, which is that constant everywhere on
the chart target. -/
theorem chartRepr_extDeriv_tautologicalOneForm_eventuallyEq (z₀ : CotangentBundle I M) :
    DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M)) z₀
      =ᶠ[𝓝[range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))] (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀ z₀)]
        fun _ ↦ ContinuousAlternatingMap.alternatizeUncurryFin (modelLiouville 𝕜 E) := by
  have hσ : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      ((I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)).prod 𝓘(𝕜, (E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜)) 1
      (fun y ↦ TotalSpace.mk' ((E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜) y
        (tautologicalOneForm I M y)) z₀ :=
    (contMDiffAt_tautologicalOneForm I M z₀).of_le (by simp)
  filter_upwards [DifferentialForm.chartRepr_extDeriv_eventuallyEq
      (I := I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) hσ,
    extChartAt_target_mem_nhdsWithin z₀] with w hw hwt
  rw [hw]
  show ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin 𝕜 (DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (tautologicalOneForm I M) z₀) (range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))) w) = _
  rw [fderivWithin_chartRepr_tautologicalOneForm_of_mem I M z₀ hwt]

/-- `d(dθ) = 0`, pointwise and **through the chart identity**: the chart representative of `dθ` is
constant near the centre, and `fderivWithin` of a constant is `0`. No use is made of
`extDerivₗ_comp_extDerivₗ`, whose regularity hypothesis `minSmoothness 𝕜 2 ≤ ∞` is exactly
`IsRCLikeNormedField 𝕜`. -/
theorem extDeriv_extDeriv_tautologicalOneForm (z₀ : CotangentBundle I M) :
    DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M)) z₀ = 0 := by
  have hc := chartRepr_extDeriv_tautologicalOneForm_eventuallyEq I M z₀
  rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin,
    hc.fderivWithin_eq (hc.eq_of_nhdsWithin (mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range z₀ (mem_extChartAt_target z₀)) self_mem_nhdsWithin))]
  simp only [fderivWithin_fun_const]
  exact map_zero _

/-- `ω` is closed, in the unbundled spelling `IsSymplectic` asks for. -/
theorem extDeriv_canonicalTwoForm :
    DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ⇑(canonicalTwoForm I M) = 0 := by
  have hcoe : (⇑(canonicalTwoForm I M) :
      Π y : CotangentBundle I M, TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) y [⋀^Fin 2]→L[𝕜]
        Trivial (CotangentBundle I M) 𝕜 y) = (-1 : 𝕜) •
      DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) := by
    funext y
    show -(DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) y) = _
    simp
  funext z
  show DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ⇑(canonicalTwoForm I M) z = 0
  rw [hcoe, DifferentialForm.extDeriv_smul, extDeriv_extDeriv_tautologicalOneForm, smul_zero]

/-- `ω` is closed, as an equation between bundled forms. -/
theorem extDerivₗ_canonicalTwoForm :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
        (canonicalTwoForm I M) = 0 := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  rw [DifferentialForm.extDerivₗ_apply, extDeriv_canonicalTwoForm]
  rfl

/-- `ω` is nondegenerate: `ω♭` is injective. This is where `SeparatingDual 𝕜 E` is paid, and it is
paid once — a vector killed by every `γ v - β w` has `v` killed by every `γ`, hence `v = 0`, and
then `β` killed by every `w`. Surjectivity of `ω♭` is a different statement and would cost
reflexivity. -/
theorem isNondegenerate_canonicalTwoForm [SeparatingDual 𝕜 E] :
    DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (canonicalTwoForm I M) := by
  intro z v hv
  have hv' : ∀ u : E × (E →L[𝕜] 𝕜), u.2 v.1 - v.2 u.1 = 0 := fun u ↦ by
    rw [← canonicalTwoForm_apply I M z v u]
    exact hv u
  have h1 : v.1 = 0 :=
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ by
      simpa using hv' (0, f)
  have h2 : v.2 = 0 := by
    ext u
    simpa using hv' (u, 0)
  exact Prod.ext h1 h2

/-- **`T*M` is a symplectic manifold.** The canonical two-form is closed and nondegenerate, over
any nontrivially normed field whose dual separates points, with corners allowed and no dimension,
completeness or reflexivity hypothesis. -/
theorem isSymplectic_canonicalTwoForm [SeparatingDual 𝕜 E] :
    DifferentialForm.IsSymplectic (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (canonicalTwoForm I M) :=
  ⟨extDeriv_canonicalTwoForm I M, isNondegenerate_canonicalTwoForm I M⟩

/-- **Uniqueness of a Hamiltonian field on `T*M`**: `DifferentialForm.IsHamiltonian.unique` at the
canonical form. It consumes nondegeneracy alone, so `SeparatingDual 𝕜 E` and nothing else. -/
theorem isHamiltonian_canonicalTwoForm_unique [SeparatingDual 𝕜 E]
    {X Y : Cₛ^∞⟮I.prod 𝓘(𝕜, E →L[𝕜] 𝕜); E × (E →L[𝕜] 𝕜),
      (TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) : CotangentBundle I M → Type _)⟯}
    {f : DifferentialForm (M := CotangentBundle I M) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞}
    (hX : DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
      (canonicalTwoForm I M) X f)
    (hY : DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
      (canonicalTwoForm I M) Y f) :
    X = Y :=
  DifferentialForm.IsHamiltonian.unique (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
    (isNondegenerate_canonicalTwoForm I M) hX hY

/-- **`θ_X ω = 0` on `T*M`, the infinitesimal invariance of the canonical form** (Arnold §38 A):
a solution of `i(X) ω = d f` preserves `ω` infinitesimally; Liouville's theorem (Arnold §16, the
flow preserves phase volume) is owed. It consumes closedness alone — no nondegeneracy, hence no
`SeparatingDual`. The
Hamiltonian function is of class `minSmoothness 𝕜 ∞`, which is `∞` over `ℝ` and `ℂ`, because
`IsHamiltonian.lieDeriv_eq_zero` differentiates `f` twice. -/
theorem lieDeriv_canonicalTwoForm_eq_zero
    {X : Cₛ^∞⟮I.prod 𝓘(𝕜, E →L[𝕜] 𝕜); E × (E →L[𝕜] 𝕜),
      (TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) : CotangentBundle I M → Type _)⟯}
    {f : DifferentialForm (M := CotangentBundle I M) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0
      (minSmoothness 𝕜 ∞)}
    (hX : DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (ENat.coe_top_add_one.le.trans le_minSmoothness)
      (canonicalTwoForm I M) X f) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le X 2
        (canonicalTwoForm I M) = 0 :=
  DifferentialForm.IsHamiltonian.lieDeriv_eq_zero (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
      (ENat.coe_top_add_one.le.trans le_minSmoothness)
    (minSmoothness_monotone ENat.LEInfty.out)
    (extDerivₗ_canonicalTwoForm I M) hX

end
