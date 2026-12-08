/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PseudoRiemannian.Mechanics.Legendre

/-!
# The Euler–Lagrange readout on the model

On the model `Q = F` every chart of `TF` is the identification `TotalSpace.toProd`, so the
manifold calculus of `Legendre.lean` is the `fderiv` calculus on `F × F`. This file owns that
dictionary and its consequence: along the canonical lift `c = (γ, γ̇) = T γ (·, 1)` of a curve
with `γ` and `γ̇` differentiable, Hamilton's equation `i(ċ) Ω_L = d E_L` for the Lagrangian
two-form and the energy of `Legendre.lean` is the Euler–Lagrange equation
`d/dt ∂_v L(γ, γ̇) = ∂_q L(γ, γ̇)` (`isHamiltonianCurve_lagrangianTwoForm_iff_eulerLagrange`;
Arnold §13, `13 Lagrange's equations.md:12`; McDuff–Salamon (1.1.2),
`Legendre transformations.md:34`; Lang, integral curves of a second-order field are canonical lifts,
`Second-order vector fields and differential equations.md:21`). The model is a corollary of the
intrinsic statement, never the theorem.

* The dictionary: `extChartAt_tangentBundle_model_space_apply` and its inverse; the readouts
  `hasMFDerivAt_tangentBundle_model_space_iff`, `contMDiffAt_tangentBundle_model_space_iff`,
  `hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt`, `mfderiv_model_space_apply`,
  `contDiff_tangentBundle_model_space_of_contMDiff` and its converse
  `contMDiff_tangentBundle_model_space_of_contDiff`; a vector field on the model is a `C^∞` map
  `F → F` (`contDiff_section_model_space`) with `T ξ = (id, D ξ)`
  (`hasMFDerivAt_section_model_space`); the cotangent chart
  `extChartAt_cotangentBundle_model_space_apply`; the canonical lift `T γ (t, 1) = (γ t, γ̇ t)`
  (`tangentMap_model_space_apply_one`) and its velocity `ċ = (γ̇, γ̈)`
  (`mfderiv_curve_tangentBundle_model_space_one`).
* `T𝔽L` on the model is `(a, b) ↦ (a, D𝔽L̃ (a, b))` for `𝔽L̃ (q, w) = ∂_w L (q, w)`
  (`hasMFDerivAt_fiberDerivMap_model_space`). Its **cross block** is the mixed derivative
  `(T_v 𝔽L (a, 0))_fib = ∂_q (∂_w L) (v) a` (`snd_mfderiv_fiberDerivMap_model_space_inl_apply`),
  the one block `Legendre.lean` never computes; on a general manifold it is chart-dependent.
  No prior art: AutoFormalizer never computes it (grep of its `Mechanics/` for `.comp inl`,
  `(a, 0)`, `cross`, `mixed`: no hit), and its `LegendreHyperregular.lean:73` sidesteps it
  through the triangular criterion (base block the identity at `:104`, vertical block at `:343`).
* The two sides of Hamilton's equation on the model: `lagrangianTwoForm_model_space_apply`,
  `mfderiv_energyFun_model_space_apply`, the chain rule `deriv_fiberDeriv_curve_model_space`, and
  the splitting `fderiv_model_space_apply` of `D L̃` into `∂_q L` and `∂_w L`. At
  `u = (v_fib, w₁)` they differ by `D𝔽L̃ (v) u a - ∂_q L (v) a` alone
  (`lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff`): the readout needs no symmetry of a
  second derivative and no nondegeneracy.
* **Conservation of energy** on any manifold `Q`: `E_L` has derivative `0` along a Hamiltonian
  curve of `(Ω_L, E_L)` wherever the curve is differentiable
  (`hasDerivAt_energyFun_of_isHamiltonianCurve`, from `IsHamiltonianCurve.extDerivₗ_apply_eq_zero`,
  alternation alone), so along the canonical lift of every Euler–Lagrange curve.

## Forced hypotheses

* `hL : ContMDiff … ∞ L` is what `lagrangianTwoForm` and `energy` carry; the proofs use one
  `fderiv_right` on `L̃` and differentiability of `𝔽L̃`.
* `γ`, `γ̇` differentiable at `t`: the lift has velocity `ċ = (γ̇, γ̈)` at `t`
  (`hasMFDerivAt_curve_tangentBundle_model_space`, `deriv_fiberDeriv_curve_model_space`) exactly
  where both are, so these are forced: for `γ s = s |s| / 2` at `0` the lift `(γ, |·|)` is not
  differentiable. The pointwise vortex-line readout (`Mechanics/VortexLine.lean`) is falsified
  without them. For the readout along the whole curve, `γ` and `γ̇` differentiable everywhere are a
  route: no falsifier is known in which the junk values `ċ = 0`, `γ̈ = 0` break the equivalence.
  This is weaker than `C²`, which also asks `γ̈` to be continuous.
* Absent: `minSmoothness 𝕜 2 ≤ ∞` (neither closedness of `Ω_L` nor Schwarz enters, so the readout
  holds over every nontrivially normed field), the Legendre condition, `SeparatingDual`,
  completeness, finite dimension.

## References

Corpus lines (`.axiomatic/reference_docs/`): Arnold, *Mathematical Methods of Classical
Mechanics*, `ArnoldClassicalMechanics/sections/13 Lagrange's equations.md:12`,
`A Equivalence of Lagrange's and Hamilton's equations.md:3`; McDuff–Salamon, *Introduction to
Symplectic Topology*, `McDuffSalamonSymplectic/sections/Legendre transformations.md:34,54`; Lang,
*Differential and Riemannian Manifolds*,
`LangRiemannianManifolds/sections/Second-order vector fields and differential equations.md:21`.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section ModelCharts

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- On `TF` the extended chart at any centre is `TotalSpace.toProd`
(`tangentBundle_model_space_coe_chartAt`). -/
theorem extChartAt_tangentBundle_model_space_apply (v w : TangentBundle 𝓘(𝕜, F) F) :
    extChartAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) v w = (w.proj, w.2) := by
  simp only [extChartAt_coe, tangentBundle_model_space_coe_chartAt, modelWithCorners_prod_coe,
    modelWithCornersSelf_coe]
  rfl

/-- On `TF` the inverse of the extended chart is `p ↦ ⟨p.1, p.2⟩`. -/
theorem extChartAt_tangentBundle_model_space_symm_apply (v : TangentBundle 𝓘(𝕜, F) F)
    (p : F × F) : (extChartAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) v).symm p = ⟨p.1, p.2⟩ := by
  simp only [extChartAt_coe_symm, tangentBundle_model_space_coe_chartAt_symm,
    modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe_symm]
  rfl

/-- The chart representative of a map out of `TF` is the map itself on `F × F`, read in the
target chart. -/
theorem writtenInExtChartAt_tangentBundle_model_space (f : TangentBundle 𝓘(𝕜, F) F → M')
    (v : TangentBundle 𝓘(𝕜, F) F) :
    extChartAt I' (f v) ∘ f ∘ (extChartAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) v).symm =
      fun p : F × F ↦ extChartAt I' (f v) (f ⟨p.1, p.2⟩) :=
  funext fun p ↦ by
    simp only [Function.comp_apply, extChartAt_tangentBundle_model_space_symm_apply]

/-- `HasMFDerivAt` out of `TF` is continuity plus `HasFDerivAt` of the map on `F × F`, read in
the target chart. -/
theorem hasMFDerivAt_tangentBundle_model_space_iff {f : TangentBundle 𝓘(𝕜, F) F → M'}
    {v : TangentBundle 𝓘(𝕜, F) F} {f' : F × F →L[𝕜] E'} :
    HasMFDerivAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) I' f v f' ↔
      ContinuousAt f v ∧
        HasFDerivAt (fun p : F × F ↦ extChartAt I' (f v) (f ⟨p.1, p.2⟩)) f' (v.proj, v.2) := by
  simp only [HasMFDerivAt, writtenInExtChartAt, writtenInExtChartAt_tangentBundle_model_space,
    ModelWithCorners.range_eq_univ, extChartAt_tangentBundle_model_space_apply]
  exact and_congr Iff.rfl hasFDerivWithinAt_univ

/-- `ContMDiffAt` out of `TF` is continuity plus `ContDiffAt` of the map on `F × F`, read in the
target chart. -/
theorem contMDiffAt_tangentBundle_model_space_iff {n : ℕ∞ω} {f : TangentBundle 𝓘(𝕜, F) F → M'}
    {v : TangentBundle 𝓘(𝕜, F) F} :
    ContMDiffAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) I' n f v ↔
      ContinuousAt f v ∧
        ContDiffAt 𝕜 n (fun p : F × F ↦ extChartAt I' (f v) (f ⟨p.1, p.2⟩)) (v.proj, v.2) := by
  rw [contMDiffAt_iff, writtenInExtChartAt_tangentBundle_model_space,
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
    extChartAt_tangentBundle_model_space_apply]
  exact Iff.rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Into a normed space, `HasMFDerivAt` out of `TF` is `HasFDerivAt` on `F × F`; continuity is
carried by `tangentBundleModelSpaceHomeomorph`. -/
theorem hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt {f : TangentBundle 𝓘(𝕜, F) F → G}
    {v : TangentBundle 𝓘(𝕜, F) F} {f' : F × F →L[𝕜] G} :
    HasMFDerivAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) f v f' ↔
      HasFDerivAt (fun p : F × F ↦ f ⟨p.1, p.2⟩) f' (v.proj, v.2) := by
  rw [hasMFDerivAt_tangentBundle_model_space_iff]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact and_iff_right_of_imp fun h ↦
    ((tangentBundleModelSpaceHomeomorph 𝓘(𝕜, F)).comp_continuousAt_iff' _ v).2 h.continuousAt

/-- A `C^n` function on `F × F` is `C^n` on `TF`: the converse of
`contDiff_tangentBundle_model_space_of_contMDiff`. -/
theorem contMDiff_tangentBundle_model_space_of_contDiff {n : ℕ∞ω}
    {f : TangentBundle 𝓘(𝕜, F) F → G} (hf : ContDiff 𝕜 n (fun p : F × F ↦ f ⟨p.1, p.2⟩)) :
    ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n f := fun v ↦
  contMDiffAt_tangentBundle_model_space_iff.2
    ⟨(hf.continuous.comp (tangentBundleModelSpaceHomeomorph 𝓘(𝕜, F)).continuous).continuousAt,
      by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
        hf.contDiffAt⟩

/-- A `C^n` function on `TF` is `C^n` on `F × F`. -/
theorem contDiff_tangentBundle_model_space_of_contMDiff {n : ℕ∞ω}
    {f : TangentBundle 𝓘(𝕜, F) F → G} (hf : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n f) :
    ContDiff 𝕜 n (fun p : F × F ↦ f ⟨p.1, p.2⟩) :=
  contDiff_iff_contDiffAt.2 fun p ↦ by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
      (contMDiffAt_tangentBundle_model_space_iff.1 (hf ⟨p.1, p.2⟩)).2

/-- On the model every trivialization of `T*F` has base set `univ`. -/
theorem mem_baseSet_trivializationAt_cotangentBundle_model_space
    (z w : CotangentBundle 𝓘(𝕜, F) F) :
    w.proj ∈ (trivializationAt (F →L[𝕜] 𝕜)
      (fun x : F ↦ TangentSpace 𝓘(𝕜, F) x →L[𝕜] Trivial F 𝕜 x) z.proj).baseSet :=
  ⟨mem_univ _, mem_univ _⟩

/-- On `T*F` the extended chart at any centre is `z ↦ (π z, z)`: the hom trivialization reads a
covector through `symmL`, which is the identity on the model (`TangentBundle.symmL_model_space`). -/
theorem extChartAt_cotangentBundle_model_space_apply (z w : CotangentBundle 𝓘(𝕜, F) F) :
    extChartAt (𝓘(𝕜, F).prod 𝓘(𝕜, F →L[𝕜] 𝕜)) z w = (w.proj, w.2) := by
  rw [extChartAt_totalSpace_apply (IB := 𝓘(𝕜, F)) (p := z) (x := w)
    (mem_baseSet_trivializationAt_cotangentBundle_model_space z w),
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hom_trivializationAt_trivial_snd]
  exact Prod.ext rfl (ContinuousLinearMap.ext fun a ↦ congrArg w.snd
    (congrArg (fun T : F →L[𝕜] F ↦ T a) (TangentBundle.symmL_model_space z.proj w.proj)))

/-- **The canonical lift of a curve** on the model: `T γ (t, 1) = (γ t, γ̇ t)`
(`mfderiv_eq_fderiv`; no differentiability is assumed). -/
theorem tangentMap_model_space_apply_one (γ : 𝕜 → F) (t : 𝕜) :
    tangentMap 𝓘(𝕜) 𝓘(𝕜, F) γ ⟨t, (1 : 𝕜)⟩ = ⟨γ t, deriv γ t⟩ :=
  congrArg (TotalSpace.mk (γ t))
    (congrArg (fun T : TangentSpace 𝓘(𝕜) t →L[𝕜] TangentSpace 𝓘(𝕜, F) (γ t) ↦ T (1 : 𝕜))
      (mfderiv_eq_fderiv (f := γ) (x := t)))

/-- The canonical lift of a curve is differentiable into `TF` at `t` wherever `γ` and `γ̇` are,
with derivative `(D γ, D γ̇)`. -/
theorem hasMFDerivAt_curve_tangentBundle_model_space (γ : 𝕜 → F) {t : 𝕜}
    (hγ : DifferentiableAt 𝕜 γ t) (hγ' : DifferentiableAt 𝕜 (deriv γ) t) :
    HasMFDerivAt 𝓘(𝕜) (𝓘(𝕜, F).prod 𝓘(𝕜, F))
      (fun s ↦ (⟨γ s, deriv γ s⟩ : TangentBundle 𝓘(𝕜, F) F)) t
      ((fderiv 𝕜 γ t).prod (fderiv 𝕜 (deriv γ) t)) := by
  refine ⟨(tangentBundleModelSpaceHomeomorph 𝓘(𝕜, F)).symm.continuous.continuousAt.comp
    (hγ.continuousAt.prodMk hγ'.continuousAt), ?_⟩
  rw [ModelWithCorners.range_eq_univ]
  exact hasFDerivWithinAt_univ.2 ((hγ.hasFDerivAt.prodMk hγ'.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
        extChartAt_tangentBundle_model_space_apply]
      rfl))

/-- **The velocity of the canonical lift** is `ċ = (γ̇, γ̈)`: the `hc` of `IsHamiltonianCurve`
on the model. -/
theorem mfderiv_curve_tangentBundle_model_space_one (γ : 𝕜 → F) {t : 𝕜}
    (hγ : DifferentiableAt 𝕜 γ t) (hγ' : DifferentiableAt 𝕜 (deriv γ) t) :
    mfderiv 𝓘(𝕜) (𝓘(𝕜, F).prod 𝓘(𝕜, F))
      (fun s ↦ (⟨γ s, deriv γ s⟩ : TangentBundle 𝓘(𝕜, F) F)) t (1 : 𝕜) =
      (deriv γ t, deriv (deriv γ) t) :=
  congrArg (fun T : TangentSpace 𝓘(𝕜) t →L[𝕜]
      TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (⟨γ t, deriv γ t⟩ : TangentBundle 𝓘(𝕜, F) F) ↦
    T (1 : 𝕜)) (hasMFDerivAt_curve_tangentBundle_model_space γ hγ hγ').mfderiv

/-- A `C^∞` vector field on the model is a `C^∞` map `F → F`: its readout in the trivialization
at any point is itself. -/
theorem contDiff_section_model_space
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) :
    ContDiff 𝕜 ∞ (fun q : F ↦ (ξ q : F)) :=
  contMDiff_iff_contDiff.1 fun q₀ ↦
    ((contMDiffAt_section (F := F) (E := (TangentSpace 𝓘(𝕜, F) : F → Type _)) q₀).1
      (ξ.contMDiff q₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
        (congrArg (Prod.snd : F × F → F)
          (trivializationAt_model_space_apply (I := 𝓘(𝕜, F))
            (⟨q, ξ q⟩ : TangentBundle 𝓘(𝕜, F) F) q₀)).symm)

/-- `T ξ` on the model is `(id, D ξ)`. -/
theorem hasMFDerivAt_section_model_space
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) (q : F) :
    HasMFDerivAt 𝓘(𝕜, F) (𝓘(𝕜, F).prod 𝓘(𝕜, F))
      (fun q ↦ (⟨q, ξ q⟩ : TangentBundle 𝓘(𝕜, F) F)) q
      ((ContinuousLinearMap.id 𝕜 F).prod (fderiv 𝕜 (fun q ↦ (ξ q : F)) q)) := by
  refine ⟨(tangentBundleModelSpaceHomeomorph 𝓘(𝕜, F)).symm.continuous.continuousAt.comp
    ((continuous_id.prodMk (contDiff_section_model_space ξ).continuous).continuousAt), ?_⟩
  rw [ModelWithCorners.range_eq_univ]
  exact hasFDerivWithinAt_univ.2 (((hasFDerivAt_id q).prodMk
    ((contDiff_section_model_space ξ).differentiable (by simp) q).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
        extChartAt_tangentBundle_model_space_apply]
      rfl))

end ModelCharts

section ModelLagrangian

variable (L : TangentBundle 𝓘(𝕜, F) F → 𝕜)

/-- `∂_w L (q, w₀) = D L̃ (q, w₀) ∘ inr` for `L̃ (q, w) = L ⟨q, w⟩` (`hasFDerivAt_prodMk_right`),
`L̃` differentiable at `(q, w₀)`. -/
theorem fderiv_fiber_model_space_eq_comp_inr {q w₀ : F}
    (hL : DifferentiableAt 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w₀)) :
    fderiv 𝕜 (fun w : F ↦ L ⟨q, w⟩) w₀ =
      (fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w₀)).comp (ContinuousLinearMap.inr 𝕜 F F) :=
  (HasFDerivAt.comp (g := fun p : F × F ↦ L ⟨p.1, p.2⟩) (f := fun w : F ↦ (q, w)) w₀
    hL.hasFDerivAt (hasFDerivAt_prodMk_right q w₀)).fderiv

/-- `∂_q L (q, w₀) = D L̃ (q, w₀) ∘ inl` (`hasFDerivAt_prodMk_left`), `L̃` differentiable at
`(q, w₀)`. -/
theorem fderiv_base_model_space_eq_comp_inl {q w₀ : F}
    (hL : DifferentiableAt 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w₀)) :
    fderiv 𝕜 (fun q' : F ↦ L ⟨q', w₀⟩) q =
      (fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w₀)).comp (ContinuousLinearMap.inl 𝕜 F F) :=
  (HasFDerivAt.comp (g := fun p : F × F ↦ L ⟨p.1, p.2⟩) (f := fun q' : F ↦ (q', w₀)) q
    hL.hasFDerivAt (hasFDerivAt_prodMk_left q w₀)).fderiv

/-- `D L̃ (q, w₀) (a, b) = ∂_q L (q, w₀) a + ∂_w L (q, w₀) b`, `L̃` differentiable at `(q, w₀)`. -/
theorem fderiv_model_space_apply {q w₀ : F}
    (hL : DifferentiableAt 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w₀)) (x : F × F) :
    fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w₀) x =
      fderiv 𝕜 (fun q' : F ↦ L ⟨q', w₀⟩) q x.1 + fderiv 𝕜 (fun w : F ↦ L ⟨q, w⟩) w₀ x.2 := by
  rw [fderiv_base_model_space_eq_comp_inl L hL, fderiv_fiber_model_space_eq_comp_inr L hL,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
    zero_add]

/-- `𝔽L̃ : (q, w) ↦ ∂_w L (q, w)` is `C^m` on `F × F` for `C^n` `L`, `m + 1 ≤ n`: it is
`D L̃ ∘ inr` (`ContDiff.fderiv_right`). -/
theorem contDiff_fiberDeriv_model_space {m n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    (((contDiff_tangentBundle_model_space_of_contMDiff hL).fderiv_right hmn).clm_comp
      contDiff_const).contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p' ↦ fderiv_fiber_model_space_eq_comp_inr L
        ((contDiff_tangentBundle_model_space_of_contMDiff hL).differentiable
          (zero_lt_one.trans_le (le_add_self.trans hmn)).ne' (p'.1, p'.2)))

/-- **`T𝔽L` on the model**: `(a, b) ↦ (a, D𝔽L̃ (v) (a, b))`, read through the two model charts;
continuity is `contMDiff_fiberDerivMap`. -/
theorem hasMFDerivAt_fiberDerivMap_model_space
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L) (v : TangentBundle 𝓘(𝕜, F) F) :
    HasMFDerivAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (𝓘(𝕜, F).prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (Bundle.fiberDerivMap L) v
      ((ContinuousLinearMap.fst 𝕜 F F).prod
        (fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2))) := by
  refine hasMFDerivAt_tangentBundle_model_space_iff.2
    ⟨(Bundle.contMDiff_fiberDerivMap (n := ∞) (hL.of_le (by simp))).continuous.continuousAt, ?_⟩
  simp only [extChartAt_cotangentBundle_model_space_apply, Bundle.fiberDerivMap,
    Bundle.fiberDeriv_tangentBundle]
  exact hasFDerivAt_fst.prodMk
    ((contDiff_fiberDeriv_model_space (m := ∞) L hL (by simp)).differentiable (by simp)
      (v.proj, v.2)).hasFDerivAt

/-- The base block of `T𝔽L` on the model is the identity. -/
theorem fst_mfderiv_fiberDerivMap_model_space_apply
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L) (v : TangentBundle 𝓘(𝕜, F) F)
    (x : F × F) :
    (mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (𝓘(𝕜, F).prod 𝓘(𝕜, F →L[𝕜] 𝕜))
        (Bundle.fiberDerivMap L) v x).1 = x.1 :=
  congrArg (fun T : F × F →L[𝕜] F × (F →L[𝕜] 𝕜) ↦ (T x).1)
    (hasMFDerivAt_fiberDerivMap_model_space L hL v).mfderiv

/-- The fibre block of `T𝔽L` on the model is `D𝔽L̃ (v)`. -/
theorem snd_mfderiv_fiberDerivMap_model_space_apply
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L) (v : TangentBundle 𝓘(𝕜, F) F)
    (x : F × F) :
    (mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (𝓘(𝕜, F).prod 𝓘(𝕜, F →L[𝕜] 𝕜))
        (Bundle.fiberDerivMap L) v x).2 =
      fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2) x :=
  congrArg (fun T : F × F →L[𝕜] F × (F →L[𝕜] 𝕜) ↦ (T x).2)
    (hasMFDerivAt_fiberDerivMap_model_space L hL v).mfderiv

/-- **The cross block of `T𝔽L`** on the model: `(T_v 𝔽L (a, 0))_fib = ∂_q (∂_w L) (v) a`, the
mixed second derivative (`hasFDerivAt_prodMk_left` on `𝔽L̃`). The one block `Legendre.lean` never
computes; no prior art (the module header). -/
theorem snd_mfderiv_fiberDerivMap_model_space_inl_apply
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L) (v : TangentBundle 𝓘(𝕜, F) F) (a : F) :
    (mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (𝓘(𝕜, F).prod 𝓘(𝕜, F →L[𝕜] 𝕜))
        (Bundle.fiberDerivMap L) v (a, (0 : F))).2 =
      fderiv 𝕜 (fun q : F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨q, w⟩) v.2) v.proj a :=
  (snd_mfderiv_fiberDerivMap_model_space_apply L hL v (a, 0)).trans
    (congrArg (fun T : F →L[𝕜] F →L[𝕜] 𝕜 ↦ T a)
      (HasFDerivAt.fderiv (HasFDerivAt.comp
        (g := fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2)
        (f := fun q : F ↦ (q, @id F v.2)) v.proj
        ((contDiff_fiberDeriv_model_space (m := ∞) L hL (by simp)).differentiable (by simp)
          (v.proj, v.2)).hasFDerivAt
        (hasFDerivAt_prodMk_left v.proj (@id F v.2))))).symm

/-- `Ω_L v (u, x) = D𝔽L̃ (v) x (u_base) - D𝔽L̃ (v) u (x_base)` on the model
(`lagrangianTwoForm_apply` through the two blocks). -/
theorem lagrangianTwoForm_model_space_apply (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L)
    (v : TangentBundle 𝓘(𝕜, F) F) (u x : F × F) :
    lagrangianTwoForm 𝓘(𝕜, F) F L hL v ![u, x] =
      fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2) x u.1 -
        fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2) u x.1 := by
  rw [lagrangianTwoForm_apply, snd_mfderiv_fiberDerivMap_model_space_apply L hL,
    snd_mfderiv_fiberDerivMap_model_space_apply L hL,
    fst_mfderiv_fiberDerivMap_model_space_apply L hL,
    fst_mfderiv_fiberDerivMap_model_space_apply L hL]

/-- The energy `E_L (q, w) = ∂_w L (q, w) w - L (q, w)` on the model is differentiable, with the
derivative `HasFDerivAt.clm_apply` gives. -/
theorem hasMFDerivAt_energyFun_model_space (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L)
    (v : TangentBundle 𝓘(𝕜, F) F) :
    HasMFDerivAt (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) (energyFun 𝓘(𝕜, F) F L) v
      (((fderiv 𝕜 (fun w : F ↦ L ⟨v.proj, w⟩) v.2).comp (ContinuousLinearMap.snd 𝕜 F F) +
        (fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2)).flip
          v.2) - fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2)) := by
  refine hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt.2 ?_
  simp only [energyFun, Bundle.fiberDeriv_tangentBundle]
  exact (((contDiff_fiberDeriv_model_space (m := ∞) L hL (by simp)).differentiable (by simp)
    (v.proj, v.2)).hasFDerivAt.clm_apply hasFDerivAt_snd).sub
    ((contDiff_tangentBundle_model_space_of_contMDiff hL).differentiable (by simp)
      (v.proj, v.2)).hasFDerivAt

/-- `d E_L (v) x = ∂_w L (v) x_fib + D𝔽L̃ (v) x (v_fib) - D L̃ (v) x` on the model. -/
theorem mfderiv_energyFun_model_space_apply (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L)
    (v : TangentBundle 𝓘(𝕜, F) F) (x : F × F) :
    mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) (energyFun 𝓘(𝕜, F) F L) v x =
      fderiv 𝕜 (fun w : F ↦ L ⟨v.proj, w⟩) v.2 x.2 +
        fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2) x v.2 -
        fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2) x :=
  (congrArg (fun T : F × F →L[𝕜] 𝕜 ↦ T x)
    (hasMFDerivAt_energyFun_model_space L hL v).mfderiv).trans
    (by
      simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply]
      rfl)

/-- **The chain rule along the canonical lift**: `d/dt ∂_w L (γ, γ̇) = D𝔽L̃ (γ, γ̇) (γ̇, γ̈)`. -/
theorem deriv_fiberDeriv_curve_model_space (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L)
    (γ : 𝕜 → F) {t : 𝕜} (hγ : DifferentiableAt 𝕜 γ t) (hγ' : DifferentiableAt 𝕜 (deriv γ) t) :
    deriv (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
      fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (γ t, deriv γ t)
        (deriv γ t, deriv (deriv γ) t) :=
  (HasFDerivAt.comp_hasDerivAt (l := fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2)
    (f := fun s ↦ (γ s, deriv γ s)) t
    ((contDiff_fiberDeriv_model_space (m := ∞) L hL (by simp)).differentiable (by simp)
      (γ t, deriv γ t)).hasFDerivAt
    (hγ.hasDerivAt.prodMk hγ'.hasDerivAt)).deriv

/-- `T L = D L̃` on the model, for `L̃ (q, w) = L ⟨q, w⟩` and `L` of class `C^n`, `n ≠ 0`. -/
theorem mfderiv_model_space_apply {n : ℕ∞ω} (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L)
    (hn : n ≠ 0) (v : TangentBundle 𝓘(𝕜, F) F) (x : F × F) :
    mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) L v x =
      fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2) x :=
  DFunLike.congr_fun (hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt.2
    ((contDiff_tangentBundle_model_space_of_contMDiff hL).differentiable hn
      (v.proj, v.2)).hasFDerivAt).mfderiv x

end ModelLagrangian

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I (minSmoothness 𝕜 ∞) Q]

/-- `(d E_L)_v ![x] = T_v E_L (x)`: `extDerivₗ_zeroForm_apply` at the energy, with the
`zeroFormEquiv` round trip discharged. -/
theorem extDerivₗ_energy_apply (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (v : TangentBundle I Q) (x : E × E) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le (energy I Q L hL) v ![x] =
      mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (energyFun I Q L) v x :=
  (DifferentialForm.extDerivₗ_zeroForm_apply (I.prod 𝓘(𝕜, E)) 𝕜 ENat.coe_top_add_one.le
      (energy I Q L hL) v x).trans
    (congrArg (fun g : C^∞⟮I.prod 𝓘(𝕜, E), TangentBundle I Q; 𝓘(𝕜), 𝕜⟯ ↦
      mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) g v x)
      ((DifferentialForm.zeroFormEquiv (I.prod 𝓘(𝕜, E)) 𝕜).apply_symm_apply
        ⟨energyFun I Q L, contMDiff_energyFun I Q (n := ∞) (hL.of_le (by simp))⟩))

/-- **Conservation of energy** (Arnold §15; McDuff–Salamon (1.1.5)): along a Hamiltonian curve
`c` of `(Ω_L, E_L)` on `TQ`, `E_L ∘ c` has derivative `0` wherever `c` is differentiable
(`IsHamiltonianCurve.extDerivₗ_apply_eq_zero`), over every nontrivially normed field, on any
manifold `Q`, with no nondegeneracy of `Ω_L`. `hct` is forced (by hand, not compiled): on `ℝ` take
`L = v²/2 - (q³/3 - q)`, so `E_L = v²/2 + q³/3 - q` has critical points `(±1, 0)`, and let `c` be
constant at `(-1, 0)` except `c 0 = (1, 0)`; `ċ = 0` everywhere (`c` is locally constant off `0`
and not differentiable at `0`), so `c` is a Hamiltonian curve, while `E_L ∘ c` jumps from `2/3`
to `-2/3` at `0`. -/
theorem hasDerivAt_energyFun_of_isHamiltonianCurve (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    {c : 𝕜 → TangentBundle I Q}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I Q L hL) (energy I Q L hL) c) {t : 𝕜}
    (hct : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, E)) c t) :
    HasDerivAt (fun s => energyFun I Q L (c s)) 0 t :=
  hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1
    ((((contMDiff_energyFun I Q (n := ∞) (hL.of_le (by simp))) (c t)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t hct.hasMFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext_ring (((extDerivₗ_energy_apply I Q L hL (c t) _).symm.trans
      (hc.extDerivₗ_apply_eq_zero t)).trans (smul_zero (1 : 𝕜)).symm)))

end General

section EulerLagrange

variable (L : TangentBundle 𝓘(𝕜, F) F → 𝕜) (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L)

/-- At `u = (v_fib, w₁)` the two sides of `i(u) Ω_L = d E_L` at `v`, tested on `x`, differ by
`D𝔽L̃ (v) u (x_base) - ∂_q L (v) (x_base)` alone: the terms `D𝔽L̃ (v) x (v_fib)` and
`∂_w L (v) (x_fib)` cancel (`fderiv_model_space_apply`). No symmetry of a second derivative
enters. -/
theorem lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff (v : TangentBundle 𝓘(𝕜, F) F)
    (w₁ : F) (x : F × F) :
    lagrangianTwoForm 𝓘(𝕜, F) F L hL v ![(v.2, w₁), x] =
      DifferentialForm.extDerivₗ (𝓘(𝕜, F).prod 𝓘(𝕜, F)) ENat.coe_top_add_one.le
          (energy 𝓘(𝕜, F) F L hL) v ![x] ↔
    fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2) (v.2, w₁) x.1 =
      fderiv 𝕜 (fun q : F ↦ L ⟨q, v.2⟩) v.proj x.1 := by
  rw [lagrangianTwoForm_model_space_apply L hL, extDerivₗ_energy_apply 𝓘(𝕜, F) F L hL,
    mfderiv_energyFun_model_space_apply L hL, fderiv_model_space_apply L
      ((contDiff_tangentBundle_model_space_of_contMDiff hL).differentiable (by simp)
        (v.proj, v.2)) x]
  dsimp only
  constructor <;> intro h <;> linear_combination -h

/-- `i((v_fib, w₁)) Ω_L = d E_L` at `v`, as `1`-forms, iff `D𝔽L̃ (v) (v_fib, w₁) = ∂_q L (v)`:
the pointwise iff on `x = (a, 0)` in one direction and on every `x` in the other. -/
theorem curryLeft_lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff
    (v : TangentBundle 𝓘(𝕜, F) F) (w₁ : F) :
    curryLeft (E := F × F) (F := 𝕜) (lagrangianTwoForm 𝓘(𝕜, F) F L hL v) (v.2, w₁) =
      DifferentialForm.extDerivₗ (𝓘(𝕜, F).prod 𝓘(𝕜, F)) ENat.coe_top_add_one.le
          (energy 𝓘(𝕜, F) F L hL) v ↔
    fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2) (v.2, w₁) =
      fderiv 𝕜 (fun q : F ↦ L ⟨q, v.2⟩) v.proj := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun a ↦
      (lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff L hL v w₁ (a, 0)).1
        (congrArg (fun σ : (F × F) [⋀^Fin 1]→L[𝕜] 𝕜 ↦ σ ![(a, (0 : F))]) h)
  · intro h
    refine ContinuousAlternatingMap.ext fun w ↦ Fin.consCases (fun x₀ x ↦ ?_) w
    obtain rfl := Subsingleton.elim x ![]
    exact (lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff L hL v w₁ x₀).2
      (congrArg (fun T : F →L[𝕜] 𝕜 ↦ T x₀.1) h)

/-- **The Euler–Lagrange readout** (Arnold §13, `13 Lagrange's equations.md:12`; McDuff–Salamon
(1.1.2), `Legendre transformations.md:34`): on the model `Q = F`, the canonical lift
`c = T γ (·, 1) = (γ, γ̇)` of a curve with `γ`, `γ̇` differentiable solves Hamilton's equation
`i(ċ) Ω_L = d E_L` iff `d/dt ∂_v L (γ, γ̇) = ∂_q L (γ, γ̇)`. A corollary of the intrinsic
`IsHamiltonianCurve`; it costs no closedness, no symmetry and no nondegeneracy, so it holds over
every nontrivially normed field. -/
theorem isHamiltonianCurve_lagrangianTwoForm_iff_eulerLagrange (γ : 𝕜 → F)
    (hγ : Differentiable 𝕜 γ) (hγ' : Differentiable 𝕜 (deriv γ)) :
    DifferentialForm.IsHamiltonianCurve (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (by simp)
        (lagrangianTwoForm 𝓘(𝕜, F) F L hL) (energy 𝓘(𝕜, F) F L hL)
        (fun t ↦ tangentMap 𝓘(𝕜) 𝓘(𝕜, F) γ ⟨t, (1 : 𝕜)⟩) ↔
      ∀ t, deriv (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
        fderiv 𝕜 (fun q : F ↦ L ⟨q, deriv γ t⟩) (γ t) := by
  simp only [tangentMap_model_space_apply_one]
  refine forall_congr' fun t ↦ ?_
  refine Iff.trans ?_ ((curryLeft_lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff L hL
    ⟨γ t, deriv γ t⟩ (deriv (deriv γ) t)).trans ?_)
  · exact Iff.of_eq (congrArg (fun z : TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F))
      (⟨γ t, deriv γ t⟩ : TangentBundle 𝓘(𝕜, F) F) ↦
        curryLeft (E := F × F) (F := 𝕜) (lagrangianTwoForm 𝓘(𝕜, F) F L hL ⟨γ t, deriv γ t⟩) z =
          DifferentialForm.extDerivₗ (𝓘(𝕜, F).prod 𝓘(𝕜, F)) (by simp) (energy 𝓘(𝕜, F) F L hL)
            ⟨γ t, deriv γ t⟩) (mfderiv_curve_tangentBundle_model_space_one γ (hγ t) (hγ' t)))
  · rw [deriv_fiberDeriv_curve_model_space L hL γ (hγ t) (hγ' t)]
    exact Iff.rfl

end EulerLagrange

end
