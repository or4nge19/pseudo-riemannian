/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.FDeriv.Bilinear
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Vertical
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Equiv

/-!
# The fibre derivative of a function on a vector bundle

Let `E → B` be a vector bundle with model fibre `F` over a nontrivially normed field and
`L : TotalSpace F E → 𝕜`. The *fibre derivative* `𝔽L p ∈ E_{π p}^*` of `L` at `p` is the
derivative at `p` of the restriction of `L` to the fibre through `p`: Saunders, *The Geometry of
Jet Bundles*, Exercise 2.3.3 — "the map `a ↦ d(L ∘ ι_{π(a)}) ∈ T_a^* E_{π(a)} ≅ E_{π(a)}^*`
defines a bundle morphism `(𝔽L, id_M) : π → π^*` called the fibre derivative of `L`". On the
tangent bundle it is the Legendre transformation `p = ∂L/∂q̇` of Arnold §15.A (Kosmann-Schwarzbach,
*The Noether Theorems*, 2.2 n. 15: "the Legendre transform which is also called the fiber
derivative of the Lagrangian").

It is spelled through a linear trivialization (`fiberDerivIn`; `fiberDeriv` in the preferred
one), so that it exists with no regularity of `L` and is independent of the trivialization for
every `L` (`fiberDerivIn_eq`, the chain rule through the transition map). For `L` differentiable
at `p` it is characterised intrinsically as the differential of `L` restricted to the vertical
subspace `E (π p) ≃ ker (T π)`:

`fiberDeriv L p = mfderiv L p ∘ verticalAt p` (`fiberDeriv_eq_mfderiv_comp_verticalAt`).

So the fibre derivative is a derived object of `mfderiv` and `Bundle.verticalAt`, not a new
primitive. The tangent map of the fibre inclusion `w ↦ ⟨x, e.symm x w⟩` is the vertical
injection (`hasMFDerivAt_fiberInclusion`), and a map over the identity of the base has base
block the identity (`fst_mfderiv_apply_of_proj_eq`); both are chart computations.

*The bundle map.* `fiberDerivMap L : E → E^*` is `p ↦ ⟨π p, 𝔽L p⟩` into Mathlib's hom bundle
`E →L Trivial B 𝕜` — Saunders' "bundle morphism `(𝔽L, id_M) : π → π^*`". In the frame at `x₀` it
reads as the parametric `fderiv` of `L ∘ e₀.symm` (`trivializationAt_fiberDerivMap_snd`, by
naturality), so **`𝔽L` of a `C^{n+1}` function is a `C^n` bundle map**
(`contMDiff_fiberDerivMap`): the parametric-derivative theorem `ContMDiffAt.mfderiv` applied to
the two-variable family `(p, w) ↦ L ⟨π p, e₀.symm (π p) w⟩`. The `C^1` structure on the total
space that theorem asks (`IsManifold IB 1 B`, `ContMDiffVectorBundle 1 F E IB`) is its only
hypothesis beyond the definitions; no `RCLike` or completeness enters. Its base block is the
identity (`fst_mfderiv_fiberDerivMap_apply`). Saunders' second sentence — fibrewise quadratic `L`
gives a *vector* bundle morphism — is `fiberDeriv_quadratic_apply`: for `L ⟨x, v⟩ = Q x v v`,
`𝔽L ⟨x, v⟩ = Q x v + (Q x)ᵀ v`, linear in `v`.

*The vertical block.* `𝔽L` carries the fibre inclusion of `E` at `x` to the fibre inclusion of
`E^*` at `x` through the parametric `fderiv` of `L ∘ e.symm x` (`fiberDerivMap_mk_symm`), so the
chain rule through the two fibre inclusions reads the vertical block of `T_p 𝔽L` as the fibre
Hessian: `T_p 𝔽L ∘ inr = inr ∘ Hess_p L` (`mfderiv_fiberDerivMap_comp_inr`). With the base block
this is `T_p 𝔽L (a, b) = (a, A a + Hess_p L b)`, the cross block `A` never computed, so `T_p 𝔽L`
is invertible exactly when the Hessian is (`isInvertible_mfderiv_fiberDerivMap`,
`isFiberNondegenerateAt_of_isInvertible`): the derivative-level content of AutoFormalizer's
`mfderiv_tangentFiberDerivative_isInvertible` (`Mechanics/Symplectic/LegendreHyperregular.lean:73`)
at any vector bundle, and without its `CompleteSpace`, `Boundaryless` and `C²` hypotheses — the
only one is differentiability of `𝔽L` at `p`.

*Regularity.* `IsRegularAt L p` asks the fibre Hessian of `L` at `p` to be invertible: the
Legendre condition `det (∂²L/∂v_j ∂v_k) ≠ 0` of McDuff–Salamon, *Introduction to Symplectic
Topology*, (1.1.3), which is what the local inversion of `v ↦ ∂L/∂v` uses there, and strictly
weaker than the convexity Arnold §15.A assumes (its n. 30). `IsRegular L` asks it at every point.
The Hessian is read in the preferred trivialization; its transformation law under a change of
trivialization is not stated here.

On the tangent bundle the preferred trivialization at `π v` is the identity on its own fibre, so
`fiberDeriv L v` is the plain `fderiv` of `w ↦ L ⟨π v, w⟩` (`fiberDeriv_tangentBundle`) — the
`tangentFiberDerivative` of AutoFormalizer (`Mechanics/Symplectic/FiberDerivative.lean:58`), whose
carrier is `TangentBundle`, with the smoothness route of its `contMDiff_tangentFiberDerivative`
(`:102`) transcribed here at any vector bundle and without its transparency option; no
`IsManifold` enters the definitions.

## Main declarations

* `Bundle.fiberDerivIn`, `Bundle.fiberDeriv` — the fibre derivative, in a linear trivialization
  and in the preferred one.
* `Bundle.fiberDerivIn_eq` — independence of the trivialization, for every `L`.
* `Bundle.hasMFDerivAt_fiberInclusion`, `Bundle.mfderiv_fiberInclusion` — the tangent map of the
  fibre inclusion is `ContinuousLinearMap.inr`.
* `Bundle.fiberDeriv_eq_mfderiv_comp_verticalAt`,
  `Bundle.fiberDerivIn_eq_mfderiv_comp_verticalAt` — the intrinsic characterisation.
* `Bundle.fst_mfderiv_apply_of_proj_eq` — the base block of a map over the identity.
* `Bundle.hom_trivializationAt_trivial_snd_apply_snd` — frame readouts of a covector and a
  vector pair to the covector applied to the vector.
* `Bundle.fiberDerivMap`, `Bundle.trivializationAt_fiberDerivMap_snd`,
  `Bundle.contMDiff_fiberDerivMap`, `Bundle.mdifferentiableAt_fiberDerivMap`,
  `Bundle.fst_mfderiv_fiberDerivMap_apply` — the bundle map `E → E^*`, its frame readout, its
  smoothness, its base block.
* `Bundle.fiberDerivMap_mk_symm`, `Bundle.mfderiv_fiberDerivMap_comp_inr`,
  `Bundle.mfderiv_fiberDerivMap_inr_apply` — `𝔽L` on a fibre inclusion, and the vertical block
  of `T𝔽L` is the fibre Hessian.
* `Bundle.isInvertible_mfderiv_fiberDerivMap`, `Bundle.isFiberNondegenerateAt_of_isInvertible` —
  the Legendre condition makes `T𝔽L` invertible, and an invertible `T𝔽L` has an injective
  Hessian.
* `Bundle.fiberDeriv_quadratic_apply` — fibrewise quadratic `L` has `𝔽L` linear in the fibre.
* `Bundle.fiberHessianIn`, `Bundle.IsFiberNondegenerateAt`, `Bundle.IsRegularAt`,
  `Bundle.IsRegular` — the fibre Hessian and the Legendre condition.
* `Bundle.fiberDeriv_tangentBundle`, `Bundle.fiberHessianIn_tangentBundle`,
  `Bundle.not_isRegularAt_zero`, `Bundle.isRegularAt_tangentBundle`,
  `Bundle.contMDiffAt_fiberInclusion_tangentBundle`, `Bundle.contDiffAt_fiber_of_contMDiff` —
  the tangent-bundle instance, where the fibre inclusion is `w ↦ ⟨x, w⟩` and a `C^n` Lagrangian
  is `C^n` on each fibre.

## References

* D. J. Saunders, *The Geometry of Jet Bundles*, §2.3, Exercise 2.3.3.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, §1.1, (1.1.3).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §14, §15.A.
* Y. Kosmann-Schwarzbach, *The Noether Theorems*, §2.2, n. 15.
-/

@[expose] public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

namespace Bundle

section Definitions

omit [VectorBundle 𝕜 F E] in
/-- The fibre derivative of `L` at `p`, read through the linear trivialization `e`:
`D(L ∘ e.symm (π p))((e p).2) ∘ e_{π p}`. -/
def fiberDerivIn (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (L : TotalSpace F E → 𝕜)
    (p : TotalSpace F E) : E p.proj →L[𝕜] 𝕜 :=
  (fderiv 𝕜 (fun w : F ↦ L ⟨p.proj, e.symm p.proj w⟩) (e p).2).comp
    (e.continuousLinearMapAt 𝕜 p.proj)

/-- **The fibre derivative** `𝔽L p ∈ E_{π p}^*` (Saunders, Exercise 2.3.3): the derivative of
`L` along the fibre through `p`, read in the preferred trivialization. Independent of the
trivialization (`fiberDerivIn_eq`); for `L` differentiable at `p` it is `T_p L ∘ verticalAt p`
(`fiberDeriv_eq_mfderiv_comp_verticalAt`). -/
def fiberDeriv (L : TotalSpace F E → 𝕜) (p : TotalSpace F E) : E p.proj →L[𝕜] 𝕜 :=
  fiberDerivIn (trivializationAt F E p.proj) L p

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- The fibre Hessian of `L` at `p`, read through the trivialization `e`: the second derivative
of `L ∘ e.symm (π p)` at `(e p).2`. Linearity of `e` is not used. -/
def fiberHessianIn (e : Trivialization F (π F E)) (L : TotalSpace F E → 𝕜)
    (p : TotalSpace F E) : F →L[𝕜] (F →L[𝕜] 𝕜) :=
  fderiv 𝕜 (fun w : F ↦ fderiv 𝕜 (fun u : F ↦ L ⟨p.proj, e.symm p.proj u⟩) w) (e p).2

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- The fibre Hessian of `L` at `p`, in the preferred trivialization, is injective. -/
def IsFiberNondegenerateAt (L : TotalSpace F E → 𝕜) (p : TotalSpace F E) : Prop :=
  Function.Injective (fiberHessianIn (trivializationAt F E p.proj) L p)

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- **The Legendre condition at a point** (McDuff–Salamon (1.1.3)): the fibre Hessian of `L` at
`p`, in the preferred trivialization, is invertible. This is regularity (Marsden–Ratiu §7.2,
cited from memory, unverified; Arnold §15 A, footnote 30, the convex case); hyperregularity, `𝔽L`
a global diffeomorphism, is owed. On `TM` it is the pointwise predicate of AutoFormalizer's
`Mechanics/Symplectic/LegendreHyperregular.lean:58` (named `IsHyperregularAt` there, although it
is regularity), by `isRegularAt_tangentBundle`. -/
def IsRegularAt (L : TotalSpace F E → 𝕜) (p : TotalSpace F E) : Prop :=
  (fiberHessianIn (trivializationAt F E p.proj) L p).IsInvertible

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- **A regular Lagrangian**: the Legendre condition holds at every point. -/
def IsRegular (L : TotalSpace F E → 𝕜) : Prop :=
  ∀ p, IsRegularAt L p

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
theorem IsRegularAt.isFiberNondegenerateAt {L : TotalSpace F E → 𝕜} {p : TotalSpace F E}
    (h : IsRegularAt L p) : IsFiberNondegenerateAt L p :=
  h.injective

end Definitions

section Naturality

omit [VectorBundle 𝕜 F E] in
/-- **The fibre derivative does not depend on the trivialization**, for every `L`: the two
readouts differ by the transition map `coordChangeL`, a continuous linear equivalence of `F`,
through which `fderiv` transforms by the chain rule. -/
theorem fiberDerivIn_eq (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜]
    (L : TotalSpace F E → 𝕜) {p : TotalSpace F E} (hp : p.proj ∈ e.baseSet)
    (hp' : p.proj ∈ e'.baseSet) : fiberDerivIn e L p = fiberDerivIn e' L p := by
  obtain ⟨x, y⟩ := p
  have hfun : (fun w : F ↦ L ⟨x, e'.symm x w⟩) =
      (fun w : F ↦ L ⟨x, e.symm x w⟩) ∘ e'.coordChangeL 𝕜 e x := funext fun w ↦
    congrArg (fun v : E x ↦ L ⟨x, v⟩) (by
      rw [e'.coordChangeL_apply e (b := x) ⟨hp', hp⟩ w, e.symm_apply_apply_mk (b := x) hp])
  have hpt : e'.coordChangeL 𝕜 e x (e' ⟨x, y⟩).2 = (e ⟨x, y⟩).2 := by
    rw [e'.coordChangeL_apply e (b := x) ⟨hp', hp⟩, e'.symm_apply_apply_mk (b := x) hp']
  have hclm : (e'.coordChangeL 𝕜 e x : F →L[𝕜] F).comp (e'.continuousLinearMapAt 𝕜 x) =
      e.continuousLinearMapAt 𝕜 x := ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e'.continuousLinearMapAt_apply_of_mem (R := 𝕜) (b := x) hp',
      e'.coordChangeL_apply e (b := x) ⟨hp', hp⟩, e'.symm_apply_apply_mk (b := x) hp',
      e.continuousLinearMapAt_apply_of_mem (R := 𝕜) (b := x) hp]
  simp only [fiberDerivIn]
  rw [hfun, ContinuousLinearEquiv.comp_right_fderiv, hpt, ContinuousLinearMap.comp_assoc, hclm]

end Naturality

section Bridges

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- **A map over the identity of the base has base block the identity**: if `π ∘ f = π` and `f`
is differentiable at `p`, the base component of `T_p f w` is that of `w`, since `T π = fst` on
both sides (`mfderiv_proj`). -/
theorem fst_mfderiv_apply_of_proj_eq {F' : Type*} {E' : B → Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] [TopologicalSpace (TotalSpace F' E')] [∀ x, TopologicalSpace (E' x)]
    [FiberBundle F' E'] {f : TotalSpace F E → TotalSpace F' E'}
    (hproj : ∀ x, (f x).proj = x.proj) {p : TotalSpace F E}
    (hf : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) f p)
    (w : TangentSpace (IB.prod 𝓘(𝕜, F)) p) :
    (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) f p w).1 = w.1 := by
  have hcomp : π F' E' ∘ f = π F E := funext hproj
  have h := mfderiv_comp (I' := IB.prod 𝓘(𝕜, F')) (I'' := IB) p
    (Bundle.hasMFDerivAt_proj (IB := IB) (f p)).mdifferentiableAt hf
  rw [hcomp, Bundle.mfderiv_proj, Bundle.mfderiv_proj] at h
  exact (congrArg (fun T : TangentSpace (IB.prod 𝓘(𝕜, F)) p →L[𝕜] EB ↦ T w) h).symm

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- **The tangent map of the fibre inclusion `w ↦ ⟨x, e.symm x w⟩` is the vertical injection
`inr`**, read in the preferred charts; with `verticalAt_apply` it is
`verticalAt ⟨x, e.symm x w₀⟩ ∘ e.symmL x`. A chart computation: no regularity is assumed. -/
theorem hasMFDerivAt_fiberInclusion (x : B) (w₀ : F) :
    HasMFDerivAt 𝓘(𝕜, F) (IB.prod 𝓘(𝕜, F))
      (fun w : F ↦ (⟨x, (trivializationAt F E x).symm x w⟩ : TotalSpace F E)) w₀
      (ContinuousLinearMap.inr 𝕜 EB F) := by
  set e := trivializationAt F E x
  have hb : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  have hcont : Continuous (fun w : F ↦ (⟨x, e.symm x w⟩ : TotalSpace F E)) :=
    e.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_id)
      fun w ↦ ⟨hb, mem_univ _⟩
  refine ⟨hcont.continuousAt, ?_⟩
  have hwritten : ∀ w : F, writtenInExtChartAt 𝓘(𝕜, F) (IB.prod 𝓘(𝕜, F)) w₀
      (fun w : F ↦ (⟨x, e.symm x w⟩ : TotalSpace F E)) w = (extChartAt IB x x, w) := fun w ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_totalSpace_apply (IB := IB) (p := ⟨x, e.symm x w₀⟩) (x := ⟨x, e.symm x w⟩) hb]
    refine Prod.ext rfl ?_
    exact (congrArg Prod.snd (e.apply_mk_symm hb w) : (e ⟨x, e.symm x w⟩).2 = w)
  simp only [funext hwritten]
  exact ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id w₀)).hasFDerivWithinAt

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
theorem mfderiv_fiberInclusion (x : B) (w₀ : F) :
    mfderiv 𝓘(𝕜, F) (IB.prod 𝓘(𝕜, F))
      (fun w : F ↦ (⟨x, (trivializationAt F E x).symm x w⟩ : TotalSpace F E)) w₀ =
      ContinuousLinearMap.inr 𝕜 EB F :=
  (hasMFDerivAt_fiberInclusion (IB := IB) x w₀).mfderiv

/-- **The intrinsic characterisation: `𝔽L p = T_p L ∘ verticalAt p`**, for `L` differentiable at
`p`. The fibre derivative is the differential of `L` restricted to the vertical subspace
`E (π p) ≃ ker (T_p π)` (`range_verticalAt`); the chain rule through the fibre inclusion
(`hasMFDerivAt_fiberInclusion`) reads it in the preferred trivialization. -/
theorem fiberDeriv_eq_mfderiv_comp_verticalAt (L : TotalSpace F E → 𝕜) (p : TotalSpace F E)
    (hL : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) L p) :
    fiberDeriv L p = (mfderiv (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) L p).comp (verticalAt (IB := IB) p) := by
  obtain ⟨x, y⟩ := p
  have hb : x ∈ (trivializationAt F E x).baseSet := mem_baseSet_trivializationAt F E x
  obtain ⟨w₀, rfl⟩ : ∃ w₀ : F, (trivializationAt F E x).symm x w₀ = y :=
    ⟨_, (trivializationAt F E x).symm_apply_apply_mk hb y⟩
  have hcomp : fderiv 𝕜 (fun w : F ↦ L ⟨x, (trivializationAt F E x).symm x w⟩) w₀ =
      (mfderiv (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) L ⟨x, (trivializationAt F E x).symm x w₀⟩).comp
        (ContinuousLinearMap.inr 𝕜 EB F) :=
    mfderiv_eq_fderiv.symm.trans
      (hL.hasMFDerivAt.comp w₀ (hasMFDerivAt_fiberInclusion (IB := IB) x w₀)).mfderiv
  have h2 : ((trivializationAt F E x) ⟨x, (trivializationAt F E x).symm x w₀⟩).2 = w₀ :=
    congrArg Prod.snd ((trivializationAt F E x).apply_mk_symm hb w₀)
  simp only [fiberDeriv, fiberDerivIn, verticalAt]
  rw [h2, hcomp]
  rfl

/-- The intrinsic characterisation read in any linear trivialization over `π p`. -/
theorem fiberDerivIn_eq_mfderiv_comp_verticalAt (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    (L : TotalSpace F E → 𝕜) {p : TotalSpace F E} (hp : p.proj ∈ e.baseSet)
    (hL : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) L p) :
    fiberDerivIn e L p = (mfderiv (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) L p).comp (verticalAt (IB := IB) p) :=
  (fiberDerivIn_eq e _ L hp (mem_baseSet_trivializationAt F E p.proj)).trans
    (fiberDeriv_eq_mfderiv_comp_verticalAt L p hL)

end Bridges

section BundleMap

/-- **The fibre derivative as a bundle map `𝔽L : E → E^*` over `id_B`** (Saunders, Exercise
2.3.3: "a bundle morphism `(𝔽L, id_M) : π → π^*`"), into the hom bundle `E →L Trivial B 𝕜`. -/
def fiberDerivMap (L : TotalSpace F E → 𝕜) (p : TotalSpace F E) :
    TotalSpace (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) :=
  ⟨p.proj, fiberDeriv L p⟩

@[simp] theorem fiberDerivMap_proj (L : TotalSpace F E → 𝕜) (p : TotalSpace F E) :
    (fiberDerivMap L p).proj = p.proj :=
  rfl

/-- The frame readout of the hom bundle `E →L Trivial B 𝕜`: a covector `φ ∈ E_y^*` reads in the
frame at `x₀` as `φ ∘ e₀.symmL y` (`hom_trivializationAt_apply` with the trivial target). -/
theorem hom_trivializationAt_trivial_snd (x₀ y : B) (φ : E y →L[𝕜] 𝕜) :
    (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x₀ ⟨y, φ⟩).2 =
      φ.comp ((trivializationAt F E x₀).symmL 𝕜 y) := by
  ext v
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.continuousLinearMapAt]

/-- **Pairing invariance**: over the base set of the frame at `x₀`, the frame readouts of a
covector `ψ ∈ E_x^*` and a vector `u ∈ E_x` pair to `ψ u` (`hom_trivializationAt_trivial_snd`). -/
theorem hom_trivializationAt_trivial_snd_apply_snd (x₀ : B) {x : B}
    (hx : x ∈ (trivializationAt F E x₀).baseSet) (ψ : E x →L[𝕜] 𝕜) (u : E x) :
    (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x₀ ⟨x, ψ⟩).2
      ((trivializationAt F E x₀ ⟨x, u⟩).2) = ψ u := by
  rw [hom_trivializationAt_trivial_snd, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply _ hx, Trivialization.symm_apply_apply_mk _ hx]

/-- The readout of `𝔽L` in the frame at `x₀`, over its base set: the parametric `fderiv` of
`L ∘ e₀.symm`, by naturality (`fiberDerivIn_eq`). -/
theorem trivializationAt_fiberDerivMap_snd (L : TotalSpace F E → 𝕜) (x₀ : B)
    {p : TotalSpace F E} (hp : p.proj ∈ (trivializationAt F E x₀).baseSet) :
    (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x₀
        (fiberDerivMap L p)).2 =
      fderiv 𝕜 (fun w : F ↦ L ⟨p.proj, (trivializationAt F E x₀).symm p.proj w⟩)
        (trivializationAt F E x₀ p).2 := by
  rw [fiberDerivMap, hom_trivializationAt_trivial_snd, fiberDeriv,
    fiberDerivIn_eq _ (trivializationAt F E x₀) L (mem_baseSet_trivializationAt F E p.proj) hp,
    fiberDerivIn]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_symmL (R := 𝕜) _ hp]

/-- The base block of `T𝔽L` is the identity: `𝔽L` is a map over `id_B`
(`fst_mfderiv_apply_of_proj_eq`). -/
theorem fst_mfderiv_fiberDerivMap_apply (L : TotalSpace F E → 𝕜) {p : TotalSpace F E}
    (hf : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p)
    (w : TangentSpace (IB.prod 𝓘(𝕜, F)) p) :
    (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p w).1 = w.1 :=
  fst_mfderiv_apply_of_proj_eq (f := fiberDerivMap L) (fun _ ↦ rfl) hf w

/-- `𝔽L` carries the fibre inclusion of `E` at `x` to the fibre inclusion of `E^*` at `x`,
through the parametric `fderiv` of `L ∘ e.symm x`:
`𝔽L ⟨x, e.symm x w⟩ = ⟨x, e'.symm x (D(L ∘ e.symm x) w)⟩`. -/
theorem fiberDerivMap_mk_symm (L : TotalSpace F E → 𝕜) (x : B) (w : F) :
    fiberDerivMap L ⟨x, (trivializationAt F E x).symm x w⟩ =
      ⟨x, (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).symm x
        (fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w)⟩ := by
  have hb : x ∈ (trivializationAt F E x).baseSet := mem_baseSet_trivializationAt F E x
  have hb' : x ∈ (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).baseSet :=
    mem_baseSet_trivializationAt _ _ x
  have h1 : (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x
      (fiberDerivMap L ⟨x, (trivializationAt F E x).symm x w⟩)).2 =
      fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w := by
    rw [trivializationAt_fiberDerivMap_snd L x hb]
    exact congrArg (fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩))
      (congrArg Prod.snd ((trivializationAt F E x).apply_mk_symm hb w) :
        ((trivializationAt F E x) ⟨x, (trivializationAt F E x).symm x w⟩).2 = w)
  rw [← h1]
  exact congrArg (TotalSpace.mk x)
    ((trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).symm_apply_apply_mk
      hb' (fiberDeriv L ⟨x, (trivializationAt F E x).symm x w⟩)).symm

/-- **The vertical block of `T𝔽L` is the fibre Hessian**: `T_p 𝔽L ∘ inr = inr ∘ Hess_p L`, both
read in the preferred trivializations at `π p`. The chain rule through the two fibre inclusions
(`hasMFDerivAt_fiberInclusion`) and `fiberDerivMap_mk_symm`; the only hypothesis is
differentiability of `𝔽L` at `p`. -/
theorem mfderiv_fiberDerivMap_comp_inr (L : TotalSpace F E → 𝕜) {p : TotalSpace F E}
    (hf : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p) :
    (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p).comp
        (ContinuousLinearMap.inr 𝕜 EB F) =
      (ContinuousLinearMap.inr 𝕜 EB (F →L[𝕜] 𝕜)).comp
        (fiberHessianIn (trivializationAt F E p.proj) L p) := by
  obtain ⟨x, y⟩ := p
  have hb : x ∈ (trivializationAt F E x).baseSet := mem_baseSet_trivializationAt F E x
  have hb' : x ∈ (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).baseSet :=
    mem_baseSet_trivializationAt _ _ x
  obtain ⟨w₀, rfl⟩ : ∃ w₀ : F, (trivializationAt F E x).symm x w₀ = y :=
    ⟨_, (trivializationAt F E x).symm_apply_apply_mk hb y⟩
  have hcomp : fiberDerivMap L ∘ (fun w : F ↦ (⟨x, (trivializationAt F E x).symm x w⟩ :
      TotalSpace F E)) = (fun φ : F →L[𝕜] 𝕜 ↦ (⟨x, (trivializationAt (F →L[𝕜] 𝕜)
        (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).symm x φ⟩ :
        TotalSpace (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x))) ∘
      (fun w : F ↦ fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w) :=
    funext fun w ↦ fiberDerivMap_mk_symm L x w
  have hmd : MDifferentiableAt 𝓘(𝕜, F) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (fiberDerivMap L ∘ (fun w : F ↦ (⟨x, (trivializationAt F E x).symm x w⟩ :
        TotalSpace F E))) w₀ :=
    hf.comp w₀ (hasMFDerivAt_fiberInclusion (IB := IB) x w₀).mdifferentiableAt
  rw [hcomp, mdifferentiableAt_totalSpace] at hmd
  have hg : DifferentiableAt 𝕜
      (fun w : F ↦ fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w) w₀ := by
    refine mdifferentiableAt_iff_differentiableAt.1 (hmd.2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_))
    exact (congrArg Prod.snd ((trivializationAt (F →L[𝕜] 𝕜)
      (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).apply_mk_symm hb'
        (fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w)) :
      ((trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x)
        ⟨x, (trivializationAt (F →L[𝕜] 𝕜) (fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x) x).symm x
          (fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w)⟩).2 =
        fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w).symm
  have h1 := (hf.hasMFDerivAt.comp w₀ (hasMFDerivAt_fiberInclusion (IB := IB) x w₀)).mfderiv
  have h2 := ((hasMFDerivAt_fiberInclusion (IB := IB) (E := fun x : B ↦ E x →L[𝕜] Trivial B 𝕜 x)
    x (fderiv 𝕜 (fun u : F ↦ L ⟨x, (trivializationAt F E x).symm x u⟩) w₀)).comp w₀
    hg.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [hcomp] at h1
  have hpt : ((trivializationAt F E x) ⟨x, (trivializationAt F E x).symm x w₀⟩).2 = w₀ :=
    congrArg Prod.snd ((trivializationAt F E x).apply_mk_symm hb w₀)
  simp only [fiberHessianIn]
  rw [hpt]
  exact h1.symm.trans h2

/-- The vertical block, applied: `T_p 𝔽L (0, b) = (0, Hess_p L b)`. -/
theorem mfderiv_fiberDerivMap_inr_apply (L : TotalSpace F E → 𝕜) {p : TotalSpace F E}
    (hf : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p)
    (b : F) :
    mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p ((0 : EB), b) =
      ((0 : EB), fiberHessianIn (trivializationAt F E p.proj) L p b) :=
  congrArg (fun T : F →L[𝕜] TangentSpace (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L p) ↦ T b)
    (mfderiv_fiberDerivMap_comp_inr L hf)

end BundleMap

section Invertible

/-- **The Legendre condition makes `T𝔽L` invertible** (the derivative-level content of
AutoFormalizer's `mfderiv_tangentFiberDerivative_isInvertible`,
`Mechanics/Symplectic/LegendreHyperregular.lean:73`, at any vector bundle):
`T_p 𝔽L (a, b) = (a, A a + Hess_p L b)` is triangular with identity base block
(`fst_mfderiv_fiberDerivMap_apply`) and vertical block the Hessian
(`mfderiv_fiberDerivMap_inr_apply`), so `ContinuousLinearMap.isInvertible_of_fst_eq_fst`
applies. No completeness, no boundarylessness, no `C²` structure: only differentiability of
`𝔽L` at `p`. -/
theorem isInvertible_mfderiv_fiberDerivMap (L : TotalSpace F E → 𝕜) {p : TotalSpace F E}
    (hf : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p)
    (hreg : IsRegularAt L p) :
    (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p).IsInvertible := by
  obtain ⟨A, hA⟩ := hreg
  refine ContinuousLinearMap.isInvertible_of_fst_eq_fst
    (D := mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p) A
    (fun w ↦ fst_mfderiv_fiberDerivMap_apply L hf w) fun b ↦ ?_
  have h : (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p
      ((0 : EB), b)).2 = fiberHessianIn (trivializationAt F E p.proj) L p b :=
    congrArg Prod.snd (mfderiv_fiberDerivMap_inr_apply L hf b)
  exact h.trans (congrArg (fun T : F →L[𝕜] (F →L[𝕜] 𝕜) ↦ T b) hA).symm

/-- Conversely, an invertible `T_p 𝔽L` has an injective Hessian: the vertical block of an
injective map is injective. -/
theorem isFiberNondegenerateAt_of_isInvertible (L : TotalSpace F E → 𝕜) {p : TotalSpace F E}
    (hf : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p)
    (h : (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p).IsInvertible) :
    IsFiberNondegenerateAt L p := by
  intro b b' hbb'
  have h3 : ((0 : EB), b) = ((0 : EB), b') :=
    h.injective ((mfderiv_fiberDerivMap_inr_apply L hf b).trans
      ((congrArg (fun φ ↦ ((0 : EB), φ)) hbb').trans
        (mfderiv_fiberDerivMap_inr_apply L hf b').symm))
  exact congrArg Prod.snd h3

end Invertible

section Smooth

variable [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

/-- **`𝔽L` of a `C^{n+1}` function is a `C^n` bundle map** (AutoFormalizer's
`contMDiff_tangentFiberDerivative`, `Mechanics/Symplectic/FiberDerivative.lean:102`, at any vector
bundle). In the frame at `π p₀` the fibre readout is `p ↦ D(L ∘ e₀.symm (π p))((e₀ p).2)`, the
parametric derivative of the `C^{n+1}` family `(p, w) ↦ L ⟨π p, e₀.symm (π p) w⟩` along
`p ↦ (e₀ p).2`: `ContMDiffAt.mfderiv` on the model fibre. That theorem asks a `C^1` total space,
which is the one use of `IsManifold IB 1 B` and `ContMDiffVectorBundle 1 F E IB`. -/
theorem contMDiff_fiberDerivMap {n : ℕ∞ω} {L : TotalSpace F E → 𝕜}
    (hL : ContMDiff (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) (n + 1) L) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) n (fiberDerivMap L) := by
  intro p₀
  have hb : p₀.proj ∈ (trivializationAt F E p₀.proj).baseSet :=
    mem_baseSet_trivializationAt F E p₀.proj
  have hev : ∀ᶠ p : TotalSpace F E in 𝓝 p₀, p.proj ∈ (trivializationAt F E p₀.proj).baseSet :=
    (FiberBundle.continuous_proj F E).continuousAt.eventually_mem
      ((trivializationAt F E p₀.proj).open_baseSet.mem_nhds hb)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨Bundle.contMDiff_proj (E := E) p₀, ?_⟩
  simp only [fiberDerivMap_proj]
  have hΨ : ContMDiffAt ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) (n + 1)
      (fun q : TotalSpace F E × F ↦
        (⟨q.1.proj, (trivializationAt F E p₀.proj).symm q.1.proj q.2⟩ : TotalSpace F E))
      (p₀, (trivializationAt F E p₀.proj p₀).2) := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨((Bundle.contMDiff_proj (E := E)).comp contMDiff_fst) _, ?_⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hev.prod_inl_nhds (trivializationAt F E p₀.proj p₀).2] with q hq
    exact congrArg Prod.snd ((trivializationAt F E p₀.proj).apply_mk_symm hq q.2)
  have hf : ContMDiffAt ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, F)) 𝓘(𝕜) (n + 1)
      (Function.uncurry fun (p : TotalSpace F E) (w : F) ↦
        L ⟨p.proj, (trivializationAt F E p₀.proj).symm p.proj w⟩)
      (p₀, (trivializationAt F E p₀.proj p₀).2) :=
    hL.contMDiffAt.comp _ hΨ
  have hg : ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
      (fun p : TotalSpace F E ↦ (trivializationAt F E p₀.proj p).2) p₀ :=
    (Bundle.contMDiffAt_totalSpace.mp (contMDiffAt_id (I := IB.prod 𝓘(𝕜, F)) (x := p₀))).2
  refine (ContMDiffAt.mfderiv
    (f := fun (p : TotalSpace F E) (w : F) ↦
      L ⟨p.proj, (trivializationAt F E p₀.proj).symm p.proj w⟩)
    (g := fun p : TotalSpace F E ↦ (trivializationAt F E p₀.proj p).2) hf hg
    le_rfl).congr_of_eventuallyEq ?_
  filter_upwards [hev] with p hp
  rw [trivializationAt_fiberDerivMap_snd L p₀.proj hp]
  refine ((congrFun (inTangentCoordinates_model_space _ _ _ p₀) p).trans ?_).symm
  exact mfderiv_eq_fderiv

/-- `𝔽L` of a `C^{n+1}` function, `n ≠ 0`, is differentiable at every point: the hypothesis the
vertical block and the invertibility criterion consume. -/
theorem mdifferentiableAt_fiberDerivMap {n : ℕ∞ω} {L : TotalSpace F E → 𝕜}
    (hL : ContMDiff (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜) (n + 1) L) (hn : n ≠ 0) (p : TotalSpace F E) :
    MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) (fiberDerivMap L) p :=
  (contMDiff_fiberDerivMap hL p).mdifferentiableAt hn

end Smooth

section Quadratic

/-- **Fibrewise quadratic `L` has fibre derivative linear in the fibre** (Saunders, Exercise
2.3.3, second sentence: "if each `L ∘ ι_p` is a quadratic function on `E_p` … then `𝔽L` is
actually a vector bundle morphism"): for `L ⟨x, v⟩ = Q x v v`, `𝔽L ⟨x, v⟩ w = Q x v w + Q x w v`,
so `v ↦ 𝔽L ⟨x, v⟩` is the linear map `Q x + (Q x)ᵀ`. Read in the preferred frame, where `Q x`
transports to the bounded bilinear `(w, w') ↦ Q x (e.symmL w) (e.symmL w')` on `F` through
`ContinuousLinearMap.precomp`, and the diagonal derivative is `hasFDerivAt_apply_self`. -/
theorem fiberDeriv_quadratic_apply (Q : ∀ x, E x →L[𝕜] E x →L[𝕜] 𝕜) (p : TotalSpace F E)
    (v : E p.proj) :
    fiberDeriv (fun q : TotalSpace F E ↦ Q q.proj q.2 q.2) p v =
      Q p.proj p.2 v + Q p.proj v p.2 := by
  obtain ⟨x, y⟩ := p
  have hb : x ∈ (trivializationAt F E x).baseSet := mem_baseSet_trivializationAt F E x
  have hfun : (fun w : F ↦ Q x ((trivializationAt F E x).symm x w)
        ((trivializationAt F E x).symm x w)) =
      fun w : F ↦ ((ContinuousLinearMap.precomp 𝕜 ((trivializationAt F E x).symmL 𝕜 x)).comp
        ((Q x).comp ((trivializationAt F E x).symmL 𝕜 x))) w w := funext fun w ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      Trivialization.symmL_apply (R := 𝕜) _ hb]
  have hy : (trivializationAt F E x).symmL 𝕜 x (trivializationAt F E x ⟨x, y⟩).2 = y := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hb,
      Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ hb]
  simp only [fiberDeriv, fiberDerivIn, ContinuousLinearMap.comp_apply]
  rw [hfun, (ContinuousLinearMap.hasFDerivAt_apply_self _ _).fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, hy,
    Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ hb]

end Quadratic

end Bundle

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The Lagrangian case is the instance `E = TM`**: on the tangent bundle the preferred
trivialization at `π v` is the identity on its own fibre, so the fibre derivative is the plain
`fderiv` on `TangentSpace I q = E`; this is AutoFormalizer's `tangentFiberDerivative` on the nose
(`Mechanics/Symplectic/FiberDerivative.lean:58`). `IsManifold I 1 M` is what makes `TM` a vector
bundle. -/
theorem Bundle.fiberDeriv_tangentBundle (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    Bundle.fiberDeriv L v = fderiv 𝕜 (fun w : TangentSpace I v.proj ↦ L ⟨v.proj, w⟩) v.2 := by
  simp only [Bundle.fiberDeriv, Bundle.fiberDerivIn, TangentBundle.symm_trivializationAt_self,
    TangentBundle.trivializationAt_self_snd,
    TangentBundle.continuousLinearMapAt_trivializationAt_self]
  exact ContinuousLinearMap.comp_id _

/-- On `TM` the fibre Hessian in the preferred trivialization is the plain second `fderiv` on
`TangentSpace I (π v) = E`. -/
theorem Bundle.fiberHessianIn_tangentBundle (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v =
      fderiv 𝕜 (fun w : TangentSpace I v.proj ↦
        fderiv 𝕜 (fun u : TangentSpace I v.proj ↦ L ⟨v.proj, u⟩) w) v.2 := by
  simp only [Bundle.fiberHessianIn, TangentBundle.symm_trivializationAt_self,
    TangentBundle.trivializationAt_self_snd]
  rfl

/-- On `TM` the Legendre condition is the invertibility of the fibre Hessian of `L` — regularity,
the pointwise predicate of AutoFormalizer's `Mechanics/Symplectic/LegendreHyperregular.lean:58`
(named `IsHyperregularAt` there) — on the nose. -/
theorem Bundle.isRegularAt_tangentBundle (L : TangentBundle I M → 𝕜) (v : TangentBundle I M) :
    Bundle.IsRegularAt L v ↔ (fderiv 𝕜 (fun w : TangentSpace I v.proj ↦
      fderiv 𝕜 (fun u : TangentSpace I v.proj ↦ L ⟨v.proj, u⟩) w) v.2).IsInvertible := by
  rw [Bundle.IsRegularAt, Bundle.fiberHessianIn_tangentBundle]
  exact Iff.rfl

/-- On `TM` the fibre inclusion at `x` is `w ↦ ⟨x, w⟩`, and it is `C^n` for every `n`: in the
trivialization at `x` it is the identity (`TangentBundle.trivializationAt_self_snd`). -/
theorem Bundle.contMDiffAt_fiberInclusion_tangentBundle {n : ℕ∞ω} (x : M) (u : E) :
    ContMDiffAt 𝓘(𝕜, E) (I.prod 𝓘(𝕜, E)) n (fun w : E ↦ (⟨x, w⟩ : TangentBundle I M)) u := by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  exact contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
    TangentBundle.trivializationAt_self_snd (I := I) (⟨x, w⟩ : TangentBundle I M))

/-- A `C^n` function on `TM` is `C^n` on each fibre `TangentSpace I x = E`. -/
theorem Bundle.contDiffAt_fiber_of_contMDiff {n : ℕ∞ω} {L : TangentBundle I M → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) n L) (x : M) (u : E) :
    ContDiffAt 𝕜 n (fun w : E ↦ L ⟨x, w⟩) u :=
  contMDiffAt_iff_contDiffAt.1
    ((hL _).comp u (Bundle.contMDiffAt_fiberInclusion_tangentBundle x u))

/-- The Legendre condition is a genuine hypothesis: the zero Lagrangian on `TM` is regular
nowhere, its fibre Hessian being `0`. -/
theorem Bundle.not_isRegularAt_zero [Nontrivial E] (v : TangentBundle I M) :
    ¬ Bundle.IsRegularAt (fun _ : TangentBundle I M ↦ (0 : 𝕜)) v := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  refine hb (h.injective ?_)
  rw [Bundle.fiberHessianIn_tangentBundle]
  simp
  rfl

end Tangent

end
