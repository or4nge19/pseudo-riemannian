/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Algebra.SMul
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.ContMDiffTransitions.LocalDiffeomorph
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Orientation

/-!
# Orientations along local diffeomorphisms and orientations of quotients

A `C^n` local diffeomorphism `h : M → N`, `n ≠ 0`, carries an orientation `o` of `N` to the
orientation `x ↦ (T_x h)⁻¹ · o (h x)` of `M`, "the orientation associated with `o` by `h`"
(Bourbaki, *Variétés* 10.2.5 b): `VectorBundleOrientation.comap`, contravariant in `h` (`comap_id`,
`comap_comp`) and compatible with reversal (`comap_neg`). Along a surjective local diffeomorphism
an orientation descends iff `T f` carries it to one orientation on each fibre
(`VectorBundleOrientation.exists_comap_eq_iff`).

The criterion for a quotient (10.2.8 c) is stated for a family `D` of deck diffeomorphisms,
`f ∘ φ = f`, acting transitively on the fibres: `N` is orientable iff `M` has a `D`-invariant
orientation; over a preconnected `M`, one local diffeomorphism `φ` with `f ∘ φ = f` that reverses
an orientation at one point makes `N` non-orientable. The orbit spaces of `MulAction` and
`AddAction` are its instances.

## Main definitions

* `VectorBundleOrientation.comap`: the orientation associated by a local diffeomorphism.
* `VectorBundleOrientation.ofModelSpace`: the constant orientation of the tangent bundle of a
  model space.

## Main statements

* `VectorBundleOrientation.eventually_mapOrientation_map_symm`: transport by inverse differentials
  is locally constant, in the degree of the rank.
* `VectorBundleOrientation.exists_comap_eq_iff`: descent of orientations.
* `VectorBundleOrientation.nonempty_iff_exists_comap_eq_of_deck`: the criterion 10.2.8 c.
* `VectorBundleOrientation.isEmpty_of_comp_eq`: one reversing deck transformation.
* `MulAction.nonempty_orientation_quotient_iff`, `AddAction.nonempty_orientation_quotient_iff`,
  `MulAction.isEmpty_orientation_quotient`, `AddAction.isEmpty_orientation_quotient`.

## Implementation notes

The orientations are indexed by any `ι` with `Fintype.card ι = finrank ℝ E`, the hypothesis of the
theory of `VectorBundleOrientation`; no finite dimensionality is assumed, since a nonempty `ι`
forces it and an empty `ι` is the degree `0`. `@[to_additive]` cannot translate a statement that
negates a fibre orientation at a translated point (it translates the auxiliary instance proof of
`Orientation`), so the additive corollaries are written by hand from the group-free criterion.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.3–10.2.5,
  10.2.8 c.
* F. Paulin, *Géométrie différentielle*, 6.3 and Exercise E.142.
-/

@[expose] public section

noncomputable section

open Bundle Filter Module Set
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- The chain rule for a map `φ` with `f ∘ φ = f`: `T_{φ x} f ∘ T_x φ = T_x f`. -/
theorem mfderiv_comp_apply_of_comp_eq {f : M → N} {φ : M → M} {x : M}
    (hf : MDifferentiableAt I I' f (φ x)) (hφ : MDifferentiableAt I I φ x) (hfφ : f ∘ φ = f)
    (v : TangentSpace I x) : mfderiv I I' f (φ x) (mfderiv I I φ x v) = mfderiv I I' f x v :=
  (mfderiv_comp_apply x hf hφ v).symm.trans
    (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I' (f x) ↦ L v)
      (Filter.EventuallyEq.mfderiv_eq (Eventually.of_forall fun z ↦ congrFun hfφ z)))

omit [Fintype ι] in
/-- Transport along `L` undoes transport along `L⁻¹`. -/
theorem Orientation.map_map_symm_toLinearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W)
    (w : Orientation ℝ W ι) :
    Orientation.map ι L.toLinearEquiv (Orientation.map ι L.symm.toLinearEquiv w) = w :=
  (Orientation.map ι L.toLinearEquiv).apply_symm_apply w

omit [Fintype ι] in
/-- Transport along `L⁻¹` undoes transport along `L`. -/
theorem Orientation.map_symm_map_toLinearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W)
    (v : Orientation ℝ V ι) :
    Orientation.map ι L.symm.toLinearEquiv (Orientation.map ι L.toLinearEquiv v) = v :=
  (Orientation.map ι L.toLinearEquiv).symm_apply_apply v

/-- The differential equivalence of a local diffeomorphism applies as the differential. -/
theorem IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_apply {f : M → N}
    (hf : IsLocalDiffeomorph I I' n f) (hn : n ≠ 0) (x : M) (v : TangentSpace I x) :
    hf.mfderivToContinuousLinearEquiv hn x v = mfderiv I I' f x v :=
  congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I' (f x) ↦ L v)
    (hf.mfderivToContinuousLinearEquiv_coe hn x)

/-- The differential undoes its inverse. -/
@[simp]
theorem IsLocalDiffeomorph.mfderiv_apply_mfderivToContinuousLinearEquiv_symm {f : M → N}
    (hf : IsLocalDiffeomorph I I' n f) (hn : n ≠ 0) (x : M) (w : TangentSpace I' (f x)) :
    mfderiv I I' f x ((hf.mfderivToContinuousLinearEquiv hn x).symm w) = w :=
  (hf.mfderivToContinuousLinearEquiv_apply hn x _).symm.trans
    ((hf.mfderivToContinuousLinearEquiv hn x).apply_symm_apply w)

/-- The differential of a local section `s` of a local diffeomorphism `f` is the inverse of the
differential of `f` at `s y`. -/
theorem IsLocalDiffeomorph.mfderiv_apply_eq_symm_of_eventuallyEq {f : M → N}
    (hf : IsLocalDiffeomorph I I' n f) (hn : n ≠ 0) {s : N → M} {y : N}
    (hs : MDifferentiableAt I' I s y) (hfs : f ∘ s =ᶠ[𝓝 y] id) (w : TangentSpace I' y) :
    mfderiv I' I s y w = (hf.mfderivToContinuousLinearEquiv hn (s y)).symm w :=
  (hf.mfderivToContinuousLinearEquiv hn (s y)).injective
    ((hf.mfderivToContinuousLinearEquiv_apply hn (s y) _).trans
      ((mfderiv_comp_apply y ((hf (s y)).mdifferentiableAt hn) hs w).symm.trans
        ((congrArg (fun L : TangentSpace I' y →L[ℝ] TangentSpace I' y ↦ L w)
          (hfs.mfderiv_eq.trans mfderiv_id)).trans
          ((hf.mfderivToContinuousLinearEquiv hn (s y)).apply_symm_apply w).symm)))

/-- In the tangent bundle of a model space every trivialization is the identity on the fibres. -/
theorem TangentBundle.linearEquivAt_trivializationAt_modelSpace (b x : H)
    (hx : x ∈ (trivializationAt E (TangentSpace I : H → Type _) b).baseSet) :
    (trivializationAt E (TangentSpace I : H → Type _) b).linearEquivAt ℝ x hx =
      LinearEquiv.refl ℝ E :=
  LinearEquiv.ext fun _ ↦ by
    rw [Trivialization.linearEquivAt_apply, trivializationAt_model_space_apply]
    rfl

namespace VectorBundleOrientation

/-- The constant orientation `o` of the tangent bundle of a model space. -/
def ofModelSpace (I : ModelWithCorners ℝ E H) (o : Orientation ℝ E ι) :
    VectorBundleOrientation E (TangentSpace I : H → Type _) ι where
  toFun _ := o
  eventually_mapOrientation_eq' b := Eventually.of_forall fun x hx ↦ by
    rw [Trivialization.mapOrientation, Trivialization.mapOrientation,
      TangentBundle.linearEquivAt_trivializationAt_modelSpace,
      TangentBundle.linearEquivAt_trivializationAt_modelSpace]
    rfl

omit [Fintype ι] in
@[simp]
theorem ofModelSpace_apply (I : ModelWithCorners ℝ E H) (o : Orientation ℝ E ι) (x : H) :
    ofModelSpace I o x = o :=
  rfl

variable [IsManifold I 1 M] [IsManifold I' 1 N]

/-- **Transport by inverse differentials is locally constant**: for `h` that is `C^n` at `x₀`,
`n ≠ 0`, and linear equivalences `L x` equal to `T_x h` near `x₀`, the orientations
`(L x)⁻¹ · o (h x)` read in the preferred trivialization at `x₀` are constant near `x₀`, in the
degree of the rank. -/
theorem eventually_mapOrientation_map_symm (hι : Fintype.card ι = finrank ℝ E) {h : M → N}
    {x₀ : M} (hh : ContMDiffAt I I' n h x₀) (hn : n ≠ 0)
    (L : ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I' (h x))
    (hL : ∀ᶠ x in 𝓝 x₀, (L x : TangentSpace I x →L[ℝ] TangentSpace I' (h x)) = mfderiv I I' h x)
    (o : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) :
    ∀ᶠ x in 𝓝 x₀, ∀ hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet,
      (trivializationAt E (TangentSpace I : M → Type _) x₀).mapOrientation ι hx
          (Orientation.map ι (L x).symm.toLinearEquiv (o (h x))) =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' x₀)
          (Orientation.map ι (L x₀).symm.toLinearEquiv (o (h x₀))) := by
  set eM := trivializationAt E (TangentSpace I : M → Type _) x₀
  set eN := trivializationAt E' (TangentSpace I' : N → Type _) (h x₀)
  have hx₀ : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hhx₀ : h x₀ ∈ eN.baseSet := FiberBundle.mem_baseSet_trivializationAt' (h x₀)
  let D : ∀ x, x ∈ eM.baseSet → h x ∈ eN.baseSet → E' ≃ₗ[ℝ] E := fun x hx hhx ↦
    (eN.linearEquivAt ℝ (h x) hhx).symm.trans
      ((L x).symm.toLinearEquiv.trans (eM.linearEquivAt ℝ x hx))
  set D₀ := D x₀ hx₀ hhx₀
  have hkey : ∀ x (hx : x ∈ eM.baseSet) (hhx : h x ∈ eN.baseSet),
      eM.mapOrientation ι hx (Orientation.map ι (L x).symm.toLinearEquiv (o (h x))) =
        Orientation.map ι (D x hx hhx) (eN.mapOrientation ι hhx (o (h x))) := by
    intro x hx hhx
    simp only [Bundle.Trivialization.mapOrientation]
    rw [← Orientation.map_trans, ← Orientation.map_trans]
    exact congrArg (fun L ↦ Orientation.map ι L (o (h x)))
      (LinearEquiv.ext fun v ↦ by simp [D, eN.symm_apply_apply_mk hhx])
  have hloc : ∀ᶠ x in 𝓝 x₀, ∀ hy : h x ∈ eN.baseSet,
      eN.mapOrientation ι hy (o (h x)) = eN.mapOrientation ι hhx₀ (o (h x₀)) :=
    hh.continuousAt.eventually (o.eventually_mapOrientation_eq' (h x₀))
  -- the transition `D x₀ ∘ (D x)⁻¹` of `E` fixes orientations near `x₀`
  have hfix : ∀ᶠ x in 𝓝 x₀, ∀ (hx : x ∈ eM.baseSet) (hhx : h x ∈ eN.baseSet)
      (w : Orientation ℝ E ι), Orientation.map ι ((D x hx hhx).symm.trans D₀) w = w := by
    rcases isEmpty_or_nonempty ι with hι' | hι'
    · exact Eventually.of_forall fun x hx hhx w ↦ Orientation.map_of_isEmpty ι w _
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hι ▸ Fintype.card_pos)
    have : FiniteDimensional ℝ E' := LinearEquiv.finiteDimensional D₀.symm
    set K := inTangentCoordinates I I' id h (mfderiv I I' h) x₀
    have hK : ∀ x (hx : x ∈ eM.baseSet) (hhx : h x ∈ eN.baseSet),
        (L x : TangentSpace I x →L[ℝ] TangentSpace I' (h x)) = mfderiv I I' h x →
        ((K x : E →L[ℝ] E') : E →ₗ[ℝ] E') = ((D x hx hhx).symm : E →ₗ[ℝ] E') := by
      intro x hx hhx hLx
      ext v
      simp only [K, inTangentCoordinates]
      rw [ContinuousLinearMap.inCoordinates_eq (x₀ := id x₀) (x := id x) hx hhx]
      simp [D]
      rw [← hLx]
      rfl
    have hA : ∀ x (hx : x ∈ eM.baseSet) (hhx : h x ∈ eN.baseSet),
        (L x : TangentSpace I x →L[ℝ] TangentSpace I' (h x)) = mfderiv I I' h x →
        (((D₀.toContinuousLinearEquiv : E' →L[ℝ] E).comp (K x) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          (((D x hx hhx).symm.trans D₀ : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) := by
      intro x hx hhx hLx
      exact LinearMap.ext fun v ↦ by
        simpa using congrArg D₀ (LinearMap.congr_fun (hK x hx hhx hLx) v)
    have hc : ContinuousAt (fun x ↦ LinearMap.det
        (((D₀.toContinuousLinearEquiv : E' →L[ℝ] E).comp (K x) : E →L[ℝ] E) : E →ₗ[ℝ] E)) x₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.clm_comp
        (hh.mfderiv_const (m := 0)
          (by rw [zero_add]; exact ENat.one_le_iff_ne_zero_withTop.2 hn)).continuousAt)
    have h1 : LinearMap.det
        (((D₀.toContinuousLinearEquiv : E' →L[ℝ] E).comp (K x₀) : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
      rw [hA x₀ hx₀ hhx₀ hL.self_of_nhds, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    filter_upwards [hc.eventually (lt_mem_nhds (h1 ▸ one_pos)), hL] with x hpos hLx hx hhx w
    exact (Orientation.map_eq_iff_det_pos w _ hι).2 (hA x hx hhx hLx ▸ hpos)
  filter_upwards [hfix, hloc, eM.open_baseSet.mem_nhds hx₀,
    hh.continuousAt.preimage_mem_nhds (eN.open_baseSet.mem_nhds hhx₀)] with x hf hl hxM hxN hx
  rw [hkey x hx hxN, hkey x₀ hx₀ hhx₀, hl hxN]
  have hD : D x₀ hx₀ hhx₀ = (D x hx hxN).trans ((D x hx hxN).symm.trans D₀) :=
    LinearEquiv.ext fun v ↦ (congrArg D₀ ((D x hx hxN).symm_apply_apply v)).symm
  exact (hf hx hxN _).symm.trans ((Orientation.map_trans _ _ _).symm.trans
    (congrArg (fun F ↦ Orientation.map ι F (eN.mapOrientation ι hhx₀ (o (h x₀)))) hD.symm))

/-- **The orientation associated by a local diffeomorphism** (Bourbaki 10.2.5 b): `(T_x h)⁻¹`
carries the orientation of `T_{h x} N` to `T_x M`. -/
def comap (hι : Fintype.card ι = finrank ℝ E) {h : M → N} (hh : IsLocalDiffeomorph I I' n h)
    (hn : n ≠ 0) (o : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) :
    VectorBundleOrientation E (TangentSpace I : M → Type _) ι where
  toFun x := Orientation.map ι (hh.mfderivToContinuousLinearEquiv hn x).symm.toLinearEquiv
    (o (h x))
  eventually_mapOrientation_eq' x₀ :=
    eventually_mapOrientation_map_symm hι (hh.contMDiff x₀) hn
      (hh.mfderivToContinuousLinearEquiv hn)
      (Eventually.of_forall fun x ↦ hh.mfderivToContinuousLinearEquiv_coe hn x) o

variable (hι : Fintype.card ι = finrank ℝ E) (hn : n ≠ 0)

theorem comap_apply {h : M → N} (hh : IsLocalDiffeomorph I I' n h)
    (o : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) (x : M) :
    o.comap hι hh hn x =
      Orientation.map ι (hh.mfderivToContinuousLinearEquiv hn x).symm.toLinearEquiv (o (h x)) :=
  rfl

/-- `comap` sees the map only. -/
theorem comap_congr {h₁ h₂ : M → N} (hh₁ : IsLocalDiffeomorph I I' n h₁)
    (hh₂ : IsLocalDiffeomorph I I' n h₂) (he : h₁ = h₂)
    (o : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) :
    o.comap hι hh₁ hn = o.comap hι hh₂ hn := by
  subst he
  rfl

@[simp]
theorem comap_neg {h : M → N} (hh : IsLocalDiffeomorph I I' n h)
    (o : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) :
    (-o).comap hι hh hn = -o.comap hι hh hn :=
  ext fun x ↦ Module.Ray.map_neg _ (o (h x))

@[simp]
theorem comap_id (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) :
    o.comap hι (Diffeomorph.refl I M n).isLocalDiffeomorph hn = o := by
  refine ext fun x ↦ ?_
  have hL : ((Diffeomorph.refl I M n).isLocalDiffeomorph.mfderivToContinuousLinearEquiv hn
      x).symm.toLinearEquiv = LinearEquiv.refl ℝ (TangentSpace I x) :=
    LinearEquiv.ext fun v ↦ (ContinuousLinearEquiv.symm_apply_eq _).2
      ((((Diffeomorph.refl I M n).isLocalDiffeomorph.mfderivToContinuousLinearEquiv_apply hn x
        v).trans (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
          (mfderiv_id (I := I) (x := x)))).symm)
  exact (congrArg (fun L ↦ Orientation.map ι L (o x)) hL).trans
    (DFunLike.congr_fun (Orientation.map_refl ι) (o x))

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' 1 P]

/-- **`comap` is contravariant**: the orientation associated by `h₂ ∘ h₁` is the one associated
by `h₁` with the one associated by `h₂`. -/
theorem comap_comp (hι' : Fintype.card ι = finrank ℝ E') {h₁ : M → N} {h₂ : N → P}
    (hh₁ : IsLocalDiffeomorph I I' n h₁) (hh₂ : IsLocalDiffeomorph I' I'' n h₂)
    (o : VectorBundleOrientation E'' (TangentSpace I'' : P → Type _) ι) :
    o.comap hι (hh₂.comp hh₁) hn = (o.comap hι' hh₂ hn).comap hι hh₁ hn := by
  refine ext fun x ↦ ?_
  rw [comap_apply, comap_apply, comap_apply, ← Orientation.map_trans]
  refine congrArg (fun L ↦ Orientation.map ι L (o (h₂ (h₁ x)))) (LinearEquiv.ext fun v ↦
    ((hh₂.comp hh₁).mfderivToContinuousLinearEquiv hn x).symm_apply_eq.2 ?_)
  exact ((congrArg (mfderiv I' I'' h₂ (h₁ x))
    (hh₁.mfderiv_apply_mfderivToContinuousLinearEquiv_symm hn x _)).trans
      (hh₂.mfderiv_apply_mfderivToContinuousLinearEquiv_symm hn (h₁ x) v)).symm.trans
    ((mfderiv_comp_apply x ((hh₂ (h₁ x)).mdifferentiableAt hn)
      ((hh₁ x).mdifferentiableAt hn) _).symm.trans
        ((hh₂.comp hh₁).mfderivToContinuousLinearEquiv_apply hn x _).symm)

/-- An orientation associated by `f` is invariant under every local diffeomorphism `φ` of `M` with
`f ∘ φ = f`. -/
theorem comap_comap_of_comp_eq {f : M → N} (hf : IsLocalDiffeomorph I I' n f) {φ : M → M}
    (hφ : IsLocalDiffeomorph I I n φ) (hfφ : f ∘ φ = f)
    (o : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) :
    (o.comap hι hf hn).comap hι hφ hn = o.comap hι hf hn :=
  (comap_comp hι hn hι hφ hf o).symm.trans (comap_congr hι hn _ hf hfφ o)

/-- **Orientations descend** along a surjective local diffeomorphism: an orientation of `M` is
associated with an orientation of `N` iff `T f` carries it to one orientation on each fibre. -/
theorem exists_comap_eq_iff {f : M → N} (hf : IsLocalDiffeomorph I I' n f) (hsurj : f.Surjective)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) :
    (∃ o' : VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι,
        o'.comap hι hf hn = o) ↔
      ∀ x y, f x = f y →
        Orientation.map ι (hf.mfderivToContinuousLinearEquiv hn x).toLinearEquiv (o x) =
          Orientation.map ι (hf.mfderivToContinuousLinearEquiv hn y).toLinearEquiv (o y) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₁⟩⟩
  · have hN : IsEmpty N := ⟨fun y ↦ hM.false (hsurj y).choose⟩
    exact ⟨fun _ x ↦ isEmptyElim x, fun _ ↦ ⟨⟨fun y ↦ isEmptyElim y, fun y ↦ isEmptyElim y⟩,
      ext fun x ↦ isEmptyElim x⟩⟩
  have hι' : Fintype.card ι = finrank ℝ E' :=
    hι.trans (hf.mfderivToContinuousLinearEquiv hn x₁).toLinearEquiv.finrank_eq
  constructor
  · rintro ⟨o', rfl⟩ x y hxy
    rw [comap_apply, comap_apply, Orientation.map_map_symm_toLinearEquiv,
      Orientation.map_map_symm_toLinearEquiv, hxy]
  intro hb
  obtain ⟨g, hg⟩ := hsurj.hasRightInverse
  refine ⟨⟨fun y ↦ (Orientation.map ι (hf.mfderivToContinuousLinearEquiv hn (g y)).toLinearEquiv
    (o (g y)) : Orientation ℝ E' ι), fun y₀ ↦ ?_⟩, ext fun x ↦ ?_⟩
  · obtain ⟨Φ, hx₀, heq⟩ := isLocalDiffeomorphAt_iff.1 (hf (g y₀))
    have hy₀ : y₀ ∈ Φ.target := by
      rw [← hg y₀, heq hx₀]
      exact Φ.map_source hx₀
    have hright : ∀ y ∈ Φ.target, f (Φ.symm y) = y := fun y hy ↦
      (heq (Φ.toPartialEquiv.map_target hy)).trans (Φ.toPartialEquiv.right_inv hy)
    let L : ∀ y : N, TangentSpace I' y ≃L[ℝ] TangentSpace I (Φ.symm y) := fun y ↦
      (hf.mfderivToContinuousLinearEquiv hn (Φ.symm y)).symm
    have hL : ∀ᶠ y in 𝓝 y₀,
        (L y : TangentSpace I' y →L[ℝ] TangentSpace I (Φ.symm y)) = mfderiv I' I Φ.symm y :=
      eventually_of_mem (Φ.open_target.mem_nhds hy₀) fun y hy ↦ ContinuousLinearMap.ext fun w ↦
        (hf.mfderiv_apply_eq_symm_of_eventuallyEq hn
          ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt hn)
          (eventually_of_mem (Φ.open_target.mem_nhds hy) hright) w).symm
    have hloc := eventually_mapOrientation_map_symm hι'
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hy₀)) hn L hL o
    have hbasic : ∀ y ∈ Φ.target,
        (Orientation.map ι (hf.mfderivToContinuousLinearEquiv hn (g y)).toLinearEquiv
          (o (g y)) : Orientation ℝ E' ι) =
        Orientation.map ι (hf.mfderivToContinuousLinearEquiv hn (Φ.symm y)).toLinearEquiv
          (o (Φ.symm y)) := fun y hy ↦
      hb (g y) (Φ.symm y) ((hg y).trans (hright y hy).symm)
    filter_upwards [hloc, Φ.open_target.mem_nhds hy₀] with y h1 hyT hy
    exact (congrArg _ (hbasic y hyT)).trans ((h1 hy).trans (congrArg _ (hbasic y₀ hy₀).symm))
  · exact (congrArg (Orientation.map ι (hf.mfderivToContinuousLinearEquiv hn x).symm.toLinearEquiv)
      (hb (g (f x)) x (hg (f x)))).trans (Orientation.map_symm_map_toLinearEquiv _ (o x))

/-- **Orientations of a quotient** (Bourbaki 10.2.8 c, general form): for a surjective local
diffeomorphism `f` and a family `D` of diffeomorphisms of `M` with `f ∘ φ = f`, acting
transitively on the fibres of `f`, `N` is orientable iff `M` has a `D`-invariant orientation. -/
theorem nonempty_iff_exists_comap_eq_of_deck {f : M → N} (hf : IsLocalDiffeomorph I I' n f)
    (hsurj : f.Surjective) (D : Set (M ≃ₘ^n⟮I, I⟯ M))
    (hD : ∀ φ ∈ D, f ∘ φ = f) (htr : ∀ x y, f x = f y → ∃ φ ∈ D, φ y = x) :
    Nonempty (VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) ↔
      ∃ o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι,
        ∀ φ ∈ D, o.comap hι φ.isLocalDiffeomorph hn = o := by
  refine ⟨fun ⟨o'⟩ ↦ ⟨o'.comap hι hf hn, fun φ hφ ↦
    comap_comap_of_comp_eq hι hn hf φ.isLocalDiffeomorph (hD φ hφ) o'⟩, fun ⟨o, ho⟩ ↦
    ⟨((exists_comap_eq_iff hι hn hf hsurj o).2 fun x y hxy ↦ ?_).choose⟩⟩
  obtain ⟨φ, hφ, rfl⟩ := htr x y hxy
  rw [← congrArg (· y) (ho φ hφ), comap_apply, ← Orientation.map_trans]
  exact congrArg (fun L ↦ Orientation.map ι L (o (φ y))) (LinearEquiv.ext fun v ↦
    (hf.mfderivToContinuousLinearEquiv_apply hn (φ y) v).trans ((congrArg (mfderiv I I' f (φ y))
      (φ.isLocalDiffeomorph.mfderiv_apply_mfderivToContinuousLinearEquiv_symm hn y v).symm).trans
    ((mfderiv_comp_apply_of_comp_eq ((hf (φ y)).mdifferentiableAt hn)
      ((φ.isLocalDiffeomorph y).mdifferentiableAt hn) (hD φ hφ) _).trans
        (hf.mfderivToContinuousLinearEquiv_apply hn y _).symm)))

/-- **One reversing deck transformation** (Bourbaki 10.2.8 c, `M` preconnected): if a local
diffeomorphism `φ` of `M` with `f ∘ φ = f` reverses an orientation of `M` at one point, `N` is not
orientable. -/
theorem isEmpty_of_comp_eq [PreconnectedSpace M] {f : M → N} (hf : IsLocalDiffeomorph I I' n f)
    {φ : M → M} (hφ : IsLocalDiffeomorph I I n φ) (hfφ : f ∘ φ = f)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (x : M)
    (hrev : o.comap hι hφ hn x = -o x) :
    IsEmpty (VectorBundleOrientation E' (TangentSpace I' : N → Type _) ι) := by
  refine ⟨fun o' ↦ Module.Ray.ne_neg_self (o x) ((DFunLike.congr_fun ?_ x).symm.trans hrev)⟩
  rcases o.eq_or_eq_neg hι (o'.comap hι hf hn) with h | h <;> rw [h]
  · exact comap_comap_of_comp_eq hι hn hf hφ hfφ o'
  · rw [comap_neg, comap_comap_of_comp_eq hι hn hf hφ hfφ o']

end VectorBundleOrientation

section Quotient

variable [IsManifold I n M] [IsManifold I 1 M]
  (hι : Fintype.card ι = finrank ℝ E) (hn : n ≠ 0)

namespace MulAction

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold I 1 (orbitRel.Quotient G M)]

/-- **Orientations of an orbit space** (Bourbaki 10.2.8 c): `M / G` is orientable iff `M` has a
`G`-invariant orientation. -/
theorem nonempty_orientation_quotient_iff :
    Nonempty (VectorBundleOrientation E
        (TangentSpace I : orbitRel.Quotient G M → Type _) ι) ↔
      ∃ o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι,
        ∀ g : G, o.comap hι (toDiffeomorph g).isLocalDiffeomorph hn = o := by
  rw [VectorBundleOrientation.nonempty_iff_exists_comap_eq_of_deck hι hn
    isLocalDiffeomorph_quotientMk Quotient.mk_surjective (range toDiffeomorph)
    (fun _ ⟨g, hg⟩ ↦ hg ▸ funext fun y ↦ Quotient.sound (mem_orbit y g))
    (fun x y hxy ↦ (mem_orbit_iff.1 (Quotient.exact hxy)).elim fun g hg ↦
      ⟨toDiffeomorph g, ⟨g, rfl⟩, hg⟩)]
  simp only [forall_mem_range]

/-- **One reversing element** (Bourbaki 10.2.8 c, `M` preconnected): if `g` reverses an
orientation of `M` at one point, `M / G` is not orientable. -/
theorem isEmpty_orientation_quotient [PreconnectedSpace M]
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (g : G) (x : M)
    (hrev : o.comap hι (toDiffeomorph g).isLocalDiffeomorph hn x = -o x) :
    IsEmpty (VectorBundleOrientation E
      (TangentSpace I : orbitRel.Quotient G M → Type _) ι) :=
  VectorBundleOrientation.isEmpty_of_comp_eq hι hn isLocalDiffeomorph_quotientMk
    (toDiffeomorph g).isLocalDiffeomorph (funext fun y ↦ Quotient.sound (mem_orbit y g)) o x hrev

end MulAction

namespace AddAction

variable {G : Type*} [AddGroup G] [AddAction G M] [ContMDiffConstVAdd I n G M]
  [ProperlyDiscontinuousVAdd G M] [ContinuousConstVAdd G M] [IsCancelVAdd G M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold I 1 (orbitRel.Quotient G M)]

/-- **Orientations of an orbit space** of an additive action: `M / G` is orientable iff `M` has a
`G`-invariant orientation. -/
theorem nonempty_orientation_quotient_iff :
    Nonempty (VectorBundleOrientation E
        (TangentSpace I : orbitRel.Quotient G M → Type _) ι) ↔
      ∃ o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι,
        ∀ g : G, o.comap hι (toDiffeomorph g).isLocalDiffeomorph hn = o := by
  rw [VectorBundleOrientation.nonempty_iff_exists_comap_eq_of_deck hι hn
    isLocalDiffeomorph_quotientMk Quotient.mk_surjective (range toDiffeomorph)
    (fun _ ⟨g, hg⟩ ↦ hg ▸ funext fun y ↦ Quotient.sound (mem_orbit y g))
    (fun x y hxy ↦ (mem_orbit_iff.1 (Quotient.exact hxy)).elim fun g hg ↦
      ⟨toDiffeomorph g, ⟨g, rfl⟩, hg⟩)]
  simp only [forall_mem_range]

/-- **One reversing element** of an additive action, `M` preconnected: if `g` reverses an
orientation of `M` at one point, `M / G` is not orientable. -/
theorem isEmpty_orientation_quotient [PreconnectedSpace M]
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (g : G) (x : M)
    (hrev : o.comap hι (toDiffeomorph g).isLocalDiffeomorph hn x = -o x) :
    IsEmpty (VectorBundleOrientation E
      (TangentSpace I : orbitRel.Quotient G M → Type _) ι) :=
  VectorBundleOrientation.isEmpty_of_comp_eq hι hn isLocalDiffeomorph_quotientMk
    (toDiffeomorph g).isLocalDiffeomorph (funext fun y ↦ Quotient.sound (mem_orbit y g)) o x hrev

end AddAction

end Quotient
