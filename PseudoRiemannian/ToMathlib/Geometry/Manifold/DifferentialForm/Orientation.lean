/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeForm
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Orientation

/-!
# Orientations of a manifold as continuous sections

An orientation of a manifold `M` modelled on `E` is an orientation of its tangent bundle,
`VectorBundleOrientation E (TangentSpace I) (Fin n)` (Bourbaki, *Variétés* 10.2.4): a continuous
section of the orientation double cover, with no chart data. This file identifies it with the
pointwise orientations whose frame sign is continuous in the charts (`Manifold.IsOrientationOn` on
`univ`), and shows that a paracompact Hausdorff manifold with corners is orientable exactly when it
carries a nowhere-vanishing continuous top form.

## Main definitions

* `Manifold.IsOrientationOn.toVectorBundleOrientation`: a pointwise orientation continuous in the
  charts, as an orientation of the tangent bundle.

## Main statements

* `VectorBundleOrientation.exists_iff_isOrientationOn`: a pointwise orientation is an orientation
  of the tangent bundle exactly when it is `Manifold.IsOrientationOn I o univ`.
* `Manifold.IsOrientationOn.exists_differentialForm_zero`: on a paracompact Hausdorff manifold,
  an orientation on an open `U` is, on a closed `s ⊆ U`, the sign of a continuous top form.
* `VectorBundleOrientation.nonempty_iff_exists_ne_zero`: orientability is the existence of a
  nowhere-vanishing continuous top form (Bourbaki, *Variétés* 10.2.4; O'Neill, Exercise 7.8).

## Bridge to Mathlib's manifold orientations (mathlib4#35376, open)

The pull request defines `Manifold.Orientation I M ι` as chart-sign data (`OrientationLift`)
modulo simultaneous reversal, and the classes `Manifold.Orientable I M ι` and
`Manifold.OrientedManifold I M ι`, under `[IsManifold I 1 M] [FiniteDimensional ℝ E]` and
`[Fact (Fintype.card ι = finrank ℝ E)]`. Its point orientation `Manifold.Orientation.orientationAt
o z : Orientation ℝ E ι` is the orientation of `TangentSpace I z = E` in the preferred chart at
`z`, which is the value at `z` of an orientation of the tangent bundle, since the preferred
trivialization at `z` reads the fibre over `z` by the identity. When it lands, the bridge is the
equivalence

```
noncomputable def VectorBundleOrientation.manifoldOrientationEquiv :
    VectorBundleOrientation E (TangentSpace I : M → Type _) ι ≃ Manifold.Orientation I M ι

theorem VectorBundleOrientation.orientationAt_manifoldOrientationEquiv
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (z : M) :
    (VectorBundleOrientation.manifoldOrientationEquiv o).orientationAt z = o z

theorem VectorBundleOrientation.orientable_iff :
    Manifold.Orientable I M ι ↔
      Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) ι)
```

The forward map picks a model orientation `ω` and sets `chartSign x z` to `1` when `o z`, read in
the preferred trivialization at `x`, is `ω`, to `-1` otherwise, and to `1` off the chart domain;
`compatible` is `Bundle.Trivialization.mapOrientation_eq_map_coordChangeL`, continuity on the
chart domain is `VectorBundleOrientation.eventually_mapOrientation_eq`, and another `ω` changes the
lift by the diagonal action, so the class does not depend on it. The inverse is
`fun o ↦ ⟨o.orientationAt, _⟩`, its local constancy being `continuousOn_chartSign`.
`orientable_iff` is `⟨fun h ↦ h.1.map _, fun h ↦ ⟨h.map _⟩⟩` through the equivalence. Mathlib's
Möbius band (#40652) then transfers as `IsEmpty (VectorBundleOrientation … MoebiusBand …)`.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.3 and
  10.2.4.
* B. O'Neill, *Semi-Riemannian Geometry*, Exercise 7.8.
-/

@[expose] public section

open Bundle Filter Function Module Set Topology
open scoped Manifold ContDiff

section Linear

variable {V V' ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The frame sign against a transported orientation is the frame sign of the frame carried
back. -/
theorem Orientation.frameSign_map (f : V ≃ₗ[ℝ] V') (o : Orientation ℝ V ι) (v : ι → V') :
    (Orientation.map ι f o).frameSign v = o.frameSign (⇑f.symm ∘ v) := by
  conv_lhs => rw [← Module.Ray.someVector_ray o]
  rw [Orientation.map_apply, Orientation.frameSign_rayOfNeZero, Orientation.frameSign]
  rfl

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The tangent bundle trivialization at `x₀`, read at `x` in the chart, is the transition from
the chart at `x` to the chart at `x₀`. -/
theorem TangentBundle.coe_continuousLinearEquivAt_trivializationAt {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx) =
      ⇑(tangentCoordChange I x x₀ x) := by
  rw [Trivialization.coe_continuousLinearEquivAt_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (M := M) hx]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The inverse of the tangent bundle trivialization at `x₀`, read at `x` in the chart, is the
transition from the chart at `x₀` to the chart at `x`. -/
theorem TangentBundle.coe_continuousLinearEquivAt_trivializationAt_symm {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx).symm =
      ⇑(tangentCoordChange I x₀ x x) := by
  rw [Trivialization.symm_continuousLinearEquivAt_eq,
    TangentBundle.symmL_trivializationAt_eq_core (I := I) (M := M) hx]
  rfl

omit [FiniteDimensional ℝ E] in
/-- `TangentBundle.coe_continuousLinearEquivAt_trivializationAt` for the linear equivalence. -/
theorem TangentBundle.coe_linearEquivAt_trivializationAt {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).linearEquivAt ℝ x hx) =
      ⇑(tangentCoordChange I x x₀ x) :=
  TangentBundle.coe_continuousLinearEquivAt_trivializationAt I hx

omit [FiniteDimensional ℝ E] in
/-- `TangentBundle.coe_continuousLinearEquivAt_trivializationAt_symm` for the linear
equivalence. -/
theorem TangentBundle.coe_linearEquivAt_trivializationAt_symm {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).linearEquivAt ℝ x hx).symm =
      ⇑(tangentCoordChange I x₀ x x) :=
  TangentBundle.coe_continuousLinearEquivAt_trivializationAt_symm I hx

variable [Fact (finrank ℝ E = n)]

/-- The pointwise orientation of an orientation of the tangent bundle is an orientation of `M`
in the sense of `Manifold.IsOrientationOn`. -/
theorem VectorBundleOrientation.isOrientationOn_univ
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) :
    Manifold.IsOrientationOn I (fun x ↦ (o x : _root_.Orientation ℝ E (Fin n))) univ := by
  intro x₀ y hy
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  set T := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hread : ∀ z (hz : z ∈ T.baseSet),
      (o z : _root_.Orientation ℝ E (Fin n)).frameSign (⇑(tangentCoordChange I x₀ z z) ∘ ⇑e) =
        (T.mapOrientation (Fin n) hz (o z)).frameSign e :=
    fun z hz ↦ (congrArg (o z : _root_.Orientation ℝ E (Fin n)).frameSign (congrArg (· ∘ ⇑e)
      (TangentBundle.coe_linearEquivAt_trivializationAt_symm I hz).symm)).trans
        (Orientation.frameSign_map (T.linearEquivAt ℝ z hz) (o z) e).symm
  refine (continuousWithinAt_const (b := (T.mapOrientation (Fin n) hy.1 (o y)).frameSign
    e)).congr_of_eventuallyEq ?_ (hread y hy.1)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (o.eventually_mapOrientation_eq ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
      T hy.1), self_mem_nhdsWithin] with z hz hzs
  exact (hread z hzs.1).trans (congrArg (Orientation.frameSign · ⇑e) (hz hzs.1))

/-- A pointwise orientation `o` whose frame sign is continuous in the charts
(`Manifold.IsOrientationOn I o univ`) is an orientation of the tangent bundle. -/
def Manifold.IsOrientationOn.toVectorBundleOrientation
    {o : M → _root_.Orientation ℝ E (Fin n)} (ho : Manifold.IsOrientationOn I o univ) :
    VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n) where
  toFun := o
  eventually_mapOrientation_eq' b₀ := by
    have hcard : Fintype.card (Fin n) = finrank ℝ E :=
      (Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm
    have hmap : ∀ x (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) b₀).baseSet),
        (trivializationAt E (TangentSpace I : M → Type _) b₀).mapOrientation (Fin n) hx (o x) =
          if 0 < (tangentCoordChange I x b₀ x).det then o x else -o x := fun x hx ↦
      (Orientation.map_eq_ite (M := E) (o x) ((trivializationAt E (TangentSpace I : M → Type _)
        b₀).linearEquivAt ℝ x hx : E ≃ₗ[ℝ] E) hcard).trans
          (if_congr (iff_of_eq (congrArg (0 < ·) (congrArg LinearMap.det (LinearMap.ext fun v ↦
            congrFun (TangentBundle.coe_linearEquivAt_trivializationAt I hx) v))))
            rfl rfl)
    have hid : (tangentCoordChange I b₀ b₀ b₀).det = 1 := by
      rw [ContinuousLinearMap.ext (g := ContinuousLinearMap.id ℝ E) fun v ↦
        tangentCoordChange_self (mem_extChartAt_source b₀)]
      exact LinearMap.det_id
    filter_upwards [ho.eventually_eq I isOpen_univ (mem_univ b₀),
      chart_source_mem_nhds H b₀] with x hx hxs hxb
    refine (hmap x hxb).trans (Eq.trans ?_
      (hmap b₀ (FiberBundle.mem_baseSet_trivializationAt' b₀)).symm)
    have hmem : x ∈ (extChartAt I b₀).source ∩ (extChartAt I x).source :=
      ⟨by rw [extChartAt_source]; exact hxs, mem_extChartAt_source x⟩
    have hsgn := Manifold.sign_det_tangentCoordChange_comm I hmem
    have hsame : 0 < (tangentCoordChange I x b₀ x).det ↔ 0 < (tangentCoordChange I b₀ x x).det :=
      by rcases (Manifold.det_tangentCoordChange_ne_zero I hmem).lt_or_gt with hd | hd
         · rw [sign_neg hd] at hsgn
           exact iff_of_false (not_lt.2 (sign_eq_neg_one_iff.1 hsgn.symm).le) (not_lt.2 hd.le)
         · rw [sign_pos hd] at hsgn
           exact iff_of_true (sign_eq_one_iff.1 hsgn.symm) hd
    rw [hid, ite_eq_left one_pos, ← hx]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hsame.1 h₁) h₂
    · exact absurd (hsame.2 h₂) h₁
    · exact neg_neg (o b₀)

@[simp]
theorem Manifold.IsOrientationOn.toVectorBundleOrientation_apply
    {o : M → _root_.Orientation ℝ E (Fin n)} (ho : Manifold.IsOrientationOn I o univ) (x : M) :
    ho.toVectorBundleOrientation I x = o x :=
  rfl

/-- **Orientations of `M` are continuous sections** (Bourbaki, *Variétés* 10.2.3–10.2.4): a
pointwise orientation is an orientation of the tangent bundle exactly when its frame sign is
continuous in the charts. -/
theorem VectorBundleOrientation.exists_iff_isOrientationOn
    (o : M → _root_.Orientation ℝ E (Fin n)) :
    (∃ o' : VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n), ∀ x, o' x = o x) ↔
      Manifold.IsOrientationOn I o univ := by
  refine ⟨fun ⟨o', ho'⟩ ↦ ?_, fun ho ↦ ⟨ho.toVectorBundleOrientation I, fun _ ↦ rfl⟩⟩
  have h := o'.isOrientationOn_univ I
  simp only [ho'] at h
  exact h

omit [Fact (finrank ℝ E = n)] in
/-- **An orientation is the sign of a continuous top form** (Bourbaki, *Variétés* 10.2.4): on a
paracompact Hausdorff manifold with corners, an orientation `o` on an open `U` signs frames, on
any closed `s ⊆ U`, as one continuous top form `μ` on `M` does. The smooth version
`Manifold.IsOrientationOn.exists_differentialForm` gives a smooth form on a `σ`-compact smooth
manifold; this one asks paracompactness and `C¹` only, and gives a continuous form. -/
theorem Manifold.IsOrientationOn.exists_differentialForm_zero [T2Space M] [ParacompactSpace M]
    [Fact (finrank ℝ E = n)] {o : M → _root_.Orientation ℝ E (Fin n)} {U s : Set M}
    (ho : Manifold.IsOrientationOn I o U) (hU : IsOpen U) (hs : IsClosed s) (hsU : s ⊆ U) :
    ∃ μ : DifferentialForm (M := M) I ℝ n 0, ∀ x ∈ s, ∀ v,
      (o x).frameSign v = (SignType.sign (μ x v : ℝ) : ℝ) := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hV : ∀ x ∈ U, x ∈ interior {y | y ∈ (chartAt H x).source ∧ ∀ v,
      (o y).frameSign v = (o x).frameSign (⇑(tangentCoordChange I y x y) ∘ v)} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (((ho.eventually_eq I hU hx).and
      (chart_source_mem_nhds H x)).mono fun y ⟨hy, hyx⟩ ↦ ⟨hyx, fun v ↦ by
        rw [← hy, Orientation.ite_frameSign_eq_frameSign_comp (o x)
          (Manifold.det_tangentCoordChange_ne_zero I ⟨by rw [extChartAt_source]; exact hyx,
            mem_extChartAt_source y⟩) v, Orientation.frameSign_comp, Orientation.frameSign_comp,
          Manifold.sign_det_tangentCoordChange_comm I ⟨by rw [extChartAt_source]; exact hyx,
            mem_extChartAt_source y⟩]⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hs (fun x ↦ interior
    {y | y ∈ (chartAt H x).source ∧ ∀ v, (o y).frameSign v =
      (o x).frameSign (⇑(tangentCoordChange I y x y) ∘ v)})
    (fun _ ↦ isOpen_interior) fun x hx ↦ mem_iUnion.2 ⟨x, hV x (hsU hx)⟩
  refine ⟨⟨fun y ↦ ∑ᶠ i, ρ i y • (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ) (fun x : M ↦
      TangentSpace I x [⋀^Fin n]→L[ℝ] (Trivial M ℝ x)) i).symm y
        (Module.Ray.someVector (o i) e • e.detCLM), ?_⟩, fun x hx v ↦ ?_⟩
  · exact ContMDiff.finsum_section_of_locallyFinite
      (ρ.locallyFinite.subset fun i y hy ↦ mem_support.2 fun h0 ↦ hy (by simp [h0]))
      fun i ↦ ContMDiffOn.smul_section_of_tsupport
        (contMDiff_zero_iff.2 (ρ i).continuous).contMDiffOn
        (trivializationAt _ _ i).open_baseSet
        ((hρ i).trans (interior_subset.trans fun y hy ↦ by simpa using hy.1))
        (((trivializationAt _ _ i).contMDiffOn_section_iff (trivializationAt _ _ i).open_baseSet
          subset_rfl).mpr (contMDiffOn_const.congr fun y hy ↦ by
            rw [(trivializationAt _ _ i).apply_mk_symm hy]))
  · refine ((o x).convex_setOf_frameSign_eq.finsum_mem (ρ.nonneg · x) (ρ.sum_eq_one hx)
      fun i hi w ↦ ?_) v
    obtain ⟨hxc, hP⟩ := interior_subset ((hρ i) (subset_tsupport _ hi))
    rw [hP w, Orientation.frameSign]
    exact congrArg (fun a : ℝ ↦ (SignType.sign a : ℝ))
      ((congrArg (fun a : E [⋀^Fin n]→ₗ[ℝ] ℝ ↦ a (⇑(tangentCoordChange I x i x) ∘ w))
        (AlternatingMap.eq_smul_basis_det e (Module.Ray.someVector (o i)))).trans
          (DifferentialForm.trivializationAt_symm_apply I hxc
            (Module.Ray.someVector (o i) e • e.detCLM) w).symm)

omit [Fact (finrank ℝ E = n)] in
/-- **Orientable iff a nowhere-vanishing continuous top form exists** (Bourbaki, *Variétés*
10.2.4; O'Neill, Exercise 7.8, (i) ⇔ (iii), with a continuous form), on a paracompact Hausdorff
`C¹` manifold with corners. It is incomparable with `Manifold.exists_isOrientationOn_univ_iff`,
which gives a smooth form on a `σ`-compact smooth manifold. -/
theorem VectorBundleOrientation.nonempty_iff_exists_ne_zero [T2Space M] [ParacompactSpace M]
    (hn : finrank ℝ E = n) :
    Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) ↔
      ∃ σ : DifferentialForm (M := M) I ℝ n 0, ∀ x, σ x ≠ 0 := by
  have : Fact (finrank ℝ E = n) := ⟨hn⟩
  constructor
  · rintro ⟨o⟩
    obtain ⟨μ, hμ⟩ := (o.isOrientationOn_univ I).exists_differentialForm_zero I isOpen_univ
      isClosed_univ subset_rfl
    refine ⟨μ, fun x h0 ↦ (o x).frameSign_ne_zero (finBasisOfFinrankEq ℝ E hn)
      ((hμ x (mem_univ x) _).trans ?_)⟩
    rw [h0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, sign_zero, SignType.coe_zero]
  · rintro ⟨μ, hμ⟩
    exact ⟨(Manifold.isOrientationOn_of_frameSign_eq_sign I μ.contMDiff.contMDiffOn
      (o := fun x ↦ rayOfNeZero ℝ (μ x).toAlternatingMap fun h ↦ hμ x
        (ContinuousAlternatingMap.ext fun v ↦ congrArg (· v) h))
      fun x _ v ↦ Orientation.frameSign_rayOfNeZero _ _ v).toVectorBundleOrientation I⟩
