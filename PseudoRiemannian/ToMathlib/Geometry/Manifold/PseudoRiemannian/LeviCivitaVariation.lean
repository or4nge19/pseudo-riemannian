/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Difference
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricDivergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HomSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The Koszul tensor of a field of bilinear forms and the difference of Levi-Civita connections

For a connection `∇` on `TM` and a field `h` of bilinear forms, raise the symmetrized derivative
with the metric:

`δΓ(X, Y) = ½ ♯((∇_X h)(Y, ·) + (∇_Y h)(X, ·) - (∇_· h)(X, Y))`,

`CovariantDerivative.leviCivitaVariation cov h`, in the slot order of
`CovariantDerivative.difference` (section first, direction second):
`cov.leviCivitaVariation h x Y X = δΓ(X, Y)`. It has two readings.

* Two metrics. If the metric of the bundle is `g'` with Levi-Civita connection `∇'`, and `∇`
  is any torsion-free connection (for instance the Levi-Civita connection of another metric `g`),
  then `∇' - ∇ = δΓ` for `h = g'`
  (`IsPseudoLeviCivitaConnection.difference_eq_leviCivitaVariation`):
  `g'(D(X, Y), Z) = ½ ((∇_X g')(Y, Z) + (∇_Y g')(X, Z) - (∇_Z g')(X, Y))`, the Koszul formula of
  `CovariantDerivative.apply_difference_eq_koszul` with `B = g'`. The curvatures and Ricci tensors
  of the two connections then differ by exact formulas
  (`IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_leviCivitaVariation`,
  `IsPseudoLeviCivitaConnection.ricci_eq_add_leviCivitaVariation`).
* First variation. If `∇` is the Levi-Civita connection of the metric `g`, then `δΓ` is the
  derivative at `s = 0` of the Levi-Civita connection of `g + s h` (Besse, 1.174(a);
  `CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_difference`).

The trace of `δΓ` is half the differential of the metric trace of `h`:
`tr (u ↦ δΓ(u, w)) = ½ d(tr_g h)(w)` for a metric connection and `h` symmetric near the point
(`IsPseudoMetricCompatible.trace_leviCivitaVariation`). Positivity is never used.

## Main definitions

* `CovariantDerivative.leviCivitaVariation`: the tensor `δΓ`.

## Main statements

* `CovariantDerivative.inner_leviCivitaVariation`: the defining Koszul pairing.
* `CovariantDerivative.homBundle_bilin_comm`, `leviCivitaVariation_comm`: symmetry for `h`
  symmetric near the point.
* `CovariantDerivative.homBundle_bilin_eq_zero_of_koszul`: the converse of the **Koszul formula**,
  a difference satisfying it makes a symmetric field of forms parallel.
* `CovariantDerivative.IsPseudoMetricCompatible.leviCivitaVariation_pseudoInnerSL`: the metric
  itself has `δΓ = 0` for a metric connection.
* `CovariantDerivative.IsPseudoMetricCompatible.trace_leviCivitaVariation`:
  `tr δΓ(·, w) = ½ d(tr_g h)(w)`.
* `CovariantDerivative.contMDiffOn_leviCivitaVariation`, `contMDiffAt_leviCivitaVariation`: a
  `C²` symmetric tensor has a `C¹` Koszul tensor, for a `C¹` connection and metric.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.difference_eq_leviCivitaVariation`: the
  difference of a Levi-Civita connection and a torsion-free connection.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.difference_eq_zero_of_eventuallyEq`,
  `IsPseudoLeviCivitaConnection.apply_eq_of_eventuallyEq`: locality, the Levi-Civita connections of
  two metrics agree where the metrics do.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_leviCivitaVariation`,
  `IsPseudoLeviCivitaConnection.ricci_eq_add_leviCivitaVariation`: the exact curvature and Ricci
  tensors of a second metric.

## References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), 1.174.
* Shlomo Sternberg, *Semi-Riemann Geometry and General Relativity*, lecture notes (2003).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Theorem 3.11 (the Koszul formula).

## Tags

Koszul formula, Levi-Civita connection, first variation, difference tensor
-/

public section

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public section

/-- The _Koszul tensor_ of a field of bilinear forms, raised with the metric:
`δΓ(X, Y) = ½ ♯((∇_X h)(Y, ·) + (∇_Y h)(X, ·) - (∇_· h)(X, Y))`, in the slot order of
`CovariantDerivative.difference`: `cov.leviCivitaVariation h x Y X = δΓ(X, Y)`. For a
Levi-Civita connection `cov` it is the first variation of the Levi-Civita connection in the
direction `h` (Besse, 1.174(a)); for `h` the metric of the bundle and `cov` torsion-free it is the
difference of the Levi-Civita connection from `cov`. -/
noncomputable def leviCivitaVariation
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let Dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h x
  let τ : TangentSpace I x → TangentSpace I x → TangentSpace I x →L[ℝ] ℝ := fun X Y ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ Dh Z X Y
        map_add' := fun a b ↦ by simp
        map_smul' := fun c a ↦ by simp }
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ PseudoInnerProductSpace.sharpL (TangentSpace I x)
            ((2 : ℝ)⁻¹ • (Dh X Y + Dh Y X - τ X Y))
          map_add' := fun a b ↦ by
            rw [← map_add, ← smul_add]
            congr 2
            ext Z
            simp [τ]
            ring
          map_smul' := fun c a ↦ by
            rw [RingHom.id_apply, ← map_smul, smul_comm]
            congr 2
            ext Z
            simp [τ]
            ring }
      map_add' := fun a b ↦ by
        ext X
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        rw [← map_add, ← smul_add]
        congr 2
        ext Z
        simp [τ]
        ring
      map_smul' := fun c a ↦ by
        ext X
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply]
        rw [← map_smul, smul_comm]
        congr 2
        ext Z
        simp [τ]
        ring }

end

variable {cov}

/-- The Koszul pairing defining `δΓ`:
`⟪δΓ(X, Y), Z⟫ = ((∇_X h)(Y, Z) + (∇_Y h)(X, Z) - (∇_Z h)(X, Y)) / 2`. -/
theorem inner_leviCivitaVariation (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (X Y Z : TangentSpace I x) :
    pseudoInner ℝ (cov.leviCivitaVariation h x Y X) Z =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x X Y Z +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Y X Z -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z X Y) / 2 := by
  simp only [leviCivitaVariation, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PseudoInnerProductSpace.pseudoInner_sharpL_left, smul_apply, add_apply,
      sub_apply,
    smul_eq_mul]
  ring

/-- `δΓ` is determined by its Koszul pairing, in every signature. -/
theorem leviCivitaVariation_apply_eq_iff
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    {X Y V : TangentSpace I x} :
    cov.leviCivitaVariation h x Y X = V ↔ ∀ Z, pseudoInner ℝ V Z =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x X Y Z +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Y X Z -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z X Y) / 2 := by
  constructor
  · rintro rfl Z
    exact inner_leviCivitaVariation h x X Y Z
  · intro hV
    refine (sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ)
      fun Z ↦ ?_))
    rw [pseudoInner_sub_left, inner_leviCivitaVariation, hV, sub_self]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
variable (cov) in
/-- The derivative of a field of symmetric bilinear forms is symmetric: if `h` is symmetric
near `x` then `(∇_Z h)(a, b) = (∇_Z h)(b, a)`, for every connection. -/
theorem homBundle_bilin_comm {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hh : MDiffAt (TB% h) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (Z a b : TangentSpace I x) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z a b =
      cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z b a := by
  have ha := mdifferentiableAt_extend I E a
  have hb := mdifferentiableAt_extend I E b
  have h₁ := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hh ha hb Z
  have h₂ := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hh hb ha Z
  simp only [extend_apply_self] at h₁ h₂
  have hfun : trivial I M ℝ (fun y ↦ h y (extend E a y) (extend E b y)) x =
      trivial I M ℝ (fun y ↦ h y (extend E b y) (extend E a y)) x := by
    simp only [trivial_apply, mvfderiv]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hsymm] with y hy
    exact hy _ _
  have hx := hsymm.self_of_nhds
  rw [h₁, h₂, hfun, hx a, hx (cov (extend E a) x Z) b]
  abel

/-- `δΓ` is symmetric when `h` is symmetric near the point. -/
theorem leviCivitaVariation_comm
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hh : MDiffAt (TB% h) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (X Y : TangentSpace I x) :
    cov.leviCivitaVariation h x Y X = cov.leviCivitaVariation h x X Y := by
  rw [leviCivitaVariation_apply_eq_iff]
  intro Z
  rw [inner_leviCivitaVariation, cov.homBundle_bilin_comm hh hsymm Z X Y]
  ring

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
variable [IsManifold I 2 M] (cov) in
/-- The converse of the Koszul formula for the difference
(`CovariantDerivative.apply_difference_eq_koszul`): if `B` is symmetric near `x` and the
difference `D = ∇' - ∇` satisfies `B(D(u, v), w) = ½((∇_u B)(v, w) + (∇_v B)(u, w) - (∇_w B)(u, v))`
at `x`, then `∇'` makes `B` parallel at `x`. Neither nondegeneracy of `B` nor a torsion condition
is used: the two Koszul terms of `(∇'_u B)(v, w)` add up to `(∇_u B)(v, w)`. -/
theorem homBundle_bilin_eq_zero_of_koszul
    (cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB : MDiffAt (TB% B) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, B y a b = B y b a)
    (hK : ∀ u v w, B x (cov'.difference cov x v u) w =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) B x u v w +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) B x v u w -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) B x w u v) / 2) :
    cov'.homBundle (cov'.homBundle (trivial I M ℝ)) B x = 0 := by
  ext u v w
  have h1 := hK u v w
  have h2 := hK u w v
  have h3 := cov.homBundle_bilin_comm hB hsymm u w v
  have h4 := hsymm.self_of_nhds v (cov'.difference cov x w u)
  rw [cov.homBundle_bilin_eq_sub_difference cov' hB]
  simp only [zero_apply]
  linarith

section Metric

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The metric has no Koszul tensor for a metric connection: `δΓ = 0` for `h = g`, since `g`
is parallel. -/
theorem IsPseudoMetricCompatible.leviCivitaVariation_pseudoInnerSL
    (hcov : cov.IsPseudoMetricCompatible) (x : M) :
    cov.leviCivitaVariation
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x = 0 := by
  ext Y X
  rw [zero_apply, zero_apply, leviCivitaVariation_apply_eq_iff]
  intro Z
  simp [hcov.homBundle_pseudoInnerSL x]

/-- The trace of `δΓ` is half the differential of the metric trace:
`tr (u ↦ δΓ(u, w)) = ½ d(tr_g h)(w)`, for a metric connection and `h` symmetric near the point,
in every signature. -/
theorem IsPseudoMetricCompatible.trace_leviCivitaVariation (hcov : cov.IsPseudoMetricCompatible)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hh : MDiffAt (TB% h) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.leviCivitaVariation h x w).toLinearMap =
      (2 : ℝ)⁻¹ * mvfderiv I (fun y ↦ PseudoInnerProductSpace.metricTrace (h y)) x w := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  set Dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h x with hDh
  let b := Module.finBasis ℝ (TangentSpace I x)
  let c : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x := fun i ↦
    PseudoInnerProductSpace.sharpL (TangentSpace I x) (LinearMap.toContinuousLinearMap (b.coord i))
  -- The trace in the basis `b` and its metric dual basis `c`.
  rw [PseudoInnerProductSpace.trace_eq_sum_inner b, hcov.mvfderiv_metricTrace hh w,
    PseudoInnerProductSpace.metricTrace_eq_sum b]
  simp only [ContinuousLinearMap.coe_coe]
  change ∑ i, pseudoInner ℝ (c i) (cov.leviCivitaVariation h x w (b i)) = 2⁻¹ *
    ∑ i, Dh w (b i) (c i)
  simp only [real_pseudoInner_comm _ (c _), inner_leviCivitaVariation, ← hDh]
  -- The first and third Koszul terms cancel in the trace: the metric trace of
  -- `(a, d) ↦ (∇_a h)(w, d)` equals that of its transpose, which is `(a, d) ↦ (∇_d h)(a, w)`
  -- by symmetry of `∇h`.
  have hswap : ∑ i, Dh (b i) w (c i) = ∑ i, Dh (c i) (b i) w := by
    let T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ Dh a w
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
    let T' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ LinearMap.toContinuousLinearMap
            { toFun := fun d ↦ Dh d a w
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
    have hT : PseudoInnerProductSpace.metricTrace T' = PseudoInnerProductSpace.metricTrace T :=
      PseudoInnerProductSpace.metricTrace_eq_of_apply_eq fun a d ↦ by
        simp only [T, T', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        exact cov.homBundle_bilin_comm hh hsymm d a w
    rw [PseudoInnerProductSpace.metricTrace_eq_sum b, PseudoInnerProductSpace.metricTrace_eq_sum b]
      at hT
    simpa only [T, T', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      using hT.symm
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  ring

end Metric

section Regularity

variable [T2Space M] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a covector field, seen as a section of `Hom(TM, ℝ)`. -/
local notation "Tη% " η => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (η y)

/-- A `C²` symmetric tensor has a `C¹` Koszul tensor on an open set, for a `C¹` connection and
metric on a `C³` manifold: on `C²` vector fields `δΓ(X, Y) = ½ ♯(α + β - γ)` with
`α = ∇_X(h(Y, ·)) - h(∇_X Y, ·)`, `β` the same with `X`, `Y` exchanged and
`γ = d(h(X, Y)) - h(Y, ∇_· X) - h(X, ∇_· Y)`, each a `C¹` covector field. -/
theorem contMDiffOn_leviCivitaVariation
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U : Set M} (hU : IsOpen U)
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) U)
    (hsymm : ∀ y ∈ U, ∀ a b, h y a b = h y b a) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
        (cov.leviCivitaVariation h y)) U := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  have hcovOn {t : Set M} (ht : IsOpen t) : ContMDiffCovariantDerivativeOn E 1 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  refine contMDiffOn_hom_hom_section_of_apply (m := 2) hU fun s' hs' ho a ha b hb ↦ ?_
  have hcov' : ContMDiffCovariantDerivativeOn E 1 cov s' := hcovOn ho
  have hcovh' : ContMDiffCovariantDerivativeOn (E →L[ℝ] ℝ) 1
      (cov.homBundle (trivial I M ℝ)).toFun s' :=
    cov.contMDiffCovariantDerivativeOn_homBundle (trivial I M ℝ) ho (by norm_num) hcov'
      (contMDiffCovariantDerivativeOn_trivial_of_isOpen ho)
  have hh' := hh.mono hs'
  have ha1 : CMDiff[s'] 1 (T% a) := ha.of_le (by norm_num)
  have hb1 : CMDiff[s'] 1 (T% b) := hb.of_le (by norm_num)
  have hh1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h) s' :=
    hh'.of_le (by norm_num)
  -- The three covector fields of the Koszul formula.
  have hα (a b : Π y : M, TangentSpace I y) (ha : CMDiff[s'] 2 (T% a))
      (hb : CMDiff[s'] 2 (T% b)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (Tη% fun y ↦
        cov.homBundle (trivial I M ℝ) (fun z ↦ h z (a z)) y (b y) -
          h y (cov a y (b y))) s' := by
    have hha : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (1 + 1) (Tη% fun z ↦ h z (a z)) s' := by
      rw [one_add_one_eq_two]; exact hh'.clm_bundle_apply ha
    have ha2 : CMDiff[s'] (1 + 1) (T% a) := by rw [one_add_one_eq_two]; exact ha
    exact ContMDiffOn.sub_section ((hcovh'.contMDiff hha).clm_bundle_apply (hb.of_le
      (by norm_num))) (hh1.clm_bundle_apply ((hcov'.contMDiff ha2).clm_bundle_apply
        (hb.of_le (by norm_num))))
  have hγ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (Tη% fun y ↦
      trivial I M ℝ (fun z ↦ h z (b z) (a z)) y -
        (h y (a y)).comp (cov b y) - (h y (b y)).comp (cov a y)) s' := by
    have hf : ContMDiffOn I 𝓘(ℝ) 2 (fun z ↦ h z (b z) (a z)) s' := by
      intro y hy
      have := ((hh'.clm_bundle_apply₂ hb ha) y hy)
      exact (contMDiffWithinAt_section_iff).mp this |>.congr_of_mem (fun _ _ ↦ rfl) hy
    have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
        (Tη% fun y ↦ trivial I M ℝ (fun z ↦ h z (b z) (a z)) y) s' := fun y hy ↦
      (contMDiffAt_trivial (n := 1) ((hf y hy).contMDiffAt (ho.mem_nhds hy))).contMDiffWithinAt
    have hcomp (c d : Π y : M, TangentSpace I y) (hc : CMDiff[s'] 2 (T% c))
        (hd : CMDiff[s'] 2 (T% d)) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
          (Tη% fun y ↦ (h y (c y)).comp (cov d y)) s' :=
      contMDiffOn_hom_section_of_apply (m := 2) ho fun s'' hs'' ho'' Z hZ ↦ by
        have hd1 : CMDiff[s''] (1 + 1) (T% d) := by
          rw [one_add_one_eq_two]; exact hd.mono hs''
        exact (hh1.mono hs'').clm_bundle_apply₂ ((hc.mono hs'').of_le (by norm_num))
          (((hcovOn ho'').contMDiff hd1).clm_bundle_apply (hZ.of_le (by norm_num)))
    exact (h1.sub_section (hcomp a b ha hb)).sub_section (hcomp b a hb ha)
  -- The Koszul formula on `C²` fields.
  have hδ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1 (T% fun y ↦ PseudoInnerProductSpace.sharpL
      (TangentSpace I y) ((2 : ℝ)⁻¹ • ((cov.homBundle (trivial I M ℝ) (fun z ↦ h z (a z)) y (b y) -
          h y (cov a y (b y))) + (cov.homBundle (trivial I M ℝ) (fun z ↦ h z (b z)) y (a y) -
          h y (cov b y (a y))) - (trivial I M ℝ (fun z ↦ h z (b z) (a z)) y -
          (h y (a y)).comp (cov b y) - (h y (b y)).comp (cov a y))))) s' :=
    ((((hα a b ha hb).add_section (hα b a hb ha)).sub_section hγ).const_smul_section).sharpL_bundle
  refine hδ.congr fun y hy ↦ ?_
  have hyU := hs' hy
  have hy' := ho.mem_nhds hy
  have hhy : MDiffAt (TB% h) y := ((hh y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt
    (by norm_num)
  have hay : MDiffAt (T% a) y := ((ha y hy).contMDiffAt hy').mdifferentiableAt (by norm_num)
  have hby : MDiffAt (T% b) y := ((hb y hy).contMDiffAt hy').mdifferentiableAt (by norm_num)
  have e1 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hhy hay (b y)
  have e2 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hhy hby (a y)
  have e3 (Z : TangentSpace I y) := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hhy hby hay Z
  simp only [leviCivitaVariation, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  congr 2
  rw [e1, e2]
  congr 1
  ext Z
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, e3 Z,
    sub_apply, ContinuousLinearMap.comp_apply, trivial_apply, hsymm y hyU (cov b y Z) (a y)]

/-- A tensor that is `C²` and symmetric near a point has a `C¹` Koszul tensor there: the
germ form of `contMDiffOn_leviCivitaVariation`. -/
theorem contMDiffAt_leviCivitaVariation
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
        (cov.leviCivitaVariation h y)) x := by
  obtain ⟨U, hUp, hU, hxU⟩ := eventually_nhds_iff.mp (hh.and hsymm)
  exact (cov.contMDiffOn_leviCivitaVariation hU (fun y hy ↦ (hUp y hy).1.contMDiffWithinAt)
    fun y hy ↦ (hUp y hy).2).contMDiffAt (hU.mem_nhds hxU)

end Regularity

section TwoMetrics

variable [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The difference of the Levi-Civita connection from a torsion-free connection: if `∇'` is a
Levi-Civita connection of the metric `g'` of the bundle and `∇` is torsion-free at `x`, then
`∇' - ∇ = δΓ` with `δΓ(X, Y) = ½ g'^{-1}((∇_X g')(Y, ·) + (∇_Y g')(X, ·) - (∇_· g')(X, Y))`, the
derivatives of `g'` taken with `∇`. For two metrics `g`, `g'`, take `∇` the Levi-Civita connection
of `g`. -/
theorem IsPseudoLeviCivitaConnection.difference_eq_leviCivitaVariation
    (hcov' : cov'.IsPseudoLeviCivitaConnection) {x : M} (hT : cov.torsion x = 0) :
    cov'.difference cov x = cov.leviCivitaVariation
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x := by
  ext v u
  symm
  rw [leviCivitaVariation_apply_eq_iff]
  intro w
  have h := cov.apply_difference_eq_koszul cov' (mdifferentiableAt_pseudoInnerSL x)
    (fun a b ↦ by
      rw [PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply,
        real_pseudoInner_comm b a])
    (hcov'.isPseudoMetricCompatible.homBundle_pseudoInnerSL x)
    (by rw [hcov'.torsion, hT]; rfl) u v w
  rw [PseudoInnerProductSpace.pseudoInnerSL_apply] at h
  exact h

/-- Locality of the Levi-Civita connection: if `∇'` is a Levi-Civita connection of the metric
`g'` of the bundle, and `∇` is torsion-free at `x` and parallelizes at `x` a field of forms `B` that
agrees with `g'` near `x`, then `∇' = ∇` at `x`. The Koszul tensor of `g'` for `∇`
(`IsPseudoLeviCivitaConnection.difference_eq_leviCivitaVariation`) is built from `∇g' = ∇B = 0` at
`x`. For `∇` a Levi-Civita connection of a metric `g` equal to `g'` near `x`, take `B = g`: the
Levi-Civita connections of two metrics agree where the metrics do. -/
theorem IsPseudoLeviCivitaConnection.difference_eq_zero_of_eventuallyEq
    (hcov' : cov'.IsPseudoLeviCivitaConnection) {x : M} (hT : cov.torsion x = 0)
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ∀ᶠ y in 𝓝 x, B y = PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (hpar : cov.homBundle (cov.homBundle (trivial I M ℝ)) B x = 0) :
    cov'.difference cov x = 0 := by
  have hg := mdifferentiableAt_pseudoInnerSL (I := I) x
  have hBd : MDiffAt (TB% B) x := hg.congr_of_eventuallyEq (hB.mono fun y hy ↦ by simp only [hy])
  have hD : cov.homBundle (cov.homBundle (trivial I M ℝ))
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x = 0 := by
    rw [← hpar]
    exact (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq hg hBd univ_mem (hB.mono fun y hy ↦ hy.symm)
  rw [hcov'.difference_eq_leviCivitaVariation hT]
  ext v u
  refine PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  rw [inner_leviCivitaVariation, hD]
  simp

/-- Locality of the Levi-Civita connection, on differentiable fields: under the hypotheses of
`IsPseudoLeviCivitaConnection.difference_eq_zero_of_eventuallyEq`, `∇'σ = ∇σ` at `x`. -/
theorem IsPseudoLeviCivitaConnection.apply_eq_of_eventuallyEq
    (hcov' : cov'.IsPseudoLeviCivitaConnection) {x : M} (hT : cov.torsion x = 0)
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ∀ᶠ y in 𝓝 x, B y = PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (hpar : cov.homBundle (cov.homBundle (trivial I M ℝ)) B x = 0)
    {σ : Π x : M, TangentSpace I x} (hσ : MDiffAt (T% σ) x) :
    cov' σ x = cov σ x := by
  have h := cov'.difference_apply cov hσ
  rw [hcov'.difference_eq_zero_of_eventuallyEq hT hB hpar] at h
  exact (sub_eq_zero.mp (by simpa using h.symm))

variable [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- The curvature of a second metric: if `∇'` is the Levi-Civita connection of the metric `g'`
of the bundle and `∇` is a torsion-free `C¹` connection (the Levi-Civita connection of another
metric), then with `δΓ` the Koszul tensor of `g'` for `∇`,
`R'(u, v)w = R(u, v)w + (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w) + δΓ(u, δΓ(v, w)) - δΓ(v, δΓ(u, w))`. -/
theorem IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_leviCivitaVariation
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hT : cov.torsion = 0) (x : M)
    (u v w : TangentSpace I x) :
    letI δΓ := cov.leviCivitaVariation
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    cov'.curvatureTensor x u v w = cov.curvatureTensor x u v w +
      (cov.homBundle (cov.homBundle cov) δΓ x u w v -
        cov.homBundle (cov.homBundle cov) δΓ x v w u) +
      (δΓ x (δΓ x w v) u - δΓ x (δΓ x w u) v) := by
  have hD : cov'.difference cov = cov.leviCivitaVariation
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) :=
    funext fun y ↦ hcov'.difference_eq_leviCivitaVariation (congrFun hT y)
  rw [cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero cov' hT x u v w, hD]

/-- The Ricci tensor of a second metric: with `δΓ` as in
`IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_leviCivitaVariation`,
`Ric'(v, w) = Ric(v, w) + tr (u ↦ (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w))
  + tr (u ↦ δΓ(u, δΓ(v, w)) - δΓ(v, δΓ(u, w)))`. -/
theorem IsPseudoLeviCivitaConnection.ricci_eq_add_leviCivitaVariation
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hT : cov.torsion = 0) (x : M)
    (v w : TangentSpace I x) :
    letI δΓ := cov.leviCivitaVariation
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    cov'.ricci x v w = cov.ricci x v w +
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ cov.homBundle (cov.homBundle cov) δΓ x u w v -
              cov.homBundle (cov.homBundle cov) δΓ x v w u
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) +
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ δΓ x (δΓ x w v) u - δΓ x (δΓ x w u) v
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) := by
  have hD : cov'.difference cov = cov.leviCivitaVariation
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) :=
    funext fun y ↦ hcov'.difference_eq_leviCivitaVariation (congrFun hT y)
  have h := cov.ricci_eq_add_difference cov' hT x v w
  simp only [hD] at h
  exact h

end TwoMetrics

end CovariantDerivative
