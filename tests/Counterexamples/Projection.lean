/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.LimitCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimelikeField

/-!
# The hypotheses of the projection theory are forced

Each falsifier gives a datum meeting every hypothesis of a theorem of
`PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection` but one, on which the
conclusion fails; where the remaining hypothesis is a property of the datum, the theorem is applied
and the property refuted.

The plane carries the constant cones of Minkowski's (`CausalEngineTest.minkowski`) and the open
ones (`Counterexample.LimitCurve.openMinkowski`); for every constant cone inside Minkowski's the
null coordinates `t ± x` do not decrease along causal curves, so a timelike curve without endpoints
reaches every time and the slices `t = c` are Cauchy hypersurfaces (`isCauchyHypersurface_slice`).
The field `∂ₜ` is smooth, tangent to the boundary and timelike, and the slice `t = 0` is not compact.

* **Timelikeness** (`zero_field`): the zero field's constant curves miss the slice.
* **The Cauchy property** (`empty_not_projection`): nothing projects onto `∅`. On the time line
  (`ℝ` with the cone `t' > 0`) the future set `[0, ∞)` has frontier `{0}` and the origin is
  compact with `E⁺(0) = {0}`, while `(0, 1)` is not compact (`timeLine_compact_frontier`,
  `timeLine_trapped`).
* **Future sets** (`projection_not_isOpen_image_frontier`, `compact_frontier_point`): the projection
  of the frontier of the origin is a point of the slice, not open in it, and the origin has compact
  frontier.
* **Nonempty, compact frontier** (`compact_frontier_empty`, `compact_frontier_halfPlane`).
* **Penrose's step**: the empty set (`trapped_empty`), the whole plane, whose future horismos is
  empty (`trapped_univ`), the origin, whose null cone `E⁺(0)` is not compact (`trapped_origin`),
  and the origin for the open cones, where `E⁺(0) = {0}` but `J⁺(0)` misses the null boundary of
  `I⁺(0)` (`trapped_openMinkowski`).
* **Nonvanishing** (`zero_field_not_isFutureInextendibleOn`): the zero field has constant maximal
  integral curves, with endpoints.
* **Nonempty timelike cones** (`bot_not_exists_timelike_field`).

Tangency to the boundary, the `C¹` regularity of the field, the Hausdorff and completeness
hypotheses of the flow, connectedness in the compactness theorems, and the σ-compactness,
Hausdorff and finite-dimensionality hypotheses of the field selection have no compiled
countermodel here.
-/

@[expose] public section

noncomputable section

open Set Filter Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold Topology ContDiff

namespace Counterexample.Projection

/-! ### Constant fields on a normed space -/

/-- A constant vector field on a normed space is smooth. -/
theorem contMDiff_const_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : F)
    {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent n
      fun x : F ↦ (⟨x, (w : TangentSpace 𝓘(ℝ, F) x)⟩ : TangentBundle 𝓘(ℝ, F) F) := fun x₀ ↦
  (Bundle.contMDiffAt_section_iff (E := (TangentSpace 𝓘(ℝ, F) : F → Type _))
    (s := fun x : F ↦ (w : TangentSpace 𝓘(ℝ, F) x)) x₀).2
    (by simpa using contMDiffAt_const (c := w))

/-! ### Time slices in the plane are Cauchy hypersurfaces -/

variable {K : ConvexCone ℝ (ℝ × ℝ)} (hK : K.Blunt)
  (hKm : ∀ v ∈ K, |v.2| ≤ v.1 ∧ 0 < v.1)
include hKm

/-- Along a causal curve inside Minkowski's cones the null coordinates `t + x` and `t - x` do not
decrease. -/
theorem null_le {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsCausalCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    (γ a).1 + (γ a).2 ≤ (γ b).1 + (γ b).2 ∧ (γ a).1 - (γ a).2 ≤ (γ b).1 - (γ b).2 := by
  have h := LimitCurve.norm_sub_le_of_isCausalCurveOn hK (fun v hv ↦ (hKm v hv).1) hab
    (hγ.mono (hγ.ordConnected.out ha hb) ordConnected_Icc)
  have h' := (norm_snd_le (γ b - γ a)).trans h
  rw [Prod.snd_sub, Real.norm_eq_abs, abs_le] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- Time strictly increases along a timelike curve. -/
theorem fst_lt {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsTimelikeCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : (γ a).1 < (γ b).1 :=
  LimitCurve.lt_of_isCausalCurveOn hK (l := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun v hv ↦ (hKm v hv).2) hab ((hγ.mono ((IsPiecewiseConeCurveOn.ordConnected hγ).out ha hb)
      ordConnected_Icc).isCausalCurveOn)

/-- A future inextendible timelike curve reaches every time: otherwise its null coordinates
increase to finite limits and it has a future endpoint. -/
theorem exists_lt_fst {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsTimelikeCurveOn γ s)
    (hi : IsFutureInextendibleOn γ s) (c : ℝ) : ∃ t ∈ s, c < (γ t).1 := by
  by_contra hc
  push Not at hc
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have hn := fun (u v : s) (h : u ≤ v) ↦ null_le hK hKm hγ.isCausalCurveOn u.2 v.2 h
  have hUm : Monotone fun u : s ↦ (γ u).1 + (γ u).2 := fun u v h ↦ (hn u v h).1
  have hWm : Monotone fun u : s ↦ (γ u).1 - (γ u).2 := fun u v h ↦ (hn u v h).2
  have hU := tendsto_atTop_ciSup hUm ⟨max ((γ t₀).1 + (γ t₀).2) (2 * c - ((γ t₀).1 - (γ t₀).2)),
    by
      rintro _ ⟨u, rfl⟩
      rcases le_total u ⟨t₀, ht₀⟩ with h | h
      · exact le_max_of_le_left (hUm h)
      · exact le_max_of_le_right (by linarith [hWm h, hc u u.2])⟩
  have hW := tendsto_atTop_ciSup hWm ⟨max ((γ t₀).1 - (γ t₀).2) (2 * c - ((γ t₀).1 + (γ t₀).2)),
    by
      rintro _ ⟨u, rfl⟩
      rcases le_total u ⟨t₀, ht₀⟩ with h | h
      · exact le_max_of_le_left (hWm h)
      · exact le_max_of_le_right (by linarith [hUm h, hc u u.2])⟩
  refine hi _ (mem_univ _) ((((hU.add hW).div_const 2).prodMk_nhds
    ((hU.sub hW).div_const 2)).congr fun u ↦ ?_)
  ext <;> simp only <;> ring

/-- A past inextendible timelike curve comes from every time. -/
theorem exists_fst_lt {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsTimelikeCurveOn γ s)
    (hi : IsPastInextendibleOn γ s) (c : ℝ) : ∃ t ∈ s, (γ t).1 < c := by
  by_contra hc
  push Not at hc
  obtain ⟨t₀, ht₀⟩ := IsPastInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have hn := fun (u v : s) (h : u ≤ v) ↦ null_le hK hKm hγ.isCausalCurveOn u.2 v.2 h
  have hUm : Monotone fun u : s ↦ (γ u).1 + (γ u).2 := fun u v h ↦ (hn u v h).1
  have hWm : Monotone fun u : s ↦ (γ u).1 - (γ u).2 := fun u v h ↦ (hn u v h).2
  have hU := tendsto_atBot_ciInf hUm ⟨min ((γ t₀).1 + (γ t₀).2) (2 * c - ((γ t₀).1 - (γ t₀).2)),
    by
      rintro _ ⟨u, rfl⟩
      rcases le_total ⟨t₀, ht₀⟩ u with h | h
      · exact min_le_of_left_le (hUm h)
      · exact min_le_of_right_le (by linarith [hWm h, hc u u.2])⟩
  have hW := tendsto_atBot_ciInf hWm ⟨min ((γ t₀).1 - (γ t₀).2) (2 * c - ((γ t₀).1 + (γ t₀).2)),
    by
      rintro _ ⟨u, rfl⟩
      rcases le_total ⟨t₀, ht₀⟩ u with h | h
      · exact min_le_of_left_le (hWm h)
      · exact min_le_of_right_le (by linarith [hUm h, hc u u.2])⟩
  refine hi _ (mem_univ _) ((((hU.add hW).div_const 2).prodMk_nhds
    ((hU.sub hW).div_const 2)).congr fun u ↦ ?_)
  ext <;> simp only <;> ring

/-- The time slices are achronal. -/
theorem isAchronal_slice (c : ℝ) : (const K hK).IsAchronal {p | p.1 = c} := by
  rintro p hp q hq ⟨γ, hγ, rfl, rfl⟩
  exact (fst_lt hK hKm hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one).ne
    (hp.trans hq.symm)

/-- **Every time slice of the plane is a Cauchy hypersurface** for constant cones inside
Minkowski's. -/
theorem isCauchyHypersurface_slice (c : ℝ) : (const K hK).IsCauchyHypersurface {p | p.1 = c} := by
  refine (isAchronal_slice hK hKm c).isCauchyHypersurface fun γ s hγ hp hf ↦ ?_
  obtain ⟨a, ha, hac⟩ := exists_fst_lt hK hKm hγ hp c
  obtain ⟨b, hb, hcb⟩ := exists_lt_fst hK hKm hγ hf c
  have hs : s.OrdConnected := IsPiecewiseConeCurveOn.ordConnected hγ
  have hab : a ≤ b := not_lt.1 fun h ↦ (fst_lt hK hKm hγ hb ha h).not_gt (hac.trans hcb)
  obtain ⟨m, hm, hmc⟩ := intermediate_value_Icc hab ((continuous_fst.comp_continuousOn
    (hγ.continuousOn.mono (hs.out ha hb)))) ⟨hac.le, hcb.le⟩
  exact ⟨m, hs.out ha hb hm, hmc⟩

omit hKm

/-! ### Minkowski's plane, its slice and its timelike field -/

/-- The zero field of the plane. -/
abbrev zeroField : (x : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x := 0

/-- The slice `t = 0` of the plane. -/
abbrev slice : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- The field `∂ₜ` of the plane. -/
def dt : (x : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x := fun _ ↦ ((1, 0) : ℝ × ℝ)

theorem contMDiff_dt : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1 (T% dt) :=
  contMDiff_const_field (F := ℝ × ℝ) _

theorem isTangentToBoundary_dt : Manifold.IsTangentToBoundary dt :=
  isTangentToBoundary_of_boundaryless _

/-- `∂ₜ` is timelike for every constant cone whose interior contains `(1, 0)`. -/
theorem dt_mem_timelike_cone (hdt : ((1, 0) : ℝ × ℝ) ∈ interior (K : Set (ℝ × ℝ)))
    (x : ℝ × ℝ) : dt x ∈ (const K hK).timelike.cone x := by
  rw [← SetLike.mem_coe, coe_const_timelike_cone]
  exact hdt

theorem minkowski_mem_cone {v : ℝ × ℝ} (hv : v ∈ minkowskiCone) : |v.2| ≤ v.1 ∧ 0 < v.1 := hv

theorem dt_mem_interior_minkowskiCone :
    ((1, 0) : ℝ × ℝ) ∈ interior (minkowskiCone : Set (ℝ × ℝ)) :=
  mem_interior_minkowskiCone (by norm_num)

theorem dt_mem_minkowski_timelike (x : ℝ × ℝ) : dt x ∈ minkowski.timelike.cone x :=
  dt_mem_timelike_cone minkowskiCone_blunt dt_mem_interior_minkowskiCone x

theorem minkowski_isCauchyHypersurface_slice : minkowski.IsCauchyHypersurface slice :=
  isCauchyHypersurface_slice minkowskiCone_blunt (fun _ hv ↦ hv) 0

/-- The slice is not compact. -/
theorem not_isCompact_slice : ¬ IsCompact slice := fun h ↦ noncompact_univ ℝ (by
  have himg : Prod.snd '' slice = univ := eq_univ_of_forall fun y ↦ ⟨(0, y), rfl, rfl⟩
  rw [← himg]
  exact h.image continuous_snd)

/-! ### The projection theorem -/

/-- **Timelikeness is forced.** The zero field of Minkowski's plane is smooth and tangent to the
boundary, and the slice is a Cauchy hypersurface, but the constant maximal integral curves of the
zero field miss the slice from points off it. -/
theorem zero_field :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1 (T% zeroField) ∧
      Manifold.IsTangentToBoundary zeroField ∧ minkowski.IsCauchyHypersurface slice ∧
      ¬ ∃ π : C(ℝ × ℝ, slice), ∀ x, ∃ t ∈ maximalIntegralCurveDomain zeroField x,
        maximalIntegralCurve zeroField x t = π x := by
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1 (T% zeroField) :=
    contMDiff_const_field (F := ℝ × ℝ) 0
  refine ⟨hv, Manifold.isTangentToBoundary_zero, minkowski_isCauchyHypersurface_slice, ?_⟩
  rintro ⟨π, h⟩
  obtain ⟨t, -, ht⟩ := h (1, 0)
  rw [maximalIntegralCurve_eq_self_of_eq_zero hv rfl] at ht
  have h1 := (π (1, 0)).2
  rw [← ht] at h1
  exact one_ne_zero h1

/-- **The Cauchy property is forced.** With `∂ₜ` on Minkowski's plane, the empty set is not a
Cauchy hypersurface, and no map onto it exists. -/
theorem empty_not_projection : ¬ minkowski.IsCauchyHypersurface ∅ ∧
    IsEmpty C(ℝ × ℝ, (∅ : Set (ℝ × ℝ))) :=
  ⟨fun h ↦ by
    obtain ⟨π, -⟩ := h.exists_projection contMDiff_dt isTangentToBoundary_dt
      dt_mem_minkowski_timelike
    exact (π 0).2, ⟨fun π ↦ (π 0).2⟩⟩

/-- **The future-set condition is forced.** A projection onto the slice fixes it, so the image of
the frontier of a point of the slice is that point, which is not open in the slice. -/
theorem not_isOpen_image_frontier (π : C(ℝ × ℝ, slice)) (hπ : ∀ y : slice, π y = y) :
    ¬ IsOpen (π '' frontier {((0 : ℝ), (0 : ℝ))}) := by
  rw [frontier, closure_singleton, interior_singleton, sdiff_empty, image_singleton,
    hπ ⟨(0, 0), rfl⟩]
  intro h
  have hpre : (fun y : ℝ ↦ (⟨(0, y), rfl⟩ : slice)) ⁻¹' {⟨(0, 0), rfl⟩} = {0} := by
    ext y
    simp [Subtype.ext_iff]
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ h.preimage
    ((continuous_const.prodMk continuous_id).subtype_mk _))

/-- The projection of Minkowski's plane onto the slice exists, and on the frontier of the point
`(0, 0)`, which is not a future set, its image is not open. -/
theorem projection_not_isOpen_image_frontier :
    ∃ π : C(ℝ × ℝ, slice), (∀ y : slice, π y = y) ∧
      ¬ minkowski.chronoFuture {((0 : ℝ), (0 : ℝ))} ⊆ {((0 : ℝ), (0 : ℝ))} ∧
      ¬ IsOpen (π '' frontier {((0 : ℝ), (0 : ℝ))}) := by
  obtain ⟨π, -, hπ, -⟩ := minkowski_isCauchyHypersurface_slice.exists_projection contMDiff_dt
    isTangentToBoundary_dt dt_mem_minkowski_timelike
  refine ⟨π, hπ, fun h ↦ ?_, not_isOpen_image_frontier π hπ⟩
  have h1 := h (minkowski.mem_chronoFuture_singleton.2 minkowski_chronoLT)
  simp at h1

/-! ### The compact-frontier theorem -/

/-- **The future-set condition is forced.** The point `(0, 0)` has a nonempty compact frontier,
and the slice is a noncompact Cauchy hypersurface of the connected Minkowski plane. -/
theorem compact_frontier_point :
    (frontier {((0 : ℝ), (0 : ℝ))}).Nonempty ∧ IsCompact (frontier {((0 : ℝ), (0 : ℝ))}) ∧
      ¬ IsCompact slice := by
  rw [frontier, closure_singleton, interior_singleton, sdiff_empty]
  exact ⟨singleton_nonempty _, isCompact_singleton, not_isCompact_slice⟩

/-- **Nonemptiness of the frontier is forced**: the empty set is a future set with compact
frontier. -/
theorem compact_frontier_empty :
    minkowski.chronoFuture ∅ ⊆ ∅ ∧ IsCompact (frontier (∅ : Set (ℝ × ℝ))) ∧ ¬ IsCompact slice :=
  ⟨by rw [chronoFuture_empty], by simp, not_isCompact_slice⟩

/-- **Compactness of the frontier is forced**: the half-plane `t ≥ 0` is a future set whose
frontier is nonempty. -/
theorem compact_frontier_halfPlane :
    minkowski.chronoFuture {p : ℝ × ℝ | 0 ≤ p.1} ⊆ {p | 0 ≤ p.1} ∧
      (frontier {p : ℝ × ℝ | 0 ≤ p.1}).Nonempty ∧ ¬ IsCompact slice := by
  refine ⟨fun q ⟨p, hp, hpq⟩ ↦ ?_, nonempty_frontier_iff.2 ⟨⟨0, le_refl (0 : ℝ)⟩, fun h ↦ ?_⟩,
    not_isCompact_slice⟩
  · obtain ⟨γ, hγ, rfl, rfl⟩ := hpq
    exact le_trans hp (fst_lt minkowskiCone_blunt (fun _ hv ↦ hv) hγ ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_lt_one).le
  · have h1 : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.1} := h ▸ mem_univ _
    norm_num at h1

/-! ### Penrose's compactness step -/

/-- **Nonemptiness of the trapped set is forced**: the empty set satisfies every other
hypothesis. -/
theorem trapped_empty :
    closure (minkowski.chronoFuture ∅) ⊆ minkowski.causalFuture ∅ ∧
      IsCompact (closure (minkowski.horismosFuture ∅)) ∧ ¬ IsCompact slice :=
  ⟨by simp [chronoFuture_empty], by simp [horismosFuture_empty], not_isCompact_slice⟩

/-- Every point of Minkowski's plane is in the chronological future of another. -/
theorem minkowski_chronoFuture_univ : minkowski.chronoFuture univ = univ :=
  eq_univ_of_forall fun q ↦ ⟨(q.1 - 1, q.2), mem_univ _, const_chronoLT _ (by
    have hq : q - (q.1 - 1, q.2) = (1, 0) := Prod.ext (by simp) (by simp)
    rw [hq]
    exact dt_mem_interior_minkowskiCone)⟩

/-- **Compactness of the trapped set is forced**: the whole plane has empty future horismos. -/
theorem trapped_univ :
    closure (minkowski.chronoFuture univ) ⊆ minkowski.causalFuture univ ∧
      IsCompact (closure (minkowski.horismosFuture univ)) ∧ ¬ IsCompact slice := by
  have h : minkowski.horismosFuture univ = ∅ := by
    rw [horismosFuture, minkowski_chronoFuture_univ, sdiff_univ]
  exact ⟨by rw [causalFuture_univ]; exact subset_univ _, by simp [h], not_isCompact_slice⟩

/-- `J⁺(0)` contains the closed Minkowski cone. -/
theorem closure_chronoFuture_origin_subset :
    closure (minkowski.chronoFuture {((0 : ℝ), (0 : ℝ))}) ⊆
      minkowski.causalFuture {((0 : ℝ), (0 : ℝ))} := by
  have hcl : IsClosed {q : ℝ × ℝ | |q.2| ≤ q.1} :=
    isClosed_le (continuous_abs.comp continuous_snd) continuous_fst
  refine (closure_minimal (fun q hq ↦ ?_) hcl).trans fun q (hq : |q.2| ≤ q.1) ↦ ?_
  · obtain ⟨γ, hγ, h0, h1⟩ := minkowski.mem_chronoFuture_singleton.1 hq
    have h := null_le minkowskiCone_blunt (fun _ hv ↦ hv) hγ.isCausalCurveOn
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    rw [h0, h1] at h
    norm_num at h
    exact (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩ : |q.2| ≤ q.1)
  · refine ⟨(0, 0), rfl, ?_⟩
    rcases ((abs_nonneg _).trans hq).eq_or_lt with h | h
    · have h2 : q.2 = 0 := abs_nonpos_iff.1 (h ▸ hq)
      have hq0 : q = (0, 0) := Prod.ext h.symm h2
      rw [hq0]
      exact Relation.ReflTransGen.refl
    · exact (const_causalPrec _ (by rw [Prod.mk_zero_zero, sub_zero]; exact ⟨hq, h⟩)).causalLE

/-- **Compactness of the future horismos is forced.** In Minkowski's plane `J⁺(0)` contains the
closure of `I⁺(0)`, so only the noncompact null cone `E⁺(0)` stands between the origin and the
compactness of the slice. -/
theorem trapped_origin :
    closure (minkowski.chronoFuture {((0 : ℝ), (0 : ℝ))}) ⊆
      minkowski.causalFuture {((0 : ℝ), (0 : ℝ))} ∧
      ¬ IsCompact (closure (minkowski.horismosFuture {((0 : ℝ), (0 : ℝ))})) ∧
      ¬ IsCompact slice :=
  ⟨closure_chronoFuture_origin_subset, fun h ↦ not_isCompact_slice
    (minkowski_isCauchyHypersurface_slice.isCompact_of_isFutureTrapped contMDiff_dt
      isTangentToBoundary_dt dt_mem_minkowski_timelike (singleton_nonempty _)
      isCompact_singleton closure_chronoFuture_origin_subset h), not_isCompact_slice⟩

/-! ### Closedness of `J⁺(A)` over `I⁺(A)`: the open cones -/

theorem openMinkowski_mem_cone {v : ℝ × ℝ} (hv : v ∈ LimitCurve.openMinkowskiCone) :
    |v.2| ≤ v.1 ∧ 0 < v.1 :=
  ⟨hv.le, (abs_nonneg _).trans_lt hv⟩

theorem isOpen_openMinkowskiCone : IsOpen (LimitCurve.openMinkowskiCone : Set (ℝ × ℝ)) :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst

theorem dt_mem_openMinkowski_timelike (x : ℝ × ℝ) :
    dt x ∈ LimitCurve.openMinkowski.timelike.cone x :=
  dt_mem_timelike_cone LimitCurve.openMinkowskiCone_blunt (by
    rw [isOpen_openMinkowskiCone.interior_eq]
    exact (by norm_num : |((1, 0) : ℝ × ℝ).2| < ((1, 0) : ℝ × ℝ).1)) x

/-- With open cones, the end of a causal curve from the origin is in its chronological future:
`E⁺(0) = {0}`. -/
theorem openMinkowski_horismosFuture_origin :
    LimitCurve.openMinkowski.horismosFuture {((0 : ℝ), (0 : ℝ))} ⊆ {((0 : ℝ), (0 : ℝ))} := by
  rintro q ⟨⟨p, hp, hpq⟩, hnot⟩
  rw [mem_singleton_iff] at hp ⊢
  subst hp
  rcases (causalLE_iff (C := LimitCurve.openMinkowski)).1 hpq with h | ⟨γ, hγ, h0, h1⟩
  · exact h.symm
  · have hu := LimitCurve.lt_of_isCausalCurveOn LimitCurve.openMinkowskiCone_blunt
      (l := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun v hv ↦ by
        have hv' : |v.2| < v.1 := hv
        simp
        linarith [neg_abs_le v.2]) zero_lt_one hγ
    have hw := LimitCurve.lt_of_isCausalCurveOn LimitCurve.openMinkowskiCone_blunt
      (l := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun v hv ↦ by
        have hv' : |v.2| < v.1 := hv
        simp
        linarith [le_abs_self v.2]) zero_lt_one hγ
    rw [h0, h1] at hu hw
    simp at hu hw
    exact absurd ⟨(0, 0), rfl, const_chronoLT _ (by
      rw [isOpen_openMinkowskiCone.interior_eq]
      exact (by simpa using abs_lt.2 ⟨by linarith, by linarith⟩ :
        |(q - (0, 0)).2| < (q - (0, 0)).1))⟩ hnot

/-- **`closure I⁺(A) ⊆ J⁺(A)` is forced.** For the open Minkowski cones the slice is still a
noncompact Cauchy hypersurface and `∂ₜ` is timelike, the origin is compact with `E⁺(0) = {0}`, but
`J⁺(0)` misses the null boundary of `I⁺(0)`. -/
theorem trapped_openMinkowski :
    LimitCurve.openMinkowski.IsCauchyHypersurface slice ∧
      IsCompact (closure (LimitCurve.openMinkowski.horismosFuture {((0 : ℝ), (0 : ℝ))})) ∧
      ¬ closure (LimitCurve.openMinkowski.chronoFuture {((0 : ℝ), (0 : ℝ))}) ⊆
        LimitCurve.openMinkowski.causalFuture {((0 : ℝ), (0 : ℝ))} ∧ ¬ IsCompact slice := by
  have hS := isCauchyHypersurface_slice LimitCurve.openMinkowskiCone_blunt
    (fun _ hv ↦ openMinkowski_mem_cone hv) 0
  have hE : IsCompact (closure (LimitCurve.openMinkowski.horismosFuture {((0 : ℝ), (0 : ℝ))})) :=
    isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal openMinkowski_horismosFuture_origin isClosed_singleton)
  exact ⟨hS, hE, fun hJ ↦ not_isCompact_slice (hS.isCompact_of_isFutureTrapped contMDiff_dt
    isTangentToBoundary_dt dt_mem_openMinkowski_timelike (singleton_nonempty _)
    isCompact_singleton hJ hE), not_isCompact_slice⟩

/-! ### The time line -/

/-- The time line: `ℝ` with the future cone `t' > 0`. -/
def timeLine : ConeStructure 𝓘(ℝ, ℝ) ℝ :=
  const (ConvexCone.strictlyPositive ℝ ℝ) ConvexCone.blunt_strictlyPositive

/-- Time does not decrease along a causal curve of the time line. -/
theorem le_of_isCausalCurveOn {γ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : timeLine.IsCausalCurveOn γ (Icc a b)) : γ a ≤ γ b := by
  have h := hγ.mul_norm_sub_le (x := (0 : ℝ)) le_rfl (c := 0)
    (l := ContinuousLinearMap.id ℝ ℝ) (W := univ) (by simp [chartAt_self_eq])
    (fun _ _ v hv ↦ by
      rw [TangentBundle.continuousLinearMapAt_model_space, zero_mul, ContinuousLinearMap.id_apply]
      exact (hv : (0 : ℝ) < v).le) hab (mapsTo_univ _ _)
  simpa [extChartAt_model_space_eq_id] using h

/-- Time increases along a timelike curve of the time line. -/
theorem lt_of_chronoLT {p q : ℝ} (h : timeLine.ChronoLT p q) : p < q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  obtain ⟨t, ht, hne⟩ := hγ.isCausalCurveOn.exists_ne zero_lt_one
  exact (le_of_isCausalCurveOn ht.1 (hγ.isCausalCurveOn.mono (Icc_subset_Icc le_rfl ht.2)
    ordConnected_Icc)).lt_of_ne' hne |>.trans_le (le_of_isCausalCurveOn ht.2
      (hγ.isCausalCurveOn.mono (Icc_subset_Icc ht.1 le_rfl) ordConnected_Icc))

theorem le_of_causalLE {p q : ℝ} (h : timeLine.CausalLE p q) : p ≤ q := by
  rcases (causalLE_iff (C := timeLine)).1 h with rfl | ⟨γ, hγ, rfl, rfl⟩
  · exact le_rfl
  · exact le_of_isCausalCurveOn zero_le_one hγ

theorem chronoLT_of_lt {p q : ℝ} (h : p < q) : timeLine.ChronoLT p q :=
  const_chronoLT _ (by rw [ConvexCone.coe_strictlyPositive, interior_Ioi]; exact sub_pos.2 h)

/-- The field `∂ₜ` of the time line. -/
def dt₁ : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ ↦ (1 : ℝ)

theorem dt₁_mem_timelike (x : ℝ) : dt₁ x ∈ timeLine.timelike.cone x := by
  rw [← SetLike.mem_coe, timeLine, coe_const_timelike_cone, ConvexCone.coe_strictlyPositive,
    interior_Ioi]
  exact one_pos

theorem contMDiff_dt₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% dt₁) :=
  contMDiff_const_field (F := ℝ) _

theorem not_isCompact_Ioo : ¬ IsCompact (Ioo (0 : ℝ) 1) := fun h ↦ by
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  rw [h.isClosed.closure_eq] at h0
  exact lt_irrefl _ h0.1

/-- **The Cauchy property is forced in the compact-frontier theorem.** On the time line the
half-line `t ≥ 0` is a future set with frontier `{0}`, and `(0, 1)` is not compact. -/
theorem timeLine_compact_frontier :
    timeLine.chronoFuture (Ici 0) ⊆ Ici 0 ∧ (frontier (Ici (0 : ℝ))).Nonempty ∧
      IsCompact (frontier (Ici (0 : ℝ))) ∧ ¬ timeLine.IsCauchyHypersurface (Ioo 0 1) ∧
      ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  have hF : timeLine.chronoFuture (Ici 0) ⊆ Ici 0 := fun _ ⟨_, hp, hpq⟩ ↦
    le_of_lt (lt_of_le_of_lt hp (lt_of_chronoLT hpq))
  have hne : (frontier (Ici (0 : ℝ))).Nonempty := by
    rw [frontier_Ici]
    exact singleton_nonempty _
  have hk : IsCompact (frontier (Ici (0 : ℝ))) := by
    rw [frontier_Ici]
    exact isCompact_singleton
  exact ⟨hF, hne, hk, fun hS ↦ not_isCompact_Ioo (hS.isCompact_of_isCompact_frontier
    contMDiff_dt₁ (isTangentToBoundary_of_boundaryless _) dt₁_mem_timelike hF hne hk),
    not_isCompact_Ioo⟩

/-- **The Cauchy property is forced in Penrose's compactness step.** On the time line the origin
is compact, `J⁺(0) = [0, ∞)` is the closure of `I⁺(0) = (0, ∞)` and `E⁺(0) = {0}`. -/
theorem timeLine_trapped :
    closure (timeLine.chronoFuture {0}) ⊆ timeLine.causalFuture {0} ∧
      IsCompact (closure (timeLine.horismosFuture {0})) ∧
      ¬ timeLine.IsCauchyHypersurface (Ioo 0 1) ∧ ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  have hJ : closure (timeLine.chronoFuture {0}) ⊆ timeLine.causalFuture {0} := by
    refine (closure_minimal (fun q hq ↦ ?_) isClosed_Ici).trans fun q (hq : 0 ≤ q) ↦ ?_
    · exact (lt_of_chronoLT (timeLine.mem_chronoFuture_singleton.1 hq)).le
    · refine ⟨0, rfl, ?_⟩
      rcases hq.eq_or_lt with h | h
      · rw [← h]
      · exact (chronoLT_of_lt h).causalLE
  have hE0 : timeLine.horismosFuture {0} ⊆ {0} := by
    rintro q ⟨⟨p, hp, hpq⟩, hnot⟩
    rw [mem_singleton_iff] at hp ⊢
    subst hp
    rcases (le_of_causalLE hpq).eq_or_lt with h | h
    · exact h.symm
    · exact absurd ⟨0, rfl, chronoLT_of_lt h⟩ hnot
  have hE : IsCompact (closure (timeLine.horismosFuture {0})) :=
    isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal hE0 isClosed_singleton)
  exact ⟨hJ, hE, fun hS ↦ not_isCompact_Ioo (hS.isCompact_of_isFutureTrapped contMDiff_dt₁
    (isTangentToBoundary_of_boundaryless _) dt₁_mem_timelike (singleton_nonempty _)
    isCompact_singleton hJ hE), not_isCompact_Ioo⟩

/-! ### Inextendibility of maximal integral curves -/

/-- **Nonvanishing is forced.** The maximal integral curve of the zero field through `0` is
constant, with future endpoint `0`. -/
theorem zero_field_not_isFutureInextendibleOn :
    ¬ IsFutureInextendibleOn
      (maximalIntegralCurve (0 : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x) 0)
      (maximalIntegralCurveDomain (0 : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x) 0) := fun h ↦
  h 0 (mem_univ _) (tendsto_const_nhds.congr fun t ↦
    (maximalIntegralCurve_eq_self_of_eq_zero (contMDiff_const_field (F := ℝ) 0) rfl t).symm)

/-! ### Timelike fields -/

/-- **Nonempty timelike cones are forced.** The empty cone structure on the line has no timelike
vector at all. -/
theorem bot_not_exists_timelike_field :
    ¬ ∃ V : Cₛ^1⟮𝓘(ℝ, ℝ); ℝ, TangentSpace 𝓘(ℝ, ℝ)⟯,
      ∀ x, V x ∈ (⊥ : ConeStructure 𝓘(ℝ, ℝ) ℝ).timelike.cone x := by
  rintro ⟨V, hV⟩
  have h := hV 0
  rw [timelike_bot, bot_cone] at h
  exact ConvexCone.notMem_bot h

end Counterexample.Projection
