/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.LimitCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimelikeField
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The hypotheses of the projection theory are forced

Each falsifier gives a datum meeting every hypothesis of a theorem of
`PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection` but one, on which the
conclusion fails; where the remaining hypothesis is a property of the datum, the theorem is applied
and the property refuted.

The plane carries the constant cones of Minkowski's (`CausalEngineTest.minkowski`) and the open
ones (`Counterexample.LimitCurve.openMinkowski`); for every constant cone inside Minkowski's the
null coordinates `t ± x` do not decrease along causal curves, so a timelike curve without
endpoints exceeds every time and precedes every time and the slices `t = c` are Cauchy hypersurfaces
(`isCauchyHypersurface_slice`). The field `∂ₜ` is smooth, tangent to the boundary and timelike,
and the slice `t = 0` is not compact.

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
* **Nonvanishing** (`zero_field_not_isFutureInextendibleOn`,
  `zero_field_not_isPastInextendibleOn`): the zero field has constant maximal integral curves, with
  endpoints.
* **Tangency to the boundary** (`halfLine_not_isTangentToBoundary`): on the half-line `t ≥ 0`
  with the cone `t' > 0`, time decreases to a limit along every timelike curve to the past, so no
  timelike curve is past inextendible and `∅` is a Cauchy hypersurface; the field `∂ₜ` is smooth
  and timelike, its maximal curve from `0` has a past endpoint, and nothing projects onto `∅`.
* **Nonempty timelike cones** (`bot_not_exists_timelike_field`).
* **Connectedness** (`gaps_compact_frontier`, `gaps_trapped`): the time line without the integers
  has one component `(n, n + 1)` for each `n`; timelike curves stay in a component and sweep it,
  so the half-integers form a noncompact Cauchy hypersurface, while the future set `[1/2, 1)` has
  frontier `{1/2}`, and `E⁺(1/2) = {1/2}` because the flow of `∂ₜ` reaches all of `(1/2, 1)`.

The flow and ray examples are in `PeanoProjection`, `BranchingProjection`, `IncompleteFlow`
and `ProjectionRays`. The obstructions to continuous timelike sections are in
`PrueferTimelike`, `BranchingTimelike` and `TimelikeDimension`.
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

/-- A future inextendible timelike curve exceeds every time: otherwise its null coordinates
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

/-- The maximal integral curve of the zero field through `0` has past endpoint `0`. -/
theorem zero_field_not_isPastInextendibleOn :
    ¬ IsPastInextendibleOn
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

/-! ### A disconnected time line -/

/-- The time line without the integers: countably many components `(n, n + 1)`. -/
def gaps : TopologicalSpace.Opens ℝ :=
  ⟨(range ((↑) : ℤ → ℝ))ᶜ, Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl⟩

theorem mem_gaps {x : ℝ} : x ∈ gaps ↔ ∀ n : ℤ, (n : ℝ) ≠ x := by
  simp [gaps]

/-- The time line restricted to `gaps`. -/
def gapLine : ConeStructure 𝓘(ℝ, ℝ) gaps := timeLine.restrict gaps

/-- The field `∂ₜ` on `gaps`. -/
def dtg : (x : gaps) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ ↦ (1 : ℝ)

theorem contMDiff_dtg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1 (T% dtg) := fun x₀ ↦ by
  refine (Bundle.contMDiffAt_section_iff (E := (TangentSpace 𝓘(ℝ, ℝ) : gaps → Type _))
    (s := dtg) x₀).2 ((contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_)
  filter_upwards [(chartAt ℝ x₀).open_source.mem_nhds (mem_chart_source ℝ x₀)] with x hx
  rw [TangentBundle.trivializationAt_apply]
  simp only [dtg]
  simp
  have h := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) gaps (x := x)
  have hx' : chartAt ℝ x x = (x : ℝ) := by simp [TopologicalSpace.Opens.chartAt_eq]
  have hfun : (chartAt ℝ x₀ ∘ (chartAt ℝ x).symm) =ᶠ[𝓝 (chartAt ℝ x x)] id := by
    rw [hx']
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
      at h
    filter_upwards [h] with z hz
    exact hz.symm
  rw [hfun.deriv_eq, deriv_id]

theorem dtg_mem_timelike (x : gaps) : dtg x ∈ gapLine.timelike.cone x := by
  rw [gapLine, restrict_timelike]
  exact dt₁_mem_timelike x

/-- Time increases along a timelike curve of `gaps`. -/
theorem gaps_lt {γ : ℝ → gaps} {s : Set ℝ} (hγ : gapLine.IsTimelikeCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : (γ a : ℝ) < γ b :=
  lt_of_chronoLT (ChronoLT.of_restrict (C := timeLine) (hγ.chronoLT_of_lt ha hb hab))

/-- A timelike curve of `gaps` stays in one component. -/
theorem gaps_floor_eq {γ : ℝ → gaps} {s : Set ℝ} (hγ : gapLine.IsTimelikeCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) : ⌊(γ a : ℝ)⌋ = ⌊(γ b : ℝ)⌋ := by
  have hle : (γ a : ℝ) ≤ γ b := hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (gaps_lt hγ ha hb h).le
  by_contra hne
  have hlt : ⌊(γ a : ℝ)⌋ < ⌊(γ b : ℝ)⌋ := (Int.floor_mono hle).lt_of_ne hne
  have hsub : Icc a b ⊆ s := (IsPiecewiseConeCurveOn.ordConnected hγ).out ha hb
  have h1 : (γ a : ℝ) < ⌊(γ b : ℝ)⌋ := by
    have h := Int.lt_floor_add_one (γ a : ℝ)
    have h' : ((⌊(γ a : ℝ)⌋ : ℤ) : ℝ) + 1 ≤ ⌊(γ b : ℝ)⌋ := by exact_mod_cast hlt
    linarith
  obtain ⟨c, -, hcv⟩ := intermediate_value_Icc hab (continuous_subtype_val.comp_continuousOn
    (hγ.continuousOn.mono hsub)) ⟨h1.le, Int.floor_le _⟩
  exact (mem_gaps.1 (γ c).2) _ hcv.symm

/-- A point strictly between consecutive integers is in `gaps`. -/
theorem mem_gaps_of_lt (n : ℤ) {x : ℝ} (h₁ : (n : ℝ) < x) (h₂ : x < n + 1) : x ∈ gaps :=
  mem_gaps.2 fun m hm ↦ by
    rw [← hm] at h₁ h₂
    have h₃ : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; exact h₂
    have := Int.cast_lt.1 h₁
    have := Int.cast_lt.1 h₃
    omega

/-- The half-integer points of `gaps`, one in each component. -/
def halves : Set gaps := {x | Int.fract (x : ℝ) = 1 / 2}

theorem gaps_isAchronal_halves : gapLine.IsAchronal halves := by
  rintro p hp q hq ⟨γ, hγ, rfl, rfl⟩
  have hlt := gaps_lt hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hfl := gaps_floor_eq hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  have hp' : Int.fract (γ 0 : ℝ) = 1 / 2 := hp
  have hq' : Int.fract (γ 1 : ℝ) = 1 / 2 := hq
  have h1 := Int.floor_add_fract (γ 0 : ℝ)
  have h2 := Int.floor_add_fract (γ 1 : ℝ)
  rw [hp', hfl] at h1
  rw [hq'] at h2
  linarith

/-- Every timelike curve of `gaps` without endpoints meets `halves`: it sweeps out a whole
component `(n, n + 1)`. -/
theorem gaps_exists_mem_halves {γ : ℝ → gaps} {s : Set ℝ} (hγ : gapLine.IsTimelikeCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) (hf : IsFutureInextendibleOn γ s) :
    ∃ t ∈ s, γ t ∈ halves := by
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hf ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨t₀, ht₀⟩⟩
  have hs : s.OrdConnected := IsPiecewiseConeCurveOn.ordConnected hγ
  have hbound : ∀ t ∈ s, (⌊(γ t₀ : ℝ)⌋ : ℝ) < γ t ∧ (γ t : ℝ) < ⌊(γ t₀ : ℝ)⌋ + 1 :=
    fun t ht ↦ by
      have hfl : ⌊(γ t : ℝ)⌋ = ⌊(γ t₀ : ℝ)⌋ := by
        rcases le_total t t₀ with h | h
        · exact gaps_floor_eq hγ ht ht₀ h
        · exact (gaps_floor_eq hγ ht₀ ht h).symm
      have hne : ((⌊(γ t₀ : ℝ)⌋ : ℤ) : ℝ) ≠ γ t := (mem_gaps.1 (γ t).2) _
      refine ⟨(hfl ▸ Int.floor_le (γ t : ℝ)).lt_of_ne hne, ?_⟩
      have := Int.lt_floor_add_one (γ t : ℝ)
      rwa [hfl] at this
  have hmono : Monotone fun u : s ↦ (γ u : ℝ) := fun u v huv ↦
    (Subtype.coe_le_coe.2 huv).eq_or_lt.elim (fun h ↦ (congrArg (fun x : ℝ ↦ (γ x : ℝ)) h).le)
      fun h ↦ (gaps_lt hγ u.2 v.2 h).le
  have hup : ∃ b ∈ s, (⌊(γ t₀ : ℝ)⌋ : ℝ) + 1 / 2 < γ b := by
    by_contra hc
    push Not at hc
    have hbdd : BddAbove (range fun u : s ↦ (γ u : ℝ)) := ⟨_, by
      rintro _ ⟨u, rfl⟩
      exact hc u u.2⟩
    have hL1 := (hbound t₀ ht₀).1.trans_le (le_ciSup hbdd ⟨t₀, ht₀⟩)
    have hL2 := ciSup_le fun u : s ↦ hc u u.2
    exact hf ⟨_, mem_gaps_of_lt _ hL1 (by linarith)⟩ (mem_univ _)
      (tendsto_subtype_rng.2 (tendsto_atTop_ciSup hmono hbdd))
  have hdown : ∃ a ∈ s, (γ a : ℝ) < (⌊(γ t₀ : ℝ)⌋ : ℝ) + 1 / 2 := by
    by_contra hc
    push Not at hc
    have hbdd : BddBelow (range fun u : s ↦ (γ u : ℝ)) := ⟨_, by
      rintro _ ⟨u, rfl⟩
      exact hc u u.2⟩
    have hL1 := (ciInf_le hbdd ⟨t₀, ht₀⟩).trans_lt (hbound t₀ ht₀).2
    have hL2 := le_ciInf fun u : s ↦ hc u u.2
    exact hp ⟨_, mem_gaps_of_lt ⌊(γ t₀ : ℝ)⌋ (by linarith) hL1⟩ (mem_univ _)
      (tendsto_subtype_rng.2 (tendsto_atBot_ciInf hmono hbdd))
  obtain ⟨a, ha, hav⟩ := hdown
  obtain ⟨b, hb, hbv⟩ := hup
  have hab : a ≤ b := not_lt.1 fun h ↦ (gaps_lt hγ hb ha h).not_gt (hav.trans hbv)
  obtain ⟨m, hm, hmv⟩ := intermediate_value_Icc hab (continuous_subtype_val.comp_continuousOn
    (hγ.continuousOn.mono (hs.out ha hb))) ⟨hav.le, hbv.le⟩
  refine ⟨m, hs.out ha hb hm, ?_⟩
  have hmv' : (γ m : ℝ) = (⌊(γ t₀ : ℝ)⌋ : ℝ) + 1 / 2 := hmv
  have hhalf : Int.fract ((1 : ℝ) / 2) = 1 / 2 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  simp only [halves, mem_ofPred_eq, hmv', Int.fract_intCast_add, hhalf]

/-- **The half-integers are a Cauchy hypersurface of `gaps`.** -/
theorem gaps_isCauchyHypersurface_halves : gapLine.IsCauchyHypersurface halves :=
  gaps_isAchronal_halves.isCauchyHypersurface fun _ _ hγ hp hf ↦ gaps_exists_mem_halves hγ hp hf

/-- The upper half `[1/2, 1)` of the component `(0, 1)`. -/
def upperHalf : Set gaps := Subtype.val ⁻¹' Ico (1 / 2) 1

/-- `[1/2, 1)` is a future set of `gaps`: timelike curves from it stay in `(0, 1)`. -/
theorem gaps_chronoFuture_upperHalf : gapLine.chronoFuture upperHalf ⊆ upperHalf := by
  rintro q ⟨p, hp, γ, hγ, rfl, rfl⟩
  have hlt := gaps_lt hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hfl := gaps_floor_eq hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  have hp' : (γ 0 : ℝ) ∈ Ico (1 / 2) 1 := hp
  have h0 : ⌊(γ 0 : ℝ)⌋ = 0 :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith [hp'.1], by push_cast; linarith [hp'.2]⟩
  rw [h0] at hfl
  have h1 := Int.lt_floor_add_one (γ 1 : ℝ)
  rw [← hfl] at h1
  exact ⟨by linarith [hp'.1], by simpa using h1⟩

theorem half_mem_gaps : (1 / 2 : ℝ) ∈ gaps := mem_gaps_of_lt 0 (by norm_num) (by norm_num)

theorem gaps_frontier_upperHalf : frontier upperHalf = Subtype.val ⁻¹' ({1 / 2, 1} : Set ℝ) := by
  have h := gaps.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val (Ico (1 / 2 : ℝ) 1)
  rw [frontier_Ico (by norm_num)] at h
  exact h.symm

theorem gaps_not_isCompact_halves : ¬ IsCompact halves := fun h ↦ by
  obtain ⟨B, hB⟩ := (h.image continuous_subtype_val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hmem : (n : ℝ) + 1 / 2 ∈ gaps :=
    mem_gaps_of_lt n (by push_cast; linarith) (by push_cast; linarith)
  have hhalf : Int.fract ((1 : ℝ) / 2) = 1 / 2 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  have h1 := hB ⟨⟨_, hmem⟩, by simp only [halves, mem_ofPred_eq, Int.fract_natCast_add, hhalf],
    rfl⟩
  linarith

/-- **Connectedness is forced in the compact-frontier theorem.** On the time line without the
integers, a manifold with countably many components `(n, n + 1)`, the half-integers form a
noncompact Cauchy hypersurface, and the future set `[1/2, 1)` has frontier `{1/2}`. -/
theorem gaps_compact_frontier :
    gapLine.IsCauchyHypersurface halves ∧ gapLine.chronoFuture upperHalf ⊆ upperHalf ∧
      (frontier upperHalf).Nonempty ∧ IsCompact (frontier upperHalf) ∧ ¬ IsCompact halves ∧
      ¬ PreconnectedSpace gaps := by
  have hne : (frontier upperHalf).Nonempty := ⟨⟨_, half_mem_gaps⟩, by
    rw [gaps_frontier_upperHalf]
    simp⟩
  have hk : IsCompact (frontier upperHalf) := by
    rw [gaps_frontier_upperHalf]
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).isCompact
  exact ⟨gaps_isCauchyHypersurface_halves, gaps_chronoFuture_upperHalf, hne, hk,
    gaps_not_isCompact_halves, fun h ↦ gaps_not_isCompact_halves
      (gaps_isCauchyHypersurface_halves.isCompact_of_isCompact_frontier contMDiff_dtg
        (isTangentToBoundary_of_boundaryless _) dtg_mem_timelike gaps_chronoFuture_upperHalf
        hne hk)⟩

/-- A causal curve of `gaps` stays in one component. -/
theorem gaps_floor_eq_of_causalPrec {p q : gaps} (h : gapLine.CausalPrec p q) :
    ⌊(p : ℝ)⌋ = ⌊(q : ℝ)⌋ := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have hle : (γ 0 : ℝ) ≤ γ 1 := le_of_isCausalCurveOn zero_le_one (hγ.subtypeVal (C := timeLine))
  by_contra hne
  have hlt : ⌊(γ 0 : ℝ)⌋ < ⌊(γ 1 : ℝ)⌋ := (Int.floor_mono hle).lt_of_ne hne
  have h1 : (γ 0 : ℝ) < ⌊(γ 1 : ℝ)⌋ := by
    have h := Int.lt_floor_add_one (γ 0 : ℝ)
    have h' : ((⌊(γ 0 : ℝ)⌋ : ℤ) : ℝ) + 1 ≤ ⌊(γ 1 : ℝ)⌋ := by exact_mod_cast hlt
    linarith
  obtain ⟨c, -, hcv⟩ := intermediate_value_Icc zero_le_one
    (continuous_subtype_val.comp_continuousOn hγ.continuousOn) ⟨h1.le, Int.floor_le _⟩
  exact (mem_gaps.1 (γ c).2) _ hcv.symm

theorem gaps_floor_eq_of_causalLE {p q : gaps} (h : gapLine.CausalLE p q) :
    ⌊(p : ℝ)⌋ = ⌊(q : ℝ)⌋ := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (gaps_floor_eq_of_causalPrec hbc)

/-- A future inextendible timelike curve of `gaps` sweeps its component up to its top. -/
theorem gaps_exists_lt {γ : ℝ → gaps} {s : Set ℝ} (hγ : gapLine.IsTimelikeCurveOn γ s)
    (hf : IsFutureInextendibleOn γ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {c : ℝ}
    (hc : c < ⌊(γ t₀ : ℝ)⌋ + 1) : ∃ b ∈ s, c < γ b := by
  by_contra hcon
  push Not at hcon
  have : Nonempty s := ⟨⟨t₀, ht₀⟩⟩
  have hmono : Monotone fun u : s ↦ (γ u : ℝ) := fun u v huv ↦
    (Subtype.coe_le_coe.2 huv).eq_or_lt.elim (fun h ↦ (congrArg (fun x : ℝ ↦ (γ x : ℝ)) h).le)
      fun h ↦ (gaps_lt hγ u.2 v.2 h).le
  have hbdd : BddAbove (range fun u : s ↦ (γ u : ℝ)) := ⟨c, by
    rintro _ ⟨u, rfl⟩
    exact hcon u u.2⟩
  have hL1 := ((Int.floor_le (γ t₀ : ℝ)).lt_of_ne ((mem_gaps.1 (γ t₀).2) _)).trans_le
    (le_ciSup hbdd ⟨t₀, ht₀⟩)
  have hL2 := ciSup_le fun u : s ↦ hcon u u.2
  exact hf ⟨_, mem_gaps_of_lt _ hL1 (by linarith)⟩ (mem_univ _)
    (tendsto_subtype_rng.2 (tendsto_atTop_ciSup hmono hbdd))

/-- The point `1/2` of `gaps`. -/
def halfPt : gaps := ⟨1 / 2, half_mem_gaps⟩

theorem floor_half : ⌊((halfPt : gaps) : ℝ)⌋ = 0 :=
  Int.floor_eq_iff.2 ⟨by norm_num [halfPt], by norm_num [halfPt]⟩

/-- Every point of `(1/2, 1)` is in the chronological future of `1/2`: the flow of `∂ₜ` gets
there. -/
theorem gaps_chronoLT_halfPt {r : gaps} (h₁ : (1 / 2 : ℝ) < r) (h₂ : (r : ℝ) < 1) :
    gapLine.ChronoLT halfPt r := by
  have hγ := isTimelikeCurveOn_maximalIntegralCurve contMDiff_dtg dtg_mem_timelike
    (C := gapLine) halfPt
  have hf := isFutureInextendibleOn_maximalIntegralCurve contMDiff_dtg
    (isTangentToBoundary_of_boundaryless _) (fun _ h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) h) halfPt
  have h0 := zero_mem_maximalIntegralCurveDomain dtg halfPt
  have hγ0 : maximalIntegralCurve dtg halfPt 0 = halfPt := maximalIntegralCurve_zero _ _
  have hγ0' : ((maximalIntegralCurve dtg halfPt 0 : gaps) : ℝ) = 1 / 2 := by rw [hγ0]; rfl
  obtain ⟨b, hb, hrb⟩ := gaps_exists_lt hγ hf h0 (c := r) (by
    have hfh : ⌊(1 / 2 : ℝ)⌋ = 0 := floor_half
    rw [hγ0', hfh]
    simpa using h₂)
  have hb0 : 0 < b := lt_of_not_ge fun h ↦ by
    rcases h.eq_or_lt with h | h
    · rw [h, hγ0'] at hrb
      linarith
    · have := gaps_lt hγ hb h0 h
      rw [hγ0'] at this
      linarith
  have hsub := (ordConnected_maximalIntegralCurveDomain dtg halfPt).out h0 hb
  obtain ⟨m, hm, hmv⟩ := intermediate_value_Icc hb0.le
    (continuous_subtype_val.comp_continuousOn (hγ.continuousOn.mono hsub))
    ⟨by rw [Function.comp_apply, hγ0']; exact h₁.le, hrb.le⟩
  have hm0 : 0 < m := lt_of_le_of_ne hm.1 fun h ↦ by
    rw [← h, Function.comp_apply, hγ0'] at hmv
    exact h₁.ne hmv
  have hc := hγ.chronoLT_of_lt h0 (hsub hm) hm0
  have hmr : maximalIntegralCurve dtg halfPt m = r := Subtype.ext hmv
  rwa [hγ0, hmr] at hc

/-- **Connectedness is forced in Penrose's compactness step.** In `gaps` the point `1/2` is
compact, `J⁺(1/2) = [1/2, 1)` contains the closure of `I⁺(1/2) = (1/2, 1)`, and `E⁺(1/2) = {1/2}`,
while the Cauchy hypersurface of half-integers is not compact. -/
theorem gaps_trapped :
    closure (gapLine.chronoFuture {halfPt}) ⊆ gapLine.causalFuture {halfPt} ∧
      IsCompact (closure (gapLine.horismosFuture {halfPt})) ∧
      IsCompact (halves ∩ connectedComponent halfPt) ∧ ¬ IsCompact halves ∧
      ¬ PreconnectedSpace gaps := by
  have hI : gapLine.chronoFuture {halfPt} ⊆ Subtype.val ⁻¹' Ioo (1 / 2) 1 := fun q hq ↦ by
    obtain ⟨γ, hγ, h0, h1⟩ := gapLine.mem_chronoFuture_singleton.1 hq
    have hlt := gaps_lt hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    have hfl := gaps_floor_eq hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      zero_le_one
    rw [h0, h1] at hlt hfl
    have h2 := Int.lt_floor_add_one (q : ℝ)
    rw [← hfl, floor_half] at h2
    exact ⟨hlt, by simpa using h2⟩
  have hJ : closure (gapLine.chronoFuture {halfPt}) ⊆ gapLine.causalFuture {halfPt} := by
    refine (closure_mono hI).trans ((closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_subtype_val)).trans fun r hr ↦ ⟨halfPt, rfl, ?_⟩)
    rcases hr.1.eq_or_lt with h | h
    · have hr' : r = halfPt := Subtype.ext h.symm
      rw [hr']
    · rcases hr.2.eq_or_lt with h' | h'
      · exact absurd h' ((mem_gaps.1 r.2) 1 ∘ by simpa using Eq.symm)
      · exact (gaps_chronoLT_halfPt h h').causalLE
  have hE0 : gapLine.horismosFuture {halfPt} ⊆ {halfPt} := by
    rintro q ⟨⟨p, hp, hpq⟩, hnot⟩
    rw [mem_singleton_iff] at hp ⊢
    subst hp
    have hle := le_of_causalLE (CausalLE.of_restrict (C := timeLine) hpq)
    have hfl := gaps_floor_eq_of_causalLE hpq
    rcases hle.eq_or_lt with h | h
    · exact Subtype.ext h.symm
    · have h2 := Int.lt_floor_add_one (q : ℝ)
      rw [← hfl, floor_half] at h2
      exact absurd (gapLine.mem_chronoFuture_singleton.2
        (gaps_chronoLT_halfPt h (by simpa using h2))) hnot
  have hE := isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal hE0 isClosed_singleton)
  have hc := gaps_isCauchyHypersurface_halves.isCompact_inter_connectedComponent_of_isFutureTrapped
    contMDiff_dtg (isTangentToBoundary_of_boundaryless _) dtg_mem_timelike
    (mem_singleton halfPt) isCompact_singleton hJ hE
  exact ⟨hJ, hE, hc, gaps_not_isCompact_halves, fun h ↦ gaps_not_isCompact_halves
    (gaps_isCauchyHypersurface_halves.isCompact_of_isFutureTrapped contMDiff_dtg
      (isTangentToBoundary_of_boundaryless _) dtg_mem_timelike (singleton_nonempty _)
      isCompact_singleton hJ hE)⟩

/-! ### Tangency to the boundary: the half-line -/

/-- The future cone `t' > 0` of the half-line. -/
def halfCone : ConvexCone ℝ (EuclideanSpace ℝ (Fin 1)) where
  carrier := {v | 0 < v 0}
  smul_mem' c hc v hv := by simpa using mul_pos hc hv
  add_mem' v hv w hw := by simpa using add_pos hv hw

/-- The half-line `t ≥ 0` with the future cone `t' > 0`. -/
def halfLine : ConeStructure (𝓡∂ 1) (EuclideanHalfSpace 1) where
  cone _ := halfCone
  blunt _ h := by
    have h' : (0 : ℝ) < (0 : EuclideanSpace ℝ (Fin 1)) 0 := h
    simp at h'

/-- The field `∂ₜ` of the half-line, not tangent to its boundary. -/
def dtH : (x : EuclideanHalfSpace 1) → TangentSpace (𝓡∂ 1) x :=
  fun _ ↦ EuclideanSpace.single 0 1

theorem contMDiff_dtH : ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent 1 (T% dtH) := fun x₀ ↦
  (Bundle.contMDiffAt_section_iff (E := (TangentSpace (𝓡∂ 1) : EuclideanHalfSpace 1 → Type _))
    (s := dtH) x₀).2
    (by simpa [dtH] using contMDiffAt_const (c := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

theorem isOpen_halfCone : IsOpen (halfCone : Set (EuclideanSpace ℝ (Fin 1))) :=
  isOpen_lt continuous_const
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous

theorem dtH_mem_timelike (x : EuclideanHalfSpace 1) : dtH x ∈ halfLine.timelike.cone x := by
  have h : halfLine.totalSet = tangentBundleModelSpaceHomeomorph (𝓡∂ 1) ⁻¹'
      (univ ×ˢ (halfCone : Set (EuclideanSpace ℝ (Fin 1)))) := by
    ext v
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  rw [mem_timelike_cone, h, ((isOpen_univ.prod isOpen_halfCone).preimage
    (tangentBundleModelSpaceHomeomorph _).continuous).interior_eq]
  exact ⟨trivial, (by simp : (0 : ℝ) < (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)⟩

/-- Time does not decrease along causal curves of the half-line. -/
theorem halfLine_le {γ : ℝ → EuclideanHalfSpace 1} {a b : ℝ} (hab : a ≤ b)
    (hγ : halfLine.IsCausalCurveOn γ (Icc a b)) : (γ a).val 0 ≤ (γ b).val 0 := by
  have h := hγ.mul_norm_sub_le (x := (0 : EuclideanHalfSpace 1)) le_rfl (c := 0)
    (l := EuclideanSpace.proj (0 : Fin 1)) (W := univ) (by simp)
    (fun y _ v hv ↦ by
      have hc := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1))
          (0 : EuclideanHalfSpace 1)) (b := y) (by simp) v
      rw [zero_mul]
      have hv' : (0 : ℝ) < EuclideanSpace.proj (0 : Fin 1) v := hv
      simpa [hc] using hv'.le) hab (mapsTo_univ _ _)
  simpa using h

/-- A timelike curve of the half-line has a past endpoint: its time decreases to a limit `≥ 0`. -/
theorem halfLine_not_isPastInextendibleOn {γ : ℝ → EuclideanHalfSpace 1} {s : Set ℝ}
    (hγ : halfLine.IsTimelikeCurveOn γ s) : ¬ IsPastInextendibleOn γ s := fun hp ↦ by
  obtain ⟨t₀, ht₀⟩ := IsPastInextendibleIn.nonempty hp ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨t₀, ht₀⟩⟩
  have hs : s.OrdConnected := IsPiecewiseConeCurveOn.ordConnected hγ
  have hmono : Monotone fun u : s ↦ (γ u).val 0 := fun u v huv ↦
    halfLine_le huv (hγ.isCausalCurveOn.mono (hs.out u.2 v.2) ordConnected_Icc)
  have hbdd : BddBelow (range fun u : s ↦ (γ u).val 0) := ⟨0, by
    rintro _ ⟨u, rfl⟩
    exact (γ u).2⟩
  have hL0 : 0 ≤ ⨅ u : s, (γ u).val 0 := le_ciInf fun u ↦ (γ u).2
  have hx : ∀ x : EuclideanSpace ℝ (Fin 1),
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x 0) = x := fun x ↦ by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  refine hp ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ⨅ u : s, (γ u).val 0), hL0⟩
    (mem_univ _) (tendsto_subtype_rng.2 ((((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)).tendsto _).comp
        (tendsto_atBot_ciInf hmono hbdd) |>.congr fun u ↦ hx _))

/-- The empty set is a Cauchy hypersurface of the half-line: no timelike curve is past
inextendible. -/
theorem halfLine_isCauchyHypersurface_empty : halfLine.IsCauchyHypersurface ∅ :=
  fun _ _ hγ hp _ ↦ (halfLine_not_isPastInextendibleOn hγ hp).elim

/-- **Tangency to the boundary is forced.** On the half-line `t ≥ 0` the field `∂ₜ` is smooth and
timelike and `∅` is a Cauchy hypersurface, but nothing projects onto `∅`, and the maximal integral
curve of `∂ₜ` from the boundary point has a past endpoint; `∂ₜ` is not tangent to the boundary. -/
theorem halfLine_not_isTangentToBoundary :
    ¬ IsPastInextendibleOn (maximalIntegralCurve dtH 0) (maximalIntegralCurveDomain dtH 0) ∧
      ¬ Manifold.IsTangentToBoundary dtH := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  refine ⟨halfLine_not_isPastInextendibleOn
    (isTimelikeCurveOn_maximalIntegralCurve contMDiff_dtH dtH_mem_timelike 0), fun hb ↦ ?_⟩
  obtain ⟨π, -⟩ := halfLine_isCauchyHypersurface_empty.exists_projection contMDiff_dtH hb
    dtH_mem_timelike
  exact (π 0).2

end Counterexample.Projection
