/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.IncompleteFlow
public import tests.Counterexamples.BranchingTimelike
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A σ-compact Hausdorff manifold with no timelike section

Glue two copies of `ℝ × ℝ × c₀₀` where the two real coordinates are nonzero.
The transition map sends `(t,b,x)` to `(t,1/b,(w(t)-x/b)/b)`.
Here `w(t)` stays in the unit ball, yet tends coordinatewise to the constant sequence
one as nonzero `t` approaches zero. That missing limit separates the charts at height
zero. A neighbourhood of the first origin still has closure meeting the complement
of the first chart. A timelike section would separate the two chart complements.

## Main statements

* `no_separator` proves the separation obstruction.
* `no_section` isolates finite dimensionality in timelike field selection.
-/

@[expose] public noncomputable section

open Set Filter Manifold Manifold.ConeStructure Counterexample.Timelike
open Counterexample.IncompleteFlow Real
open scoped Manifold ContDiff Topology Classical

namespace Counterexample.TimelikeDimension

/-- Coordinatewise equality of finitely supported sequences. -/
theorem ext_coord {x y : c₀₀} (h : ∀ i, coord i x = coord i y) : x = y :=
  Subtype.ext (lp.ext (funext h))

/-- The basis sequence at index `i`. -/
def unit (i : ℕ) : c₀₀ :=
  ⟨lp.single ⊤ i 1, (eventually_gt_atTop i).mono fun _ hi ↦ lp.single_apply_ne _ _ _ hi.ne'⟩

/-- Include a finite block by extension by zero. -/
def block (n : ℕ) (u : Fin n → ℝ) : c₀₀ := ∑ i, u i • unit i

/-- Read one coordinate of an included block. -/
theorem coord_block (n : ℕ) (u : Fin n → ℝ) (i : ℕ) :
    coord i (block n u) = if h : i < n then u ⟨i, h⟩ else 0 := by
  have he (j : Fin n) : coord i (unit j) = if i = j.val then 1 else 0 := by
    by_cases h : i = j.val
    · subst i
      rw [ite_eq_left rfl]
      exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ j.val 1
    rw [ite_eq_right h]
    exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ j.val 1 h
  simp only [block, map_sum, map_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      exact ite_eq_right fun he' ↦ hj (Fin.ext he'.symm)
    · simp
  next h =>
    exact Finset.sum_eq_zero fun j _ ↦
      ite_eq_right (fun he' : i = j.val ↦ h (he'.symm ▸ j.isLt))

/-- The subspace is the union of its finite-dimensional blocks. -/
instance : SigmaCompactSpace c₀₀ := by
  have hu : ⋃ n, range (block n) = univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := eventually_atTop.mp (x.2 : ∀ᶠ i in atTop, coord i x = 0)
    refine mem_iUnion.mpr ⟨n, (fun i ↦ coord i.val x), ext_coord fun i ↦ ?_⟩
    rw [coord_block]
    split
    · rfl
    next hi => exact (hn i (le_of_not_gt hi)).symm
  have hc (n : ℕ) : Continuous (block n) := by unfold block; fun_prop
  exact ⟨hu ▸ isSigmaCompact_iUnion _ (fun n ↦ isSigmaCompact_range (hc n))⟩

/-- A smooth cutoff in the index, constant one for each fixed index near time zero. -/
def cutoff (t : ℝ) (i : ℕ) : ℝ := smoothTransition (2 - (i : ℝ) * t ^ 2)

/-- The cutoff has locally bounded support off zero. -/
theorem support_cutoff {t : ℝ} (ht : t ≠ 0) :
    ∃ n : ℕ, ∀ᶠ s in 𝓝 t, ∀ i ≥ n, cutoff s i = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / t ^ 2)
  have hc : Continuous (fun s : ℝ ↦ (n : ℝ) * s ^ 2) := by fun_prop
  refine ⟨n, ?_⟩
  filter_upwards [(hc.tendsto t).eventually
    (lt_mem_nhds ((div_lt_iff₀ (sq_pos_of_ne_zero ht)).mp hn))] with s hs i hi
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    (hs.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (sq_nonneg _))))

/-- The cutoff sequence, with the unused value at zero set to zero. -/
def w (t : ℝ) : c₀₀ := if ht : t = 0 then 0 else
  ⟨⟨cutoff t, memℓp_infty (f := cutoff t) ⟨1, by
    rintro _ ⟨i, rfl⟩
    suffices ‖cutoff t i‖ ≤ 1 from this
    rw [cutoff, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _⟩⟩, by
    obtain ⟨n, hn⟩ := support_cutoff ht
    exact (eventually_atTop.mpr ⟨n, hn.self_of_nhds⟩ : ∀ᶠ i in atTop, cutoff t i = 0)⟩

/-- The nonzero-time coordinates are the prescribed cutoff functions. -/
theorem coord_w {t : ℝ} (ht : t ≠ 0) (i : ℕ) : coord i (w t) = cutoff t i := by
  rw [w, dite_eq_right ht]
  rfl

/-- Uniform boundedness in the sup norm. -/
theorem norm_w (t : ℝ) : ‖w t‖ ≤ 1 := by
  by_cases ht : t = 0
  · simp [w, ht]
  refine lp.norm_le_of_forall_le (f := (w t).val) zero_le_one fun i ↦ ?_
  suffices ‖coord i (w t)‖ ≤ 1 from this
  rw [coord_w ht, cutoff, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

/-- The family is smooth at every nonzero time. -/
theorem smooth_w {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ w t := by
  obtain ⟨n, hn⟩ := support_cutoff ht
  have hc : ContDiff ℝ ∞ (fun s ↦ block n (fun i ↦ cutoff s i)) := by
    unfold block
    exact ContDiff.sum fun i _ ↦ (smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ ↦ 2 - (i.val : ℝ) * s ^ 2))).smul contDiff_const
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hn, isOpen_ne.mem_nhds ht] with s hs hs'
  apply ext_coord
  intro i
  rw [coord_w hs', coord_block]
  split
  · rfl
  next hi => exact hs i (le_of_not_gt hi)

local notation "H" => ℝ × ℝ × c₀₀

/-- The two charts overlap away from the two coordinate hyperplanes. -/
def overlap : Set H := {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0}

/-- The transition map. Its formula is symmetric in the two charts. -/
def switch (p : H) : H :=
  (p.1, p.2.1⁻¹, p.2.1⁻¹ • (w p.1 - p.2.1⁻¹ • p.2.2))

/-- The transition map preserves the overlap. -/
theorem switch_mem {p : H} (hp : p ∈ overlap) : switch p ∈ overlap :=
  ⟨hp.1, inv_ne_zero hp.2⟩

/-- The transition map is involutive on the overlap. -/
theorem switch_switch {p : H} (hp : p ∈ overlap) : switch (switch p) = p := by
  simp only [switch, inv_inv, smul_inv_smul₀ hp.2, sub_sub_cancel]

/-- The gluing is smooth on the overlap. -/
theorem smooth_switch : ContDiffOn ℝ ∞ switch overlap := by
  intro p hp
  have hw : ContDiffAt ℝ ∞ (fun q : H ↦ w q.1) p :=
    (smooth_w hp.1).comp p contDiffAt_fst
  have hi : ContDiffAt ℝ ∞ (fun q : H ↦ q.2.1⁻¹) p :=
    (contDiffAt_fst.comp p contDiffAt_snd).inv hp.2
  exact (contDiffAt_fst.prodMk (hi.prodMk
    (hi.smul (hw.sub (hi.smul (contDiffAt_snd.comp p contDiffAt_snd)))))).contDiffWithinAt

/-- A point in the overlap, or a point tagged with its sole chart. -/
inductive X
  /-- Shared points are recorded in the coordinates of the first chart. -/
  | shared (p : H) (h : p ∈ overlap)
  /-- Points outside the overlap have a unique chart. -/
  | side (i : Bool) (p : H) (h : p ∉ overlap)

/-- Read or write a shared point in chart `i`. -/
def turn (i : Bool) (p : H) := if i then switch p else p

/-- Reading or writing a shared point stays inside the overlap. -/
theorem turn_mem (i : Bool) {p : H} (hp : p ∈ overlap) : turn i p ∈ overlap := by
  cases i
  · exact hp
  · exact switch_mem hp

/-- The two coordinate conversions cancel in the same chart. -/
theorem turn_turn (i : Bool) {p : H} (hp : p ∈ overlap) : turn i (turn i p) = p := by
  cases i
  · rfl
  · exact switch_switch hp

/-- Parametrization of one of the two charts. -/
def param (i : Bool) (p : H) : X :=
  if h : p ∈ overlap then .shared (turn i p) (turn_mem i h) else .side i p h

/-- The underlying partial equivalence for one chart. -/
def patch (i : Bool) : PartialEquiv X H where
  toFun
    | .shared p _ => turn i p
    | .side _ p _ => p
  invFun := param i
  source := {x | ∀ j p h, x = .side j p h → j = i}
  target := univ
  map_source' _ _ := trivial
  map_target' p _ := by
    intro j q h he
    unfold param at he
    split at he <;> cases he
    rfl
  left_inv' x hx := by
    cases x with
    | shared p h => simp [param, turn_mem i h, turn_turn i h]
    | side j p h => simp [param, h, hx j p h rfl]
  right_inv' p _ := by
    by_cases h : p ∈ overlap
    · rw [param, dite_eq_left h]
      exact turn_turn i h
    rw [param, dite_eq_right h]

/-- The two charts cover the space. -/
theorem cover (x : X) : x ∈ (patch false).source ∨ x ∈ (patch true).source := by
  cases x with
  | shared p h => exact Or.inl fun _ _ _ e ↦ by cases e
  | side i p h =>
    have hi : X.side i p h ∈ (patch i).source := by
      intro j q hq he
      cases he
      rfl
    cases i
    · exact Or.inl hi
    · exact Or.inr hi

/-- Different charts have exactly the declared overlap. -/
theorem source_trans {i j : Bool} (h : i ≠ j) :
    ((patch i).symm.trans (patch j)).source = overlap := by
  ext p
  constructor
  · intro hp
    by_contra hn
    exact h (hp.2 i p hn (dite_eq_right hn))
  · intro hp
    refine ⟨trivial, fun k q hq he ↦ ?_⟩
    have he' : param i p = X.side k q hq := he
    rw [param, dite_eq_left hp] at he'
    cases he'

/-- Transition between different charts. -/
theorem trans_eq {i j : Bool} (h : i ≠ j) {p : H} (hp : p ∈ overlap) :
    (patch j) ((patch i).symm p) = switch p := by
  suffices patch j (param i p) = switch p from this
  rw [param, dite_eq_left hp]
  cases i <;> cases j <;> first | rfl | exact (h rfl).elim

/-- All changes of charts are smooth. -/
theorem smooth_trans (i j : Bool) :
    ContDiffOn ℝ ∞ ((patch i).symm.trans (patch j))
      ((patch i).symm.trans (patch j)).source := by
  by_cases h : i = j
  · subst j
    exact contDiffOn_id.congr fun p hp ↦ (patch i).right_inv hp.1
  rw [source_trans h]
  exact smooth_switch.congr fun _ hp ↦ trans_eq h hp

/-- A preferred chart for each point. -/
def index : X → Bool
  | .shared _ _ => false
  | .side i _ _ => i

/-- The preferred chart contains its point. -/
theorem mem_patch (x : X) : x ∈ (patch (index x)).source := by
  intro j q h he
  subst x
  rfl

/-- The two-chart atlas. -/
def core : ChartedSpaceCore H X where
  atlas := range patch
  chartAt x := patch (index x)
  mem_chart_source := mem_patch
  chart_mem_atlas _ := mem_range_self _
  open_source := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    by_cases h : i = j
    · subst j
      have he : ((patch i).symm.trans (patch i)).source = univ :=
        eq_univ_iff_forall.mpr fun p ↦ ⟨trivial, (patch i).map_target (mem_univ p)⟩
      rw [he]
      exact isOpen_univ
    rw [source_trans h]
    exact (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd.fst continuous_const)
  continuousOn_toFun := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact (smooth_trans i j).continuousOn

/-- The topology generated by both charts. -/
instance : TopologicalSpace X := core.toTopologicalSpace

/-- Both charts are partial homeomorphisms. -/
instance : ChartedSpace H X := core.toChartedSpace

/-- The chart with index `i`. -/
def chart (i : Bool) : OpenPartialHomeomorph X H :=
  core.openPartialHomeomorph (patch i) (mem_range_self i)

/-- The glued space is a smooth manifold. -/
instance : IsManifold 𝓘(ℝ, H) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have aux {g : OpenPartialHomeomorph X H} (hg : g ∈ atlas H X) :
      ∃ i : Bool, g = chart i := by
    obtain ⟨d, hd⟩ := mem_iUnion.mp hg
    obtain ⟨hd', hg'⟩ := mem_iUnion.mp hd
    obtain rfl := mem_singleton_iff.mp hg'
    obtain ⟨i, rfl⟩ := hd'
    exact ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := aux he
  obtain ⟨j, rfl⟩ := aux he'
  exact (smooth_trans i j).mono inter_subset_left

/-- The two parametrizations are continuous on the whole model. -/
theorem continuous_param (i : Bool) : Continuous (param i) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (chart i).continuousAt_symm trivial

/-- Two σ-compact charts suffice. -/
instance : SigmaCompactSpace X := by
  have hu : ⋃ i, range (param i) = univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    exact mem_iUnion.mpr ⟨index x, _, (patch _).left_inv (mem_patch x)⟩
  exact ⟨hu ▸ isSigmaCompact_iUnion _ (fun i ↦ isSigmaCompact_range (continuous_param i))⟩

/-- If a net and its coordinate transforms both converge, the limit still belongs to
the overlap. At zero height the vector reconstructed from the two limits would have
every coordinate equal to one. -/
theorem limit_mem {α : Type*} {l : Filter α} [l.NeBot] {f g : α → H} {p q : H}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 q))
    (he : ∀ᶠ i in l, f i ∈ overlap ∧ g i = switch (f i)) : p ∈ overlap := by
  have hb : p.2.1 * q.2.1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hf.snd_nhds.fst_nhds.mul hg.snd_nhds.fst_nhds) tendsto_const_nhds
      (he.mono fun i hi ↦ by
        suffices (f i).2.1 * (g i).2.1 = 1 from this
        rw [hi.2]
        exact mul_inv_cancel₀ hi.1.2)
  refine ⟨?_, fun he ↦ (by simp [he] at hb)⟩
  intro ht
  let v : c₀₀ := p.2.1 • q.2.2 + q.2.1 • p.2.2
  obtain ⟨k, hk⟩ := (v.2 : ∀ᶠ k in atTop, coord k v = 0).exists
  have hv : Tendsto (fun i ↦ (f i).2.1 • (g i).2.2 + (g i).2.1 • (f i).2.2) l (𝓝 v) :=
    (hf.snd_nhds.fst_nhds.smul hg.snd_nhds.snd_nhds).add
      (hg.snd_nhds.fst_nhds.smul hf.snd_nhds.snd_nhds)
  have hc : Continuous (fun t ↦ cutoff t k) := by
    unfold cutoff
    fun_prop
  have hh : coord k v = cutoff p.1 k := by
    refine tendsto_nhds_unique_of_eventuallyEq (((coord k).continuous.tendsto v).comp hv)
      ((hc.tendsto p.1).comp hf.fst_nhds) ?_
    filter_upwards [he] with i hi
    simp only [Function.comp_apply, hi.2, switch, smul_inv_smul₀ hi.1.2, sub_add_cancel,
      coord_w hi.1.1]
  have h₁ : cutoff p.1 k = 1 := smoothTransition.one_of_one_le (by rw [ht]; norm_num)
  exact zero_ne_one (hk.symm.trans (hh.trans h₁))

/-- The missing limit in the model space prevents any pair of inseparable points. -/
instance : T2Space X := by
  refine t2_iff_nhds.mpr fun {x y} h ↦ ?_
  let i := index x
  let j := index y
  have hx : x ∈ (chart i).source := mem_patch x
  have hy : y ∈ (chart j).source := mem_patch y
  have hxy : x ∈ (chart j).source := by
    by_cases hij : i = j
    · exact hij ▸ hx
    have hm : chart i x ∈ overlap := by
      refine limit_mem (l := 𝓝 x ⊓ 𝓝 y)
        (((chart i).continuousAt hx).tendsto.mono_left inf_le_left)
        (((chart j).continuousAt hy).tendsto.mono_left inf_le_right) ?_
      filter_upwards [mem_inf_of_left ((chart i).open_source.mem_nhds hx),
        mem_inf_of_right ((chart j).open_source.mem_nhds hy)] with z hz hz'
      have hmem : chart i z ∈ overlap := by
        rw [← source_trans hij]
        refine ⟨trivial, ?_⟩
        suffices (chart i).symm (chart i z) ∈ (chart j).source from this
        rwa [(chart i).left_inv hz]
      exact ⟨hmem, (congrArg (chart j) ((chart i).left_inv hz).symm).trans
        (trans_eq hij hmem)⟩
    rw [← source_trans hij] at hm
    have hu : (chart i).symm (chart i x) ∈ (chart j).source := hm.2
    rwa [(chart i).left_inv hx] at hu
  apply (chart j).injOn hxy hy
  exact tendsto_nhds_unique (((chart j).continuousAt hxy).tendsto.mono_left
    (inf_le_left (b := 𝓝 y))) (((chart j).continuousAt hy).tendsto.mono_left inf_le_right)

/-- A positive value at the first origin contradicts negativity off the first chart.
At large fixed reciprocal coordinate all nonzero low heights lie near that origin. -/
theorem no_separator {f : X → ℝ} (hf : Continuous f)
    (hp : ∀ x ∉ (chart true).source, 0 < f x)
    (hn : ∀ x ∉ (chart false).source, f x < 0) : False := by
  have hz : (0 : H) ∉ overlap := fun h ↦ h.1 rfl
  have hp₀ : 0 < f (param false 0) := hp _ fun h ↦
    Bool.false_ne_true (h false 0 hz (dite_eq_right hz))
  have hs := ((hf.comp (continuous_param false)).tendsto 0).eventually (lt_mem_nhds hp₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let b := (ε / 2)⁻¹
  have hb : b ≠ 0 := by unfold b; positivity
  have hb' : |b⁻¹| < ε := by
    unfold b
    rw [inv_inv, abs_of_pos (by positivity)]
    linarith
  have hx : ((0, b, 0) : H) ∉ overlap := fun h ↦ h.1 rfl
  have hn₀ : f (param true (0, b, 0)) < 0 := hn _ fun h ↦
    Ne.symm Bool.false_ne_true (h true _ hx (dite_eq_right hx))
  have hc : Continuous (fun t : ℝ ↦ f (param true (t, b, 0))) :=
    (hf.comp (continuous_param true)).comp (continuous_id.prodMk continuous_const)
  obtain ⟨t, ht, hlt, hneg⟩ := Filter.nonempty_of_mem
    (inter_mem_nhdsWithin (Ioi (0 : ℝ))
      ((gt_mem_nhds hε).and ((hc.tendsto 0).eventually (gt_mem_nhds hn₀))))
  have ht' : 0 < t := ht
  have hm : ((t, b, 0) : H) ∈ overlap := ⟨ht'.ne', hb⟩
  have hdist : switch (t, b, 0) ∈ Metric.ball (0 : H) ε := by
    simp only [Metric.mem_ball, dist_zero_right, switch, smul_zero, sub_zero, Prod.norm_def,
      max_lt_iff, Real.norm_eq_abs, norm_smul, abs_of_pos ht']
    exact ⟨hlt, hb', lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (norm_w t)) hb'⟩
  have he : param false (switch (t, b, 0)) = param true (t, b, 0) := by
    rw [param, dite_eq_left (switch_mem hm), param, dite_eq_left hm]
    rfl
  have hpos : 0 < f (param false (switch (t, b, 0))) := hball hdist
  rw [he] at hpos
  exact hpos.not_ge (le_of_lt hneg)

local notation "F" => ℝ × ℝ
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ, H) 𝓘(ℝ, F))
local notation "P" => X × (ℝ × ℝ)
local notation "K" => (cones (E := H) (PartialEquiv.source (patch true))
  (PartialEquiv.source (patch false)))

/-- Finite dimensionality in `exists_contMDiffSection_mem_timelike` is necessary.
All timelike cones on this smooth σ-compact Hausdorff manifold are nonempty. -/
theorem no_section (n : ℕ∞) :
    ¬ FiniteDimensional ℝ (H × F) ∧ SigmaCompactSpace P ∧ T2Space P ∧
    (∀ p : P, ((K).timelike.cone p : Set (TangentSpace I p)).Nonempty) ∧
    ¬ ∃ V : Cₛ^n⟮I; H × F, (TangentSpace I : P → Type)⟯,
      ∀ p, V p ∈ (K).timelike.cone p := by
  have hn := sectors_nonempty (E := H) _ _ (chart true).open_source (chart false).open_source
    (fun p ↦ (cover p).symm)
  have : IsManifold I ((n : ℕ∞ω) + 1) P := .of_le (n := ∞) (by simp)
  suffices h : ¬ ∃ V : Cₛ^n⟮I; H × F, (TangentSpace I : P → Type)⟯,
      ∀ p, V p ∈ (K).timelike.cone p from
    ⟨fun _ ↦ h (exists_contMDiffSection_mem_timelike (C := K) (n := n)
      (fun _ ↦ isSigmaCompact_univ.of_isClosed_subset isClosed_connectedComponent
        (subset_univ _)) hn), inferInstance, inferInstance, hn, h⟩
  rintro ⟨V, hV⟩
  obtain ⟨f, hf, hp, hm⟩ := separates _ _ V hV
  exact no_separator hf hp hm

end Counterexample.TimelikeDimension
