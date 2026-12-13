/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.HalfSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder

/-!
# Minkowski cones with an extra spatial ray

Use coordinates `(t,x,y)`. The future light cone is given by the unit disk of spatial
covectors. Retaining those with nonpositive first component gives its sum with the
positive `x`-ray. This file computes the order when the widening occurs on the boundary
`t = 0, y ≠ 0` and separates the two accumulation assumptions for compact diamonds.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure
open scoped Manifold Topology

noncomputable section

namespace Counterexample.MinkowskiRay

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => EuclideanHalfSpace 3
local notation "𝓗" => 𝓡∂ 3

/-- Dual description of the closed cone, widened by the positive spatial ray when `w`. -/
def light (w : Prop) (v : V) : Prop :=
  ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → (w → a ≤ 0) → a * v 1 + b * v 2 ≤ v 0

/-- The origin belongs to both closed cones. -/
theorem light_zero (w : Prop) : light w 0 := by
  intro a b _ _
  simp

/-- Adding the ray can only enlarge the cone. -/
theorem light_mono {w w' : Prop} (h : w → w') {v : V} (hv : light w v) : light w' v :=
  fun a b h₁ h₂ ↦ hv a b h₁ (h₂ ∘ h)

/-- The four supporting inequalities common to both cones. -/
theorem bounds {w : Prop} {v : V} (h : light w v) :
    0 ≤ v 0 ∧ -v 1 ≤ v 0 ∧ v 2 ≤ v 0 ∧ -v 2 ≤ v 0 := by
  exact ⟨by simpa using h 0 0 (by norm_num) (by simp),
    by simpa using h (-1) 0 (by norm_num) (by norm_num),
    by simpa using h 0 1 (by norm_num) (by simp),
    by simpa using h 0 (-1) (by norm_num) (by simp)⟩

/-- The functional `2 dt + dx` is strictly positive on nonzero causal vectors. -/
theorem positive {w : Prop} {v : V} (h : light w v) (hne : v ≠ 0) : 0 < 2 * v 0 + v 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := bounds h
  by_contra! hle
  apply hne
  ext i
  fin_cases i <;> simp <;> linarith

/-- The closed cone is an intersection of closed half-spaces. -/
theorem closed_light (w : Prop) : IsClosed {v | light w v} := by
  refine isClosed_of_closure_subset fun v hv a b hab ha ↦ ?_
  have h : IsClosed {u : V | a * u 1 + b * u 2 ≤ u 0} := isClosed_le (by fun_prop) (by fun_prop)
  have hs : {u | light w u} ⊆ {u : V | a * u 1 + b * u 2 ≤ u 0} :=
    fun _ hu ↦ hu a b hab ha
  exact closure_minimal hs h hv

/-- The nonzero part of the future cone. -/
def cone (w : Prop) : ConvexCone ℝ V where
  carrier := {v | light w v ∧ 0 < 2 * v 0 + v 1}
  smul_mem' := fun c hc u hu ↦ by
    obtain ⟨h, hp⟩ := hu
    constructor
    · intro a b hab ha
      simpa only [PiLp.smul_apply, smul_eq_mul, mul_add, mul_left_comm c] using
        mul_le_mul_of_nonneg_left (h a b hab ha) hc.le
    · simp only [PiLp.smul_apply, smul_eq_mul]
      linarith [mul_pos hc hp]
  add_mem' := fun u hu v hv ↦ by
    obtain ⟨hu, hpu⟩ := hu
    obtain ⟨hv, hpv⟩ := hv
    constructor
    · intro a b hab ha
      simp only [PiLp.add_apply]
      linarith [hu a b hab ha, hv a b hab ha]
    · simp only [PiLp.add_apply]
      linarith

/-- The vertex is excluded. -/
theorem blunt (w : Prop) : (cone w).Blunt := by
  intro h
  have hp : 0 < 2 * (0 : V) 0 + (0 : V) 1 := h.2
  simp at hp

/-- Widen the fibres precisely over `S`. -/
def cones (S : Set H) : ConeStructure 𝓗 H where
  cone p := cone (p ∈ S)
  blunt _ := blunt _

/-- The boundary with the line `y = 0` deleted. -/
def edge : Set H := {p | p.val 0 = 0 ∧ p.val 2 ≠ 0}

/-- Tangent velocity controls the same linear functionals of the displacement. -/
theorem displacement {S : Set H} {p q : H} (h : (cones S).CausalLE p q)
    {w : Prop} (hw : ∀ r, (cones S).CausalLE p r → r ∈ S → w) :
    light w (q.val - p.val) := by
  rcases (cones S).causalLE_iff.mp h with rfl | ⟨γ, hγ, rfl, rfl⟩
  · rw [sub_self]
    exact light_zero _
  let C := cones {x | w}
  have hc : C.IsCausalCurveOn γ (Icc 0 1) := by
    refine ⟨hγ.ordConnected, hγ.isLocallyLipschitzCurveOn, ?_⟩
    filter_upwards [hγ.ae_mem_cone, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact ⟨ht.1, light_mono (hw _ (hγ.causalLE_of_mem ht').1) ht.2.1, ht.2.2⟩
  intro a b hab ha
  let L : StrongDual ℝ V :=
    EuclideanSpace.proj 0 - a • EuclideanSpace.proj 1 - b • EuclideanSpace.proj 2
  have hL (v : V) : L v = v 0 - a * v 1 - b * v 2 := rfl
  have hpos (v : V) (hv : light w v) : 0 ≤ L v := by
    rw [hL]
    linarith [hv a b hab ha]
  have hm := hc.monotoneOn_comp HalfSpace.contMDiff_val L (fun x v hv ↦ by
    rw [HalfSpace.mvfderiv_val]
    exact hpos _ hv.1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have he : 0 ≤ L ((γ 1).val - (γ 0).val) := by rw [map_sub]; exact sub_nonneg.mpr hm
  rw [hL] at he
  linarith

/-- A straight segment whose velocity stays in the indicated cones is causal. -/
theorem segment {S : Set H} {p q : H}
    (h : ∀ r : H, r.val 0 = p.val 0 → r.val 2 = p.val 2 → light (r ∈ S) (q.val - p.val))
    (h' : (∀ r : H, light (r ∈ S) (q.val - p.val)) ∨
      (q.val 0 = p.val 0 ∧ q.val 2 = p.val 2)) :
    (cones S).CausalLE p q := by
  by_cases he : q.val - p.val = 0
  · exact (cones S).causalLE_iff.mpr (.inl (EuclideanHalfSpace.ext _ _ (sub_eq_zero.mp he).symm))
  let v := q.val - p.val
  let γ : ℝ → H := fun t ↦ (𝓗).symm (p.val + t • v)
  have ht := (bounds (h p rfl rfl)).1
  have hm (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (p.val + t • v) 0 :=
    add_nonneg p.2 (mul_nonneg ht'.1 ht)
  have hc : (cones S).IsCausalCurveOn γ (Icc 0 1) := by
    refine (HalfSpace.affine ordConnected_Icc hm (S := fun x ↦ (cones S).cone x) ?_).isCausalCurveOn
    intro t ht'
    have hv : light (γ t ∈ S) v := by
      rcases h' with hn | ⟨ht₀, hy⟩
      · exact hn _
      have hf : (γ t).val = p.val + t • v :=
        (𝓗).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hm t ht')
      apply h
      · simp [hf, v, ht₀]
      · simp [hf, v, hy]
    exact ⟨hv, positive hv he⟩
  have h₀ : γ 0 = p := by
    simp only [γ, zero_smul, add_zero]
    exact (𝓗).left_inv p
  have h₁ : γ 1 = q := by
    simp only [γ, one_smul, v, add_sub_cancel]
    exact (𝓗).left_inv q
  exact h₀ ▸ h₁ ▸ (causalPrec_of_isCausalCurveOn hc zero_lt_one).causalLE

/-- At time zero every causal predecessor has the same transverse coordinate. -/
theorem boundary {p q : H} {w : Prop} (h : light w (q.val - p.val)) (hq : q.val 0 = 0) :
    p.val 0 = 0 ∧ p.val 2 = q.val 2 := by
  obtain ⟨ht, _, hy, hz⟩ := bounds h
  simp only [PiLp.sub_apply] at ht hy hz
  constructor <;> linarith [p.2]

/-- At an edge point the entire positive spatial ray is available before entering the
ordinary light cone. No other starting point can use the ray. -/
theorem causalLE_iff {p q : H} :
    (cones edge).CausalLE p q ↔ light (p ∈ edge) (q.val - p.val) := by
  constructor
  · intro h
    refine displacement h fun r hr he ↦ ?_
    have hb := boundary (displacement hr (w := True) (by simp)) he.1
    exact ⟨hb.1, hb.2 ▸ he.2⟩
  intro h
  by_cases hn : light False (q.val - p.val)
  · exact segment (fun _ _ _ ↦ light_mono False.elim hn) (.inl fun _ ↦ light_mono False.elim hn)
  have hp : p ∈ edge := by
    by_contra he
    exact hn (light_mono he h)
  have hx : p.val 1 ≤ q.val 1 := by
    by_contra! hlt
    apply hn
    intro a b hab _
    rcases le_or_gt a 0 with ha | ha
    · exact h a b hab (fun _ ↦ ha)
    have h' := h 0 b (by nlinarith [sq_nonneg a]) (by simp)
    simp only [PiLp.sub_apply] at *
    nlinarith
  let r : H := ⟨!₂[p.val 0, q.val 1, p.val 2], p.2⟩
  have hr : (cones edge).CausalLE p r := by
    refine segment (fun z hz hy a b _ ha ↦ ?_) (.inr ⟨rfl, rfl⟩)
    have hl := ha ⟨hz.trans hp.1, hy ▸ hp.2⟩
    simpa [r] using mul_nonpos_of_nonpos_of_nonneg hl (sub_nonneg.mpr hx)
  have hv : light False (q.val - r.val) := by
    intro a b hab _
    simpa [r] using h 0 b (by nlinarith [sq_nonneg a]) (by simp)
  exact hr.trans (segment (fun _ _ _ ↦ light_mono False.elim hv)
    (.inl fun _ ↦ light_mono False.elim hv))

/-- The subspace topology of the closed half-space is locally compact. -/
local instance locallyCompact : LocallyCompactSpace H := by
  unfold EuclideanHalfSpace
  exact (isClosed_le (continuous_const (y := (0 : ℝ)))
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).locallyCompactSpace

/-- Widening everywhere gives a causally simple comparison order. -/
theorem simple : (cones univ).IsCausallySimple := by
  have iff' (p q : H) :
      (cones univ).CausalLE p q ↔ light True (q.val - p.val) :=
    ⟨fun h ↦ displacement h (by simp), fun h ↦ segment (fun _ _ _ ↦ h) (.inl fun _ ↦ h)⟩
  refine (cones univ).isCausallySimple_iff.mpr ⟨?_, ?_⟩
  · refine (cones univ).isCausal_iff_antisymm.mpr fun p q h k ↦ ?_
    obtain ⟨h₀, h₁, h₂, h₃⟩ := bounds ((iff' p q).mp h)
    obtain ⟨k₀, k₁, _, _⟩ := bounds ((iff' q p).mp k)
    apply EuclideanHalfSpace.ext
    ext i
    simp only [PiLp.sub_apply] at *
    fin_cases i <;> simp <;> linarith
  · simp_rw [iff']
    exact (closed_light True).preimage
      ((HalfSpace.contMDiff_val.continuous.comp continuous_snd).sub
        (HalfSpace.contMDiff_val.continuous.comp continuous_fst))

/-- Strong causality follows by narrowing the comparison cones. -/
theorem strong : (cones edge).IsStronglyCausalOn univ :=
  simple.isStronglyCausalOn.mono_cone fun _ _ h ↦ ⟨light_mono (by simp) h.1, h.2⟩

/-- A diamond splits into two closed pieces. A boundary point in it can use the ray
exactly when the lower endpoint can use it. -/
theorem closed_diamond (p q : H) : IsClosed ((cones edge).diamond p q) := by
  have he : (cones edge).diamond p q =
      {r : H | light (p ∈ edge) (r.val - p.val)} ∩
        ({r : H | light False (q.val - r.val)} ∪
          ({r : H | p ∈ edge ∧ r.val 0 = 0} ∩ {r : H | light True (q.val - r.val)})) := by
    ext r
    rw [mem_diamond, causalLE_iff, causalLE_iff]
    constructor
    · rintro ⟨h, k⟩
      refine ⟨h, ?_⟩
      by_cases hr : r ∈ edge
      · have hb := boundary h hr.1
        exact Or.inr ⟨⟨⟨hb.1, hb.2 ▸ hr.2⟩, hr.1⟩, light_mono (by simp) k⟩
      exact Or.inl (light_mono hr k)
    · rintro ⟨h, k | ⟨⟨hp, ht⟩, k⟩⟩
      · exact ⟨h, light_mono False.elim k⟩
      have hb := boundary h ht
      exact ⟨h, light_mono (fun _ ↦ ⟨ht, hb.2 ▸ hp.2⟩) k⟩
  have hc : Continuous (fun x : H ↦ x.val) := HalfSpace.contMDiff_val.continuous
  rw [he]
  refine ((closed_light _).preimage (hc.sub continuous_const)).inter
    (((closed_light _).preimage (continuous_const.sub hc)).union
      (IsClosed.inter ?_ ((closed_light _).preimage (continuous_const.sub hc))))
  have hp : IsClosed {_r : H | p ∈ edge} := isClosed_const
  exact hp.inter (isClosed_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hc) continuous_const)

/-- The three independent functions `t, t+x, t+y` are order preserving. -/
def coords (p : H) : ℝ × ℝ × ℝ :=
  (p.val 0, p.val 0 + p.val 1, p.val 0 + p.val 2)

/-- A diamond is contained in the inverse image of a compact box. -/
theorem coords_le {p q : H} (h : (cones edge).CausalLE p q) : coords p ≤ coords q := by
  obtain ⟨h₀, h₁, _, h₂⟩ := bounds (causalLE_iff.mp h)
  simp only [PiLp.sub_apply] at *
  unfold coords
  exact ⟨by linarith, by linarith, by linarith⟩

/-- All point diamonds are compact, even those starting at a widened fibre. -/
theorem compact_diamond (p q : H) : IsCompact ((cones edge).diamond p q) := by
  let f : ℝ × ℝ × ℝ → V := fun z ↦ !₂[z.1, z.2.1 - z.1, z.2.2 - z.1]
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hi (r : H) : (𝓗).symm (f (coords r)) = r := by
    have he : f (coords r) = 𝓗 r := by
      ext i
      fin_cases i <;> simp [f, coords]
    rw [he]
    exact (𝓗).left_inv r
  have hc : IsCompact (Icc (coords p) (coords q)) := isCompact_Icc
  refine (hc.image ((𝓗).continuous_symm.comp hf)).of_isClosed_subset
    (closed_diamond p q) ?_
  intro r hr
  obtain ⟨h, k⟩ := (cones edge).mem_diamond.mp hr
  exact ⟨coords r, ⟨coords_le h, coords_le k⟩, hi r⟩

/-- An open double inequality inside the ordinary cone, containing the time axis. -/
theorem time_interior : !₂[1, 0, 0] ∈ interior (cone False : Set V) := by
  have ho : IsOpen {v : V | |v 1| + |v 2| < v 0} := isOpen_lt (by fun_prop) (by fun_prop)
  refine mem_interior.mpr ⟨_, ?_, ho, by simp⟩
  intro v hv
  have ht : |v 1| + |v 2| < v 0 := hv
  refine ⟨fun a b hab _ ↦ ?_, ?_⟩
  · have aux (c d x : ℝ) (h : c ^ 2 + d ^ 2 ≤ 1) : c * x ≤ |x| := by
      have hc : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg d]⟩
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc)
    exact (add_le_add (aux a b _ hab) (aux b a _ (by rwa [add_comm]))).trans ht.le
  · linarith [neg_le_abs (v 1), abs_nonneg (v 1), abs_nonneg (v 2)]

/-- The time direction is timelike even at the boundary. -/
theorem time_timelike (p : H) : !₂[1, 0, 0] ∈ (cones edge).timelike.cone p := by
  let π := Prod.snd ∘ tangentBundleModelSpaceHomeomorph 𝓗
  have ho : IsOpen (π ⁻¹' interior (cone False : Set V)) := isOpen_interior.preimage
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓗).continuous)
  apply (cones edge).mem_timelike_cone.mpr
  refine mem_interior.mpr ⟨π ⁻¹' interior (cone False : Set V), ?_, ho, time_interior⟩
  intro z hz
  have hv : π z ∈ cone False := interior_subset hz
  exact ⟨light_mono False.elim hv.1, hv.2⟩

/-- Every point has a chronological future. -/
theorem future (p : H) : ((cones edge).chronoFuture {p}).Nonempty := by
  let γ : ℝ → H := fun t ↦ (𝓗).symm (p.val + t • !₂[1, 0, 0])
  have ht : (cones edge).IsTimelikeCurveOn γ (Icc 0 1) := by
    rw [isTimelikeCurveOn_iff]
    exact HalfSpace.affine ordConnected_Icc
      (fun t ht ↦ add_nonneg p.2 (mul_nonneg ht.1 zero_le_one)) (fun _ _ ↦ time_timelike _)
  have he : γ 0 = p := by
    simp only [γ, zero_smul, add_zero]
    exact (𝓗).left_inv p
  refine ⟨γ 1, (cones edge).mem_chronoFuture_singleton.mpr ?_⟩
  exact he ▸ chronoLT_of_isTimelikeCurveOn ht zero_lt_one

/-- The order jumps at the missing boundary ray. -/
theorem not_closed : ¬ IsClosed {z : H × H | (cones edge).CausalLE z.1 z.2} := by
  let f : ℝ → ℝ → H := fun x y ↦ ⟨!₂[0, x, y], le_rfl⟩
  have hf (x : ℝ) : Continuous (f x) := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  intro hc
  have h : Ioi (0 : ℝ) ⊆ {y | (cones edge).CausalLE (f 0 y) (f 1 y)} := by
    intro y hy
    refine causalLE_iff.mpr fun a b _ ha ↦ ?_
    have he := ha ⟨rfl, (hy : 0 < y).ne'⟩
    simpa [f] using he
  have he := closure_minimal h (hc.preimage ((hf 0).prodMk (hf 1)))
  rw [closure_Ioi] at he
  have hbad := causalLE_iff.mp (he (mem_Ici.mpr (le_refl (0 : ℝ)))) 1 0 (by norm_num)
    (fun h ↦ (h.2 rfl).elim)
  norm_num [f] at hbad

/-- The past accumulation hypothesis in `isClosed_causalLE_of_isCompact_diamond` is
necessary even under strong causality. -/
theorem not_forall_future :
    ¬ ∀ C : ConeStructure 𝓗 H, C.IsStronglyCausalOn univ → (∀ p q, IsCompact (C.diamond p q)) →
      (∀ x, (C.chronoFuture {x}).Nonempty) → IsClosed {x : H × H | C.CausalLE x.1 x.2} :=
  fun h ↦ not_closed (h _ strong compact_diamond future)

/-- The dual obstruction retains all chronological pasts by reversing time. -/
theorem not_forall_past :
    ¬ ∀ C : ConeStructure 𝓗 H, C.IsStronglyCausalOn univ → (∀ p q, IsCompact (C.diamond p q)) →
      (∀ x, (C.chronoPast {x}).Nonempty) → IsClosed {x : H × H | C.CausalLE x.1 x.2} := by
  intro h
  apply not_closed
  apply (cones edge).isClosed_reverse_causalLE_iff.mp
  refine h _ (isStronglyCausalOn_reverse_iff.mpr strong) (fun p q ↦ ?_) (fun x ↦ ?_)
  · rw [reverse_diamond]
    exact compact_diamond _ _
  · rw [reverse_chronoPast]
    exact future x

/-- The reversed example retains the full past accumulation assumption. -/
theorem reversed_past (p : H) : p ∈ closure ((cones edge).reverse.chronoPast {p}) := by
  rw [reverse_chronoPast]
  obtain ⟨q, hq⟩ := future p
  exact ((cones edge).mem_chronoFuture_singleton.mp hq).mem_closure_chronoFuture

/-- The subspace topology is Hausdorff. -/
local instance hausdorff : T2Space H := by unfold EuclideanHalfSpace; infer_instance

/-- The original example misses past accumulation, the reversed example future
accumulation. Both refute the corresponding global hyperbolicity conclusions. -/
theorem hyperbolicity_fails :
    (¬ ∀ x, x ∈ closure ((cones edge).chronoPast {x})) ∧
    (¬ ∀ x, x ∈ closure ((cones edge).reverse.chronoFuture {x})) ∧
    CompactIccSpace (cones edge).CausalOrder ∧
    CompactIccSpace (cones edge).reverse.CausalOrder ∧
    ¬ (cones edge).IsGloballyHyperbolic ∧ ¬ (cones edge).reverse.IsGloballyHyperbolic := by
  have hn := fun h ↦ not_closed ((cones edge).isClosed_causalLE_of_isCompact_diamond
    compact_diamond future h)
  refine ⟨hn, ?_, (cones edge).compactIccSpace_iff.mpr compact_diamond,
    (cones edge).reverse.compactIccSpace_iff.mpr ?_, fun h ↦ not_closed h.isClosed_causalLE,
    fun h ↦ not_closed ((cones edge).isClosed_reverse_causalLE_iff.mp h.isClosed_causalLE)⟩
  · simpa only [reverse_chronoFuture] using hn
  · intro p q
    rw [reverse_diamond]
    exact compact_diamond _ _

/-- Dropping only the nonempty future in the compact diamond criterion fails for the
reversed example, even with the past accumulation property `reversed_past`. -/
theorem reversed_no_future :
    ¬ ∀ x, ((cones edge).reverse.chronoFuture {x}).Nonempty := by
  intro h
  exact not_closed ((cones edge).isClosed_reverse_causalLE_iff.mp
    ((cones edge).reverse.isClosed_causalLE_of_isCompact_diamond
      ((cones edge).reverse.compactIccSpace_iff.mp hyperbolicity_fails.2.2.2.1) h reversed_past))

end Counterexample.MinkowskiRay
