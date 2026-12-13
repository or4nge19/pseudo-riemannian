/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.MinkowskiRay

/-!
# Chronological inclusions without reflectivity

In three-dimensional Minkowski space adjoin the positive spatial ray on the sheet
`t < 0, y = 0`. The open cones are unchanged. Spatial jumps accumulate at time zero,
but no causal curve from zero can reach the sheet. Under the inclusion equivalence
the two push-up laws imply each other, so their failures cannot be separated.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold Topology

noncomputable section

namespace Counterexample.MinkowskiRay

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "𝓥" => 𝓘(ℝ, V)
local notation "flat" => Manifold.ConeStructure.const (cone False) (blunt False)

/-- The widening is confined to the negative-time half of a plane. -/
def sheet : ConeStructure 𝓥 V where
  cone p := cone (p 0 < 0 ∧ p 2 = 0)
  blunt _ := blunt _

/-- All ordinary Minkowski velocities remain available. -/
theorem flat_le : flat ≤ sheet := fun _ _ h ↦ ⟨light_mono False.elim h.1, h.2⟩

/-- A velocity interior to the widened bundle is already interior to the ordinary bundle.
Move the base point off the sheet, keeping the velocity fixed. -/
theorem sheet_timelike : sheet.timelike = (flat).timelike := by
  refine le_antisymm (fun p v hv ↦ ?_) ((flat).timelike_mono flat_le)
  let e := tangentBundleModelSpaceHomeomorph 𝓥
  let f : ℝ → TangentBundle 𝓥 V := fun y ↦ e.symm (p + y • !₂[0, 0, 1], v)
  have hc : Continuous f := e.symm.continuous.comp
    ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
  have h₀ : f 0 = ⟨p, v⟩ := by
    simp only [f, zero_smul, add_zero]
    rfl
  have hm : f 0 ∈ interior sheet.totalSet := by
    rw [h₀]
    exact sheet.mem_timelike_cone.mp hv
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ interior sheet.totalSet :=
    hc.continuousAt.eventually (isOpen_interior.eventually_mem hm)
  have hex : ∃ t, f t ∈ interior sheet.totalSet ∧ p 2 + t ≠ 0 := by
    by_cases hp : p 2 = 0
    · obtain ⟨t, ht, ht'⟩ := (hn.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨t, ht, by simpa [hp] using (ht' : 0 < t).ne'⟩
    exact ⟨0, hm, by simpa using hp⟩
  obtain ⟨t, ht, hy⟩ := hex
  have he : ¬ ((f t).1 0 < 0 ∧ (f t).1 2 = 0) := by
    rintro ⟨_, h⟩
    have hh : (p + t • !₂[0, 0, 1] : V) 2 = 0 := h
    exact hy (by simpa using hh)
  have hi := sheet.timelike_cone_subset_interior (f t).1
    ((sheet.mem_timelike_cone (v := (f t).2)).mpr ht)
  have hs : (cone ((f t).1 0 < 0 ∧ (f t).1 2 = 0) : Set V) ⊆ (cone False : Set V) :=
    fun _ h ↦ ⟨light_mono he h.1, h.2⟩
  have h : (f t).2 ∈ interior (cone False : Set V) := interior_mono hs hi
  rw [← coe_const_timelike_cone (blunt False) p] at h
  exact h

/-- The sheet adds no timelike journeys. -/
theorem sheet_chronoLT {p q : V} : sheet.ChronoLT p q ↔ (flat).ChronoLT p q := by
  simp only [ChronoLT, isTimelikeCurveOn_iff, sheet_timelike]

/-- Every point has both chronological accumulation properties. -/
theorem accumulation (p : V) :
    p ∈ closure (sheet.chronoFuture {p}) ∧ p ∈ closure (sheet.chronoPast {p}) := by
  have ht : (sheet.timelike.cone p : Set (TangentSpace 𝓥 p)).Nonempty := by
    rw [sheet_timelike, coe_const_timelike_cone]
    exact ⟨_, time_interior⟩
  exact ⟨sheet.mem_closure_chronoFuture_self BoundarylessManifold.isInteriorPoint ht,
    sheet.mem_closure_chronoPast_self BoundarylessManifold.isInteriorPoint ht⟩

/-- The ordinary light cone gives a causally simple order. -/
theorem flat_simple : (flat).IsCausallySimple := by
  have hiff (p q : V) : (flat).CausalLE p q ↔ light False (q - p) := by
    rw [(flat).causalLE_iff]
    constructor
    · rintro (rfl | h)
      · rw [sub_self]
        exact light_zero _
      exact closure_minimal (s := (cone False : Set V)) (fun _ hv ↦ hv.1) (closed_light _)
        (const_sub_mem_closure_of_causalPrec _ h)
    intro h
    by_cases he : q - p = 0
    · exact Or.inl (sub_eq_zero.mp he).symm
    exact Or.inr (const_causalPrec _ ⟨h, positive h he⟩)
  refine (flat).isCausallySimple_iff.mpr ⟨?_, ?_⟩
  · refine (flat).isCausal_iff_antisymm.mpr fun p q h k ↦ ?_
    by_contra he
    have h₁ := positive ((hiff p q).mp h) (sub_ne_zero.mpr (Ne.symm he))
    have h₂ := positive ((hiff q p).mp k) (sub_ne_zero.mpr he)
    simp only [PiLp.sub_apply] at *
    linarith
  · simp_rw [hiff]
    exact (closed_light _).preimage (continuous_snd.sub continuous_fst)

/-- Inclusion of chronological futures agrees with reverse inclusion of pasts. -/
theorem inclusion (p q : V) :
    sheet.chronoFuture {q} ⊆ sheet.chronoFuture {p} ↔
      sheet.chronoPast {p} ⊆ sheet.chronoPast {q} := by
  have hf (x : V) : sheet.chronoFuture {x} = (flat).chronoFuture {x} := by
    ext y
    rw [mem_chronoFuture_singleton, mem_chronoFuture_singleton, sheet_chronoLT]
  have hp (x : V) : sheet.chronoPast {x} = (flat).chronoPast {x} := by
    ext y
    rw [mem_chronoPast_singleton, mem_chronoPast_singleton, sheet_chronoLT]
  have hP := const_isCausallyPlain (blunt False) ⟨_, time_interior⟩
  rw [hf, hf, hp, hp]
  exact ((flat).isReflective_iff_chronoFuture_subset_iff
    (fun _ _ _ h k ↦ h.trans_chronoLT hP k) (fun _ _ _ h k ↦ h.trans_causalLE hP k)
    (fun x ↦ hf x ▸ (accumulation x).1) (fun x ↦ hp x ▸ (accumulation x).2)).mp
      flat_simple.isReflective p q

/-- Time monotonicity keeps causal journeys from the origin outside the widening. -/
theorem future_zero : sheet.causalFuture {0} ⊆ {v | light False v} := by
  intro v hv
  rcases sheet.causalLE_iff.mp (sheet.mem_causalFuture_singleton.mp hv) with
    rfl | ⟨γ, hγ, he, rfl⟩
  · exact light_zero _
  have hm := hγ.monotoneOn_comp (contMDiff_id (I := 𝓥)) (EuclideanSpace.proj 0)
    (fun p u hu ↦ by
      rw [mvfderiv_eq_fderiv, fderiv_id]
      exact (bounds hu.1).1)
  have hc : (flat).IsCausalCurveOn γ (Icc 0 1) := by
    refine ⟨hγ.ordConnected, hγ.isLocallyLipschitzCurveOn, ?_⟩
    filter_upwards [hγ.ae_mem_cone, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht ht'
    have h : (γ 0) 0 ≤ (γ t) 0 := hm (left_mem_Icc.mpr zero_le_one) ht' ht'.1
    rw [he] at h
    exact ⟨ht.1, light_mono (fun k ↦ k.1.not_ge h) ht.2.1, ht.2.2⟩
  have h := const_sub_mem_closure_of_causalPrec (blunt False)
    (causalPrec_of_isCausalCurveOn hc zero_lt_one)
  rw [he, sub_zero] at h
  exact closure_minimal (s := (cone False : Set V)) (fun _ hv ↦ hv.1) (closed_light _) h

/-- The inclusion equivalence and both accumulation properties do not imply reflectivity
without push-up. The spatial jump at time zero is a limit of jumps at negative times. -/
theorem not_reflective : ¬ sheet.IsReflective := by
  intro hr
  let f : ℝ → ℝ → V := fun x t ↦ !₂[t, x, 0]
  have hf (x : ℝ) : Continuous (f x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hsub : Iio (0 : ℝ) ⊆
      {t | (f 0 t, f 1 t) ∈ closure {z : V × V | sheet.CausalLE z.1 z.2}} := by
    intro t ht
    let γ : ℝ → V := fun x ↦ f 0 t + x • !₂[0, 1, 0]
    have hc : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have h : sheet.CausalPrec (γ 0) (γ 1) := by
      refine causalPrec_of_contMDiff zero_lt_one hc.contMDiff fun x _ ↦ ?_
      rw [velocity_model_space]
      have hd : HasDerivAt γ !₂[0, 1, 0] x := by
        simpa only [one_smul, id_eq] using
          ((hasDerivAt_id x).smul_const (!₂[0, 1, 0] : V)).const_add (f 0 t)
      rw [hd.deriv]
      suffices !₂[0, 1, 0] ∈ cone ((γ x) 0 < 0 ∧ (γ x) 2 = 0) from this
      refine ⟨fun a b _ ha ↦ ?_, by norm_num⟩
      simpa using ha ⟨by simpa [γ, f] using (ht : t < 0), by simp [γ, f]⟩
    have h₁ : γ 1 = f 1 t := by ext i; fin_cases i <;> simp [γ, f]
    have h₀ : γ 0 = f 0 t := by simp [γ]
    rw [h₀, h₁] at h
    exact subset_closure h.causalLE
  have hh := closure_minimal hsub (isClosed_closure.preimage ((hf 0).prodMk (hf 1)))
  rw [closure_Iio] at hh
  have h₀ : f 0 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have h := hr.mem_closure_causalFuture (p := f 0 0) (q := f 1 0)
    (hh (mem_Iic.mpr (le_refl (0 : ℝ))))
  rw [h₀] at h
  have hb := closure_minimal future_zero (closed_light False) h 1 0 (by norm_num) False.elim
  norm_num [f] at hb

/-- Under the chronological inclusion equivalence the two push-up laws are equivalent,
so it is impossible to retain just one in a falsifier of the reverse implication. -/
theorem pushUp_iff {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold I 1 M] {C : ConeStructure I M}
    (h : ∀ p q, C.chronoFuture {q} ⊆ C.chronoFuture {p} ↔
      C.chronoPast {p} ⊆ C.chronoPast {q}) :
    (∀ ⦃a b c⦄, C.CausalLE a b → C.ChronoLT b c → C.ChronoLT a c) ↔
      ∀ ⦃a b c⦄, C.ChronoLT a b → C.CausalLE b c → C.ChronoLT a c := by
  constructor
  · intro hup a b c hab hbc
    have hs : C.chronoFuture {c} ⊆ C.chronoFuture {b} := fun _ hx ↦
      C.mem_chronoFuture_singleton.mpr (hup hbc (C.mem_chronoFuture_singleton.mp hx))
    exact C.mem_chronoPast_singleton.mp ((h b c).mp hs (C.mem_chronoPast_singleton.mpr hab))
  · intro hup a b c hab hbc
    have hs : C.chronoPast {a} ⊆ C.chronoPast {b} := fun _ hx ↦
      C.mem_chronoPast_singleton.mpr (hup (C.mem_chronoPast_singleton.mp hx) hab)
    exact C.mem_chronoFuture_singleton.mp ((h a b).mpr hs (C.mem_chronoFuture_singleton.mpr hbc))

/-- Both push-up laws fail on the sheet, despite both accumulation properties. -/
theorem no_pushUp :
    (¬ ∀ ⦃a b c⦄, sheet.CausalLE a b → sheet.ChronoLT b c → sheet.ChronoLT a c) ∧
    (¬ ∀ ⦃a b c⦄, sheet.ChronoLT a b → sheet.CausalLE b c → sheet.ChronoLT a c) := by
  rw [← pushUp_iff inclusion, and_self]
  intro h
  exact not_reflective ((sheet.isReflective_iff_chronoFuture_subset_iff h
    ((pushUp_iff inclusion).mp h) (fun p ↦ (accumulation p).1)
    (fun p ↦ (accumulation p).2)).mpr inclusion)

end Counterexample.MinkowskiRay
