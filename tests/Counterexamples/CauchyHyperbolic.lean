/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.LimitCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CauchyHyperbolic

/-!
# The hypotheses of global hyperbolicity from a Cauchy hypersurface are forced

Each falsifier gives a datum on the plane (time first) meeting every hypothesis of a theorem but
one, on which the conclusion fails; the theorem is applied and the remaining hypothesis refuted.
For the theorems of `PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CauchyHyperbolic` the
datum is a cone structure that is not globally hyperbolic.

On a constant cone structure inside Minkowski's cone `|x| ≤ t`, time strictly increases along
causal curves and bounds their chords, so a future (past) inextendible causal curve reaches
arbitrarily late (early) times (`exists_lt_fst`, `exists_fst_lt`): the time slices meet every
inextendible causal curve at exactly one parameter.

**Closed cones.** Minkowski's open cone `|x| < t` is causally plain, every point has a nonempty
chronological past and future, and the slice `t = 0` meets every inextendible causal curve at
exactly one parameter; the emerald of `(0, 0)` and the segment `{1} × [0, 1]` contains
`(1, 1 - 1 / (n + 1))` and not its limit `(1, 1)`, so it is not compact
(`openMinkowski_not_isGloballyHyperbolic`). Closedness of the cones is forced in
`ConeStructure.isGloballyHyperbolic_of_no_inextendible_pair`,
`ConeStructure.isGloballyHyperbolic_of_forall_existsUnique` and
`ConeStructure.IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty`.

**Causal plainness.** The *bubbles* cone structure has Minkowski's cone off the lines `t = 0` and
`t = 1`, and the wider cones `t' ≥ max(0, -x')` on `t = 0` and `t' ≥ max(0, x')` on `t = 1`: it is
proper, and its timelike vectors lie in Minkowski's cone, so every time slice is a Cauchy
hypersurface. Along `t = 0` causal curves move right and along `t = 1` left, so the diamond of
`(-1, 0)` and `(2, 0)` contains every `(0, R)`, `R ≥ 0`, and is not compact
(`bubbles_not_isGloballyHyperbolic`): plainness is forced in
`ConeStructure.IsCauchyHypersurface.isGloballyHyperbolic` (`bubbles_not_isCausallyPlain`). A
continuous example is the `√|t|` cylinder `x ∈ ℝ/ℤ`, `x' ≥ 0`, `t' ≥ √|t| x'`, whose line
`t = 0` is a closed causal curve (`Counterexample.SqrtCylinder.not_isCausal`).

**Compactness of the source.** Minkowski's plane is globally hyperbolic
(`minkowski_isGloballyHyperbolic_of_slice`), so `J` is closed; the causal future of the closed
hyperbola `t x + x² = 1`, `x > 0`, contains `(1 / (n + 1), 0)` and not the origin
(`not_isCompact_hyperbola`): compactness is forced in
`ConeStructure.isClosed_causalFuture_of_isClosed`.

## Main statements

* `Counterexample.CauchyHyperbolic.exists_lt_fst`, `exists_fst_lt`: inextendible causal curves of
  constant cones inside Minkowski's reach every time.
* `Counterexample.CauchyHyperbolic.openMinkowski_forall_existsUnique`,
  `openMinkowski_isCausallyPlain`, `openMinkowski_chronoPast_chronoFuture_nonempty`,
  `openMinkowski_not_isGloballyHyperbolic`, `not_isClosedConeBundle_of_forall_existsUnique`,
  `not_isClosedConeBundle_of_isCauchyHypersurface`: closedness of the cones is forced.
* `Counterexample.CauchyHyperbolic.bubbles_isProper`, `bubbles_isCauchyHypersurface_slice`,
  `bubbles_not_isGloballyHyperbolic`, `bubbles_not_isCausallyPlain`: causal plainness is forced.
* `Counterexample.CauchyHyperbolic.minkowski_isGloballyHyperbolic_of_slice`,
  `not_isClosed_causalFuture_hyperbola`, `not_isCompact_hyperbola`: compactness of the source is
  forced in closed causal futures.
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Manifold.ConeStructure CausalEngineTest
  Counterexample.LimitCurve
open scoped Manifold Topology

noncomputable section

namespace Counterexample.CauchyHyperbolic

/-! ### Constant cones inside Minkowski's -/

section Const

variable {K : ConvexCone ℝ (ℝ × ℝ)} (hK : K.Blunt) (hKm : ∀ v ∈ K, |v.2| ≤ v.1)
include hK hKm

/-- A vector of a blunt cone inside Minkowski's has positive time component. -/
theorem fst_pos {v : ℝ × ℝ} (hv : v ∈ K) : 0 < v.1 := by
  by_contra h
  push Not at h
  have h2 : v.2 = 0 := abs_nonpos_iff.1 ((hKm v hv).trans h)
  have h1 : v.1 = 0 := le_antisymm h ((abs_nonneg _).trans (hKm v hv))
  have he : v = 0 := Prod.ext h1 h2
  exact hK (he ▸ hv)

/-- Time strictly increases along a causal curve. -/
theorem fst_lt {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsCausalCurveOn γ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : (γ a).1 < (γ b).1 :=
  lt_of_isCausalCurveOn hK (l := ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ hv ↦ fst_pos hK hKm hv) hab
    (hγ.mono (hγ.ordConnected.out ha hb) ordConnected_Icc)

/-- A future inextendible causal curve reaches arbitrarily late times: otherwise its time is
bounded and increasing, it bounds the chords, and the curve has a future endpoint. -/
theorem exists_lt_fst {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsCausalCurveOn γ s)
    (hi : IsFutureInextendibleOn γ s) (c : ℝ) : ∃ t ∈ s, c < (γ t).1 := by
  by_contra hc
  push Not at hc
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨t₀, ht₀⟩⟩
  have hchord : ∀ u v : s, u ≤ v → ‖γ v - γ u‖ ≤ (γ v).1 - (γ u).1 := fun u v h ↦
    norm_sub_le_of_isCausalCurveOn hK hKm h (hγ.mono (hγ.ordConnected.out u.2 v.2) ordConnected_Icc)
  have hmono : Monotone fun u : s ↦ (γ u).1 := fun u v h ↦
    sub_nonneg.1 ((norm_nonneg _).trans (hchord u v h))
  have hbdd : BddAbove (range fun u : s ↦ (γ u).1) := ⟨c, by rintro _ ⟨u, rfl⟩; exact hc u u.2⟩
  have hcauchy : CauchySeq fun u : s ↦ γ u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (tendsto_atTop_ciSup hmono hbdd).cauchySeq ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm]
    exact (hchord N n hn).trans_lt ((le_abs_self _).trans_lt h)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact hi x trivial hx

/-- A past inextendible causal curve comes from arbitrarily early times. -/
theorem exists_fst_lt {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : (const K hK).IsCausalCurveOn γ s)
    (hi : IsPastInextendibleOn γ s) (c : ℝ) : ∃ t ∈ s, (γ t).1 < c := by
  by_contra hc
  push Not at hc
  obtain ⟨t₀, ht₀⟩ := IsPastInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨t₀, ht₀⟩⟩
  have hchord : ∀ u v : s, u ≤ v → ‖γ v - γ u‖ ≤ (γ v).1 - (γ u).1 := fun u v h ↦
    norm_sub_le_of_isCausalCurveOn hK hKm h (hγ.mono (hγ.ordConnected.out u.2 v.2) ordConnected_Icc)
  have hmono : Monotone fun u : s ↦ (γ u).1 := fun u v h ↦
    sub_nonneg.1 ((norm_nonneg _).trans (hchord u v h))
  have hbdd : BddBelow (range fun u : s ↦ (γ u).1) := ⟨c, by rintro _ ⟨u, rfl⟩; exact hc u u.2⟩
  have hT := tendsto_atBot_ciInf hmono hbdd
  have hcauchy : Cauchy (map (fun u : s ↦ γ u) atBot) := by
    refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 hT) (ε / 2) (half_pos hε))
    refine ⟨(fun u : s ↦ γ u) '' Iic N, image_mem_map (Iic_mem_atBot N), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hu' := hN u hu
    have hv' := hN v hv
    rw [Real.dist_eq, abs_lt] at hu' hv'
    rw [dist_eq_norm]
    rcases le_total u v with huv | hvu
    · rw [norm_sub_rev]
      exact (hchord u v huv).trans_lt (by linarith [hu'.1, hu'.2, hv'.1, hv'.2])
    · exact (hchord v u hvu).trans_lt (by linarith [hu'.1, hu'.2, hv'.1, hv'.2])
  obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
  exact hi x trivial hx

/-- The time slice `t = c` meets every inextendible causal curve at exactly one parameter. -/
theorem forall_existsUnique_slice (c : ℝ) :
    ∀ γ : ℝ → ℝ × ℝ, ∀ s : Set ℝ, (const K hK).IsCausalCurveOn γ s →
      IsPastInextendibleOn γ s → IsFutureInextendibleOn γ s →
        ∃! t, t ∈ s ∧ γ t ∈ {p : ℝ × ℝ | p.1 = c} := by
  intro γ s hγ hp hf
  obtain ⟨a, ha, hac⟩ := exists_fst_lt hK hKm hγ hp c
  obtain ⟨b, hb, hcb⟩ := exists_lt_fst hK hKm hγ hf c
  have hab : a ≤ b := not_lt.1 fun h ↦ (fst_lt hK hKm hγ hb ha h).not_gt (hac.trans hcb)
  obtain ⟨m, hm, hmc⟩ := intermediate_value_Icc hab ((continuous_fst.comp_continuousOn
    (hγ.continuousOn.mono (hγ.ordConnected.out ha hb)))) ⟨hac.le, hcb.le⟩
  refine ⟨m, ⟨hγ.ordConnected.out ha hb hm, hmc⟩, fun t ⟨hts, htc⟩ ↦ ?_⟩
  rcases lt_trichotomy t m with h | h | h
  · exact absurd (htc.trans hmc.symm) (fst_lt hK hKm hγ hts (hγ.ordConnected.out ha hb hm) h).ne
  · exact h
  · exact absurd (hmc.trans htc.symm) (fst_lt hK hKm hγ (hγ.ordConnected.out ha hb hm) hts h).ne

end Const

/-- A segment whose direction lies in the cones along it is causal. -/
theorem causalPrec_of_forall_mem {C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, q - p ∈ C.cone (p + t • (q - p))) : C.CausalPrec p q := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have h := causalPrec_of_contMDiff (C := C) zero_lt_one (γ := fun t ↦ p + t • (q - p))
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff fun t ht ↦ by
      rw [velocity_model_space, (hd t).deriv]
      exact hv t ht
  simpa using h

/-! ### Closedness of the cones is forced -/

/-- The time slices of Minkowski's open cone meet every inextendible causal curve at exactly one
parameter. -/
theorem openMinkowski_forall_existsUnique (c : ℝ) :
    ∀ γ : ℝ → ℝ × ℝ, ∀ s : Set ℝ, openMinkowski.IsCausalCurveOn γ s →
      IsPastInextendibleOn γ s → IsFutureInextendibleOn γ s →
        ∃! t, t ∈ s ∧ γ t ∈ {p : ℝ × ℝ | p.1 = c} :=
  forall_existsUnique_slice openMinkowskiCone_blunt (fun _ ↦ le_of_mem_openMinkowskiCone) c

/-- Minkowski's open cone is open. -/
theorem isOpen_openMinkowskiCone : IsOpen (openMinkowskiCone : Set (ℝ × ℝ)) :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst

/-- Every point of Minkowski's open cone structure has a nonempty chronological past and
future. -/
theorem openMinkowski_chronoPast_chronoFuture_nonempty (p : ℝ × ℝ) :
    (openMinkowski.chronoPast {p}).Nonempty ∧ (openMinkowski.chronoFuture {p}).Nonempty := by
  have h : ∀ x : ℝ × ℝ, openMinkowski.ChronoLT x (x + (1, 0)) := fun x ↦
    const_chronoLT _ (by
      rw [add_sub_cancel_left, isOpen_openMinkowskiCone.interior_eq]
      norm_num [openMinkowskiCone])
  refine ⟨⟨p - (1, 0), openMinkowski.mem_chronoPast_singleton.2 ?_⟩,
    ⟨p + (1, 0), openMinkowski.mem_chronoFuture_singleton.2 (h p)⟩⟩
  have h' := h (p - (1, 0))
  rwa [sub_add_cancel] at h'

/-- **Minkowski's open cone structure is causally plain**: a causal curve of the open cone ends in
the open cone of its start, which is its chronological future. -/
theorem openMinkowski_isCausallyPlain : openMinkowski.IsCausallyPlain := by
  have hchrono : ∀ p q : ℝ × ℝ, openMinkowski.CausalPrec p q → openMinkowski.ChronoLT p q := by
    rintro p q ⟨γ, hγ, rfl, rfl⟩
    have h₁ := lt_of_isCausalCurveOn openMinkowskiCone_blunt
      (l := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun _ hv ↦ sub_pos_of_mem_openMinkowskiCone hv) zero_lt_one hγ
    have h₂ := lt_of_isCausalCurveOn openMinkowskiCone_blunt
      (l := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun v hv ↦ by
        have hv' : |v.2| < v.1 := hv
        simp only [add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
        linarith [neg_abs_le v.2])
      zero_lt_one hγ
    refine const_chronoLT _ ?_
    rw [isOpen_openMinkowskiCone.interior_eq]
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h₁ h₂
    have h : |(γ 1 - γ 0).2| < (γ 1 - γ 0).1 := by
      rw [Prod.fst_sub, Prod.snd_sub, abs_lt]
      constructor <;> linarith
    exact h
  exact ⟨fun p q h ↦ subset_closure (openMinkowski.mem_chronoFuture_singleton.2 (hchrono p q h)),
    fun p q h ↦ subset_closure (openMinkowski.mem_chronoPast_singleton.2 (hchrono p q h))⟩

/-- **Minkowski's open cone structure is not globally hyperbolic**: the emerald of `(0, 0)` and
the segment `{1} × [0, 1]` contains the points `(1, 1 - 1 / (n + 1))` and not their limit
`(1, 1)`. -/
theorem openMinkowski_not_isGloballyHyperbolic : ¬ openMinkowski.IsGloballyHyperbolic := by
  intro h
  have hK : IsCompact (({1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  have hE := (h.isCompact_causalFuture_inter_causalPast
    (isCompact_singleton (x := (0 : ℝ × ℝ))) hK).isClosed
  have hmem : ∀ n : ℕ, seg (1, 1 - 1 / ((n : ℝ) + 1)) 1 ∈
      openMinkowski.causalFuture {0} ∩ openMinkowski.causalPast (({1} : Set ℝ) ×ˢ Icc 0 1) := by
    intro n
    have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
    refine ⟨openMinkowski.mem_causalFuture_singleton.2 ?_, openMinkowski.subset_causalPast _ ?_⟩
    · have hc := (isCausalPath_seg openMinkowskiCone_blunt (dir_mem_openMinkowskiCone n)).causalPrec
      rw [seg_zero] at hc
      exact hc.causalLE
    · simp only [seg_one]
      exact ⟨rfl, by linarith, by linarith⟩
  have hlim := hE.mem_of_tendsto tendsto_dir (Eventually.of_forall hmem)
  obtain ⟨Γ, hΓ, h0, h1⟩ := openMinkowski.causalPrec_iff_exists_isCausalPath.1
    (((causalLE_iff _).1 (openMinkowski.mem_causalFuture_singleton.1 hlim.1)).resolve_left (by
      simp [Prod.ext_iff]))
  exact not_isCausalPath_openMinkowski hΓ h0 h1

/-- **Closedness of the cones is forced in `isGloballyHyperbolic_of_forall_existsUnique`** (and so
in `isGloballyHyperbolic_of_no_inextendible_pair`). -/
theorem not_isClosedConeBundle_of_forall_existsUnique : ¬ openMinkowski.IsClosedConeBundle :=
  fun hc ↦ openMinkowski_not_isGloballyHyperbolic (isGloballyHyperbolic_of_forall_existsUnique hc
    openMinkowski_chronoPast_chronoFuture_nonempty (openMinkowski_forall_existsUnique 0))

/-- **Closedness of the cones is forced in
`IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty`**. -/
theorem not_isClosedConeBundle_of_isCauchyHypersurface : ¬ openMinkowski.IsClosedConeBundle :=
  fun hc ↦ openMinkowski_not_isGloballyHyperbolic
    (IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty
      (isCauchyHypersurface_of_forall_existsUnique (openMinkowski_forall_existsUnique 0)) hc
      openMinkowski_chronoPast_chronoFuture_nonempty openMinkowski_isCausallyPlain)

/-! ### Causal plainness is forced -/

/-- The wedge `0 ≤ t' + a x'`, `0 ≤ t' + b x'`, `a ≠ b`, without `0`. -/
def wedge (a b : ℝ) (hab : a ≠ b) : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 ≤ v.1 + a * v.2 ∧ 0 ≤ v.1 + b * v.2 ∧ v ≠ 0}
  smul_mem' c hc v hv := by
    refine ⟨?_, ?_, smul_ne_zero hc.ne' hv.2.2⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · nlinarith [mul_nonneg hc.le hv.1]
    · nlinarith [mul_nonneg hc.le hv.2.1]
  add_mem' v hv w hw := by
    refine ⟨?_, ?_, fun h ↦ hv.2.2 ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [hv.1, hw.1]
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [hv.2.1, hw.2.1]
    have h1 : w.1 = -v.1 := by
      linarith [congrArg Prod.fst h, Prod.fst_add v w, Prod.fst_zero (M := ℝ) (N := ℝ)]
    have h2 : w.2 = -v.2 := by
      linarith [congrArg Prod.snd h, Prod.snd_add v w, Prod.snd_zero (M := ℝ) (N := ℝ)]
    have ha := hw.1
    have hb := hw.2.1
    rw [h1, h2] at ha hb
    have ha' : v.1 + a * v.2 = 0 := by linarith [hv.1, mul_neg a v.2]
    have hb' : v.1 + b * v.2 = 0 := by linarith [hv.2.1, mul_neg b v.2]
    have hv2 : v.2 = 0 :=
      (mul_eq_zero.1 (by linarith : (a - b) * v.2 = 0)).resolve_left (sub_ne_zero.2 hab)
    rw [hv2, mul_zero, add_zero] at ha'
    exact Prod.ext ha' hv2

theorem mem_wedge {a b : ℝ} {hab : a ≠ b} {v : ℝ × ℝ} :
    v ∈ wedge a b hab ↔ 0 ≤ v.1 + a * v.2 ∧ 0 ≤ v.1 + b * v.2 ∧ v ≠ 0 :=
  Iff.rfl

theorem wedge_blunt (a b : ℝ) (hab : a ≠ b) : (wedge a b hab).Blunt := fun h ↦ h.2.2 rfl

/-- Minkowski's cone `|x'| ≤ t'`, without `0`. -/
abbrev mink : ConvexCone ℝ (ℝ × ℝ) := wedge (-1) 1 (by norm_num)

theorem abs_le_of_mem_mink {v : ℝ × ℝ} (hv : v ∈ mink) : |v.2| ≤ v.1 :=
  abs_le.2 ⟨by linarith [hv.2.1], by linarith [hv.1]⟩

/-- The cones of the bubbles: Minkowski's off `t = 0` and `t = 1`, and the wider `t' ≥ max(0, -x')`
at `t = 0` and `t' ≥ max(0, x')` at `t = 1`. -/
def bubbleCone (t : ℝ) : ConvexCone ℝ (ℝ × ℝ) :=
  if t = 0 then wedge 0 1 (by norm_num) else if t = 1 then wedge (-1) 0 (by norm_num) else mink

theorem bubbleCone_zero : bubbleCone 0 = wedge 0 1 (by norm_num) := by
  simp [bubbleCone]

theorem bubbleCone_one : bubbleCone 1 = wedge (-1) 0 (by norm_num) := by
  simp [bubbleCone]

theorem bubbleCone_of_ne {t : ℝ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) : bubbleCone t = mink := by
  simp [bubbleCone, h₀, h₁]

theorem mink_le_bubbleCone (t : ℝ) : mink ≤ bubbleCone t := by
  intro v hv
  rw [bubbleCone]
  split_ifs
  · exact ⟨by linarith [hv.1, hv.2.1], by linarith [hv.2.1], hv.2.2⟩
  · exact ⟨hv.1, by linarith [hv.1, hv.2.1], hv.2.2⟩
  · exact hv

/-- The bubbles cone structure on the plane. -/
def bubbles : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone p := bubbleCone p.1
  blunt p := by
    rw [bubbleCone]
    split_ifs <;> exact wedge_blunt _ _ _

theorem bubbles_cone (p : ℝ × ℝ) : bubbles.cone p = bubbleCone p.1 := rfl

theorem const_mink_le_bubbles : const mink (wedge_blunt _ _ _) ≤ bubbles :=
  ConeStructure.le_def.2 fun p ↦ mink_le_bubbleCone p.1

/-- The timelike vectors of the bubbles lie in Minkowski's cone: a tangent vector interior to the
cone bundle at a point of `t = 0` or `t = 1` lies in the cones at nearby times. -/
theorem bubbles_timelike_le : bubbles.timelike ≤ const mink (wedge_blunt _ _ _) := by
  refine ConeStructure.le_def.2 fun p v hv ↦ ?_
  set e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)
  have hx : ((p, v) : (ℝ × ℝ) × (ℝ × ℝ)) = e ⟨p, v⟩ := rfl
  have hn : e.symm ⁻¹' bubbles.totalSet ∈ 𝓝 ((p, v) : (ℝ × ℝ) × (ℝ × ℝ)) := by
    rw [hx]
    refine e.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [e.symm_apply_apply]
    exact mem_interior_iff_mem_nhds.1 (bubbles.mem_timelike_cone.1 hv)
  have hc : Tendsto (fun ε : ℝ ↦ ((p + (ε, 0), v) : (ℝ × ℝ) × (ℝ × ℝ))) (𝓝 0)
      (𝓝 ((p, v) : (ℝ × ℝ) × (ℝ × ℝ))) := by
    have h := (by fun_prop : Continuous fun ε : ℝ ↦
      ((p + (ε, (0 : ℝ)), (v : ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ))).tendsto 0
    simpa only [Prod.mk_zero_zero, add_zero] using h
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((p + (ε, 0), v) : (ℝ × ℝ) × (ℝ × ℝ)) ∈
      e.symm ⁻¹' bubbles.totalSet := (hc.mono_left nhdsWithin_le_nhds) hn
  have hne : ∀ c : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≠ c := by
    intro c
    rcases le_or_gt c 0 with hc0 | hc0
    · filter_upwards [self_mem_nhdsWithin] with ε hε using (hc0.trans_lt hε).ne'
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc0)] with ε hε using hε.ne
  obtain ⟨ε, hε, hε₀, hε₁⟩ := (hev.and ((hne (-p.1)).and (hne (1 - p.1)))).exists
  have hv' : v ∈ bubbleCone (p + ((ε, 0) : ℝ × ℝ)).1 := hε
  rw [Prod.fst_add] at hv'
  dsimp only at hv'
  rwa [bubbleCone_of_ne (fun h ↦ hε₀ (by linarith)) (fun h ↦ hε₁ (by linarith))] at hv'

/-- **The bubbles are a proper cone structure.** -/
theorem bubbles_isProper : bubbles.IsProper where
  isClosedConeBundle := by
    have h : bubbles.totalSet ∪ {v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | v.2 = 0} =
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹' {w : (ℝ × ℝ) × (ℝ × ℝ) |
          (0 ≤ w.2.1 + -1 * w.2.2 ∧ 0 ≤ w.2.1 + 1 * w.2.2) ∨
          (w.1.1 = 0 ∧ 0 ≤ w.2.1 + 0 * w.2.2 ∧ 0 ≤ w.2.1 + 1 * w.2.2) ∨
          (w.1.1 = 1 ∧ 0 ≤ w.2.1 + -1 * w.2.2 ∧ 0 ≤ w.2.1 + 0 * w.2.2)} := by
      ext ⟨x, w⟩
      have e : (⟨x, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈
          tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹' {w : (ℝ × ℝ) × (ℝ × ℝ) |
            (0 ≤ w.2.1 + -1 * w.2.2 ∧ 0 ≤ w.2.1 + 1 * w.2.2) ∨
            (w.1.1 = 0 ∧ 0 ≤ w.2.1 + 0 * w.2.2 ∧ 0 ≤ w.2.1 + 1 * w.2.2) ∨
            (w.1.1 = 1 ∧ 0 ≤ w.2.1 + -1 * w.2.2 ∧ 0 ≤ w.2.1 + 0 * w.2.2)} ↔
          (0 ≤ (w : ℝ × ℝ).1 + -1 * (w : ℝ × ℝ).2 ∧ 0 ≤ (w : ℝ × ℝ).1 + 1 * (w : ℝ × ℝ).2) ∨
          (x.1 = 0 ∧ 0 ≤ (w : ℝ × ℝ).1 + 0 * (w : ℝ × ℝ).2 ∧
            0 ≤ (w : ℝ × ℝ).1 + 1 * (w : ℝ × ℝ).2) ∨
          (x.1 = 1 ∧ 0 ≤ (w : ℝ × ℝ).1 + -1 * (w : ℝ × ℝ).2 ∧
            0 ≤ (w : ℝ × ℝ).1 + 0 * (w : ℝ × ℝ).2) := Iff.rfl
      rw [e]
      constructor
      · rintro (hw | hw)
        · have hw' : (w : ℝ × ℝ) ∈ bubbleCone x.1 := hw
          rw [bubbleCone] at hw'
          split_ifs at hw' with h0 h1
          · exact Or.inr (Or.inl ⟨h0, hw'.1, hw'.2.1⟩)
          · exact Or.inr (Or.inr ⟨h1, hw'.1, hw'.2.1⟩)
          · exact Or.inl ⟨hw'.1, hw'.2.1⟩
        · have hw' : (w : ℝ × ℝ) = 0 := hw
          have h1 : (w : ℝ × ℝ).1 = 0 := (congrArg Prod.fst hw').trans Prod.fst_zero
          have h2 : (w : ℝ × ℝ).2 = 0 := (congrArg Prod.snd hw').trans Prod.snd_zero
          exact Or.inl ⟨by rw [h1, h2]; norm_num, by rw [h1, h2]; norm_num⟩
      · intro hw
        by_cases h0 : (w : ℝ × ℝ) = 0
        · exact Or.inr h0
        refine Or.inl ?_
        rcases hw with hw | ⟨hx, hw⟩ | ⟨hx, hw⟩
        · exact mink_le_bubbleCone x.1 ⟨hw.1, hw.2, h0⟩
        · have hb : (w : ℝ × ℝ) ∈ bubbleCone x.1 := by
            rw [hx, bubbleCone_zero]
            exact ⟨hw.1, hw.2, h0⟩
          exact hb
        · have hb : (w : ℝ × ℝ) ∈ bubbleCone x.1 := by
            rw [hx, bubbleCone_one]
            exact ⟨hw.1, hw.2, h0⟩
          exact hb
    rw [IsClosedConeBundle, h]
    refine IsClosed.preimage (tangentBundleModelSpaceHomeomorph _).continuous ?_
    have hle : ∀ a : ℝ, IsClosed {w : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ w.2.1 + a * w.2.2} := fun a ↦
      isClosed_le continuous_const (by fun_prop)
    have heq : ∀ c : ℝ, IsClosed {w : (ℝ × ℝ) × (ℝ × ℝ) | w.1.1 = c} := fun c ↦
      isClosed_eq (by fun_prop) continuous_const
    exact ((hle (-1)).inter (hle 1)).union (((heq 0).inter ((hle 0).inter (hle 1))).union
      ((heq 1).inter ((hle (-1)).inter (hle 0))))
  nonempty_timelike p := by
    refine ⟨((1 : ℝ), (0 : ℝ)), (const mink _).timelike_mono const_mink_le_bubbles p ?_⟩
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ interior (mink : Set (ℝ × ℝ)) := by
      refine interior_maximal (t := {v : ℝ × ℝ | |v.2| < v.1}) (fun v hv ↦
        mem_wedge.2 ⟨by linarith [le_abs_self v.2, hv.out], by linarith [neg_abs_le v.2, hv.out],
          fun h ↦ by simp [h] at hv⟩)
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst) ?_
      norm_num
    rw [← coe_const_timelike_cone (wedge_blunt (-1) 1 (by norm_num)) p] at hmem
    exact hmem

/-- **Every time slice of the bubbles is a Cauchy hypersurface**: their timelike curves are causal
for Minkowski's cone, along which the slices meet inextendible curves exactly once. -/
theorem bubbles_isCauchyHypersurface_slice (c : ℝ) :
    bubbles.IsCauchyHypersurface {p : ℝ × ℝ | p.1 = c} := fun γ s hγ hp hf ↦
  forall_existsUnique_slice (wedge_blunt _ _ _) (fun _ ↦ abs_le_of_mem_mink) c γ s
    (hγ.isCausalCurveOn_timelike.mono_cone bubbles_timelike_le) hp hf

/-- The diamond of `(-1, 0)` and `(2, 0)` contains `(0, R)` for every `R > 0`: up to `t = 0`, right
along it, up to `t = 1`, left along it, and up. -/
theorem bubbles_mem_diamond {R : ℝ} (hR : 0 < R) :
    ((0 : ℝ), R) ∈ bubbles.diamond ((-1 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) := by
  have hup : ∀ p : ℝ × ℝ, bubbles.CausalPrec p (p + ((1 : ℝ), (0 : ℝ))) := fun p ↦
    causalPrec_of_forall_mem fun t _ ↦ mink_le_bubbleCone _ (by
      rw [add_sub_cancel_left]
      exact ⟨by norm_num, by norm_num, by simp⟩)
  have h₁ := hup ((-1 : ℝ), (0 : ℝ))
  have h₃ := hup ((0 : ℝ), R)
  have h₅ := hup ((1 : ℝ), (0 : ℝ))
  norm_num at h₁ h₃ h₅
  have h₂ : bubbles.CausalPrec ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), R) :=
    causalPrec_of_forall_mem fun t _ ↦ by
      rw [bubbles_cone]
      simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, sub_self, smul_eq_mul, mul_zero,
        add_zero, bubbleCone_zero]
      exact ⟨by simp, by simp [hR.le], by simp [hR.ne']⟩
  have h₄ : bubbles.CausalPrec ((1 : ℝ), R) ((1 : ℝ), (0 : ℝ)) :=
    causalPrec_of_forall_mem fun t _ ↦ by
      rw [bubbles_cone]
      simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, sub_self, smul_eq_mul, mul_zero,
        add_zero, bubbleCone_one]
      exact ⟨by simp [hR.le], by simp, by simp [hR.ne']⟩
  exact bubbles.mem_diamond.2 ⟨h₁.causalLE.trans h₂.causalLE,
    h₃.causalLE.trans (h₄.causalLE.trans h₅.causalLE)⟩

/-- **The bubbles are not globally hyperbolic**: a diamond is unbounded. -/
theorem bubbles_not_isGloballyHyperbolic : ¬ bubbles.IsGloballyHyperbolic := by
  intro h
  obtain ⟨r, hr⟩ := Bornology.IsBounded.subset_closedBall
    (h.isCompact_diamond ((-1 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ))).isBounded 0
  have hmem := hr (bubbles_mem_diamond (R := max r 0 + 1) (by positivity))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  simp only [norm_zero, Real.norm_eq_abs] at hmem
  rw [abs_of_pos (by positivity)] at hmem
  linarith [le_max_left r 0, le_max_right 0 (max r 0 + 1)]

/-- **Causal plainness is forced in `IsCauchyHypersurface.isGloballyHyperbolic`**: the bubbles are
proper, on the plane, with a Cauchy hypersurface, and not globally hyperbolic. -/
theorem bubbles_not_isCausallyPlain : ¬ bubbles.IsCausallyPlain := fun hP ↦
  bubbles_not_isGloballyHyperbolic
    ((bubbles_isCauchyHypersurface_slice 0).isGloballyHyperbolic bubbles_isProper hP)

/-! ### Minkowski's plane is globally hyperbolic; compactness is forced in closed futures -/

/-- Every point of Minkowski's plane has a nonempty chronological past and future. -/
theorem minkowski_chronoPast_chronoFuture_nonempty (p : ℝ × ℝ) :
    (minkowski.chronoPast {p}).Nonempty ∧ (minkowski.chronoFuture {p}).Nonempty := by
  have h : ∀ x : ℝ × ℝ, minkowski.ChronoLT x (x + (1, 0)) := fun x ↦
    const_chronoLT _ (by rw [add_sub_cancel_left]; exact mem_interior_minkowskiCone (by norm_num))
  refine ⟨⟨p - (1, 0), minkowski.mem_chronoPast_singleton.2 ?_⟩,
    ⟨p + (1, 0), minkowski.mem_chronoFuture_singleton.2 (h p)⟩⟩
  have h' := h (p - (1, 0))
  rwa [sub_add_cancel] at h'

/-- **Minkowski's plane is globally hyperbolic**, from the strict causal criterion for a time
slice. -/
theorem minkowski_isGloballyHyperbolic_of_slice : minkowski.IsGloballyHyperbolic :=
  isGloballyHyperbolic_of_forall_existsUnique minkowski_isContinuous.isClosedConeBundle
    minkowski_chronoPast_chronoFuture_nonempty
    (forall_existsUnique_slice minkowskiCone_blunt (fun _ hv ↦ hv.1) 0)

/-- The closed curve `t x + x² = 1`, `x ≥ 0`, of Minkowski's plane. -/
def hyperbola : Set (ℝ × ℝ) := {p | p.1 * p.2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}

theorem isClosed_hyperbola : IsClosed hyperbola :=
  (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const continuous_snd)

/-- The points `(1 / (n + 1), 0)` lie in the causal future of the hyperbola. -/
theorem mem_causalFuture_hyperbola (n : ℕ) :
    ((1 / ((n : ℝ) + 1)), (0 : ℝ)) ∈ minkowski.causalFuture hyperbola := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨(-((n : ℝ) + 1) + 1 / ((n : ℝ) + 1), (n : ℝ) + 1), ⟨?_, hx.le⟩,
    (const_causalPrec _ ?_).causalLE⟩
  · field_simp
    ring
  · refine ⟨?_, by simp only [Prod.fst_sub]; linarith⟩
    simp only [Prod.fst_sub, Prod.snd_sub, zero_sub, abs_neg, abs_of_pos hx]
    linarith

/-- The origin is not in the causal future of the hyperbola: `t + x` does not decrease along causal
curves, and it is positive on the hyperbola. -/
theorem zero_notMem_causalFuture_hyperbola : (0 : ℝ × ℝ) ∉ minkowski.causalFuture hyperbola := by
  rintro ⟨a, ⟨ha, ha₂⟩, hle⟩
  have hpos : 0 < a.1 + a.2 := by nlinarith
  rcases (causalLE_iff _).1 hle with rfl | ⟨γ, hγ, h0, h1⟩
  · simp at hpos
  have h := mul_norm_sub_le_of_isCausalCurveOn minkowskiCone_blunt le_rfl
    (l := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun v hv ↦ by
      simp only [zero_mul, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      linarith [neg_abs_le v.2, hv.1]) zero_le_one hγ
  simp only [zero_mul, map_sub, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', h0, h1, Prod.fst_zero, Prod.snd_zero] at h
  linarith

/-- The causal future of the closed hyperbola is not closed: it contains `(1 / (n + 1), 0)` and not
the origin. -/
theorem not_isClosed_causalFuture_hyperbola : ¬ IsClosed (minkowski.causalFuture hyperbola) := by
  intro hJ
  have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)), (0 : ℝ))) atTop (𝓝 (0 : ℝ × ℝ)) := by
    rw [← Prod.mk_zero_zero]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  exact zero_notMem_causalFuture_hyperbola
    (hJ.mem_of_tendsto hlim (Eventually.of_forall mem_causalFuture_hyperbola))

/-- **Compactness is forced in `ConeStructure.isClosed_causalFuture_of_isClosed`**: Minkowski's
plane has closed `J`, and the causal future of the closed hyperbola is not closed. -/
theorem not_isCompact_hyperbola : ¬ IsCompact hyperbola := fun hA ↦
  not_isClosed_causalFuture_hyperbola (minkowski.isClosed_causalFuture_of_isClosed
    minkowski_isGloballyHyperbolic_of_slice.isClosed_causalLE hA)

end Counterexample.CauchyHyperbolic
