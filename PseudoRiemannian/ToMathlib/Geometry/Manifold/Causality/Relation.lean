/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Curve

/-!
# The causal relations

The relations `J` (`CausalLE`), `I` (`ChronoLT`) and O'Neill's `<` (`CausalPrec`) of a cone
structure. Causal and timelike curves concatenate, so `<` and `≪` are transitive and `J` is
O'Neill's `p = q ∨ p < q`; a timelike curve is causal, so `I ⊆ J`; a timelike curve passes
through a point between its ends. Time reversal swaps the future and the past, and an open
subset's intrinsic relations imply those of the manifold. The causal order carries `J` as Mathlib's
`Preorder`, with `Set.Ici`, `Set.Iic`, `Set.Icc`, `upperClosure` and `lowerClosure` as `J⁺(p)`,
`J⁻(p)`, `J(p, q)`, `J⁺(A)` and `J⁻(A)`.

No hypothesis on the cone structure is used: every statement holds for every cone structure, at
any regularity. This is more general than O'Neill, who proves them for smooth metrics: a
time-oriented metric of any regularity, a Lorentz–Finsler structure or a cone field is a cone
structure, with one relation of each kind.

## Main statements

* `ConeStructure.CausalPrec.trans`, `ConeStructure.ChronoLT.trans`: concatenation.
* `ConeStructure.causalLE_iff`: `J` is O'Neill's `p = q ∨ p < q`.
* `ConeStructure.ChronoLT.causalPrec`, `ConeStructure.chronoFuture_subset_causalFuture`: `I ⊆ J`.
* `ConeStructure.ChronoLT.exists_between`: between `p ≪ q` lies `r` with `p ≪ r ≪ q`.
* `ConeStructure.reverse_causalLE_iff`, `ConeStructure.reverse_chronoLT_iff`: reversal.
* `ConeStructure.CausalLE.of_restrict`, `ConeStructure.ChronoLT.of_restrict`: the intrinsic
  causality of an open subset implies that of the manifold.
* `ConeStructure.preimage_Ici`, `preimage_Icc`, `preimage_upperClosure`: the Mathlib bridges.
* `ConeStructure.const_causalPrec`, `ConeStructure.const_chronoLT`: in a constant cone structure,
  straight segments with direction in the cone, resp. its interior.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 14, p. 402. O'Neill proves these for smooth metrics; here they hold for every cone
  structure.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

/-- The preimage of a compact interval under an increasing affine map. -/
theorem Set.preimage_mul_add_Icc {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    (fun t ↦ a * t + b) ⁻¹' Icc c d = Icc ((c - b) / a) ((d - b) / a) := by
  ext t
  simp only [mem_preimage, mem_Icc, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M) {p q r : M}

/-! ### Concatenation -/

section Implicit

variable {C}

/-- A causal curve on `[a, b]`, `a < b`, joins its endpoints by `<`. -/
theorem causalPrec_of_isCausalCurveOn {γ : ℝ → M} {a b : ℝ} (hγ : C.IsCausalCurveOn γ (Icc a b))
    (hab : a < b) : C.CausalPrec (γ a) (γ b) := by
  have c := hγ.comp_mul_add_of_pos (sub_pos.2 hab) a
  rw [preimage_mul_add_Icc (sub_pos.2 hab), sub_self, zero_div,
    div_self (sub_pos.2 hab).ne'] at c
  exact ⟨_, c, by simp, by simp⟩

/-- A timelike curve on `[a, b]`, `a < b`, joins its endpoints by `≪`. -/
theorem chronoLT_of_isTimelikeCurveOn {γ : ℝ → M} {a b : ℝ}
    (hγ : C.IsTimelikeCurveOn γ (Icc a b)) (hab : a < b) : C.ChronoLT (γ a) (γ b) := by
  have hS : ∀ x, ∀ v ∈ interior (C.cone x : Set (TangentSpace I x)),
      (b - a) • v ∈ interior (C.cone x : Set (TangentSpace I x)) :=
    fun x _ hv ↦ C.smul_mem_interior_cone (sub_pos.2 hab) hv
  have c := IsPiecewiseConeCurveOn.comp_mul_add hγ (sub_pos.2 hab) a le_rfl hS
  rw [preimage_mul_add_Icc (sub_pos.2 hab), sub_self, zero_div,
    div_self (sub_pos.2 hab).ne'] at c
  exact ⟨_, c, by simp, by simp⟩

/-- Causal curves concatenate: O'Neill's `<` is transitive. -/
theorem CausalPrec.trans (hpq : C.CausalPrec p q) (hqr : C.CausalPrec q r) : C.CausalPrec p r := by
  obtain ⟨γ₁, h₁, rfl, hq₁⟩ := hpq
  obtain ⟨γ₂, h₂, hq₂, rfl⟩ := hqr
  have c₂ := h₂.comp_mul_add_of_pos one_pos (-1)
  have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' Icc 0 1 = Icc 1 2 := by
    rw [preimage_mul_add_Icc one_pos]
    norm_num
  rw [e] at c₂
  have hγ : C.IsCausalCurveOn (fun t ↦ if t ≤ 1 then γ₁ t else γ₂ (1 * t + -1)) (Icc 0 2) :=
    (h₁.congr fun t ht ↦ (ite_eq_left ht.2).symm).union_Icc (c₂.congr fun t ht ↦ ?_)
  · have h := causalPrec_of_isCausalCurveOn hγ two_pos
    norm_num at h
    exact h
  · rcases eq_or_lt_of_le ht.1 with rfl | h
    · norm_num [hq₁, hq₂]
    · simp only [ite_eq_right (not_le.2 h)]

instance : IsTrans M C.CausalPrec := ⟨fun _ _ _ ↦ CausalPrec.trans⟩

/-- Timelike curves concatenate: `≪` is transitive. -/
theorem ChronoLT.trans (hpq : C.ChronoLT p q) (hqr : C.ChronoLT q r) : C.ChronoLT p r := by
  obtain ⟨γ₁, h₁, rfl, hq₁⟩ := hpq
  obtain ⟨γ₂, h₂, hq₂, rfl⟩ := hqr
  have c₂ := IsPiecewiseConeCurveOn.comp_mul_add h₂ one_pos (-1) le_rfl
    (S' := fun x ↦ interior (C.cone x : Set (TangentSpace I x))) fun x v hv ↦ by rwa [one_smul]
  have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' Icc 0 1 = Icc 1 2 := by
    rw [preimage_mul_add_Icc one_pos]
    norm_num
  rw [e] at c₂
  have hγ : C.IsTimelikeCurveOn (fun t ↦ if t ≤ 1 then γ₁ t else γ₂ (1 * t + -1)) (Icc 0 2) :=
    IsPiecewiseConeCurveOn.union_Icc (IsPiecewiseConeCurveOn.congr h₁ fun t ht ↦
      (ite_eq_left ht.2).symm) (c₂.congr fun t ht ↦ ?_) le_rfl
  · have h := chronoLT_of_isTimelikeCurveOn hγ two_pos
    norm_num at h
    exact h
  · rcases eq_or_lt_of_le ht.1 with rfl | h
    · norm_num [hq₁, hq₂]
    · simp only [ite_eq_right (not_le.2 h)]

instance : IsTrans M C.ChronoLT := ⟨fun _ _ _ ↦ ChronoLT.trans⟩

/-- A timelike curve ends with a velocity in the open cone, so the open cone at the endpoint of
`≪` is nonempty. -/
theorem ChronoLT.nonempty_interior_cone_right (h : C.ChronoLT p q) :
    (interior (C.cone q : Set (TangentSpace I q))).Nonempty := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  obtain ⟨c, ⟨hc, hγc⟩, hc1⟩ := (((IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn hγ 0 1
    subset_rfl).eventually_contMDiffOn_Icc_right zero_lt_one).and self_mem_nhdsWithin).exists
  exact ⟨_, IsPiecewiseConeCurveOn.velocityWithin_mem hγ c 1 hc1 (Icc_subset_Icc_left hc) hγc 1
    ⟨le_of_lt hc1, le_rfl⟩⟩

/-- A timelike curve starts with a velocity in the open cone, so the open cone at the start of `≪`
is nonempty. -/
theorem ChronoLT.nonempty_interior_cone_left (h : C.ChronoLT p q) :
    (interior (C.cone p : Set (TangentSpace I p))).Nonempty := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  obtain ⟨d, ⟨hd, hγd⟩, hd0⟩ := (((IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn hγ 0 1
    subset_rfl).eventually_contMDiffOn_Icc_left zero_lt_one).and self_mem_nhdsWithin).exists
  exact ⟨_, IsPiecewiseConeCurveOn.velocityWithin_mem hγ 0 d hd0 (Icc_subset_Icc_right hd) hγd 0
    ⟨le_rfl, le_of_lt hd0⟩⟩

end Implicit

/-! ### The causal relation -/

/-- `J` is O'Neill's `p ≤ q`: `p = q` or a future causal curve runs from `p` to `q`. -/
theorem causalLE_iff : C.CausalLE p q ↔ p = q ∨ C.CausalPrec p q := by
  rw [CausalLE, Relation.reflTransGen_iff_eq_or_transGen, Relation.transGen_eq_self, eq_comm]

@[refl]
theorem causalLE_refl (p : M) : C.CausalLE p p :=
  Relation.ReflTransGen.refl

section Implicit

variable {C}

theorem CausalPrec.causalLE (h : C.CausalPrec p q) : C.CausalLE p q :=
  Relation.ReflTransGen.single h

theorem CausalLE.trans (hpq : C.CausalLE p q) (hqr : C.CausalLE q r) : C.CausalLE p r :=
  Relation.ReflTransGen.trans hpq hqr

/-- A timelike curve is causal: `p ≪ q → p < q`. -/
theorem ChronoLT.causalPrec (h : C.ChronoLT p q) : C.CausalPrec p q :=
  h.imp fun _ hγ ↦ ⟨IsTimelikeCurveOn.isCausalCurveOn_Icc hγ.1, hγ.2⟩

theorem ChronoLT.causalLE (h : C.ChronoLT p q) : C.CausalLE p q :=
  h.causalPrec.causalLE

/-- Between chronologically related points lies a third (O'Neill, p. 402: infinitely many). -/
theorem ChronoLT.exists_between (h : C.ChronoLT p q) : ∃ r, C.ChronoLT p r ∧ C.ChronoLT r q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨γ (1 / 2), chronoLT_of_isTimelikeCurveOn (IsPiecewiseConeCurveOn.mono hγ
      (Icc_subset_Icc_right (by norm_num)) ordConnected_Icc) (by norm_num),
    chronoLT_of_isTimelikeCurveOn (IsPiecewiseConeCurveOn.mono hγ
      (Icc_subset_Icc_left (by norm_num)) ordConnected_Icc) (by norm_num)⟩

end Implicit

/-- `I⁺(A) ⊆ J⁺(A)` (O'Neill, p. 402). -/
theorem chronoFuture_subset_causalFuture (A : Set M) : C.chronoFuture A ⊆ C.causalFuture A :=
  fun _ ⟨p, hp, h⟩ ↦ ⟨p, hp, h.causalLE⟩

/-- `I⁻(A) ⊆ J⁻(A)`. -/
theorem chronoPast_subset_causalPast (A : Set M) : C.chronoPast A ⊆ C.causalPast A :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, hq, h.causalLE⟩

/-- `A ⊆ J⁺(A)`. -/
theorem subset_causalFuture (A : Set M) : A ⊆ C.causalFuture A :=
  fun p hp ↦ ⟨p, hp, C.causalLE_refl p⟩

/-- `A ⊆ J⁻(A)`. -/
theorem subset_causalPast (A : Set M) : A ⊆ C.causalPast A :=
  fun p hp ↦ ⟨p, hp, C.causalLE_refl p⟩

/-! ### Reversal -/

/-- Reversal exchanges future and past for `<`. -/
theorem reverse_causalPrec_iff : C.reverse.CausalPrec p q ↔ C.CausalPrec q p := by
  have key : ∀ (C : ConeStructure I M) {p q : M}, C.CausalPrec q p → C.reverse.CausalPrec p q := by
    rintro C p q ⟨γ, hγ, rfl, rfl⟩
    have e : (fun t : ℝ ↦ -1 * t + 1) ⁻¹' Icc 0 1 = Icc 0 1 := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have c := hγ.comp_mul_add_of_neg (by norm_num : (-1 : ℝ) < 0) 1
    rw [e] at c
    exact ⟨_, c, by norm_num, by norm_num⟩
  exact ⟨fun h ↦ C.reverse_reverse ▸ key C.reverse h, key C⟩

/-- Reversal exchanges future and past for `J` (O'Neill, p. 402). -/
theorem reverse_causalLE_iff : C.reverse.CausalLE p q ↔ C.CausalLE q p := by
  have h : C.reverse.CausalPrec = Function.swap C.CausalPrec := by
    ext p q
    exact C.reverse_causalPrec_iff
  rw [CausalLE, CausalLE, h, Relation.reflTransGen_swap]

/-- Reversal exchanges future and past for `≪`. -/
theorem reverse_chronoLT_iff : C.reverse.ChronoLT p q ↔ C.ChronoLT q p := by
  have key : ∀ (C : ConeStructure I M) {p q : M}, C.ChronoLT q p → C.reverse.ChronoLT p q := by
    rintro C p q ⟨γ, hγ, rfl, rfl⟩
    have c₁ := IsPiecewiseConeCurveOn.comp_neg hγ le_rfl
      (S' := fun x ↦ interior (C.reverse.cone x : Set (TangentSpace I x)))
      fun x v hv ↦ by rwa [mem_interior_reverse_cone, neg_neg]
    have c₂ := IsPiecewiseConeCurveOn.comp_mul_add c₁ one_pos (-1) le_rfl
      (S' := fun x ↦ interior (C.reverse.cone x : Set (TangentSpace I x)))
      fun x v hv ↦ by rwa [one_smul]
    have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' (Neg.neg ⁻¹' Icc 0 1) = Icc 0 1 := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [e] at c₂
    exact ⟨_, c₂, by norm_num, by norm_num⟩
  exact ⟨fun h ↦ C.reverse_reverse ▸ key C.reverse h, key C⟩

theorem reverse_causalFuture (A : Set M) : C.reverse.causalFuture A = C.causalPast A := by
  ext q
  simp only [causalFuture, causalPast, mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_causalLE_iff

theorem reverse_causalPast (A : Set M) : C.reverse.causalPast A = C.causalFuture A := by
  ext q
  simp only [causalFuture, causalPast, mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_causalLE_iff

theorem reverse_chronoFuture (A : Set M) : C.reverse.chronoFuture A = C.chronoPast A := by
  ext q
  simp only [chronoFuture, chronoPast, mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_chronoLT_iff

theorem reverse_chronoPast (A : Set M) : C.reverse.chronoPast A = C.chronoFuture A := by
  ext q
  simp only [chronoFuture, chronoPast, mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_chronoLT_iff

/-! ### The causal order -/

theorem toCausalOrder_le_iff : C.toCausalOrder p ≤ C.toCausalOrder q ↔ C.CausalLE p q :=
  Iff.rfl

/-- `Set.Ici` in the causal order is `J⁺(p)`. -/
theorem preimage_Ici (p : M) :
    C.toCausalOrder ⁻¹' Ici (C.toCausalOrder p) = C.causalFuture {p} := by
  ext q
  simp [causalFuture, toCausalOrder_le_iff]

/-- `Set.Iic` in the causal order is `J⁻(q)`. -/
theorem preimage_Iic (q : M) :
    C.toCausalOrder ⁻¹' Iic (C.toCausalOrder q) = C.causalPast {q} := by
  ext p
  simp [causalPast, toCausalOrder_le_iff]

/-- `Set.Icc` in the causal order is the causal diamond `J(p, q)`. -/
theorem preimage_Icc (p q : M) :
    C.toCausalOrder ⁻¹' Icc (C.toCausalOrder p) (C.toCausalOrder q) = C.diamond p q := by
  rw [← Ici_inter_Iic, preimage_inter, preimage_Ici, preimage_Iic, diamond]

/-- `upperClosure` in the causal order is `J⁺(A)`. -/
theorem preimage_upperClosure (A : Set M) :
    C.toCausalOrder ⁻¹' (upperClosure (C.toCausalOrder '' A) : Set C.CausalOrder) =
      C.causalFuture A := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, ⟨p, hp, rfl⟩, h⟩

/-- `lowerClosure` in the causal order is `J⁻(A)`. -/
theorem preimage_lowerClosure (A : Set M) :
    C.toCausalOrder ⁻¹' (lowerClosure (C.toCausalOrder '' A) : Set C.CausalOrder) =
      C.causalPast A := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨_, ⟨q, hq, rfl⟩, h⟩

/-! ### Open subsets -/

/-- The chart of an open subset at `x` is the chart of the manifold at `x`. -/
theorem _root_.TopologicalSpace.Opens.extChartAt_subtype_apply (U : TopologicalSpace.Opens M)
    (x y : U) : extChartAt I x y = extChartAt I (x : M) y :=
  rfl

/-- The source of the chart of an open subset at `x` is the trace of the chart of the manifold. -/
theorem _root_.TopologicalSpace.Opens.extChartAt_subtype_source (U : TopologicalSpace.Opens M)
    (x : U) : (extChartAt I x).source = Subtype.val ⁻¹' (extChartAt I (x : M)).source := by
  rw [_root_.extChartAt_source, _root_.extChartAt_source]
  exact OpenPartialHomeomorph.subtypeRestr_source _ _

/-- A locally Lipschitz curve in an open subset is locally Lipschitz in the manifold. -/
theorem _root_.IsLocallyLipschitzCurveOn.subtypeVal {U : TopologicalSpace.Opens M} {γ : ℝ → U}
    {s : Set ℝ} (h : IsLocallyLipschitzCurveOn I γ s) :
    IsLocallyLipschitzCurveOn I (fun t ↦ (γ t : M)) s := by
  intro t ht
  obtain ⟨V, hV, K, hmaps, hlip⟩ := h t ht
  refine ⟨V, hV, K, fun u hu ↦ ?_, hlip⟩
  have hu' := hmaps hu
  rw [TopologicalSpace.Opens.extChartAt_subtype_source] at hu'
  exact hu'

/-- The velocity within a parameter set of a curve in an open subset is its velocity in the
manifold. -/
theorem _root_.mfderivWithin_subtypeVal_comp {U : TopologicalSpace.Opens M} (γ : ℝ → U)
    (s : Set ℝ) (t : ℝ) :
    mfderivWithin 𝓘(ℝ) I (fun u ↦ (γ u : M)) s t = mfderivWithin 𝓘(ℝ) I γ s t := by
  have h : MDifferentiableWithinAt 𝓘(ℝ) I (fun u ↦ (γ u : M)) s t ↔
      MDifferentiableWithinAt 𝓘(ℝ) I γ s t :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ s t
  by_cases hd : MDifferentiableWithinAt 𝓘(ℝ) I γ s t
  · exact (MDifferentiableWithinAt.mfderivWithin_abuse (h.2 hd)).trans
      (MDifferentiableWithinAt.mfderivWithin_abuse hd).symm
  · exact (mfderivWithin_zero_of_not_mdifferentiableWithinAt (mt h.1 hd)).trans
      (mfderivWithin_zero_of_not_mdifferentiableWithinAt hd).symm

section Implicit

variable {C}

theorem IsCausalCurveOn.subtypeVal {U : TopologicalSpace.Opens M} {γ : ℝ → U} {s : Set ℝ}
    (h : (C.restrict U).IsCausalCurveOn γ s) : C.IsCausalCurveOn (fun t ↦ (γ t : M)) s := by
  refine ⟨h.ordConnected, h.isLocallyLipschitzCurveOn.subtypeVal, ?_⟩
  filter_upwards [h.ae_mem_cone] with t ht
  refine ⟨(ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ s t).2 ht.1, ?_⟩
  have hv : (velocityWithin I (fun u ↦ (γ u : M)) s t).2 = (velocityWithin I γ s t).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (γ t : M) ↦
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) (mfderivWithin_subtypeVal_comp γ s t)
  exact (congrArg (· ∈ C.cone (γ t : M)) hv).mpr ht.2

/-- The intrinsic `<` of an open subset implies that of the manifold (O'Neill, p. 402). -/
theorem CausalPrec.of_restrict {U : TopologicalSpace.Opens M} {p q : U}
    (h : (C.restrict U).CausalPrec p q) : C.CausalPrec p q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨_, hγ.subtypeVal, rfl, rfl⟩

/-- The intrinsic `J` of an open subset implies that of the manifold (O'Neill, p. 402). -/
theorem CausalLE.of_restrict {U : TopologicalSpace.Opens M} {p q : U}
    (h : (C.restrict U).CausalLE p q) : C.CausalLE p q := by
  unfold CausalLE at h
  induction h with
  | refl => exact C.causalLE_refl _
  | tail _ hbc ih => exact ih.trans hbc.of_restrict.causalLE

/-- A piecewise cone curve in an open subset is one in the manifold. -/
theorem _root_.IsPiecewiseConeCurveOn.subtypeVal {U : TopologicalSpace.Opens M} {n : ℕ∞ω}
    {S : ∀ x : M, Set (TangentSpace I x)} {γ : ℝ → U} {s : Set ℝ}
    (h : IsPiecewiseConeCurveOn I n (fun x : U ↦ S x) γ s) :
    IsPiecewiseConeCurveOn I n S (fun t ↦ (γ t : M)) s := by
  have hiff : ∀ u : Set ℝ, ContMDiffOn 𝓘(ℝ) I n (fun t ↦ (γ t : M)) u ↔
      ContMDiffOn 𝓘(ℝ) I n γ u :=
    fun u ↦ forall₂_congr fun t _ ↦ ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ u t
  refine ⟨h.ordConnected, fun a b hab ↦ ?_, fun c d hcd hsub hγ t ht ↦ ?_⟩
  · obtain ⟨hcont, S', hS'⟩ := h.isPiecewiseContMDiffOn a b hab
    exact ⟨continuous_subtype_val.comp_continuousOn hcont, S',
      fun c d hc hd hS ↦ (hiff _).2 (hS' c d hc hd hS)⟩
  have hv := h.velocityWithin_mem c d hcd hsub ((hiff _).1 hγ) t ht
  have heq : (velocityWithin I (fun u ↦ (γ u : M)) (Icc c d) t).2 =
      (velocityWithin I γ (Icc c d) t).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (γ t : M) ↦
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
      (mfderivWithin_subtypeVal_comp γ (Icc c d) t)
  exact (congrArg (· ∈ S (γ t : M)) heq).mpr hv

/-- The intrinsic `≪` of an open subset implies that of the manifold (O'Neill, p. 402). -/
theorem ChronoLT.of_restrict {U : TopologicalSpace.Opens M} {p q : U}
    (h : (C.restrict U).ChronoLT p q) : C.ChronoLT p q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨_, IsPiecewiseConeCurveOn.subtypeVal
    (S := fun y : M ↦ interior (C.cone y : Set (TangentSpace I y))) hγ, rfl, rfl⟩

end Implicit

/-! ### Comparison of cone structures -/

section Implicit

variable {C} {C' : ConeStructure I M}

theorem CausalPrec.mono_cone (h : C.CausalPrec p q) (hC : ∀ x, C.cone x ≤ C'.cone x) :
    C'.CausalPrec p q :=
  h.imp fun _ hγ ↦ ⟨hγ.1.mono_cone hC, hγ.2⟩

/-- Wider cones have a larger causal relation. -/
theorem CausalLE.mono_cone (h : C.CausalLE p q) (hC : ∀ x, C.cone x ≤ C'.cone x) :
    C'.CausalLE p q :=
  Relation.ReflTransGen.mono (fun a b (h' : C.CausalPrec a b) ↦ h'.mono_cone hC) p q h

/-- Wider cones have a larger chronological relation. -/
theorem ChronoLT.mono_cone (h : C.ChronoLT p q) (hC : ∀ x, C.cone x ≤ C'.cone x) :
    C'.ChronoLT p q :=
  h.imp fun _ hγ ↦ ⟨IsPiecewiseConeCurveOn.mono_set hγ.1 fun x ↦
    interior_mono (SetLike.coe_subset_coe.2 (hC x)), hγ.2⟩

end Implicit

/-! ### Sets -/

theorem mem_diamond {r : M} : r ∈ C.diamond p q ↔ C.CausalLE p r ∧ C.CausalLE r q := by
  simp [diamond, causalFuture, causalPast]

theorem mem_horismosFuture_singleton : q ∈ C.horismosFuture {p} ↔ C.Horismos p q := by
  simp [horismosFuture, causalFuture, chronoFuture, Horismos]

/-! ### Constant cone structures -/

section Const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexCone ℝ F} (hK : K.Blunt)

/-- The straight segment from `p` to `q` has velocity `q - p`. -/
theorem _root_.hasDerivAt_add_smul_sub (p q : F) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) t := by
  simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p

/-- In a constant cone structure, the straight segment with direction in the cone is causal. -/
theorem const_causalPrec {p q : F} (h : q - p ∈ K) : (const K hK).CausalPrec p q := by
  have hL : LipschitzWith ‖q - p‖₊ fun t : ℝ ↦ p + t • (q - p) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
  refine ⟨fun t ↦ p + t • (q - p), ((const K hK).isCausalCurveOn_iff).2 ⟨ordConnected_Icc,
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2 hL.locallyLipschitz.locallyLipschitzOn,
    Eventually.of_forall fun t ↦
      ⟨(hasDerivAt_add_smul_sub p q t).differentiableAt.mdifferentiableAt, ?_⟩⟩, by simp, by simp⟩
  rw [velocity_model_space, (hasDerivAt_add_smul_sub p q t).deriv]
  exact h

/-- In a constant cone structure, the straight segment with direction in the open cone is
timelike. -/
theorem const_chronoLT {p q : F} (h : q - p ∈ interior (K : Set F)) :
    (const K hK).ChronoLT p q := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) 1 fun t : ℝ ↦ p + t • (q - p) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine ⟨fun t ↦ p + t • (q - p), IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc
    hs.contMDiffOn le_rfl fun c d _ hsub t ht ↦ ?_, by simp, by simp⟩
  rw [velocityWithin_model_space, (hasDerivAt_add_smul_sub p q t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t (hsub ht))]
  exact h

end Const

end Manifold.ConeStructure
