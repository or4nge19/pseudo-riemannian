/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MassShellChart
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Minkowski
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.QuadraticForm

/-!
# Lorentz-invariant measure on the future mass shells

## Main definitions

* `PseudoInnerProductSpace.massShellMeasure` is the measure on the ambient space obtained by
  integrating in spatial momentum with density `1 / (2 ω)`. Its normalization uses Euclidean
  volume in a Lorentz-orthonormal frame. No orientation of the spatial axes is required.

## Main statements

* `massShellMeasure_eq_map` evaluates the measure in **any** future Lorentz frame.
* `massShellMeasure_congr` makes the choice of a timelike vector within a time orientation
  immaterial.
* `map_massShellMeasure` proves invariance under the proper orthochronous group for all masses
  and all dimensions. The argument also covers improper time-preserving isometries.
* `ae_mem_massShell` and `support_massShellMeasure` distinguish concentration on the actual
  orbit from topological support on its closure. The massless vertex receives no atom.
* `massShellMeasure_fin_one_sum` evaluates the measure on coordinate Minkowski space
  `Fin 1 ⊕ q → ℝ` as `d^q p / (2 ω_p)` pushed along `p⃗ ↦ (ω_p, p⃗)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal Topology

namespace PseudoInnerProductSpace

attribute [local instance] prodDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] {t u : E} {m : ℝ}

/-- Sylvester's classification with a choice of future time direction. -/
theorem exists_future_linearEquiv (hE : coindex E = 1) (ht : IsTimelike t) :
    ∃ F : (ℝ × EuclideanSpace ℝ (Fin (index E))) ≃ₗ[ℝ] E,
      (∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q) ∧
        IsFutureTimelike t (F (1, 0)) := by
  have := finiteDimensional_of_coindex_eq_one hE
  let X := EuclideanSpace ℝ (Fin (index E))
  have hd : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [← coindex_add_index_eq_finrank E, hE]
    simp [X]
  have hi : index (ℝ × X) = index E := by simp [index_prodDiff, X]
  obtain ⟨F, hF⟩ := exists_linearEquiv_inner_eq hd hi
  have h : IsTimelike (F (1, 0)) := by
    rw [IsTimelike, hF]
    simp
  rcases h.isCausal.isFutureCausal_or_neg hE ht with hp | hn
  · exact ⟨F, hF, h, hp.2⟩
  refine ⟨F.trans (LinearEquiv.neg ℝ), fun p q ↦ ?_, isTimelike_neg_iff.2 h, hn.2⟩
  simp [hF]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : (ℝ × X) ≃ₗ[ℝ] E}

/-- A future frame takes the model shell precisely onto the given shell. -/
theorem apply_mem_massShell_iff (hE : coindex E = 1) (ht : IsTimelike t)
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) (m : ℝ) (p : ℝ × X) :
    F p ∈ massShell t m ↔ p ∈ massShell (1, 0) m := by
  rw [massShell_congr hE ht hf, mem_massShell, mem_massShell, hF, hF]

variable [MeasurableSpace E]

/-- The measure `δ(⟪p,p⟫ - m²) θ(⟪p,t⟫) dp`, normalized by the spatial Euclidean volume
in a Lorentz frame. See `massShellMeasure_eq_map` for independence of the frame. -/
def massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) : Measure E :=
  (volume.withDensity (massShellDensity m)).map
    ((exists_future_linearEquiv hE ht).choose ∘ massShellPoint m)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [BorelSpace E]

section Frames

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Changing the future frame preserves the weighted graph integral for every normalization
of Haar measure on the same spatial model. -/
theorem map_massShellPoint_eq (hE : coindex E = 1) (ht : IsTimelike t)
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0)))
    (hG : ∀ p q, pseudoInner ℝ (G p) (G q) = pseudoInner ℝ p q)
    (hg : IsFutureTimelike t (G (1, 0))) (μ : Measure X) [μ.IsAddHaarMeasure] (m : ℝ) :
    (μ.withDensity (massShellDensity m)).map (F ∘ massShellPoint m) =
      (μ.withDensity (massShellDensity m)).map (G ∘ massShellPoint m) := by
  let L := F.trans G.symm
  have he (p : ℝ × X) : G (L p) = F p := G.apply_symm_apply _
  have hL : L ∈ isometryGroup (ℝ × X) := fun p q ↦ by
    rw [← hG, he, he, hF]
  have hmem (p : ℝ × X) : L p ∈ massShell (1, 0) m ↔ p ∈ massShell (1, 0) m := by
    rw [← apply_mem_massShell_iff hE ht hG hg, he, apply_mem_massShell_iff hE ht hF hf]
  have hb : BijOn L (massShell (1, 0) m) (massShell (1, 0) m) := by
    refine ⟨fun p hp ↦ (hmem p).2 hp, L.injective.injOn, fun p hp ↦ ?_⟩
    exact ⟨L.symm p, (hmem _).1 (by rwa [L.apply_symm_apply]), L.apply_symm_apply p⟩
  have hc : Measurable (G ∘ massShellPoint m) :=
    (G.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  calc
    _ = (μ.withDensity (massShellDensity m)).map
        ((G ∘ massShellPoint m) ∘ massShellAction m L) := by
      apply Measure.map_congr
      filter_upwards [ae_massShellEnergy_pos μ m] with x hx
      simp only [Function.comp_apply, (massShellPoint_action hb.mapsTo hx).1, he]
    _ = _ := by
      rw [← Measure.map_map hc (continuous_massShellAction m L).measurable,
        map_massShellAction μ hL hb]

end Frames

/-- **Frame independence.** Every future Lorentz-orthonormal frame gives the same measure.
The spatial model can be any real inner product space of the appropriate dimension, which
is already implied by the frame. -/
theorem massShellMeasure_eq_map (hE : coindex E = 1) (ht : IsTimelike t)
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) (m : ℝ) :
    massShellMeasure hE ht m =
      (volume.withDensity (massShellDensity m)).map (F ∘ massShellPoint m) := by
  have hd := F.finrank_eq
  have := finiteDimensional_of_coindex_eq_one hE
  rw [finrank_prod, finrank_self, ← coindex_add_index_eq_finrank E, hE] at hd
  let Y := EuclideanSpace ℝ (Fin (index E))
  let e : Y ≃ₗᵢ[ℝ] X := ((stdOrthonormalBasis ℝ X).reindex
    (finCongr (Nat.add_left_cancel hd))).repr.symm
  let G := ((LinearEquiv.refl ℝ ℝ).prodCongr e.toLinearEquiv).trans F
  have he (p : ℝ × Y) : G p = F (p.1, e p.2) := rfl
  have hG : ∀ p q, pseudoInner ℝ (G p) (G q) = pseudoInner ℝ p q := by
    intro p q
    rw [he, he, hF, prodDiff_pseudoInner, prodDiff_pseudoInner]
    exact congrArg (inner ℝ p.1 q.1 - ·) (e.inner_map_map _ _)
  have hg : IsFutureTimelike t (G (1, 0)) := by simpa only [he, map_zero] using hf
  have hvol : (volume.withDensity (massShellDensity m)).map e =
      volume.withDensity (massShellDensity m) := by
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA,
      withDensity_apply _ (e.continuous.measurable hA), withDensity_apply _ hA,
      ← e.measurePreserving.map_eq, setLIntegral_map hA (measurable_massShellDensity m)
        e.continuous.measurable]
    simp only [massShellDensity, massShellEnergy, e.norm_map]
  have hcomp : G ∘ massShellPoint m = (F ∘ massShellPoint m) ∘ e := by
    funext x
    simp only [Function.comp_apply, he, massShellPoint, massShellEnergy, e.norm_map]
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  have h := (exists_future_linearEquiv hE ht).choose_spec
  refine (map_massShellPoint_eq hE ht h.1 h.2 hG hg volume m).trans ?_
  rw [hcomp, ← Measure.map_map hc e.continuous.measurable, hvol]

/-- The measure depends on the time orientation alone. -/
theorem massShellMeasure_congr (hE : coindex E = 1) (ht : IsTimelike t)
    (hu : IsFutureTimelike t u) (m : ℝ) :
    massShellMeasure hE ht m = massShellMeasure hE hu.1 m := by
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  rw [massShellMeasure_eq_map hE ht hF hf,
    massShellMeasure_eq_map hE hu.1 hF ((isFutureTimelike_congr hE ht.isCausal hu).1 hf)]

variable [T2Space E]

/-- **Lorentz invariance**, including orientation-reversing spatial isometries. -/
theorem map_massShellMeasure_of_mem_isometryGroup (hE : coindex E = 1) (ht : IsTimelike t)
    {L : E ≃ₗ[ℝ] E} (hL : L ∈ isometryGroup E) (hl : 0 < pseudoInner ℝ (L t) t) (m : ℝ) :
    (massShellMeasure hE ht m).map L = massShellMeasure hE ht m := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  have hG : ∀ p q, pseudoInner ℝ (F.trans L p) (F.trans L q) = pseudoInner ℝ p q :=
    fun p q ↦ (pseudoInner_map_map hL _ _).trans (hF p q)
  conv_lhs => rw [massShellMeasure_eq_map hE ht hF hf]
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  have hlm : Measurable L := L.continuous_of_finiteDimensional.measurable
  rw [Measure.map_map hlm hc]
  exact (massShellMeasure_eq_map hE ht hG
    (hf.apply_of_mem_isometryGroup hE ht hL hl) m).symm

/-- The proper orthochronous group preserves the massive and massless measures. -/
theorem map_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    {L : E ≃ₗ[ℝ] E} (hL : L ∈ properOrthochronousGroup t) (m : ℝ) :
    (massShellMeasure hE ht m).map L = massShellMeasure hE ht m :=
  let h := (mem_properOrthochronousGroup_iff hE ht).1 hL
  map_massShellMeasure_of_mem_isometryGroup hE ht h.1 h.2.2 m

/-- The shell is Borel, also at zero mass. -/
theorem measurableSet_massShell [FiniteDimensional ℝ E] (t : E) (m : ℝ) :
    MeasurableSet (massShell t m) :=
  (isClosed_eq (continuous_id.pseudoInner continuous_id) continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (continuous_pseudoInner_left t)).measurableSet

/-- Concentration on the future shell, with the vertex excluded. -/
theorem ae_mem_massShell (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    ∀ᵐ p ∂massShellMeasure hE ht m, p ∈ massShell t m := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  rw [massShellMeasure_eq_map hE ht hF hf,
    ae_map_iff (p := fun p ↦ p ∈ massShell t m) hc.aemeasurable (measurableSet_massShell t m)]
  filter_upwards [ae_massShellEnergy_pos volume m] with x hx
  exact (apply_mem_massShell_iff hE ht hF hf _ _).2
    ((mem_massShell_prod_iff _).2 ⟨rfl, hx⟩)

/-- Topological support is the closure of the future sheet. Each open neighborhood of a shell
point pulls back to an open set meeting the positive-energy locus. -/
theorem support_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    (massShellMeasure hE ht m).support = closure (massShell t m) := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_closure
    ((ae_mem_massShell hE ht m).mono fun _ hp ↦ subset_closure hp))
    (closure_minimal ?_ Measure.isClosed_support)
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  have hc : Continuous (F ∘ massShellPoint m) :=
    F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)
  rw [massShellMeasure_eq_map hE ht hF hf, Measure.support_eq_forall_isOpen]
  intro p hp U hU hUo
  obtain ⟨q, rfl⟩ := F.surjective p
  obtain ⟨hq, hq0⟩ := (mem_massShell_prod_iff _).1
    ((apply_mem_massShell_iff hE ht hF hf m q).1 hp)
  rw [Measure.map_apply hc.measurable hUo.measurableSet, pos_iff_ne_zero, ne_eq,
    withDensity_apply_eq_zero (measurable_massShellDensity m)]
  have he : {x : EuclideanSpace ℝ (Fin (index E)) | massShellDensity m x ≠ 0} =
      {x | 0 < massShellEnergy m x} := by
    ext x
    simp [massShellDensity, ENNReal.ofReal_eq_zero, not_le]
  rw [he]
  refine ((isOpen_lt continuous_const (continuous_massShellEnergy m) |>.inter
    (hUo.preimage hc)).measure_pos volume ⟨q.2, ?_, ?_⟩).ne'
  · exact lt_of_lt_of_eq hq0 (congrArg Prod.fst hq).symm
  · simpa only [mem_preimage, Function.comp_apply, hq] using hU

/-- The measure is nonzero exactly when the shell is inhabited. -/
theorem massShellMeasure_ne_zero_iff (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    massShellMeasure hE ht m ≠ 0 ↔ (massShell t m).Nonempty := by
  constructor
  · intro hn
    have : NeZero (massShellMeasure hE ht m) := ⟨hn⟩
    exact (ae_mem_massShell hE ht m).exists
  rintro ⟨p, hp⟩ h
  have hs : p ∈ (massShellMeasure hE ht m).support := by
    rw [support_massShellMeasure]
    exact subset_closure hp
  simp [h] at hs

omit [MeasurableSpace E] [BorelSpace E] in
/-- At nonzero mass the sheet is closed. The energy cannot vanish on the quadric. -/
theorem isClosed_massShell (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    IsClosed (massShell t m) := by
  have := finiteDimensional_of_coindex_eq_one hE
  have he : massShell t m = {p | pseudoInner ℝ p p = m ^ 2} ∩
      {p | 0 ≤ pseudoInner ℝ p t} := by
    ext p
    refine ⟨fun hp ↦ ⟨hp.1, hp.2.le⟩, fun ⟨hp, hpt⟩ ↦ ⟨hp, ?_⟩⟩
    have hu : IsTimelike p := by
      rw [IsTimelike, (hp : pseudoInner ℝ p p = m ^ 2)]
      positivity
    exact lt_of_le_of_ne hpt (hu.inner_ne_zero hE ht.isCausal).symm
  rw [he]
  exact (isClosed_eq (continuous_id.pseudoInner continuous_id) continuous_const).inter
    (isClosed_le continuous_const (continuous_pseudoInner_left t))

/-- The massive measure has full support on precisely one closed sheet. -/
theorem support_massShellMeasure_of_ne (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    (massShellMeasure hE ht m).support = massShell t m := by
  rw [support_massShellMeasure, (isClosed_massShell hE ht hm).closure_eq]

/-- Every massive future sheet carries nonzero measure, even with no spatial directions. -/
theorem massShellMeasure_ne_zero (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    massShellMeasure hE ht m ≠ 0 := by
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  refine (massShellMeasure_ne_zero_iff hE ht m).2 ⟨F (massShellPoint m 0), ?_⟩
  rw [apply_mem_massShell_iff hE ht hF hf, mem_massShell_prod_iff]
  exact ⟨rfl, massShellEnergy_pos hm _⟩

/-- With at least one spatial direction the punctured null cone carries nonzero measure. -/
theorem massShellMeasure_zero_ne_zero (hE : coindex E = 1) (ht : IsTimelike t)
    (hd : 2 ≤ finrank ℝ E) : massShellMeasure hE ht 0 ≠ 0 := by
  obtain ⟨p, hp, hp0, -⟩ := exists_isNull_inner_nonpos hE ht hd
    (not_isFutureTimelike_zero (t := t))
  exact (massShellMeasure_ne_zero_iff hE ht 0).2 ⟨p, by simpa using hp0, hp.2⟩

/-- Finiteness on compact sets avoiding the vertex, and on all compact sets at nonzero mass.
The preimage is compact since spatial projection is a continuous left inverse to the chart. -/
theorem massShellMeasure_lt_top_of_isCompact (hE : coindex E = 1) (ht : IsTimelike t)
    {K : Set E} (hK : IsCompact K) (h : m ≠ 0 ∨ (0 : E) ∉ K) :
    massShellMeasure hE ht m K < ∞ := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  let g := F ∘ massShellPoint m
  have hc : Continuous g := F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)
  have hk : IsCompact (g ⁻¹' K) := by
    refine (hK.image F.symm.continuous_of_finiteDimensional.snd).of_isClosed_subset
      (hK.isClosed.preimage hc) fun x hx ↦ ⟨g x, hx, ?_⟩
    simp [g, massShellPoint]
  have hpos : ∀ x ∈ g ⁻¹' K, 0 < massShellEnergy m x := by
    intro x hx
    rcases eq_or_ne m 0 with rfl | hm
    · have hne : x ≠ 0 := by
        rintro rfl
        have hzero : g 0 = 0 := by
          have he : massShellPoint (X := EuclideanSpace ℝ (Fin (index E))) 0 0 = 0 :=
            Prod.ext (by simp [massShellPoint, massShellEnergy]) rfl
          simp only [g, Function.comp_apply, he, map_zero]
        exact (h.resolve_left (by simp)) (hzero ▸ (mem_preimage.mp hx))
      unfold massShellEnergy
      positivity
    exact massShellEnergy_pos hm _
  rw [massShellMeasure_eq_map hE ht hF hf, Measure.map_apply hc.measurable hK.measurableSet,
    withDensity_apply _ hk.measurableSet]
  rcases (g ⁻¹' K).eq_empty_or_nonempty with hem | hne
  · simp [hem]
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne (continuous_massShellEnergy m).continuousOn
  have hle : ∀ x ∈ g ⁻¹' K, massShellDensity m x ≤ massShellDensity m a := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_div] using one_div_le_one_div_of_le
      (mul_pos two_pos (hpos a ha)) (mul_le_mul_of_nonneg_left (hmin hx) two_pos.le)

  refine lt_of_le_of_lt (setLIntegral_mono measurable_const hle) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

/-- The massive measure is Radon on the ambient space. -/
theorem regular_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    (massShellMeasure hE ht m).Regular := by
  have := finiteDimensional_of_coindex_eq_one hE
  have : IsFiniteMeasureOnCompacts (massShellMeasure hE ht m) :=
    ⟨fun _ hK ↦ massShellMeasure_lt_top_of_isCompact hE ht hK (.inl hm)⟩
  have : LocallyCompactSpace E := .of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace E :=
    (finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.toIsInducing
      |>.pseudoMetrizableSpace
  infer_instance

section Coordinates

attribute [local instance] ofIndefiniteDiagonal

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- On coordinate Minkowski space `Fin 1 ⊕ q → ℝ` the invariant measure is Euclidean volume in
the spatial momentum with density `1 / (2 ω_p)`, pushed along `p⃗ ↦ (ω_p, p⃗)`. -/
theorem massShellMeasure_fin_one_sum (m : ℝ) :
    massShellMeasure (coindex_fin_one_sum (q := q)) isTimelike_single m =
      ((volume : Measure (EuclideanSpace ℝ q)).withDensity (massShellDensity m)).map
        (fun x ↦ Sum.elim (fun _ ↦ massShellEnergy m x) fun i ↦ x i) := by
  let F : (ℝ × EuclideanSpace ℝ q) ≃ₗ[ℝ] (Fin 1 ⊕ q → ℝ) :=
    ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.prodCongr
      (WithLp.linearEquiv 2 ℝ (q → ℝ))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin 1) q ℝ ℝ).symm
  have he (p : ℝ × EuclideanSpace ℝ q) : F p = Sum.elim (fun _ ↦ p.1) (fun i ↦ p.2 i) := rfl
  have hF (p r : ℝ × EuclideanSpace ℝ q) :
      pseudoInner ℝ (F p) (F r) = pseudoInner ℝ p r := by
    rw [pseudoInner_fin_one_sum, he, he, prodDiff_pseudoInner]
    simp only [Sum.elim_inl, Sum.elim_inr, Real.inner_apply, PiLp.inner_apply]
  have hf : IsFutureTimelike (Pi.single (Sum.inl 0) 1) (F (1, 0)) := by
    rw [IsFutureTimelike, IsTimelike, hF, pseudoInner_single_right, he]
    simp
  exact massShellMeasure_eq_map coindex_fin_one_sum isTimelike_single hF hf m

end Coordinates

end PseudoInnerProductSpace
