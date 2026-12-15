/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex

/-!
# Index comparison for a non-null normal

On a non-null generator the intrinsic screen is the whole perpendicular
hyperplane. The index trace thus uses one fewer direction than the ambient
dimension. No normalization of the initial velocity enters the trace.
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

namespace PseudoInnerProductSpace

/-- The screen of a non-null vector has codimension one. -/
theorem finrank_nullScreen_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {l : V} (hl : pseudoInner ℝ l l ≠ 0) :
    finrank ℝ (NullScreen l) = finrank ℝ V - 1 := by
  have hn : l ≠ 0 := by rintro rfl; exact hl (pseudoInner_zero_left _)
  have he : screenLine l = ⊥ := by
    refine eq_bot_iff.mpr fun w hw ↦ ?_
    have hw' : (w : V) ∈ Submodule.span ℝ {l} := hw
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw'
    have hz : pseudoInner ℝ l (w : V) = 0 := mem_orthogonal_span_singleton.mp w.2
    rw [← hr, pseudoInner_smul_right] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hl, zero_smul] at hr
    exact Subtype.ext hr.symm
  have h := LinearMap.BilinForm.finrank_orthogonal (toBilinForm_nondegenerate (E := V)) (ℝ ∙ l)
  rw [finrank_span_singleton hn] at h
  have hq : finrank ℝ (NullScreen l) + finrank ℝ (screenLine l) =
      finrank ℝ (orthogonalHyperplane l) := (screenLine l).finrank_quotient_add_finrank
  have hz : finrank ℝ (screenLine l) = 0 := by rw [he]; simp
  rw [hz, add_zero] at hq
  exact hq.trans h

end PseudoInnerProductSpace

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

variable {X : ∀ t, TangentSpace I (γ t)} {f : ℝ → ℝ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- Trace of the index form in a parallel negative orthonormal frame transverse
to a non-null geodesic. -/
theorem sum_indexForm_smul_parallel_of_nonnull (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b)
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hne : pseudoInner ℝ (T 0) (T 0) ≠ 0)
    (hd : finrank ℝ E = Fintype.card κ + 1)
    {Y : κ → ∀ t, TangentSpace I (γ t)} (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (he : ∀ i j, pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0)
    (hp : ∀ i, pseudoInner ℝ (T 0) (Y i 0) = 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, cov.indexForm γ 0 b (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        Fintype.card κ * ∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2 := by
  have h0 := left_mem_Icc.mpr hb.le
  have hT := hg.isParallelOn_velocityWithin
  have hgram (t : ℝ) (ht : t ∈ Icc 0 b) (i j : κ) :
      pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_Icc (hY i) (hY j) h0 ht).trans (he i j)
  let L (i : κ) (t : ℝ) := f t ^ 2 *
    pseudoInner ℝ (cov.curvatureTensor (γ t) (Y i t) (T t) (T t)) (Y i t)
  have hL (i : κ) : IntervalIntegrable (L i) volume 0 b :=
    ((hf.continuousOn.pow 2).mul
      (hg.continuousOn_tidal_pairing (hY i))).intervalIntegrable_of_Icc hb.le
  have hsum : (∑ i, ∫ t in (0 : ℝ)..b, L i t) =
      -(∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hL i),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hb.le] at ht
    have ht0 : pseudoInner ℝ (T t) (T t) ≠ 0 :=
      (hm.inner_eq_of_isParallelOn ordConnected_Icc hT hT h0 ht).trans_ne hne
    have hcard : Fintype.card κ = finrank ℝ (NullScreen (T t)) := by
      rw [finrank_nullScreen_of_ne_zero ht0]
      have hE : finrank ℝ (TangentSpace I (velocityWithin I γ (Icc 0 b) t).proj) =
          finrank ℝ E := rfl
      rw [hE, hd, Nat.add_sub_cancel]
    have hp' (i : κ) :=
      (hm.inner_eq_of_isParallelOn ordConnected_Icc hT (hY i) h0 ht).trans (hp i)
    simp only [L, ← Finset.mul_sum, ← mul_neg]
    have heq := ricci_eq_sum_screen hm hcard (ε := fun _ ↦ -1)
      (fun _ ↦ by norm_num) (hgram t ht) hp'
    simp only [div_neg, div_one, Finset.sum_neg_distrib] at heq
    exact congrArg (f t ^ 2 * ·) (neg_eq_iff_eq_neg.mp heq.symm)
  simp_rw [fun i ↦ indexForm_smul_parallel hb hg (hY i)
    (fun t ht ↦ (hgram t ht i i).trans (ite_eq_left rfl)) hf]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
  ring

end CovariantDerivative

namespace PseudoRiemannian

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] {ι : N → M}

namespace IsIsometricImmersion

variable (h : IsIsometricImmersion J I 2 ι) {p : N} {k : TangentSpace I (ι p)}
  {f : ℝ → ℝ}

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

/-- The full trace identity for the index form with a moving initial endpoint. The velocity
and the parallel fields have initial values specified in the total space of the tangent bundle.
The source basis has negative unit squares. -/
theorem sum_submanifoldIndexForm_smul_parallel_of_nonnull (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hk : pseudoInner ℝ k k ≠ 0)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + 1)
    (e : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J p))
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0)
    {Y : Fin (finrank ℝ F) → ∀ t, TangentSpace I (γ t)}
    (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (hY0 : ∀ i, (⟨γ 0, Y i 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p (e i)⟩)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, h.submanifoldIndexForm cov p k γ 0 b (f 0 • e i) (f 0 • e i)
      (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        finrank ℝ F * (∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) -
        f 0 ^ 2 * h.nullExpansion cov p k := by
  have hdim : finrank ℝ E = Fintype.card (Fin (finrank ℝ F)) + 1 := by
    rwa [Fintype.card_fin]
  have hgram (i j : Fin (finrank ℝ F)) :
      pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0 :=
    (pseudoInner_eq_of_tangentBundle_eq (hY0 i) (hY0 j)).trans
      ((h.inner_mfderiv p (e i) (e j)).trans (he i j))
  have hs := sum_indexForm_smul_parallel_of_nonnull hm hb hg
    ((pseudoInner_eq_of_tangentBundle_eq h0 h0).trans_ne hk) hdim hY hgram
    (fun i ↦ (pseudoInner_eq_of_tangentBundle_eq h0 (hY0 i)).trans (hp (e i))) hf
  simp only [submanifoldIndexForm, Finset.sum_sub_distrib, hs, Fintype.card_fin,
    h.nullExpansion_eq_sum cov e he k]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (h.secondFundamentalFormAt_apply cov k _ _).trans ?_
  rw [map_smul, map_smul, smul_apply]
  have hpair (w : TangentSpace I (ι p)) :
      pseudoInner ℝ (f 0 • f 0 • w) k = f 0 ^ 2 * pseudoInner ℝ w k := by
    rw [real_pseudoInner_smul_left, real_pseudoInner_smul_left, sq, mul_assoc]
  exact hpair (h.shapeTensor cov p (e i) (e i))

/-- A violation of the weighted Ricci estimate produces a *single* positive-index transverse
field vanishing at the terminal endpoint. Its initial value is tangent to the immersion. -/
theorem exists_submanifoldIndexForm_pos_of_nonnull
    (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hk : pseudoInner ℝ k k ≠ 0)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + 1)
    (hneg : ∀ u : TangentSpace J p, u ≠ 0 → pseudoInner ℝ u u < 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hfb : f b = 0)
    (hlt : f 0 ^ 2 * h.nullExpansion cov p k +
      finrank ℝ F * (∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) <
        ∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) :
    ∃ (V : ∀ t, TangentSpace I (γ t)) (u : TangentSpace J p),
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc 0 b) ∧
      (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩ ∧ V b = 0 ∧
      (∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (T t) = 0) ∧
      0 < h.submanifoldIndexForm cov p k γ 0 b u u V V := by
  obtain ⟨e, he⟩ := exists_basis_pseudoInner_eq_neg_one hneg
  obtain ⟨Y, hY, hY0⟩ := exists_isParallelOn_mfderiv hb hg
    (ι := ι) (p := p) (congrArg TotalSpace.proj h0) e
  have hsum := h.sum_submanifoldIndexForm_smul_parallel_of_nonnull hm hb hg h0 hk hp hd
    e he hY hY0 hf
  have hpos := sub_pos.mpr (lt_sub_iff_add_lt.mpr hlt)
  rw [← hsum] at hpos
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (f := fun _ ↦ (0 : ℝ))
    (s := Finset.univ) (g := fun i ↦ h.submanifoldIndexForm cov p k γ 0 b
      (f 0 • e i) (f 0 • e i) (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t))
    (by simpa only [Finset.sum_const_zero] using! hpos)
  refine ⟨fun t ↦ f t • Y i t, f 0 • e i, ?_, ?_, by simp only [hfb, zero_smul], ?_, hi⟩
  · have : ContMDiffCovariantDerivative cov 0 :=
      cov.contMDiffCovariantDerivative_zero_of_one
    have hγ := hg.contMDiffOn_one (uniqueDiffOn_Icc hb)
    have : IsManifold I (↑(0 : ℕ∞) + (1 : ℕ∞ω)) M := by simp; infer_instance
    have : ContMDiffVectorBundle (↑(0 : ℕ∞) + (1 : ℕ∞ω)) E (TangentSpace I : M → Type _) I := by
      simp
      infer_instance
    have hX := (hY i).contMDiffOn (r := 0) ordConnected_Icc (by simpa using hγ)
    simp at hX
    intro t ht
    have hc : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) 1 f (Icc 0 b) t :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr (hf t ht)
    exact hc.smul_section_along (hX t ht)
  · rw [map_smul]
    exact tangentBundle_smul_eq_of_eq (f 0) (hY0 i)
  · intro t ht
    have hy := (hm.inner_eq_of_isParallelOn ordConnected_Icc hg.isParallelOn_velocityWithin
      (hY i) (left_mem_Icc.mpr hb.le) ht).trans
        ((pseudoInner_eq_of_tangentBundle_eq h0 (hY0 i)).trans (hp (e i)))
    let v : TangentSpace I (γ t) := T t
    suffices pseudoInner ℝ (f t • Y i t) v = 0 from this
    have hh : pseudoInner ℝ v (Y i t) = 0 := hy
    rw [real_pseudoInner_smul_left, real_pseudoInner_comm, hh, mul_zero]

end IsIsometricImmersion

end PseudoRiemannian
