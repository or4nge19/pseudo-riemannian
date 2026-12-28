/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Regular

/-!
# General position without the Gauss lemma

At fixed x put N(y) = D₁σ(x,y) and F(y) = σ(y,x). Use N as coordinates.
The normal to F = 0 in these coordinates is G = (DN)⁻ᵀ DF. If a piece of
the cone lies in a hyperplane in N coordinates, its normals G lie in a
line. In dimension at least three this contradicts invertibility of DG.
Only the second derivatives of σ on the diagonal will need to be computed.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Set Filter Topology Module

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F : W → ℝ} {N : W → W →L[ℝ] ℝ} {q : W}

theorem multipliers {φ : W → ℝ} {D A : W →L[ℝ] ℝ} (hf : HasStrictFDerivAt F D q)
    (hφ : HasStrictFDerivAt φ A q) (h : ∀ᶠ y in 𝓝 q, F y = F q → φ y = φ q) :
    ∃ a b : ℝ, (a, b) ≠ 0 ∧ a • D + b • A = 0 := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have he : IsLocalMinOn φ {y | F y = F q} q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with y hy hy' using (hy' hy).ge
  exact IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (.inl he) hf hφ

/-- An immersion of a regular hypersurface into a line would give an
injection of the ambient tangent space into the plane. -/
theorem not_line (hn : 3 ≤ finrank ℝ W)
    {D : W →L[ℝ] ℝ} (hf : HasStrictFDerivAt F D q) (hd : D ≠ 0)
    {G : W → W} {B : W →L[ℝ] W} (hg : HasStrictFDerivAt G B q) (hb : Function.Injective B)
    {w : W} (hw : w ≠ 0) (h : ∀ᶠ y in 𝓝 q, F y = F q → ∃ c : ℝ, G y = c • w) : False := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hw
  let L := D.prod (l.comp B)
  have hi : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv₁ : D v = 0 := congrArg Prod.fst hv
    have hv₂ : l (B v) = 0 := congrArg Prod.snd hv
    apply hb
    rw [map_zero]
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr ?_
    intro m
    let u : W →L[ℝ] ℝ := l w • m - m w • l
    have hu : ∀ᶠ y in 𝓝 q, F y = F q → u (G y) = 0 := by
      filter_upwards [h] with y hy hy'
      obtain ⟨c, hc⟩ := hy hy'
      rw [hc, map_smul]
      simp [u, mul_comm]
    obtain ⟨a,b,hab,e⟩ := multipliers hf (u.hasStrictFDerivAt.comp q hg)
      (hu.mono fun y hy ey => (hy ey).trans (hu.self_of_nhds rfl).symm)
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at e
      exact hab (Prod.ext ((smul_eq_zero.mp e).resolve_right hd) h0)
    have e' := DFunLike.congr_fun e v
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, zero_apply, smul_eq_mul, hv₁, mul_zero, zero_add,
      u, sub_apply, hv₂, sub_zero] at e'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hb0)).resolve_left hl
  have hle := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hi
  rw [finrank_prod, finrank_self] at hle
  omega

/-- The gradient of F in N coordinates. -/
noncomputable def conormal (F : W → ℝ) (N : W → W →L[ℝ] ℝ) (y : W) : W :=
  (fderiv ℝ N y).flip.inverse (fderiv ℝ F y)

theorem line_of_hyperplane {w : W} (hw : w ≠ 0)
    (hf : ContDiffAt ℝ 1 F q) (hn : ContDiffAt ℝ 1 N q) (hi : (fderiv ℝ N q).flip.IsInvertible)
    (h : ∀ᶠ y in 𝓝 q, F y = F q → N y w = 0) : ∃ c : ℝ, conormal F N q = c • w := by
  have h1 := hn.hasStrictFDerivAt (hn.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have h2 : HasStrictFDerivAt (fun y => N y w) ((fderiv ℝ N q).flip w) q := by
    simpa using h1.clm_apply (hasStrictFDerivAt_const w q)
  obtain ⟨a,b,hab,e⟩ := multipliers
    (hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero) h2
    (h.mono fun y hy ey => (hy ey).trans (h.self_of_nhds rfl).symm)
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, zero_smul, zero_add] at e
    have hne : (fderiv ℝ N q).flip w ≠ 0 := fun h0 => hw (hi.injective (h0.trans (map_zero _).symm))
    exact hab (Prod.ext ha ((smul_eq_zero.mp e).resolve_right hne))
  have h3 := congrArg (fderiv ℝ N q).flip.inverse e
  rw [map_add, map_smul, map_smul, hi.inverse_apply_self, map_zero] at h3
  refine ⟨a⁻¹ * -b, ?_⟩
  rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left h3, inv_smul_smul₀ ha]
  rfl

/-- The criterion for generic normals on a punctured cone. -/
theorem generic_normal {U : Set W} {σ : W → W → ℝ} {p : W} (hn : 3 ≤ finrank ℝ W) (ho : IsOpen U)
    (hs : ∀ y ∈ U, σ p y = σ y p)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 1 (fun z => σ z p) y)
    (hd : ∀ y ∈ U, p ≠ y → normal σ y p ≠ 0)
    (hc : ∀ y ∈ U, ContDiffAt ℝ 1 (normal σ p) y)
    (hi : ∀ y ∈ U, (fderiv ℝ (normal σ p) y).flip.IsInvertible)
    (hg : ∀ y ∈ U, ContDiffAt ℝ 1 (conormal (fun z => σ z p) (normal σ p)) y)
    (hb : ∀ y ∈ U, (fderiv ℝ (conormal (fun z => σ z p) (normal σ p)) y).IsInvertible) :
    Generic fun q : Cone σ U p => normal σ p q := by
  intro P hP
  have c : Continuous fun q : Cone σ U p => normal σ p q :=
    continuous_iff_continuousAt.mpr fun q =>
      (hc _ q.2.1).continuousAt.comp (continuous_induced_dom.continuousAt)
  refine ⟨(P.isClosed_of_finiteDimensional.preimage c).isOpen_compl, ?_⟩
  obtain ⟨w, hw, he⟩ := exists_annihilated hP
  intro q
  by_contra h
  rw [mem_closure_iff_frequently, not_frequently] at h
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp h
  let F (z : W) := σ z p
  have hq : F q = 0 := (hs _ q.2.1).symm.trans q.2.2.1
  have hz : ∀ᶠ y in 𝓝 q.val, F y = F q → normal σ p y w = 0 := by
    filter_upwards [Metric.ball_mem_nhds _ hε, ho.eventually_mem q.2.1, eventually_ne_nhds q.2.2.2.symm]
      with y hy hy' hy'' hfy
    let r : Cone σ U p := ⟨y, hy', (hs _ hy').trans (hfy.trans hq), hy''.symm⟩
    exact he _ (not_not.mp (heps (y := r) hy))
  have h1 := hf _ q.2.1
  have h2 := hg _ q.2.1
  refine not_line hn (h1.hasStrictFDerivAt (h1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
    (hd _ q.2.1 q.2.2.2) (h2.hasStrictFDerivAt (h2.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
      (hb _ q.2.1).injective hw ?_
  filter_upwards [hz.eventually_nhds, ho.eventually_mem q.2.1] with y hy hy' hfy
  exact line_of_hyperplane hw (hf _ hy') (hc _ hy') (hi _ hy')
    (hy.mono fun z hz h => hz (h.trans hfy))

end PseudoRiemannian.ChronologicalIso
