/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Local

/-!
# The positive conformal factor

Compare the quadratic forms on a time vector a and its orthogonal
complement. On each plane through a the signs on the two sides of
the light cone determine the two null slopes.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Filter Set Topology Module

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {B C : W →L[ℝ] W →L[ℝ] ℝ}

theorem Lorentz.nonsingular [FiniteDimensional ℝ W] (h : Lorentz B) (hs : ∀ x y, B x y = B y x) :
    B.IsInvertible := by
  obtain ⟨a,-,ha⟩ := h
  refine invertible_of_injective dual_dim.symm ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  by_contra e
  have hp := ha v e (by rw [hs, hv, zero_apply])
  simp [hv] at hp

/-- Only weak sign implications are available from taking limits. -/
theorem proportional (h : Lorentz B) (hs : ∀ x y, B x y = B y x) (ht : ∀ x y, C x y = C y x)
    (hne : ∃ v, C v v < 0)
    (hcomp : ∀ v, (B v v < 0 → C v v ≤ 0) ∧ (0 < B v v → 0 ≤ C v v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, C v v = c * B v v := by
  obtain ⟨a,ha,hpos⟩ := h
  let c := C a a / B a a
  have ec : C a a = c * B a a := (div_mul_cancel₀ _ ha.ne).symm
  have light : ∀ u, B a u = 0 → B u u = -B a a → C (a + u) (a + u) = 0 := by
    intro u hu hu'
    let f (r : ℝ) := C (a + r • u) (a + r • u)
    have hc : Continuous f := by unfold f; fun_prop
    have e : ∀ r : ℝ, B (a + r • u) (a + r • u) = B a a * (1 - r ^ 2) := by
      intro r
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hs u a, hu, hu']
      ring
    have h1 : f 1 ≤ 0 := by
      refine le_of_tendsto (hc.continuousWithinAt (s := Iio 1) (x := 1)).tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      apply (hcomp (a + r • u)).1
      rw [e]
      exact mul_neg_of_neg_of_pos ha (by nlinarith [hr.1,hr.2])
    have h2 : 0 ≤ f 1 := by
      refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      apply (hcomp (a + r • u)).2
      rw [e]
      exact mul_pos_of_neg_of_neg ha (by nlinarith [show 1 < r from hr])
    simpa [f] using le_antisymm h1 h2
  have spatial : ∀ v, B a v = 0 → C a v = 0 ∧ C v v = c * B v v := by
    intro v hv
    by_cases h0 : v = 0
    · simp [h0]
    have hp := hpos v h0 hv
    let r := Real.sqrt (-B a a / B v v)
    have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr ha) hp)
    have er : r * (r * B v v) = -B a a := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (div_pos (neg_pos.mpr ha) hp).le, div_mul_cancel₀ _ hp.ne']
    have h1 := light (r • v) (by simp [hv]) (by simpa only [map_smul, smul_apply, smul_eq_mul])
    have h2 := light (-(r • v)) (by simp [hv]) (by simp [map_smul, smul_apply, er])
    simp only [map_add, add_apply, map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, ht v a] at h1 h2
    constructor
    · exact (mul_eq_zero.mp (show r * C a v = 0 by linarith)).resolve_left hr.ne'
    · apply mul_left_cancel₀ (mul_ne_zero hr.ne' hr.ne')
      linear_combination h1 / 2 + h2 / 2 - c * er - ec
  have all : ∀ v, C v v = c * B v v := by
    intro v
    let t := B a v / B a a
    let w := v - t • a
    have hw : B a w = 0 := by
      rw [show w = v - t • a from rfl, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha.ne, sub_self]
    obtain ⟨h1,h2⟩ := spatial w hw
    rw [show v = w + t • a by simp [w]]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hs w a, ht w a, hw, h1, h2, ec]
    ring
  have hc : 0 ≤ c := div_nonneg_of_nonpos (hcomp a |>.1 ha) ha.le
  refine ⟨c, hc.lt_of_ne ?_, all⟩
  obtain ⟨v,hv⟩ := hne
  intro he
  rw [all, ← he, zero_mul] at hv
  exact lt_irrefl _ hv

variable {W' : Type u} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
  {σ : W → W → ℝ} {τ : W' → W' → ℝ} {p : W} {f : OpenPartialHomeomorph W W'}

open scoped ContDiff

/-- The metric comparison only uses two derivatives. This also applies to
limit waves for which an independent proof yields exactly this regularity. -/
theorem conformal_of_regular (S : IntervalAt σ p)
    (sm : ContDiffAt ℝ 2 (Function.uncurry τ) (f p,f p))
    (diag : ∀ᶠ y in 𝓝 (f p), τ y y = 0)
    (symm : ∀ᶠ z in 𝓝 (f p,f p), τ z.1 z.2 = τ z.2 z.1)
    (hs : Lorentz (hessian σ p)) (ht : Lorentz (hessian τ (f p)))
    (he : finrank ℝ W' = finrank ℝ W) (hp : p ∈ f.source)
    (h : SameSign f σ τ p) (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 f.symm (f p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, hessian τ (f p) (fderiv ℝ f p v) (fderiv ℝ f p v) = c * hessian σ p v v := by
  let D := fderiv ℝ f p
  have hi : Function.Injective D := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have eq : id =ᶠ[𝓝 p] f.symm ∘ f := by
      filter_upwards [f.open_source.eventually_mem hp] with x hx using (f.left_inv hx).symm
    have h1 := (((hg.differentiableAt (by simp)).hasFDerivAt.comp p
      (hf.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq eq).unique (hasFDerivAt_id (𝕜 := ℝ) p)
    have e : fderiv ℝ f.symm (f p) (D v) = v := DFunLike.congr_fun h1 v
    rw [← e, hv, map_zero]
  obtain ⟨a,ha,-⟩ := ht
  obtain ⟨v,rfl⟩ := (invertible_of_injective he.symm hi).surjective a
  have hT : ContDiffAt ℝ 2 (fun y => τ y (f p)) (f p) :=
    ContDiffAt.comp (g := Function.uncurry τ) (f := fun y => (y,f p)) _ sm
      (contDiffAt_id.prodMk contDiffAt_const)
  exact proportional (C := (hessian τ (f p)).bilinearComp D D) hs S.symm_hessian
    (fun x y => hT.isSymmSndFDerivAt (by simp) (D x) (D y)) ⟨v, ha⟩
    (compare_sign S sm diag symm hf h)

/-- Local HKMM. No smoothness of the homeomorphism is assumed. -/
theorem local_hkmm (S : IntervalAt σ p) (T : IntervalAt τ (f p))
    (hs : Lorentz (hessian σ p)) (ht : Lorentz (hessian τ (f p)))
    (hn : 3 ≤ finrank ℝ W) (he : finrank ℝ W' = finrank ℝ W) (hp : p ∈ f.source)
    (h : SameSign f σ τ p) :
    ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ f.symm (f p) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ v, hessian τ (f p) (fderiv ℝ f p v) (fderiv ℝ f p v) = c * hessian σ p v v := by
  have hf := regular S T hs hn he hp h
  have ht' := f.map_source hp
  have h' : SameSign f.symm τ σ (f p) := by
    have t : Tendsto f.symm (𝓝 (f p)) (𝓝 p) := by
      simpa only [f.left_inv hp] using (f.continuousAt_symm ht').tendsto
    filter_upwards [((t.comp continuousAt_fst.tendsto).prodMk_nhds
      (t.comp continuousAt_snd.tendsto)).eventually h, (f.open_target.prod f.open_target).mem_nhds
        (show (f p, f p) ∈ f.target ×ˢ f.target from ⟨ht',ht'⟩)] with ⟨x,y⟩ hz hxy
    simpa only [Function.comp_apply, f.right_inv hxy.1, f.right_inv hxy.2] using hz.symm
  have hg := regular T (by rw [f.left_inv hp]; exact S : IntervalAt σ (f.symm (f p))) ht
    (by omega) he.symm ht' h'
  exact ⟨hf,hg, conformal_of_regular S (T.smooth.of_le (by simp)) T.diag T.symm hs ht he hp h
    (hf.of_le (by simp)) (hg.of_le (by simp))⟩

end PseudoRiemannian.ChronologicalIso
