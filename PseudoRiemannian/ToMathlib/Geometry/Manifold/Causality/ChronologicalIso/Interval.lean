/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Generic

/-!
# The local hypotheses on the squared interval

The mixed Hessian is minus the ordinary Hessian along the diagonal. The
implicit function theorem then separates distinct events from the vertex
and the criterion of Generic.lean applies on a whole neighborhood.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Set Filter Topology Module
open scoped ContDiff

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : W → W → ℝ} {p : W}

noncomputable def hessian (σ : W → W → ℝ) (p : W) :=
  fderiv ℝ (fun x => normal σ x p) p

/-- Conditions just at the diagonal, allowing the neighborhood to shrink with the
requested differentiability order. The signature will be used separately. -/
structure IntervalAt (σ : W → W → ℝ) (p : W) : Prop where
  smooth : ContDiffAt ℝ ∞ (Function.uncurry σ) (p, p)
  diag : ∀ᶠ x in 𝓝 p, σ x x = 0
  symm : ∀ᶠ z in 𝓝 (p, p), σ z.1 z.2 = σ z.2 z.1
  nonsingular : (hessian σ p).IsInvertible

theorem normal_diag_of (smooth : ContDiffAt ℝ 2 (Function.uncurry σ) (p,p))
    (diag : ∀ᶠ x in 𝓝 p, σ x x = 0) (symm : ∀ᶠ z in 𝓝 (p,p), σ z.1 z.2 = σ z.2 z.1) :
    ∀ᶠ x in 𝓝 p, normal σ x x = 0 := by
  have c := (smooth.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)
  have t : Tendsto (fun x : W => (x,x)) (𝓝 p) (𝓝 (p,p)) := tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [t.eventually c, t.eventually symm.eventually_nhds, diag.eventually_nhds] with x hx hs hd
  let A := fderiv ℝ (Function.uncurry σ) (x,x)
  have h : HasFDerivAt (Function.uncurry σ) A (x,x) := (hx.differentiableAt (by simp)).hasFDerivAt
  have h1 := h.comp (f := fun y => (y,x)) x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x x)
  have h2 := h.comp (f := fun y => (x,y)) x (hasFDerivAt_prodMk_right (𝕜 := ℝ) x x)
  have h3 := h.comp (f := fun y => (y,y)) x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_id x))
  have e1 := h2.unique (h1.congr_of_eventuallyEq
    (show (fun y => σ x y) =ᶠ[𝓝 x] fun y => σ y x from
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x x).continuousAt.eventually hs))
  have e2 := (h3.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (hd.mono fun _ h => h.symm)).unique
    (hasFDerivAt_const 0 _)
  ext v
  have e3 : A (0,v) = A (v,0) := DFunLike.congr_fun e1 v
  have e4 : A (v,v) = 0 := DFunLike.congr_fun e2 v
  rw [show (v,v) = (v,0) + (0,v) by simp, map_add, e3] at e4
  have eq : normal σ x x = A ∘L .inl ℝ W W := h1.fderiv
  rw [eq]
  change A (v,0) = 0
  linarith

theorem IntervalAt.normal_diag (S : IntervalAt σ p) : ∀ᶠ x in 𝓝 p, normal σ x x = 0 :=
  normal_diag_of (S.smooth.of_le (by simp)) S.diag S.symm

theorem IntervalAt.regular_normal (S : IntervalAt σ p) :
    ContDiffAt ℝ 2 (Function.uncurry (normal σ)) (p,p) := by
  have h := contDiffAt_infty.mp S.smooth 3
  have h1 := h.fderiv_right (m := 2) (by norm_num)
  refine (h1.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ W W))).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by simp)] with ⟨x,y⟩ hx
  exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun z => (z,y)) x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv

theorem IntervalAt.mixed (S : IntervalAt σ p) : fderiv ℝ (normal σ p) p = -hessian σ p := by
  let D := fderiv ℝ (Function.uncurry (normal σ)) (p,p)
  have h : HasFDerivAt _ D (p,p) := (S.regular_normal.differentiableAt two_ne_zero).hasFDerivAt
  have h1 : hessian σ p = D ∘L .inl ℝ W W :=
    (h.comp (f := fun y => (y,p)) p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p p)).fderiv
  have h2 : fderiv ℝ (normal σ p) p = D ∘L .inr ℝ W W :=
    (h.comp (f := fun y => (p,y)) p (hasFDerivAt_prodMk_right (𝕜 := ℝ) p p)).fderiv
  have h3 := h.comp (f := fun y => (y,y)) p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_id p))
  have h4 := (h3.congr_of_eventuallyEq (f₁ := fun _ => (0 : W →L[ℝ] ℝ)) (S.normal_diag.mono fun _ h => h.symm)).unique
    (hasFDerivAt_const 0 _)
  rw [h2, h1]
  refine ContinuousLinearMap.ext fun v => ?_
  have e : D (v,v) = 0 := DFunLike.congr_fun h4 v
  rw [show (v,v) = (v,0) + (0,v) by simp, map_add] at e
  exact eq_neg_of_add_eq_zero_right e

variable [FiniteDimensional ℝ W]

theorem invertible_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : W →L[ℝ] V} (hd : finrank ℝ W = finrank ℝ V) (hi : Function.Injective A) : A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi hd).toContinuousLinearEquiv, rfl⟩

theorem IntervalAt.mixed_inv (S : IntervalAt σ p) : (fderiv ℝ (normal σ p) p).IsInvertible := by
  rw [S.mixed]
  exact invertible_of_injective dual_dim.symm fun _ _ h => S.nonsingular.injective (neg_injective h)

theorem IntervalAt.flip_inv (S : IntervalAt σ p) : (fderiv ℝ (normal σ p) p).flip.IsInvertible := by
  refine invertible_of_injective dual_dim.symm fun x y h => sub_eq_zero.mp
    ((SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr fun l => ?_)
  obtain ⟨v, rfl⟩ := S.mixed_inv.surjective l
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun h v)

theorem IntervalAt.nonzero (S : IntervalAt σ p) :
    ∀ᶠ z in 𝓝 (p,p), normal σ z.1 z.2 ≠ 0 ↔ z.1 ≠ z.2 := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have h := S.regular_normal
  have hi : (fderiv ℝ (Function.uncurry (normal σ)) (p,p) ∘L .inr ℝ W W).IsInvertible := by
    have e : fderiv ℝ (normal σ p) p = _ :=
      ((h.differentiableAt two_ne_zero).hasFDerivAt.comp (f := fun y => (p,y)) p
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p p)).fderiv
    rw [← e]; exact S.mixed_inv
  have hu := h.eventually_apply_eq_iff_implicitFunction two_ne_zero hi
  have t : Tendsto (fun z : W × W => (z.1,z.1)) (𝓝 (p,p)) (𝓝 (p,p)) :=
    continuousAt_fst.tendsto.prodMk_nhds continuousAt_fst.tendsto
  filter_upwards [hu, t.eventually hu, continuousAt_fst.eventually S.normal_diag] with z hz hx h0
  have e := S.normal_diag.self_of_nhds
  have h1 := hx.mp (h0.trans e.symm)
  exact not_congr ⟨fun h2 => h1.symm.trans (hz.mp (h2.trans e.symm)), fun h2 => by rw [← h2, h0]⟩

omit [FiniteDimensional ℝ W] in
theorem regular_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : W → W → V}
    {n : ℕ} (h : ContDiffAt ℝ (n + 1) (Function.uncurry A) (p,p)) :
    ContDiffAt ℝ n (fun z : W × W => fderiv ℝ (A z.1) z.2) (p,p) := by
  have h1 := h.fderiv_right (m := n) le_rfl
  refine (h1.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inr ℝ W W))).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by simp)] with ⟨x,y⟩ hx
  exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => (x,z)) y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv

noncomputable def gauss (σ : W → W → ℝ) (x : W) :=
  conormal (fun y => σ y x) (normal σ x)

theorem IntervalAt.gauss_data (S : IntervalAt σ p) :
    ∀ᶠ z in 𝓝 (p,p), (fderiv ℝ (normal σ z.1) z.2).flip.IsInvertible ∧
      ContDiffAt ℝ 1 (gauss σ z.1) z.2 ∧ (fderiv ℝ (gauss σ z.1) z.2).IsInvertible := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let A (z : W × W) := (fderiv ℝ (normal σ z.1) z.2).flip
  let B : (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ := (ContinuousLinearMap.flipₗᵢ ℝ W W ℝ).toContinuousLinearEquiv
  have cb : ContDiff ℝ 1 B := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := W →L[ℝ] W →L[ℝ] ℝ)
    (F := W →L[ℝ] W →L[ℝ] ℝ) B
  have ha : ContDiffAt ℝ 1 A (p,p) :=
    cb.contDiffAt.comp (p,p)
      (by simpa using (regular_snd (A := normal σ) (n := 1) (p := p) (by norm_num; exact S.regular_normal)))
  have hi : (A (p,p)).IsInvertible := S.flip_inv
  have hv : ContDiffAt ℝ 1 (fun z => (A z).inverse) (p,p) :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) _ hi.contDiffAt_map_inverse ha
  have hg : ContDiffAt ℝ 1 (Function.uncurry (gauss σ)) (p,p) :=
    hv.clm_apply ((S.regular_normal.of_le one_le_two).comp (p,p) (contDiffAt_snd.prodMk contDiffAt_fst))
  have hgd : (fderiv ℝ (gauss σ p) p).IsInvertible := by
    have u : DifferentiableAt ℝ (fun y => (A (p,y)).inverse) p :=
      (hv.differentiableAt one_ne_zero).comp (f := fun y => (p,y)) p
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p p).differentiableAt
    have v : HasFDerivAt (fun y => normal σ y p) (hessian σ p) p :=
      ((S.regular_normal.differentiableAt two_ne_zero).comp (f := fun y => (y,p)) p
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p p).differentiableAt).hasFDerivAt
    have e := (u.hasFDerivAt.clm_apply v).fderiv
    change fderiv ℝ (gauss σ p) p = _ at e
    rw [e, S.normal_diag.self_of_nhds, map_zero, add_zero]
    exact invertible_of_injective rfl (hi.inverse.injective.comp S.nonsingular.injective)
  have hc : ContinuousAt (fun z : W × W => fderiv ℝ (gauss σ z.1) z.2) (p,p) :=
    (regular_snd (A := gauss σ) (n := 0) (by simpa using hg)).continuousAt
  filter_upwards [ha.continuousAt.eventually hi.eventually_nhds, hg.eventually (by simp),
    hc.eventually hgd.eventually_nhds] with z h1 h2 h3
  exact ⟨h1, ContDiffAt.comp (g := Function.uncurry (gauss σ)) (f := fun y => (z.1,y)) z.2 h2
    (contDiffAt_const.prodMk contDiffAt_id), h3⟩

theorem square_nhds {X : Type*} [TopologicalSpace X] {x : X} {P : X × X → Prop}
    (h : ∀ᶠ z in 𝓝 (x,x), P z) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, P (a,b) := by
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp h
  exact ⟨_, inter_mem hA hB, fun _ ha _ hb => hAB ha.1 hb.2⟩

theorem IntervalAt.cones (S : IntervalAt σ p) (hn : 3 ≤ finrank ℝ W) {k : ℕ} (hk : 2 ≤ k) :
    ∃ V ∈ 𝓝 p, ∀ U, IsOpen U → U ⊆ V → Cones k σ U := by
  have h1 := (contDiffAt_infty.mp S.smooth k).eventually (by simp)
  have h2 := S.regular_normal.eventually (by simp)
  obtain ⟨V,hV,h⟩ := square_nhds (S.symm.and (h1.and (S.nonzero.and (h2.and S.gauss_data))))
  refine ⟨V ∩ {x | σ x x = 0}, inter_mem hV S.diag, fun U ho hu => ?_⟩
  have good := fun x (hx : x ∈ U) y (hy : y ∈ U) => h x (hu hx).1 y (hu hy).1
  refine ⟨hk, ho, fun _ hx => (hu hx).2, fun x hx y hy => (good x hx y hy).1,
    fun x hx y hy => (good x hx y hy).2.1, fun x hx y hy => (good x hx y hy).2.2.1, ?_⟩
  intro x hx
  refine generic_normal hn ho (fun y hy => (good x hx y hy).1) ?_
    (fun y hy hne => (good y hy x hx).2.2.1.mpr hne.symm) ?_
    (fun y hy => (good x hx y hy).2.2.2.2.1) (fun y hy => (good x hx y hy).2.2.2.2.2.1)
    (fun y hy => (good x hx y hy).2.2.2.2.2.2)
  · intro y hy
    exact ContDiffAt.comp (g := Function.uncurry σ) (f := fun z => (z,x)) y
      ((good y hy x hx).2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k)))
      (contDiffAt_id.prodMk contDiffAt_const)
  · intro y hy
    exact ContDiffAt.comp (g := Function.uncurry (normal σ)) (f := fun z => (x,z)) y
      ((good x hx y hy).2.2.2.1.of_le one_le_two) (contDiffAt_const.prodMk contDiffAt_id)

end PseudoRiemannian.ChronologicalIso
