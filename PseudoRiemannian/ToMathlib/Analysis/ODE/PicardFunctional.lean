/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Calculus.Nemytskii
public import PseudoRiemannian.ToMathlib.Analysis.ODE.VolterraOperator
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth dependence of ODE solutions on initial conditions (Robbin's route)

Following Robbin (1968), smooth dependence of solutions of `γ' = f (γ)` on the initial condition
is obtained from the implicit function theorem in Banach spaces, applied to the *Picard
functional*

`Φ (x, γ) = γ - const x - V (f ∘ γ)`,

on `E × C(Icc a b, E)`, where `V = ODE.volterraCLM ℝ t₀` is the Volterra primitive operator and
`f ∘ γ` is the Nemytskii image `ContinuousMap.nemytskii f γ`.  Zeros of `Φ` are exactly the
solution curves of the initial value problem `γ (t₀) = x`, `γ' = f (γ)` (in integrated form), the
functional is `C^n` when `f` is, and its partial derivative in the curve slot at `(x₀, γ₀)` is
`id - V ∘ (fderiv f ∘ γ₀ ·)`, which is invertible by a Neumann series whenever the interval is
short enough.  The implicit function `x ↦ γ_x` is then a `C^n` local solution map.

## Main definitions and results

* `ODE.picardFunctional`: the Robbin functional `Φ` above.
* `ODE.contDiffAt_picardFunctional`: `Φ` is `C^n` at `(x₀, γ₀)` when `f` is `C^n` on an open set
  containing the range of `γ₀` (any `n ≠ ω`).
* `ODE.fderiv_picardFunctional_comp_inr`: the partial derivative of `Φ` in the curve slot is
  `id - volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)`.
* `ODE.isInvertible_fderiv_picardFunctional_comp_inr`: this partial derivative is invertible when
  `‖volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)‖ < 1`; the norm-product sufficient
  condition `max (b - t₀) (t₀ - a) * ‖nemytskii (fderiv ℝ f) γ₀‖ < 1` is provided by
  `ODE.norm_volterraCLM_comp_clmApplyL_le`.
* `ODE.picardFunctional_eq_zero_iff`: zeros of `Φ (x, ·)` are exactly the curves with `γ t₀ = x`
  solving `γ' = f (γ)` on `Icc a b`.
* `ODE.localFlow`: the implicit function `x ↦ γ_x`, with readouts
  `ODE.contDiffAt_localFlow` (`C^n` dependence on the initial condition),
  `ODE.localFlow_apply_self` (`γ_{x₀} = γ₀`),
  `ODE.eventually_localFlow_solves` (for all `x` near `x₀`, `γ_x` solves the IVP at `x`),
  `ODE.contDiffAt_localFlow_apply` (the per-time flow map `x ↦ γ_x t` is `C^n`), and
  `ODE.eventually_picardFunctional_eq_zero_iff_localFlow` (local uniqueness).

## References

* J. W. Robbin, *On the existence theorem for differential equations*,
  Proc. Amer. Math. Soc. 19 (1968), 1005–1006.

## Provenance

Ported from AutoFormalizer (`Axiomatic_AI`, Apache 2.0),
`Noether/Mathlib/Analysis/ODE/PicardFunctional.lean` at commit `e6a5f970` (Lean v4.33.0, Mathlib
`c92631ba`). Pin adaptations: module system (`public import`, `@[expose] public section`);
`norm_volterraCLM_comp_clmApplyL_le` bounds `‖clmApplyL g‖` pointwise instead of through the norm
of the bilinear map `clmApplyL`, which needed a raised `maxSynthPendingDepth`;
`ContinuousMap.isOpen_setOf_range_subset` renamed `isOpen_setOfPred_range_subset`. Statements
unchanged.
-/

@[expose] public section

open Function Set Filter Topology ContinuousMap
open scoped ContDiff

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-! ### The Picard functional -/

/-- **The Robbin–Picard functional** on `E × C(Icc a b, E)`:
`Φ (x, γ) = γ - const x - volterraCLM ℝ t₀ (nemytskii f γ)`.  Its zeros in the curve slot are the
solutions of the initial value problem `γ (t₀) = x`, `γ' = f (γ)` (see
`ODE.picardFunctional_eq_zero_iff`), and smooth dependence of solutions on `x` is obtained by
applying the implicit function theorem to it (see `ODE.localFlow`). -/
noncomputable def picardFunctional (t₀ : Icc a b) (f : E → E) (p : E × C(Icc a b, E)) :
    C(Icc a b, E) :=
  p.2 - ContinuousLinearMap.const ℝ (Icc a b) p.1 - volterraCLM ℝ t₀ (nemytskii f p.2)

@[simp]
theorem picardFunctional_apply (t₀ : Icc a b) (f : E → E) (x : E) (γ : C(Icc a b, E)) :
    picardFunctional t₀ f (x, γ) =
      γ - ContinuousLinearMap.const ℝ (Icc a b) x - volterraCLM ℝ t₀ (nemytskii f γ) :=
  rfl

variable {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}

/-- The Picard functional of a `C^n` vector field (`n ≠ ω`) is `C^n` at every point `(x₀, γ₀)`
whose curve has range inside the regularity domain. -/
theorem contDiffAt_picardFunctional (t₀ : Icc a b) (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    ContDiffAt ℝ n (picardFunctional t₀ f) (x₀, γ₀) := by
  have h2 : ContDiffAt ℝ n
      (fun p : E × C(Icc a b, E) => ContinuousLinearMap.const ℝ (Icc a b) p.1) (x₀, γ₀) :=
    ((ContinuousLinearMap.const ℝ (Icc a b)).comp
      (ContinuousLinearMap.fst ℝ E C(Icc a b, E))).contDiff.contDiffAt
  have h3 : ContDiffAt ℝ n
      (fun p : E × C(Icc a b, E) => volterraCLM ℝ t₀ (nemytskii f p.2)) (x₀, γ₀) :=
    (volterraCLM ℝ t₀).contDiff.contDiffAt.comp (x₀, γ₀)
      ((contDiffAt_nemytskii hn hU hf hγ₀).comp (x₀, γ₀) contDiffAt_snd)
  exact (contDiffAt_snd.sub h2).sub h3

/-! ### The partial derivative in the curve slot -/

/-- The Picard functional of a `C¹` vector field is differentiable, with derivative
`(x, γ) ↦ γ - const x - V ((fderiv ℝ f ∘ γ₀) · γ)`. -/
theorem hasFDerivAt_picardFunctional (t₀ : Icc a b) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    HasFDerivAt (picardFunctional t₀ f)
      (ContinuousLinearMap.snd ℝ E C(Icc a b, E) -
        (ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.fst ℝ E C(Icc a b, E)) -
        (volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderiv ℝ f) γ₀)).comp
          (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))) (x₀, γ₀) := by
  have h2 : HasFDerivAt
      (fun p : E × C(Icc a b, E) => ContinuousLinearMap.const ℝ (Icc a b) p.1)
      ((ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.fst ℝ E C(Icc a b, E)))
      (x₀, γ₀) :=
    ((ContinuousLinearMap.const ℝ (Icc a b)).comp
      (ContinuousLinearMap.fst ℝ E C(Icc a b, E))).hasFDerivAt
  have hgN : HasFDerivAt (ContinuousMap.nemytskii f)
      (clmApplyL (nemytskii (fderiv ℝ f) γ₀)) γ₀ := hasFDerivAt_nemytskii hU hf hγ₀
  have hsnd : HasFDerivAt (Prod.snd : E × C(Icc a b, E) → C(Icc a b, E))
      (ContinuousLinearMap.snd ℝ E C(Icc a b, E)) (x₀, γ₀) := hasFDerivAt_snd
  have hN : HasFDerivAt
      (ContinuousMap.nemytskii f ∘ (Prod.snd : E × C(Icc a b, E) → C(Icc a b, E)))
      ((clmApplyL (nemytskii (fderiv ℝ f) γ₀)).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E))) (x₀, γ₀) := hgN.comp (x₀, γ₀) hsnd
  have h3c : HasFDerivAt
      (⇑(volterraCLM ℝ t₀) ∘ ContinuousMap.nemytskii f ∘
        (Prod.snd : E × C(Icc a b, E) → C(Icc a b, E)))
      ((volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderiv ℝ f) γ₀)).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))) (x₀, γ₀) :=
    (volterraCLM ℝ t₀).hasFDerivAt.comp (x₀, γ₀) hN
  have h3 : HasFDerivAt (fun p : E × C(Icc a b, E) => volterraCLM ℝ t₀ (nemytskii f p.2))
      ((volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderiv ℝ f) γ₀)).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))) (x₀, γ₀) := h3c
  exact (hasFDerivAt_snd.sub h2).sub h3

/-- **The partial derivative of the Picard functional in the curve slot** at `(x₀, γ₀)` is
`id - volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)`. -/
theorem fderiv_picardFunctional_comp_inr (t₀ : Icc a b) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    (fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
        (ContinuousLinearMap.inr ℝ E C(Icc a b, E)) =
      ContinuousLinearMap.id ℝ C(Icc a b, E) -
        (volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀)) := by
  rw [(hasFDerivAt_picardFunctional t₀ hU hf hγ₀ x₀).fderiv]
  ext g t
  simp

/-! ### Invertibility of the partial derivative -/

/-- Norm bound for the field-dependent part of the curve-slot derivative of the Picard
functional: composing the Volterra primitive with pointwise application of a continuous family of
operators contracts by the interval length times the sup-norm of the family. -/
theorem norm_volterraCLM_comp_clmApplyL_le (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E)) :
    ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖ ≤ max (b - t₀) (t₀ - a) * ‖g‖ := by
  have h2 : ‖(clmApplyL g : C(Icc a b, E) →L[ℝ] C(Icc a b, E))‖ ≤ ‖g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun h ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg h))).2 fun t ↦ ?_
    rw [clmApplyL_apply]
    exact ((g t).le_opNorm (h t)).trans (mul_le_mul (g.norm_coe_le_norm t)
      (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
  calc ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖
      ≤ ‖(volterraCLM ℝ t₀ : C(Icc a b, E) →L[ℝ] C(Icc a b, E))‖ * ‖clmApplyL g‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max (b - t₀) (t₀ - a) * ‖g‖ :=
        mul_le_mul (norm_volterraCLM_le ℝ t₀) h2 (ContinuousLinearMap.opNorm_nonneg _)
          (le_max_of_le_left (sub_nonneg.2 t₀.2.2))

/-- Sufficient smallness condition for the Neumann-series hypothesis of `ODE.localFlow`: if the
operator family `g` is pointwise bounded by `K₀` and the interval length times `K₀` is less than
one, the composed operator is a contraction. -/
theorem norm_volterraCLM_comp_clmApplyL_lt_one [CompleteSpace E]
    (t₀ : Icc a b) {g : C(Icc a b, E →L[ℝ] E)} {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hg : ∀ t, ‖g t‖ ≤ K₀) (hT : max (b - t₀) (t₀ - a) * K₀ < 1) :
    ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖ < 1 :=
  calc ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖
      ≤ max (b - t₀) (t₀ - a) * ‖g‖ := norm_volterraCLM_comp_clmApplyL_le t₀ g
    _ ≤ max (b - t₀) (t₀ - a) * K₀ := by
        refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hK₀).2 hg) ?_
        exact le_max_of_le_left (sub_nonneg.2 t₀.2.2)
    _ < 1 := hT

/-- **Invertibility of the curve-slot derivative of the Picard functional**: if the composed
operator `volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)` has norm `< 1`, the partial
derivative `id - ⋯` is invertible via the Neumann series. -/
theorem isInvertible_fderiv_picardFunctional_comp_inr [CompleteSpace E] (t₀ : Icc a b)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    ((fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E))).IsInvertible := by
  rw [fderiv_picardFunctional_comp_inr t₀ hU hf hγ₀ x₀]
  set A := (volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀)) with hA
  have hu : ((C(Icc a b, E) →L[ℝ] C(Icc a b, E)))ˣ := Units.oneSub A hlt
  refine ⟨ContinuousLinearEquiv.ofUnit ⟨1 - A, (Units.oneSub A hlt).inv, ?_, ?_⟩, ?_⟩
  · exact (Units.oneSub A hlt).val_inv
  · exact (Units.oneSub A hlt).inv_val
  · rw [← ContinuousLinearMap.one_def]
    rfl

/-- Variant of `ODE.isInvertible_fderiv_picardFunctional_comp_inr` with the norm-product
sufficient condition: interval length times the sup-norm of `fderiv ℝ f` along `γ₀` less
than one. -/
theorem isInvertible_fderiv_picardFunctional_comp_inr_of_norm_lt [CompleteSpace E]
    (t₀ : Icc a b) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : max (b - t₀) (t₀ - a) * ‖nemytskii (fderiv ℝ f) γ₀‖ < 1) :
    ((fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E))).IsInvertible :=
  isInvertible_fderiv_picardFunctional_comp_inr t₀ hU hf hγ₀ x₀
    ((norm_volterraCLM_comp_clmApplyL_le t₀ _).trans_lt hlt)

/-! ### The zero set of the Picard functional -/

/-- Algebraic rearrangement: `Φ (x, γ) = 0` iff `γ` satisfies the fixed-point (integral)
equation `γ = const x + volterraCLM ℝ t₀ (nemytskii f γ)`. -/
theorem picardFunctional_eq_zero_iff_eq_add (t₀ : Icc a b) (f : E → E) (x : E)
    (γ : C(Icc a b, E)) :
    picardFunctional t₀ f (x, γ) = 0 ↔
      γ = ContinuousLinearMap.const ℝ (Icc a b) x + volterraCLM ℝ t₀ (nemytskii f γ) := by
  rw [picardFunctional_apply, sub_sub, sub_eq_zero]

/-- **Zeros of the Picard functional are exactly the IVP solutions**: for a continuous vector
field `f` and a curve `γ` with range inside the continuity domain, `Φ (x, γ) = 0` iff
`γ t₀ = x` and (the `projIcc`-extension of) `γ` has derivative `f (γ t)` within `Icc a b` at
every `t ∈ Icc a b`. -/
theorem picardFunctional_eq_zero_iff [CompleteSpace E] (t₀ : Icc a b)
    (hf : ContinuousOn f U) {γ : C(Icc a b, E)} (hγ : range ⇑γ ⊆ U) (x : E) :
    picardFunctional t₀ f (x, γ) = 0 ↔
      γ t₀ = x ∧ ∀ t : Icc a b,
        HasDerivWithinAt (fun s : ℝ => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) (f (γ t))
          (Icc a b) (t : ℝ) := by
  have hNγ : ∀ t : Icc a b, nemytskii f γ t = f (γ t) :=
    nemytskii_apply_of_range_subset hf hγ
  constructor
  · intro h
    rw [picardFunctional_eq_zero_iff_eq_add] at h
    refine ⟨by rw [h]; simp, fun t => ?_⟩
    have hV : HasDerivWithinAt
        (fun u : ℝ =>
          x + volterraCLM ℝ t₀ (nemytskii f γ) (projIcc a b (le_trans t₀.2.1 t₀.2.2) u))
        (f (γ t)) (Icc a b) (t : ℝ) := by
      have h' := (hasDerivWithinAt_volterraCLM_apply ℝ t₀ (nemytskii f γ) t.2).const_add x
      rwa [Subtype.coe_eta, hNγ t] at h'
    refine hV.congr (fun y _ => ?_) ?_
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  · rintro ⟨ht₀x, hd⟩
    rw [picardFunctional_eq_zero_iff_eq_add]
    have hc : Continuous fun s : Icc a b => f (γ s) :=
      hf.comp_continuous γ.continuous fun s => hγ (mem_range_self s)
    have hNeq : (⟨fun s : Icc a b => f (γ s), hc⟩ : C(Icc a b, E)) = nemytskii f γ :=
      ContinuousMap.ext fun s => (hNγ s).symm
    have hαeq : ∀ u : ℝ, ∀ hu : u ∈ Icc a b,
        γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) u) = γ ⟨u, hu⟩ := fun u hu =>
      congrArg γ (projIcc_of_mem _ hu)
    ext t
    have hsol : picard (fun _ y => f y) t₀
          (γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t₀ : ℝ)))
          (fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t
        = γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t : ℝ)) := by
      refine picard_eq_of_hasDerivAt (f := fun _ y => f y) (t₀ := (t₀ : ℝ))
        (α := fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) (u := U) (t := (t : ℝ))
        ?_ ?_ ?_
      · exact hf.comp continuous_snd.continuousOn fun p hp => hp.2
      · intro t' ht'
        have ht'' : t' ∈ Icc a b := uIcc_subset_Icc t₀.2 t.2 ht'
        have hd' := (hd ⟨t', ht''⟩).mono (uIcc_subset_Icc t₀.2 t.2)
        show HasDerivWithinAt _ (f (γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) t'))) _ _
        rwa [hαeq t' ht'']
      · exact fun t' _ => hγ (mem_range_self _)
    have e₀ : γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t₀ : ℝ)) = x := by
      rw [hαeq (t₀ : ℝ) t₀.2, Subtype.coe_eta]; exact ht₀x
    have eₜ : γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t : ℝ)) = γ t := by
      rw [hαeq (t : ℝ) t.2, Subtype.coe_eta]
    rw [e₀, eₜ] at hsol
    have hkey : picard (fun _ y => f y) t₀ x
        (fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t =
        x + volterraCLM ℝ t₀ (nemytskii f γ) t := by
      rw [← hNeq]
      exact picard_eq_add_volterraCLM ℝ (fun _ y => f y) t₀ x γ hc t
    calc γ t = picard (fun _ y => f y) t₀ x
          (fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t := hsol.symm
      _ = x + volterraCLM ℝ t₀ (nemytskii f γ) t := hkey
      _ = (ContinuousLinearMap.const ℝ (Icc a b) x + volterraCLM ℝ t₀ (nemytskii f γ)) t := by
          simp

/-! ### The local solution map -/

section LocalFlow

variable [CompleteSpace E]

/-- **The local solution map of the initial value problem** (Robbin): given a `C^n` vector field
`f` (with `n ≠ 0`, `n ≠ ω`) on an open set `U`, a base curve `γ₀` with range inside `U`, and an
interval short enough that the curve-slot derivative of the Picard functional is invertible, the
implicit function theorem produces a map `E → C(Icc a b, E)` sending an initial condition `x`
near `x₀` to a solution curve of `γ (t₀) = x`, `γ' = f (γ)`.

Readouts: `ODE.contDiffAt_localFlow` (`C^n` dependence on the initial condition),
`ODE.localFlow_apply_self`, `ODE.eventually_picardFunctional_localFlow_eq_zero`,
`ODE.eventually_localFlow_solves`, `ODE.contDiffAt_localFlow_apply`, and
`ODE.eventually_picardFunctional_eq_zero_iff_localFlow`. -/
noncomputable def localFlow (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    E → C(Icc a b, E) :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

variable (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω) (hU : IsOpen U)
  (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
  (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1)

/-- **Smooth dependence on initial conditions**: the local solution map is `C^n` at the base
initial condition. -/
theorem contDiffAt_localFlow :
    ContDiffAt ℝ n (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).contDiffAt_implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

/-- At the base initial condition, the local solution map returns the base curve. -/
theorem localFlow_apply_self :
    localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x₀ = γ₀ :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).implicitFunction_apply_self hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

/-- The local solution map produces zeros of the Picard functional near a base zero. -/
theorem eventually_picardFunctional_localFlow_eq_zero
    (hzero : picardFunctional t₀ f (x₀, γ₀) = 0) :
    ∀ᶠ x in 𝓝 x₀, picardFunctional t₀ f (x, localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x) = 0 := by
  have h := (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).eventually_apply_implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)
  rw [hzero] at h
  exact h

/-- **Local uniqueness**: near `(x₀, γ₀)`, the zeros of the Picard functional are exactly the
graph of the local solution map. -/
theorem eventually_picardFunctional_eq_zero_iff_localFlow
    (hzero : picardFunctional t₀ f (x₀, γ₀) = 0) :
    ∀ᶠ p in 𝓝 (x₀, γ₀), picardFunctional t₀ f p = 0 ↔
      localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt p.1 = p.2 := by
  have h := (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀
      x₀).eventually_apply_eq_iff_implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)
  rw [hzero] at h
  exact h

/-- **Smooth dependence of the time-`t` flow map on initial conditions**: for every fixed time
`t`, the map `x ↦ (localFlow ⋯ x) t` is `C^n` at the base initial condition. -/
theorem contDiffAt_localFlow_apply (t : Icc a b) :
    ContDiffAt ℝ n (fun x => localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x t) x₀ := by
  have h1 : ContDiffAt ℝ n (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
    contDiffAt_localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt
  have h2 : ContDiffAt ℝ n
      (⇑(ContinuousMap.evalCLM ℝ t : C(Icc a b, E) →L[ℝ] E) ∘
        localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
    ((ContinuousMap.evalCLM ℝ t : C(Icc a b, E) →L[ℝ] E).contDiff.contDiffAt).comp x₀ h1
  exact h2

/-- **The local solution map solves the initial value problem**: if the base curve is a solution
(equivalently `Φ (x₀, γ₀) = 0`), then for every initial condition `x` near `x₀` the curve
`localFlow ⋯ x` starts at `x` at time `t₀` and has derivative `f` along itself within
`Icc a b`. -/
theorem eventually_localFlow_solves (hzero : picardFunctional t₀ f (x₀, γ₀) = 0) :
    ∀ᶠ x in 𝓝 x₀, localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x t₀ = x ∧
      ∀ t : Icc a b, HasDerivWithinAt
        (fun s : ℝ =>
          localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x (projIcc a b (le_trans t₀.2.1 t₀.2.2) s))
        (f (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x t)) (Icc a b) (t : ℝ) := by
  have hev : ∀ᶠ x in 𝓝 x₀, range ⇑(localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x) ⊆ U := by
    have hmem : localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x₀ ∈
        {γ : C(Icc a b, E) | range ⇑γ ⊆ U} := by
      rw [localFlow_apply_self]; exact hγ₀
    exact (contDiffAt_localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt).continuousAt.eventually_mem
      ((isOpen_setOfPred_range_subset hU).mem_nhds hmem)
  filter_upwards [eventually_picardFunctional_localFlow_eq_zero t₀ hn hnω hU hf hγ₀ x₀ hlt hzero,
    hev] with x h1 h2
  exact (picardFunctional_eq_zero_iff t₀ hf.continuousOn h2 x).1 h1

end LocalFlow

end ODE
