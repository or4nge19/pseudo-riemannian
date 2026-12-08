/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof

/-!
# The Volterra primitive operator on `C(Icc a b, E)`

For a base point `t₀ ∈ Icc a b`, the Volterra operator sends a continuous curve
`g : C(Icc a b, E)` to its primitive `t ↦ ∫ s in t₀..t, g s`, extended to a total integrand via
`Set.projIcc` (the same composition pattern as `ODE.FunSpace.compProj` in
`Mathlib/Analysis/ODE/PicardLindelof.lean`, so that the operator definitionally matches the Picard
iteration `ODE.picard`).

## Main definitions and results

* `ODE.volterraCLM`: the Volterra operator as a continuous linear map
  `C(Icc a b, E) →L[𝕜] C(Icc a b, E)`.
* `ODE.norm_volterraCLM_le`: the operator norm bound `‖volterraCLM 𝕜 t₀‖ ≤ max (b - t₀) (t₀ - a)`.
* `ODE.hasDerivWithinAt_volterraCLM_apply`: the fundamental-theorem-of-calculus readout: the
  primitive `volterraCLM 𝕜 t₀ g` has derivative `g t` within `Icc a b`.
* `ODE.picard_eq_add_volterraCLM`: the glue to the Picard iteration:
  `picard f t₀ x (γ ∘ projIcc a b _) t = x + volterraCLM 𝕜 t₀ (Nemytskii image of γ) t`.

## Implementation notes

The scalars are a general `NontriviallyNormedField 𝕜` acting compatibly with the real structure
(`SMulCommClass ℝ 𝕜 E`); the interval-integral linearity lemmas support this generality, and only
the fundamental theorem of calculus requires `CompleteSpace E`.

Upstream home: `Mathlib/Analysis/ODE/` (next to `PicardLindelof.lean`), or
`Mathlib/MeasureTheory/Integral/IntervalIntegral/` if stated independently of `ODE.picard`.

## Provenance

Ported from AutoFormalizer (`Axiomatic_AI`, Apache 2.0),
`Noether/Mathlib/Analysis/ODE/VolterraOperator.lean` at commit `e6a5f970` (Lean v4.33.0, Mathlib
`c92631ba`). Pin adaptations: module system (`public import`, `@[expose] public section`); no
change of statement or proof.
-/

@[expose] public section

open Function intervalIntegral MeasureTheory Set

namespace ODE

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] {a b : ℝ}

/-- The Volterra primitive operator: the continuous linear map sending a continuous curve
`g : C(Icc a b, E)` to the curve `t ↦ ∫ s in t₀..t, g (projIcc a b _ s)`. The integrand is made
total by `Set.projIcc`, following `ODE.FunSpace.compProj`, so that applying `volterraCLM` to the
Nemytskii image of a curve matches the Picard iteration `ODE.picard`
(see `ODE.picard_eq_add_volterraCLM`). -/
noncomputable def volterraCLM (t₀ : Icc a b) : C(Icc a b, E) →L[𝕜] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun g :=
        { toFun t := ∫ s in (t₀ : ℝ)..(t : ℝ), g (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)
          continuous_toFun :=
            (intervalIntegral.continuous_primitive
              (fun _ _ ↦ (g.continuous.comp continuous_projIcc).intervalIntegrable _ _) t₀).comp
              continuous_subtype_val }
      map_add' g₁ g₂ := by
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        exact intervalIntegral.integral_add
          ((g₁.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g₂.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' c g := by
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
    (max (b - t₀) (t₀ - a))
    fun g ↦ by
      refine (ContinuousMap.norm_le _
        (mul_nonneg (le_max_of_le_left (sub_nonneg.2 t₀.2.2)) (norm_nonneg g))).2 fun t ↦ ?_
      calc ‖∫ s in (t₀ : ℝ)..(t : ℝ), g (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)‖
          ≤ ‖g‖ * |(t : ℝ) - (t₀ : ℝ)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ g.norm_coe_le_norm _
        _ ≤ ‖g‖ * max (b - t₀) (t₀ - a) := by
            gcongr
            exact abs_sub_le_max_sub t.2.1 t.2.2 _
        _ = max (b - t₀) (t₀ - a) * ‖g‖ := mul_comm _ _

@[simp]
theorem volterraCLM_apply (t₀ : Icc a b) (g : C(Icc a b, E)) (t : Icc a b) :
    volterraCLM 𝕜 t₀ g t =
      ∫ s in (t₀ : ℝ)..(t : ℝ), g (projIcc a b (le_trans t₀.2.1 t₀.2.2) s) :=
  rfl

@[simp]
theorem volterraCLM_apply₀ (t₀ : Icc a b) (g : C(Icc a b, E)) :
    volterraCLM 𝕜 t₀ g t₀ = 0 := by
  simp

/-- The pointwise, time-dependent bound on the Volterra primitive. -/
theorem norm_volterraCLM_apply_apply_le (t₀ : Icc a b) (g : C(Icc a b, E)) (t : Icc a b) :
    ‖volterraCLM 𝕜 t₀ g t‖ ≤ ‖g‖ * |(t : ℝ) - (t₀ : ℝ)| := by
  rw [volterraCLM_apply]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ g.norm_coe_le_norm _

/-- The operator norm of the Volterra primitive operator is at most the length of the longer of
the two subintervals cut out by the base point. -/
theorem norm_volterraCLM_le (t₀ : Icc a b) :
    ‖(volterraCLM 𝕜 t₀ : C(Icc a b, E) →L[𝕜] C(Icc a b, E))‖ ≤ max (b - t₀) (t₀ - a) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (sub_nonneg.2 t₀.2.2)) _

/-- Fundamental theorem of calculus for the Volterra primitive: composed with `Set.projIcc`
(the `ODE.FunSpace.compProj` pattern), `volterraCLM 𝕜 t₀ g` has derivative `g t` within
`Icc a b` at every `t ∈ Icc a b`. -/
theorem hasDerivWithinAt_volterraCLM_apply [CompleteSpace E] (t₀ : Icc a b) (g : C(Icc a b, E))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ volterraCLM 𝕜 t₀ g (projIcc a b (le_trans t₀.2.1 t₀.2.2) u))
      (g ⟨t, ht⟩) (Icc a b) t := by
  have hg : Continuous fun s ↦ g (projIcc a b (le_trans t₀.2.1 t₀.2.2) s) :=
    g.continuous.comp continuous_projIcc
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have H : HasDerivWithinAt
      (fun u ↦ ∫ s in (t₀ : ℝ)..u, g (projIcc a b (le_trans t₀.2.1 t₀.2.2) s))
      (g (projIcc a b (le_trans t₀.2.1 t₀.2.2) t)) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousWithinAt
  rw [projIcc_of_mem (le_trans t₀.2.1 t₀.2.2) ht] at H
  refine H.congr_of_mem (fun u hu ↦ ?_) ht
  rw [volterraCLM_apply, projIcc_of_mem (le_trans t₀.2.1 t₀.2.2) hu]

/-- The Volterra operator matches the Picard iteration: for a continuous curve
`γ : C(Icc a b, E)`, the Picard iterate of the `projIcc`-extension of `γ` is `x` plus the Volterra
primitive of the Nemytskii image `s ↦ f s (γ s)`. This is the glue that identifies the zero set of
the ODE functional `γ - const x - volterraCLM 𝕜 t₀ (Nemytskii f γ)` with the fixed points of
`ODE.picard f t₀ x`. -/
theorem picard_eq_add_volterraCLM (f : ℝ → E → E) (t₀ : Icc a b) (x : E) (γ : C(Icc a b, E))
    (hf : Continuous fun s : Icc a b ↦ f s (γ s)) (t : Icc a b) :
    picard f t₀ x (fun s ↦ γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t =
      x + volterraCLM 𝕜 t₀ ⟨fun s ↦ f s (γ s), hf⟩ t := by
  rw [picard_apply, volterraCLM_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Icc a b := uIcc_subset_Icc t₀.2 t.2 hs
  simp [projIcc_of_mem (le_trans t₀.2.1 t₀.2.2) hs']

end ODE
