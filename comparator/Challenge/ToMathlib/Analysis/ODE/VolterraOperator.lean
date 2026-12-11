/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.ODE.VolterraOperator`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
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

end ODE
end
end
