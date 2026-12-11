/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.JT.Charges
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Causal

/-!
# The time orientation of `dS₂`

`dS₂` is time-oriented by the ambient time: the tangential projection of `e₀ = ∂_{X⁰}`, at `x` the
vector `e₀ + X⁰ x` of `x^⊥`, of square `-1 - (X⁰)² < 0` (`inner_ambientTimeField`), as for the
Lorentz spheres after O'Neill, Lemma 5.32. It is an analytic field (`contMDiff_ambientTimeField`),
so it is a `PseudoRiemannian.TimeOrientation` of the Lorentzian surface `dS₂` (`ambientTime`), a
curved instance of the structure. Its causal relations are
`PseudoRiemannian.TimeOrientation.CausalRel` and `PseudoRiemannian.TimeOrientation.ChronoRel`
applied to `ambientTime` (`PseudoRiemannian/JT/CausalOrder.lean`). A tangent vector is
future-directed exactly when `X⁰` increases along it: `⟪v, ambientTime x⟫ = -dX⁰ (v)`
(`inner_ambientTime_right`).

The static Killing vector `ξ = u ∂_u - v ∂_v` (`PseudoRiemannian/JT/Charges.lean`) is timelike only
where `u v < 0`, so it is not a time orientation of `dS₂`. Inside the null patch it is future
timelike for `ambientTime` exactly on the static patch `u > 0 > v`
(`isFutureTimelike_skewField_killingGen_static_iff`): there the two orientations agree.

## Main definitions

* `PseudoRiemannian.JT.ambientTimeField x`: the tangential projection of `e₀` at `x`.
* `PseudoRiemannian.JT.ambientTime`: the ambient time orientation of `dS₂`.

## Main statements

* `inner_ambientTimeField`, `contMDiff_ambientTimeField`: the field is timelike and analytic.
* `isTimeOrientable_dS2`: `dS₂` is time-orientable.
* `inner_mvfderiv_coe_single`, `inner_ambientTime_right`, `isFutureCausal_ambientTime_iff`:
  future-directed means `X⁰` increasing.
* `isFutureTimelike_skewField_killingGen_static_iff`: the static patch is where the static Killing
  vector is future timelike.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Lemma 5.32 and the example after it (p. 145).

## Tags

de Sitter space, time orientation, Killing field
-/

open QuadraticMap PseudoRiemannian PseudoInnerProductSpace Set
open scoped Manifold ContDiff

namespace PseudoRiemannian.JT

@[expose] public section

/-- The _ambient time field_ of `dS₂`: the tangential projection of `e₀ = ∂_{X⁰}`, carried to
`e₀ + X⁰ x` by the inclusion (`mvfderiv_coe_ambientTimeField`). -/
noncomputable def ambientTimeField (x : dS₂) : TangentSpace (𝓡 2) x :=
  pseudosphere.graphChartFun 2 x (Pi.single 0 1)

end

public section

attribute [local instance] tangentPseudoInnerProductSpace

theorem associated_η_single_left (x : Fin 3 → ℝ) :
    associated η (Pi.single 0 1 : Fin 3 → ℝ) x = -x 0 := by
  rw [associated_η_apply]
  simp

/-- `e₀` is a unit timelike vector. -/
theorem isTimelike_single : IsTimelike (Pi.single 0 1 : Fin 3 → ℝ) := by
  rw [IsTimelike, inner_eq_associated_η, associated_η_single_left]
  simp

/-- The inclusion `dS₂ → ℝ³` is isometric, read with `Subtype.val`. -/
theorem inner_mvfderiv_coe_dS2 (x : dS₂) (u w : TangentSpace (𝓡 2) x) :
    inner ℝ (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x u)
      (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x w) = inner ℝ u w :=
  isIsometricImmersion_coe_pseudosphere.inner_mvfderiv x u w

/-- The ambient time field is carried to `e₀ + X⁰ x`. -/
theorem mvfderiv_coe_ambientTimeField (x : dS₂) :
    mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x (ambientTimeField x) =
      Pi.single 0 1 + (x : Fin 3 → ℝ) 0 • (x : Fin 3 → ℝ) := by
  rw [ambientTimeField, pseudosphere.mvfderiv_coe_graphChartFun, div_one, inner_eq_associated_η,
    associated_isSymm, associated_η_single_left, neg_smul, sub_neg_eq_add]

/-- `η (e₀ + X⁰ x) = -1 - (X⁰)²` on `dS₂`. -/
theorem η_single_add_smul (x : dS₂) :
    η (Pi.single 0 1 + (x : Fin 3 → ℝ) 0 • (x : Fin 3 → ℝ)) = -1 - (x : Fin 3 → ℝ) 0 ^ 2 := by
  have hx := mem_dS2_iff.mp x.2
  rw [η_apply] at hx
  rw [η_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp
  linear_combination (x : Fin 3 → ℝ) 0 ^ 2 * hx

/-- The ambient time field is timelike: its square is `-1 - (X⁰)²`. -/
theorem inner_ambientTimeField (x : dS₂) :
    inner ℝ (ambientTimeField x) (ambientTimeField x) = -1 - (x : Fin 3 → ℝ) 0 ^ 2 := by
  rw [← inner_mvfderiv_coe_dS2, mvfderiv_coe_ambientTimeField, inner_eq_associated_η,
    associated_eq_self_apply, η_single_add_smul]

theorem isTimelike_ambientTimeField (x : dS₂) : IsTimelike (ambientTimeField x) := by
  rw [IsTimelike, inner_ambientTimeField]
  nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)]

/-- The ambient time field is analytic, a tangential projection of a constant field. -/
theorem contMDiff_ambientTimeField {m : ℕ∞ω} :
    ContMDiff (𝓡 2) (𝓡 2).tangent m (T% ambientTimeField) :=
  pseudosphere.contMDiff_graphChartFun_section contMDiff_const

end

@[expose] public section

/-- The _ambient time orientation_ of `dS₂` (O'Neill, p. 145, after Lemma 5.32): the timelike
field `ambientTimeField`, the tangential projection of `e₀`. A causal vector is future-directed
when `X⁰` increases along it (`isFutureCausal_ambientTime_iff`). -/
noncomputable def ambientTime : TimeOrientation (𝓡 2) dS₂ where
  toFun := ambientTimeField
  contMDiff_toFun := contMDiff_ambientTimeField
  isTimelike_toFun := isTimelike_ambientTimeField

end

public section

attribute [local instance] tangentPseudoInnerProductSpace

theorem ambientTime_apply (x : dS₂) : ambientTime x = ambientTimeField x :=
  rfl

/-- `dS₂` is time-orientable. -/
theorem isTimeOrientable_dS2 : IsTimeOrientable (𝓡 2) dS₂ :=
  ⟨ambientTime⟩

/-- Future-directed means `X⁰` increasing: `⟪dι v, e₀⟫ = ⟪v, ambientTime x⟫`. -/
theorem inner_mvfderiv_coe_single (x : dS₂) (v : TangentSpace (𝓡 2) x) :
    inner ℝ (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x v) (Pi.single 0 1 : Fin 3 → ℝ) =
      inner ℝ v (ambientTime x) := by
  rw [ambientTime_apply, ← inner_mvfderiv_coe_dS2, mvfderiv_coe_ambientTimeField,
    PseudoInnerProductSpace.inner_add_right, PseudoInnerProductSpace.inner_smul_right,
    PseudoInnerProductSpace.inner_comm _ (x : Fin 3 → ℝ), inner_mvfderiv_coe_pseudosphere,
    mul_zero, add_zero]

/-- The time orientation pairs a tangent vector with minus its rate of `X⁰`:
`⟪v, ambientTime x⟫ = -dX⁰ (v)`. -/
theorem inner_ambientTime_right (x : dS₂) (v : TangentSpace (𝓡 2) x) :
    inner ℝ v (ambientTime x) = -mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) x v := by
  rw [← inner_mvfderiv_coe_single, inner_eq_associated_η, associated_isSymm,
    associated_η_single_left, mvfderiv_coe_apply]

/-- A causal vector of `dS₂` is future-directed iff `X⁰` increases along it. -/
theorem isFutureCausal_ambientTime_iff {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    IsFutureCausal (ambientTime x) v ↔
      IsCausal v ∧ 0 < mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) x v := by
  rw [IsFutureCausal, inner_ambientTime_right, neg_lt_zero]

/-- Future causal vectors of `(ℝ³, η)` relative to `e₀`: `η v ≤ 0` and `X⁰` increasing. -/
theorem isFutureCausal_single_iff {v : Fin 3 → ℝ} :
    IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) v ↔ η v ≤ 0 ∧ 0 < v 0 := by
  have e : inner ℝ v (Pi.single 0 1 : Fin 3 → ℝ) = -v 0 := by
    rw [inner_eq_associated_η, associated_isSymm, associated_η_single_left]
  simp only [IsFutureCausal, IsCausal, e, inner_eq_associated_η, associated_eq_self_apply,
    neg_lt_zero]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun h0 ↦ ?_⟩, h.2⟩⟩
  rw [h0] at h
  simp at h

/-- Future timelike vectors of `(ℝ³, η)` relative to `e₀`: `η v < 0` and `X⁰` increasing. -/
theorem isFutureTimelike_single_iff {v : Fin 3 → ℝ} :
    IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) v ↔ η v < 0 ∧ 0 < v 0 := by
  rw [IsFutureTimelike, IsTimelike, inner_eq_associated_η, associated_eq_self_apply,
    inner_eq_associated_η, associated_isSymm, associated_η_single_left, neg_lt_zero]

/-- The static patch is where the static Killing vector is future timelike: in the null patch,
`ξ = u ∂_u - v ∂_v` is future timelike for the ambient time orientation exactly when
`u > 0 > v`. -/
theorem isFutureTimelike_skewField_killingGen_static_iff (p : nullDomain) :
    IsFutureTimelike (ambientTime (nullChart p))
        (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) ↔
      0 < p.1.1 ∧ p.1.2 < 0 := by
  have hD : 0 < 1 - p.1.1 * p.1.2 := sub_pos.mpr (mem_nullDomain.mp p.2)
  rw [IsFutureTimelike, isTimelike_skewField_killingGen_static_iff, inner_ambientTime_right,
    mvfderiv_time_skewField_killingGen_static_eq, neg_lt_zero, div_pos_iff_of_pos_right hD,
    sub_pos]
  constructor
  · rintro ⟨h, h'⟩
    rcases lt_or_ge 0 p.1.1 with hu | hu
    · exact ⟨hu, by nlinarith⟩
    · nlinarith
  · rintro ⟨hu, hv⟩
    exact ⟨mul_neg_of_pos_of_neg hu hv, by linarith⟩

/-- The static Killing vector is future timelike in the static patch `u > 0 > v`. -/
theorem isFutureTimelike_skewField_killingGen_static (p : nullDomain) (hu : 0 < p.1.1)
    (hv : p.1.2 < 0) :
    IsFutureTimelike (ambientTime (nullChart p))
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) :=
  (isFutureTimelike_skewField_killingGen_static_iff p).2 ⟨hu, hv⟩

end

end PseudoRiemannian.JT
