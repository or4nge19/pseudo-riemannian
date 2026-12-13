/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential

/-! # Geodesics, end to end

The geodesic layer of `VectorBundle/CovariantDerivative/Geodesic.lean` and the chart calculus of
`PseudoRiemannian/Coordinates.lean` are checked on two Lorentzian planes.

* Minkowski space `ℝ × ℝ` with `-dt² + dx²` (`PseudoInnerProductSpace.prodDiff`): straight lines
  solve the geodesic equations of every Levi-Civita connection, the Christoffel symbols of a
  constant form vanishing (O'Neill, Lemma 3.14 and Corollary 3.21); and the geodesic that the
  existence theorem produces for the library's `pseudoLeviCivitaConnection` from `(p, v)` is the
  straight line `t ↦ p + t v` near `0`, by the uniqueness theorem (O'Neill, Lemmas 3.22 and 3.23),
  and its exponential map is `exp_p v = p + v`; the Gauss lemma applies on all of `T_pM`.
  Timelike, null and spacelike `v` are all covered.
* Flat FLRW `-dt² + a(t)² dx²`, for any `C¹` scale factor: the comoving observers
  `t ↦ (t, x)` are geodesics of every Levi-Civita connection (O'Neill, Corollary 12.8(1)), since
  `g(∂_t, ·) = -dt` does not depend on the point, so the Koszul formula gives `Γ(∂_t, ∂_t) = 0`.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian ContinuousLinearMap Set
open scoped Manifold ContDiff

namespace GeodesicsTest

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

/-! ### Straight lines -/

/-- The straight line `t ↦ p + t v`. -/
@[expose] def line (p v : P) : C^1⟮𝓘(ℝ), ℝ; I, P⟯ :=
  ⟨fun t ↦ p + t • v, contMDiff_iff_contDiff.mpr (by fun_prop)⟩

theorem line_smooth (p v : P) (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) I n (line p v) :=
  contMDiff_iff_contDiff.mpr (by change ContDiff ℝ n (fun t : ℝ ↦ p + t • v); fun_prop)

theorem deriv_line (p v : P) : deriv (fun t : ℝ ↦ p + t • v) = fun _ ↦ v := by
  funext t
  calc
    _ = 0 + (1 : ℝ) • v :=
      ((hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)).deriv
    _ = v := by simp

theorem velocity_line_zero (p v : P) : velocity I (line p v) 0 = ⟨p, v⟩ := by
  have hd : deriv (line p v) 0 = v := congrFun (deriv_line p v) 0
  rw [velocity_model_space, hd]
  congr 1
  simp [line]

section Minkowski

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- **Straight lines are geodesics** of every Levi-Civita connection of Minkowski space: in the
identity chart the geodesic equations read `z'' + Γ(z', z') = 0`, with `z'' = 0` and `Γ = 0`. -/
theorem acceleration_line {cov : CovariantDerivative I P (TangentSpace I : P → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (p v : P) (t : ℝ) : cov.acceleration
    (line p v) t = 0 := by
  rw [hcov.acceleration_eq_zero_iff (x₀ := p) (line p v) (by simp [chartAt_self_eq])
    (line_smooth p v 2 t), christoffel_vectorSpace]
  have h : extChartAt I p ∘ line p v = fun u : ℝ ↦ p + u • v := by
    funext u
    simp [line, chartAt_self_eq]
  rw [h, deriv_line]
  simp

/-- **The geodesic of the existence theorem is the straight line**: for the library's
`pseudoLeviCivitaConnection` of Minkowski space and any initial `(p, v)`, timelike, null or
spacelike, the produced geodesic coincides with `t ↦ p + t v` near `0`. -/
example (p v : P) : ∃ γ : C^1⟮𝓘(ℝ), ℝ; I, P⟯, velocity I γ 0 = ⟨p, v⟩ ∧
    ∃ ε > 0, EqOn γ (line p v) (Ioo (-ε) ε) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  obtain ⟨γ, hγ, hv, ε, hε, hγa⟩ :=
    (pseudoLeviCivitaConnection I P).exists_acceleration_eq_zero ⟨p, v⟩ 0
  refine ⟨γ, hv, ε, hε, ?_⟩
  refine (pseudoLeviCivitaConnection I P).eqOn_of_acceleration_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun t _ ↦ hγ t) (fun t _ ↦ line_smooth p v 2 t) (by simpa using hγa)
    (fun t _ ↦ acceleration_line (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p v t)
    (t₀ := 0) ⟨by linarith, by linarith⟩ ?_
  rw [hv, velocity_line_zero]

/-- **The exponential map of Minkowski space** (O'Neill, Example 3.34) is `exp_p v = p + v` for
every `v`, timelike, null or spacelike: the straight line is the geodesic with initial velocity
`v`, defined for all time. -/
example (p v : P) : (pseudoLeviCivitaConnection I P).exp ⟨p, v⟩ = p + v := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  have h := (pseudoLeviCivitaConnection I P).exp_eq (γ := line p v) isOpen_univ isPreconnected_univ
    (subset_univ _) (fun t _ ↦ line_smooth p v 2 t)
    fun t _ ↦ acceleration_line (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p v t
  rw [velocity_line_zero] at h
  simpa [line] using h

/-- **Minkowski space is geodesically complete** (O'Neill, Lemma 3.24): every maximal geodesic is
defined for all time, the straight line being a geodesic on `ℝ`; and the maximal geodesic is
`t ↦ exp_p (t v) = p + t v`. -/
example (p v : P) : (pseudoLeviCivitaConnection I P).geodesicDomain ⟨p, v⟩ = univ ∧
    ∀ t : ℝ, (pseudoLeviCivitaConnection I P).exp ⟨p, t • v⟩ = p + t • v := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  have hsub := (pseudoLeviCivitaConnection I P).subset_geodesicDomain (γ := line p v) isOpen_univ
    isPreconnected_univ (mem_univ 0) (fun t _ ↦ line_smooth p v 2 t)
    fun t _ ↦ acceleration_line (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p v t
  have heq := (pseudoLeviCivitaConnection I P).eqOn_exp_smul (γ := line p v) isOpen_univ
    isPreconnected_univ (mem_univ 0) (fun t _ ↦ line_smooth p v 2 t)
    fun t _ ↦ acceleration_line (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p v t
  rw [velocity_line_zero] at hsub heq
  refine ⟨eq_univ_of_univ_subset hsub, fun t ↦ ?_⟩
  have h := heq (mem_univ t)
  rw [show (line p v : ℝ → P) 0 = p by simp [line]] at h
  exact h.symm.trans (by simp [line])

/-- **The Gauss lemma applies to Minkowski space** (O'Neill, Lemma 5.1), for the library's
`pseudoLeviCivitaConnection`, of index one. -/
example (p : P) : ∃ r > (0 : ℝ), ∀ v ∈ Metric.ball (0 : P) r, ∀ w : P,
    pseudoInner ℝ (mfderiv I I (fun u : P ↦ (pseudoLeviCivitaConnection I P).exp ⟨p, u⟩) v v)
        (mfderiv I I (fun u : P ↦ (pseudoLeviCivitaConnection I P).exp ⟨p, u⟩) v w) =
      pseudoInner ℝ (show TangentSpace I p from v) (show TangentSpace I p from w) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 2)
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    _).exists_inner_mfderiv_exp (n := 2)
    (by norm_num) p

/-- **The Gauss lemma on all of `T_pM`** (O'Neill, Lemma 5.1) for Minkowski space, through
`PseudoRiemannian.inner_mfderiv_expAt_radial`: Minkowski space is geodesically complete, so every
vector, timelike, null or spacelike, is an interior point of the domain of `exp_p`. -/
example (p : P) (v w : TangentSpace I p) :
    pseudoInner ℝ (mfderiv I I (fun u : P ↦ (pseudoLeviCivitaConnection I P).expAt p u) v v)
        (mfderiv I I (fun u : P ↦ (pseudoLeviCivitaConnection I P).expAt p u) v w) =
      pseudoInner ℝ v w := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  have hdom (u : P) : u ∈ (pseudoLeviCivitaConnection I P).expDomainAt p := by
    have hsub := (pseudoLeviCivitaConnection I P).subset_geodesicDomain (γ := line p u)
      isOpen_univ isPreconnected_univ (mem_univ 0) (fun t _ ↦ line_smooth p u 2 t)
      fun t _ ↦ acceleration_line (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p u t
    rw [velocity_line_zero] at hsub
    exact hsub (mem_univ 1)
  refine PseudoRiemannian.inner_mfderiv_expAt_radial ?_ w
  rw [eq_univ_of_forall hdom, interior_univ]
  exact mem_univ v

end Minkowski

/-! ### Comoving observers in flat FLRW -/

section Comoving

/-- The flat FLRW form `-dt² + a(t)² dx²`. -/
@[expose] noncomputable def warpedForm (a : ℝ → ℝ) (p : P) : P →L[ℝ] P →L[ℝ] ℝ :=
  -((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (a p.1 ^ 2) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem warpedForm_apply (a : ℝ → ℝ) (p u v : P) :
    warpedForm a p u v = -(u.1 * v.1) + a p.1 ^ 2 * (u.2 * v.2) := by
  simp [warpedForm]

/-- The comoving observer at `x`, `t ↦ (t, x)`. -/
@[expose] def comoving (x : ℝ) : C^1⟮𝓘(ℝ), ℝ; I, P⟯ :=
  ⟨fun t ↦ (t, x), contMDiff_iff_contDiff.mpr (by fun_prop)⟩

theorem comoving_smooth (x : ℝ) (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) I n (comoving x) :=
  contMDiff_iff_contDiff.mpr (by change ContDiff ℝ n (fun t : ℝ ↦ (t, x)); fun_prop)

variable {ip : ∀ p : P, PseudoInnerProductSpace ℝ (TangentSpace I p)} {a : ℝ → ℝ}
  (hg : ∀ (p : P) (u v : TangentSpace I p),
    pseudoInner ℝ u v = warpedForm a p (fromTangentSpace p u) (fromTangentSpace p v))

include hg

/-- **The time lines carry no Christoffel force**: `g(∂_t, ·) = -dt` is the same at every point,
so the Koszul formula gives `Γ(∂_t, ∂_t) = 0`. -/
theorem christoffel_warpedForm_fst (ha : ContDiff ℝ 1 a) (p : P) :
    christoffel (warpedForm a) p (1, 0) (1, 0) = 0 := by
  have hinv := PseudoRiemannian.isInvertible_of_inner_eq hg p
  have hd : ContDiff ℝ 1 (warpedForm a) := by
    rw [contDiff_clm_apply_iff]
    intro u
    rw [contDiff_clm_apply_iff]
    intro v
    simp_rw [warpedForm_apply]
    exact contDiff_const.add (((ha.comp contDiff_fst).pow 2).mul contDiff_const)
  have hconst (h w : P) : fderiv ℝ (warpedForm a) p h (1, 0) w = 0 := by
    rw [fderiv_apply₂ (hd.differentiable one_ne_zero p)]
    simp only [warpedForm_apply, one_mul, zero_mul, mul_zero, add_zero]
    simp
  refine hinv.injective (ext fun w ↦ ?_)
  simp [apply_christoffel hinv, hconst]

/-- **Comoving observers are geodesics** of every Levi-Civita connection of
`-dt² + a(t)² dx²` (O'Neill, Corollary 12.8(1)): in the identity chart the geodesic equations
read `0 + Γ(∂_t, ∂_t) = 0`. -/
theorem acceleration_comoving
    [IsContMDiffPseudoRiemannianBundle I 1 P (TangentSpace I : P → Type _)]
    {cov : CovariantDerivative I P (TangentSpace I : P → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (ha : ContDiff ℝ 1 a) (x t : ℝ) :
    cov.acceleration (comoving x) t = 0 := by
  rw [hcov.acceleration_eq_zero_iff (x₀ := (t, x)) (comoving x) (by simp [chartAt_self_eq])
    (comoving_smooth x 2 t), metricInChart_eq_of_inner_eq hg]
  have h : extChartAt I (t, x) ∘ comoving x = fun u : ℝ ↦ (u, x) := by
    funext u
    simp [comoving, chartAt_self_eq]
  have hd : deriv (fun u : ℝ ↦ (u, x)) = fun _ ↦ ((1 : ℝ), (0 : ℝ)) := by
    funext u
    exact ((hasDerivAt_id u).prodMk (hasDerivAt_const u x)).deriv
  rw [h, hd]
  simp only [deriv_const', zero_add]
  have := christoffel_warpedForm_fst hg ha (t, x)
  simpa [comoving, chartAt_self_eq] using this

end Comoving

end GeodesicsTest
