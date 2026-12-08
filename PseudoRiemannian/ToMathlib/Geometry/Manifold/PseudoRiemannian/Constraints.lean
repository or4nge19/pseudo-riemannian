/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Quadric
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# The Einstein constraint equations

Initial data for Einstein's equation are a manifold `Σ` with a metric `γ`, its Levi-Civita
connection `D`, and a field `K` of symmetric bilinear forms, the second fundamental form of `Σ`
in the spacetime to be developed. By the Gauss and Codazzi equations, Einstein's equation
`G + Λ g = κ T` restricts on `Σ` to the **constraint equations**
* `scal γ - |K|²_γ + (tr_γ K)² = 2Λ + 2κ ρ` (Hamiltonian constraint),
* `div_γ K - d (tr_γ K) = κ j` (momentum constraint),

where `ρ` and `j` are the energy and momentum densities measured by the unit normal, and
`κ = 8πG`. In index notation these are `R + K² - K_ij K^ij = 16πG ρ + 2Λ` and
`D^j (K_ij - K γ_ij) = 8πG j_i`.

**Signs.** `K` is O'Neill's second fundamental form `K(u, v) = ⟪S u, v⟫`, `S u = -D̄_u ν`, for the
future unit normal `ν` (O'Neill, Definition 4.18 and Lemma 4.19; this is
`CovariantDerivative.secondFundamentalForm` of `PseudoRiemannian/Hypersurface.lean`, for an
`IsIsometricImmersion` with `IsUnitNormal ι ν (-1)`). It is Misner–Thorne–Wheeler's
`K_ij = -∇_i n_j`, the opposite of Wald's `K_ab = ∇_a n_b`: an expanding FLRW slice of
`-dt² + a(t)² γ̄` has `D̄_u ν = H u` and `K = -H γ`. The densities are `ρ = T(ν, ν)` and
`j = -T(ν, dι ·)`, the momentum density measured by the normal observer:
with this sign of `K` the normal-tangential component of `G + Λ g = κ T` is
`div K - d (tr K) = κ j`. Only the momentum constraint sees the sign of `K`; the Hamiltonian
constraint involves `|K|²` and `(tr K)²`. Reversing the normal changes the sign of both `K`
and `j`.

The constraint functions are defined for any connection on the tangent bundle and any
nondegenerate `γ`; they are the constraints of Einstein's equation when `γ` is Riemannian
(a spacelike slice of a Lorentzian spacetime) and `D` is its Levi-Civita connection. That
derivation, through the Gauss–Codazzi equations, is
`PseudoRiemannian.IsUnitNormal.satisfiesConstraints` (`PseudoRiemannian/Hypersurface/
Constraints.lean`); here the constraints are stated directly on `(γ, K)`.

**Umbilic data** `K = f γ` give `tr K = n f`, `|K|² = n f²`, so the Hamiltonian constraint
function is `scal + n (n - 1) f²` and, for a metric connection, the momentum constraint function
is `(1 - n) df`. On a quadric `⟪y, y⟫ = c` of dimension `n` with constant `K = k γ` (`k` is
the umbilic coefficient, not the spatial curvature index of Robertson–Walker), constant `ρ₀`
and `j = 0`, the constraints therefore reduce to the single equation
`n (n - 1) (c⁻¹ + k²) = 2Λ + 2κ ρ₀`: for the round three-sphere of radius `a` and `K = -H₀ γ`
this is the Friedmann equation `H₀² = Λ / 3 - a⁻² + κ ρ₀ / 3`.

## Main definitions

* `CovariantDerivative.hamiltonianConstraint K`: the function `scal - |K|² + (tr K)²`.
* `CovariantDerivative.momentumConstraint K`: the one-form `div K - d (tr K)`.
* `CovariantDerivative.SatisfiesConstraints K Λ κ ρ j`: the constraint equations with
  cosmological constant `Λ`, coupling `κ`, energy density `ρ` and momentum density `j`.

## Main statements

* `CovariantDerivative.IsMetricCompatible.momentumConstraint_eq_divergenceBilin`: the momentum
  constraint function is `div (K - (tr K) γ)`.
* `CovariantDerivative.hamiltonianConstraint_smul_innerSL`,
  `IsMetricCompatible.momentumConstraint_smul_innerSL`: **umbilic data**.
* `CovariantDerivative.IsMetricCompatible.satisfiesConstraints_smul_innerSL_iff`: constant
  umbilic data with constant density and no current satisfy the constraints iff
  `scal + n (n - 1) k² = 2Λ + 2κ ρ₀` everywhere.
* `CovariantDerivative.hamiltonianConstraint_smul_innerSL_add`,
  `IsMetricCompatible.momentumConstraint_smul_innerSL_add`: **constant mean curvature data**
  `K = f γ + S`, `S` trace-free, have constraint functions `scal + n (n - 1) f² - |S|²` and `div S`.
* `CovariantDerivative.IsMetricCompatible.satisfiesConstraints_smul_innerSL_add_smul`: **constraint
  completion**: `K = f γ + p S` is exact constraint data for
  `ρ = (scal + n (n - 1) f² - p² |S|² - 2Λ) / (2κ)` and `j = (p / κ) div S`.
* `CovariantDerivative.contMDiff_sub_metricTrace_div_smul_innerSL`: trace-free parts of smooth
  fields are smooth.
* `PseudoRiemannian.IsQuadricImmersion.satisfiesConstraints_smul_innerSL_iff`: **on a quadric of
  dimension `n` the constraints reduce to `n (n - 1) (c⁻¹ + k²) = 2Λ + 2κ ρ₀`**.

## References

* Yvonne Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford University
  Press (2009), chapter VI.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 4 (shape operator) and chapter 12.
* Charles W. Misner, Kip S. Thorne and John A. Wheeler, *Gravitation*, Freeman (1973), §21.5.
* Robert Bartnik and James Isenberg, *The constraint equations*, in *The Einstein Equations and
  the Large Scale Behavior of Gravitational Fields*, Birkhäuser (2004).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

open PseudoInnerProductSpace

section Momentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public section

/-- **The momentum constraint function** `div_γ K - d (tr_γ K)` of a field `K` of bilinear forms,
the left side of `D^j (K_ij - K γ_ij) = 8πG j_i`. -/
noncomputable def momentumConstraint
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  cov.divergenceBilin K x - mvfderiv I (fun y ↦ metricTrace (K y)) x

end

variable {cov} [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- **The momentum constraint is a divergence**, `div K - d (tr K) = div (K - (tr K) γ)`, for a
metric connection: the metric is parallel. This is the form `D^j (K_ij - K γ_ij)`. -/
theorem IsMetricCompatible.momentumConstraint_eq_divergenceBilin (hcov : cov.IsMetricCompatible)
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hK : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (K y)) x)
    (htr : MDiffAt (fun y ↦ metricTrace (K y)) x) :
    cov.momentumConstraint K x = cov.divergenceBilin (fun y ↦ K y -
      (metricTrace (K y) • PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x := by
  have h1 := divergenceBilin_sub (cov := cov) hK
    (htr.smul_section (mdifferentiableAt_innerSL (I := I) x))
  rw [momentumConstraint, ← hcov.divergenceBilin_smul_innerSL htr]
  exact h1.symm

/-- **The momentum constraint of umbilic data** `K = f γ` is `(1 - n) df`, for a metric
connection: umbilic data with no current have constant mean curvature (`n ≠ 1`). -/
theorem IsMetricCompatible.momentumConstraint_smul_innerSL (hcov : cov.IsMetricCompatible)
    {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    cov.momentumConstraint
        (fun y ↦ (f y • PseudoInnerProductSpace.innerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x =
      (1 - (Module.finrank ℝ E : ℝ)) • mvfderiv I f x := by
  have htr : (fun y ↦ metricTrace
      (f y • PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) =
      fun y ↦ f y * (Module.finrank ℝ E : ℝ) :=
    funext fun y ↦ metricTrace_smul_innerSL (f y)
  have hdiv := hcov.divergenceBilin_smul_innerSL hf
  rw [momentumConstraint, htr, mvfderiv_fun_mul hf mdifferentiableAt_const, mvfderiv_const,
    smul_zero, zero_add, sub_smul, one_smul]
  exact congrArg (· - _) hdiv

/-- **The momentum constraint of constant-mean-curvature data** `K = f γ + S`, with `f` constant
and `S` trace-free near the point, is `div S`, for a metric connection: the metric is parallel and
the mean curvature `n f` is constant. -/
theorem IsMetricCompatible.momentumConstraint_smul_innerSL_add (hcov : cov.IsMetricCompatible)
    (f : ℝ) {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hSd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (S y)) x)
    (hS : ∀ᶠ y in nhds x, metricTrace (S y) = 0) :
    cov.momentumConstraint
        (fun y ↦ (f • PseudoInnerProductSpace.innerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) x =
      cov.divergenceBilin S x := by
  set g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ f • PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y) with hgdef
  have hg : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g y)) x :=
    mdifferentiableAt_const.smul_section (mdifferentiableAt_innerSL (I := I) x)
  have hfun : (fun y ↦ (f • PseudoInnerProductSpace.innerSL :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) = g + S := rfl
  have htr : (fun y ↦ metricTrace ((f • PseudoInnerProductSpace.innerSL :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y)) =ᶠ[nhds x]
      fun _ ↦ f * Module.finrank ℝ E := by
    filter_upwards [hS] with y hy
    rw [metricTrace_add, metricTrace_smul_innerSL, hy, add_zero]
    rfl
  have h0 : cov.divergenceBilin g x = 0 := by
    rw [hgdef, hcov.divergenceBilin_smul_innerSL (f := fun _ ↦ f) mdifferentiableAt_const,
      mvfderiv_const]
  rw [momentumConstraint, htr.mvfderiv_eq, mvfderiv_const, hfun, divergenceBilin_add hg hSd, h0,
    zero_add, sub_zero]

end Momentum

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

@[expose] public section

/-- **The Hamiltonian constraint function** `scal - |K|²_γ + (tr_γ K)²` of a field `K` of
bilinear forms, the left side of `R + K² - K_ij K^ij = 16πG ρ + 2Λ`. -/
noncomputable def hamiltonianConstraint
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  cov.scalarCurvature x - metricNormSq (K x) + metricTrace (K x) ^ 2

/-- **The Einstein constraint equations** for initial data `(γ, K)`, with cosmological constant
`Λ`, coupling `κ` (`8πG` in physical units), energy density `ρ` and momentum density `j`:
`scal - |K|² + (tr K)² = 2Λ + 2κ ρ` and `div K - d (tr K) = κ j`. -/
structure SatisfiesConstraints
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (Λ κ : ℝ) (ρ : M → ℝ)
    (j : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- The Hamiltonian constraint `scal - |K|² + (tr K)² = 2Λ + 2κ ρ`. -/
  hamiltonian : ∀ x, cov.hamiltonianConstraint K x = 2 * Λ + 2 * κ * ρ x
  /-- The momentum constraint `div K - d (tr K) = κ j`. -/
  momentum : ∀ x, cov.momentumConstraint K x = κ • j x

end

variable {cov}

/-- **The Hamiltonian constraint of umbilic data** `K = f γ` is `scal + n (n - 1) f²`: the
trace is `n f` and the square `n f²`. -/
theorem hamiltonianConstraint_smul_innerSL (f : M → ℝ) (x : M) :
    cov.hamiltonianConstraint
        (fun y ↦ (f y • PseudoInnerProductSpace.innerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x =
      cov.scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * f x ^ 2 := by
  rw [hamiltonianConstraint, metricNormSq_smul_innerSL, metricTrace_smul_innerSL]
  change cov.scalarCurvature x - f x ^ 2 * Module.finrank ℝ E + (f x * Module.finrank ℝ E) ^ 2 = _
  ring

/-- **The Hamiltonian constraint of constant-mean-curvature data** `K = f γ + S` with `S`
trace-free at the point is `scal + n (n - 1) f² - |S|²`: the cross term pairs `γ` with `S`. -/
theorem hamiltonianConstraint_smul_innerSL_add (f : ℝ)
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hS : metricTrace (S x) = 0) :
    cov.hamiltonianConstraint
        (fun y ↦ (f • PseudoInnerProductSpace.innerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) x =
      cov.scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * f ^ 2 - metricNormSq (S x) := by
  rw [hamiltonianConstraint, metricNormSq_smul_innerSL_add, metricTrace_add,
    metricTrace_smul_innerSL, hS]
  change cov.scalarCurvature x - (f ^ 2 * Module.finrank ℝ E + 2 * f * 0 + metricNormSq (S x)) +
    (f * Module.finrank ℝ E + 0) ^ 2 = _
  ring

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- **Constant umbilic data**: for a metric connection, `K = k γ` with constant `k`, constant
energy density `ρ₀` and no current satisfy the constraint equations iff
`scal + n (n - 1) k² = 2Λ + 2κ ρ₀` everywhere; the momentum constraint holds identically. -/
theorem IsMetricCompatible.satisfiesConstraints_smul_innerSL_iff (hcov : cov.IsMetricCompatible)
    (k Λ κ ρ₀ : ℝ) :
    cov.SatisfiesConstraints
        (fun y ↦ (k • PseudoInnerProductSpace.innerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) Λ κ
        (fun _ ↦ ρ₀) 0 ↔
      ∀ x, cov.scalarCurvature x + Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 =
        2 * Λ + 2 * κ * ρ₀ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [← h.hamiltonian x, hamiltonianConstraint_smul_innerSL (fun _ ↦ k) x]
  · rw [hamiltonianConstraint_smul_innerSL (fun _ ↦ k) x, h x]
  · rw [hcov.momentumConstraint_smul_innerSL (f := fun _ ↦ k) mdifferentiableAt_const,
      mvfderiv_const, smul_zero, Pi.zero_apply, smul_zero]

/-- **Constraint completion of constant-mean-curvature data**: for a metric connection, constants
`f`, `p` and a differentiable trace-free field `S`, the data `K = f γ + p S` (mean curvature `n f`,
trace-free part `p S`) satisfy the constraint equations exactly for the energy and momentum
densities `ρ = (scal + n (n - 1) f² - p² |S|² - 2Λ) / (2κ)` and `j = (p / κ) div S`
(**`hamiltonianConstraint_smul_innerSL_add`**,
**`IsMetricCompatible.momentumConstraint_smul_innerSL_add`**). In dimension three with `f = K₀ / 3`
and `κ = 8πG` these are `ρ = (R - 2Λ + 2K₀² / 3 - p² |S|²) / (16πG)` and
`j_i = (p / 8πG) D^j S_ij`. -/
theorem IsMetricCompatible.satisfiesConstraints_smul_innerSL_add_smul
    (hcov : cov.IsMetricCompatible) {κ : ℝ} (hκ : κ ≠ 0) (f p Λ : ℝ)
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ∀ x, metricTrace (S x) = 0)
    (hSd : ∀ x, MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (S y)) x) :
    cov.SatisfiesConstraints
      (fun x ↦ (f • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + p • S x) Λ κ
      (fun x ↦ (cov.scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * f ^ 2 -
        p ^ 2 * metricNormSq (S x) - 2 * Λ) / (2 * κ))
      (fun x ↦ (p / κ) • cov.divergenceBilin S x) := by
  have hpS (x : M) : metricTrace ((p • S) x) = 0 := by
    rw [Pi.smul_apply, metricTrace_smul, hS, mul_zero]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := hamiltonianConstraint_smul_innerSL_add (cov := cov) f (S := p • S) (hpS x)
    simp only [Pi.smul_apply] at h
    rw [h, metricNormSq_smul]
    field_simp
    ring
  · have h := hcov.momentumConstraint_smul_innerSL_add f (S := p • S) (x := x)
      (mdifferentiableAt_const.smul_section (hSd x)) (Filter.Eventually.of_forall hpS)
    simp only [Pi.smul_apply] at h
    rw [h, divergenceBilin_const_smul p (hSd x), smul_smul, mul_div_cancel₀ p hκ]

end Hamiltonian

section TraceFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- **Trace-free parts of smooth fields are smooth**: for a `C^n` metric and a `C^n` field `h` of
bilinear forms, `h - (tr_g h / c) g` is `C^n`. For `c = n` it is the trace-free part of `h`, the
`S` of `IsMetricCompatible.satisfiesConstraints_smul_innerSL_add_smul`. -/
theorem contMDiff_sub_metricTrace_div_smul_innerSL {n : ℕ∞ω}
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] (c : ℝ)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (h y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (h y - ((metricTrace (h y) / c) • PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ))) := by
  have htr : ContMDiff I 𝓘(ℝ) n (fun y ↦ metricTrace (h y) / c) :=
    (contMDiffOn_univ.mp (contMDiffOn_metricTrace isOpen_univ hh.contMDiffOn)).div_const c
  exact hh.sub_section (htr.smul_section (contMDiff_innerSL I n E _))

end TraceFree

end CovariantDerivative

/-! ### Quadrics -/

namespace PseudoRiemannian.IsQuadricImmersion

open CovariantDerivative PseudoInnerProductSpace

attribute [local instance] tangentPseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} {c : ℝ}
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **Constant umbilic data on a quadric**: on a nonempty quadric `⟪y, y⟫ = c` of dimension `n`,
isometrically immersed, with its Levi-Civita connection, `K = k γ`, constant energy density `ρ₀`
and no current satisfy the constraint equations iff `n (n - 1) (c⁻¹ + k²) = 2Λ + 2κ ρ₀`. -/
theorem satisfiesConstraints_smul_innerSL_iff [Nonempty M] (hι : IsIsometricImmersion ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsLeviCivitaConnection) (k Λ κ ρ₀ : ℝ) :
    cov.SatisfiesConstraints
        (fun y ↦ (k • PseudoInnerProductSpace.innerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) Λ κ
        (fun _ ↦ ρ₀) 0 ↔
      Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * (c⁻¹ + k ^ 2) =
        2 * Λ + 2 * κ * ρ₀ := by
  rw [hcov.isMetricCompatible.satisfiesConstraints_smul_innerSL_iff]
  have hs (x : M) := h.scalarCurvature_eq hι hcov x
  refine ⟨fun H ↦ ?_, fun H x ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty M›
    rw [← H x, hs x]
    ring
  · rw [hs x, ← H]
    ring

end PseudoRiemannian.IsQuadricImmersion
