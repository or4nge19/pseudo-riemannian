/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.PpWave.Primitive
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.ParallelFrame
public import tests.Counterexamples.StaticSphericalWitness
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Sharpness and a four-dimensional Einstein–scalar wave

We check the coefficient and harmonicity hypotheses separately, then exhibit a `C²` field
whose squared derivative fails to be `C²`. The latter solution uses primitive coordinates.
-/

open Bundle CovariantDerivative Module PseudoRiemannian PseudoRiemannian.PpWave
open scoped Manifold ContDiff Laplacian Topology

public section

namespace Counterexample.PpWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "W" => ℝ × ℝ × E
local notation "𝓙" => 𝓘(ℝ, W)

/-- Isolates only `hc` in `isEinsteinScalarSolution_radial`. Any actual coefficient mismatch
at even one time rules out a solution, keeping both regularity hypotheses and positive dimension. -/
theorem wrong_coefficient [Nontrivial E] {f a : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (ha : ContDiff ℝ 2 a) {κ u : ℝ} (hw : a u ≠ -κ / finrank ℝ E * deriv f u ^ 2) :
    letI := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
    ¬ IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) := by
  let _ := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
  intro h
  have he := (isEinsteinScalarSolution_radial_iff ha hf κ).mp h u
  have hn : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  apply hw
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  exact he

/-- Isolates only harmonicity in `(ricci_eq_zero_iff hH p).mpr`. The profile remains `C²`,
and both the pointwise Ricci tensor and the global vacuum equation detect the failure. -/
theorem nonharmonic {H : ℝ × E → ℝ} (hH : ContDiff ℝ 2 H) (p : W)
    (hd : Δ (fun y ↦ H (p.1, y)) p.2.2 ≠ 0) :
    letI := (metric hH).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓙 W).ricci p ≠ 0 ∧ ∀ κ, ¬ SatisfiesEinstein 𝓙 W 0 κ 0 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  exact ⟨mt (ricci_eq_zero_iff hH p).mp hd, fun κ h ↦ hd ((vacuum_iff hH κ).mp h p.1 p.2.2)⟩

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "M₄" => ℝ × ℝ × X
local notation "I₄" => 𝓘(ℝ, M₄)

/-- At `κ = 1` the field `u` solves the coupled system with `H = -‖x‖²/2`. This realizes
`nonharmonic` at every point, and the differential and Ricci tensor are nowhere zero. -/
theorem four_dimensional :
    let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ -(1 : ℝ) / 2) := contDiff_const
    letI := (metric (contDiff_radial (E := X) ha)).toPseudoInnerProductSpace
    IsEinsteinScalarSolution I₄ M₄ 0 1 Prod.fst (fun _ ↦ 0) ∧
      ∀ p : M₄, mvfderiv I₄ Prod.fst p ≠ 0 ∧ (pseudoLeviCivitaConnection I₄ M₄).ricci p ≠ 0 := by
  let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ -(1 : ℝ) / 2) := contDiff_const
  let _ := (metric (contDiff_radial (E := X) ha)).toPseudoInnerProductSpace
  refine ⟨isEinsteinScalarSolution_radial (E := X) (f := id) (κ := 1) contDiff_id ha
    (by simp), fun p ↦ ⟨mvfderiv_ne_zero (f := id) p (by simp), ?_⟩⟩
  apply (nonharmonic (contDiff_radial ha) p _).1
  rw [laplacian_radial]
  norm_num

/-- Concrete falsifier of `hc` in `isEinsteinScalarSolution_radial`. Replacing `-1/2` by
`-1` in four dimensions keeps the field, potential, coupling and all regularities fixed. -/
theorem four_dimensional_wrong :
    let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ -(1 : ℝ)) := contDiff_const
    letI := (metric (contDiff_radial (E := X) ha)).toPseudoInnerProductSpace
    ¬ IsEinsteinScalarSolution I₄ M₄ 0 1 Prod.fst (fun _ ↦ 0) :=
  wrong_coefficient (E := X) (κ := 1) (u := 0) (f := id) (a := fun _ ↦ -1)
    contDiff_id contDiff_const (by norm_num)

open StaticSphericalWitness in
/-- Isolates `ha` of `isEinsteinScalarSolution_radial` with `κ = -1` and transverse dimension
one. The correct coefficient `(φ')²` need not be `C²` even though `φ` is `C²` and `φ'(1) = 1`.
Dividing the derivative of the square by `2φ'` near `1` would differentiate the kink. -/
theorem squared_derivative_obstruction :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ deriv φ 1 = 1 ∧
      ¬ ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ deriv φ z.1 ^ 2 * ‖z.2‖ ^ 2) := by
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv, deriv_f]
    exact ⟨fun s ↦ (hasDerivAt_f s).differentiableAt, by fun_prop⟩
  let φ := fun u ↦ ∫ t in (0 : ℝ)..u, f t
  have hd (u : ℝ) : HasDerivAt φ (f u) u :=
    (hf.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  have he : deriv φ = f := funext fun u ↦ (hd u).deriv
  have h1 : f 1 = 1 := by simp [f]
  refine ⟨φ, ?_, by rw [he, h1], ?_⟩
  · rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, he]
    exact ⟨fun u ↦ (hd u).differentiableAt, by simp, hf⟩
  · rw [he, contDiff_radial_iff (a := fun t ↦ f t ^ 2)]
    intro h
    have hne : 2 * f 1 ≠ 0 := by rw [h1]; norm_num
    have hq := (h.differentiable_deriv_two 1).div
      ((hf.differentiable one_ne_zero 1).const_mul 2) hne
    refine not_differentiableAt_deriv_f (hq.congr_of_eventuallyEq ?_)
    filter_upwards [hf.continuous.continuousAt.eventually_ne (by rw [h1]; exact one_ne_zero)]
      with x hx
    rw [Pi.div_apply, ((hf.differentiable one_ne_zero x).hasDerivAt.fun_pow 2).deriv]
    norm_num
    field_simp

/-- Isolates `[Nontrivial E]` in `isEinsteinScalarSolution_radial`. With no transverse
directions Lean's quotient by zero gives the prescribed zero coefficient, but `du ⊗ du`
cannot equal the identically zero Einstein tensor. -/
theorem zero_transverse :
    let Y := EuclideanSpace ℝ (Fin 0)
    let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
    letI := (metric (contDiff_radial (E := Y) ha)).toPseudoInnerProductSpace
    (∀ u : ℝ, (0 : ℝ) = -1 / finrank ℝ Y * deriv id u ^ 2) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, ℝ × ℝ × Y) (ℝ × ℝ × Y) 0 1 Prod.fst (fun _ ↦ 0) := by
  let Y := EuclideanSpace ℝ (Fin 0)
  let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  let _ := (metric (contDiff_radial (E := Y) ha)).toPseudoInnerProductSpace
  refine ⟨by simp, fun h ↦ ?_⟩
  have he := (isEinsteinScalarSolution_radial_iff (E := Y) (f := id) ha contDiff_id 1).mp h 0
  simp at he

/-- Isolates the `C²` profile requirement in
`(contMDiffCovariantDerivative_iff h).mpr`. The displayed field of forms is `C¹`, while the
Levi-Civita connection lacks the regularity required by `IsEinsteinScalarSolution`. -/
theorem connection_obstruction :
    ∃ (φ : ℝ → ℝ) (_ : ContDiff ℝ 2 φ) (_ : deriv φ 1 = 1)
      (h : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv φ z.1 ^ 2 * ‖z.2‖ ^ 2)),
      letI := (metric h).toPseudoInnerProductSpace
      ¬ ContMDiffCovariantDerivative
        (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) 1 := by
  obtain ⟨φ, hφ, h1, hbad⟩ := squared_derivative_obstruction
  have h : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv φ z.1 ^ 2 * ‖z.2‖ ^ 2) :=
    contDiff_radial (hφ.deriv'.pow 2)
  exact ⟨φ, hφ, h1, h, mt (contMDiffCovariantDerivative_iff h).mp hbad⟩

open StaticSphericalWitness in
/-- Isolates only `hf` in `isEinsteinScalarSolution_radial`. For `κ = -1` in dimension three,
the kink is `C¹` and the prescribed coefficient is a polynomial, but the field fails the
regularity conjunct of the coupled system. -/
theorem kink_field :
    let a := fun u : ℝ ↦ 4 * (u - 1) ^ 2
    let ha : ContDiff ℝ 2 a := by unfold a; fun_prop
    letI := (metric (contDiff_radial (E := ℝ) ha)).toPseudoInnerProductSpace
    ContDiff ℝ 1 f ∧ (∀ u, a u = -(-1 : ℝ) / finrank ℝ ℝ * deriv f u ^ 2) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) 0 (-1)
        (f ∘ Prod.fst) (fun _ ↦ 0) := by
  let a := fun u : ℝ ↦ 4 * (u - 1) ^ 2
  have ha : ContDiff ℝ 2 a := by unfold a; fun_prop
  let _ := (metric (contDiff_radial (E := ℝ) ha)).toPseudoInnerProductSpace
  refine ⟨?_, fun u ↦ ?_, fun h ↦ ?_⟩
  · rw [contDiff_one_iff_deriv, deriv_f]
    exact ⟨fun s ↦ (hasDerivAt_f s).differentiableAt, by fun_prop⟩
  · rw [deriv_f, finrank_self]
    norm_num [mul_pow, sq_abs]
  · have hc : ContDiff ℝ 2 (f ∘ (Prod.fst : ℝ × ℝ × ℝ → ℝ)) :=
      contMDiff_iff_contDiff.mp fun x ↦ (h.2 x).1
    have hf : ContDiff ℝ 2 f := hc.comp (contDiff_id.prodMk (contDiff_const (c := (0, 0))))
    exact not_differentiableAt_deriv_f (hf.differentiable_deriv_two 1)

variable (E) in
/-- Isolates `hn` in `exists_isEinsteinScalarSolution`. A constant profile solves the
system with the zero primitive for every coupling but has identically zero differential. -/
theorem constant_field [Nontrivial E] (c κ : ℝ) :
    let h : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
    letI := (primitiveMetric (E := E) h).toPseudoInnerProductSpace
    IsEinsteinScalarSolution 𝓙 W 0 κ (fun _ ↦ c) (fun _ ↦ 0) ∧
      ¬ ∃ p : W, mvfderiv 𝓙 (fun _ ↦ c) p ≠ 0 := by
  exact ⟨isEinsteinScalarSolution_primitive (E := E) (B := fun _ ↦ 0) (f := fun _ ↦ c)
    (κ := κ) contDiff_const contDiff_const (by simp), by simp [mvfderiv_const]⟩

/-- Isolates only `hR` of `exists_isLocalFrameOn_of_curvatureTensor_eq_zero`. The open
set is the whole four-dimensional wave, the connection is `C¹`, and no fibre basis extends
to a parallel local frame around even a single point. -/
theorem no_parallel_frame (p : M₄) {ι : Type*} (b : Module.Basis ι ℝ (TangentSpace I₄ p)) :
    let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ -(1 : ℝ) / 2) := contDiff_const
    letI := (metric (contDiff_radial (E := X) ha)).toPseudoInnerProductSpace
    ¬ ∃ (u : Set M₄) (σ : ι → ∀ y, TangentSpace I₄ y), IsOpen u ∧ p ∈ u ∧ u ⊆ Set.univ ∧
      IsLocalFrameOn I₄ M₄ 2 σ u ∧ (∀ i, σ i p = b i) ∧
        ∀ i y, y ∈ u → pseudoLeviCivitaConnection I₄ M₄ (σ i) y = 0 := by
  let ha : ContDiff ℝ 2 (fun _ : ℝ ↦ -(1 : ℝ) / 2) := contDiff_const
  let _ := (metric (contDiff_radial (E := X) ha)).toPseudoInnerProductSpace
  dsimp only
  rintro ⟨u, σ, hu, hp, _, hσ, _, hD⟩
  apply (four_dimensional.2 p).2
  apply ricci_eq_zero_of_curvatureTensor_eq_zero
  apply curvatureTensor_eq_zero_of_parallel_span _ (hσ.contMDiffAt hu hp) (hσ.generating hp)
  intro i
  filter_upwards [hu.mem_nhds hp] with y hy using hD i y hy

open Lean in
run_cmd do
  for n in [
    ``PseudoRiemannian.PpWave.form_apply,
    ``PseudoRiemannian.PpWave.form_comm,
    ``PseudoRiemannian.PpWave.form_nondegenerate,
    ``PseudoRiemannian.PpWave.contDiff_form,
    ``PseudoRiemannian.PpWave.inner_metric,
    ``PseudoRiemannian.PpWave.index_metric,
    ``PseudoRiemannian.PpWave.isLorentzian_negMetric,
    ``PseudoRiemannian.PpWave.fderiv_form,
    ``PseudoRiemannian.PpWave.christoffel_form,
    ``PseudoRiemannian.PpWave.symbol_apply,
    ``PseudoRiemannian.PpWave.isNull_constField,
    ``PseudoRiemannian.PpWave.parallel_constField,
    ``PseudoRiemannian.PpWave.contMDiffCovariantDerivative_iff,
    ``PseudoRiemannian.PpWave.fderiv_christoffel_form,
    ``PseudoRiemannian.PpWave.fderiv_fderiv_slice,
    ``PseudoRiemannian.PpWave.trace_eq_transverse,
    ``PseudoRiemannian.PpWave.ricci_apply,
    ``PseudoRiemannian.PpWave.mvfderiv_fst,
    ``PseudoRiemannian.PpWave.gradient_fst,
    ``PseudoRiemannian.PpWave.ricci,
    ``PseudoRiemannian.PpWave.scalarCurvature,
    ``PseudoRiemannian.PpWave.ricci_eq_zero_iff,
    ``PseudoRiemannian.PpWave.vacuum_iff,
    ``PseudoRiemannian.PpWave.hessian_quadratic,
    ``PseudoRiemannian.PpWave.laplacian_quadratic,
    ``PseudoRiemannian.PpWave.contDiff_plane,
    ``PseudoRiemannian.PpWave.vacuum_plane_iff,
    ``PseudoRiemannian.scalarFieldStress_rescaleMetric,
    ``PseudoRiemannian.laplacian_rescaleMetric,
    ``PseudoRiemannian.isEinsteinScalarSolution_rescaleMetric_iff,
    ``PseudoRiemannian.scalarFieldStress_comp_of_null,
    ``PseudoRiemannian.laplacian_comp_of_null,
    ``PseudoRiemannian.PpWave.mvfderiv_ne_zero,
    ``PseudoRiemannian.PpWave.isEinsteinScalarSolution_iff_of_ricci,
    ``PseudoRiemannian.PpWave.isEinsteinScalarSolution_iff,
    ``PseudoRiemannian.PpWave.contDiff_radial,
    ``PseudoRiemannian.PpWave.contDiff_radial_iff,
    ``PseudoRiemannian.PpWave.laplacian_radial,
    ``PseudoRiemannian.PpWave.isEinsteinScalarSolution_radial_iff,
    ``PseudoRiemannian.PpWave.isEinsteinScalarSolution_radial,
    ``PseudoRiemannian.PpWave.isEinsteinScalarSolution_of_contDiff_three,
    ``PseudoRiemannian.PpWave.shift_neg_shift,
    ``PseudoRiemannian.PpWave.contDiff_shift,
    ``PseudoRiemannian.PpWave.primitiveForm_apply,
    ``PseudoRiemannian.PpWave.form_shift,
    ``PseudoRiemannian.PpWave.primitiveForm_comm,
    ``PseudoRiemannian.PpWave.primitiveForm_nondegenerate,
    ``PseudoRiemannian.PpWave.contDiff_primitiveForm,
    ``PseudoRiemannian.PpWave.inner_primitiveMetric,
    ``PseudoRiemannian.PpWave.index_primitiveMetric,
    ``PseudoRiemannian.PpWave.fderiv_primitiveForm,
    ``PseudoRiemannian.PpWave.christoffel_primitiveForm,
    ``PseudoRiemannian.PpWave.fderiv_christoffel_primitiveForm,
    ``PseudoRiemannian.PpWave.ricci_primitive,
    ``PseudoRiemannian.PpWave.isEinsteinScalarSolution_primitive,
    ``PseudoRiemannian.PpWave.exists_isEinsteinScalarSolution,
    ``ODE.fderivWithin_transport,
    ``ODE.exists_contDiffOn_of_flat,
    ``CovariantDerivative.continuousLinearMapAt_apply_of_readout,
    ``CovariantDerivative.connectionCoeff_flat,
    ``CovariantDerivative.exists_isLocalFrameOn_of_curvatureTensor_eq_zero,
    ``CovariantDerivative.curvatureTensor_eq_zero_of_parallel_span,
    ``Counterexample.PpWave.wrong_coefficient,
    ``Counterexample.PpWave.nonharmonic,
    ``Counterexample.PpWave.four_dimensional,
    ``Counterexample.PpWave.four_dimensional_wrong,
    ``Counterexample.PpWave.squared_derivative_obstruction,
    ``Counterexample.PpWave.zero_transverse,
    ``Counterexample.PpWave.connection_obstruction,
    ``Counterexample.PpWave.kink_field,
    ``Counterexample.PpWave.constant_field,
    ``Counterexample.PpWave.no_parallel_frame] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.PpWave
