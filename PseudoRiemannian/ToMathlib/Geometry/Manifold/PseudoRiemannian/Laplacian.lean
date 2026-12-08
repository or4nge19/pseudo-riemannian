/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Gradient
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Divergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricDual

/-!
# The Laplacian of a pseudo-Riemannian connection

The Laplacian `Δf = div (grad f)` (O'Neill, Definition 3.50) is the divergence of the metric
gradient, relative to the given connection. Its linearity and product rule hold for `C²` germs in
every signature, without torsion or compatibility assumptions. For a metric-compatible connection
it is also the trace of the raised covariant differential, and so the metric contraction of the
Hessian (`IsMetricCompatible.laplacian_eq_trace_hessian`). Choosing the Levi-Civita connection gives
the Laplace–Beltrami operator in positive signature and the d'Alembert (wave) operator `□` in
Lorentzian signature: one operator, whatever the signature.

## Main definitions

* `CovariantDerivative.laplacian`: `Δf = div (grad f)`.

## Main statements

* `CovariantDerivative.laplacian_add`, `laplacian_sub`, `laplacian_neg`, `laplacian_const_smul`:
  linearity on `C²` germs.
* `CovariantDerivative.laplacian_mul`: `Δ(fg) = f Δg + g Δf + 2 ⟪grad f, grad g⟫`.
* `CovariantDerivative.IsMetricCompatible.laplacian_eq_trace`: the trace of the raised covariant
  differential.
* `CovariantDerivative.contMDiff_laplacian` and its local forms: two derivatives of the function
  and one of the metric are lost.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (gradient, divergence, Laplacian: Definitions 3.47 and 3.50).
-/

open Bundle NormedSpace Filter PseudoRiemannian
open scoped Manifold ContDiff Topology

public noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The Laplacian** `Δf = div (grad f)` (O'Neill, Definition 3.50), relative to the given
connection; the d'Alembertian `□` in Lorentzian signature. -/
@[expose] def laplacian (f : M → ℝ) : M → ℝ :=
  cov.divergence (gradient I f)

@[deprecated (since := "2026-10-15")] alias waveOperator := laplacian

theorem laplacian_apply (f : M → ℝ) (x : M) :
    cov.laplacian f x =
      LinearMap.trace ℝ (TangentSpace I x) (cov (gradient I f) x).toLinearMap :=
  rfl

@[simp] theorem laplacian_const (c : ℝ) : cov.laplacian (fun _ : M ↦ c) = 0 := by
  simp [laplacian]

@[simp] theorem laplacian_zero : cov.laplacian (0 : M → ℝ) = 0 :=
  cov.laplacian_const 0

@[deprecated (since := "2026-10-15")] alias waveOperator_apply := laplacian_apply
@[deprecated (since := "2026-10-15")] alias waveOperator_const := laplacian_const
@[deprecated (since := "2026-10-15")] alias waveOperator_zero := laplacian_zero

section Algebra

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {f g : M → ℝ} {x : M}

theorem laplacian_neg (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.laplacian (-f) x = -cov.laplacian f x := by
  rw [laplacian, gradient_neg, cov.divergence_neg hf.mdifferentiableAt_gradient]
  rfl

theorem laplacian_const_smul (c : ℝ) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.laplacian (c • f) x = c • cov.laplacian f x := by
  have hgrad : gradient I (c • f) = c • gradient I f :=
    funext fun _ ↦ gradient_smul c
  rw [laplacian, hgrad, cov.divergence_const_smul c hf.mdifferentiableAt_gradient]
  rfl

/-- The second-order sum rule is local: only `C²` germs at the evaluation point are needed. -/
theorem laplacian_add (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    cov.laplacian (f + g) x = cov.laplacian f x + cov.laplacian g x := by
  have hmdiff (f : M → ℝ) (h : ContMDiffAt I 𝓘(ℝ) 2 f x) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y := by
    obtain ⟨s, hs, hfs⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).mp
      (h.of_le (by norm_num))
    filter_upwards [interior_mem_nhds.mpr hs] with y hy
    exact (((hfs.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have heq : gradient I (f + g) =ᶠ[𝓝 x] gradient I f + gradient I g := by
    filter_upwards [hmdiff f hf, hmdiff g hg] with y hfy hgy
    exact gradient_add hfy hgy
  rw [laplacian, cov.divergence_congr_of_eventuallyEq
    (hf.add hg).mdifferentiableAt_gradient
    (mdifferentiableAt_add_section hf.mdifferentiableAt_gradient
      hg.mdifferentiableAt_gradient) heq,
    cov.divergence_add hf.mdifferentiableAt_gradient hg.mdifferentiableAt_gradient]
  rfl

theorem laplacian_sub (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    cov.laplacian (f - g) x = cov.laplacian f x - cov.laplacian g x := by
  have hng : ContMDiffAt I 𝓘(ℝ) 2 (-g) x := hg.neg
  rw [sub_eq_add_neg, cov.laplacian_add hf hng, cov.laplacian_neg hg, sub_eq_add_neg]

/-- The principal symbol is the inverse metric: the cross term pairs the two gradients. -/
theorem laplacian_mul (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    cov.laplacian (f * g) x = f x * cov.laplacian g x + g x * cov.laplacian f x +
      2 * inner ℝ (gradient I f x) (gradient I g x) := by
  have hmdiff (f : M → ℝ) (h : ContMDiffAt I 𝓘(ℝ) 2 f x) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y := by
    obtain ⟨s, hs, hfs⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).mp
      (h.of_le (by norm_num))
    filter_upwards [interior_mem_nhds.mpr hs] with y hy
    exact (((hfs.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have heq : gradient I (f * g) =ᶠ[𝓝 x] f • gradient I g + g • gradient I f := by
    filter_upwards [hmdiff f hf, hmdiff g hg] with y hfy hgy
    exact gradient_mul hfy hgy
  have hdf := hf.mdifferentiableAt two_ne_zero
  have hdg := hg.mdifferentiableAt two_ne_zero
  have hgf := hf.mdifferentiableAt_gradient
  have hgg := hg.mdifferentiableAt_gradient
  have hfg : ContMDiffAt I 𝓘(ℝ) 2 (f * g) x := hf.smul hg
  rw [laplacian, cov.divergence_congr_of_eventuallyEq
    hfg.mdifferentiableAt_gradient
    (mdifferentiableAt_add_section (hdf.smul_section hgg) (hdg.smul_section hgf)) heq,
    cov.divergence_add (hdf.smul_section hgg) (hdg.smul_section hgf),
    cov.divergence_smul hgg hdf, cov.divergence_smul hgf hdg]
  rw [← inner_gradient_left f x (gradient I g x),
    ← inner_gradient_left g x (gradient I f x),
    PseudoInnerProductSpace.inner_comm (gradient I g x) (gradient I f x)]
  change f x * cov.laplacian g x + _ + (g x * cov.laplacian f x + _) = _
  ring

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- Metric compatibility identifies the Laplacian with the trace of the raised
covariant differential. No symmetry of the covariant differential is required. -/
theorem IsMetricCompatible.laplacian_eq_trace (hcov : cov.IsMetricCompatible)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.laplacian f x = LinearMap.trace ℝ (TangentSpace I x)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
        (cov.homBundle (trivial I M ℝ) (mvfderiv I f) x)).toLinearMap := by
  have hdf : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I f y)) x :=
    (contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero
  change LinearMap.trace ℝ (TangentSpace I x)
    (cov (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y)
      (mvfderiv I f y)) x).toLinearMap = _
  rw [hcov.cov_sharpL hdf]

@[deprecated (since := "2026-10-15")] alias waveOperator_neg := laplacian_neg
@[deprecated (since := "2026-10-15")] alias waveOperator_const_smul := laplacian_const_smul
@[deprecated (since := "2026-10-15")] alias waveOperator_add := laplacian_add
@[deprecated (since := "2026-10-15")] alias waveOperator_sub := laplacian_sub
@[deprecated (since := "2026-10-15")] alias waveOperator_mul := laplacian_mul
@[deprecated (since := "2026-10-15")] alias IsMetricCompatible.waveOperator_eq_trace :=
  IsMetricCompatible.laplacian_eq_trace

end Algebra

section Regularity

variable {n : ℕ∞ω}
  [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]
  {f : M → ℝ}

/-- Two derivatives of the function and one derivative of the metric are lost in the operator. -/
theorem contMDiffOn_laplacian {s : Set M}
    (hcov : ContMDiffCovariantDerivativeOn E n cov s)
    (hf : ContMDiffOn I 𝓘(ℝ) ((n + 1) + 1) f s) (hs : IsOpen s) :
    ContMDiffOn I 𝓘(ℝ) n (cov.laplacian f) s :=
  cov.contMDiffOn_divergence hcov (hf.gradient hs)

/-- The Laplacian preserves the expected regularity, including smooth and analytic orders. -/
theorem contMDiff_laplacian [ContMDiffCovariantDerivative cov n]
    (hf : ContMDiff I 𝓘(ℝ) ((n + 1) + 1) f) :
    ContMDiff I 𝓘(ℝ) n (cov.laplacian f) :=
  cov.contMDiff_divergence hf.gradient

variable [T2Space M] [IsManifold I (n + 1) M] [ContMDiffCovariantDerivative cov n]

/-- Native connection locality restricts the regularity theorem to open domains. -/
theorem contMDiffOn_laplacian_of_isOpen {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn I 𝓘(ℝ) ((n + 1) + 1) f s) (hn : n + 1 ≤ ∞) :
    ContMDiffOn I 𝓘(ℝ) n (cov.laplacian f) s :=
  cov.contMDiffOn_divergence_of_isOpen hs (hf.gradient hs) hn

/-- Finite-order germs suffice for local regularity of the Laplacian. -/
theorem contMDiffAt_laplacian
    [ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I]
    {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ((n + 1) + 1) f x) (hn : n + 1 < ∞) :
    ContMDiffAt I 𝓘(ℝ) n (cov.laplacian f) x :=
  cov.contMDiffAt_divergence hf.gradient hn

@[deprecated (since := "2026-10-15")] alias contMDiffOn_waveOperator := contMDiffOn_laplacian
@[deprecated (since := "2026-10-15")] alias contMDiff_waveOperator := contMDiff_laplacian
@[deprecated (since := "2026-10-15")] alias contMDiffOn_waveOperator_of_isOpen :=
  contMDiffOn_laplacian_of_isOpen
@[deprecated (since := "2026-10-15")] alias contMDiffAt_waveOperator := contMDiffAt_laplacian

end Regularity

end CovariantDerivative
