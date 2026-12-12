/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # First variations, end to end

The pointwise variational layer (`PseudoRiemannian/Variation.lean`,
`Pseudo/Perturbation.lean`, `Calculus/Deriv/Det.lean`) is checked against closed forms.

* **Jacobi's formula at a singular matrix**: `det diag(s, 1)` has derivative `1 = tr (adj A · A')`
  at `s = 0`, where `A(0)` is not invertible.
* **The Lorentzian volume density**: on the Minkowski plane `dx² - dt²`, along `h = dt²` the
  density `√|det(g + s h)| = √(1 - s)` has derivative `-½ = ½ tr_g h · √|det g|`; the sign of
  `tr_g h = g^{tt} h_{tt} = -1` is that of the inverse metric. Both the formula and a direct
  computation are given.
* **The conformal variation of scalar curvature** is a corollary of the first variation of scalar
  curvature (`IsPseudoLeviCivitaConnection.hasDerivAt_scalarCurvature`): along `h = f g`,
  `δ scal = -f scal - (n - 1) Δf`, in every signature and dimension. For `f = c` constant the
  Levi-Civita connection of `g` is Levi-Civita for every `(1 + s c) g`, so the family hypothesis
  holds, and the derivative `-c scal` is checked against the direct computation
  `scal_{(1 + s c) g} = (1 + s c)⁻¹ scal`. For any `C²` function `f` a family is supplied by
  `IsPseudoLeviCivitaConnection.exists_leviCivita_family`, and the conformal variation holds along
  it.
-/

public noncomputable section

open Bundle CovariantDerivative Filter PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace VariationTest

/-! ### Jacobi's formula -/

/-- Jacobi's formula needs no invertibility: `det diag(s, 1) = s`. -/
example : HasDerivAt (fun s : ℝ ↦ (!![s, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det) 1 0 := by
  have h := Matrix.hasDerivAt_det (A := fun s : ℝ ↦ !![s, 0; 0, 1]) (A' := !![1, 0; 0, 0])
    (s₀ := 0) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hasDerivAt_id', hasDerivAt_const]
  convert h using 1
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

/-! ### The Lorentzian volume density -/

section Minkowski

local notation "P" => ℝ × ℝ

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- The perturbation `h = dt²`, `h(v, w) = v_t w_t`. -/
@[expose] def dt2 : P →L[ℝ] P →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `dt♯ = -∂_t`: the inverse metric has `g^{tt} = -1`. -/
theorem sharpL_snd : sharpL P (ContinuousLinearMap.snd ℝ ℝ ℝ) = (0, -1) := by
  change (flatEquiv ℝ P).symm (ContinuousLinearMap.snd ℝ ℝ ℝ) = (0, -1)
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext <;> simp

theorem metricTrace_dt2 : metricTrace dt2 = -1 := by
  rw [dt2, metricTrace_smulRight, sharpL_snd]
  rfl

theorem det_gram (s : ℝ) : (Matrix.of fun i j ↦
    (((PseudoInnerProductSpace.sharpEquiv P).symm : P →L[ℝ] P →L[ℝ] ℝ) + s • dt2)
    (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)).det = s - 1 := by
  simp [Matrix.det_fin_two, dt2]
  ring

theorem det_gram_zero : (Matrix.of fun i j ↦ pseudoInner ℝ (Module.Basis.finTwoProd ℝ i)
    (Module.Basis.finTwoProd ℝ j) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  simp [Matrix.det_fin_two]

/-- The first variation of `√|det g|` along `dt²`, from `½ tr_g h √|det g|`. -/
example : HasDerivAt (fun s : ℝ ↦ √|(Matrix.of fun i j ↦
    (((PseudoInnerProductSpace.sharpEquiv P).symm : P →L[ℝ] P →L[ℝ] ℝ) + s •
      dt2) (Module.Basis.finTwoProd ℝ i)
      (Module.Basis.finTwoProd ℝ j)).det|) (-2⁻¹) 0 := by
  convert hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul (Module.Basis.finTwoProd ℝ) dt2
    using 1
  rw [metricTrace_dt2, det_gram_zero]
  norm_num

/-- The same derivative, computed directly: `√|det(g + s dt²)| = √(1 - s)` near `0`. -/
example : HasDerivAt (fun s : ℝ ↦ √|(Matrix.of fun i j ↦
    (((PseudoInnerProductSpace.sharpEquiv P).symm : P →L[ℝ] P →L[ℝ] ℝ) + s •
      dt2) (Module.Basis.finTwoProd ℝ i)
      (Module.Basis.finTwoProd ℝ j)).det|) (-2⁻¹) 0 := by
  simp only [det_gram]
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have h2 := h1.sqrt (by norm_num)
  have hev : (fun s : ℝ ↦ √|s - 1|) =ᶠ[𝓝 0] fun s ↦ √(1 - s) := by
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
    rw [abs_of_neg (by linarith), neg_sub]
  convert h2.congr_of_eventuallyEq hev using 1
  norm_num

end Minkowski

/-! ### The conformal variation of scalar curvature -/

section Conformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- **The conformal variation of scalar curvature**: along `h = f g`, with `∇ˢ` Levi-Civita for
`(1 + s f) g` near `x`, `δ scal = -f scal - (n - 1) Δf` with `Δ = div ∘ grad`. -/
theorem hasDerivAt_scalarCurvature_conformal (hcov : cov.IsPseudoLeviCivitaConnection) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {x : M}
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) +
            s • (f z • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
              TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ))) y = 0) :
    HasDerivAt (fun s : ℝ ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            s • (f x • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))).inverse) ∘L
          (covs s).ricci x).toLinearMap)
      (-f x * cov.scalarCurvature x - ((Module.finrank ℝ E : ℝ) - 1) * cov.laplacian f x) 0 := by
  have hfg : (fun z ↦ f z • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
      TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)) =
      fun z ↦ f z • pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I z) := by
    simp_rw [coe_flatEquiv]
  have hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
        (f y • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ))) y := by
    refine Eventually.of_forall fun y ↦ ?_
    simp_rw [coe_flatEquiv]
    exact (hf y).smul_section (contMDiff_pseudoInnerSL I 2 E (TangentSpace I : M → Type _) y)
  have hsymm : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace I y,
      (f y • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) a b =
      (f y • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) b a :=
    Eventually.of_forall fun y a b ↦ by simp [real_pseudoInner_comm b a]
  convert hcov.hasDerivAt_scalarCurvature hh hsymm hcovs using 1
  -- `⟨f g, Ric⟩ = f scal`.
  have hRic : metricInner (f x • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) (cov.ricci x) =
      f x * cov.scalarCurvature x := by
    rw [metricInner_smul_left, metricInner_comm, coe_flatEquiv, metricInner_pseudoInnerSL]
    rfl
  -- `(div (f g))♯ = grad f`.
  have hdiv : (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin
      (fun z ↦ f z • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)) y)) =
      PseudoRiemannian.gradient I f := by
    funext y
    rw [hfg, hcov.isPseudoMetricCompatible.divergenceBilin_smul_pseudoInnerSL
      ((hf y).mdifferentiableAt (by norm_num))]
    rfl
  -- `tr_g (f g) = n f`.
  have htr : (fun y ↦ metricTrace (f y •
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ))) =
      (Module.finrank ℝ E : ℝ) • f := by
    funext y
    rw [metricTrace_smul, coe_flatEquiv, metricTrace_pseudoInnerSL, Pi.smul_apply, smul_eq_mul,
      mul_comm]
    rfl
  rw [hRic, hdiv, htr, cov.laplacian_const_smul _ (hf x), smul_eq_mul]
  change _ = _ + (cov.laplacian f x - _)
  ring

omit [T2Space M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1] in
/-- **The family hypothesis is satisfiable**: the Levi-Civita connection of `g` is Levi-Civita
for every constant rescaling `(1 + s c) g`, since it makes `g` parallel. -/
theorem eventually_leviCivita_const (hcov : cov.IsPseudoLeviCivitaConnection) (c : ℝ) (x : M) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, cov.torsion y = 0 ∧
      cov.homBundle (cov.homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) +
            s • ((fun _ ↦ c) z • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
              TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ))) y = 0 := by
  refine Eventually.of_forall fun s ↦ Eventually.of_forall fun y ↦ ⟨by rw [hcov.torsion]; rfl, ?_⟩
  have hfun : (fun z : M ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
      TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) +
        s • ((fun _ ↦ c) z • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ))) =
      (1 + s * c) • fun z ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I z) := by
    funext z
    ext v w
    simp only [coe_flatEquiv, add_apply, smul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.smul_const
    _ (mdifferentiableAt_pseudoInnerSL y), hcov.isPseudoMetricCompatible.homBundle_pseudoInnerSL y]
  ext u v w
  simp

/-- The constant rescaling through the Palatini chain: `δ scal = -c scal`. -/
example (hcov : cov.IsPseudoLeviCivitaConnection) (c : ℝ) (x : M) :
    HasDerivAt (fun s : ℝ ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            s • (c • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))).inverse) ∘L
          cov.ricci x).toLinearMap)
      (-c * cov.scalarCurvature x) 0 := by
  have h := hasDerivAt_scalarCurvature_conformal (covs := fun _ ↦ cov) hcov
    (f := fun _ ↦ c) contMDiff_const (eventually_leviCivita_const hcov c x)
  simpa using h

/-- The constant rescaling computed directly: `(1 + s c) g` has inverse `(1 + s c)⁻¹ ♯`, so its
scalar curvature is `(1 + s c)⁻¹ scal`, of derivative `-c scal` at `0`. -/
example (c : ℝ) (x : M) :
    HasDerivAt (fun s : ℝ ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            s • (c • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))).inverse) ∘L
          cov.ricci x).toLinearMap)
      (-c * cov.scalarCurvature x) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  set A : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun s ↦
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ) +
      s • (c • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) with hA
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), 1 + s * c ≠ 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne
      (by simp)
  have hinv : ∀ᶠ s in 𝓝 (0 : ℝ), (A s).inverse = (1 + s * c)⁻¹ • sharpL (TangentSpace I x) := by
    filter_upwards [eventually_isInvertible_flatEquiv_add_smul
      (c • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ)),
      hne] with s hs hs0
    have hBA : ((1 + s * c)⁻¹ • sharpL (TangentSpace I x)) ∘L A s =
        ContinuousLinearMap.id ℝ (TangentSpace I x) := by
      ext v
      have hv : A s v = (1 + s * c) • pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x) v := by
        ext w
        simp only [hA, coe_flatEquiv, add_apply,
          smul_apply, smul_eq_mul]
        ring
      rw [ContinuousLinearMap.comp_apply, hv, smul_apply, map_smul,
        sharpL_pseudoInnerSL, smul_smul, inv_mul_cancel₀ hs0, one_smul,
        ContinuousLinearMap.id_apply]
    calc (A s).inverse = (((1 + s * c)⁻¹ • sharpL (TangentSpace I x)) ∘L A s) ∘L (A s).inverse := by
          rw [hBA, ContinuousLinearMap.id_comp]
      _ = _ := by rw [ContinuousLinearMap.comp_assoc, hs.self_comp_inverse,
          ContinuousLinearMap.comp_id]
  have hev : (fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
      ((A s).inverse ∘L cov.ricci x).toLinearMap) =ᶠ[𝓝 0]
      fun s ↦ (1 + s * c)⁻¹ * cov.scalarCurvature x := by
    filter_upwards [hinv] with s hs
    rw [hs, ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul, map_smul,
      smul_eq_mul]
    rfl
  have hd : HasDerivAt (fun s : ℝ ↦ (1 + s * c)⁻¹ * cov.scalarCurvature x)
      (-c * cov.scalarCurvature x) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1).inv (by simp)).mul_const
      (cov.scalarCurvature x)
    convert h using 1 <;> simp
  exact hd.congr_of_eventuallyEq hev

omit [T2Space M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- A conformal perturbation `f g` of a `C²` function `f` is `C²`. -/
theorem contMDiffAt_smul_flatEquiv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (y : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
        (f y • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ))) y := by
  simp_rw [coe_flatEquiv]
  exact (hf y).smul_section (contMDiff_pseudoInnerSL I 2 E (TangentSpace I : M → Type _) y)

/-- **The conformal variation of scalar curvature with no family hypothesis**: for every `C²`
function `f`, along `h = f g` some family `∇ˢ` of Levi-Civita connections of `(1 + s f) g` near
`x` exists (`IsPseudoLeviCivitaConnection.exists_leviCivita_family`), and along it
`δ scal = -f scal - (n - 1) Δf`. -/
example (hcov : cov.IsPseudoLeviCivitaConnection) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    ∃ covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _),
      ∃ _ : ∀ s, ContMDiffCovariantDerivative (covs s) 1,
      HasDerivAt (fun s : ℝ ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            s • (f x • ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))).inverse) ∘L
          (covs s).ricci x).toLinearMap)
      (-f x * cov.scalarCurvature x - ((Module.finrank ℝ E : ℝ) - 1) * cov.laplacian f x) 0 := by
  obtain ⟨covs, hC, hcovs⟩ := hcov.exists_leviCivita_family
    (Eventually.of_forall (contMDiffAt_smul_flatEquiv hf))
    (Eventually.of_forall fun y a b ↦ by simp [real_pseudoInner_comm b a])
  exact ⟨covs, hC, hasDerivAt_scalarCurvature_conformal hcov hf
    (hcovs.mono fun _ hs ↦ hs.mono fun _ hy ↦ hy.2)⟩

end Conformal

end VariationTest
