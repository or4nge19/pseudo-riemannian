/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Covariance
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubmanifold
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere

/-! # General covariance of Einstein's equation, end to end

**A nonlinear coordinate change of Minkowski space.** On `F × ℝ` with `⟪x, x'⟫ - t t'` the shear
`σ (x, t) = (x, t + ⟪x, x⟫)` is an analytic diffeomorphism, not affine. The pulled-back metric
`σ^* η`, `⟪u, v⟫_p = ⟪u₁, v₁⟫ - (u₂ + 2⟪p₁, u₁⟫)(v₂ + 2⟪p₁, v₁⟫)`, is Minkowski space read in the
chart `σ`. General covariance (`IsPseudoLeviCivitaConnection.satisfiesEinstein_mpullbackBilin`)
makes the library's `pseudoLeviCivitaConnection` of `σ^* η` solve the vacuum equation. The chart is
not the trivial one: the Christoffel symbols of `σ^* η` in the identity chart are
`Γ(v, w) = (0, 2⟪v₁, w₁⟫)`, read off the connection on constant fields through naturality, and they
are nonzero as soon as `F ≠ 0`.

**Preserving the metric is forced.** The shear is not an isometry of `η`: Minkowski space solves
`G + η = η` and not `G + η = σ^* η`.

**Equal dimension is forced.** The unit sphere `S³ ⊂ ℝ⁴` is an analytic isometric immersion of
codimension one. Flat `ℝ⁴` solves `G = 0`, but `S³` has `G = -g`, so it does not solve the
pulled-back equation.

**Surjectivity is forced in the equivalence.** The inclusion of the punctured space `V \ {0}` into
a pseudo-Euclidean space `V ≠ 0` is an analytic local isometry. For the source `T` equal to the
metric at the origin and zero elsewhere, `V \ {0}` solves `G = f^* T`, while `V` does not solve
`G = T`.

**Equal dimension is forced in the equivalence too.** `ℝ` with the discrete topology is a
`0`-dimensional analytic manifold, and the identity onto `ℝ` is an analytic surjective isometry:
every form vanishes on the `0`-dimensional side, so it solves the pulled-back equation `G + g = 0`,
which `ℝ` does not solve.

**General covariance on one manifold.** The metric-level equivalence applies to the two metrics
`σ^* η` and `η` of `F × ℝ` (`satisfiesEinstein_shearMetric`).
-/

public noncomputable section

open PseudoRiemannian CovariantDerivative
open scoped Manifold ContDiff

namespace CovarianceTest

/-! ### A nonlinear coordinate change of Minkowski space -/

section Shear

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- The shear `(x, t) ↦ (x, t + ⟪x, x⟫)` of `F × ℝ`, an analytic diffeomorphism. -/
@[expose] def shear : (F × ℝ) ≃ₘ^ω⟮𝓘(ℝ, F × ℝ), 𝓘(ℝ, F × ℝ)⟯ (F × ℝ) where
  toFun p := (p.1, p.2 + inner ℝ p.1 p.1)
  invFun p := (p.1, p.2 - inner ℝ p.1 p.1)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun :=
    (contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.inner ℝ contDiff_fst))).contMDiff
  contMDiff_invFun :=
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.inner ℝ contDiff_fst))).contMDiff

theorem coe_shear : ⇑(shear F) = fun p : F × ℝ ↦ (p.1, p.2 + inner ℝ p.1 p.1) :=
  rfl

/-- The derivative of the shear, `Dσ_p (a, s) = (a, s + ⟪p₁, a⟫ + ⟪a, p₁⟫)`. -/
theorem fderiv_shear (p v : F × ℝ) :
    fderiv ℝ (shear F) p v = (v.1, v.2 + (inner ℝ p.1 v.1 + inner ℝ v.1 p.1)) := by
  have h : HasFDerivAt (fun q : F × ℝ ↦ (q.1, q.2 + inner ℝ q.1 q.1))
      ((ContinuousLinearMap.fst ℝ F ℝ).prod (ContinuousLinearMap.snd ℝ F ℝ +
        (fderivInnerCLM ℝ (p.1, p.1)).comp
          ((ContinuousLinearMap.fst ℝ F ℝ).prod (ContinuousLinearMap.fst ℝ F ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hasFDerivAt_fst.inner ℝ hasFDerivAt_fst))
  rw [coe_shear, h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderivInnerCLM_apply]

/-- The differential of the shear. -/
theorem mfderiv_shear (p : F × ℝ) (v : TangentSpace 𝓘(ℝ, F × ℝ) p) :
    mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F) p v =
      (v.1, v.2 + (inner ℝ p.1 v.1 + inner ℝ v.1 p.1)) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_shear F p v

/-- **`σ^* η` in the identity chart**: `⟪dσ u, dσ v⟫ = ⟪u₁, v₁⟫ - (u₂ + ⟪p₁, u₁⟫ + ⟪u₁, p₁⟫)
(v₂ + ⟪p₁, v₁⟫ + ⟪v₁, p₁⟫)`, whose components are not constant. -/
theorem inner_mfderiv_shear (p : F × ℝ) (u v : TangentSpace 𝓘(ℝ, F × ℝ) p) :
    letI := tangentPseudoInnerProductSpace (F × ℝ)
    pseudoInner ℝ (mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F) p u)
        (mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F) p v) = inner ℝ u.1 v.1 -
      (u.2 + (inner ℝ p.1 u.1 + inner ℝ u.1 p.1)) *
        (v.2 + (inner ℝ p.1 v.1 + inner ℝ v.1 p.1)) :=
  (PseudoInnerProductSpace.prodDiff_pseudoInner F ℝ
    (mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F) p u)
    (mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F) p v)).trans
      (by rw [mfderiv_shear, mfderiv_shear, Real.inner_apply])

/-- The field `z ↦ dσ w` read at `σ z`: `z ↦ (w₁, w₂ + ⟪z₁, w₁⟫ + ⟪w₁, z₁⟫)`, an affine field. -/
@[expose] def shearField (w : F × ℝ) (z : F × ℝ) : F × ℝ :=
  (w.1, w.2 + (inner ℝ z.1 w.1 + inner ℝ w.1 z.1))

theorem fderiv_shearField (w z a : F × ℝ) :
    fderiv ℝ (shearField F w) z a = (0, inner ℝ a.1 w.1 + inner ℝ w.1 a.1) := by
  have h : HasFDerivAt (shearField F w) _ z :=
    (hasFDerivAt_const w.1 z).prodMk ((hasFDerivAt_const w.2 z).add
      ((hasFDerivAt_fst.inner ℝ (hasFDerivAt_const w.1 z)).add
        ((hasFDerivAt_const w.1 z).inner ℝ hasFDerivAt_fst)))
  rw [h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', zero_apply, fderivInnerCLM_apply,
    inner_zero_left, inner_zero_right, zero_add, add_zero]

/-- The vector-space identity behind the Christoffel symbols of `σ^* η`:
`D(dσ w)(dσ v) = dσ (0, ⟪v₁, w₁⟫ + ⟪w₁, v₁⟫)`. -/
theorem fderiv_shearField_fderiv_shear (p v w : F × ℝ) :
    fderiv ℝ (shearField F w) (shear F p) (fderiv ℝ (shear F) p v) =
      fderiv ℝ (shear F) p (0, inner ℝ v.1 w.1 + inner ℝ w.1 v.1) := by
  rw [fderiv_shearField, fderiv_shear, fderiv_shear]
  simp

variable [FiniteDimensional ℝ F]

/-- **Minkowski space in the sheared chart**, `g = σ^* η`. Its nondegeneracy is not a hypothesis:
`dσ` is invertible (`pullbackForm_nondegenerate`). -/
@[expose] def shearMetric : PseudoRiemannianMetric 𝓘(ℝ, F × ℝ) ∞ (F × ℝ) :=
  letI := tangentPseudoInnerProductSpace (F × ℝ)
  Bundle.ContMDiffPseudoRiemannianMetric.pullback (shear F) ((shear F).contMDiff.of_le le_top)
    fun _ ↦ pullbackForm_nondegenerate ((shear F).isInvertible_mfderiv (by simp))

/-- The components of `σ^* η` are those of `inner_mfderiv_shear`. -/
theorem inner_shearMetric (p : F × ℝ) (u v : TangentSpace 𝓘(ℝ, F × ℝ) p) :
    letI := (shearMetric F).toPseudoInnerProductSpace
    pseudoInner ℝ u v = inner ℝ u.1 v.1 -
      (u.2 + (inner ℝ p.1 u.1 + inner ℝ u.1 p.1)) *
        (v.2 + (inner ℝ p.1 v.1 + inner ℝ v.1 p.1)) :=
  inner_mfderiv_shear F p u v

/-- **The vacuum equation transports to the sheared chart**: the library's Levi-Civita connection
of `σ^* η` solves `G = 0`, by general covariance from the flat connection of Minkowski space. -/
theorem isEinsteinVacuum_shearMetric :
    letI := (shearMetric F).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ)).IsEinsteinVacuum 0 := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have h := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ)
    ).satisfiesEinstein_mpullbackBilin (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent
    ((shear F).contMDiff.of_le le_top) rfl (fun _ _ _ ↦ rfl) (isEinsteinVacuum_minkowski F)
  rwa [mpullbackBilin_zero] at h

/-- **General covariance on one manifold, for the metrics**: `σ^* η` solves Einstein's vacuum
equation of the metric, by `PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff` for the two
metrics `σ^* η` and `η` of `F × ℝ`, told apart by naming the instance argument. -/
theorem satisfiesEinstein_shearMetric :
    letI := (shearMetric F).toPseudoInnerProductSpace
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) 0 1 0 := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have h := (PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff
    (instN := tangentPseudoInnerProductSpace (F × ℝ)) ((shear F).contMDiff.of_le le_top) rfl
    (fun _ _ _ ↦ rfl) (shear F).surjective (Λ := 0) (κ := 1) (T := 0)).2
    (satisfiesEinstein_minkowski F)
  rwa [mpullbackBilin_zero] at h

/-- **The Levi-Civita connection of `σ^* η` on constant fields** is
`∇_v w = (0, ⟪v₁, w₁⟫ + ⟪w₁, v₁⟫)`: the field `w` is `σ`-related to `shearField w`, and the
connection of Minkowski space is the flat derivative. -/
theorem pseudoLeviCivitaConnection_shearMetric_const (p v w : F × ℝ) :
    letI := (shearMetric F).toPseudoInnerProductSpace
    pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ) (fun _ ↦ w) p v =
      ((0, inner ℝ v.1 w.1 + inner ℝ w.1 v.1) : F × ℝ) := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have hY := (TangentBundle.mdifferentiableAt_section_model_space_iff (Y := fun _ ↦ w)
    (x := p)).mpr (differentiableAt_const w)
  have hY' := (TangentBundle.mdifferentiableAt_section_model_space_iff (Y := shearField F w)
    (x := shear F p)).mpr ((differentiableAt_const _).prodMk ((differentiableAt_const _).add
      ((differentiableAt_fst.inner ℝ (differentiableAt_const _)).add
        ((differentiableAt_const _).inner ℝ differentiableAt_fst))))
  have h := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ)
    ).mfderiv_apply_eq_apply_mfderiv (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent
    (((shear F).contMDiff p).of_le le_top) rfl (.of_forall fun _ _ _ ↦ rfl) hY hY'
    (.of_forall fun y ↦ mfderiv_shear F y w) v
  apply ((shear F).isInvertible_mfderiv (by simp) (x := p)).injective
  refine h.trans ((trivialTangent_apply (shearField F w) (shear F p) _).trans ?_)
  rw [mfderiv_eq_fderiv]
  exact fderiv_shearField_fderiv_shear F p v w

/-- **The Christoffel symbols of `σ^* η` in the identity chart** are
`Γ(v, w) = (0, ⟪v₁, w₁⟫ + ⟪w₁, v₁⟫)`: `∇_v w = Dw(v) + Γ(v, w)` for the constant field `w`
(`IsPseudoLeviCivitaConnection.fromTangentSpace_apply`). -/
theorem christoffel_shearMetric (x₀ p v w : F × ℝ) :
    letI := (shearMetric F).toPseudoInnerProductSpace
    christoffel (metricInChart 𝓘(ℝ, F × ℝ) x₀) p v w = (0,
      inner ℝ v.1 w.1 + inner ℝ w.1 v.1) := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have hg (x : F × ℝ) (u u' : TangentSpace 𝓘(ℝ, F × ℝ) x) : pseudoInner ℝ u u' =
      metricInChart 𝓘(ℝ, F × ℝ) x₀ x (NormedSpace.fromTangentSpace x u)
        (NormedSpace.fromTangentSpace x u') := by
    rw [metricInChart_model_space]
    rfl
  have h := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    𝓘(ℝ, F × ℝ)).fromTangentSpace_apply hg
    ((TangentBundle.mdifferentiableAt_section_model_space_iff (Y := fun _ ↦ w) (x := p)).mpr
      (differentiableAt_const w)) v
  have h0 : fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) p = 0 :=
    (hasFDerivAt_const w p).fderiv
  beta_reduce at h
  rw [h0, zero_apply, zero_add] at h
  exact h.symm.trans (pseudoLeviCivitaConnection_shearMetric_const F p v w)

/-- **Curvature is natural on the shear**: `σ^* η` is flat, read off from Minkowski space through
`mfderiv_curvatureTensor_of_isometry` and the invertible `dσ`, although its Christoffel symbols
do not vanish (`christoffel_shearMetric_ne_zero`). -/
theorem curvatureTensor_shearMetric (p : F × ℝ) (u v w : TangentSpace 𝓘(ℝ, F × ℝ) p) :
    letI := (shearMetric F).toPseudoInnerProductSpace
    pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ) |>.curvatureTensor p u v w = 0 := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have h := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ)
    ).mfderiv_curvatureTensor_of_isometry (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent (((shear F).contMDiff p).of_le le_top) rfl
    (.of_forall fun _ _ _ ↦ rfl) u v w
  rw [CovariantDerivative.curvatureTensor_trivialTangent] at h
  exact ((shear F).isInvertible_mfderiv (by simp) (x := p)).injective (h.trans (map_zero _).symm)

/-- **Ricci, scalar curvature and the Einstein tensor are natural on the shear**: those of
`σ^* η` are the pullbacks of those of Minkowski space (`ricci_eq_mpullbackBilin_of_isometry`,
`scalarCurvature_eq_of_isometry`, `einsteinTensor_eq_mpullbackBilin_of_isometry`). -/
theorem ricci_scalarCurvature_einsteinTensor_shearMetric (p : F × ℝ) :
    letI := (shearMetric F).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ)).ricci p =
        mpullbackBilin 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F)
          (letI := tangentPseudoInnerProductSpace (F × ℝ); (trivialTangent ℝ (F × ℝ)).ricci) p ∧
      (pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ)).scalarCurvature p =
        (letI := tangentPseudoInnerProductSpace (F × ℝ);
          (trivialTangent ℝ (F × ℝ)).scalarCurvature (shear F p)) ∧
      (pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (F × ℝ)).einsteinTensor p =
        mpullbackBilin 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F)
          (letI := tangentPseudoInnerProductSpace (F × ℝ);
            (trivialTangent ℝ (F × ℝ)).einsteinTensor) p := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, F × ℝ) (M := F × ℝ)
  have hf : ContMDiffAt 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) 3 (shear F) p :=
    ((shear F).contMDiff p).of_le le_top
  exact ⟨hcov.ricci_eq_mpullbackBilin_of_isometry (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent hf rfl (.of_forall fun _ _ _ ↦ rfl),
    hcov.scalarCurvature_eq_of_isometry (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent hf rfl (.of_forall fun _ _ _ ↦ rfl),
    hcov.einsteinTensor_eq_mpullbackBilin_of_isometry
    (instN := tangentPseudoInnerProductSpace (F × ℝ))
    isPseudoLeviCivitaConnection_trivialTangent hf rfl (.of_forall fun _ _ _ ↦ rfl)⟩

/-- **The sheared chart is not the trivial one**: the Christoffel symbols of `σ^* η` do not
vanish at any point as soon as `F ≠ 0`. -/
theorem christoffel_shearMetric_ne_zero [Nontrivial F] (x₀ p : F × ℝ) :
    letI := (shearMetric F).toPseudoInnerProductSpace
    christoffel (metricInChart 𝓘(ℝ, F × ℝ) x₀) p ≠ 0 := by
  let _ := (shearMetric F).toPseudoInnerProductSpace
  obtain ⟨a, ha⟩ := exists_ne (0 : F)
  intro h
  have h' := christoffel_shearMetric F x₀ p (a, 0) (a, 0)
  rw [h, zero_apply, zero_apply] at h'
  have h2 := congrArg Prod.snd h'
  simp only [Prod.snd_zero] at h2
  have h3 : inner ℝ a a = (0 : ℝ) := by linarith
  exact ha (inner_self_eq_zero.mp h3)

end Shear

/-! ### Preserving the metric is forced -/

section NotIsometric

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- **Preserving the metric is forced** in
`IsPseudoLeviCivitaConnection.satisfiesEinstein_mpullbackBilin`: the shear is an analytic
diffeomorphism of Minkowski space onto itself, not an isometry of `η`.
With `Λ = κ = 1` Minkowski space solves `G + η = η` but not `G + η = σ^* η`. -/
theorem not_satisfiesEinstein_mpullbackBilin_shear [Nontrivial F] :
    (trivialTangent ℝ (F × ℝ)).SatisfiesEinstein 1 1
      (fun _ ↦ PseudoInnerProductSpace.pseudoInnerSL) ∧
      ¬ (trivialTangent ℝ (F × ℝ)).SatisfiesEinstein 1 1
        (mpullbackBilin 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (shear F)
          fun _ ↦ PseudoInnerProductSpace.pseudoInnerSL) := by
  refine ⟨fun x ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    have h1 := congr($(isEinsteinVacuum_minkowski F x) u v)
    simp only [add_apply, smul_apply, smul_eq_mul, one_mul, zero_mul, Pi.zero_apply,
      zero_apply] at h1 ⊢
    linarith
  · obtain ⟨a, ha⟩ := exists_ne (0 : F)
    let u : TangentSpace 𝓘(ℝ, F × ℝ) ((a, 0) : F × ℝ) := (a, 0)
    let v : TangentSpace 𝓘(ℝ, F × ℝ) ((a, 0) : F × ℝ) := (0, 1)
    have h0 := congr($(h (a, 0)) u v)
    have h1 := congr($(isEinsteinVacuum_minkowski F (a, 0)) u v)
    simp only [add_apply, smul_apply, smul_eq_mul, one_mul, zero_mul, Pi.zero_apply,
      zero_apply, mpullbackBilin_apply] at h0 h1
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply,
      inner_mfderiv_shear] at h0
    have e1 : pseudoInner ℝ u v = inner ℝ a (0 : F) - inner ℝ (0 : ℝ) 1 :=
      PseudoInnerProductSpace.prodDiff_pseudoInner F ℝ u v
    rw [e1] at h0
    simp only [u, v, inner_zero_left, inner_zero_right, zero_add, add_zero, mul_one,
      sub_zero, zero_sub] at h0 h1
    have h3 : inner ℝ a a = (0 : ℝ) := by linarith
    exact ha (inner_self_eq_zero.mp h3)

end NotIsometric

/-! ### Equal dimension is forced -/

section Sphere

local notation "W" => EuclideanSpace ℝ (Fin 4)

instance : Fact (Module.finrank ℝ W = 3 + 1) := ⟨by simp⟩

attribute [local instance] tangentPseudoInnerProductSpace

/-- **Equal dimension is forced** in
`IsPseudoLeviCivitaConnection.satisfiesEinstein_mpullbackBilin`: the round `S³ ⊂ ℝ⁴` is an analytic
isometric immersion of codimension one, `ℝ⁴` solves `G = 0`, and `S³`, which solves `G + g = 0`,
does not solve the pulled-back equation `G = 0`. -/
theorem not_satisfiesEinstein_mpullbackBilin_coe_sphere :
    ContMDiff (𝓡 3) 𝓘(ℝ, W) ω (Subtype.val : Metric.sphere (0 : W) 1 → W) ∧
      (∀ (x : Metric.sphere (0 : W) 1) (u w : TangentSpace (𝓡 3) x),
        pseudoInner ℝ (mfderiv (𝓡 3) 𝓘(ℝ, W) Subtype.val x u)
          (mfderiv (𝓡 3) 𝓘(ℝ, W) Subtype.val x w) = pseudoInner ℝ u w) ∧
      (trivialTangent ℝ W).SatisfiesEinstein 0 1 0 ∧
      ¬ (pseudoLeviCivitaConnection (𝓡 3) (Metric.sphere (0 : W) 1)).SatisfiesEinstein 0 1
        (mpullbackBilin (𝓡 3) 𝓘(ℝ, W) Subtype.val 0) := by
  refine ⟨contMDiff_coe_sphere, isIsometricImmersion_coe_sphere.inner_mfderiv,
    isEinsteinVacuum_trivialTangent, fun h ↦ ?_⟩
  rw [mpullbackBilin_zero] at h
  let x₀ : Metric.sphere (0 : W) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡 3) x₀, v ≠ 0 :=
    exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  refine hv (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have h0 := congr($(h x₀) v w)
  have h1 := congr($(isEinsteinVacuum_pseudoLeviCivitaConnection_sphere (V := W) (n := 3) x₀) v w)
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.zero_apply, zero_apply] at h0 h1
  rw [PseudoInnerProductSpace.pseudoInnerSL_apply] at h0 h1
  have hc : (((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 2) / 2 = 1 := by norm_num
  rw [hc] at h1
  linarith

end Sphere

/-! ### Surjectivity is forced in the equivalence -/

section Punctured

open TopologicalSpace
open scoped TopologicalSpace.Opens

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- The punctured space `V \ {0}`. -/
@[expose] def punctured : Opens V := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The source equal to the metric at the origin and zero elsewhere. -/
@[expose] noncomputable def pointSource (y : V) :
    TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ := by
  classical
  exact if y = 0 then PseudoInnerProductSpace.pseudoInnerSL else 0

/-- **Surjectivity is forced** in
`IsPseudoLeviCivitaConnection.satisfiesEinstein_mpullbackBilin_iff`: the inclusion of `V \ {0}` is
an analytic local isometry onto a proper open subset, the source `pointSource V` pulls back to zero,
`V \ {0}` solves `G = f^* T` and `V` does not solve `G = T`. -/
theorem satisfiesEinstein_punctured_and_not [Nontrivial V] :
    (pseudoLeviCivitaConnection 𝓘(ℝ, V) (punctured V)).SatisfiesEinstein 0 1
        (mpullbackBilin 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val (pointSource V)) ∧
      ¬ (trivialTangent ℝ V).SatisfiesEinstein 0 1 (pointSource V) := by
  refine ⟨fun x ↦ ?_, fun h ↦ ?_⟩
  · refine ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, V)
      ).einsteinTensor_add_smul_eq_iff_of_isometry isPseudoLeviCivitaConnection_trivialTangent
      (contMDiff_subtype_val x) rfl
      (.of_forall (Opens.isIsometricImmersion_subtypeVal (punctured V)).inner_mfderiv)).2 ?_
    have hx : (x : V) ≠ 0 := x.2
    simp only [pointSource, hx, ↓reduceIte]
    exact isEinsteinVacuum_trivialTangent (x : V)
  · obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, V) (0 : V), v ≠ 0 := exists_ne (0 : V)
    refine hv (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
    have h0 := congr($(h 0) v w)
    have h1 := congr($(isEinsteinVacuum_trivialTangent (V := V) 0) v w)
    simp only [pointSource, ↓reduceIte] at h0
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.zero_apply, zero_apply] at h0 h1
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply] at h0
    linarith

end Punctured

/-! ### Equal dimension is forced in the equivalence -/

section Discrete

/-- `ℝ` with the discrete topology, a `0`-dimensional analytic manifold. -/
@[expose] def DiscreteReal : Type := ℝ

instance : TopologicalSpace DiscreteReal := ⊥

instance : DiscreteTopology DiscreteReal := ⟨rfl⟩

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

instance : ChartedSpace E₀ DiscreteReal := ChartedSpace.ofDiscreteTopology

instance : IsManifold 𝓘(ℝ, E₀) ω DiscreteReal := IsManifold.of_discreteTopology _

instance (x : DiscreteReal) : PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E₀) x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ E₀)

instance : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, E₀) ω E₀
    (TangentSpace 𝓘(ℝ, E₀) : DiscreteReal → Type _) :=
  ⟨⟨fun _ ↦ PseudoInnerProductSpace.pseudoInnerSL, contMDiff_of_discreteTopology, fun _ _ _ ↦ rfl⟩⟩

/-- The identity of `ℝ`, from the discrete topology to the usual one. -/
@[expose] def discreteRealId : DiscreteReal → ℝ := fun x ↦ (x : ℝ)

attribute [local instance] tangentPseudoInnerProductSpace

/-- Every form on a tangent space of `DiscreteReal` vanishes. -/
theorem form_eq_of_discreteReal (x : DiscreteReal)
    (A B : TangentSpace 𝓘(ℝ, E₀) x →L[ℝ] TangentSpace 𝓘(ℝ, E₀) x →L[ℝ] ℝ) : A = B := by
  ext u v
  have hu : u = (0 : TangentSpace 𝓘(ℝ, E₀) x) := Subsingleton.elim (α := E₀) _ _
  rw [hu, map_zero, map_zero]

/-- **Equal dimension is forced in the equivalence**
`PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff`: the identity onto `ℝ` from the
`0`-dimensional `DiscreteReal` is analytic, surjective and isometric, the pulled-back equation
`G + g = 0` holds on `DiscreteReal`, where every form vanishes, and `G + g = 0` fails on `ℝ`. -/
theorem satisfiesEinstein_discreteReal_and_not :
    ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) ω discreteRealId ∧
      (∀ (x : DiscreteReal) (u w : TangentSpace 𝓘(ℝ, E₀) x),
        pseudoInner ℝ (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) discreteRealId x u)
          (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) discreteRealId x w) = pseudoInner ℝ u w) ∧
      Function.Surjective discreteRealId ∧ Module.finrank ℝ E₀ ≠ Module.finrank ℝ ℝ ∧
      PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, E₀) DiscreteReal 1 1
        (mpullbackBilin 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) discreteRealId 0) ∧
      ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, ℝ) ℝ 1 1 0 := by
  refine ⟨contMDiff_of_discreteTopology, fun x u w ↦ ?_, fun y ↦ ⟨y, rfl⟩, by simp,
    fun x ↦ form_eq_of_discreteReal x _ _, not_satisfiesEinstein_vectorSpace ℝ one_ne_zero⟩
  have hu : u = (0 : TangentSpace 𝓘(ℝ, E₀) x) := Subsingleton.elim (α := E₀) _ _
  have hw : w = (0 : TangentSpace 𝓘(ℝ, E₀) x) := Subsingleton.elim (α := E₀) _ _
  rw [hu, hw, map_zero, pseudoInner_zero_left,
    pseudoInner_zero_left]

/-- **`PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff` without equal dimension is
false.** -/
theorem not_forall_satisfiesEinstein_mpullbackBilin_iff :
    ¬ ∀ f : DiscreteReal → ℝ, ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) 3 f →
      (∀ (x : DiscreteReal) (u w : TangentSpace 𝓘(ℝ, E₀) x),
        pseudoInner ℝ (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) f x u) (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) f x w) =
          pseudoInner ℝ u w) → Function.Surjective f →
      (PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, E₀) DiscreteReal 1 1
          (mpullbackBilin 𝓘(ℝ, E₀) 𝓘(ℝ, ℝ) f 0) ↔
        PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, ℝ) ℝ 1 1 0) := fun h ↦
  let ⟨hf, hiso, hs, _, hL, hR⟩ := satisfiesEinstein_discreteReal_and_not
  hR ((h discreteRealId (hf.of_le le_top) hiso hs).1 hL)

end Discrete

end CovarianceTest
