/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.ExponentialLocal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.JT.DeSitter
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint logarithms and analytic inverses

On the intrinsic de Sitter surface, the logarithm varies smoothly with both endpoints and
selects the unique initial vector in an open part of the actual geodesic existence domain.
The inverse function theorem also gives a complex analytic local inverse of the exponential.
-/

open Set CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff

public noncomputable section

namespace ExponentialLocalTest

open PseudoRiemannian.JT in
/-- The intrinsic connection constructs a jointly smooth local logarithm, with uniqueness
among the nearby initial vectors. No two-point chart is supplied as input. -/
example (p : dS₂) :
    ∃ U : Set dS₂, IsOpen U ∧ p ∈ U ∧
      ∃ V : Set (TangentBundle (𝓡 2) dS₂), IsOpen V ∧
        V ⊆ (pseudoLeviCivitaConnection (𝓡 2) dS₂).expDomain ∧
        ∃ L : dS₂ × dS₂ → TangentBundle (𝓡 2) dS₂,
          ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 2).tangent 2 L (U ×ˢ U) ∧
          (∀ q ∈ U, L (q, q) = ⟨q, 0⟩) ∧
          ∀ q ∈ U, ∀ r ∈ U,
            L (q, r) ∈ V ∧ (L (q, r)).proj = q ∧
            (pseudoLeviCivitaConnection (𝓡 2) dS₂).exp (L (q, r)) = r ∧
            ∀ v ∈ V, v.proj = q →
              (pseudoLeviCivitaConnection (𝓡 2) dS₂).exp v = r → v = L (q, r) := by
  let cov := pseudoLeviCivitaConnection (𝓡 2) dS₂
  obtain ⟨U, hU, hpU, Φ, -, hVD, hUT, heq, hdiag⟩ :=
    cov.exists_partialDiffeomorph_proj_exp (n := 2) (by norm_num) (p := p)
      BoundarylessManifold.isInteriorPoint
  refine ⟨U, hU, hpU, Φ.source, Φ.open_source, hVD, Φ.symm,
    Φ.symm.contMDiffOn.mono hUT, hdiag, ?_⟩
  intro q hq r hr
  have ht : (q, r) ∈ Φ.target := hUT ⟨hq, hr⟩
  have hv := Φ.map_target ht
  have he := (heq hv).trans (Φ.right_inv ht)
  refine ⟨hv, congrArg Prod.fst he, congrArg Prod.snd he, ?_⟩
  intro v hv hqv hrv
  have hf : Φ v = (q, r) := (heq hv).symm.trans (Prod.ext hqv hrv)
  exact (Φ.left_inv hv).symm.trans (congrArg Φ.symm hf)

/-- The same theorem retains complex analytic regularity, not just finite differentiability. -/
example : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω Complex.exp 0 := by
  have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Complex.exp := Complex.contDiff_exp.contMDiff
  apply isLocalDiffeomorphAt_of_isInvertible_mfderiv' BoundarylessManifold.isInteriorPoint
    isOpen_univ (mem_univ 0) hf.contMDiffOn
  · refine ⟨ContinuousLinearEquiv.refl ℂ ℂ, ?_⟩
    rw [mfderiv_eq_fderiv, (Complex.hasDerivAt_exp 0).hasFDerivAt.fderiv]
    change (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp 0)
    apply ContinuousLinearMap.ext
    intro z
    change z = z * Complex.exp 0
    simp
  · simp

/-- On a generic Hausdorff manifold without boundary and a model with corners, at a symbolic
order `n`, the two-point exponential map is inverted near the diagonal with exactly the instances
of the statement: no `[I.Boundaryless]` and no `C³` instance beyond `C^{n+2}`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {n : ℕ∞}
    [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n] (hn : 1 ≤ n) (p : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
        (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, 0⟩ ∧
      ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
        ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n,
          (⟨p, 0⟩ : TangentBundle I M) ∈ Φ.source ∧ Φ.source ⊆ cov.expDomain ∧
          U ×ˢ U ⊆ Φ.target ∧
          EqOn (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) Φ Φ.source ∧
          ∀ q ∈ U, Φ.symm (q, q) = (⟨q, 0⟩ : TangentBundle I M) :=
  ⟨cov.isLocalDiffeomorphAt_proj_exp_zero hn BoundarylessManifold.isInteriorPoint,
    cov.exists_partialDiffeomorph_proj_exp hn BoundarylessManifold.isInteriorPoint⟩

end ExponentialLocalTest
