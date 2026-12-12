/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.JT.Dilaton

/-! # Space forms, end to end

The local rigidity of space forms (`PseudoRiemannian/SpaceForm.lean`) and radius gate V6
(`JT/DeSitter.lean`) are checked on `dS₂` itself, which has `R = 2`: V6 applied to `dS₂` makes it
locally homogeneous, any two points having isometric neighbourhoods, through a `C³` partial
diffeomorphism `exp_p' ∘ L ∘ exp_p⁻¹`. All instance hypotheses of the general statements are
discharged by the library's instances on the pseudosphere and its Levi-Civita connection, and
Sylvester's classification supplies `L`. The local forms are checked too: the Hessian of a
function pulls back along such a `Ψ`
(`IsPseudoLeviCivitaConnection.hessian_comp_partialDiffeomorph`), and the vacuum dilatons near any
point are `η (Y, Ψ ·)` for a unique `Y` (Cui–Kolchmeyer (4.62) through V6,
`exists_isometric_partialDiffeomorph_dS2_isSolutionOn_zero_iff`).
-/

public noncomputable section

open CovariantDerivative PseudoRiemannian PseudoRiemannian.JT
open scoped Manifold Topology

namespace SpaceFormTest

/-- **`dS₂` is locally homogeneous**: any two points have neighbourhoods related by an isometric
partial diffeomorphism, from V6 with `M = dS₂` (`scalarCurvature_dS2`). -/
theorem dS2_locally_homogeneous (p p' : dS₂) :
    ∃ Ψ : PartialDiffeomorph (𝓡 2) (𝓡 2) dS₂ dS₂ (3 : ℕ∞), p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, ∀ u w : TangentSpace (𝓡 2) x,
        pseudoInner ℝ (mfderiv (𝓡 2) (𝓡 2) Ψ x u) (mfderiv (𝓡 2) (𝓡 2) Ψ x w) = pseudoInner ℝ u w :=
  exists_isometric_partialDiffeomorph_dS2 (finrank_euclideanSpace_fin)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) le_rfl scalarCurvature_dS2 p p'

/-- **The Hessian pulls back along the local isometries of `dS₂`**: for the isometric partial
diffeomorphisms of `dS2_locally_homogeneous` and any `C²` function `φ` near `Ψ x`. -/
theorem hessian_comp_dS2 {Ψ : PartialDiffeomorph (𝓡 2) (𝓡 2) dS₂ dS₂ (3 : ℕ∞)}
    (hΨ : ∀ x ∈ Ψ.source, ∀ u w : TangentSpace (𝓡 2) x,
      pseudoInner ℝ (mfderiv (𝓡 2) (𝓡 2) Ψ x u) (mfderiv (𝓡 2) (𝓡 2) Ψ x w) = pseudoInner ℝ u w)
    {x : dS₂} (hx : x ∈ Ψ.source) {φ : dS₂ → ℝ} (hφ : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ (Ψ x))
    (a b : TangentSpace (𝓡 2) x) :
    (pseudoLeviCivitaConnection (𝓡 2) dS₂).hessian (trivial (𝓡 2) dS₂ ℝ) (φ ∘ Ψ) x a b =
      (pseudoLeviCivitaConnection (𝓡 2) dS₂).hessian (trivial (𝓡 2) dS₂ ℝ) φ (Ψ x)
        (mfderiv (𝓡 2) (𝓡 2) Ψ x a) (mfderiv (𝓡 2) (𝓡 2) Ψ x b) :=
  (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _).hessian_comp_partialDiffeomorph
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) (by norm_num) rfl hΨ hx hφ a b

/-- **Vacuum dilatons near a point, through V6** (CK (4.62) for abstract surfaces), on `dS₂`
itself: around every `p`, the vacuum solutions on connected open subsets of the source of the
isometry `Ψ` are `η (Y, Ψ ·)` for a unique `Y`. -/
theorem dS2_vacuum_near (p p' : dS₂) :
    ∃ Ψ : PartialDiffeomorph (𝓡 2) (𝓡 2) dS₂ dS₂ (3 : ℕ∞), p ∈ Ψ.source ∧ Ψ p = p' ∧
      (∀ x ∈ Ψ.source, ∀ u w : TangentSpace (𝓡 2) x,
        pseudoInner ℝ (mfderiv (𝓡 2) (𝓡 2) Ψ x u) (mfderiv (𝓡 2) (𝓡 2) Ψ x w) = pseudoInner ℝ u w) ∧
      ∀ V ⊆ Ψ.source, IsOpen V → IsPreconnected V → V.Nonempty → ∀ (κ : ℝ) (φ : dS₂ → ℝ),
        (IsSolutionOn (pseudoLeviCivitaConnection (𝓡 2) dS₂) 1 κ 0 V φ ↔
          (∀ x ∈ V, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ x) ∧
            ∃! Y : Fin 3 → ℝ, ∀ x ∈ V, φ x = QuadraticMap.associated η Y (Ψ x)) :=
  exists_isometric_partialDiffeomorph_dS2_isSolutionOn_zero_iff finrank_euclideanSpace_fin
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) le_rfl
    (Filter.Eventually.of_forall scalarCurvature_dS2) p'

end SpaceFormTest
