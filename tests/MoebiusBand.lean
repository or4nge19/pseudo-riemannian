/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.Instances.MoebiusBand

/-!
# The Möbius band: the deck family must act transitively

With no deck transformation, every orientation of the plane is invariant, yet the Möbius band has
none: transitivity of the family on the fibres is forced in the criterion for a quotient.
-/

open Set Filter Bundle Module
open scoped Manifold Topology ContDiff

namespace MoebiusBandTest

/-! ### The deck family must act transitively -/

/-- **Transitivity is forced** in `VectorBundleOrientation.nonempty_iff_exists_comap_eq_of_deck`:
with the empty family, every orientation of the plane is invariant, yet the Möbius band has
none. -/
theorem transitive_forced :
    ¬ Nonempty (VectorBundleOrientation (EuclideanSpace ℝ (Fin 2))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : MoebiusBand → Type _) (Fin 2)) ∧
      ∃ o : VectorBundleOrientation (EuclideanSpace ℝ (Fin 2))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _) (Fin 2),
        ∀ φ ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2) ≃ₘ^ω⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))),
          o.comap (by simp) φ.isLocalDiffeomorph (by simp) = o :=
  ⟨not_nonempty_iff.2 (MoebiusBand.isEmpty_orientation (by simp)),
    ⟨VectorBundleOrientation.ofModelSpace _
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation, fun _ h ↦ h.elim⟩⟩

end MoebiusBandTest
