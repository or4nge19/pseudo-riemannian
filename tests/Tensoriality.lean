/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Tensoriality checks on germs with different regularities

The test operation discards sections outside its prescribed regularity. The constructor must
recover the same trilinear fibre map for degree zero, mixed finite degrees, smooth and analytic
germs, without asking for laws on all differentiable sections.
-/

open Bundle TensorialAt
open scoped Manifold ContDiff

public section

namespace TensorialityTest

noncomputable section
open Classical

@[expose] def germValue (n : ℕ∞ω) (σ : Π x : ℝ, Trivial ℝ ℝ x) : ℝ :=
  if ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) n (T% σ) 0 then σ 0 else 0

lemma germValue_eq {n : ℕ∞ω} {σ : Π x : ℝ, Trivial ℝ ℝ x}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) n (T% σ) 0) :
    germValue n σ = σ 0 := by simp [germValue, hσ]

@[expose] def tensor (n m k : ℕ∞ω) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  mkHom₃OfContMDiff (I := 𝓘(ℝ, ℝ)) (F := ℝ) (F' := ℝ) (F'' := ℝ)
    (n := n) (m := m) (k := k) (x := 0)
    (fun σ τ υ ↦ germValue n σ * germValue m τ * germValue k υ)
    (fun τ υ hτ hυ f σ hf hσ ↦ by
      rw [germValue_eq (hf.smul_section hσ), germValue_eq hσ]
      simp only [Pi.smul_apply', smul_eq_mul]
      ring)
    (fun τ υ hτ hυ σ σ' hσ hσ' ↦ by
      rw [germValue_eq (hσ.add_section hσ'), germValue_eq hσ, germValue_eq hσ']
      simp only [Pi.add_apply]
      ring)
    (fun σ υ hσ hυ f τ hf hτ ↦ by
      rw [germValue_eq (hf.smul_section hτ), germValue_eq hτ]
      simp only [Pi.smul_apply', smul_eq_mul]
      ring)
    (fun σ υ hσ hυ τ τ' hτ hτ' ↦ by
      rw [germValue_eq (hτ.add_section hτ'), germValue_eq hτ, germValue_eq hτ']
      simp only [Pi.add_apply]
      ring)
    (fun σ τ hσ hτ f υ hf hυ ↦ by
      rw [germValue_eq (hf.smul_section hυ), germValue_eq hυ]
      simp only [Pi.smul_apply', smul_eq_mul]
      ring)
    (fun σ τ hσ hτ υ υ' hυ hυ' ↦ by
      rw [germValue_eq (hυ.add_section hυ'), germValue_eq hυ, germValue_eq hυ']
      simp only [Pi.add_apply]
      ring)

lemma tensor_apply (n m k : ℕ∞ω) (v w z : ℝ) : tensor n m k v w z = v * w * z := by
  rw [tensor, mkHom₃OfContMDiff_apply_eq_extend]
  rw [germValue_eq (FiberBundle.contMDiffAt_extend ..),
    germValue_eq (FiberBundle.contMDiffAt_extend ..),
    germValue_eq (FiberBundle.contMDiffAt_extend ..)]
  simp

example : tensor 0 0 0 2 3 4 = 24 := by rw [tensor_apply]; norm_num
example : tensor 1 1 2 2 3 4 = 24 := by rw [tensor_apply]; norm_num
example : tensor ∞ ∞ ∞ 2 3 4 = 24 := by rw [tensor_apply]; norm_num
example : tensor ω ω ω 2 3 4 = 24 := by rw [tensor_apply]; norm_num

end
end TensorialityTest
