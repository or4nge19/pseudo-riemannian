/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Distribution.SchwartzSpace.Codifferential

/-!
# Acceptance test: frame codifferentials are instances of the frame-free one

A frame codifferential of Schwartz forms, `δ_{e,s} u = -∑ᵢ sᵢ ι_{eᵢ} ∂_{eᵢ} u` for a frame `e` and
weights `s` (the shape of `SchwartzMap.formCodifferential` in the lgt repository, restated here as
a fixture), is the frame-free `SchwartzMap.codifferentialCLM` for every pseudo-orthonormal basis
with `s = ε`, `εᵢ = ⟪eᵢ, eᵢ⟫`, in one line (`frameCodifferential_eq_codifferentialCLM`). Its
Minkowski instance, the standard frame of `ℝ^{1,d}` with weights `diag(1, -1, …, -1)`, is one line
more (`frameCodifferential_minkowski`).
-/

@[expose] public section

open SchwartzMap LineDeriv Module PseudoInnerProductSpace

noncomputable section

namespace CodifferentialBridgeTest

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {k : ℕ}
  {ι : Type*} [Fintype ι]

variable (𝕜 F k) in
/-- Fixture: insertion `ω ↦ ι_v ω` into the first slot, continuous and `𝕜`-linear. -/
def insertCLM (v : E) : (E [⋀^Fin (k + 1)]→L[ℝ] F) →L[𝕜] E [⋀^Fin k]→L[ℝ] F where
  toFun ω := ω.curryLeft v
  map_add' ω ω' := by ext; simp
  map_smul' c ω := by ext; simp
  cont := ((ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] F) v).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F)
      (n := k)).toContinuousLinearMap).continuous

@[simp]
theorem insertCLM_apply (v : E) (ω : E [⋀^Fin (k + 1)]→L[ℝ] F) :
    insertCLM 𝕜 F k v ω = ω.curryLeft v :=
  rfl

variable (𝕜 F k) in
/-- Fixture: the frame codifferential `-∑ᵢ sᵢ ι_{eᵢ} ∂_{eᵢ}` of Schwartz forms. -/
def frameCodifferential (e : ι → E) (s : ι → ℝ) :
    𝓢(E, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[𝕜] 𝓢(E, E [⋀^Fin k]→L[ℝ] F) :=
  -∑ i, (s i : 𝕜) • (postcompCLM (insertCLM 𝕜 F k (e i))).comp
    (lineDerivOpCLM 𝕜 𝓢(E, E [⋀^Fin (k + 1)]→L[ℝ] F) (e i))

theorem frameCodifferential_apply_eq_fderiv (e : ι → E) (s : ι → ℝ)
    (u : 𝓢(E, E [⋀^Fin (k + 1)]→L[ℝ] F)) (x : E) :
    frameCodifferential 𝕜 F k e s u x =
      -∑ i, (s i : 𝕜) • (fderiv ℝ u x (e i)).curryLeft (e i) := by
  simp [frameCodifferential, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]

variable [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsScalarTower ℝ 𝕜 F]

/-- **The one-line bridge**: for every pseudo-orthonormal basis, the frame codifferential with
weights `εᵢ = ⟪bᵢ, bᵢ⟫` is the frame-free codifferential. -/
theorem frameCodifferential_eq_codifferentialCLM {b : Basis ι ℝ E} (hb : metricForm.IsOrthoᵢ b)
    (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) :
    frameCodifferential 𝕜 F k b (fun i ↦ pseudoInner ℝ (b i) (b i)) = codifferentialCLM 𝕜 := by
  ext u x : 2
  rw [frameCodifferential_apply_eq_fderiv,
    codifferentialCLM_apply_eq_sum_of_isOrthoᵢ_of_abs_eq_one hb hn]

section Minkowski

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal

omit [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The Minkowski instance**: on `ℝ^{1,d}`, the frame codifferential of the standard frame with
weights `diag(1, -1, …, -1)` is the frame-free codifferential. -/
theorem frameCodifferential_minkowski {d : ℕ} :
    frameCodifferential 𝕜 F k (fun μ : Fin 1 ⊕ Fin d ↦ (Pi.single μ 1 : Fin 1 ⊕ Fin d → ℝ))
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) = codifferentialCLM 𝕜 := by
  have he : (fun μ ↦ (Pi.single μ 1 : Fin 1 ⊕ Fin d → ℝ)) = ⇑(Pi.basisFun ℝ (Fin 1 ⊕ Fin d)) :=
    funext fun μ ↦ by simp
  have hs : (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) : Fin 1 ⊕ Fin d → ℝ) = fun i ↦
      pseudoInner ℝ (Pi.basisFun ℝ (Fin 1 ⊕ Fin d) i) (Pi.basisFun ℝ (Fin 1 ⊕ Fin d) i) :=
    funext fun i ↦ (pseudoInner_basisFun_ofIndefiniteDiagonal _ _ i).symm
  rw [he, hs]
  exact frameCodifferential_eq_codifferentialCLM (isOrthoᵢ_basisFun_ofIndefiniteDiagonal _ _)
    (abs_pseudoInner_basisFun_ofIndefiniteDiagonal _ _)

end Minkowski

end CodifferentialBridgeTest
