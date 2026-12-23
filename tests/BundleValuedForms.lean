/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.ExtDeriv
import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Valued

/-!
# Forms with values in vector bundles

Scalar forms are forms with values in the trivial bundle by definition; the evaluation of the dual
is the identity section of its hom bundle, read as a pairing; sections of hom bundles act on valued
forms by `clmApply`, morphisms of the values by post-composition. The three smoothness hypotheses
of `ContMDiffAt.wedge_bundle` are each needed: on the line, with the step function as the one
non-smooth datum, the other two hold and the product is not even continuous.
-/

open Bundle Filter Topology
open scoped Manifold ContDiff

namespace BundleValuedFormsTest

section Identifications

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω} {a c k p q : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] {𝒱 : M → Type*}
  [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module 𝕜 (𝒱 x)]
  [∀ x, TopologicalSpace (𝒱 x)] [∀ x, IsTopologicalAddGroup (𝒱 x)]
  [∀ x, ContinuousSMul 𝕜 (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle 𝕜 V 𝒱]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {𝒲 : M → Type*}
  [TopologicalSpace (TotalSpace W 𝒲)] [∀ x, AddCommGroup (𝒲 x)] [∀ x, Module 𝕜 (𝒲 x)]
  [∀ x, TopologicalSpace (𝒲 x)] [∀ x, IsTopologicalAddGroup (𝒲 x)]
  [∀ x, ContinuousSMul 𝕜 (𝒲 x)] [FiberBundle W 𝒲] [VectorBundle 𝕜 W 𝒲]

/-- Scalar forms are forms with values in the trivial bundle, by definition. -/
example (σ : DifferentialForm (M := M) I F k n) : DifferentialForm.Valued I F (Trivial M F) k n :=
  σ

/-- The evaluation `𝒱* ×_M 𝒱 → 𝕜` is the identity section of the hom bundle of the dual. -/
noncomputable example :
    Pairing I (V →L[𝕜] 𝕜) V 𝕜 (fun x => 𝒱 x →L[𝕜] Trivial M 𝕜 x) 𝒱 (Trivial M 𝕜) n :=
  ContMDiffSection.clmId

example (x : M) (ξ : 𝒱 x →L[𝕜] Trivial M 𝕜 x) (v : 𝒱 x) :
    (ContMDiffSection.clmId :
      Pairing I (V →L[𝕜] 𝕜) V 𝕜 (fun x => 𝒱 x →L[𝕜] Trivial M 𝕜 x) 𝒱 (Trivial M 𝕜) n) x ξ v =
      ξ v :=
  rfl

/-- A section of `Hom(Alt^p(TM; 𝒱), Alt^q(TM; 𝒲))` acts on valued forms by `clmApply`. -/
noncomputable example (κ : Cₛ^n⟮I; (E [⋀^Fin p]→L[𝕜] V) →L[𝕜] (E [⋀^Fin q]→L[𝕜] W), fun x : M =>
      (TangentSpace I x [⋀^Fin p]→L[𝕜] 𝒱 x) →L[𝕜] (TangentSpace I x [⋀^Fin q]→L[𝕜] 𝒲 x)⟯)
    (α : DifferentialForm.Valued I V 𝒱 p n) : DifferentialForm.Valued I W 𝒲 q n :=
  κ.clmApply α

example (α : DifferentialForm.Valued I V 𝒱 p n) :
    ContMDiffSection.clmApply ContMDiffSection.clmId α = α := by
  simp

/-- A morphism of the values acts on valued forms by post-composition. -/
example (φ : Cₛ^n⟮I; V →L[𝕜] W, fun x : M => 𝒱 x →L[𝕜] 𝒲 x⟯)
    (α : DifferentialForm.Valued I V 𝒱 k n) (x : M) (v : Fin k → TangentSpace I x) :
    (ContMDiffSection.compContinuousAlternatingMapCLM E (TangentSpace I) (Fin k) φ).clmApply α x v =
      φ x (α x v) :=
  rfl

/-- The flip of a constant pairing is the constant pairing of the flip. -/
example (B : V →L[𝕜] W →L[𝕜] F) :
    (Pairing.const (I := I) (M := M) (n := n) B).flip = Pairing.const B.flip :=
  Pairing.flip_const B

/-- The product of scalar forms through a constant pairing is the normed product at each point. -/
example (B : F →L[𝕜] F →L[𝕜] F) (σ : DifferentialForm (M := M) I F a n)
    (τ : DifferentialForm (M := M) I F c n) (x : M) :
    DifferentialForm.Valued.wedge (Pairing.const B) σ τ x =
      ContinuousAlternatingMap.wedgeCLM E a c B (σ x) (τ x) :=
  DifferentialForm.Valued.wedge_const_apply B σ τ x

/-- `wedge` and `wedgeCLM` have one simp normal form: a goal mixing them closes by `simp`. -/
example (B : F →L[𝕜] F →L[𝕜] F) (α α' : E [⋀^Fin a]→L[𝕜] F) (β : E [⋀^Fin c]→L[𝕜] F) :
    ContinuousAlternatingMap.wedgeCLM E a c B (α + α') β =
      ContinuousAlternatingMap.wedge B.toLinearMap₁₂
        (B.isBoundedBilinearMap.continuous.congr fun _ => rfl) α β +
        ContinuousAlternatingMap.wedgeCLM E a c B α' β := by
  simp

end Identifications

section Depth

/-- Why `ContMDiffWithinAt.wedgeCLM_apply` names the norm of the two-level operator space of
alternating maps: at the default `maxSynthPendingDepth` instance search does not find it, while it
finds the one-level space. -/
example {𝕜 E V W U : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] {a c : ℕ} :
    Nonempty (NormedAddCommGroup (E [⋀^Fin c]→L[𝕜] W →L[𝕜] E [⋀^Fin (a + c)]→L[𝕜] U)) := by
  fail_if_success
    have : NormedAddCommGroup
      (E [⋀^Fin a]→L[𝕜] V →L[𝕜] E [⋀^Fin c]→L[𝕜] W →L[𝕜] E [⋀^Fin (a + c)]→L[𝕜] U) :=
      inferInstance
  exact ⟨inferInstance⟩

end Depth

section Falsifiers

open ContinuousAlternatingMap

/-- The step `1_{x > 0}` on the line. -/
noncomputable def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem not_continuousAt_step : ¬ ContinuousAt step 0 := by
  intro h
  have h1 : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      simp [step, hx])
  have h0 : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 (step 0)) := h.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique h1 h0
  simp [step] at this

/-- The `0`-form on the line with value `f m` at `m`. -/
noncomputable def zeroForm (f : ℝ → ℝ) (m : ℝ) :
    TangentSpace 𝓘(ℝ) m [⋀^Fin 0]→L[ℝ] Trivial ℝ ℝ m :=
  constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ) m) (Fin 0) (f m)

/-- The product of the line scaled by `g m`, as a pairing of the trivial line bundle at `m`. -/
noncomputable def pairAt (g : ℝ → ℝ) (m : ℝ) :
    Trivial ℝ ℝ m →L[ℝ] Trivial ℝ ℝ m →L[ℝ] Trivial ℝ ℝ m :=
  g m • ContinuousLinearMap.mul ℝ ℝ

theorem wedge_zeroForm_apply (g f h : ℝ → ℝ) (m : ℝ) :
    wedge (pairAt g m).toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ ℝ ℝ ℝ (pairAt g m))
      (zeroForm f m) (zeroForm h m) ![] = g m * (f m * h m) := by
  rw [wedge_apply, domCoprod_apply_of_isEmpty_left]
  simp [pairAt, zeroForm]

theorem contMDiffAt_pairAt_one (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (E := fun x : ℝ => Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x)
      m (pairAt 1 m)) 0 := by
  simp only [pairAt, Pi.one_apply, one_smul]
  exact (Pairing.const (I := 𝓘(ℝ)) (n := n) (ContinuousLinearMap.mul ℝ ℝ)).contMDiff 0

theorem contMDiffAt_zeroForm_one (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin 0]→L[ℝ] ℝ) (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin 0]→L[ℝ] Trivial ℝ ℝ x)
      m (zeroForm 1 m)) 0 :=
  contMDiffWithinAt_univ.1 (DifferentialForm.contMDiffWithinAt_section_modelSpace_iff.2
    ((contMDiffWithinAt_const (c := constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ))).congr
      (fun _ _ => rfl) rfl))

/-- A field of `0 + 0`-forms on the line whose value is the step is not `C^n` at `0`. -/
theorem not_contMDiffAt_of_step (n : ℕ∞ω)
    (σ : Π m : ℝ, TangentSpace 𝓘(ℝ) m [⋀^Fin (0 + 0)]→L[ℝ] Trivial ℝ ℝ m)
    (hσ : ∀ m, σ m ![] = step m) :
    ¬ ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)
      (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin (0 + 0)]→L[ℝ] Trivial ℝ ℝ x) m (σ m)) 0 := by
  intro h
  have h1 := (DifferentialForm.contMDiffWithinAt_section_modelSpace_iff (P := Set.univ)).1
    (contMDiffWithinAt_univ.2 h)
  have hev : Continuous fun φ : ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ => φ ![] := continuous_eval_const _
  have h2 := hev.continuousAt.comp (x := (0 : ℝ))
    ((continuousWithinAt_univ _ _).1 h1.continuousWithinAt)
  exact not_continuousAt_step (h2.congr (Eventually.of_forall hσ))

/-- **The left factor must be `C^n`** in `ContMDiffAt.wedge_bundle`: the pairing and the right
factor are `C^n`, the left factor is the step `0`-form, and the product is not `C^n`. -/
theorem wedge_bundle_left_needed (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (E := fun x : ℝ => Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x)
      m (pairAt 1 m)) 0 ∧
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin 0]→L[ℝ] ℝ) (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin 0]→L[ℝ] Trivial ℝ ℝ x)
      m (zeroForm 1 m)) 0 ∧
    ¬ ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)
      (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin (0 + 0)]→L[ℝ] Trivial ℝ ℝ x) m
      (wedge (pairAt 1 m).toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ ℝ ℝ ℝ (pairAt 1 m))
        (zeroForm step m) (zeroForm 1 m))) 0 :=
  ⟨contMDiffAt_pairAt_one n, contMDiffAt_zeroForm_one n,
    not_contMDiffAt_of_step n _ fun m => by simp [wedge_zeroForm_apply]⟩

/-- **The right factor must be `C^n`** in `ContMDiffAt.wedge_bundle`. -/
theorem wedge_bundle_right_needed (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (E := fun x : ℝ => Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x)
      m (pairAt 1 m)) 0 ∧
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin 0]→L[ℝ] ℝ) (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin 0]→L[ℝ] Trivial ℝ ℝ x)
      m (zeroForm 1 m)) 0 ∧
    ¬ ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)
      (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin (0 + 0)]→L[ℝ] Trivial ℝ ℝ x) m
      (wedge (pairAt 1 m).toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ ℝ ℝ ℝ (pairAt 1 m))
        (zeroForm 1 m) (zeroForm step m))) 0 :=
  ⟨contMDiffAt_pairAt_one n, contMDiffAt_zeroForm_one n,
    not_contMDiffAt_of_step n _ fun m => by simp [wedge_zeroForm_apply]⟩

/-- **The pairing must be `C^n`** in `ContMDiffAt.wedge_bundle`: both factors are the constant
`0`-form `1`, the pairing is the product scaled by the step, and the product is not `C^n`. -/
theorem wedge_bundle_pairing_needed (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin 0]→L[ℝ] ℝ) (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin 0]→L[ℝ] Trivial ℝ ℝ x)
      m (zeroForm 1 m)) 0 ∧
    ¬ ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)) n (fun m => TotalSpace.mk'
      (ℝ [⋀^Fin (0 + 0)]→L[ℝ] ℝ)
      (E := fun x : ℝ => TangentSpace 𝓘(ℝ) x [⋀^Fin (0 + 0)]→L[ℝ] Trivial ℝ ℝ x) m
      (wedge (pairAt step m).toLinearMap₁₂
        (VectorBundle.continuous_toLinearMap₁₂ ℝ ℝ ℝ (pairAt step m)) (zeroForm 1 m)
        (zeroForm 1 m))) 0 :=
  ⟨contMDiffAt_zeroForm_one n,
    not_contMDiffAt_of_step n _ fun m => by simp [wedge_zeroForm_apply]⟩

/-- **The intertwining hypothesis is needed** in
`ContinuousAlternatingMap.domCoprod_compContinuousAlternatingMap`: with the identity on both
factors, the product of the line as both pairings and `0` on the values, the two sides differ on
the constant `0`-forms `1`. -/
theorem domCoprod_compContinuousAlternatingMap_needs_intertwining :
    domCoprod (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂
        ((ContinuousLinearMap.mul ℝ ℝ).isBoundedBilinearMap.continuous.congr fun _ => rfl)
        ((ContinuousLinearMap.id ℝ ℝ).compContinuousAlternatingMap
          (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).compContinuousAlternatingMap
          (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ))) ≠
      (0 : ℝ →L[ℝ] ℝ).compContinuousAlternatingMap
        (domCoprod (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂
          ((ContinuousLinearMap.mul ℝ ℝ).isBoundedBilinearMap.continuous.congr fun _ => rfl)
          (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ)) (constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ))) := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) fun _ => (0 : ℝ)
  rw [domCoprod_apply_of_isEmpty_left] at h0
  simp at h0

end Falsifiers

end BundleValuedFormsTest
