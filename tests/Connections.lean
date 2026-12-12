/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HomSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Trivial, Hom and cotangent connections

Ordinary scalar differentiation is nonzero, and native connection regularity is inferred at
finite, smooth, and analytic orders without completeness or dimension assumptions.
The cotangent connection is constructed from a finite-regularity pseudo-metric. Two unequal
line connections test the source, target and ordinary derivative terms in the Hom formula.
-/

open Bundle NormedSpace
open scoped Manifold ContDiff

public section

example (x v : ℝ) :
    CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ (fun y ↦ y * y) x
      ((fromTangentSpace x).symm v) = 2 * x * v := by
  change mvfderiv 𝓘(ℝ) ((id : ℝ → ℝ) * id) x ((fromTangentSpace x).symm v) = _
  rw [mvfderiv_mul mdifferentiableAt_id mdifferentiableAt_id]
  simp [mvfderiv, mfderiv_id, fromTangentSpace, tangentSpaceCastModel]
  ring

section Regularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

example : CovariantDerivative.ContMDiffCovariantDerivative
    (CovariantDerivative.trivial I M F) 0 := inferInstance

example : CovariantDerivative.ContMDiffCovariantDerivative
    (CovariantDerivative.trivial I M F) ∞ := inferInstance

example : CovariantDerivative.ContMDiffCovariantDerivative
    (CovariantDerivative.trivial I M F) ω := inferInstance

end Regularity

section ArbitraryBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

-- The Hom construction does not require finite-dimensional or complete base and target spaces.
noncomputable example : CovariantDerivative 𝓘(ℝ, E) (ℝ →L[ℝ] G)
    (fun x : E ↦ Bundle.Trivial E ℝ x →L[ℝ] Bundle.Trivial E G x) :=
  (CovariantDerivative.trivial 𝓘(ℝ, E) E ℝ).homBundle
    (CovariantDerivative.trivial 𝓘(ℝ, E) E G)

end ArbitraryBase

section Cotangent

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

local instance : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num
    infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

-- A C² pseudo-metric on a C³ manifold supplies a C¹ connection on the actual cotangent bundle.
example : ContMDiffCovariantDerivative
    ((pseudoLeviCivitaConnection I M).homBundle (trivial I M ℝ)) 1 := by
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  exact contMDiffCovariantDerivative_homBundle _ _ (by norm_num)

end Cotangent

open CovariantDerivative ContinuousLinearMap Set
open scoped Topology

noncomputable section

namespace HomConnectionRegression

local notation "I" => 𝓘(ℝ)
local notation "L" => Bundle.Trivial ℝ ℝ

/-- A constant connection form on the trivial real line bundle. -/
@[expose] def connection (a : ℝ) : CovariantDerivative I ℝ L :=
  (CovariantDerivative.trivial I ℝ ℝ).addOneForm fun x ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight
      (a • (fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap)

theorem connection_apply (a : ℝ) (σ : ℝ → ℝ) (x u : ℝ) :
    connection a σ x ((fromTangentSpace x).symm u) =
      fderiv ℝ σ x u + a * σ x * u := by
  change mvfderiv I σ x ((fromTangentSpace x).symm u) +
    σ x • (a • fromTangentSpace x ((fromTangentSpace x).symm u)) = _
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ σ x u + σ x * (a * u) = _
  ring

theorem cdiff_hom_iff (σ : ℝ → ℝ →L[ℝ] ℝ) (x : ℝ) (n : ℕ∞ω) :
    ContMDiffAt I ((I).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) n
      (fun y ↦ (⟨y, σ y ∘L (fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap⟩ :
        TotalSpace (ℝ →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] L z))) x ↔
      ContDiffAt ℝ n σ x := by
  rw [contMDiffAt_section_iff (IB := I) (F := ℝ →L[ℝ] ℝ)
    (E := fun z ↦ TangentSpace I z →L[ℝ] L z)]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space]
  change ContMDiffAt I 𝓘(ℝ, ℝ →L[ℝ] ℝ) n
    (fun y ↦ (Bundle.Trivial.trivialization ℝ ℝ).continuousLinearMapAt ℝ y ∘L σ y) x ↔ _
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, contMDiffAt_iff_contDiffAt]

instance regularity (a : ℝ) (n : ℕ∞ω) : ContMDiffCovariantDerivative (connection a) n where
  contMDiff := ⟨by
    intro σ hσ x _
    apply ContMDiffAt.contMDiffWithinAt
    have hs : ContDiff ℝ (n + 1) σ := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      apply contMDiffAt_iff_contDiffAt.mp
      exact (contMDiffAt_section_iff y).1
        ((hσ y (mem_univ y)).contMDiffAt Filter.univ_mem)
    have hc : ContDiff ℝ n (fun y ↦ fderiv ℝ σ y +
        σ y • (a • ContinuousLinearMap.id ℝ ℝ)) :=
      (hs.fderiv_right le_rfl).add ((hs.of_le le_self_add).smul contDiff_const)
    convert (cdiff_hom_iff _ x n).mpr hc.contDiffAt using 1
    funext y
    congr 1
    apply ContinuousLinearMap.ext
    intro u
    change mvfderiv I σ y u + σ y * (a * fromTangentSpace y u) =
      fderiv ℝ σ y (fromTangentSpace y u) + σ y * (a * fromTangentSpace y u)
    rw [mvfderiv_eq_fderiv]
    rfl⟩

/-- Scalar multiplication by the base coordinate, as a genuine Hom section. -/
@[expose] def coordinate : (x : ℝ) → L x →L[ℝ] L x :=
  fun x ↦ x • ContinuousLinearMap.id ℝ ℝ

theorem coordinate_mdiff (x : ℝ) :
    MDifferentiableAt I ((I).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun z ↦ L z →L[ℝ] L z)
        y (coordinate y)) x :=
  mdifferentiableAt_id.smul_section (Bundle.mdifferentiableAt_id_section I ℝ L x)

theorem induced_coordinate (a b x u v : ℝ) :
    ((connection a).homBundle (connection b)) coordinate x
        ((fromTangentSpace x).symm u) v = (1 + (b - a) * x) * u * v := by
  have hv : MDifferentiableAt I ((I).prod 𝓘(ℝ, ℝ))
      (fun y ↦ TotalSpace.mk' ℝ (E := L) y v) x :=
    (mdifferentiableAt_section (E := L) I (fun _ ↦ v)).2 mdifferentiableAt_const
  rw [(connection a).homBundle_apply (connection b) (coordinate_mdiff x) hv]
  simp only [coordinate, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  rw [connection_apply, connection_apply]
  simp [fderiv_mul_const]
  ring

example : ((connection 2).homBundle (connection 5)) coordinate 1
    ((fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1) 1 = 4 := by
  rw [induced_coordinate]
  norm_num

example (a b : ℝ) (n : ℕ∞) :
    ContMDiffCovariantDerivative ((connection a).homBundle (connection b)) n :=
  (connection a).contMDiffCovariantDerivative_homBundle (connection b) (by simp)

end HomConnectionRegression
