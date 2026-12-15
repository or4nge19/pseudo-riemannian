/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Bases.Discrete
import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HorizontalField
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Pullback
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Vertical
import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Defs
import PseudoRiemannian.ToMathlib.RingTheory.LaurentSeries
import all PseudoRiemannian.ToMathlib.Topology.VectorBundle.Constructions

/-!
# Compatibility of geometric and analytic constructions

These equalities check the concrete specializations used by real frames, pullback bundles,
vertical fields, connections and Laurent series. Each comparison includes the entire structure.
For Riesz chains we compare the step conditions on the recursive subspace. The last example
isolates the rate bound that guarantees a Riesz step.
-/

open Bundle
open scoped Manifold ContDiff

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Real frames indexed by `Fin n` use the sign of a representative of the ray. -/
example (o : Orientation ℝ E (Fin n)) (v : Fin n → E) :
    o.frameSign v = (SignType.sign (Module.Ray.someVector o v) : ℝ) :=
  rfl

end

namespace Bundle

variable {B B' : Type*} (E : B → Type*) (f : B' → B)

/-- Pullback of a group agrees with extending the pullback monoid field by field. -/
example [inst : ∀ x : B, AddCommGroup (E x)] (x : B') :
    Pullback.instAddCommGroup E f x =
      { toAddCommMonoid := instAddCommMonoidPullback E f x
        neg := (inst (f x)).neg
        sub := (inst (f x)).sub
        sub_eq_add_neg := (inst (f x)).sub_eq_add_neg
        zsmul := (inst (f x)).zsmul
        zsmul_zero' := (inst (f x)).zsmul_zero'
        zsmul_succ' := (inst (f x)).zsmul_succ'
        zsmul_neg' := (inst (f x)).zsmul_neg'
        neg_add_cancel := (inst (f x)).neg_add_cancel } :=
  rfl

end Bundle

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y : M', TopologicalSpace (V y)] [∀ y : M', Nonempty (V y)] [FiberBundle F V]

/-- The pullback section is the composite with the smoothness proof in local coordinates. -/
example {p : ℕ∞ω} (hnp : n ≤ p) (f : C^p⟮I, M; I', M'⟯) (s : Cₛ^n⟮I'; F, V⟯) :
    ContMDiffSection.pullback hnp f s =
      { toFun := fun x => s (f x)
        contMDiff_toFun := fun x₀ =>
          (contMDiffAt_section_pullback_iff ((f.contMDiff x₀).of_le hnp)).mpr
            ((s.contMDiff (f x₀)).comp x₀ ((f.contMDiff x₀).of_le hnp)) } :=
  rfl

end

namespace Bundle

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {n : ℕ∞ω} [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

/-- The entire linear map into vertical fields is determined by the vertical inclusion. -/
example :
    verticalSection F E IB n =
      { toFun := fun Φ => ⟨fun p => verticalAt p (Φ p), fun p =>
          (contMDiffAt_verticalAt_iff (IB := IB) (Φ := fun p => Φ p) p).2 (Φ.contMDiff p)⟩
        map_add' := fun Φ Ψ => ContMDiffSection.ext fun p =>
          map_add (verticalAt (𝕜 := 𝕜) (IB := IB) p) (Φ p) (Ψ p)
        map_smul' := fun c Φ => ContMDiffSection.ext fun p =>
          map_smul (verticalAt (𝕜 := 𝕜) (IB := IB) p) c (Φ p) } :=
  rfl

end Bundle

open scoped LaurentSeries PowerSeries WithZero NNReal
open Valuation.IsRankOneDiscrete

/-- The normed field uses the adic rank-one valuation at the chosen base. -/
example (K : Type*) [Field K] {e : ℝ≥0} (he : 1 < e) :
    LaurentSeries.nontriviallyNormedField K he =
      (letI : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).IsRankOneDiscrete :=
         inferInstanceAs ((PowerSeries.idealX K).valuation K⸨X⸩).IsRankOneDiscrete
       letI := rankOne (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) he
       Valued.toNontriviallyNormedField K⸨X⸩ ℤᵐ⁰) :=
  rfl

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

local notation "TMF" => Bundle.Trivial M F

/-- As connections, the preferred flat derivatives on a trivial bundle give the trivial one. -/
example :
    ({ toFun := fun σ x => (trivializationAt F TMF x).flatCovariantDerivative I σ x
       isCovariantDerivativeOnUniv :=
         { add := fun {_ _ x} hσ hσ' _ =>
             ((trivializationAt F TMF x).isCovariantDerivativeOn_flatCovariantDerivative).add
               hσ hσ' (mem_baseSet_trivializationAt F TMF x)
           leibniz := fun {_ _ x} hσ hg _ =>
             ((trivializationAt F TMF x).isCovariantDerivativeOn_flatCovariantDerivative).leibniz
               hσ hg (mem_baseSet_trivializationAt F TMF x) } } : CovariantDerivative I F TMF) =
      trivial I M F := by
  apply CovariantDerivative.ext
  funext σ x
  exact flatCovariantDerivative_trivializationAt_trivial σ x

end CovariantDerivative

namespace NormedAddCommGroup

/-- Drop only ultrametricity in `roundedNorm_add_le_max`. With base two the real
vectors 1 and 1 already violate the maximum estimate. -/
example : (1 : ℝ) < 2 ∧
    ¬ roundedNorm 2 ((1 : ℝ) + 1) ≤ max (roundedNorm 2 (1 : ℝ)) (roundedNorm 2 (1 : ℝ)) := by
  have h : (1 : ℝ) < 2 := by norm_num
  refine ⟨h, fun he ↦ ?_⟩
  have hu := (roundedNorm_le_zpow_iff (x := (1 : ℝ)) h 0).2 (by simp)
  have hl := norm_le_roundedNorm h ((1 : ℝ) + 1)
  rw [max_self] at he
  norm_num at hu hl he
  linarith

end NormedAddCommGroup

namespace RieszChain

open Construction

/-- Drop only the nonvanishing denominators in `Construction.prod_rate`. The middle
level vanishes and the product no longer equals the last level. -/
example : level (-1) 1 = 0 ∧ (∏ i ∈ Finset.range 2, rate (-1) i) ≠ level (-1) 2 := by
  norm_num [Finset.prod_range_succ, rate, level]

/-- On the recursive subspace, conditioning absorption of the current input on containment of
the earlier inputs gives exactly the unconditional step property. -/
example {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) (v : X) :
    IsStep 𝕜 xs (s n) n (subspace 𝕜 xs s n) v ↔
      v ∉ subspace 𝕜 xs s n ∧
        (∀ y ∈ subspace 𝕜 xs s n, s n * ‖v‖ ≤ ‖v - y‖) ∧
        ((∀ m < n, xs m ∈ subspace 𝕜 xs s n) →
          xs n ∈ subspace 𝕜 xs s n ⊔ Submodule.span 𝕜 {v}) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2 (input_mem_subspace 𝕜 xs s n)⟩⟩

/-- Dropping only the rate bound in `isStep_vector` fails already at the real zero subspace.
The chain still chooses a nonzero vector, whereas no vector satisfies the step property. -/
example :
    subspace ℝ (fun _ ↦ (0 : ℝ)) (fun _ ↦ 2) 0 ≠ ⊤ ∧
      vector ℝ (fun _ ↦ (0 : ℝ)) (fun _ ↦ 2) 0 ≠ 0 ∧
      ¬ ∃ v, IsStep ℝ (fun _ ↦ (0 : ℝ)) 2 0 (⊥ : Submodule ℝ ℝ) v := by
  have hn : subspace ℝ (fun _ ↦ (0 : ℝ)) (fun _ ↦ 2) 0 ≠ ⊤ := by
    rw [subspace]
    exact bot_ne_top
  refine ⟨hn, vector_ne_zero ℝ _ _ _ hn, ?_⟩
  rintro ⟨v, hv⟩
  have h := hv.2.1 0 (Submodule.zero_mem _)
  rw [sub_zero] at h
  have hne : v ≠ 0 := fun hv0 ↦ hv.1 (by simp [hv0])
  have hpos := norm_pos_iff.mpr hne
  linarith

end RieszChain
