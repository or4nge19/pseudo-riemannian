/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Bilinear

/-!
# Pairings of vector bundles

A *pairing* (accouplement, Bourbaki, *Variétés* 7.3.1) of vector bundles `𝒱 ×_M 𝒲 → 𝒰` over a
manifold `M` is a `C^n` section of the bundle `Hom(𝒱, Hom(𝒲, 𝒰))` (7.7.2), the bilinear morphisms
of 7.3.1 being exactly these sections. Every fibre map of a pairing is jointly continuous
(`VectorBundle.continuous₂`), which is what the exterior product through it asks.

## Main definitions

* `Bundle.Pairing I V W U 𝒱 𝒲 𝒰 n`: the `C^n` pairings `𝒱 ×_M 𝒲 → 𝒰`.
* `Bundle.Pairing.const`: a continuous bilinear map of the model fibres, as a pairing of trivial
  bundles.
* `Bundle.Pairing.flip`: the pairing `𝒲 ×_M 𝒱 → 𝒰` with the arguments exchanged.

## Implementation notes

The evaluation `𝒱* ×_M 𝒱 → 𝕜` of the dual is no new object: it is the identity section
`ContMDiffSection.clmId` of the hom bundle of the dual `x ↦ 𝒱 x →L[𝕜] 𝕜`, read as a pairing.
The source bundles `𝒱` and `𝒲` need no topological-group structure on their fibres; only the
target `𝒰`, for the hom bundles to be vector bundles.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.3.1 and 7.7.2.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] {𝒱 : M → Type*}
  [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module 𝕜 (𝒱 x)]
  [∀ x, TopologicalSpace (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle 𝕜 V 𝒱]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {𝒲 : M → Type*}
  [TopologicalSpace (TotalSpace W 𝒲)] [∀ x, AddCommGroup (𝒲 x)] [∀ x, Module 𝕜 (𝒲 x)]
  [∀ x, TopologicalSpace (𝒲 x)] [FiberBundle W 𝒲] [VectorBundle 𝕜 W 𝒲]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] {𝒰 : M → Type*}
  [TopologicalSpace (TotalSpace U 𝒰)] [∀ x, AddCommGroup (𝒰 x)] [∀ x, Module 𝕜 (𝒰 x)]
  [∀ x, TopologicalSpace (𝒰 x)] [∀ x, IsTopologicalAddGroup (𝒰 x)]
  [∀ x, ContinuousSMul 𝕜 (𝒰 x)] [FiberBundle U 𝒰] [VectorBundle 𝕜 U 𝒰]

variable (I V W U) in
/-- A `C^n` *pairing* `𝒱 ×_M 𝒲 → 𝒰` of vector bundles with model fibres `V`, `W`, `U`
(Bourbaki, *Variétés* 7.3.1): a `C^n` section of `Hom(𝒱, Hom(𝒲, 𝒰))`. -/
abbrev Pairing (𝒱 : M → Type*) [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, AddCommGroup (𝒱 x)]
    [∀ x, Module 𝕜 (𝒱 x)] [∀ x, TopologicalSpace (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle 𝕜 V 𝒱]
    (𝒲 : M → Type*) [TopologicalSpace (TotalSpace W 𝒲)] [∀ x, AddCommGroup (𝒲 x)]
    [∀ x, Module 𝕜 (𝒲 x)] [∀ x, TopologicalSpace (𝒲 x)] [FiberBundle W 𝒲] [VectorBundle 𝕜 W 𝒲]
    (𝒰 : M → Type*) [TopologicalSpace (TotalSpace U 𝒰)] [∀ x, AddCommGroup (𝒰 x)]
    [∀ x, Module 𝕜 (𝒰 x)] [∀ x, TopologicalSpace (𝒰 x)] [∀ x, IsTopologicalAddGroup (𝒰 x)]
    [∀ x, ContinuousSMul 𝕜 (𝒰 x)] [FiberBundle U 𝒰] [VectorBundle 𝕜 U 𝒰] (n : ℕ∞ω) : Type _ :=
  Cₛ^n⟮I; V →L[𝕜] W →L[𝕜] U, fun x : M => 𝒱 x →L[𝕜] 𝒲 x →L[𝕜] 𝒰 x⟯

namespace Pairing

/-- A continuous bilinear map of the model fibres, as the constant pairing of the trivial
bundles. -/
def const (B : V →L[𝕜] W →L[𝕜] U) :
    Pairing I V W U (Trivial M V) (Trivial M W) (Trivial M U) n :=
  ⟨fun _ => B, fun x₀ => by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, (contMDiffAt_const (c := B)).congr_of_eventuallyEq ?_⟩
    filter_upwards with x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp⟩

@[simp] theorem const_apply (B : V →L[𝕜] W →L[𝕜] U) (x : M) :
    (const (I := I) (n := n) B) x = B :=
  rfl

/-- The *flip* of a pairing: `𝒲 ×_M 𝒱 → 𝒰`, `(w, v) ↦ b v w`. In the trivializations it is the
flip of the coordinate pairing, a linear isometry of the model fibres. -/
def flip (b : Pairing I V W U 𝒱 𝒲 𝒰 n) : Pairing I W V U 𝒲 𝒱 𝒰 n :=
  ⟨fun x => VectorBundle.flip V W U (b x), fun x₀ => by
    have hb := (contMDiffAt_hom_bundle _).1 (b.contMDiff x₀)
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hf0 : ContMDiff 𝓘(𝕜, V →L[𝕜] W →L[𝕜] U) 𝓘(𝕜, W →L[𝕜] V →L[𝕜] U) n
        (ContinuousLinearMap.flipₗᵢ' V W U (RingHom.id 𝕜) (RingHom.id 𝕜)) :=
      (LinearIsometryEquiv.contDiff (𝕜 := 𝕜) (E := V →L[𝕜] W →L[𝕜] U)
        (F := W →L[𝕜] V →L[𝕜] U)
        (ContinuousLinearMap.flipₗᵢ' V W U (RingHom.id 𝕜) (RingHom.id 𝕜))).contMDiff
    refine (hf0.contMDiffAt.comp x₀ hb.2).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt V 𝒱 x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt V 𝒱 x₀),
      (trivializationAt W 𝒲 x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W 𝒲 x₀),
      (trivializationAt U 𝒰 x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt U 𝒰 x₀)] with x hV hW hU
    refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
    rw [inCoordinates_apply_eq₂ hW hV hU, Function.comp_apply,
      ContinuousLinearMap.coe_flipₗᵢ', ContinuousLinearMap.flip_apply,
      inCoordinates_apply_eq₂ hV hW hU]
    rfl⟩

@[simp] theorem flip_apply (b : Pairing I V W U 𝒱 𝒲 𝒰 n) (x : M) (w : 𝒲 x) (v : 𝒱 x) :
    b.flip x w v = b x v w :=
  rfl

/-- The flip of a constant pairing is the constant pairing of the flip. -/
@[simp] theorem flip_const (B : V →L[𝕜] W →L[𝕜] U) :
    (const (I := I) (M := M) (n := n) B).flip = const B.flip :=
  ContMDiffSection.ext fun _ =>
    ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl

@[simp] theorem flip_flip (b : Pairing I V W U 𝒱 𝒲 𝒰 n) : b.flip.flip = b :=
  ContMDiffSection.ext fun _ =>
    ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl

end Pairing

end Bundle
