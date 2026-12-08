/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Restricting a partial diffeomorphism to an open set

The restriction `Φ.restrOpen s hs` of a partial diffeomorphism `Φ` to an open set `s` has source
`Φ.source ∩ s` and the same maps, as `OpenPartialHomeomorph.restrOpen` does for partial
homeomorphisms. Composition with a `C^n` partial diffeomorphism preserves `C^m` regularity,
`m ≤ n`, at points of its source (`PartialDiffeomorph.contMDiffAt_comp_iff`).

## Main definitions

* `PartialDiffeomorph.restrOpen`.

## Main statements

* `PartialDiffeomorph.contMDiffAt_comp_iff`: `f ∘ Φ` is `C^m` at `x` iff `f` is `C^m` at `Φ x`.
-/

open Set Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

namespace PartialDiffeomorph

public section

/-- **The restriction of a partial diffeomorphism to an open set** `s`: source `Φ.source ∩ s`,
target `Φ.target ∩ Φ.symm ⁻¹' s`, and the same maps. -/
@[expose]
def restrOpen (Φ : PartialDiffeomorph I J M N n) (s : Set M) (hs : IsOpen s) :
    PartialDiffeomorph I J M N n where
  __ := Φ.toOpenPartialHomeomorph.restrOpen s hs
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left

variable (Φ : PartialDiffeomorph I J M N n) {s : Set M} (hs : IsOpen s)

@[simp]
theorem restrOpen_source : (Φ.restrOpen s hs).source = Φ.source ∩ s := rfl

@[simp]
theorem restrOpen_target : (Φ.restrOpen s hs).target = Φ.target ∩ Φ.symm ⁻¹' s := rfl

@[simp]
theorem coe_restrOpen : ⇑(Φ.restrOpen s hs) = Φ := rfl

@[simp]
theorem coe_restrOpen_symm : ⇑(Φ.restrOpen s hs).symm = Φ.symm := rfl

/-- **Regularity through a partial diffeomorphism**: for `x` in the source of a `C^n` partial
diffeomorphism `Φ` and `m ≤ n`, `f ∘ Φ` is `C^m` at `x` exactly when `f` is `C^m` at `Φ x`. -/
theorem contMDiffAt_comp_iff {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] {f : N → M''} {x : M}
    (hx : x ∈ Φ.source) {m : WithTop ℕ∞} (hm : m ≤ n) :
    ContMDiffAt I I'' m (f ∘ Φ) x ↔ ContMDiffAt J I'' m f (Φ x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x ((Φ.contMDiffOn.contMDiffAt
    (Φ.open_source.mem_nhds hx)).of_le hm)⟩
  have hs : ContMDiffAt J I n Φ.symm (Φ x) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hx))
  have hev : (f ∘ Φ) ∘ Φ.symm =ᶠ[𝓝 (Φ x)] f := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx)] with z hz
    exact congrArg f (Φ.right_inv hz)
  exact (ContMDiffAt.comp_of_eq h (hs.of_le hm) (Φ.left_inv hx)).congr_of_eventuallyEq hev.symm

end

end PartialDiffeomorph
