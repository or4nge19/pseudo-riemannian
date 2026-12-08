/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives carry positive tangent cones into target germs

`HasFDerivWithinAt.mapsTo_posTangentConeAt`: a derivative within `s` sends the positive tangent
cone of `s` into that of any set `t` that `f` maps `s` into near the point. Mathlib's
`HasFDerivWithinAt.mapsTo_tangent_cone` (`Analysis/Calculus/FDeriv/Equiv.lean`) carries the tangent
cone over the scalar field into that of `f '' s`; over `ℝ` that cone is two-sided and cannot tell a
half-space from its complement, and its target is the image, not a germ.

Upstream target: `Mathlib/Analysis/Calculus/FDeriv/Equiv.lean`, after
`HasFDerivWithinAt.mapsTo_tangent_cone`.
-/

@[expose] public section

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {s : Set E} {t : Set F} {x : E}

/-- **Derivatives within a set carry positive tangent cones into a target germ**: if `f` has the
derivative `f'` within `s` at `x` and sends `s` into `t` near `x`, then `f'` sends the positive
tangent cone of `s` at `x` into that of `t` at `f x`. -/
theorem HasFDerivWithinAt.mapsTo_posTangentConeAt {f' : E →L[ℝ] F}
    (h : HasFDerivWithinAt f f' s x) (hst : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    MapsTo f' (posTangentConeAt s x) (posTangentConeAt t (f x)) := by
  intro y hy
  rcases exists_fun_of_mem_tangentConeAt hy with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
  have hlim : Tendsto (fun n ↦ x + d n) l (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  refine mem_tangentConeAt_of_seq l c (fun n ↦ f (x + d n) - f x) ?_ ?_ (h.lim hd₀ hds hcd)
  · rw [tendsto_sub_nhds_zero_iff]
    exact h.continuousWithinAt.tendsto.comp hlim
  · exact (hlim.eventually hst).mono fun n hn ↦ by simpa using hn
