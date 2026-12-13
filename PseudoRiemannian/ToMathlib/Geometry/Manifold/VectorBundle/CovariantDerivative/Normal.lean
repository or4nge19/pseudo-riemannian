/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.FiberDerivative
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.LocalDiffeomorph
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.InverseFunctionTheorem
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Normal domains and normal neighbourhoods

A *normal domain* at `p` of a connection `∇` on the tangent bundle
(`CovariantDerivative.IsNormalDomain`, O'Neill's `𝒰̃` before Proposition 3.31) is an open
star-shaped neighbourhood `Ũ` of `0` in `T_pM`, inside the domain of `exp_p`, on which `exp_p` is
injective with invertible differential. Its image is a *normal neighbourhood* of `p`
(`CovariantDerivative.IsNormalNeighborhood`), on which `CovariantDerivative.logAt` inverts `exp_p`.
No metric and no regularity enter the predicates.

A normal domain sees only the interior of `M`: an invertible differential forces `exp_p` to land
in the interior (`CovariantDerivative.IsNormalDomain.isInteriorPoint_expAt`), so the geodesic
segments it parametrizes never touch the boundary and `exp_p` is as regular on `Ũ` as the
connection (`CovariantDerivative.IsNormalDomain.contMDiffOn`). Hence `exp_p` is a partial
diffeomorphism of `Ũ` onto its open image, inverted by `logAt`
(`CovariantDerivative.IsNormalDomain.exists_partialDiffeomorph`). Every interior point has normal
domains inside any neighbourhood (`CovariantDerivative.exists_isNormalDomain`), and in a normal
neighbourhood the radial geodesic is the unique geodesic from `p` that stays in it (O'Neill,
Proposition 3.31, `CovariantDerivative.IsNormalDomain.isGeodesicOn_radial_and_unique`); in
particular a normal neighbourhood determines its normal domain
(`CovariantDerivative.IsNormalDomain.eq_of_image_eq`).

## Main definitions

* `CovariantDerivative.IsNormalDomain cov p Ũ`: `Ũ ⊆ T_pM` is a normal domain at `p`.
* `CovariantDerivative.IsNormalNeighborhood cov p U`: `U ⊆ M` is a normal neighbourhood of `p`.
* `CovariantDerivative.logAt cov p Ũ`: the inverse of `exp_p` on `Ũ`, valued in `T_pM`.
* `CovariantDerivative.radialField cov p Ũ`: the local position vector field `d exp_p(log)(log)`.

## Main statements

* `CovariantDerivative.IsNormalDomain.isInteriorPoint`,
  `CovariantDerivative.IsNormalDomain.isInteriorPoint_expAt`: normal domains live at interior
  points, and their images are interior.
* `CovariantDerivative.IsNormalDomain.contMDiffOn`,
  `CovariantDerivative.IsNormalDomain.exists_partialDiffeomorph`,
  `CovariantDerivative.IsNormalDomain.contMDiffOn_logAt`: `exp_p` is a `C^n` partial
  diffeomorphism of a normal domain onto its open image, with inverse `logAt`.
* `CovariantDerivative.exists_isNormalDomain`,
  `CovariantDerivative.nhds_basis_isNormalNeighborhood`: normal domains exist at every interior
  point, inside any neighbourhood (O'Neill, Proposition 3.30), and normal neighbourhoods form a
  basis of neighbourhoods there.
* `CovariantDerivative.IsNormalDomain.mem_of_forall_expAt_smul_mem`,
  `CovariantDerivative.IsNormalDomain.isGeodesicOn_radial_and_unique`: radial geodesics are the
  unique geodesics from `p` staying in a normal neighbourhood (O'Neill, Proposition 3.31).

## Implementation notes

The predicates are affine: any connection on `TM`, no metric, no torsion condition, no signature.
They beat TauCeti's `IsNormalDomain` (Riemannian, `C^∞`, boundaryless) by holding on manifolds
with corners for every connection, with the regularity of `exp_p` on a normal domain derived
rather than assumed. The statements read `exp_p` as `cov.expAt p`; the model space of `T_pM` is
`E`, and maps out of it are written `fun w : E ↦ …` (`CovariantDerivative.expAt_eq_exp`).

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Propositions 3.30 and 3.31).
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public noncomputable section

/-- `Ũ ⊆ T_pM` is a **normal domain** at `p` (O'Neill, before Proposition 3.31): an open
star-shaped neighbourhood of `0` in the domain of `exp_p` on which `exp_p` is injective with
invertible differential. No regularity is written into the predicate: `exp_p` is then as regular
on `Ũ` as the connection (`CovariantDerivative.IsNormalDomain.contMDiffOn`). -/
structure IsNormalDomain (p : M) (U : Set (TangentSpace I p)) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : TangentSpace I p) ∈ U
  starConvex : StarConvex ℝ 0 U
  subset_expDomainAt : U ⊆ cov.expDomainAt p
  injOn : InjOn (cov.expAt p) U
  isInvertible_mfderiv : ∀ v : E, (v : TangentSpace I p) ∈ U →
    (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.expAt p w) v).IsInvertible

/-- `U ⊆ M` is a **normal neighbourhood** of `p` (O'Neill, before Proposition 3.31): the image of a
normal domain under `exp_p`. -/
def IsNormalNeighborhood (p : M) (U : Set M) : Prop :=
  ∃ Ũ : Set (TangentSpace I p), cov.IsNormalDomain p Ũ ∧ cov.expAt p '' Ũ = U

/-- The inverse of `exp_p` on `Ũ` (the normal chart, valued in `T_pM`), and a junk value off
`exp_p '' Ũ`. -/
def logAt (p : M) (U : Set (TangentSpace I p)) : M → TangentSpace I p :=
  Function.invFunOn (cov.expAt p) U

/-- The **local position vector field** `P = d exp_p (log q) (log q)` of a normal domain (O'Neill,
Chapter 5, item (4) after Lemma 5.1): the image of the position field of `T_pM`. -/
def radialField (p : M) (U : Set (TangentSpace I p)) (q : M) : TangentSpace I q :=
  mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.expAt p w) (cov.logAt p U q) (cov.logAt p U q)

end

public section

variable {cov} {p : M} {U : Set (TangentSpace I p)}

theorem isNormalNeighborhood_iff {V : Set M} :
    cov.IsNormalNeighborhood p V ↔
      ∃ Ũ : Set (TangentSpace I p), cov.IsNormalDomain p Ũ ∧ cov.expAt p '' Ũ = V :=
  Iff.rfl

theorem logAt_eq_invFunOn : cov.logAt p U = Function.invFunOn (cov.expAt p) U :=
  rfl

/-- A normal domain gives a normal neighbourhood, its image. -/
theorem IsNormalDomain.isNormalNeighborhood (hU : cov.IsNormalDomain p U) :
    cov.IsNormalNeighborhood p (cov.expAt p '' U) :=
  ⟨U, hU, rfl⟩

theorem IsNormalDomain.nonempty (hU : cov.IsNormalDomain p U) : U.Nonempty :=
  ⟨0, hU.zero_mem⟩

/-- A normal domain contains the segment from `0` to each of its vectors. -/
theorem IsNormalDomain.smul_mem (hU : cov.IsNormalDomain p U) {v : TangentSpace I p} (hv : v ∈ U)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : t • v ∈ U :=
  hU.starConvex.smul_mem hv ht₀ ht₁

/-- The maximal geodesic of a vector of a normal domain is defined on `[0, 1]`. -/
theorem IsNormalDomain.Icc_subset_geodesicDomain (hU : cov.IsNormalDomain p U)
    {v : TangentSpace I p} (hv : v ∈ U) : Icc 0 1 ⊆ cov.geodesicDomain ⟨p, v⟩ :=
  cov.Icc_subset_geodesicDomain (hU.subset_expDomainAt hv)

/-- A smaller open star-shaped neighbourhood of `0` is a normal domain. -/
theorem IsNormalDomain.mono (hU : cov.IsNormalDomain p U) {V : Set (TangentSpace I p)}
    (hV : IsOpen V) (h0 : (0 : TangentSpace I p) ∈ V) (hs : StarConvex ℝ 0 V) (hVU : V ⊆ U) :
    cov.IsNormalDomain p V where
  isOpen := hV
  zero_mem := h0
  starConvex := hs
  subset_expDomainAt := hVU.trans hU.subset_expDomainAt
  injOn := hU.injOn.mono hVU
  isInvertible_mfderiv v hv := hU.isInvertible_mfderiv v (hVU hv)

/-- `logAt` takes values in `Ũ` on the normal neighbourhood. -/
theorem logAt_mem {q : M} (hq : q ∈ cov.expAt p '' U) : cov.logAt p U q ∈ U :=
  Function.invFunOn_mem hq

/-- `exp_p ∘ logAt` is the identity on the normal neighbourhood. -/
theorem expAt_logAt {q : M} (hq : q ∈ cov.expAt p '' U) : cov.expAt p (cov.logAt p U q) = q :=
  Function.invFunOn_eq hq

/-- `logAt ∘ exp_p` is the identity on a normal domain. -/
theorem IsNormalDomain.logAt_expAt (hU : cov.IsNormalDomain p U) {v : TangentSpace I p}
    (hv : v ∈ U) : cov.logAt p U (cov.expAt p v) = v :=
  hU.injOn.leftInvOn_invFunOn hv

/-- The local position vector field at `exp_p v` is `d exp_p (v) v`. -/
theorem IsNormalDomain.radialField_expAt (hU : cov.IsNormalDomain p U) {v : TangentSpace I p}
    (hv : v ∈ U) :
    cov.radialField p U (cov.expAt p v) = mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.expAt p w) v v := by
  rw [radialField, hU.logAt_expAt hv]

/-- `exp_p` is differentiable on a normal domain. -/
theorem IsNormalDomain.mdifferentiableAt (hU : cov.IsNormalDomain p U) {v : E}
    (hv : (v : TangentSpace I p) ∈ U) :
    MDifferentiableAt 𝓘(ℝ, E) I (fun w : E ↦ cov.expAt p w) v :=
  mdifferentiableAt_of_isInvertible_mfderiv (hU.isInvertible_mfderiv v hv)

/-- **A normal neighbourhood lies in the interior of `M`**: the differential of `exp_p` is onto
at every vector of a normal domain, so `exp_p` maps it to interior points. -/
theorem IsNormalDomain.isInteriorPoint_expAt (hU : cov.IsNormalDomain p U) {v : E}
    (hv : (v : TangentSpace I p) ∈ U) : I.IsInteriorPoint (cov.expAt p v) := by
  obtain ⟨e, he⟩ := hU.isInvertible_mfderiv v hv
  exact (hU.mdifferentiableAt hv).isInteriorPoint_of_surjective_mfderiv
    (by rw [← he]; exact e.surjective) BoundarylessManifold.isInteriorPoint

/-- A normal neighbourhood lies in the interior of `M`. -/
theorem IsNormalNeighborhood.isInteriorPoint {V : Set M} (hV : cov.IsNormalNeighborhood p V)
    {q : M} (hq : q ∈ V) : I.IsInteriorPoint q := by
  obtain ⟨Ũ, hŨ, rfl⟩ := hV
  obtain ⟨v, hv, rfl⟩ := hq
  exact hŨ.isInteriorPoint_expAt hv

end

end Definition

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {p : M} {U : Set (TangentSpace I p)}

public section

section One

variable [ContMDiffCovariantDerivative cov 1]

/-- **Normal domains live at interior points**: at a boundary point no open neighbourhood of `0`
in `T_pM` lies in the domain of `exp_p`. -/
theorem IsNormalDomain.isInteriorPoint (hU : cov.IsNormalDomain p U) : I.IsInteriorPoint p := by
  simpa using hU.isInteriorPoint_expAt hU.zero_mem

/-- The radial geodesic `t ↦ exp_p (t v)` of a vector of a normal domain stays in the interior of
`M` on `[0, 1]`. -/
theorem IsNormalDomain.isInteriorPoint_maximalGeodesic (hU : cov.IsNormalDomain p U)
    {v : E} (hv : (v : TangentSpace I p) ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    I.IsInteriorPoint (cov.maximalGeodesic ⟨p, v⟩ t) := by
  rw [(cov.maximalGeodesic_eq_expAt (hU.Icc_subset_geodesicDomain hv ht)).2]
  exact hU.isInteriorPoint_expAt (hU.smul_mem hv ht.1 ht.2)

/-- `logAt` sends `p` to `0`. -/
theorem IsNormalDomain.logAt_self (hU : cov.IsNormalDomain p U) : cov.logAt p U p = 0 := by
  simpa using hU.logAt_expAt hU.zero_mem

/-- `p` lies in each of its normal neighbourhoods. -/
theorem IsNormalDomain.mem_image (hU : cov.IsNormalDomain p U) : p ∈ cov.expAt p '' U :=
  ⟨0, hU.zero_mem, by simp⟩

end One

section Order

variable {n : ℕ∞} [IsManifold I (n + 2) M] [ContMDiffCovariantDerivative cov n]

/-- `exp_p` is `C^n` near each vector of a normal domain, for a `C^n` connection on a `C^{n+2}`
manifold with corners, `1 ≤ n`: its radial geodesic stays in the interior of `M`
(`CovariantDerivative.IsNormalDomain.isInteriorPoint_maximalGeodesic`). -/
theorem IsNormalDomain.contMDiffAt (hU : cov.IsNormalDomain p U) (hn : 1 ≤ n) {v : E}
    (hv : (v : TangentSpace I p) ∈ U) :
    ContMDiffAt 𝓘(ℝ, E) I n (fun w : E ↦ cov.exp ⟨p, w⟩) v := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  have h := (cov.eventually_contMDiffAt_exp hn (hU.subset_expDomainAt hv)
    fun t ht ↦ hU.isInteriorPoint_maximalGeodesic hv ht).self_of_nhds.2
  exact h.comp v (Bundle.contMDiffAt_fiberInclusion_tangentBundle p v)

/-- `exp_p` is `C^n` on a normal domain. -/
theorem IsNormalDomain.contMDiffOn (hU : cov.IsNormalDomain p U) (hn : 1 ≤ n) :
    ContMDiffOn 𝓘(ℝ, E) I n (fun w : E ↦ cov.exp ⟨p, w⟩) U := fun _ hv ↦
  (hU.contMDiffAt hn hv).contMDiffWithinAt

/-- `exp_p` is a `C^n` local diffeomorphism on a normal domain. -/
theorem IsNormalDomain.isLocalDiffeomorphOn (hU : cov.IsNormalDomain p U) (hn : 1 ≤ n) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I n (fun w : E ↦ cov.exp ⟨p, w⟩) U := fun v ↦ by
  have hle : (n : ℕ∞ω) ≤ n + 2 := le_self_add
  have : IsManifold I n M := IsManifold.of_le hle
  have hUo : IsOpen (U : Set E) := hU.isOpen
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv' (M := E) (x := (v : E))
    BoundarylessManifold.isInteriorPoint hUo v.2 (hU.contMDiffOn hn) (hU.isInvertible_mfderiv v v.2)
    (by exact_mod_cast (zero_lt_one.trans_le hn).ne')

/-- **`exp_p` is a `C^n` diffeomorphism of a normal domain onto its open image**, inverted by
`logAt`, for a `C^n` connection on a `C^{n+2}` manifold with corners, `1 ≤ n`. -/
theorem IsNormalDomain.exists_partialDiffeomorph (hU : cov.IsNormalDomain p U) (hn : 1 ≤ n) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n, Φ.source = U ∧ Φ.target = cov.expAt p '' U ∧
      (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧ (Φ.symm : M → E) = cov.logAt p U :=
  (hU.isLocalDiffeomorphOn hn).exists_partialDiffeomorph hU.isOpen hU.injOn

/-- `logAt` is `C^n` on a normal neighbourhood. -/
theorem IsNormalDomain.contMDiffOn_logAt (hU : cov.IsNormalDomain p U) (hn : 1 ≤ n) :
    ContMDiffOn I 𝓘(ℝ, E) (M' := E) n (cov.logAt p U) (cov.expAt p '' U) := by
  obtain ⟨Φ, -, hΦt, -, hΦs⟩ := hU.exists_partialDiffeomorph hn
  rw [← hΦt, ← hΦs]
  exact Φ.symm.contMDiffOn

end Order

section One

variable [ContMDiffCovariantDerivative cov 1]

/-- The `C¹` partial diffeomorphism of a normal domain onto its image. -/
theorem IsNormalDomain.exists_partialDiffeomorph_one (hU : cov.IsNormalDomain p U) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1, Φ.source = U ∧ Φ.target = cov.expAt p '' U ∧
      (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧ (Φ.symm : M → E) = cov.logAt p U := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by
    rw [(by norm_num : (((1 : ℕ∞) : ℕ∞ω) + 2) = 3)]; infer_instance
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  exact hU.exists_partialDiffeomorph (n := 1) le_rfl

/-- A normal neighbourhood is open. -/
theorem IsNormalDomain.isOpen_image (hU : cov.IsNormalDomain p U) :
    IsOpen (cov.expAt p '' U) := by
  obtain ⟨Φ, -, hΦt, -⟩ := hU.exists_partialDiffeomorph_one
  exact hΦt ▸ Φ.open_target

/-- A normal neighbourhood of `p` is a neighbourhood of `p`. -/
theorem IsNormalDomain.image_mem_nhds (hU : cov.IsNormalDomain p U) :
    cov.expAt p '' U ∈ 𝓝 p :=
  hU.isOpen_image.mem_nhds hU.mem_image

/-- A normal neighbourhood is open. -/
theorem IsNormalNeighborhood.isOpen {V : Set M} (hV : cov.IsNormalNeighborhood p V) : IsOpen V := by
  obtain ⟨Ũ, hŨ, rfl⟩ := hV
  exact hŨ.isOpen_image

/-- A normal neighbourhood of `p` contains `p`. -/
theorem IsNormalNeighborhood.mem {V : Set M} (hV : cov.IsNormalNeighborhood p V) : p ∈ V := by
  obtain ⟨Ũ, hŨ, rfl⟩ := hV
  exact hŨ.mem_image

/-- A normal neighbourhood of `p` is a neighbourhood of `p`. -/
theorem IsNormalNeighborhood.mem_nhds {V : Set M} (hV : cov.IsNormalNeighborhood p V) :
    V ∈ 𝓝 p :=
  hV.isOpen.mem_nhds hV.mem

/-- `logAt` is continuous on a normal neighbourhood. -/
theorem IsNormalDomain.continuousOn_logAt (hU : cov.IsNormalDomain p U) :
    ContinuousOn (cov.logAt p U) (cov.expAt p '' U) := by
  obtain ⟨Φ, -, hΦt, -, hΦs⟩ := hU.exists_partialDiffeomorph_one
  rw [← hΦt, ← hΦs]
  exact Φ.symm.contMDiffOn.continuousOn

/-- **Radial segments that stay in a normal neighbourhood come from the normal domain** (the core
of O'Neill, Proposition 3.31): if `w` is in the domain of `exp_p` and `exp_p (t w)` lies in
`exp_p '' Ũ` for `t ∈ [0, 1]`, then `w ∈ Ũ`. The set of `t ∈ [0, 1]` with `t w ∈ Ũ` contains `0`, is
open, and is closed in `[0, 1]` because `logAt` is continuous on the image. -/
theorem IsNormalDomain.mem_of_forall_expAt_smul_mem (hU : cov.IsNormalDomain p U)
    {w : E} (hw : (w : TangentSpace I p) ∈ cov.expDomainAt p)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, cov.expAt p (t • w) ∈ cov.expAt p '' U) :
    (w : TangentSpace I p) ∈ U := by
  obtain ⟨Φ, hΦs, hΦt, hΦ, hΦl⟩ := hU.exists_partialDiffeomorph_one
  have hΦe (u : E) : Φ u = cov.expAt p u := congrFun hΦ u
  -- the radial curve is continuous on `[0, 1]`
  have hD : (cov.geodesicDomain ⟨p, w⟩).Nontrivial :=
    ⟨0, cov.zero_mem_geodesicDomain _, 1, hw, zero_ne_one⟩
  have hσ : ContinuousOn (fun t : ℝ ↦ cov.expAt p (t • w)) (Icc 0 1) :=
    ((cov.isGeodesicOn_maximalGeodesic ⟨p, w⟩ hD).1.continuousOn.mono
      (cov.Icc_subset_geodesicDomain hw)).congr fun t ht ↦
        ((cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hw ht)).2).symm
  have hc0 : Continuous fun t : ℝ ↦ t • w := continuous_id.smul continuous_const
  set S : Set ℝ := (fun t : ℝ ↦ t • w) ⁻¹' U with hS
  have hSo : IsOpen S := hc0.isOpen_preimage U hU.isOpen
  have hcl : IsClosed (S ∩ Icc 0 1) := by
    have hsymm : ContinuousOn Φ.symm Φ.target := Φ.symm.contMDiffOn.continuousOn
    have hc : ContinuousOn (fun t : ℝ ↦ t • w - Φ.symm (cov.expAt p (t • w))) (Icc 0 1) :=
      hc0.continuousOn.sub
        (hsymm.comp hσ fun t ht ↦ by rw [hΦt]; exact h t ht)
    have heq : S ∩ Icc 0 1 =
        Icc 0 1 ∩ (fun t : ℝ ↦ t • w - Φ.symm (cov.expAt p (t • w))) ⁻¹' {0} := by
      ext t
      refine ⟨fun ⟨htS, ht⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, h0⟩ ↦ ⟨?_, ht⟩⟩
      · have hsrc : t • w ∈ Φ.source := by rw [hΦs]; exact htS
        simp only [mem_preimage, mem_singleton_iff, sub_eq_zero]
        rw [← hΦe]
        exact (Φ.left_inv hsrc).symm
      · simp only [mem_preimage, mem_singleton_iff, sub_eq_zero] at h0
        have hmem := Φ.map_target (by rw [hΦt]; exact h t ht)
        rw [hΦs] at hmem
        have hw' : t • w ∈ U := by rw [h0]; exact hmem
        exact hw'
    rw [heq]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS0 : (0 : ℝ) ∈ S := by
    have h0 : (0 : ℝ) • w ∈ U := by rw [zero_smul]; exact hU.zero_mem
    exact h0
  have hsub : Icc (0 : ℝ) 1 ⊆ S := hcl.Icc_subset_of_forall_mem_nhdsWithin hS0
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hSo.mem_nhds hx.1)
  have h1 : (1 : ℝ) • w ∈ U := hsub (right_mem_Icc.2 zero_le_one)
  rwa [one_smul] at h1

/-- **A normal neighbourhood determines its normal domain**: `Ũ` consists of the vectors of the
domain of `exp_p` whose radial segment stays in `exp_p '' Ũ`. -/
theorem IsNormalDomain.eq_setOf (hU : cov.IsNormalDomain p U) :
    U = {w | w ∈ cov.expDomainAt p ∧
      ∀ t ∈ Icc (0 : ℝ) 1, cov.expAt p (t • w) ∈ cov.expAt p '' U} := by
  ext w
  exact ⟨fun hw ↦ ⟨hU.subset_expDomainAt hw, fun t ht ↦
    mem_image_of_mem _ (hU.smul_mem hw ht.1 ht.2)⟩,
    fun hw ↦ hU.mem_of_forall_expAt_smul_mem hw.1 hw.2⟩

/-- Two normal domains with the same normal neighbourhood are equal. -/
theorem IsNormalDomain.eq_of_image_eq (hU : cov.IsNormalDomain p U) {V : Set (TangentSpace I p)}
    (hV : cov.IsNormalDomain p V) (h : cov.expAt p '' U = cov.expAt p '' V) : U = V := by
  rw [hU.eq_setOf, hV.eq_setOf, h]

/-- **O'Neill, Proposition 3.31**: in a normal neighbourhood of `p`, the radial geodesic
`t ↦ exp_p (t log q)` from `p` to `q` is a geodesic on `[0, 1]`, and it is the only geodesic on
`[0, 1]` from `p` to `q` that stays in the neighbourhood. Beats O'Neill (smooth metrics, no
boundary) and TauCeti (Riemannian, `C^∞`) by holding for every `C¹` connection on a manifold with
corners, geodesics on the closed parameter interval. -/
theorem IsNormalDomain.isGeodesicOn_radial_and_unique (hU : cov.IsNormalDomain p U) {q : M}
    (hq : q ∈ cov.expAt p '' U) :
    cov.IsGeodesicOn (fun t ↦ cov.expAt p (t • cov.logAt p U q)) (Icc 0 1) ∧
      ∀ σ : ℝ → M, cov.IsGeodesicOn σ (Icc 0 1) → σ 0 = p → σ 1 = q →
        MapsTo σ (Icc 0 1) (cov.expAt p '' U) →
          EqOn σ (fun t ↦ cov.expAt p (t • cov.logAt p U q)) (Icc 0 1) := by
  have hvU : cov.logAt p U q ∈ U := logAt_mem hq
  have hvD : (cov.geodesicDomain ⟨p, cov.logAt p U q⟩).Nontrivial :=
    ⟨0, cov.zero_mem_geodesicDomain _, 1, hU.subset_expDomainAt hvU, zero_ne_one⟩
  refine ⟨?_, fun σ hσ hσ0 hσ1 hσU ↦ ?_⟩
  · refine ((cov.isGeodesicOn_maximalGeodesic ⟨p, cov.logAt p U q⟩ hvD).1.mono
      (hU.Icc_subset_geodesicDomain hvU) (uniqueDiffOn_Icc zero_lt_one)).congr fun t ht ↦ ?_
    exact ((cov.maximalGeodesic_eq_expAt (hU.Icc_subset_geodesicDomain hvU ht)).2).symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  subst hσ0
  set w := (velocityWithin I σ (Icc 0 1) 0).2 with hw
  have hexp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : σ t = cov.expAt (σ 0) (t • w) :=
    hσ.eq_expAt isPreconnected_Icc h0 ht
  have hwD : w ∈ cov.expDomainAt (σ 0) :=
    hσ.subset_geodesicDomain isPreconnected_Icc h0 h1
  have hwU : w ∈ U := hU.mem_of_forall_expAt_smul_mem hwD fun t ht ↦ hexp t ht ▸ hσU ht
  have hwv : w = cov.logAt (σ 0) U q := hU.injOn hwU hvU (by
    rw [expAt_logAt hq, ← hσ1, hexp 1 h1, one_smul])
  intro t ht
  rw [hexp t ht, hwv]
  exact rfl

end One

variable (cov) in
/-- **Normal domains exist at every interior point** (O'Neill, Proposition 3.30), inside any
neighbourhood: a small ball of `T_pM` around `0`, for a `C¹` connection on a `C³` manifold with
corners. The point must be interior: at a boundary point the outward vectors near `0` leave
`M` at once (`CovariantDerivative.IsNormalDomain.isInteriorPoint`). Beats O'Neill (smooth metrics,
no boundary) and TauCeti (Riemannian, `C^∞`, boundaryless) by its connection, its regularity
and the boundary of `M`. -/
theorem exists_isNormalDomain [ContMDiffCovariantDerivative cov 1] (hp : I.IsInteriorPoint p)
    {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ U : Set (TangentSpace I p), cov.IsNormalDomain p U ∧ cov.expAt p '' U ⊆ W := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by
    rw [(by norm_num : (((1 : ℕ∞) : ℕ∞ω) + 2) = 3)]; infer_instance
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  obtain ⟨r, hr, Φ, hΦs, hΦ⟩ := cov.exists_partialDiffeomorph_exp (n := 1) le_rfl hp
  obtain ⟨W', hW', hpW', hW'D, -⟩ := cov.exists_contMDiffOn_exp (n := 1) le_rfl hp
  have hΦe (u : E) : Φ u = cov.exp ⟨p, u⟩ := congrFun hΦ u
  have h0 : cov.exp ⟨p, (0 : E)⟩ = p := cov.exp_zero p
  have hcont : ContinuousAt (fun w : E ↦ cov.exp ⟨p, w⟩) 0 := by
    rw [← hΦ]
    exact Φ.contMDiffOn.continuousOn.continuousAt
      (Φ.open_source.mem_nhds (hΦs ▸ Metric.mem_ball_self hr))
  have hmem : Metric.ball (0 : E) r ∩ {w : E | (⟨p, w⟩ : TangentBundle I M) ∈ W'} ∩
      (fun w : E ↦ cov.exp ⟨p, w⟩) ⁻¹' W ∈ 𝓝 (0 : E) :=
    inter_mem (inter_mem (Metric.ball_mem_nhds 0 hr)
      ((hW'.preimage (FiberBundle.continuous_totalSpaceMk E _ p)).mem_nhds hpW'))
      (hcont.preimage_mem_nhds (by simp only [h0]; exact hW))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hmem
  have hsrc (w : E) (hw : w ∈ Metric.ball (0 : E) ε) : w ∈ Φ.source := by
    rw [hΦs]; exact (hεs hw).1.1
  have hUo : IsOpen (Metric.ball (0 : E) ε) := Metric.isOpen_ball
  have hU0 : (0 : E) ∈ Metric.ball (0 : E) ε := Metric.mem_ball_self hε
  have hUs : StarConvex ℝ (0 : E) (Metric.ball (0 : E) ε) := (convex_ball (0 : E) ε).starConvex hU0
  refine ⟨(Metric.ball (0 : E) ε : Set E), ⟨hUo, hU0, hUs, fun w hw ↦ hW'D (hεs hw).1.2,
    fun x hx y hy hxy ↦ Φ.injOn (hsrc x hx) (hsrc y hy) ((hΦe x).trans (hxy.trans (hΦe y).symm)),
    fun v hv ↦ ?_⟩, ?_⟩
  · have h := (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I _ (hsrc v hv)).isInvertible_mfderiv (by simp)
    rwa [hΦ] at h
  · rintro _ ⟨w, hw, rfl⟩
    exact (hεs hw).2

variable (cov) in
/-- **Normal neighbourhoods form a basis of the neighbourhoods** of every interior point. -/
theorem nhds_basis_isNormalNeighborhood [ContMDiffCovariantDerivative cov 1]
    (hp : I.IsInteriorPoint p) : (𝓝 p).HasBasis (cov.IsNormalNeighborhood p) id := by
  refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨V, ⟨Ũ, hŨ, hV⟩, hVW⟩ ↦ ?_⟩⟩
  · obtain ⟨Ũ, hŨ, hŨW⟩ := cov.exists_isNormalDomain hp hW
    exact ⟨_, hŨ.isNormalNeighborhood, hŨW⟩
  · exact mem_of_superset (hV ▸ hŨ.image_mem_nhds) hVW

end

end Regular

end CovariantDerivative
