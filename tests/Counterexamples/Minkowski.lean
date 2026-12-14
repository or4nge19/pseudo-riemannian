/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose
public import tests.Counterexamples.NullIndex
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Minkowski space in arbitrary finite spatial dimension

With the product norm, the time projection preserves distances on every causal curve.
A finite limit of time would therefore give an endpoint in spacetime. This proves
the crossing property even for inextendible causal curves with arbitrary parameter.
-/

public section

open Filter Set Manifold PseudoRiemannian TimeOrientation CovariantDerivative
open NormedSpace Bundle Module PseudoInnerProductSpace Counterexample.NullIndex
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Counterexample.Minkowski

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local notation "I₀" => 𝓘(ℝ, ℝ × F)
local notation "τ" => ((1, 0) : ℝ × F)

local instance : IsLorentzian I₀ (ℝ × F) := isLorentzian_prodDiff F
local instance : IsContMDiffPseudoRiemannianBundle I₀ ω (ℝ × F)
    (TangentSpace I₀ : ℝ × F → Type _) := by
  unfold tangentPseudoInnerProductSpace
  infer_instance

local notation "O" => ofField (I := I₀) (fun _ ↦ τ) (continuous_mk_const τ)
  (fun _ ↦ time_timelike)

local notation "Dg" => pseudoLeviCivitaConnection I₀ (ℝ × F)

/-- Along the causal order the time difference realizes the product distance. -/
theorem dist_eq {p q : ℝ × F} (hpq : (O).coneStructure.CausalLE p q) :
    dist p q = dist p.1 q.1 := by
  have hd : PseudoInnerProductSpace.coindex (ℝ × F) = 1 := by rw [coindex_prodDiff]; simp
  rcases (causalLE_ofField_const_iff hd time_timelike).mp hpq with rfl | ⟨⟨hl, -⟩, -⟩
  · simp
  have hm : ‖(q - p).2‖ ≤ ‖(q - p).1‖ := by
    rw [prodDiff_pseudoInner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hl
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hl)
  rw [dist_comm, dist_comm p.1, dist_eq_norm, dist_eq_norm, Prod.norm_def, max_eq_left hm]
  rfl

/-- Time increases strictly even on null curves. -/
theorem temporal : (O).coneStructure.IsTemporalFunction Prod.fst := by
  refine ⟨contMDiff_iff_contDiff.mpr (by fun_prop), fun p v hv ↦ ?_⟩
  let w : ℝ × F := v
  have hh : 0 < pseudoInner ℝ w τ := (mem_coneStructure_ofField_cone.mp hv).2
  rw [mvfderiv_eq_fderiv, fderiv_fst]
  suffices 0 < w.1 from this
  simpa using hh

/-- The time coordinate covers the whole real line on every inextendible causal curve. -/
theorem surjOn_fst {γ : ℝ → ℝ × F} {s : Set ℝ} (hγ : (O).coneStructure.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) (hf : IsFutureInextendibleOn γ s) :
    SurjOn (Prod.fst ∘ γ) s univ := by
  have hT := (temporal (F := F)).isTimeFunction
  have hs := hf.nonempty ⟨γ 0, trivial⟩
  let _ := hs.to_subtype
  let g := fun u : s ↦ γ u
  let f := fun u : s ↦ (g u).1
  have hm : Monotone f := fun u v h ↦ hT.le (hγ.causalLE_of_le u.2 v.2 h)
  have hdist (u v : s) : dist (g u) (g v) = dist (f u) (f v) := by
    rcases le_total u v with h | h
    · exact dist_eq (hγ.causalLE_of_le u.2 v.2 h)
    rw [dist_comm, dist_comm (f u)]
    exact dist_eq (hγ.causalLE_of_le v.2 u.2 h)
  have hend (l : Filter s) [l.NeBot] {r : ℝ} (h : Tendsto f l (𝓝 r)) :
      ∃ p, Tendsto g l (𝓝 p) := by
    apply cauchy_iff_exists_le_nhds.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he ↦ ?_⟩
    obtain ⟨A, hA, hsmall⟩ := (Metric.cauchy_iff.mp h.cauchy_map).2 ε he
    refine ⟨g '' (f ⁻¹' A), image_mem_map hA, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hdist]
    exact hsmall _ hu _ hv
  refine (hT.surjOn_iff_tendsto hγ hs).mpr ⟨?_, ?_⟩
  · refine tendsto_atBot_atBot_of_monotone hm fun c ↦ ?_
    by_contra! h
    obtain ⟨p, hlim⟩ := hend atBot (tendsto_atBot_ciInf hm
      ⟨c, forall_mem_range.mpr fun u ↦ (h u).le⟩)
    exact hp p trivial hlim
  · refine tendsto_atTop_atTop_of_monotone hm fun c ↦ ?_
    by_contra! h
    obtain ⟨p, hlim⟩ := hend atTop (tendsto_atTop_ciSup hm
      ⟨c, forall_mem_range.mpr fun u ↦ (h u).le⟩)
    exact hf p trivial hlim

/-- The coordinate projection onto time is a surjective Cauchy time function. -/
theorem time_coordinate : (O).coneStructure.IsCauchyTimeFunction Prod.fst := by
  have ht := (temporal (F := F)).isTimeFunction
  have hc := ht.forall_isCauchyHypersurface_iff.mpr fun _ _ hγ ↦ surjOn_fst hγ.isCausalCurveOn
  exact ⟨ht, fun c ↦ ⟨(c, 0), rfl⟩, fun c _ ↦ hc c⟩

omit [FiniteDimensional ℝ F] in
/-- Each slice projects onto all of space. -/
theorem not_isCompact_slice [Nontrivial F] (c : ℝ) :
    ¬ IsCompact {p : ℝ × F | p.1 = c} := by
  intro hc
  have hu : Prod.snd '' {p : ℝ × F | p.1 = c} = univ :=
    eq_univ_of_forall fun x ↦ ⟨(c, x), rfl, rfl⟩
  exact noncompact_univ F (hu ▸ hc.image continuous_snd : IsCompact (univ : Set F))

/-- The metric connection has the same affine geodesics as the trivial connection. -/
theorem geodesic (p v : ℝ × F) (t : ℝ) :
    t ∈ (Dg).geodesicDomain ⟨p, v⟩ ∧ (Dg).maximalGeodesic ⟨p, v⟩ t = p + t • v := by
  have hs : (Dg).geodesicSpray = (trivialTangent ℝ (ℝ × F)).geodesicSpray :=
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₀).geodesicSpray_eq
      isPseudoLeviCivitaConnection_trivialTangent
  unfold geodesicDomain maximalGeodesic
  rw [hs]
  exact maximalGeodesic_trivialTangent p v t

/-- The flat metric has zero Ricci tensor and its geodesics are affine lines. -/
theorem flat :
    NullConvergence I₀ (ℝ × F) ∧ (O).IsFutureNullComplete := by
  constructor
  · apply (nullConvergence_iff_of_isPseudoLeviCivitaConnection
      (cov := trivialTangent ℝ (ℝ × F)) isPseudoLeviCivitaConnection_trivialTangent).mpr
    intro x v _
    rw [(trivialTangent ℝ _).ricci_eq_zero_of_curvatureTensor_eq_zero
      (curvatureTensor_trivialTangent x)]
    exact le_rfl
  · exact fun v _ _ t _ ↦ (geodesic v.proj v.2 t).1

open Lean in
run_cmd do
  for n in [``dist_eq, ``temporal, ``surjOn_fst, ``time_coordinate, ``not_isCompact_slice,
      ``geodesic, ``flat] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.Minkowski
