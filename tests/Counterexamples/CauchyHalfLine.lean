/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.HalfSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy

/-!
# A future ray with no past extension to infinity

On the closed half-line, positive velocity gives a plain cone structure. Every causal curve
has a past endpoint by monotone convergence. Consequently the empty set satisfies both
crossing criteria, but the identity ray never enters its chronological future.

## Main statements

* `not_exists_past_ray` and `not_eventually_mem_chronoFuture` isolate the one-ray hypothesis.
* `chronoPast_zero` witnesses the missing pointwise past hypothesis.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold Topology

noncomputable section

namespace Counterexample.CauchyHalfLine

local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "H" => EuclideanHalfSpace 1

/-- The subspace topology retains the metrizability assumed in both crossing theorems. -/
theorem metrizable : TopologicalSpace.MetrizableSpace H := by
  unfold EuclideanHalfSpace
  infer_instance

/-- Positive time on the closed half-line. -/
def future : ConeStructure (𝓡∂ 1) H where
  cone _ := ({
    carrier := {v : V | 0 < v 0}
    smul_mem' := fun a ha v hv ↦ mul_pos ha hv
    add_mem' := fun u h v k ↦ by
      have h₁ : 0 < u 0 := h
      have h₂ : 0 < v 0 := k
      suffices 0 < u 0 + v 0 from this
      linarith } : ConvexCone ℝ V)
  blunt _ h := lt_irrefl (0 : ℝ) h

/-- The causal vectors are already timelike. -/
theorem timelike_eq : future.timelike = future := by
  have ho : IsOpen future.totalSet :=
    isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).continuous))
  ext x v
  rw [mem_timelike_cone, ho.interior_eq]
  rfl

/-- The identity on positive parameters, extended by zero to the left. -/
def ray (t : ℝ) : H := (𝓡∂ 1).symm (0 + t • !₂[1])

/-- The ray has coordinate `t` at nonnegative times. -/
theorem ray_val {t : ℝ} (ht : 0 ≤ t) : (ray t).val 0 = t := by
  rw [ray, modelWithCornersEuclideanHalfSpace_symm_apply_of_le (by simpa)]
  simp

/-- The coordinate determines the point. -/
theorem ray_leftInverse (p : H) : ray (p.val 0) = p := by
  apply EuclideanHalfSpace.ext
  ext i
  fin_cases i
  exact ray_val p.2

/-- The ray has unit future velocity at and after zero. -/
theorem isTimelikeCurveOn_ray : future.IsTimelikeCurveOn ray (Ici 0) := by
  rw [isTimelikeCurveOn_iff, timelike_eq]
  exact HalfSpace.affine ordConnected_Ici (fun t ht ↦ by simpa using ht) fun _ _ ↦
    (zero_lt_one : (0 : ℝ) < 1)

/-- Time increases strictly even for causal curves. -/
theorem strictMonoOn_time {γ : ℝ → H} {s : Set ℝ} (h : future.IsCausalCurveOn γ s) :
    StrictMonoOn (fun t ↦ (γ t).val 0) s :=
  HalfSpace.strictMonoOn h (EuclideanSpace.proj 0) fun _ _ hv ↦ hv

/-- The causal and chronological strict relations coincide. -/
theorem chronoLT_of_causalPrec {p q : H} (h : future.CausalPrec p q) : future.ChronoLT p q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have ht := strictMonoOn_time hγ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hc := chronoLT_of_isTimelikeCurveOn (isTimelikeCurveOn_ray.mono
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (γ 0).2)) ordConnected_Icc) ht
  rwa [ray_leftInverse, ray_leftInverse] at hc

/-- Both halves of causal plainness hold, also at the boundary. -/
theorem isCausallyPlain : future.IsCausallyPlain :=
  ⟨fun _ _ h ↦ subset_closure (future.mem_chronoFuture_singleton.2 (chronoLT_of_causalPrec h)),
    fun _ _ h ↦ subset_closure (future.mem_chronoPast_singleton.2 (chronoLT_of_causalPrec h))⟩

/-- No past-inextendible causal curve exists. Its coordinate tends to its infimum. -/
theorem not_isPastInextendibleOn {γ : ℝ → H} {s : Set ℝ} (h : future.IsCausalCurveOn γ s) :
    ¬ IsPastInextendibleOn γ s := by
  let f : s → ℝ := fun t ↦ (γ t).val 0
  have hm : Monotone f := fun u v huv ↦ (strictMonoOn_time h).monotoneOn u.2 v.2 huv
  have hb : BddBelow (range f) := ⟨0, by rintro _ ⟨u, rfl⟩; exact (γ u).2⟩
  have hc : Continuous ray :=
    (𝓡∂ 1).continuous_symm.comp (continuous_const.add (continuous_id.smul continuous_const))
  intro hi
  exact hi (ray (⨅ t, f t)) trivial
    (((hc.tendsto _).comp (tendsto_atBot_ciInf hm hb)).congr
      fun t : s ↦ ray_leftInverse (γ t))

/-- The empty set satisfies even unique crossing on every inextendible timelike curve. -/
theorem isCauchyHypersurface_empty : future.IsCauchyHypersurface ∅ :=
  future.isCauchyHypersurface_empty_iff.2 fun _ _ h hp ↦
    (not_isPastInextendibleOn h.isCausalCurveOn hp).elim

/-- The identity ray has no future endpoint. -/
theorem isFutureInextendibleOn_ray : IsFutureInextendibleOn ray (Ici 0) := by
  intro p _ hp
  have hc : Continuous (fun x : H ↦ x.val 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (𝓡∂ 1).continuous
  have he := (hc.continuousAt.tendsto.comp hp).eventually (gt_mem_nhds (lt_add_one (p.val 0)))
  obtain ⟨u, hu, hlt⟩ := ((eventually_ge_atTop (⟨p.val 0 + 1,
    add_nonneg p.2 zero_le_one⟩ : Ici (0 : ℝ))).and he).exists
  have h : (ray u).val 0 < p.val 0 + 1 := hlt
  rw [ray_val u.2] at h
  exact h.not_ge hu

/-- The missing `hr` of `eventually_mem_chronoFuture_of_forall_exists` fails everywhere. -/
theorem not_exists_past_ray :
    ¬ ∃ u ∈ Ici (0 : ℝ), ∃ r : ℝ → H, r 0 = ray u ∧ future.IsTimelikeCurveOn r (Iic 0) ∧
      IsPastInextendibleOn r (Iic 0) := by
  rintro ⟨_, _, _, _, h, hp⟩
  exact not_isPastInextendibleOn h.isCausalCurveOn hp

/-- The missing `hpast` of `IsCauchyHypersurface.eventually_mem_chronoFuture` fails at zero. -/
theorem chronoPast_zero : future.chronoPast {0} = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨γ, hγ, rfl, h1⟩ := future.mem_chronoPast_singleton.1 hp
  have ht : (γ 0).val 0 < (γ 1).val 0 := strictMonoOn_time hγ.isCausalCurveOn
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  rw [h1] at ht
  exact (γ 0).2.not_gt ht

/-- With the empty Cauchy hypersurface and the plain cone above, both crossing conclusions
fail on the same future-inextendible ray. Only `hr`, respectively `hpast`, is dropped. -/
theorem not_eventually_mem_chronoFuture :
    ¬ ∀ᶠ t : Ici (0 : ℝ) in atTop, ray t ∈ future.chronoFuture ∅ := by
  intro h
  obtain ⟨_, _, hp, _⟩ := h.exists
  exact hp

/-- The full timelike crossing premise of `eventually_mem_chronoFuture_of_forall_exists`
holds vacuously. -/
theorem forall_exists_empty :
    ∀ γ : ℝ → H, ∀ s : Set ℝ, future.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ (∅ : Set H) :=
  fun γ s h hp hf ↦ (isCauchyHypersurface_empty γ s h hp hf).exists

end Counterexample.CauchyHalfLine
