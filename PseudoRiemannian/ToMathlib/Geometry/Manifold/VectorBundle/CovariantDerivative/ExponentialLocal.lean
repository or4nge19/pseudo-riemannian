/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.InverseFunctionTheorem

/-!
# The exponential map near the diagonal

At the zero vector over `p`, the differential of the exponential map `TM → M` of a connection is
`(u, v) ↦ u + v` in the chart of `TM` at `p`. Hence `v ↦ (π v, exp v)` is a local diffeomorphism
at every zero vector, and a single partial diffeomorphism inverts it on `U × U` for a
neighbourhood `U` of `p`, sending the diagonal to the zero section. Only a `C^n` connection on
the tangent bundle (`1 ≤ n`) of a `C^{n+2}` boundaryless Hausdorff manifold is used, with no
metric, torsion or completeness condition.

## Main statements

* `CovariantDerivative.mfderiv_exp_zeroSection`: the differential at the zero section.
* `CovariantDerivative.isLocalDiffeomorphAt_proj_exp`: `v ↦ (π v, exp v)` is a local
  diffeomorphism at every zero vector.
* `CovariantDerivative.exists_partialDiffeomorph_proj_exp`: its local inverse on `U × U`.
-/

open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]

namespace CovariantDerivative

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

section Differential

variable [IsManifold I 3 M] [cov.ContMDiffCovariantDerivative 1]

/-- At the zero vector over `p`, the differential of the exponential map is `(u, v) ↦ u + v`:
moving the foot point and moving the initial velocity both contribute the identity. -/
theorem mfderiv_exp_zeroSection (p : M) (u v : E) :
    mfderiv I.tangent I cov.exp ⟨p, 0⟩ (u, v) = u + v := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by norm_num; infer_instance
  obtain ⟨W, hW, hpW, -, hexp⟩ := cov.exists_contMDiffOn_exp (n := 1) le_rfl p
  have hd : MDifferentiableAt I.tangent I cov.exp ⟨p, 0⟩ :=
    (hexp.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt one_ne_zero
  let L : (E × E) →L[ℝ] E := mfderiv I.tangent I cov.exp ⟨p, 0⟩
  change L (u, v) = u + v
  have hz := Bundle.mdifferentiableAt_zeroSection (IB := I) (F := E) ℝ (TangentSpace I : M → Type _)
    (x := p)
  have hzm (w : E) : mfderiv I I.tangent (zeroSection E (TangentSpace I)) p w = (w, 0) := by
    refine (Bundle.mfderiv_totalSpace hz (show TangentSpace I p from w)).trans ?_
    have he : (fun q ↦ (trivializationAt E (TangentSpace I) p ⟨q, 0⟩).2) =ᶠ[𝓝 p]
        (fun _ : M ↦ (0 : E)) := by
      filter_upwards [(trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) p)] with q hq
      exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) p).zeroSection ℝ hq)
    change (mfderiv I I id p w, mfderiv I 𝓘(ℝ, E)
      (fun q ↦ (trivializationAt E (TangentSpace I) p ⟨q, 0⟩).2) p w) = (w, 0)
    have hread : mfderiv I 𝓘(ℝ, E)
        (fun q ↦ (trivializationAt E (TangentSpace I) p ⟨q, 0⟩).2) p = 0 :=
      he.mfderiv_eq.trans (mfderiv_const (c := (0 : E)))
    exact Prod.ext (congrArg (fun K ↦ K (show TangentSpace I p from w))
      (mfderiv_id (I := I) (x := p)))
      (congrArg (fun K ↦ K (show TangentSpace I p from w)) hread)
  have hbase (w : E) : L (w, 0) = w := by
    have h := mfderiv_comp p hd hz
    have he : cov.exp ∘ zeroSection E (TangentSpace I) = id := funext cov.exp_zero
    rw [he, mfderiv_id] at h
    have hh := congrArg (fun L ↦ L w) h
    change w = L (mfderiv I I.tangent (zeroSection E (TangentSpace I)) p w) at hh
    exact (hh.trans (congrArg L (hzm w))).symm
  have hm : MDifferentiableAt 𝓘(ℝ, E) I.tangent
      (fun w : E ↦ (⟨p, w⟩ : TangentBundle I M)) 0 := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_const, ?_⟩
    have he : (fun w : E ↦ (trivializationAt E (TangentSpace I) p ⟨p, w⟩).2) = id :=
      funext (TangentBundle.trivializationAt_mk_self_snd (I := I) p)
    exact he ▸ mdifferentiableAt_id
  have hmm (w : E) : mfderiv 𝓘(ℝ, E) I.tangent
      (fun v : E ↦ (⟨p, v⟩ : TangentBundle I M)) 0 w = (0, w) := by
    refine (Bundle.mfderiv_totalSpace hm w).trans ?_
    have he : (fun w : E ↦ (trivializationAt E (TangentSpace I) p ⟨p, w⟩).2) = id :=
      funext (TangentBundle.trivializationAt_mk_self_snd (I := I) p)
    change (mfderiv 𝓘(ℝ, E) I (fun _ : E ↦ p) 0 w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun v : E ↦ (trivializationAt E (TangentSpace I) p ⟨p, v⟩).2) 0 w) = (0, w)
    rw [he, mfderiv_const, mfderiv_id]
    rfl
  have hvert (w : E) : L (0, w) = w := by
    have h := mfderiv_comp (0 : E) hd hm
    have hh := congrArg (fun L ↦ L w) h
    have he := (cov.hasMFDerivAt_exp_zero p).mfderiv
    change (mfderiv 𝓘(ℝ, E) I (fun v : E ↦ cov.exp ⟨p, v⟩) 0) w = _ at hh
    rw [he] at hh
    change w = L (mfderiv 𝓘(ℝ, E) I.tangent
      (fun v : E ↦ (⟨p, v⟩ : TangentBundle I M)) 0 w) at hh
    exact (hh.trans (congrArg L (hmm w))).symm
  have hsum : (u, v) = (u, 0) + (0, v) := by simp
  rw [hsum, map_add, hbase, hvert]

end Differential

/-- The map `v ↦ (π v, exp v)` is a local diffeomorphism at every zero vector. -/
theorem isLocalDiffeomorphAt_proj_exp {n : ℕ∞} [IsManifold I (n + 2) M]
    [cov.ContMDiffCovariantDerivative n] (hn : 1 ≤ n) (p : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
      (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, 0⟩ := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  have : IsManifold I 3 M := IsManifold.of_le (n := n + 2)
    (calc
      (3 : ℕ∞ω) = 1 + 2 := by norm_num
      _ ≤ n + 2 := by simpa [add_comm] using add_le_add_right hn1 2)
  have : IsManifold I n M := IsManifold.of_le (n := n + 2) le_self_add
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (show (1 : ℕ∞ω) ≤ 2 by norm_num) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : cov.ContMDiffCovariantDerivative 1 :=
    ContMDiffCovariantDerivative.of_le cov hn1 (by simp)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨W, hW, hpW, -, hexp⟩ := cov.exists_contMDiffOn_exp hn p
  have hd := (hexp.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt hn0
  let e : (E × E) ≃L[ℝ] (E × E) := {
    toFun := fun z ↦ (z.1, z.1 + z.2)
    invFun := fun z ↦ (z.1, z.2 - z.1)
    left_inv := fun z ↦ by simp
    right_inv := fun z ↦ by simp
    map_add' := fun z w ↦ Prod.ext rfl (add_add_add_comm _ _ _ _)
    map_smul' := fun t z ↦ by simp [smul_add]
    continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
    continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  have he : (e : (E × E) →L[ℝ] (E × E)) =
      mfderiv I.tangent (I.prod I)
        (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, 0⟩ := by
    have hp := Bundle.mdifferentiableAt_proj (IB := I) (TangentSpace I : M → Type _)
      (p := (⟨p, 0⟩ : TangentBundle I M))
    rw [mfderiv_prodMk hp hd, Bundle.mfderiv_proj]
    apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext rfl (cov.mfderiv_exp_zeroSection p z.1 z.2).symm
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv' BoundarylessManifold.isInteriorPoint
    hW hpW ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffOn.prodMk hexp)
    ⟨e, he⟩ hn0

/-- A partial diffeomorphism `Φ` agreeing with `v ↦ (π v, exp v)` on its source, whose target
contains `U × U` for a neighbourhood `U` of `p`, and whose inverse sends the diagonal to the zero
section. Its source lies in `expDomain`, so the junk value of `exp` does not occur. -/
theorem exists_partialDiffeomorph_proj_exp {n : ℕ∞} [IsManifold I (n + 2) M]
    [cov.ContMDiffCovariantDerivative n] (hn : 1 ≤ n) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n,
        (⟨p, 0⟩ : TangentBundle I M) ∈ Φ.source ∧ Φ.source ⊆ cov.expDomain ∧
        U ×ˢ U ⊆ Φ.target ∧
        EqOn (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) Φ Φ.source ∧
        ∀ q ∈ U, Φ.symm (q, q) = (⟨q, 0⟩ : TangentBundle I M) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 3 M := IsManifold.of_le (n := n + 2)
    (calc
      (3 : ℕ∞ω) = 1 + 2 := by norm_num
      _ ≤ n + 2 := by simpa [add_comm] using add_le_add_right hn1 2)
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (show (1 : ℕ∞ω) ≤ 2 by norm_num) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : cov.ContMDiffCovariantDerivative 1 :=
    ContMDiffCovariantDerivative.of_le cov hn1 (by simp)
  obtain ⟨W, hW, hpW, hWD, -⟩ := cov.exists_contMDiffOn_exp hn p
  have h := cov.isLocalDiffeomorphAt_proj_exp hn p
  let L := h.localInverse
  let Φ := L.symm.restrOpen W hW
  have hpΦ : (⟨p, 0⟩ : TangentBundle I M) ∈ Φ.source := ⟨h.localInverse_mem_target, hpW⟩
  have heq : EqOn (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) Φ Φ.source := by
    intro v hv
    have hi := h.localInverse_right_inv (L.symm.map_source hv.1)
    exact (congrArg (fun v : TangentBundle I M ↦ (v.proj, cov.exp v))
      (L.right_inv hv.1)).symm.trans hi
  have hdiag (q : M) : (q, cov.exp ⟨q, 0⟩) = (q, q) :=
    congrArg (Prod.mk q) (cov.exp_zero q)
  have hpT : (p, p) ∈ Φ.target := by
    exact ((heq hpΦ).symm.trans (hdiag p)) ▸ Φ.map_source hpΦ
  obtain ⟨U₁, U₂, hU₁, hp₁, hU₂, hp₂, hUT⟩ :=
    mem_nhds_prod_iff'.mp (Φ.open_target.mem_nhds hpT)
  let Z := zeroSection E (TangentSpace I) ⁻¹' Φ.source
  have hZ : IsOpen Z := Φ.open_source.preimage (Bundle.Trivialization.continuous_zeroSection ℝ)
  refine ⟨U₁ ∩ U₂ ∩ Z, (hU₁.inter hU₂).inter hZ, ⟨⟨hp₁, hp₂⟩, hpΦ⟩,
    Φ, hpΦ, fun v hv ↦ hWD hv.2, fun z hz ↦ hUT ⟨hz.1.1.1, hz.2.1.2⟩, heq, ?_⟩
  intro q hq
  have hqΦ : (⟨q, 0⟩ : TangentBundle I M) ∈ Φ.source := hq.2
  have he : Φ ⟨q, 0⟩ = (q, q) := (heq hqΦ).symm.trans (hdiag q)
  exact (congrArg Φ.symm he).symm.trans (Φ.left_inv hqΦ)

end CovariantDerivative
