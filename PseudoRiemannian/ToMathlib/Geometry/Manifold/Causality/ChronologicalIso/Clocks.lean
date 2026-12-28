/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Web
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Position

/-!
# Reading coordinates from intersections of light cones

Use a symmetric function σ of two events, zero at null separation. At a point q of
the cone of p, take n − 1 more cones through q. Their intersection near q is a
curve L, parametrized by σ(·,p). The cone of x near p meets L at L(u(x)). The
differential of u is just minus the first partial of σ at (p,q).

This version of the clock construction needs no uniqueness theorem for null
geodesics. The curves and the readings on them are preserved up to continuous
injective reparametrization by any homeomorphism preserving null separation.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Set Filter Topology Module
open scoped ContDiff

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type u} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {k d : ℕ} {σ : W → W → ℝ} {U : Set W} {p q : W}

/-- The first partial of the signed squared interval. -/
noncomputable def normal (σ : W → W → ℝ) (p q : W) : W →L[ℝ] ℝ :=
  fderiv ℝ (fun x => σ x q) p

/-- The punctured cone. -/
abbrev Cone (σ : W → W → ℝ) (U : Set W) (p : W) := {q : W // q ∈ U ∧ σ p q = 0 ∧ p ≠ q}

structure Cones (k : ℕ) (σ : W → W → ℝ) (U : Set W) : Prop where
  degree : 2 ≤ k
  isOpen : IsOpen U
  diag : ∀ x ∈ U, σ x x = 0
  symm : ∀ x ∈ U, ∀ y ∈ U, σ x y = σ y x
  regular : ∀ x ∈ U, ∀ y ∈ U, ContDiffAt ℝ k (Function.uncurry σ) (x, y)
  nonzero : ∀ x ∈ U, ∀ y ∈ U, normal σ x y ≠ 0 ↔ x ≠ y
  generic : ∀ x ∈ U, Generic fun y : Cone σ U x => normal σ x y

theorem dual_dim : finrank ℝ (W →L[ℝ] ℝ) = finrank ℝ W := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq]
  exact Subspace.dual_finrank_eq (K := ℝ) (V := W)

theorem proper_span {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (f : Fin m → V) (h : m < finrank ℝ V) : Submodule.span ℝ (range f) ≠ ⊤ := by
  intro e
  have b : finrank ℝ (Submodule.span ℝ (range f)) ≤ m := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) f
  rw [e, finrank_top] at b
  exact h.not_ge b

/-- Complete a prescribed first cone to a coordinate system in both spaces at once. -/
theorem complete_normals {T : Type*} [TopologicalSpace T] {N : T → W} {N' : T → W'}
    (h : Generic N) (h' : Generic N') {t : T} (ht : N t ≠ 0) (ht' : N' t ≠ 0)
    (hd : d + 1 ≤ finrank ℝ W) (hd' : d + 1 ≤ finrank ℝ W') :
    ∃ a : Fin (d + 1) → T, a 0 = t ∧ LinearIndependent ℝ (N ∘ a) ∧ LinearIndependent ℝ (N' ∘ a) := by
  induction d with
  | zero =>
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact ⟨fun _ => t, rfl, linearIndependent_unique_iff.2 ht, linearIndependent_unique_iff.2 ht'⟩
  | succ d ih =>
    obtain ⟨a, ha, l, l'⟩ := ih (by omega) (by omega)
    have : Nonempty T := ⟨t⟩
    have e := h _ (proper_span (N ∘ a) hd)
    have e' := h' _ (proper_span (N' ∘ a) hd')
    obtain ⟨b, hb, hb'⟩ := (e.2.inter_of_isOpen_left e'.2 e.1).nonempty
    let c : Fin (d + 1 + 1) → T := Fin.snoc a b
    have init : ∀ {Z : Type u} (f : T → Z), Fin.init (f ∘ c) = f ∘ a := by
      intro Z f
      ext i
      simp [Fin.init, c]
    refine ⟨c, ?_, ?_, ?_⟩
    · exact (Fin.snoc_castSucc (α := fun _ => T) b a 0).trans ha
    · rw [linearIndependent_finSucc', init, Function.comp_apply, show c (Fin.last _) = b from Fin.snoc_last ..]
      exact ⟨l, hb⟩
    · rw [linearIndependent_finSucc', init, Function.comp_apply, show c (Fin.last _) = b from Fin.snoc_last ..]
      exact ⟨l', hb'⟩

omit [FiniteDimensional ℝ W] in
theorem Cones.partial (C : Cones k σ U) (hp : p ∈ U) (hq : q ∈ U) :
    ContDiffAt ℝ k (fun x => σ x q) p :=
  ContDiffAt.comp (g := Function.uncurry σ) (f := fun x => (x, q)) p (C.regular _ hp _ hq)
    (contDiffAt_id.prodMk contDiffAt_const)

omit [FiniteDimensional ℝ W] in
theorem Cones.deg_ne (C : Cones k σ U) : (k : ℕ∞ω) ≠ 0 := by
  have := C.degree
  exact_mod_cast (by omega : k ≠ 0)

/-- Local curve obtained by fixing all but the zeroth cone equation. -/
structure Axis (k : ℕ) (σ : W → W → ℝ) (a : Fin (d + 1) → W) (q : W) (L : ℝ → W) : Prop where
  zero : L 0 = q
  smooth : ContDiffAt ℝ k L 0
  param : ∀ᶠ s in 𝓝 (0 : ℝ), σ (L s) (a 0) = s
  onCone : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ≠ 0, σ (L s) (a i) = 0
  unique : ∀ᶠ y in 𝓝 q, (∀ i ≠ 0, σ y (a i) = 0) → L (σ y (a 0)) = y

theorem Cones.axis (C : Cones k σ U) (hn : finrank ℝ W = d + 1) (hq : q ∈ U)
    {a : Fin (d + 1) → W} (ha : ∀ i, a i ∈ U) (hz : ∀ i, σ q (a i) = 0)
    (hli : LinearIndependent ℝ (fun i => normal σ q (a i))) :
    ∃ L, Axis k σ a q L := by
  let F (x : W) (i : Fin (d + 1)) := σ x (a i)
  have hF : ContDiffAt ℝ k F q := contDiffAt_pi.2 fun i => C.partial hq (ha i)
  let D : W →L[ℝ] (Fin (d + 1) → ℝ) := .pi fun i => normal σ q (a i)
  have hinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun w hw => by
    refine eq_zero_of_linearIndepOn (a := fun i => normal σ q (a i)) (s := Finset.univ)
      (by simp [hn]) (hli.linearIndepOn _) fun i _ => congrFun hw i
  let A := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hinj (by simp [hn])).toContinuousLinearEquiv
  have hA : HasFDerivAt F (A : W →L[ℝ] (Fin (d + 1) → ℝ)) q :=
    hasFDerivAt_pi.2 fun i => ((C.partial hq (ha i)).differentiableAt C.deg_ne).hasFDerivAt
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let e := hF.toOpenPartialHomeomorph _ hA C.deg_ne
  have he : q ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hA C.deg_ne
  have he0 : e q = 0 := funext hz
  have hs : ContDiffAt ℝ k e.symm (e q) := hF.to_localInverse hA C.deg_ne
  have ht := e.map_source he
  have he' := e.left_inv he
  rw [he0] at ht hs he'
  let B : ℝ →L[ℝ] (Fin (d + 1) → ℝ) := .single ℝ (fun _ : Fin (d + 1) => ℝ) 0
  have hB : ∀ t, B t = Pi.single 0 t := fun _ => rfl
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), e (e.symm (B t)) = B t := by
    filter_upwards [(B.continuous.tendsto' 0 0 (map_zero B)).eventually (e.open_target.eventually_mem ht)]
      with t h using e.right_inv h
  refine ⟨e.symm ∘ B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, map_zero, he']
  · exact ContDiffAt.comp (g := e.symm) (f := B) 0 (by rw [map_zero]; exact hs) B.contDiff.contDiffAt
  · filter_upwards [hb] with t h
    exact (congrFun h 0).trans (by simp [hB])
  · filter_upwards [hb] with t h i hi
    exact (congrFun h i).trans (by simp [hB, hi])
  · filter_upwards [e.open_source.eventually_mem he] with y hy hy'
    have eq : B (σ y (a 0)) = e y := by
      ext i
      rw [hB]
      change (Pi.single 0 (σ y (a 0)) : Fin (d + 1) → ℝ) i = σ y (a i)
      by_cases h : i = 0
      · simp [h]
      · rw [Pi.single_eq_of_ne h, hy' i h]
    rw [Function.comp_apply, eq, e.left_inv hy]

variable {a : Fin (d + 1) → W} {L : ℝ → W}

/-- The reading of the clock defined by L. Its derivative does not depend on
the auxiliary points used to choose L. -/
theorem Cones.clock (C : Cones k σ U) (hp : p ∈ U) (hq : q ∈ U) (h : σ p q = 0)
    (ha : a 0 = p) (A : Axis k σ a q L) :
    ∃ u : W → ℝ, ContDiffAt ℝ k u p ∧ u p = 0 ∧ fderiv ℝ u p = -normal σ p q ∧
      ∀ᶠ z in 𝓝 (p, (0 : ℝ)), σ z.1 (L z.2) = 0 ↔ u z.1 = z.2 := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let F (z : W × ℝ) := σ z.1 (L z.2)
  have hF : ContDiffAt ℝ k F (p, 0) :=
    ContDiffAt.comp (g := Function.uncurry σ) (f := fun z : W × ℝ => (z.1, L z.2)) _
      (by rw [A.zero]; exact C.regular p hp q hq)
      (contDiffAt_fst.prodMk (ContDiffAt.comp (g := L) _ A.smooth contDiffAt_snd))
  have h0 : F (p, 0) = 0 := by simp only [F, A.zero, h]
  let D := fderiv ℝ F (p, 0)
  have hd : HasFDerivAt F D (p, 0) := (hF.differentiableAt C.deg_ne).hasFDerivAt
  have d₁ : D ∘L .inl ℝ W ℝ = normal σ p q := by
    have hl : HasFDerivAt (𝕜 := ℝ) (fun x : W => (x, (0 : ℝ))) (.inl ℝ W ℝ) p :=
      hasFDerivAt_prodMk_left p (0 : ℝ)
    have h1 := HasFDerivAt.comp (g := F) (f := fun x : W => (x, (0 : ℝ))) p hd hl
    simpa only [Function.comp_def, F, A.zero, normal] using h1.fderiv.symm
  have d₂ : D ∘L .inr ℝ W ℝ = .id ℝ ℝ := by
    have hr : HasFDerivAt (𝕜 := ℝ) (fun t : ℝ => (p, t)) (.inr ℝ W ℝ) 0 :=
      hasFDerivAt_prodMk_right p (0 : ℝ)
    have h2 := HasFDerivAt.comp (g := F) (f := fun t : ℝ => (p, t)) 0 hd hr
    refine (h2.congr_of_eventuallyEq (f₁ := id) ?_).unique (hasFDerivAt_id (𝕜 := ℝ) 0)
    filter_upwards [A.param, A.smooth.continuousAt.eventually (C.isOpen.eventually_mem
      (show L 0 ∈ U by rw [A.zero]; exact hq))] with t ht ht'
    rw [ha] at ht
    exact (ht.symm.trans (C.symm _ ht' _ hp))
  have hi : (D ∘L .inr ℝ W ℝ).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ ℝ, d₂.symm⟩
  let u := hF.implicitFunction C.deg_ne hi
  have hu : ContDiffAt ℝ k u p := hF.contDiffAt_implicitFunction C.deg_ne hi
  have hu0 : u p = 0 := hF.implicitFunction_apply_self C.deg_ne hi
  refine ⟨u, hu, hu0, ?_, ?_⟩
  · have h1 : HasFDerivAt F D (id p, u p) := by rw [hu0]; exact hd
    have h2 := h1.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hu.differentiableAt C.deg_ne).hasFDerivAt)
    have h3 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] F ∘ (fun x => (id x, u x)) := by
      filter_upwards [hF.eventually_apply_implicitFunction C.deg_ne hi] with x hx using (hx.trans h0).symm
    have h4 := (h2.congr_of_eventuallyEq h3).unique (hasFDerivAt_const 0 p)
    ext v
    have e : D (v, fderiv ℝ u p v) = 0 := DFunLike.congr_fun h4 v
    rw [show (v, fderiv ℝ u p v) = (v, (0 : ℝ)) + (0, fderiv ℝ u p v) by simp, map_add,
      show D (v, 0) = normal σ p q v from DFunLike.congr_fun d₁ v,
      show D (0, fderiv ℝ u p v) = fderiv ℝ u p v from DFunLike.congr_fun d₂ _] at e
    exact eq_neg_of_add_eq_zero_right e
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction C.deg_ne hi] with z hz
    rw [h0] at hz
    exact hz

end PseudoRiemannian.ChronologicalIso
