/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LimitCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# The causal ladder

The rungs of the causal ladder of a cone structure and the inclusions between them, with
O'Neill's Lemma 14.10 and the two forms of global hyperbolicity.

A cone structure is *chronological* when no point satisfies `p ≪ p` and *causal* when there is no
closed causal curve (O'Neill, p. 407), equivalently when `J` is antisymmetric. It is *future
distinguishing* when `p ↦ I⁺(p)` is injective, *reflecting* when `I⁺(q) ⊆ I⁺(p)` iff
`I⁻(p) ⊆ I⁻(q)`, *causally continuous* when distinguishing and reflecting, *stably causal* when
some strictly wider continuous cone structure is causal, *causally simple* when causal with `J`
closed, and *globally hyperbolic* when causal with compact diamonds (Bernal–Sánchez). The last two
are Mathlib's order-topology classes on the causal order: `J` closed is `OrderClosedTopology`, and
compact diamonds are `CompactIccSpace`.

Global hyperbolicity in this sense is O'Neill's (strong causality and compact diamonds,
`isGloballyHyperbolic_iff_oneill`). Compact diamonds already close `J`, and closed `J` with
causality gives strong causality through a compactness argument on a barrier around the point:
no causal curve with ends near `p` may cross a compact set avoiding `p`. Neither step uses push-up
or limit curves.

The rungs are defined in `Causality/Defs.lean`.

## Main statements

* `ConeStructure.isCausal_iff_antisymm`: causality is antisymmetry of `J`.
* `ConeStructure.not_isChronological_of_compactSpace`: O'Neill, Lemma 14.10, for every cone
  structure whose points have nonempty chronological pasts; `not_isChronological_of_boundaryless`
  is O'Neill's setting. On a manifold with boundary the hypothesis is forced.
* `ConeStructure.isClosed_causalLE_of_isCompact_diamond`,
  `ConeStructure.IsGloballyHyperbolic.isClosed_causalLE`: compact diamonds close `J` (O'Neill,
  Lemma 14.22, which assumes strong causality and a smooth metric).
* `ConeStructure.IsCausal.exists_nhds_not_causalLE`: with `J` closed, no causal curve with ends
  near `p` meets a given compact set avoiding `p`.
* `ConeStructure.isGloballyHyperbolic_iff_oneill`: Bernal–Sánchez, causal with compact diamonds
  is O'Neill's strongly causal with compact diamonds;
  `ConeStructure.isGloballyHyperbolic_iff_isGloballyHyperbolicOn_univ` is Definition 14.20 at
  `X = M`.
* The ladder: `ConeStructure.IsCausal.isChronological`,
  `ConeStructure.IsFutureDistinguishing.isCausal`,
  `ConeStructure.IsStronglyCausalOn.isDistinguishing`, `ConeStructure.IsStablyCausal.isCausal`,
  `ConeStructure.IsCausallySimple.isCausallyContinuous`,
  `ConeStructure.IsCausallySimple.isStronglyCausalOn`,
  `ConeStructure.IsGloballyHyperbolic.isCausallySimple`.
* `ConeStructure.isCausallySimple_iff_isClosed_causalFuture`: closed `J` is closed `J⁺(p)` and
  `J⁻(p)`, Mathlib's `ClosedIciTopology` and `ClosedIicTopology`.

The hypotheses are forced, by compiled witnesses (`Counterexample.CausalLadder`). The accumulation
hypotheses `p ∈ cl I^±(p)`, which hold at the interior points of a proper cone structure
(`ConeStructure.IsProper.mem_closure_chronoFuture`), by cone structures without timelike vectors:
a ray blocked along a line has compact diamonds and `J` not closed, and a ray is globally
hyperbolic and not distinguishing. Causality, in global hyperbolicity and causal simplicity, by the
rotation of `ℂ`, with closed `J`, circles as diamonds, and closed causal curves. Push-up, in
`IsFutureDistinguishing.isCausal`, by a cone structure widened along a triangle: distinguishing,
chronological and not causal. The nonempty chronological pasts of Lemma 14.10 by the empty cone
structures of `[0, 1]` and of the circle. The strict inclusions chronological ⊋ causal ⊋
distinguishing and causally simple ⊋ globally hyperbolic have compiled witnesses there too.

Beats O'Neill (smooth metrics) by holding for every cone structure, at any regularity, on
manifolds with corners, with exact accumulation hypotheses in place of a smooth metric; beats
PaperLib (global hyperbolicity only, with the signature in the definition) and the TauCeti
roadmap (statements only) by the ladder with its inclusions.

## TODO

Two inclusions of the ladder are not proved here:
* stably causal ⇒ strongly causal: for `C.Narrower C'` with `C'` continuous, the closure of `J`
  of `C` lies in `J` of `C'` (Minguzzi), which with the barrier argument of
  `IsCausal.exists_nhds_not_causalLE` gives
  `C.IsStablyCausal → C.IsStronglyCausalOn univ` for closed `C`;
* causally continuous ⇒ stably causal (Hawking–Sachs), through volume time functions.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  pp. 407–412: the chronology and causality conditions, Lemma 14.10, Definition 14.11, the
  definition of global hyperbolicity before Definition 14.20, Lemma 14.22.
* A. N. Bernal, M. Sánchez, *Globally hyperbolic spacetimes can be defined as 'causal' instead of
  'strongly causal'*, Classical Quantum Gravity 24 (2007), arXiv:gr-qc/0611138.
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494 (stable causality and the ladder for cone structures).
* E. Minguzzi, M. Sánchez, *The causal hierarchy of spacetimes*, in *Recent developments in
  pseudo-Riemannian geometry*, EMS (2008), arXiv:gr-qc/0609119.
-/

@[expose] public section

open Set Filter
open scoped Topology Manifold

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M) {p q r : M}

/-! ### Causal curves and the relations -/

section Implicit

variable {C}

/-- A causal curve on `[a, b]` relates its start, each of its points and its end by `J`. -/
theorem IsCausalCurveOn.causalLE_of_mem {γ : ℝ → M} {a b t : ℝ}
    (hγ : C.IsCausalCurveOn γ (Icc a b)) (ht : t ∈ Icc a b) :
    C.CausalLE (γ a) (γ t) ∧ C.CausalLE (γ t) (γ b) := by
  refine ⟨?_, ?_⟩
  · rcases ht.1.eq_or_lt with rfl | hat
    · exact C.causalLE_refl _
    · exact (causalPrec_of_isCausalCurveOn (hγ.mono (Icc_subset_Icc_right ht.2) ordConnected_Icc)
        hat).causalLE
  · rcases ht.2.eq_or_lt with rfl | htb
    · exact C.causalLE_refl _
    · exact (causalPrec_of_isCausalCurveOn (hγ.mono (Icc_subset_Icc_left ht.1) ordConnected_Icc)
        htb).causalLE

/-- Two causal curves concatenate to a causal curve on `[0, 2]` through the common point at `1`. -/
theorem CausalPrec.exists_isCausalCurveOn_Icc (hpq : C.CausalPrec p q) (hqr : C.CausalPrec q r) :
    ∃ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 2) ∧ γ 0 = p ∧ γ 1 = q ∧ γ 2 = r := by
  obtain ⟨γ₁, h₁, rfl, hq₁⟩ := hpq
  obtain ⟨γ₂, h₂, hq₂, rfl⟩ := hqr
  have c₂ := h₂.comp_mul_add_of_pos one_pos (-1)
  have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' Icc 0 1 = Icc 1 2 := by
    rw [preimage_mul_add_Icc one_pos]
    norm_num
  rw [e] at c₂
  refine ⟨fun t ↦ if t ≤ 1 then γ₁ t else γ₂ (1 * t + -1),
    (h₁.congr fun t ht ↦ (ite_eq_left ht.2).symm).union_Icc (c₂.congr fun t ht ↦ ?_), ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | h
    · norm_num [hq₁, hq₂]
    · simp only [ite_eq_right (not_le.2 h)]
  · norm_num
  · norm_num [hq₁]
  · norm_num

/-- **Strong causality through `J`**: at `p`, every neighbourhood `U` contains a neighbourhood `V`
such that `x ≤ y ≤ z` with `x, z ∈ V` puts `y` in `U`. -/
theorem isStronglyCausalAt_iff_causalLE : C.IsStronglyCausalAt p ↔ ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ x ∈ V, ∀ y, ∀ z ∈ V, C.CausalLE x y → C.CausalLE y z → y ∈ U := by
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hγ⟩ := isStronglyCausalAt_iff_forall_Icc.1 h U hU
    refine ⟨V, hV, hVU, fun x hx y z hz hxy hyz ↦ ?_⟩
    rcases C.causalLE_iff.1 hxy with rfl | hxy
    · exact hVU hx
    rcases C.causalLE_iff.1 hyz with rfl | hyz
    · exact hVU hz
    obtain ⟨γ, hγ', h0, h1, h2⟩ := hxy.exists_isCausalCurveOn_Icc hyz
    rw [← h1]
    exact hγ γ 0 2 hγ' (h0 ▸ hx) (h2 ▸ hz) ⟨zero_le_one, one_le_two⟩
  · obtain ⟨V, hV, hVU, hrel⟩ := h U hU
    refine ⟨V, hV, hVU, fun γ hγ h0 h1 t ht ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
    exact hrel _ h0 _ _ h1 h₁ h₂

end Implicit

/-! ### Causality -/

theorem isCausal_iff : C.IsCausal ↔ ∀ p, ¬ C.CausalPrec p p :=
  Iff.rfl

/-- Causality is antisymmetry of `J`: a closed causal curve passes through a second point, since
causal curves do not pause. -/
theorem isCausal_iff_antisymm :
    C.IsCausal ↔ ∀ ⦃p q⦄, C.CausalLE p q → C.CausalLE q p → p = q := by
  refine ⟨fun h p q hpq hqp ↦ ?_, fun h p ⟨γ, hγ, h0, h1⟩ ↦ ?_⟩
  · rcases C.causalLE_iff.1 hpq with rfl | hpq
    · rfl
    rcases C.causalLE_iff.1 hqp with rfl | hqp
    · rfl
    exact (h p (hpq.trans hqp)).elim
  · obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
    obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
    rw [h1, ← h0] at h₂
    exact hne (h h₁ h₂).symm

section Implicit

variable {C}

theorem IsCausal.antisymm (h : C.IsCausal) (hpq : C.CausalLE p q) (hqp : C.CausalLE q p) : p = q :=
  C.isCausal_iff_antisymm.1 h hpq hqp

/-- In a causal cone structure the diamond of a point with itself is the point. -/
theorem IsCausal.diamond_self (h : C.IsCausal) (p : M) : C.diamond p p = {p} := by
  ext r
  rw [mem_diamond, mem_singleton_iff]
  exact ⟨fun hr ↦ (h.antisymm hr.1 hr.2).symm,
    fun hr ↦ hr ▸ ⟨C.causalLE_refl _, C.causalLE_refl _⟩⟩

/-- Causality passes to narrower cones. -/
theorem IsCausal.mono_cone {C' : ConeStructure I M} (h : C'.IsCausal) (hC : C ≤ C') :
    C.IsCausal :=
  fun p hp ↦ h p (hp.mono_cone hC)

/-- The restriction of a causal cone structure to an open subset is causal. -/
theorem IsCausal.restrict (h : C.IsCausal) (U : TopologicalSpace.Opens M) :
    (C.restrict U).IsCausal :=
  fun _ hp ↦ h _ hp.of_restrict

end Implicit

@[simp]
theorem isCausal_reverse_iff : C.reverse.IsCausal ↔ C.IsCausal :=
  forall_congr' fun _ ↦ not_congr C.reverse_causalPrec_iff

/-- The empty cone structure is causal. -/
theorem isCausal_bot : (⊥ : ConeStructure I M).IsCausal :=
  fun _ ↦ not_causalPrec_bot

/-! ### The causal order and closed `J` -/

theorem isCompact_preimage_toCausalOrder {s : Set C.CausalOrder} :
    IsCompact (C.toCausalOrder ⁻¹' s) ↔ IsCompact s :=
  Iff.rfl

theorem isClosed_preimage_toCausalOrder {s : Set C.CausalOrder} :
    IsClosed (C.toCausalOrder ⁻¹' s) ↔ IsClosed s :=
  Iff.rfl

/-- `J` is closed iff the causal order has Mathlib's `OrderClosedTopology`. -/
theorem orderClosedTopology_iff :
    OrderClosedTopology C.CausalOrder ↔ IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  ⟨fun h ↦ h.isClosed_le', fun h ↦ ⟨h⟩⟩

/-- The sections `J⁺(p)` are closed iff the causal order has Mathlib's `ClosedIciTopology`. -/
theorem closedIciTopology_iff :
    ClosedIciTopology C.CausalOrder ↔ ∀ p, IsClosed (C.causalFuture {p}) := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · rw [← preimage_Ici, isClosed_preimage_toCausalOrder]
    exact isClosed_Ici
  · rw [← isClosed_preimage_toCausalOrder, ← C.toCausalOrder_ofCausalOrder a, preimage_Ici]
    exact h _

/-- The sections `J⁻(q)` are closed iff the causal order has Mathlib's `ClosedIicTopology`. -/
theorem closedIicTopology_iff :
    ClosedIicTopology C.CausalOrder ↔ ∀ q, IsClosed (C.causalPast {q}) := by
  refine ⟨fun h q ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · rw [← preimage_Iic, isClosed_preimage_toCausalOrder]
    exact isClosed_Iic
  · rw [← isClosed_preimage_toCausalOrder, ← C.toCausalOrder_ofCausalOrder a, preimage_Iic]
    exact h _

/-- Reversal transposes `J`, so it keeps `J` closed. -/
@[simp]
theorem isClosed_reverse_causalLE_iff :
    IsClosed {x : M × M | C.reverse.CausalLE x.1 x.2} ↔
      IsClosed {x : M × M | C.CausalLE x.1 x.2} := by
  have : {x : M × M | C.reverse.CausalLE x.1 x.2} =
      Homeomorph.prodComm M M ⁻¹' {x : M × M | C.CausalLE x.1 x.2} := by
    ext x
    exact C.reverse_causalLE_iff
  rw [this, Homeomorph.isClosed_preimage]

/-! ### Strong causality from closed `J` -/

section Implicit

variable {C}

/-- **The barrier argument.** If `C` is causal and `J` is closed, then for every compact `K` not
containing `p` there is a neighbourhood `V` of `p` such that no `y ∈ K` satisfies `x ≤ y ≤ z`
with `x, z ∈ V`: otherwise `p ≤ y ≤ p` in the limit. -/
theorem IsCausal.exists_nhds_not_causalLE (hC : C.IsCausal)
    (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2}) {K : Set M} (hK : IsCompact K)
    (hp : p ∉ K) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ K, ∀ z ∈ V, ¬ (C.CausalLE x y ∧ C.CausalLE y z) := by
  have key : ∀ y ∈ K, ∀ᶠ w : (M × M) × M in 𝓝 ((p, p), y),
      ¬ (C.CausalLE w.1.1 w.2 ∧ C.CausalLE w.2 w.1.2) := by
    intro y hy
    have hne : ¬ (C.CausalLE p y ∧ C.CausalLE y p) := fun h ↦ hp (hC.antisymm h.1 h.2 ▸ hy)
    rcases not_and_or.1 hne with h | h
    · have hc : Tendsto (fun w : (M × M) × M ↦ (w.1.1, w.2)) (𝓝 ((p, p), y)) (𝓝 (p, y)) :=
        (by fun_prop : Continuous fun w : (M × M) × M ↦ (w.1.1, w.2)).tendsto _
      exact (hc.eventually (hJ.isOpen_compl.mem_nhds h)).mono fun w hw h' ↦ hw h'.1
    · have hc : Tendsto (fun w : (M × M) × M ↦ (w.2, w.1.2)) (𝓝 ((p, p), y)) (𝓝 (y, p)) :=
        (by fun_prop : Continuous fun w : (M × M) × M ↦ (w.2, w.1.2)).tendsto _
      exact (hc.eventually (hJ.isOpen_compl.mem_nhds h)).mono fun w hw h' ↦ hw h'.2
  have h := hK.eventually_forall_of_forall_eventually
    (P := fun (x : M × M) (y : M) ↦ ¬ (C.CausalLE x.1 y ∧ C.CausalLE y x.2)) key
  rw [nhds_prod_eq] at h
  obtain ⟨V, hV, hVV⟩ := eventually_prod_self_iff
    (r := fun x z ↦ ∀ y ∈ K, ¬ (C.CausalLE x y ∧ C.CausalLE y z)).1 h
  exact ⟨V, hV, fun x hx y hy z hz ↦ hVV x hx z hz y hy⟩

/-- **Strong causality implies causality** (O'Neill, p. 408). -/
theorem IsStronglyCausalOn.isCausal (h : C.IsStronglyCausalOn univ) : C.IsCausal := by
  have := I.t1Space M
  rintro p ⟨γ, hγ, h0, h1⟩
  obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
  have hp : p ∈ ({γ t}ᶜ : Set M) := fun h' ↦ hne (h0.trans h').symm
  obtain ⟨V, hV, -, hmaps⟩ := h p (mem_univ p) _ (isOpen_compl_singleton.mem_nhds hp)
  have h0V : γ 0 ∈ V := by
    rw [h0]
    exact mem_of_mem_nhds hV
  have h1V : γ 1 ∈ V := by
    rw [h1]
    exact mem_of_mem_nhds hV
  exact hmaps γ hγ h0V h1V ht rfl

end Implicit

/-! ### Causal simplicity -/

section Implicit

variable {C}


/-- In a causally simple cone structure `J` is closed. -/
theorem IsCausallySimple.isClosed_causalLE (h : C.IsCausallySimple) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  C.orderClosedTopology_iff.1 h.orderClosedTopology

/-- In a causally simple cone structure `J⁺(p)` is closed. -/
theorem IsCausallySimple.isClosed_causalFuture (h : C.IsCausallySimple) (p : M) :
    IsClosed (C.causalFuture {p}) := by
  have : C.causalFuture {p} = (fun q ↦ (p, q)) ⁻¹' {x : M × M | C.CausalLE x.1 x.2} := by
    ext q
    exact C.mem_causalFuture_singleton
  rw [this]
  exact h.isClosed_causalLE.preimage (by fun_prop)

/-- In a causally simple cone structure `J⁻(q)` is closed. -/
theorem IsCausallySimple.isClosed_causalPast (h : C.IsCausallySimple) (q : M) :
    IsClosed (C.causalPast {q}) := by
  have : C.causalPast {q} = (fun p ↦ (p, q)) ⁻¹' {x : M × M | C.CausalLE x.1 x.2} := by
    ext p
    exact C.mem_causalPast_singleton
  rw [this]
  exact h.isClosed_causalLE.preimage (by fun_prop)

/-- **Causally simple ⇒ strongly causal**, on a finite-dimensional Hausdorff manifold: a causal
curve with ends near `p` leaving a compact neighbourhood `K` of `p` crosses `K \ int K`, which
the barrier argument forbids. -/
theorem IsCausallySimple.isStronglyCausalOn [T2Space M] [FiniteDimensional ℝ E]
    (h : C.IsCausallySimple) : C.IsStronglyCausalOn univ := fun p _ U hU ↦ by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  obtain ⟨V, hV, hVK⟩ := h.isCausal.exists_nhds_not_causalLE h.isClosed_causalLE
    (hKc.diff isOpen_interior) fun h' ↦ h'.2 (mem_interior_iff_mem_nhds.2 hK)
  refine ⟨V ∩ interior K, inter_mem hV (interior_mem_nhds.2 hK),
    inter_subset_right.trans (interior_subset.trans hKU), fun γ hγ h0 h1 ↦ ?_⟩
  have hS : γ '' Icc 0 1 ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hs'
    rw [mem_union, not_or, mem_compl_iff, not_not] at hs'
    exact hVK _ h0.1 _ ⟨hs'.2, hs'.1⟩ _ h1.1 (hγ.causalLE_of_mem hs)
  have hsub := (isPreconnected_Icc.image γ hγ.continuousOn).subset_left_of_subset_union
    isOpen_interior hKc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hS
    ⟨γ 0, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), h0.2⟩
  exact fun t ht ↦ hKU (interior_subset (hsub (mem_image_of_mem γ ht)))

end Implicit

/-- Causal simplicity is causality with `J` closed. -/
theorem isCausallySimple_iff :
    C.IsCausallySimple ↔ C.IsCausal ∧ IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  ⟨fun h ↦ ⟨h.isCausal, h.isClosed_causalLE⟩,
    fun h ↦ ⟨h.1, C.orderClosedTopology_iff.2 h.2⟩⟩

@[simp]
theorem isCausallySimple_reverse_iff : C.reverse.IsCausallySimple ↔ C.IsCausallySimple := by
  rw [isCausallySimple_iff, isCausallySimple_iff, isCausal_reverse_iff,
    isClosed_reverse_causalLE_iff]

/-! ### Global hyperbolicity -/

section Implicit

variable {C}

/-- The causal diamonds of a globally hyperbolic cone structure are compact. -/
theorem IsGloballyHyperbolic.isCompact_diamond (h : C.IsGloballyHyperbolic) (p q : M) :
    IsCompact (C.diamond p q) := by
  have := h.compactIccSpace
  rw [← preimage_Icc, isCompact_preimage_toCausalOrder]
  exact isCompact_Icc

end Implicit

/-- Global hyperbolicity is causality with compact diamonds (Bernal–Sánchez). -/
theorem isGloballyHyperbolic_iff :
    C.IsGloballyHyperbolic ↔ C.IsCausal ∧ ∀ p q, IsCompact (C.diamond p q) := by
  refine ⟨fun h ↦ ⟨h.isCausal, h.isCompact_diamond⟩, fun h ↦ ⟨h.1, ⟨fun {a b} ↦ ?_⟩⟩⟩
  have := h.2 (C.ofCausalOrder a) (C.ofCausalOrder b)
  rwa [← preimage_Icc, isCompact_preimage_toCausalOrder, toCausalOrder_ofCausalOrder,
    toCausalOrder_ofCausalOrder] at this

@[simp]
theorem isGloballyHyperbolic_reverse_iff :
    C.reverse.IsGloballyHyperbolic ↔ C.IsGloballyHyperbolic := by
  rw [isGloballyHyperbolic_iff, isGloballyHyperbolic_iff, isCausal_reverse_iff]
  exact and_congr_right' ⟨fun h p q ↦ C.reverse_diamond (p := q) (q := p) ▸ h q p,
    fun h p q ↦ C.reverse_diamond (p := p) (q := q) ▸ h q p⟩

/-- The empty cone structure is globally hyperbolic: its diamonds are points or empty. -/
theorem isGloballyHyperbolic_bot : (⊥ : ConeStructure I M).IsGloballyHyperbolic := by
  refine (isGloballyHyperbolic_iff _).2 ⟨isCausal_bot, fun p q ↦ ?_⟩
  by_cases hpq : p = q
  · rw [hpq, isCausal_bot.diamond_self]
    exact isCompact_singleton
  · rw [(⊥ : ConeStructure I M).diamond_eq_empty_iff.2 fun h ↦ hpq (causalLE_bot_iff.1 h)]
    exact isCompact_empty

/-- O'Neill's Definition 14.20 at `X = M` is strong causality with compact diamonds: the diamonds
of unrelated points are empty, and those of a point with itself are the point. -/
theorem isGloballyHyperbolicOn_univ_iff : C.IsGloballyHyperbolicOn univ ↔
    C.IsStronglyCausalOn univ ∧ ∀ p q, IsCompact (C.diamond p q) := by
  refine ⟨fun h ↦ ⟨h.isStronglyCausalOn, fun p q ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun p _ q _ _ ↦ h.2 p q, fun _ _ _ _ _ ↦ subset_univ _⟩⟩
  by_cases hpq : C.CausalLE p q
  · rcases C.causalLE_iff.1 hpq with rfl | hpq
    · rw [h.isStronglyCausalOn.isCausal.diamond_self]
      exact isCompact_singleton
    · exact h.isCompact_diamond p (mem_univ p) q (mem_univ q) hpq
  · rw [C.diamond_eq_empty_iff.2 hpq]
    exact isCompact_empty

section Manifold

variable [IsManifold I 1 M]

/-! ### Chronology and O'Neill's Lemma 14.10 -/

theorem isChronological_iff : C.IsChronological ↔ ∀ p, ¬ C.ChronoLT p p :=
  Iff.rfl

section Implicit

variable {C}

/-- **Causal ⇒ chronological** (O'Neill, p. 407). -/
theorem IsCausal.isChronological (h : C.IsCausal) : C.IsChronological :=
  fun p hp ↦ h p hp.causalPrec

/-- Chronology passes to narrower cones. -/
theorem IsChronological.mono_cone {C' : ConeStructure I M} (h : C'.IsChronological)
    (hC : C ≤ C') : C.IsChronological :=
  fun p hp ↦ h p (hp.mono_cone hC)

/-- The restriction of a chronological cone structure to an open subset is chronological. -/
theorem IsChronological.restrict (h : C.IsChronological) (U : TopologicalSpace.Opens M) :
    (C.restrict U).IsChronological :=
  fun _ hp ↦ h _ hp.of_restrict

end Implicit

@[simp]
theorem isChronological_reverse_iff : C.reverse.IsChronological ↔ C.IsChronological :=
  forall_congr' fun _ ↦ not_congr C.reverse_chronoLT_iff

/-- The empty cone structure is chronological. -/
theorem isChronological_bot : (⊥ : ConeStructure I M).IsChronological :=
  fun _ ↦ not_chronoLT_bot

/-- **O'Neill, Lemma 14.10.** A nonempty compact manifold whose points all have nonempty
chronological pasts has a closed timelike curve: finitely many `I⁺(p)` cover it, and `≪` has no
minimal element among their vertices. On a manifold with boundary the hypothesis on the pasts is
forced. -/
theorem not_isChronological_of_compactSpace [CompactSpace M] [Nonempty M]
    (hI : ∀ x, (C.chronoPast {x}).Nonempty) : ¬ C.IsChronological := by
  intro hC
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M ↦ C.chronoFuture {p})
    (fun p ↦ C.isOpen_chronoFuture {p}) fun x _ ↦ by
      obtain ⟨p, hp⟩ := hI x
      exact mem_iUnion.2 ⟨p, C.mem_chronoFuture_singleton.2 (C.mem_chronoPast_singleton.1 hp)⟩
  have : IsTrans t fun a b : t ↦ C.ChronoLT a b := ⟨fun _ _ _ ↦ ChronoLT.trans⟩
  have : Std.Irrefl fun a b : t ↦ C.ChronoLT a b := ⟨fun a ↦ hC a⟩
  obtain ⟨p₀, hp₀, -⟩ := mem_iUnion₂.1 (ht (mem_univ (Classical.arbitrary M)))
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl
    fun a b : t ↦ C.ChronoLT a b).has_min univ ⟨⟨p₀, hp₀⟩, mem_univ _⟩
  obtain ⟨p, hp, hpm⟩ := mem_iUnion₂.1 (ht (mem_univ (m : M)))
  exact hm ⟨p, hp⟩ (mem_univ _) (C.mem_chronoFuture_singleton.1 hpm)

/-- O'Neill, Lemma 14.10, with nonempty chronological futures. -/
theorem not_isChronological_of_compactSpace_future [CompactSpace M] [Nonempty M]
    (hI : ∀ x, (C.chronoFuture {x}).Nonempty) : ¬ C.IsChronological := by
  rw [← isChronological_reverse_iff]
  exact C.reverse.not_isChronological_of_compactSpace fun x ↦ by
    rw [reverse_chronoPast]
    exact hI x

/-- **O'Neill, Lemma 14.10**, in O'Neill's setting: a nonempty compact manifold without boundary
with a timelike vector at every point has a closed timelike curve. -/
theorem not_isChronological_of_boundaryless [BoundarylessManifold I M] [CompactSpace M]
    [Nonempty M] (hC : ∀ x, (C.timelike.cone x : Set (TangentSpace I x)).Nonempty) :
    ¬ C.IsChronological :=
  C.not_isChronological_of_compactSpace fun x ↦ closure_nonempty_iff.1
    ⟨x, C.mem_closure_chronoPast_self BoundarylessManifold.isInteriorPoint (hC x)⟩

section Implicit

variable {C}

/-- At every point of a proper cone structure on a manifold without boundary, the chronological
future accumulates. -/
theorem IsProper.mem_closure_chronoFuture [BoundarylessManifold I M] (hC : C.IsProper) (x : M) :
    x ∈ closure (C.chronoFuture {x}) :=
  C.mem_closure_chronoFuture_self BoundarylessManifold.isInteriorPoint (hC.nonempty_timelike x)

/-- At every point of a proper cone structure on a manifold without boundary, the chronological
past accumulates. -/
theorem IsProper.mem_closure_chronoPast [BoundarylessManifold I M] (hC : C.IsProper) (x : M) :
    x ∈ closure (C.chronoPast {x}) :=
  C.mem_closure_chronoPast_self BoundarylessManifold.isInteriorPoint (hC.nonempty_timelike x)

/-- **O'Neill, Lemma 14.10**, for a proper cone structure on a manifold without boundary. -/
theorem IsProper.not_isChronological [BoundarylessManifold I M] [CompactSpace M] [Nonempty M]
    (hC : C.IsProper) : ¬ C.IsChronological :=
  C.not_isChronological_of_boundaryless hC.nonempty_timelike

end Implicit

/-! ### Closedness of `J` -/

/-- If `J⁺(p)` is closed, a point `q` that is a limit of `I⁺(q)` with `I⁺(q) ⊆ I⁺(p)` lies in
`J⁺(p)`. -/
theorem causalLE_of_chronoFuture_subset (hp : IsClosed (C.causalFuture {p}))
    (hq : q ∈ closure (C.chronoFuture {q})) (h : C.chronoFuture {q} ⊆ C.chronoFuture {p}) :
    C.CausalLE p q :=
  C.mem_causalFuture_singleton.1 (hp.closure_subset (closure_mono
    (h.trans (C.chronoFuture_subset_causalFuture _)) hq))

/-- If `J⁻(q)` is closed, a point `p` that is a limit of `I⁻(p)` with `I⁻(p) ⊆ I⁻(q)` lies in
`J⁻(q)`. -/
theorem causalLE_of_chronoPast_subset (hq : IsClosed (C.causalPast {q}))
    (hp : p ∈ closure (C.chronoPast {p})) (h : C.chronoPast {p} ⊆ C.chronoPast {q}) :
    C.CausalLE p q :=
  C.mem_causalPast_singleton.1 (hq.closure_subset (closure_mono
    (h.trans (C.chronoPast_subset_causalPast _)) hp))

/-- **`J` is closed when its sections are**, if every point is a limit of its chronological past:
for `x ≪ p`, `x ≤ q` passes to the limit, and then `p ≤ q` does. -/
theorem isClosed_causalLE_of_isClosed (hJ₁ : ∀ p, IsClosed (C.causalFuture {p}))
    (hJ₂ : ∀ q, IsClosed (C.causalPast {q})) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} := by
  refine isClosed_of_closure_subset fun ⟨p, q⟩ hpq ↦ ?_
  have hx : ∀ x ∈ C.chronoPast {p}, x ∈ C.causalPast {q} := fun x hx ↦ by
    have hxp := C.mem_chronoPast_singleton.1 hx
    have hq : q ∈ closure (C.causalFuture {x}) := mem_closure_iff_nhds.2 fun N hN ↦ by
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hpq _ (prod_mem_nhds
        ((C.isOpen_chronoFuture {x}).mem_nhds (C.mem_chronoFuture_singleton.2 hxp)) hN)
      exact ⟨b, hb, C.mem_causalFuture_singleton.2
        ((C.mem_chronoFuture_singleton.1 ha).causalLE.trans (hab : C.CausalLE a b))⟩
    exact C.mem_causalPast_singleton.2 (C.mem_causalFuture_singleton.1 ((hJ₁ x).closure_subset hq))
  exact C.mem_causalPast_singleton.1 ((hJ₂ q).closure_subset (closure_mono hx (hpast p)))

/-- **Compact diamonds close `J⁺(p)`** (O'Neill, Lemma 14.22), when every point has a nonempty
chronological future: near a limit `q` of `J⁺(p)`, `J⁺(p) ∩ I⁻(r)` lies in the compact diamond
`J(p, r)` for any `r ≫ q`. -/
theorem isClosed_causalFuture_of_isCompact_diamond [T2Space M]
    (hdiam : ∀ p q, IsCompact (C.diamond p q)) (hfut : ∀ x, (C.chronoFuture {x}).Nonempty)
    (p : M) : IsClosed (C.causalFuture {p}) := by
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  obtain ⟨r, hr⟩ := hfut q
  have hqr : q ∈ C.chronoPast {r} :=
    C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hr)
  have hsub : C.chronoPast {r} ∩ C.causalFuture {p} ⊆ C.diamond p r := fun x ⟨hx, hx'⟩ ↦
    C.mem_diamond.2 ⟨C.mem_causalFuture_singleton.1 hx', (C.mem_chronoPast_singleton.1 hx).causalLE⟩
  have hmem := (hdiam p r).isClosed.closure_subset
    (closure_mono hsub ((C.isOpen_chronoPast {r}).inter_closure ⟨hqr, hq⟩))
  exact C.mem_causalFuture_singleton.2 (C.mem_diamond.1 hmem).1

/-- Compact diamonds close `J⁻(q)`, when every point has a nonempty chronological past. -/
theorem isClosed_causalPast_of_isCompact_diamond [T2Space M]
    (hdiam : ∀ p q, IsCompact (C.diamond p q)) (hpast : ∀ x, (C.chronoPast {x}).Nonempty)
    (q : M) : IsClosed (C.causalPast {q}) := by
  rw [← reverse_causalFuture]
  exact C.reverse.isClosed_causalFuture_of_isCompact_diamond
    (fun a b ↦ by rw [reverse_diamond]; exact hdiam b a)
    (fun x ↦ by rw [reverse_chronoFuture]; exact hpast x) q

/-- **Compact diamonds close `J`** (O'Neill, Lemma 14.22), when every point has a nonempty
chronological future and is a limit of its chronological past. O'Neill assumes strong causality
and a smooth metric; neither is needed. The accumulation hypotheses are forced: on a cone
structure without timelike vectors `J` may fail to be closed with compact diamonds. -/
theorem isClosed_causalLE_of_isCompact_diamond [T2Space M]
    (hdiam : ∀ p q, IsCompact (C.diamond p q)) (hfut : ∀ x, (C.chronoFuture {x}).Nonempty)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  C.isClosed_causalLE_of_isClosed (C.isClosed_causalFuture_of_isCompact_diamond hdiam hfut)
    (C.isClosed_causalPast_of_isCompact_diamond hdiam fun x ↦
      closure_nonempty_iff.1 ⟨x, hpast x⟩) hpast

section Implicit

variable {C}

/-- Strong causality implies chronology. -/
theorem IsStronglyCausalOn.isChronological (h : C.IsStronglyCausalOn univ) :
    C.IsChronological :=
  h.isCausal.isChronological

end Implicit

section Implicit

variable {C}

/-- A causal cone structure with `J` closed is strongly causal at every `p` lying in the open
diamond `I⁺(a) ∩ I⁻(b)` of a compact diamond `J(a, b)`. -/
theorem IsCausal.isStronglyCausalAt_of_isCompact (hC : C.IsCausal)
    (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2}) {a b : M} (ha : C.ChronoLT a p)
    (hb : C.ChronoLT p b) (hK : IsCompact (C.diamond a b)) : C.IsStronglyCausalAt p := by
  refine isStronglyCausalAt_iff_causalLE.2 fun U hU ↦ ?_
  obtain ⟨U', hU'U, hU'o, hpU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨V, hV, hVK⟩ := hC.exists_nhds_not_causalLE hJ (hK.diff hU'o) fun h ↦ h.2 hpU'
  have hW : C.chronoFuture {a} ∩ C.chronoPast {b} ∈ 𝓝 p :=
    inter_mem ((C.isOpen_chronoFuture _).mem_nhds (C.mem_chronoFuture_singleton.2 ha))
      ((C.isOpen_chronoPast _).mem_nhds (C.mem_chronoPast_singleton.2 hb))
  refine ⟨V ∩ (C.chronoFuture {a} ∩ C.chronoPast {b}) ∩ U',
    inter_mem (inter_mem hV hW) (hU'o.mem_nhds hpU'), inter_subset_right.trans hU'U,
    fun x hx y z hz hxy hyz ↦ hU'U ?_⟩
  by_contra hy
  have hax : C.CausalLE a x := (C.mem_chronoFuture_singleton.1 hx.1.2.1).causalLE
  have hzb : C.CausalLE z b := (C.mem_chronoPast_singleton.1 hz.1.2.2).causalLE
  exact hVK x hx.1.1 y ⟨C.mem_diamond.2 ⟨hax.trans hxy, hyz.trans hzb⟩, hy⟩ z hz.1.1 ⟨hxy, hyz⟩

end Implicit

/-! ### Distinguishing cone structures -/

theorem isFutureDistinguishing_iff : C.IsFutureDistinguishing ↔
    ∀ ⦃p q⦄, C.chronoFuture {p} = C.chronoFuture {q} → p = q :=
  Iff.rfl

theorem isPastDistinguishing_iff : C.IsPastDistinguishing ↔
    ∀ ⦃p q⦄, C.chronoPast {p} = C.chronoPast {q} → p = q :=
  Iff.rfl

@[simp]
theorem isFutureDistinguishing_reverse_iff :
    C.reverse.IsFutureDistinguishing ↔ C.IsPastDistinguishing := by
  simp only [IsFutureDistinguishing, IsPastDistinguishing, reverse_chronoFuture]

@[simp]
theorem isPastDistinguishing_reverse_iff :
    C.reverse.IsPastDistinguishing ↔ C.IsFutureDistinguishing := by
  simp only [IsFutureDistinguishing, IsPastDistinguishing, reverse_chronoPast]

@[simp]
theorem isDistinguishing_reverse_iff : C.reverse.IsDistinguishing ↔ C.IsDistinguishing :=
  ⟨fun h ↦ ⟨C.isPastDistinguishing_reverse_iff.1 h.2, C.isFutureDistinguishing_reverse_iff.1 h.1⟩,
    fun h ↦ ⟨C.isFutureDistinguishing_reverse_iff.2 h.2, C.isPastDistinguishing_reverse_iff.2 h.1⟩⟩

theorem isDistinguishing_iff :
    C.IsDistinguishing ↔ C.IsFutureDistinguishing ∧ C.IsPastDistinguishing :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem isReflecting_iff : C.IsReflecting ↔
    ∀ p q, C.chronoFuture {q} ⊆ C.chronoFuture {p} ↔ C.chronoPast {p} ⊆ C.chronoPast {q} :=
  Iff.rfl

@[simp]
theorem isReflecting_reverse_iff : C.reverse.IsReflecting ↔ C.IsReflecting := by
  simp only [IsReflecting, reverse_chronoFuture, reverse_chronoPast]
  exact ⟨fun h p q ↦ (h q p).symm, fun h p q ↦ (h q p).symm⟩

theorem isCausallyContinuous_iff :
    C.IsCausallyContinuous ↔ C.IsDistinguishing ∧ C.IsReflecting :=
  ⟨fun h ↦ ⟨h.toIsDistinguishing, h.isReflecting⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp]
theorem isCausallyContinuous_reverse_iff :
    C.reverse.IsCausallyContinuous ↔ C.IsCausallyContinuous := by
  rw [isCausallyContinuous_iff, isCausallyContinuous_iff, isDistinguishing_reverse_iff,
    isReflecting_reverse_iff]

theorem isStablyCausal_iff : C.IsStablyCausal ↔
    ∃ C' : ConeStructure I M, C.Narrower C' ∧ C'.IsContinuous ∧ C'.IsCausal :=
  Iff.rfl

section Implicit

variable {C}

/-- **Future distinguishing ⇒ causal**, for a causally plain cone structure: two points of a closed
causal curve have the same chronological future by push-up. Without plainness this fails
(`Counterexample.CausalLadder`). -/
theorem IsFutureDistinguishing.isCausal (h : C.IsFutureDistinguishing) (hP : C.IsCausallyPlain) :
    C.IsCausal := by
  rintro p ⟨γ, hγ, h0, h1⟩
  obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
  obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
  rw [h0] at h₁ hne
  rw [h1] at h₂
  refine hne (h (Subset.antisymm (fun r hr ↦ ?_) fun r hr ↦ ?_))
  · exact C.mem_chronoFuture_singleton.2 (h₁.trans_chronoLT hP (C.mem_chronoFuture_singleton.1 hr))
  · exact C.mem_chronoFuture_singleton.2 (h₂.trans_chronoLT hP (C.mem_chronoFuture_singleton.1 hr))

/-- **Past distinguishing ⇒ causal**, for a causally plain cone structure. -/
theorem IsPastDistinguishing.isCausal (h : C.IsPastDistinguishing) (hP : C.IsCausallyPlain) :
    C.IsCausal :=
  C.isCausal_reverse_iff.1 ((C.isFutureDistinguishing_reverse_iff.2 h).isCausal hP.reverse)

/-- **Distinguishing ⇒ causal**, for a causally plain cone structure. -/
theorem IsDistinguishing.isCausal (h : C.IsDistinguishing) (hP : C.IsCausallyPlain) :
    C.IsCausal :=
  h.isFutureDistinguishing.isCausal hP

/-- **Strongly causal ⇒ future distinguishing**, when every point is a limit of its chronological
future and past. If `I⁺(p) = I⁺(q)` with `p ≠ q`, a timelike curve leaves every small
neighbourhood of `q` towards `p` and returns: from `w ≪ q` near `q` through a point near `p` to
`z ≫ p` near `q`. Without the accumulation hypotheses this fails. -/
theorem IsStronglyCausalOn.isFutureDistinguishing [T2Space M] (h : C.IsStronglyCausalOn univ)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsFutureDistinguishing := by
  intro p q hpq
  have hpq' : C.chronoFuture {p} = C.chronoFuture {q} := hpq
  by_contra hne
  obtain ⟨U, U', hU, hU', hqU, hpU', hUU'⟩ := t2_separation (Ne.symm hne)
  obtain ⟨V, hV, -, hrel⟩ :=
    isStronglyCausalAt_iff_causalLE.1 (h q (mem_univ q)) U (hU.mem_nhds hqU)
  have hq : q ∈ closure (C.chronoFuture {p}) := hpq' ▸ hfut q
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff_nhds.1 hq V hV
  obtain ⟨w, hwV, hw⟩ := mem_closure_iff_nhds.1 (hpast q) V hV
  have hpz := C.mem_chronoFuture_singleton.1 hz
  have hwq := C.mem_chronoPast_singleton.1 hw
  have hsub : C.chronoFuture {p} ⊆ C.chronoFuture {w} := fun x hx ↦
    C.mem_chronoFuture_singleton.2 (hwq.trans (C.mem_chronoFuture_singleton.1 (hpq' ▸ hx)))
  obtain ⟨u, ⟨huU', huz⟩, hu⟩ := mem_closure_iff_nhds.1 (closure_mono hsub (hfut p))
    (U' ∩ C.chronoPast {z}) (inter_mem (hU'.mem_nhds hpU')
      ((C.isOpen_chronoPast {z}).mem_nhds (C.mem_chronoPast_singleton.2 hpz)))
  exact Set.disjoint_left.1 hUU' (hrel w hwV u z hzV (C.mem_chronoFuture_singleton.1 hu).causalLE
    (C.mem_chronoPast_singleton.1 huz).causalLE) huU'

/-- **Strongly causal ⇒ past distinguishing**, when every point is a limit of its chronological
future and past. -/
theorem IsStronglyCausalOn.isPastDistinguishing [T2Space M] (h : C.IsStronglyCausalOn univ)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsPastDistinguishing := by
  rw [← isFutureDistinguishing_reverse_iff]
  exact (isStronglyCausalOn_reverse_iff.2 h).isFutureDistinguishing
    (fun x ↦ by rw [reverse_chronoFuture]; exact hpast x)
    (fun x ↦ by rw [reverse_chronoPast]; exact hfut x)

/-- **Strongly causal ⇒ distinguishing**, when every point is a limit of its chronological future
and past. -/
theorem IsStronglyCausalOn.isDistinguishing [T2Space M] (h : C.IsStronglyCausalOn univ)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsDistinguishing :=
  ⟨h.isFutureDistinguishing hfut hpast, h.isPastDistinguishing hfut hpast⟩

/-! ### Stable causality and causal continuity -/

/-- A stably causal cone structure is causal. -/
theorem IsStablyCausal.isCausal (h : C.IsStablyCausal) : C.IsCausal := by
  obtain ⟨C', hC', -, hcaus⟩ := h
  exact hcaus.mono_cone hC'.le

/-- A stably causal cone structure is chronological. -/
theorem IsStablyCausal.isChronological (h : C.IsStablyCausal) : C.IsChronological :=
  h.isCausal.isChronological

/-- Time reversal keeps a cone structure stably causal. -/
theorem IsStablyCausal.reverse (h : C.IsStablyCausal) : C.reverse.IsStablyCausal := by
  obtain ⟨C', h₁, h₂, h₃⟩ := h
  exact ⟨C'.reverse, h₁.reverse, h₂.reverse, C'.isCausal_reverse_iff.2 h₃⟩

/-! ### Causal simplicity -/

/-- **Causally simple ⇒ future distinguishing**, when every point is a limit of its chronological
future. -/
theorem IsCausallySimple.isFutureDistinguishing (h : C.IsCausallySimple)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x})) : C.IsFutureDistinguishing := fun p q hpq ↦
  h.isCausal.antisymm
    (C.causalLE_of_chronoFuture_subset (h.isClosed_causalFuture p) (hfut q) hpq.ge)
    (C.causalLE_of_chronoFuture_subset (h.isClosed_causalFuture q) (hfut p) hpq.le)

/-- **Causally simple ⇒ past distinguishing**, when every point is a limit of its chronological
past. -/
theorem IsCausallySimple.isPastDistinguishing (h : C.IsCausallySimple)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsPastDistinguishing := fun p q hpq ↦
  h.isCausal.antisymm
    (C.causalLE_of_chronoPast_subset (h.isClosed_causalPast q) (hpast p) hpq.le)
    (C.causalLE_of_chronoPast_subset (h.isClosed_causalPast p) (hpast q) hpq.ge)

/-- **Causally simple ⇒ reflecting**, for a causally plain cone structure whose points are limits
of their chronological futures and pasts: `I⁺(q) ⊆ I⁺(p)` and `I⁻(p) ⊆ I⁻(q)` each give `p ≤ q`,
and push-up gives the other inclusion. -/
theorem IsCausallySimple.isReflecting (h : C.IsCausallySimple) (hP : C.IsCausallyPlain)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsReflecting := by
  refine fun p q ↦ ⟨fun hqp x hx ↦ ?_, fun hpq y hy ↦ ?_⟩
  · have hle := C.causalLE_of_chronoFuture_subset (h.isClosed_causalFuture p) (hfut q) hqp
    exact C.mem_chronoPast_singleton.2 ((C.mem_chronoPast_singleton.1 hx).trans_causalLE hP hle)
  · have hle := C.causalLE_of_chronoPast_subset (h.isClosed_causalPast q) (hpast p) hpq
    exact C.mem_chronoFuture_singleton.2 (hle.trans_chronoLT hP (C.mem_chronoFuture_singleton.1 hy))

/-- **Causally simple ⇒ causally continuous**, for a causally plain cone structure whose points
are limits of their chronological futures and pasts. -/
theorem IsCausallySimple.isCausallyContinuous (h : C.IsCausallySimple) (hP : C.IsCausallyPlain)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsCausallyContinuous where
  isFutureDistinguishing := h.isFutureDistinguishing hfut
  isPastDistinguishing := h.isPastDistinguishing hpast
  isReflecting := h.isReflecting hP hfut hpast

end Implicit


@[simp]
theorem isStablyCausal_reverse_iff : C.reverse.IsStablyCausal ↔ C.IsStablyCausal :=
  ⟨fun h ↦ by simpa using h.reverse, IsStablyCausal.reverse⟩

/-- Causal simplicity is causality with `J⁺(p)` and `J⁻(p)` closed, when every point is a limit
of its chronological past: `OrderClosedTopology` is `ClosedIciTopology` and `ClosedIicTopology` on
the causal order. -/
theorem isCausallySimple_iff_isClosed_causalFuture
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsCausallySimple ↔
      C.IsCausal ∧ (∀ p, IsClosed (C.causalFuture {p})) ∧ ∀ q, IsClosed (C.causalPast {q}) :=
  ⟨fun h ↦ ⟨h.isCausal, h.isClosed_causalFuture, h.isClosed_causalPast⟩, fun h ↦
    C.isCausallySimple_iff.2 ⟨h.1, C.isClosed_causalLE_of_isClosed h.2.1 h.2.2 hpast⟩⟩


section Implicit

variable {C}

/-- **The causal relation of a globally hyperbolic cone structure is closed** (O'Neill, Lemma
14.22), when every point has a nonempty chronological future and is a limit of its chronological
past. -/
theorem IsGloballyHyperbolic.isClosed_causalLE [T2Space M] (h : C.IsGloballyHyperbolic)
    (hfut : ∀ x, (C.chronoFuture {x}).Nonempty) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  C.isClosed_causalLE_of_isCompact_diamond h.isCompact_diamond hfut hpast

/-- O'Neill, Lemma 14.22, in O'Neill's setting: for a proper cone structure on a Hausdorff
manifold without boundary, global hyperbolicity closes `J`. -/
theorem IsGloballyHyperbolic.isClosed_causalLE_of_isProper [T2Space M]
    [BoundarylessManifold I M] (h : C.IsGloballyHyperbolic) (hC : C.IsProper) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  h.isClosed_causalLE (fun x ↦ closure_nonempty_iff.1 ⟨x, hC.mem_closure_chronoFuture x⟩)
    hC.mem_closure_chronoPast

/-- **Globally hyperbolic ⇒ causally simple**, when every point has a nonempty chronological
future and is a limit of its chronological past. -/
theorem IsGloballyHyperbolic.isCausallySimple [T2Space M] (h : C.IsGloballyHyperbolic)
    (hfut : ∀ x, (C.chronoFuture {x}).Nonempty) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsCausallySimple :=
  C.isCausallySimple_iff.2 ⟨h.isCausal, h.isClosed_causalLE hfut hpast⟩

/-- **Globally hyperbolic ⇒ strongly causal** (Bernal–Sánchez), when every point has a nonempty
chronological future and is a limit of its chronological past. -/
theorem IsGloballyHyperbolic.isStronglyCausalOn [T2Space M] (h : C.IsGloballyHyperbolic)
    (hfut : ∀ x, (C.chronoFuture {x}).Nonempty) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsStronglyCausalOn univ := fun p _ ↦ by
  obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨p, hpast p⟩
  obtain ⟨b, hb⟩ := hfut p
  exact h.isCausal.isStronglyCausalAt_of_isCompact (h.isClosed_causalLE hfut hpast)
    (C.mem_chronoPast_singleton.1 ha) (C.mem_chronoFuture_singleton.1 hb) (h.isCompact_diamond a b)

end Implicit

/-- **Bernal–Sánchez**: global hyperbolicity (causality and compact diamonds) is O'Neill's
(strong causality and compact diamonds, p. 411), when every point has a nonempty chronological
future and is a limit of its chronological past. Beats O'Neill and Bernal–Sánchez (smooth metrics)
by holding for every cone structure, and needs neither push-up nor limit curves. -/
theorem isGloballyHyperbolic_iff_oneill [T2Space M] (hfut : ∀ x, (C.chronoFuture {x}).Nonempty)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsGloballyHyperbolic ↔
      C.IsStronglyCausalOn univ ∧ ∀ p q, IsCompact (C.diamond p q) :=
  ⟨fun h ↦ ⟨h.isStronglyCausalOn hfut hpast, h.isCompact_diamond⟩,
    fun h ↦ C.isGloballyHyperbolic_iff.2 ⟨h.1.isCausal, h.2⟩⟩

/-- Global hyperbolicity is O'Neill's Definition 14.20 at `X = M`, when every point has a nonempty
chronological future and is a limit of its chronological past. -/
theorem isGloballyHyperbolic_iff_isGloballyHyperbolicOn_univ [T2Space M]
    (hfut : ∀ x, (C.chronoFuture {x}).Nonempty) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsGloballyHyperbolic ↔ C.IsGloballyHyperbolicOn univ := by
  rw [C.isGloballyHyperbolic_iff_oneill hfut hpast, isGloballyHyperbolicOn_univ_iff]

end Manifold

end Manifold.ConeStructure
