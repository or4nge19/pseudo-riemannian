/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.NullCone
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.LocallyConstant
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Lorentzian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullConvergence

/-!
# Einstein's equation from its null–null part

For a torsion-free metric connection on a manifold whose tangent spaces have nonzero null
vectors (every Lorentzian manifold of dimension `≥ 2`), Einstein's equation
`Ric - (scal / 2) g + Λ g = κ T` holds for a **locally constant** `Λ` if and only if

* `Ric(k, k) = κ T(k, k)` for every null `k` (the null–null equation),
* `κ T` is symmetric, differentiable and divergence-free

(`CovariantDerivative.exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff`); on a connected
manifold `Λ` is a constant (`CovariantDerivative.exists_satisfiesEinstein_iff`). The theorems are
about a connection; a torsion-free metric connection is Levi-Civita, so for it
`cov.SatisfiesEinstein` is Einstein's equation of the metric, `PseudoRiemannian.SatisfiesEinstein`
(`IsLeviCivitaConnection.satisfiesEinstein_iff`). The forward
direction is the classical argument behind Jacobson's derivation (T. Jacobson, Phys. Rev. Lett. 75
(1995) 1260): the field `Φ = G - κ T` is symmetric and vanishes on the null cone, so `Φ = φ g`
pointwise (**`PseudoInnerProductSpace.exists_eq_smul_innerSL_of_isNull`**) with `φ = tr_g Φ / n`;
the contracted Bianchi identity (**`CovariantDerivative.divergenceBilin_einsteinTensor`**) and
conservation give `0 = div Φ = dφ` (**`IsMetricCompatible.divergenceBilin_smul_innerSL`**), so `φ`
is locally constant (**`isLocallyConstant_of_mfderiv_eq_zero`**) and `Λ = -φ`. The cosmological
constant is therefore an integration constant, not an input. The physics form, with hypotheses on
`T`, is `CovariantDerivative.exists_satisfiesEinstein_of_ricci_null`; for Lorentzian metrics the
null vectors are supplied in every dimension by
`PseudoRiemannian.rank_le_one_or_forall_exists_isNull` (in dimension two `G = 0` and the equation
reads `Λ g = κ T`).

## Hypotheses

* `hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x, ∃ k, IsNull k`. FORCED: on Euclidean `ℝ²` with the flat
  connection the null–null equation is empty, and `κ T = dx²` is constant, symmetric and
  divergence-free, while `G + Λ g = Λ g ≠ dx²` for every `Λ`. Pointwise this is the
  counterexample `B = dx²` compiled in `tests/Jacobson.lean`.
* `[PreconnectedSpace M]` in `exists_satisfiesEinstein_iff` and
  `exists_satisfiesEinstein_of_ricci_null`. FORCED for a constant `Λ`: on the disjoint union of two
  copies of Minkowski space with `κ T = 0` on one and `κ T = g` on the other, both Λ-vacua with
  `Λ = 0` and `Λ = 1`, the right side holds and no single `Λ` works. Without it the conclusion is
  a locally constant `Λ` (`exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff`).
* `hcov`, `ht` (a torsion-free metric connection). FORCED in every theorem that takes them. `ricci`
  and `einsteinTensor` are defined for any connection, and `G + Λ g = κ T` with a symmetric `κ T`
  forces `G`, hence `Ric`, to be symmetric; each witness has a non-symmetric `Ric` (with
  `Ric(u, v) = tr (w ↦ R(w, u) v)`; the computations are in flat coordinates, `∇ = d + A`,
  `R(X, Y) Z = (∂_X A)_Y Z - (∂_Y A)_X Z + [A_X, A_Y] Z` on constant fields).
  - `hcov`: on the Minkowski plane `ℝ^{1,1}`, `g = dx² - dt²`, the torsion-free Weyl connection
    `∇_X Y = ∂_X Y + α(X) Y + α(Y) X - g(X, Y) α♯` with `α = x dt`. Its curvature lies in
    `co(1, 1)`, so in dimension two `Ric = f g + h dx ∧ dt` with `h` a nonzero multiple of
    `dα = dx ∧ dt`'s coefficient: `Ric(u, v) - Ric(v, u) = -tr R(u, v) = -2 dα(u, v)`. With `T = 0`
    the right side of the iff and the hypotheses of `exists_satisfiesEinstein_of_ricci_null` hold
    (`Ric(k, k) = f g(k, k) = 0`), and `G + Λ g = 0` fails for every `Λ`.
  - `ht`: on Minkowski `ℝ^{1,3}` (coordinates `t, x, y, z`), the metric connection
    `∇ = ∇^g + ½ H` with totally skew torsion `H = f(x) dx ∧ dy ∧ dz`, `f` smooth with `f' ≠ 0`
    (say `f(x) = x`). Its Ricci tensor has symmetric part `c f² (dx² + dy² + dz²)` for a constant
    `c ≠ 0` (the `H²` term) and antisymmetric part `±½ f' dy ∧ dz ≠ 0` (the `δH` term). Take
    `κ = 1` and `T = c f² dt² = Sym Ric - c f² g`: it is symmetric and smooth, `∇`-conserved (both
    `div_∇ (Sym Ric)` and `div_∇ (c f² g)` are `d(c f²)`), and `T(k, k) = Ric(k, k)` on null `k`;
    but `G` is not symmetric, so `G + Λ g ≠ T`.
  These witnesses are checked by hand, not compiled: the library has the curvature in coordinates
  for a Levi-Civita connection
  (`CovariantDerivative.IsLeviCivitaConnection.fromTangentSpace_curvatureTensor`) and for the flat
  connection plus a constant tensor (`curvatureTensor_trivialTangent_addOneForm_const`), and for
  `CovariantDerivative.addOneForm` with a non-constant tensor only through its covariant
  derivative (`curvatureTensor_addOneForm`), not in coordinates. For the Levi-Civita connection both
  hypotheses hold (`IsLeviCivitaConnection`).
* The four conditions on the right are FORCED by the left side, which implies each of them.
  Differentiability is not implied by the other three: the induced connection on
  `Hom(TM, Hom(TM, ℝ))` is the junk `0` on a field that is not differentiable at the point
  (`IsCovariantDerivativeOn.homBundleAt`), so such a field has `divergenceBilin = 0` there.
* In `exists_satisfiesEinstein_of_ricci_null` the conditions `hTs`, `hTd`, `hTc` on `T` are
  FORCED, each on Minkowski space with its flat connection (`Ric = 0`) and `κ = 1`: a nonzero
  constant antisymmetric `T` breaks only `hTs`; `T = f g` with `f` nowhere differentiable breaks
  only `hTd` (its divergence is the junk `0`); `T = f g` with `f` smooth and non-constant breaks
  only `hTc` (`div T = df`). In each case `G + Λ g = Λ g ≠ T` for every `Λ`.
* The ambient instances of the `CovariantDerivative` theorems, `[FiniteDimensional ℝ E]`,
  `[T2Space M]`, `[IsManifold I 4 M]`, `[IsContMDiffPseudoRiemannianBundle I 2 …]` and
  `[ContMDiffCovariantDerivative cov 2]`, are those of main's
  `CovariantDerivative.divergenceBilin_einsteinTensor`. They are unclassified: neither shown FORCED
  nor recorded as ROUTE.
-/
public section

open Bundle FiberBundle Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- **A Lorentzian manifold has null vectors at every point, or dimension at most one**: the
dichotomy under which a symmetric form vanishing on the null cone is a multiple of the metric
(`PseudoInnerProductSpace.forall_exists_eq_smul_innerSL_iff`). -/
theorem rank_le_one_or_forall_exists_isNull [FiniteDimensional ℝ E] [IsLorentzian I M] :
    Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k := by
  rcases le_or_gt 2 (finrank ℝ E) with h | h
  · exact Or.inr fun x ↦ exists_isNull_of_index_eq_one (index_eq_one (I := I) x) h
  · left
    rw [← finrank_eq_rank]
    exact_mod_cast Nat.lt_succ_iff.mp h

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 2]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **Einstein's equation is its null–null part plus conservation**: on a manifold with nonzero
null vectors at every point (or of dimension at most one), for a torsion-free metric connection,
`G + Λ g = κ T` holds for some locally constant `Λ : M → ℝ` if and only if
`Ric(k, k) = κ T(k, k)` for all null `k` and `κ T` is symmetric, differentiable and
divergence-free. `Λ` is the integration constant of `d (tr_g (G - κ T) / n) = 0`. -/
theorem exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) (hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k)
    (κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∃ Λ : M → ℝ, IsLocallyConstant Λ ∧ ∀ x, cov.einsteinTensor x +
        (Λ x • PseudoInnerProductSpace.innerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x) ↔
      (∀ x (v : TangentSpace I x), inner ℝ v v = 0 → cov.ricci x v v = κ * T x v v) ∧
      (∀ x (u v : TangentSpace I x), κ * T x u v = κ * T x v u) ∧
      (∀ x, MDiffAt (TB% (κ • T)) x) ∧ ∀ x, cov.divergenceBilin (κ • T) x = 0 := by
  have hg (x : M) := mdifferentiableAt_innerSL (I := I) x
  have hG (x : M) := mdifferentiableAt_einsteinTensor (cov := cov) x
  constructor
  · rintro ⟨Λ, hΛc, he⟩
    have hT : κ • T = cov.einsteinTensor + Λ • fun y ↦
        (innerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := by
      funext y
      exact (he y).symm
    have hΛe (x : M) : Λ =ᶠ[𝓝 x] fun _ ↦ Λ x := hΛc.eventually_eq x
    have hΛd (x : M) : MDifferentiableAt I 𝓘(ℝ) Λ x :=
      (mdifferentiableAt_const (c := Λ x)).congr_of_eventuallyEq (hΛe x)
    have hΛ (x : M) := (hΛd x).smul_section (hg x)
    refine ⟨fun x v hv ↦ ?_, fun x u v ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v v)
        (he x)
      simp only [add_apply, smul_apply, smul_eq_mul, einsteinTensor_apply, hv, mul_zero,
        sub_zero] at h
      rwa [innerSL_apply, hv, mul_zero, add_zero] at h
    · have huv := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B u v)
        (he x)
      have hvu := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v u)
        (he x)
      simp only [add_apply, smul_apply, smul_eq_mul] at huv hvu
      rw [← huv, ← hvu, hcov.einsteinTensor_comm ht x u v, innerSL_apply, innerSL_apply,
        inner_comm u v]
    · rw [hT]
      exact mdifferentiableAt_add_section (hG x) (hΛ x)
    · have hdg : cov.divergenceBilin (Λ • fun y ↦
          (innerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x = 0 := by
        have := hcov.divergenceBilin_smul_innerSL (hΛd x)
        rw [(hΛe x).mvfderiv_eq, mvfderiv_const] at this
        exact this
      rw [hT, divergenceBilin_add (hG x) (hΛ x), divergenceBilin_einsteinTensor hcov ht, hdg,
        add_zero]
  · rintro ⟨hRT, hsym, hdiff, hdiv⟩
    -- `Φ = G - κ T` is symmetric and vanishes on the null cone, hence a multiple of `g`
    set Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      cov.einsteinTensor - κ • T with hΦ
    set φ : M → ℝ := fun y ↦ metricTrace (Φ y) / finrank ℝ E with hφ
    have hΦφ (y : M) : Φ y = φ y • (innerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := by
      have hs (u v : TangentSpace I y) : Φ y u v = Φ y v u := by
        simp only [hΦ, Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply,
          smul_eq_mul, hcov.einsteinTensor_comm ht y u v, hsym y u v]
      have hn (v : TangentSpace I y) (hv : inner ℝ v v = 0) : Φ y v v = 0 := by
        simp only [hΦ, Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply,
          smul_eq_mul, einsteinTensor_apply, hv, mul_zero, sub_zero, hRT y v hv, sub_self]
      obtain ⟨c, hc⟩ : ∃ c : ℝ, Φ y = c •
          (innerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := by
        rcases hiso with h | h
        · have h' : Module.rank ℝ (TangentSpace I y) ≤ 1 := h
          exact exists_eq_smul_innerSL_of_rank_le_one h' (Φ y)
        · obtain ⟨k, hk⟩ := h y
          exact exists_eq_smul_innerSL_of_isNull hs hk hn
      exact eq_metricTrace_div_smul_innerSL hc
    have hΦd (y : M) : MDiffAt (TB% Φ) y := mdifferentiableAt_sub_section (hG y) (hdiff y)
    have hφd (y : M) : MDifferentiableAt I 𝓘(ℝ) φ y := by
      have h := (mdifferentiableAt_sharpL_comp (hΦd y)).trace_bundle
      have e : φ = (finrank ℝ E : ℝ)⁻¹ • fun z ↦ LinearMap.trace ℝ (TangentSpace I z)
          ((sharpL (TangentSpace I z)).comp (Φ z)).toLinearMap := by
        funext z
        simp only [hφ, Pi.smul_apply, smul_eq_mul, metricTrace, div_eq_inv_mul]
      rw [e]
      exact h.const_smul _
    -- `0 = div Φ = dφ`
    have hdφ (y : M) : mvfderiv I φ y = 0 := by
      have h1 : cov.divergenceBilin Φ y = 0 := by
        rw [hΦ, divergenceBilin_sub (hG y) (hdiff y), divergenceBilin_einsteinTensor hcov ht,
          hdiv y, sub_zero]
      have h2 : Φ = fun z ↦ φ z • (innerSL : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) :=
        funext hΦφ
      rw [h2, hcov.divergenceBilin_smul_innerSL (hφd y)] at h1
      exact h1
    have hφc : IsLocallyConstant φ := isLocallyConstant_of_mfderiv_eq_zero (fun z ↦ hφd z)
      fun z ↦ mvfderiv_eq_zero_iff.mp (hdφ z)
    refine ⟨fun y ↦ -φ y, hφc.comp fun r ↦ -r, fun y ↦ ?_⟩
    have h := hΦφ y
    ext u v
    have huv := congrArg (fun B : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ ↦ B u v) h
    simp only [hΦ, Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul] at huv
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [innerSL_apply] at huv ⊢
    linarith

/-- **Einstein's equation is its null–null part plus conservation**, on a connected manifold: for
a torsion-free metric connection with nonzero null vectors at every point (or dimension at most
one), `G + Λ g = κ T` holds for some constant `Λ` if and only if `Ric(k, k) = κ T(k, k)` for all
null `k` and `κ T` is symmetric, differentiable and divergence-free.
**`exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff`**, with a locally constant function
on a preconnected space constant (**`IsLocallyConstant.apply_eq_of_preconnectedSpace`**). -/
theorem exists_satisfiesEinstein_iff [PreconnectedSpace M] (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) (hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k)
    (κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∃ Λ : ℝ, cov.SatisfiesEinstein Λ κ T) ↔
      (∀ x (v : TangentSpace I x), inner ℝ v v = 0 → cov.ricci x v v = κ * T x v v) ∧
      (∀ x (u v : TangentSpace I x), κ * T x u v = κ * T x v u) ∧
      (∀ x, MDiffAt (TB% (κ • T)) x) ∧ ∀ x, cov.divergenceBilin (κ • T) x = 0 := by
  rw [← exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff hcov ht hiso κ T]
  constructor
  · rintro ⟨Λ, he⟩
    exact ⟨fun _ ↦ Λ, IsLocallyConstant.const Λ, he⟩
  · rintro ⟨Λ, hΛ, he⟩
    obtain hM | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
    · exact ⟨0, fun x ↦ isEmptyElim x⟩
    · refine ⟨Λ x₀, fun y ↦ ?_⟩
      rw [← hΛ.apply_eq_of_preconnectedSpace y x₀]
      exact he y

/-- **Einstein's equation with a free cosmological constant from the null–null equation** (the
classical step of Jacobson's derivation): for a symmetric, differentiable, divergence-free
stress-energy field `T`, `Ric(k, k) = κ T(k, k)` for every null `k` gives `G + Λ g = κ T` for a
constant `Λ`. **`exists_satisfiesEinstein_iff`** with `κ T` in place of the source. -/
theorem exists_satisfiesEinstein_of_ricci_null [PreconnectedSpace M]
    (hcov : cov.IsMetricCompatible) (ht : cov.torsion = 0)
    (hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k) {κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTs : ∀ x (u v : TangentSpace I x), T x u v = T x v u) (hTd : ∀ x, MDiffAt (TB% T) x)
    (hTc : ∀ x, cov.divergenceBilin T x = 0)
    (hRT : ∀ x (v : TangentSpace I x), inner ℝ v v = 0 → cov.ricci x v v = κ * T x v v) :
    ∃ Λ : ℝ, cov.SatisfiesEinstein Λ κ T :=
  (exists_satisfiesEinstein_iff hcov ht hiso κ T).2 ⟨hRT, fun x u v ↦ by rw [hTs x u v],
    fun x ↦ (mdifferentiableAt_const (c := κ)).smul_section (hTd x),
    fun x ↦ by rw [divergenceBilin_const_smul κ (hTd x), hTc x, smul_zero]⟩

end CovariantDerivative
