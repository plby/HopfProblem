/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Lib.Topology.Homotopy.PuncturedPlaneCyclic
import Lib.AlgebraicTopology.FundamentalGroup.MapOfEq
/-!
# Winding numbers in punctured discs

The exponential covering of the punctured plane gives a winding-number homomorphism on
fundamental groups of spaces mapping to `ℂ \ {0}`; a loop whose image lifts from `c` to
`c + 2πi` winds once, and winding numbers are invariant under conjugation by paths.
For a puncture `c ∈ {0, 1}` of `ℂ \ {0, 1}` the punctured disc of radius `1/2` about `c` has
cyclic fundamental group, in which a class of winding number one generates and winding numbers
are exponents; round circles about `c` wind once. For a quotient covering map, conjugating a
loop by a path moves the base lift by monodromy, moving the base lift by a deck element
conjugates deck elements, and the projection of a path from `o` to `k • o` has deck element `k`.
-/

noncomputable section
open Set Function Topology
set_option autoImplicit false

namespace RiemannSurface.PuncturedDisc

/-- Reversing a composite of path classes composes the reversed classes in the opposite order. -/
theorem quotient_symm_trans' {X : Type*} [TopologicalSpace X] {x y z : X} (a : Path.Homotopic.Quotient x y)
    (c : Path.Homotopic.Quotient y z) : (a.trans c).symm = c.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

/-- Integer multiples of `2πi` determine the integer. -/
theorem period_zsmul_inj {k m : ℤ}
    (h : k • (2 * Real.pi * Complex.I : ℂ) = m • (2 * Real.pi * Complex.I)) : k = m := by
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [zsmul_eq_mul, zsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hne h

/-- The integer coefficient of a period `k • 2πi`. -/
def periodIndex : AddSubgroup.zmultiples (2 * Real.pi * Complex.I) →+ ℤ where
  toFun g := Classical.choose (AddSubgroup.mem_zmultiples_iff.1 g.2)
  map_zero' := by
    apply period_zsmul_inj
    rw [Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.1
      (0 : AddSubgroup.zmultiples (2 * Real.pi * Complex.I)).2), zero_zsmul]
    rfl
  map_add' g g' := by
    apply period_zsmul_inj
    rw [add_zsmul, Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.1 (g + g').2),
      Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.1 g.2),
      Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.1 g'.2)]
    rfl

/-- The integer coefficient of `k • 2πi` is `k`. -/
theorem periodIndex_eq (g : AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) (k : ℤ)
    (hk : (g : ℂ) = k * (2 * Real.pi * Complex.I)) : periodIndex g = k := by
  change Classical.choose (AddSubgroup.mem_zmultiples_iff.1 g.2) = k
  apply period_zsmul_inj
  rw [Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.1 g.2), hk, zsmul_eq_mul]

/-- The winding number of loops under a map to the punctured plane. -/
def windingHom {Y : Type*} [TopologicalSpace Y] (f : C(Y, {z : ℂ // z ≠ 0})) (y : Y)
    (c : ℂ) (hc : Complex.exp c = f y) : FundamentalGroup Y y →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative periodIndex).comp
    ((MulOpposite.opMulEquiv).symm.toMonoidHom.comp
      ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
        (⟨c, Subtype.ext hc⟩ : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {f y})).comp
        (FundamentalGroup.map f y)))

/-- A loop whose image lifts along the exponential from `c` to `c + 2πi` winds once. -/
theorem windingHom_mk {Y : Type*} [TopologicalSpace Y] (f : C(Y, {z : ℂ // z ≠ 0}))
    (y : Y) (c : ℂ) (hc : Complex.exp c = f y) (γ : Path y y)
    (Γ : Path c (c + 2 * Real.pi * Complex.I))
    (hΓ : ∀ t, Complex.exp (Γ t) = f (γ t)) :
    windingHom f y c hc (Path.Homotopic.Quotient.mk γ) = Multiplicative.ofAdd 1 := by
  set hp := Complex.isAddQuotientCoveringMap_exp
  set e : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {f y} := ⟨c, Subtype.ext hc⟩
  have hmem : (2 * Real.pi * Complex.I : ℂ) ∈ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) :=
    AddSubgroup.mem_zmultiples _
  have hφ : hp.fundamentalGroupToMulOpposite e
      (FundamentalGroup.map f y (Path.Homotopic.Quotient.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd ⟨_, hmem⟩) := by
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
    have hlift : (Γ : C(unitInterval, ℂ)) = hp.isCoveringMap.liftPath
        ((γ.map f.continuous : Path (f y) (f y)) : C(unitInterval, {z : ℂ // z ≠ 0})) c
        (by simp [hc]) := by
      refine (hp.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext fun t => Subtype.ext ?_, ?_⟩
      · simpa using hΓ t
      · simp
    change _ = (hp.isCoveringMap.liftPath _ c _ 1)
    rw [← hlift]
    change (2 * Real.pi * Complex.I : ℂ) + c = Γ 1
    rw [Γ.target]
    ring
  change Multiplicative.ofAdd (periodIndex (Multiplicative.toAdd
    ((hp.fundamentalGroupToMulOpposite e (FundamentalGroup.map f y
      (Path.Homotopic.Quotient.mk γ))).unop))) = _
  rw [hφ]
  congr 1
  exact periodIndex_eq _ 1 (by simp)

/-- A path in the plane given by a formula on the unit interval. -/
def cPath {a c : ℂ} (f : unitInterval → ℂ) (hf : Continuous f) (h0 : f 0 = a)
    (h1 : f 1 = c) : Path a c where
  toFun := f
  continuous_toFun := hf
  source' := h0
  target' := h1

/-- Polar form of the exponential of `log r + θi`. -/
theorem exp_log_real {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Complex.exp ((Real.log r : ℂ) + θ * Complex.I) = r * Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

/-- The punctured disc of radius `1/2` about a puncture of the twice-punctured plane. -/
def pDisc (c : ℂ) : TopologicalSpace.Opens {z : ℂ // z ≠ 0 ∧ z ≠ 1} :=
  ⟨{z | ‖z.1 - c‖ < 1/2}, isOpen_lt (by fun_prop) continuous_const⟩

/-- Points of the punctured disc about `c` differ from `c`. -/
theorem pDisc_ne {c : ℂ} (hc : c = 0 ∨ c = 1) (z : pDisc c) : z.1.1 - c ≠ 0 := by
  rcases hc with rfl | rfl
  · simpa using z.1.2.1
  · exact sub_ne_zero.2 z.1.2.2

/-- The displacement from the puncture, as a map to the punctured plane. -/
def pDiscCoord {c : ℂ} (hc : c = 0 ∨ c = 1) : C(pDisc c, {z : ℂ // z ≠ 0}) :=
  ⟨fun z => ⟨z.1.1 - c, pDisc_ne hc z⟩, by fun_prop⟩

/-- The winding number about the puncture of loops in its punctured disc. -/
def pDiscWind {c : ℂ} (hc : c = 0 ∨ c = 1) (y : pDisc c) :
    FundamentalGroup (pDisc c) y →* Multiplicative ℤ :=
  windingHom (pDiscCoord hc) y (Complex.log (y.1.1 - c)) (Complex.exp_log (pDisc_ne hc y))

/-- The punctured disc is homeomorphic to a standard punctured ball. -/
def pDiscHomeomorph {c : ℂ} (hc : c = 0 ∨ c = 1) :
    pDisc c ≃ₜ PuncturedPlaneCyclic.PuncturedBall (1/2) where
  toFun z := ⟨⟨z.1.1 - c, by rw [Metric.mem_ball, dist_zero_right]; exact z.2⟩, pDisc_ne hc z⟩
  invFun w := ⟨⟨w.1.1 + c, by
      have hw : ‖(w.1 : ℂ)‖ < 1/2 := by
        have := w.1.2
        rwa [Metric.mem_ball, dist_zero_right] at this
      have hw0 : (w.1 : ℂ) ≠ 0 := w.2
      rcases hc with rfl | rfl
      · refine ⟨by simpa using hw0, fun h => ?_⟩
        have : (w.1 : ℂ) = 1 := by simpa using h
        rw [this] at hw
        norm_num at hw
      · refine ⟨fun h => ?_, fun h => hw0 (by linear_combination h)⟩
        have : (w.1 : ℂ) = -1 := by linear_combination h
        rw [this] at hw
        norm_num at hw⟩, by
      have := w.1.2
      rw [Metric.mem_ball, dist_zero_right] at this
      change ‖(w.1 : ℂ) + c - c‖ < 1/2
      simpa using this⟩
  left_inv z := by ext; simp
  right_inv w := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Fundamental groups of punctured discs are cyclic. -/
theorem pDisc_cyclic {c : ℂ} (hc : c = 0 ∨ c = 1) (y : pDisc c) :
    ∃ g : FundamentalGroup (pDisc c) y, Subgroup.zpowers g = ⊤ := by
  let h := pDiscHomeomorph hc
  obtain ⟨g, hg⟩ := PuncturedPlaneCyclic.puncturedBall_exists_cyclic_range (1/2) (by norm_num)
    (h y) (FundamentalGroup.mapOfEq (⟨h.symm, h.symm.continuous⟩ : C(_, pDisc c))
      (h.symm_apply_apply y))
  refine ⟨g, ?_⟩
  rw [← hg]
  exact MonoidHom.range_eq_top.2 (FundamentalGroup.mapOfEq_homeomorph_surjective h.symm _)

/-- In a punctured disc a class of winding number one generates, and winding numbers are
exponents. -/
theorem pDisc_eq_pow {c : ℂ} (hc : c = 0 ∨ c = 1) (y : pDisc c)
    (α β : FundamentalGroup (pDisc c) y) (hβ : pDiscWind hc y β = Multiplicative.ofAdd 1) :
    α = β ^ Multiplicative.toAdd (pDiscWind hc y α) := by
  obtain ⟨g, hg⟩ := pDisc_cyclic hc y
  have hgen : ∀ δ : FundamentalGroup (pDisc c) y, ∃ n : ℤ, g ^ n = δ := fun δ =>
    Subgroup.mem_zpowers_iff.1 (hg ▸ Subgroup.mem_top δ)
  obtain ⟨k, hk⟩ := hgen β
  obtain ⟨n, hn⟩ := hgen α
  have hkw : Multiplicative.toAdd (pDiscWind hc y g) * k = 1 := by
    have := congrArg Multiplicative.toAdd hβ
    rw [← hk, map_zpow, toAdd_zpow] at this
    simpa [mul_comm] using this
  have hk2 : k * k = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h2]
  have hgβ : g = β ^ k := by
    rw [← hk, ← zpow_mul, hk2, zpow_one]
  have hwg : Multiplicative.toAdd (pDiscWind hc y g) = k := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [← hn, map_zpow, toAdd_zpow, hwg, hgβ, ← zpow_mul, smul_eq_mul, mul_comm]

/-- The deck element of a conjugated loop is that of the loop at the transported lift. -/
theorem deck_conj {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*} [Group H]
    [MulAction H E] {p : E → X} (hp : IsQuotientCoveringMap p H) {x y : X} (e : p ⁻¹' {x})
    (σ : Path.Homotopic.Quotient x y) (γ : FundamentalGroup X y) :
    hp.fundamentalGroupToMulOpposite e ((σ.trans γ).trans σ.symm : Path.Homotopic.Quotient x x) =
      hp.fundamentalGroupToMulOpposite (hp.isCoveringMap.monodromy σ e) γ := by
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  rw [IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply]
  have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := hp.isCoveringMap.monodromy σ e)
    (γ := γ)
  set g := (hp.fundamentalGroupToMulOpposite (hp.isCoveringMap.monodromy σ e) γ).unop
  have h2 : hp.isCoveringMap.monodromy γ (hp.isCoveringMap.monodromy σ e) =
      hp.toPermFiber y g (hp.isCoveringMap.monodromy σ e) := Subtype.ext (by
    rw [hp.toPermFiber_apply_apply_coe]
    exact h1.symm)
  rw [h2, hp.monodromy_toPermFiber, hp.toPermFiber_apply_apply_coe,
    ← IsCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
    IsCoveringMap.monodromy_refl]
  rfl

/-- Moving the base lift by a deck transformation conjugates deck elements. -/
theorem deck_translate {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*}
    [Group H] [MulAction H E] {p : E → X} (hp : IsQuotientCoveringMap p H) {x : X}
    (e : p ⁻¹' {x}) (g : H) (γ : FundamentalGroup X x) :
    (hp.fundamentalGroupToMulOpposite (hp.toPermFiber x g e) γ).unop =
      g * (hp.fundamentalGroupToMulOpposite e γ).unop * g⁻¹ := by
  have := (hp.fundamentalGroupToMulOpposite_apply_eq_Iff (e := hp.toPermFiber x g e) (γ := γ)
    (g := MulOpposite.op (g * (hp.fundamentalGroupToMulOpposite e γ).unop * g⁻¹))).2 (by
      rw [MulOpposite.unop_op, hp.toPermFiber_apply_apply_coe, hp.monodromy_toPermFiber,
        hp.toPermFiber_apply_apply_coe, ← hp.unop_fundamentalGroupToMulOpposite_smul, mul_smul,
        mul_smul, inv_smul_smul])
  rw [this, MulOpposite.unop_op]

/-- Casting a path class along endpoint equalities and back is the identity. -/
theorem quotient_cast_cast_self {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    (q : Path.Homotopic.Quotient a b) (h₁ : a' = a) (h₂ : b' = b) (h₃ : a = a') (h₄ : b = b') :
    (q.cast h₁ h₂).cast h₃ h₄ = q := by
  subst h₁
  subst h₂
  induction q using Path.Homotopic.Quotient.ind with | mk q => rfl

/-- The deck element of the projection of a path from `o` to `k • o` is `k`. -/
theorem deck_of_path {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*}
    [Group H] [MulAction H E] {p : E → X} (hp : IsQuotientCoveringMap p H) {x : X} {o o' : E}
    (ho : p o = x) (ho' : p o' = x) (lam : Path o o') (k : H) (hk : k • o = o') :
    (hp.fundamentalGroupToMulOpposite ⟨o, ho⟩
      (((Path.Homotopic.Quotient.mk lam).map ⟨p, hp.continuous⟩).cast ho.symm ho'.symm :
        Path.Homotopic.Quotient x x)).unop = k := by
  have hm := hp.isCoveringMap.monodromy_eq_of_map_eq
    (γ := (((Path.Homotopic.Quotient.mk lam).map ⟨p, hp.continuous⟩).cast ho.symm ho'.symm :
      Path.Homotopic.Quotient x x)) (ex := ⟨o, ho⟩) (ey := ⟨o', ho'⟩)
    (Path.Homotopic.Quotient.mk lam) (quotient_cast_cast_self _ _ _ _ _).symm
  have := (hp.fundamentalGroupToMulOpposite_apply_eq_Iff (e := (⟨o, ho⟩ : p ⁻¹' {x}))
    (g := MulOpposite.op k)).2 (by rw [hm, MulOpposite.unop_op]; exact hk)
  rw [this, MulOpposite.unop_op]

/-- Winding numbers are invariant under conjugation by paths. -/
theorem windingHom_conj {Y : Type*} [TopologicalSpace Y] (f : C(Y, {z : ℂ // z ≠ 0}))
    {y y' : Y} (c c' : ℂ) (hc : Complex.exp c = f y) (hc' : Complex.exp c' = f y') (σ : Path y y')
    (γ : Path y' y') :
    windingHom f y c hc (Path.Homotopic.Quotient.mk ((σ.trans γ).trans σ.symm)) =
      windingHom f y' c' hc' (Path.Homotopic.Quotient.mk γ) := by
  set hp := Complex.isAddQuotientCoveringMap_exp.toMultiplicative
  set e : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {f y} := ⟨c, Subtype.ext hc⟩
  set e' : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {f y'} := ⟨c', Subtype.ext hc'⟩
  have hmap : FundamentalGroup.map f y (Path.Homotopic.Quotient.mk ((σ.trans γ).trans σ.symm)) =
      (((Path.Homotopic.Quotient.mk (σ.map f.continuous)).trans
        (FundamentalGroup.map f y' (Path.Homotopic.Quotient.mk γ))).trans
          (Path.Homotopic.Quotient.mk (σ.map f.continuous)).symm :
            Path.Homotopic.Quotient (f y) (f y)) := by
    change Path.Homotopic.Quotient.mk (((σ.trans γ).trans σ.symm).map f.continuous) = _
    rw [Path.map_trans, Path.map_trans]
    rfl
  obtain ⟨g, hg⟩ := hp.exists_toPermFiber_eq e'
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (σ.map f.continuous)) e)
  have key : (hp.fundamentalGroupToMulOpposite e
      (FundamentalGroup.map f y (Path.Homotopic.Quotient.mk ((σ.trans γ).trans σ.symm)))) =
      hp.fundamentalGroupToMulOpposite e' (FundamentalGroup.map f y' (Path.Homotopic.Quotient.mk γ)) := by
    rw [hmap, deck_conj, ← hg]
    apply MulOpposite.unop_injective
    rw [deck_translate]
    exact mul_inv_cancel_comm _ _
  change Multiplicative.ofAdd (periodIndex (Multiplicative.toAdd
    ((hp.fundamentalGroupToMulOpposite e (FundamentalGroup.map f y _)).unop))) =
    Multiplicative.ofAdd (periodIndex (Multiplicative.toAdd
    ((hp.fundamentalGroupToMulOpposite e' (FundamentalGroup.map f y' _)).unop)))
  rw [key]

/-- Punctured discs are path connected. -/
theorem pDisc_pathConnected {c : ℂ} (hc : c = 0 ∨ c = 1) : PathConnectedSpace (pDisc c) :=
  have := PuncturedPlaneCyclic.puncturedBall_pathConnectedSpace (1/2) (by norm_num)
  (pDiscHomeomorph hc).symm.surjective.pathConnectedSpace (pDiscHomeomorph hc).symm.continuous

/-- A round circle about the puncture winds once. -/
theorem pDisc_circle_wind {c : ℂ} (hc : c = 0 ∨ c = 1) {r : ℝ} (hr0 : 0 < r)
    (z : pDisc c) (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1.1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) :
    pDiscWind hc z (Path.Homotopic.Quotient.mk C) = Multiplicative.ofAdd 1 := by
  have hz : z.1.1 - c = r := by
    have := hC 0
    rw [C.source] at this
    rw [this]
    simp
  have hlog : Complex.log (z.1.1 - c) = ((Real.log r : ℝ) : ℂ) := by
    rw [hz, Complex.ofReal_log hr0.le]
  let Γ : Path (Complex.log (z.1.1 - c)) (Complex.log (z.1.1 - c) + 2 * Real.pi * Complex.I) :=
    cPath (fun t => Complex.log (z.1.1 - c) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (by fun_prop) (by simp) (by simp)
  refine windingHom_mk _ _ _ _ C Γ fun t => ?_
  change Complex.exp (Complex.log (z.1.1 - c) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
    (C t).1.1 - c
  rw [hlog, exp_log_real hr0, hC t]
  push_cast
  ring_nf

/-- A round circle of radius less than `1/2` about `c` lies in the punctured disc about `c`. -/
theorem circle_in_pDisc {c : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2) {z : {z : ℂ // z ≠ 0 ∧ z ≠ 1}}
    (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    (t : unitInterval) : C t ∈ pDisc c := by
  change ‖(C t).1 - c‖ < 1/2
  rw [hC t, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr

end RiemannSurface.PuncturedDisc
