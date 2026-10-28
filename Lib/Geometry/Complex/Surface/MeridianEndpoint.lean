/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.Covering
/-!
# Endpoints of positive meridians

A faithful rotation chart identifies the local quotient with a power map. A local
logarithm of its nonvanishing holomorphic factor shows that the positive rotation
arc projects to a loop of winding number one. Lifting a based tail then conjugates
its endpoint. Finite and infinite positive meridians are preserved by conjugation.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
universe u v
namespace RiemannSurface
open ComplexGeometry
namespace MeridianEndpoint
private theorem quotient_symm_trans' {x y z : TwicePuncturedPlane} (a : Path.Homotopic.Quotient x y)
    (c : Path.Homotopic.Quotient y z) : (a.trans c).symm = c.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

private theorem period_zsmul_inj {k m : ℤ}
    (h : k • (2 * Real.pi * Complex.I : ℂ) = m • (2 * Real.pi * Complex.I)) : k = m := by
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [zsmul_eq_mul, zsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hne h

/-- The integer coefficient of a period `k • 2πi`. -/
private def periodIndex : AddSubgroup.zmultiples (2 * Real.pi * Complex.I) →+ ℤ where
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

private theorem periodIndex_eq (g : AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) (k : ℤ)
    (hk : (g : ℂ) = k * (2 * Real.pi * Complex.I)) : periodIndex g = k := by
  change Classical.choose (AddSubgroup.mem_zmultiples_iff.1 g.2) = k
  apply period_zsmul_inj
  rw [Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.1 g.2), hk, zsmul_eq_mul]

/-- The winding number of loops under a map to the punctured plane. -/
private def windingHom {Y : Type*} [TopologicalSpace Y] (f : C(Y, {z : ℂ // z ≠ 0})) (y : Y)
    (c : ℂ) (hc : Complex.exp c = f y) : FundamentalGroup Y y →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative periodIndex).comp
    ((MulOpposite.opMulEquiv).symm.toMonoidHom.comp
      ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
        (⟨c, Subtype.ext hc⟩ : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {f y})).comp
        (FundamentalGroup.map f y)))

/-- A loop whose image lifts along the exponential from `c` to `c + 2πi` winds once. -/
private theorem windingHom_mk {Y : Type*} [TopologicalSpace Y] (f : C(Y, {z : ℂ // z ≠ 0}))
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

private def cPath {a c : ℂ} (f : unitInterval → ℂ) (hf : Continuous f) (h0 : f 0 = a)
    (h1 : f 1 = c) : Path a c where
  toFun := f
  continuous_toFun := hf
  source' := h0
  target' := h1

private theorem exp_log_real {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Complex.exp ((Real.log r : ℂ) + θ * Complex.I) = r * Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

private def pDisc (c : ℂ) : TopologicalSpace.Opens TwicePuncturedPlane :=
  ⟨{z | ‖z.1 - c‖ < 1/2}, isOpen_lt (by fun_prop) continuous_const⟩

private theorem pDisc_ne {c : ℂ} (hc : c = 0 ∨ c = 1) (z : pDisc c) : z.1.1 - c ≠ 0 := by
  rcases hc with rfl | rfl
  · simpa using z.1.2.1
  · exact sub_ne_zero.2 z.1.2.2

/-- The displacement from the puncture, as a map to the punctured plane. -/
private def pDiscCoord {c : ℂ} (hc : c = 0 ∨ c = 1) : C(pDisc c, {z : ℂ // z ≠ 0}) :=
  ⟨fun z => ⟨z.1.1 - c, pDisc_ne hc z⟩, by fun_prop⟩

/-- The winding number about the puncture of loops in its punctured disc. -/
private def pDiscWind {c : ℂ} (hc : c = 0 ∨ c = 1) (y : pDisc c) :
    FundamentalGroup (pDisc c) y →* Multiplicative ℤ :=
  windingHom (pDiscCoord hc) y (Complex.log (y.1.1 - c)) (Complex.exp_log (pDisc_ne hc y))

/-- The punctured disc is homeomorphic to a standard punctured ball. -/
private def pDiscHomeomorph {c : ℂ} (hc : c = 0 ∨ c = 1) :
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
private theorem pDisc_cyclic {c : ℂ} (hc : c = 0 ∨ c = 1) (y : pDisc c) :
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
private theorem pDisc_eq_pow {c : ℂ} (hc : c = 0 ∨ c = 1) (y : pDisc c)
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

private theorem deck_conj {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*} [Group H]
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
private theorem deck_translate {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*}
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

private theorem quotient_cast_cast_self {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    (q : Path.Homotopic.Quotient a b) (h₁ : a' = a) (h₂ : b' = b) (h₃ : a = a') (h₄ : b = b') :
    (q.cast h₁ h₂).cast h₃ h₄ = q := by
  subst h₁
  subst h₂
  induction q using Path.Homotopic.Quotient.ind with | mk q => rfl

/-- The deck element of the projection of a path from `o` to `k • o` is `k`. -/
private theorem deck_of_path {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*}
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

private theorem windingHom_conj {Y : Type*} [TopologicalSpace Y] (f : C(Y, {z : ℂ // z ≠ 0}))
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
private theorem pDisc_pathConnected {c : ℂ} (hc : c = 0 ∨ c = 1) : PathConnectedSpace (pDisc c) :=
  have := PuncturedPlaneCyclic.puncturedBall_pathConnectedSpace (1/2) (by norm_num)
  (pDiscHomeomorph hc).symm.surjective.pathConnectedSpace (pDiscHomeomorph hc).symm.continuous

/-- A round circle about the puncture winds once. -/
private theorem pDisc_circle_wind {c : ℂ} (hc : c = 0 ∨ c = 1) {r : ℝ} (hr0 : 0 < r)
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

private theorem circle_in_pDisc {c : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2) {z : TwicePuncturedPlane}
    (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    (t : unitInterval) : C t ∈ pDisc c := by
  change ‖(C t).1 - c‖ < 1/2
  rw [hC t, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr

private theorem coarse_power
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    [ProperlyDiscontinuousSMul G S]
    (a : Atlas ℂ S) (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (hhol : Hol a.charts complexCharts (fun x : S => full (Quotient.mk _ x)))
    (p : S) (u : OpenPartialHomeomorph S ℂ) (c : RotationChart (G := G) a p u) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 (c.radius ^ c.order)) ∧
      (∀ z ∈ Metric.ball 0 c.radius,
        full (Quotient.mk _ (c.coordinate.symm z)) = H (z ^ c.order)) ∧
      H 0 = full (Quotient.mk _ p) ∧
      Set.InjOn H (Metric.ball 0 (c.radius ^ c.order)) := by
  let _ := a.charts
  let F : ℂ → ℂ := fun z => full (Quotient.mk _ (c.coordinate.symm z))
  have hF : DifferentiableOn ℂ F (Metric.ball 0 c.radius) := by
    intro z hz
    have hzt : z ∈ c.coordinate.target := by rwa [c.target]
    have hi : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 c.coordinate.symm z :=
      (c.inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt
        (c.coordinate.open_target.mem_nhds hzt)
    exact ((contMDiffAt_iff_contDiffAt.1 ((hhol _).comp z hi)).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hinv : ∀ ζ : ℂ, ζ ^ c.order = 1 → ∀ z ∈ Metric.ball 0 c.radius, F (ζ * z) = F z := by
    intro ζ hζ z hz
    obtain ⟨g, hg⟩ := (c.effective_image ζ).2 hζ
    have hzt : z ∈ c.coordinate.target := by rwa [c.target]
    have hq := c.coordinate.map_target hzt
    have heq : c.coordinate.symm (ζ * z) = g.val • c.coordinate.symm z := by
      rw [← hg, ← c.coordinate.right_inv hzt, ← c.equivariant g _ hq,
        c.coordinate.right_inv hzt, c.coordinate.left_inv (c.invariant g _ hq)]
    dsimp [F]
    rw [heq]
    congr 1
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g.val, rfl⟩)
  obtain ⟨H, hH, hFH⟩ := powerSeries_descent c.order c.order_pos c.radius c.radius_pos F hF hinv
  have hzero : c.coordinate.symm 0 = p := by
    rw [← c.value_center, c.coordinate.left_inv c.center]
  refine ⟨H, hH, hFH, ?_, ?_⟩
  · have h := hFH 0 (Metric.mem_ball_self c.radius_pos)
    simpa [F, hzero, zero_pow c.order_pos.ne'] using h.symm
  · intro x hx y hy hxy
    obtain ⟨wx, hwx⟩ := IsAlgClosed.exists_pow_nat_eq x c.order_pos
    obtain ⟨wy, hwy⟩ := IsAlgClosed.exists_pow_nat_eq y c.order_pos
    have hroot {z w : ℂ} (hz : z ∈ Metric.ball 0 (c.radius ^ c.order)) (hw : w ^ c.order = z) :
        w ∈ Metric.ball 0 c.radius := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [← hw, norm_pow] at hz
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) c.radius_pos.le c.order_pos.ne').mp hz
    have hwxr := hroot hx hwx
    have hwyr := hroot hy hwy
    have he : Quotient.mk (MulAction.orbitRel G S) (c.coordinate.symm wx) =
        Quotient.mk _ (c.coordinate.symm wy) := full.injective (by
      change F wx = F wy
      rw [hFH wx hwxr, hFH wy hwyr, hwx, hwy, hxy])
    have he' := congrArg (surfaceOrbitChart a c) he
    have hxt : wx ∈ c.coordinate.target := by rwa [c.target]
    have hyt : wy ∈ c.coordinate.target := by rwa [c.target]
    simpa only [surfaceOrbitChart_apply a c (c.coordinate.map_target hxt),
      surfaceOrbitChart_apply a c (c.coordinate.map_target hyt),
      c.coordinate.right_inv hxt, c.coordinate.right_inv hyt, hwx, hwy] using he'

private theorem local_coarse_log
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    [ProperlyDiscontinuousSMul G S]
    (a : Atlas ℂ S) (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (hhol : Hol a.charts complexCharts (fun x : S => full (Quotient.mk _ x)))
    (p : S) (u : OpenPartialHomeomorph S ℂ) (c : RotationChart (G := G) a p u)
    (v : ℂ) (hp : full (Quotient.mk _ p) = v) :
    ∃ ε > 0, ε < c.radius ∧ ∃ L : ℂ → ℂ,
      ContinuousOn L (Metric.ball 0 (ε ^ c.order)) ∧
      ∀ w ∈ Metric.ball 0 ε,
        full (Quotient.mk _ (c.coordinate.symm w)) = v + w ^ c.order * Complex.exp (L (w ^ c.order)) ∧
        ‖full (Quotient.mk _ (c.coordinate.symm w)) - v‖ < 1/2 := by
  obtain ⟨H, hH, hFH, hH0, hHi⟩ := coarse_power a full hhol p u c
  rw [hp] at hH0
  have hr : 0 < c.radius ^ c.order := pow_pos c.radius_pos _
  have hnh := Metric.ball_mem_nhds (0 : ℂ) hr
  have hHa : AnalyticAt ℂ H 0 := hH.analyticAt hnh
  have hd : deriv H 0 ≠ 0 := liftGerm_injective_deriv hHa hnh hHi
  let U := dslope (fun z => H z - v) 0
  have hUa : AnalyticAt ℂ U 0 :=
    ((Complex.differentiableOn_dslope hnh).mpr (hH.sub_const v)).analyticAt hnh
  have hU0 : U 0 ≠ 0 := by simpa [U, dslope_same, deriv_sub_const] using hd
  obtain ⟨δ, hδ, L, hL, hLU⟩ := liftGerm_analytic_unit_log hUa hU0
  have hHc : ContinuousAt H ((0 : ℂ) ^ c.order) := by
    simpa only [zero_pow c.order_pos.ne'] using hHa.continuousAt
  have hcont : ContinuousAt (fun w : ℂ => H (w ^ c.order)) 0 :=
    hHc.comp (f := fun w : ℂ => w ^ c.order) (continuous_id.pow c.order).continuousAt
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H (w ^ c.order) - v‖ < 1/2 := by
    have hval : H ((0 : ℂ) ^ c.order) = v := by rw [zero_pow c.order_pos.ne', hH0]
    exact (hcont.sub_const v).norm.eventually (gt_mem_nhds (by simp [hval]))
  have hpow : ∀ᶠ w : ℂ in 𝓝 0, ‖w ^ c.order‖ < δ :=
    ((continuous_id.pow c.order).continuousAt.norm).eventually
      (gt_mem_nhds (by simpa [zero_pow c.order_pos.ne'] using hδ))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (hsmall.and hpow)
  let ε := min (η/2) (c.radius/2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith [c.radius_pos])
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεr : ε < c.radius := lt_of_le_of_lt (min_le_right _ _) (by linarith [c.radius_pos])
  have hεδ : ε ^ c.order < δ := by
    have he : (ε : ℂ) ∈ Metric.ball 0 η := by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hε] using hεη
    have := (hηsub he).2
    simpa [norm_pow, abs_of_pos hε] using this
  refine ⟨ε, hε, hεr, L, hL.continuousOn.mono (Metric.ball_subset_ball hεδ.le), ?_⟩
  intro w hw
  have hwr := Metric.ball_subset_ball hεr.le hw
  have hwη := hηsub (Metric.ball_subset_ball hεη.le hw)
  have hwp : w ^ c.order ∈ Metric.ball 0 δ := by simpa [Metric.mem_ball, dist_zero_right] using hwη.2
  refine ⟨?_, ?_⟩
  · rw [hFH w hwr, hLU _ hwp]
    have h := sub_smul_dslope_of_zero (f := fun z : ℂ => H z - v) (a := 0) (by simp [hH0]) (w ^ c.order)
    have he : w ^ c.order * U (w ^ c.order) = H (w ^ c.order) - v := by
      simpa only [sub_zero, smul_eq_mul] using h
    linear_combination -he
  · rw [hFH w hwr]
    exact hwη.1

private theorem circle_conj_of_log {c : ℂ} (hc : c = 0 ∨ c = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2)
    {z z₁ : TwicePuncturedPlane} (C : Path z z) (C₁ : Path z₁ z₁)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    (hC₁m : ∀ t, C₁ t ∈ pDisc c)
    (d : ℂ) (hd : Complex.exp d = z₁.val - c)
    (D : Path d (d + 2 * Real.pi * Complex.I))
    (hD : ∀ t, Complex.exp (D t) = (C₁ t).val - c) :
    ∃ σ : Path z z₁, Path.Homotopic.Quotient.mk C = Path.Homotopic.Quotient.mk ((σ.trans C₁).trans σ.symm) := by
  have hCm := circle_in_pDisc hr0 hr C hC
  have hz : z ∈ pDisc c := C.source ▸ hCm 0
  have hz₁ : z₁ ∈ pDisc c := C₁.source ▸ hC₁m 0
  have := pDisc_pathConnected hc
  let ι : C(pDisc c, TwicePuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let C' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C
    hz hz hCm
  let C₁' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C₁
    hz₁ hz₁ hC₁m
  let σ' : Path (⟨z, hz⟩ : pDisc c) ⟨z₁, hz₁⟩ := PathConnectedSpace.somePath _ _
  have hα : pDiscWind hc ⟨z, hz⟩ (Path.Homotopic.Quotient.mk C') = Multiplicative.ofAdd 1 :=
    pDisc_circle_wind hc hr0 ⟨z, hz⟩ C' hC
  have hβ : pDiscWind hc ⟨z, hz⟩
      (Path.Homotopic.Quotient.mk ((σ'.trans C₁').trans σ'.symm)) = Multiplicative.ofAdd 1 :=
    (windingHom_conj (pDiscCoord hc) _ _ (Complex.exp_log (pDisc_ne hc ⟨z, hz⟩))
      hd σ' C₁').trans
        (windingHom_mk (pDiscCoord hc) ⟨z₁, hz₁⟩ d hd C₁' D hD)
  have hpow := pDisc_eq_pow hc ⟨z, hz⟩ (Path.Homotopic.Quotient.mk C') _ hβ
  rw [hα, toAdd_ofAdd, zpow_one] at hpow
  refine ⟨σ'.map ι.continuous, ?_⟩
  have := congrArg (FundamentalGroup.map ι ⟨z, hz⟩) hpow
  change Path.Homotopic.Quotient.mk (C'.map ι.continuous) =
    Path.Homotopic.Quotient.mk (((σ'.trans C₁').trans σ'.symm).map ι.continuous) at this
  rw [Path.map_trans, Path.map_trans] at this
  exact this

private theorem chart_free
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    [ProperlyDiscontinuousSMul G S]
    (a : Atlas ℂ S) (p : S) (u : OpenPartialHomeomorph S ℂ)
    (c : RotationChart (G := G) a p u) (hinj : Injective c.character)
    (q : S) (hq : q ∈ c.coordinate.source) (h0 : c.coordinate q ≠ 0) :
    ∀ k : G, k • q = q → k = 1 := by
  intro k hk
  have hkp : k ∈ MulAction.stabilizer G p := c.precise k ⟨q, ⟨q, hq, hk⟩, hq⟩
  have he := c.equivariant ⟨k, hkp⟩ q hq
  rw [hk] at he
  have hchar : (c.character ⟨k, hkp⟩ : ℂ) = 1 := mul_right_cancel₀ h0 (by simpa using he.symm)
  have h1 : (⟨k, hkp⟩ : MulAction.stabilizer G p) = 1 := hinj (by
    apply Units.ext
    simpa using hchar)
  exact congrArg Subtype.val h1

private theorem local_arc
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    [ProperlyDiscontinuousSMul G S]
    (a : Atlas ℂ S)
    (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x : S, x ∈ O ↔ ∀ g : G, g • x = x → g = 1)
    (P : O → TwicePuncturedPlane) (hP : IsQuotientCoveringMap P G)
    (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (hPf : ∀ x : O, (P x).val = full (Quotient.mk _ (x : S)))
    (hhol : Hol a.charts complexCharts (fun x : S => full (Quotient.mk _ x)))
    (p : S) (u : OpenPartialHomeomorph S ℂ) (c : RotationChart (G := G) a p u)
    (hinj : Function.Injective c.character) (hm : 2 ≤ c.order)
    (g : MulAction.stabilizer G p)
    (hchar : (c.character g : ℂ) = Complex.exp (2 * Real.pi * Complex.I / c.order))
    (v : ℂ) (hp : full (Quotient.mk _ p) = v) :
    ∃ (o : O) (C : Path (P o) (P o)),
      (hP.fundamentalGroupToMulOpposite ⟨o, rfl⟩ (Path.Homotopic.Quotient.mk C)).unop = g.val ∧
      (∀ t, C t ∈ pDisc v) ∧
      ∃ d : ℂ, Complex.exp d = (P o).val - v ∧
        ∃ D : Path d (d + 2 * Real.pi * Complex.I),
          ∀ t, Complex.exp (D t) = (C t).val - v := by
  have horder : 0 < c.order := by omega
  obtain ⟨ε, hε, hεr, L, hL, hloc⟩ := local_coarse_log a full hhol p u c v hp
  let ρ := ε / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρε : ρ < ε := by dsimp [ρ]; linarith
  have hm0 : (c.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr horder.ne'
  let arc : unitInterval → ℂ := fun t => (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ) / c.order)
  have harc : Continuous arc := by dsimp [arc]; fun_prop
  have hnorm (t : unitInterval) : ‖arc t‖ = ρ := by
    have he : (2 * Real.pi * Complex.I * (t : ℝ) / c.order : ℂ) =
        ((2 * Real.pi * t / c.order : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [arc, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hmem (t : unitInterval) : arc t ∈ Metric.ball 0 ε := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hρε
  have htarg (t : unitInterval) : arc t ∈ c.coordinate.target := by
    rw [c.target]
    exact Metric.ball_subset_ball hεr.le (hmem t)
  have hpow (t : unitInterval) : arc t ^ c.order =
      (ρ : ℂ) ^ c.order * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by
    dsimp [arc]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0]
  have hzero : arc 0 = ρ := by simp [arc]
  have hone : arc 1 = (c.character g : ℂ) * arc 0 := by
    simp [arc, hchar, mul_comm]
  have hfree' (t : unitInterval) : c.coordinate.symm (arc t) ∈ O :=
    (hfree _).mpr (chart_free a p u c hinj _ (c.coordinate.map_target (htarg t)) (by
      rw [c.coordinate.right_inv (htarg t)]
      intro he
      have := hnorm t
      rw [he, norm_zero] at this
      exact hρ.ne' this.symm))
  let o : O := ⟨c.coordinate.symm (arc 0), hfree' 0⟩
  have hend : c.coordinate.symm (arc 1) = g.val • (o : S) := by
    apply c.coordinate.injOn (c.coordinate.map_target (htarg 1)) (c.invariant g _ (c.coordinate.map_target (htarg 0)))
    rw [c.coordinate.right_inv (htarg 1), c.equivariant g _ (c.coordinate.map_target (htarg 0))]
    rw [c.coordinate.right_inv (htarg 0), hone]
  let lam : Path o (g.val • o) :=
    { toFun := fun t => ⟨c.coordinate.symm (arc t), hfree' t⟩
      continuous_toFun := (c.coordinate.symm.continuousOn.comp_continuous harc htarg).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by rw [hact]; exact hend) }
  have hPg : P (g.val • o) = P o := hP.map_smul g.val
  let C : Path (P o) (P o) := (lam.map hP.continuous).cast rfl hPg.symm
  refine ⟨o, C, ?_, ?_, ?_⟩
  · have he := deck_of_path hP (o := o) (o' := g.val • o) rfl hPg lam g.val rfl
    exact he
  · intro t
    change ‖(P (lam t)).val - v‖ < 1/2
    rw [hPf]
    exact (hloc _ (hmem t)).2
  · let d : ℂ := (c.order : ℂ) * Real.log ρ + L ((ρ : ℂ) ^ c.order)
    have hpw (t : unitInterval) : arc t ^ c.order ∈ Metric.ball 0 (ε ^ c.order) := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow, hnorm]
      exact pow_lt_pow_left₀ hρε hρ.le horder.ne'
    have hLc : Continuous (fun t : unitInterval => L (arc t ^ c.order)) :=
      hL.comp_continuous (harc.pow c.order) hpw
    have he0 : Complex.exp ((c.order : ℂ) * Real.log ρ) = (ρ : ℂ) ^ c.order := by
      rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hρ]
    have he1 : arc 1 ^ c.order = (ρ : ℂ) ^ c.order := by
      rw [hpow]
      simp [Complex.exp_two_pi_mul_I]
    let D : Path d (d + 2 * Real.pi * Complex.I) :=
      { toFun := fun t => (c.order : ℂ) * Real.log ρ + 2 * Real.pi * Complex.I * (t : ℝ) + L (arc t ^ c.order)
        continuous_toFun := (show Continuous (fun t : unitInterval =>
          (c.order : ℂ) * Real.log ρ + 2 * Real.pi * Complex.I * (t : ℝ)) by fun_prop).add hLc
        source' := by simp [d, hzero]
        target' := by simp [he1, d]; ring }
    have hD (t : unitInterval) : Complex.exp (D t) = (C t).val - v := by
      change Complex.exp ((c.order : ℂ) * Real.log ρ + 2 * Real.pi * Complex.I * (t : ℝ) + L (arc t ^ c.order)) =
        (P (lam t)).val - v
      rw [hPf]
      change Complex.exp ((c.order : ℂ) * Real.log ρ + 2 * Real.pi * Complex.I * (t : ℝ) + L (arc t ^ c.order)) =
        full (Quotient.mk _ (c.coordinate.symm (arc t))) - v
      rw [(hloc _ (hmem t)).1, add_sub_cancel_left, hpow]
      rw [Complex.exp_add, Complex.exp_add, he0]
    refine ⟨d, ?_, D, hD⟩
    simpa using hD 0

end MeridianEndpoint

/-- A positive meridian lifts to a conjugate of the positive local rotation. -/
theorem positive_meridian_endpoint_conjugate
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    [ProperlyDiscontinuousSMul G S]
    (a : Atlas ℂ S)
    (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x : S, x ∈ O ↔ ∀ g : G, g • x = x → g = 1)
    (P : O → TwicePuncturedPlane) (hP : IsQuotientCoveringMap P G)
    (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (hPf : ∀ x : O, (P x).val = full (Quotient.mk _ (x : S)))
    (hhol : Hol a.charts complexCharts (fun x : S => full (Quotient.mk _ x)))
    (p : S) (u : OpenPartialHomeomorph S ℂ) (c : RotationChart (G := G) a p u)
    (hinj : Function.Injective c.character) (hm : 2 ≤ c.order)
    (g : MulAction.stabilizer G p)
    (hchar : (c.character g : ℂ) = Complex.exp (2 * Real.pi * Complex.I / c.order))
    (v : ℂ) (hv : v = 0 ∨ v = 1) (hp : full (Quotient.mk _ p) = v)
    (x : O) (α : TraversalGroup (P x)) (hα : IsPositiveMeridian (P x) v α) :
    ∃ w : G, endpointHom P hP (P x) x rfl α = w * g.val * w⁻¹ := by
  obtain ⟨o, C₁, hdeck, hC₁m, d, hd, D, hD⟩ :=
    MeridianEndpoint.local_arc a O hact hfree P hP full hPf hhol p u c hinj hm g hchar v hp
  obtain ⟨r, hr0, hr, z, hz, q, C, hC, hα⟩ := hα
  obtain ⟨σ, hσ⟩ := MeridianEndpoint.circle_conj_of_log hv hr0 hr C C₁ hC hC₁m d hd D hD
  have heq : α.unop =
      ((Path.Homotopic.Quotient.mk (q.trans σ)).trans (Path.Homotopic.Quotient.mk C₁)).trans
        (Path.Homotopic.Quotient.mk (q.trans σ)).symm := by
    rw [hα, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hσ]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      MeridianEndpoint.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨w, hw⟩ := hP.exists_toPermFiber_eq (⟨o, rfl⟩ : P ⁻¹' {P o})
    (hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (q.trans σ)) ⟨x, rfl⟩)
  refine ⟨w, ?_⟩
  rw [endpointHom_apply, heq, MeridianEndpoint.deck_conj, ← hw,
    MeridianEndpoint.deck_translate, hdeck]

/-- Changing the based tail preserves a positive finite meridian. -/
theorem isPositiveMeridian_conjugate (b : TwicePuncturedPlane) (p : ℂ)
    (δ α : TraversalGroup b) (hα : IsPositiveMeridian b p α) :
    IsPositiveMeridian b p (δ * α * δ⁻¹) := by
  obtain ⟨σ, hσ⟩ := Path.Homotopic.Quotient.mk_surjective δ.unop
  obtain ⟨r, hr0, hr1, z, hz, q, c, hc, ha⟩ := hα
  refine ⟨r, hr0, hr1, z, hz, σ.trans q, c, hc, ?_⟩
  simp only [MulOpposite.unop_mul, MulOpposite.unop_inv]
  rw [← hσ, ha, FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    MeridianEndpoint.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]

/-- Changing the based tail preserves a positive meridian at infinity. -/
theorem isPositiveInfinityMeridian_conjugate (b : TwicePuncturedPlane)
    (δ α : TraversalGroup b) (hα : IsPositiveInfinityMeridian b α) :
    IsPositiveInfinityMeridian b (δ * α * δ⁻¹) := by
  obtain ⟨σ, hσ⟩ := Path.Homotopic.Quotient.mk_surjective δ.unop
  obtain ⟨r, hr, z, hz, q, c, hc, ha⟩ := hα
  refine ⟨r, hr, z, hz, σ.trans q, c, hc, ?_⟩
  simp only [MulOpposite.unop_mul, MulOpposite.unop_inv]
  rw [← hσ, ha, FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    MeridianEndpoint.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]

end RiemannSurface
end
