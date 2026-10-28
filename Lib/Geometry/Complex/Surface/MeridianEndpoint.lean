/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.Covering
import Lib.Geometry.Complex.Surface.PuncturedDiscWinding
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
open ComplexGeometry PuncturedDisc
namespace MeridianEndpoint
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
      PuncturedDisc.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨w, hw⟩ := hP.exists_toPermFiber_eq (⟨o, rfl⟩ : P ⁻¹' {P o})
    (hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (q.trans σ)) ⟨x, rfl⟩)
  refine ⟨w, ?_⟩
  rw [endpointHom_apply, heq, PuncturedDisc.deck_conj, ← hw,
    PuncturedDisc.deck_translate, hdeck]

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
    PuncturedDisc.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]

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
    PuncturedDisc.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]

end RiemannSurface
end
