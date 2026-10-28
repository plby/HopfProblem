/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.FiniteAffine
import Lib.Geometry.Complex.BaseChange
import Lib.Geometry.Complex.Surface.PeriodProjection
import Lib.Geometry.Complex.Surface.CyclicDescent

/-!
# Finite affine quotients over a disc

The rotation `z ↦ ζ z` of the disc `Δ_r` by a primitive `m`-th root of unity generates an action
of `ℤ/m` (`rotationAction`, `rotationAction_formula`); the orbit space is the disc `Δ_{r^m}`
through `z ↦ z^m` (`discPowerQuotient`, `discPowerQuotient_formula`), and an invariant holomorphic
function on `Δ_r` is a holomorphic function of `z^m` (`disc_invariant_holomorphic_factor`).

For finite affine data over `Δ_r` whose base map is the rotation, the quotient of the torus family
carries the holomorphic projection `[(z, x)] ↦ z^m` (`discProjection`, `discProjection_formula`,
`discProjection_holomorphic`). In the quotient charts the projection is the `m`-th power of the
first coordinate (`discProjection_local_equation`), so the central fibre has multiplicity `m`, and
the reduced central fibre is a complex submanifold cut out by the first coordinate
(`zero_slice_atlas`, `discProjection_reduced_fibre`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
/-- The open disc of radius `r` about `0` in `ℂ`. -/
def discOpen (r : ℝ) : Opens ℂ := ⟨Metric.ball 0 r,Metric.isOpen_ball⟩
/-- The complex structure of the disc, inherited from `ℂ`. -/
def discAtlas (r : ℝ) : Atlas ℂ (discOpen r) :=
  restrictedAtlas ⟨inferInstance,inferInstance⟩ (discOpen r)

/-- Membership in the open disc of radius `ρ`. -/
theorem mem_discOpen_iff (ρ : ℝ) (w : ℂ) :
    w ∈ discOpen ρ ↔ ‖w‖ < ρ := by
  show w ∈ Metric.ball (0 : ℂ) ρ ↔ _
  rw [Metric.mem_ball, dist_zero_right]

private theorem rotate_mem {r : ℝ} {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (k : ℕ) (z : discOpen r) : ζ^k*z.val ∈ discOpen r := by
  show ζ^k*z.val ∈ Metric.ball (0 : ℂ) r
  have hz : z.val ∈ Metric.ball (0 : ℂ) r := z.property
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, one_mul]
  exact hz

private theorem root_pow_mod {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (k : ℕ) :
    ζ^(k % m) = ζ^k := by
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

/-- The action of `ℤ/m` on the disc in which the residue `k` rotates by `ζ^k`. -/
def rotationAction (r : ℝ) (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) :
    MulAction (Multiplicative (ZMod m)) (discOpen r) where
  smul g z := ⟨ζ^(Multiplicative.toAdd g).val*z.val, rotate_mem hm hζ _ z⟩
  one_smul z := by
    apply Subtype.ext
    show ζ^(Multiplicative.toAdd (1 : Multiplicative (ZMod m))).val*z.val = z.val
    rw [toAdd_one, ZMod.val_zero, pow_zero, one_mul]
  mul_smul g h z := by
    have _n : NeZero m := ⟨hm.ne'⟩
    apply Subtype.ext
    show ζ^(Multiplicative.toAdd (g*h)).val*z.val =
      ζ^(Multiplicative.toAdd g).val*(ζ^(Multiplicative.toAdd h).val*z.val)
    rw [toAdd_mul, ZMod.val_add, root_pow_mod hζ, pow_add, mul_assoc]

/-- The residue `k` rotates the disc by `ζ^k`. -/
theorem rotationAction_formula (r : ℝ) (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (k : ℕ) (z : discOpen r) :
    letI := rotationAction r m hm ζ hζ
    ((Multiplicative.ofAdd (k : ZMod m) • z : discOpen r)).val=ζ^k*z.val := by
  have _n : NeZero m := ⟨hm.ne'⟩
  show ζ^(Multiplicative.toAdd (Multiplicative.ofAdd (k : ZMod m))).val*z.val = ζ^k*z.val
  rw [toAdd_ofAdd, ZMod.val_natCast, root_pow_mod hζ]

private theorem rotation_orbit_pow (r : ℝ) (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (g : Multiplicative (ZMod m)) (z : discOpen r) :
    letI := rotationAction r m hm ζ hζ
    (g • z).val^m = z.val^m := by
  show (ζ^(Multiplicative.toAdd g).val*z.val)^m = z.val^m
  rw [mul_pow, ← pow_mul, mul_comm (Multiplicative.toAdd g).val m, pow_mul, hζ.pow_eq_one, one_pow,
    one_mul]

private theorem power_mem {r : ℝ} {m : ℕ} (hm : 0 < m) (z : discOpen r) :
    z.val^m ∈ discOpen (r^m) := by
  have hz : z.val ∈ Metric.ball (0 : ℂ) r := z.property
  show z.val^m ∈ Metric.ball (0 : ℂ) (r^m)
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [norm_pow]
  exact pow_lt_pow_left₀ hz (norm_nonneg _) hm.ne'

/-- The orbit space of the rotation action is the disc of radius `r^m` through `z ↦ z^m`. -/
def discPowerQuotient (r : ℝ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) :
    letI := rotationAction r m hm ζ hζ
    MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) (discOpen r) ≃ₜ discOpen (r^m) :=
  letI := rotationAction r m hm ζ hζ
  let Φ : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) (discOpen r) → discOpen (r^m) :=
    Quotient.lift (fun z : discOpen r => (⟨z.val^m, power_mem hm z⟩ : discOpen (r^m)))
      (fun z z' h => by
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        apply Subtype.ext
        show z.val^m = z'.val^m
        rw [← hg, rotation_orbit_pow])
  have hinj : Function.Injective Φ := by
    have _n : NeZero m := ⟨hm.ne'⟩
    intro x x'
    induction x using Quotient.inductionOn with
    | h z =>
    induction x' using Quotient.inductionOn with
    | h z' =>
    intro hzz
    have hpow : z.val^m = z'.val^m := congrArg Subtype.val hzz
    apply Quotient.sound
    show MulAction.orbitRel (Multiplicative (ZMod m)) (discOpen r) z z'
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    by_cases h0 : z'.val = 0
    · have hz0 : z.val = 0 := by
        rw [h0, zero_pow hm.ne'] at hpow
        exact (pow_eq_zero_iff hm.ne').1 hpow
      exact ⟨1, by rw [one_smul]; exact Subtype.ext (h0.trans hz0.symm)⟩
    · obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := z.val / z'.val)
        (by rw [div_pow, hpow, div_self (pow_ne_zero _ h0)])
      refine ⟨Multiplicative.ofAdd (k : ZMod m), Subtype.ext ?_⟩
      rw [rotationAction_formula, hk, div_mul_cancel₀ _ h0]
  have hsurj : Function.Surjective Φ := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v hm
    have hwball : w ∈ discOpen r := by
      change v ∈ Metric.ball (0 : ℂ) (r^m) at hv
      show w ∈ Metric.ball (0 : ℂ) r
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [← hw, norm_pow] at hv
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne').1 hv
    exact ⟨Quotient.mk _ ⟨w, hwball⟩, Subtype.ext hw⟩
  have hcont : Continuous Φ :=
    Continuous.quotient_lift ((continuous_subtype_val.pow m).subtype_mk _) _
  have hopen : IsOpenMap Φ := by
    intro U hU
    have hpre : IsOpen ((Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m)) (discOpen r))) ⁻¹' U) :=
      hU.preimage continuous_quotient_mk'
    have hA : IsOpen (Subtype.val '' ((Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m))
        (discOpen r))) ⁻¹' U)) :=
      (discOpen r).isOpen.isOpenMap_subtype_val _ hpre
    have hpowopen : IsOpenMap (fun z : ℂ => z^m) := by
      refine ((analyticOnNhd_id (𝕜 := ℂ) (s := univ)).pow m).is_constant_or_isOpenMap.resolve_left ?_
      rintro ⟨w, hw⟩
      have h₀ : (0 : ℂ)^m = w := hw 0
      have h₁ : (1 : ℂ)^m = w := hw 1
      rw [zero_pow hm.ne'] at h₀
      rw [one_pow] at h₁
      exact one_ne_zero (h₁.trans h₀.symm)
    have heq : Φ '' U = Subtype.val ⁻¹' ((fun z : ℂ => z^m) '' (Subtype.val ''
        ((Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m)) (discOpen r))) ⁻¹' U))) := by
      ext ⟨v, hv⟩
      constructor
      · rintro ⟨x, hx, hxv⟩
        induction x using Quotient.inductionOn with
        | h z => exact ⟨z.val, ⟨z, hx, rfl⟩, congrArg Subtype.val hxv⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzv⟩
        exact ⟨Quotient.mk _ z, hz, Subtype.ext hzv⟩
    rw [heq]
    exact (hpowopen _ hA).preimage continuous_subtype_val
  (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

/-- The orbit of `z` corresponds to `z^m`. -/
theorem discPowerQuotient_formula (r : ℝ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (z : discOpen r) :
    letI := rotationAction r m hm ζ hζ
    (discPowerQuotient r hr m hm ζ hζ (Quotient.mk _ z)).val=z.val^m := rfl

/-- A holomorphic function on the disc invariant under the rotations is a holomorphic function of
`z^m`. -/
theorem disc_invariant_holomorphic_factor (r : ℝ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (f : discOpen r → ℂ)
    (hf : Hol (discAtlas r).charts (inferInstance : ChartedSpace ℂ ℂ) f)
    (hinv : letI := rotationAction r m hm ζ hζ
      ∀ (g : Multiplicative (ZMod m)) (z : discOpen r), f (g • z)=f z) :
    ∃ g : discOpen (r^m) → ℂ, Hol (discAtlas (r^m)).charts (inferInstance : ChartedSpace ℂ ℂ) g ∧
      (letI := rotationAction r m hm ζ hζ
       ∀ z : discOpen r, g (discPowerQuotient r hr m hm ζ hζ (Quotient.mk _ z))=f z) := by
  classical
  let f' : ℂ → ℂ := fun z => if h : z ∈ discOpen r then f ⟨z, h⟩ else 0
  have hff' : (fun z : discOpen r => f' z) = f := by
    funext z
    simp only [f', dif_pos z.property]
  have hdiff : ContDiffOn ℂ 1 f' (Metric.ball 0 r) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (ComplexManifold.holomorphic_on_open_iff (discOpen r) f').2 ?_
    rw [hff']
    exact hf
  have han : AnalyticOnNhd ℂ f' (Metric.ball 0 r) :=
    (hdiff.differentiableOn one_ne_zero).analyticOnNhd Metric.isOpen_ball
  have he : ∀ z ∈ Metric.ball (0 : ℂ) r, f' (ζ*z) = ζ^0 * f' z := by
    intro z hz
    let _i := rotationAction r m hm ζ hζ
    have hζz : ζ*z ∈ discOpen r := by
      simpa using rotate_mem hm hζ 1 ⟨z, hz⟩
    have h1 := hinv (Multiplicative.ofAdd ((1 : ℕ) : ZMod m)) ⟨z, hz⟩
    have hval : (Multiplicative.ofAdd ((1 : ℕ) : ZMod m) • (⟨z, hz⟩ : discOpen r)) =
        ⟨ζ*z, hζz⟩ := Subtype.ext (by rw [rotationAction_formula, pow_one])
    rw [hval] at h1
    have hz' : z ∈ discOpen r := hz
    simp only [f', dif_pos hζz, dif_pos hz', pow_zero, one_mul]
    exact h1
  obtain ⟨F, hF, hFeq⟩ := cyclic_character_descent m 0 hm hm ζ hζ r hr f' han he
  refine ⟨fun w => F w.val, ?_, fun z => ?_⟩
  · have hFd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 F (discOpen (r^m)) :=
      contMDiffOn_iff_contDiffOn.2 (hF.contDiffOn (n := 1) Metric.isOpen_ball.uniqueDiffOn)
    exact (ComplexManifold.holomorphic_on_open_iff (discOpen (r^m)) F).1 hFd
  · show F (z.val^m) = f z
    rw [← hff']
    have h := hFeq z.val z.property
    rw [pow_zero, one_mul] at h
    exact h.symm

/-- A zero set which near each of its points is the vanishing of the first coordinate of a
holomorphic chart, in which the function is a power of that coordinate, is a complex submanifold
modelled on the second factor, with holomorphic inclusion. -/
theorem zero_slice_atlas {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : Type u} [TopologicalSpace N] (c : Atlas E N) (f : N → ℂ) {m : ℕ} (hm : 0 < m)
    (hloc : ∀ q : N, f q = 0 → ∃ φ : OpenPartialHomeomorph N (ℂ × F), q ∈ φ.source ∧
      HolOn c.charts (inferInstance : ChartedSpace (ℂ × F) (ℂ × F)) φ φ.source ∧
      HolOn (inferInstance : ChartedSpace (ℂ × F) (ℂ × F)) c.charts φ.symm φ.target ∧
      ∀ p ∈ φ.source, f p = (φ p).1 ^ m) :
    ∃ a : Atlas F {q : N // f q = 0}, Hol a.charts c.charts Subtype.val := by
  classical
  let Z := {q : N // f q = 0}
  let φ : Z → OpenPartialHomeomorph N (ℂ × F) := fun z => (hloc z.val z.property).choose
  have hφ : ∀ z : Z, z.val ∈ (φ z).source ∧
      HolOn c.charts (inferInstance : ChartedSpace (ℂ × F) (ℂ × F)) (φ z) (φ z).source ∧
      HolOn (inferInstance : ChartedSpace (ℂ × F) (ℂ × F)) c.charts (φ z).symm (φ z).target ∧
      ∀ p ∈ (φ z).source, f p = ((φ z) p).1 ^ m :=
    fun z => (hloc z.val z.property).choose_spec
  have h0 : ∀ (z : Z) (y : N), y ∈ (φ z).source → f y = 0 → ((φ z) y).1 = 0 :=
    fun z y hy hfy => (pow_eq_zero_iff hm.ne').1 (((hφ z).2.2.2 y hy).symm.trans hfy)
  have hinv0 : ∀ (z : Z) (v : F), ((0 : ℂ), v) ∈ (φ z).target → f ((φ z).symm (0, v)) = 0 := by
    intro z v hv
    rw [(hφ z).2.2.2 _ ((φ z).map_target hv), (φ z).right_inv hv, zero_pow hm.ne']
  have hpt : ∀ (z x : Z), x.val ∈ (φ z).source → ((0 : ℂ), ((φ z) x.val).2) = (φ z) x.val :=
    fun z x hx => Prod.ext (h0 z x.val hx x.property).symm rfl
  -- the slice chart through the chart at `z`
  let slice : Z → OpenPartialHomeomorph Z F := fun z =>
    { toFun := fun x => ((φ z) x.val).2
      invFun := fun v => if hv : ((0 : ℂ), v) ∈ (φ z).target then
        ⟨(φ z).symm (0, v), hinv0 z v hv⟩ else z
      source := {x | x.val ∈ (φ z).source}
      target := {v | ((0 : ℂ), v) ∈ (φ z).target}
      map_source' := by
        intro x hx
        change ((0 : ℂ), ((φ z) x.val).2) ∈ (φ z).target
        rw [hpt z x hx]
        exact (φ z).map_source hx
      map_target' := by
        intro v hv
        change ((0 : ℂ), v) ∈ (φ z).target at hv
        simp only [dif_pos hv]
        exact (φ z).map_target hv
      left_inv' := by
        intro x hx
        have ht : ((0 : ℂ), ((φ z) x.val).2) ∈ (φ z).target :=
          (hpt z x hx) ▸ (φ z).map_source hx
        simp only [dif_pos ht]
        apply Subtype.ext
        change (φ z).symm (0, ((φ z) x.val).2) = x.val
        rw [hpt z x hx]
        exact (φ z).left_inv hx
      right_inv' := by
        intro v hv
        change ((0 : ℂ), v) ∈ (φ z).target at hv
        simp only [dif_pos hv]
        rw [(φ z).right_inv hv]
      open_source := (φ z).open_source.preimage continuous_subtype_val
      open_target := (φ z).open_target.preimage (continuous_const.prodMk continuous_id)
      continuousOn_toFun := continuous_snd.comp_continuousOn
        ((φ z).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        apply ((φ z).symm.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => hv)).congr
        intro v hv
        change ((0 : ℂ), v) ∈ (φ z).target at hv
        simp only [Function.comp_apply, dif_pos hv]
        rfl }
  have hslice_symm : ∀ (z : Z) (v : F), v ∈ (slice z).target →
      ((slice z).symm v).val = (φ z).symm (0, v) := by
    intro z v hv
    change ((0 : ℂ), v) ∈ (φ z).target at hv
    have h : (slice z).symm v = ⟨(φ z).symm (0, v), hinv0 z v hv⟩ := dif_pos hv
    exact congrArg Subtype.val h
  let cZ : ChartedSpace F Z :=
    { atlas := Set.range slice
      chartAt := slice
      mem_chart_source := fun z => ((hφ z).1 : z.val ∈ _)
      chart_mem_atlas := fun z => ⟨z, rfl⟩ }
  let _c := c.charts
  have hman : @IsManifold ℂ _ F _ _ F _ 𝓘(ℂ, F) 1 Z _ cZ := by
    let _z := cZ
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have hS (v : F) (hv : v ∈ ((slice x).symm.trans (slice y)).source) :
        ((0 : ℂ), v) ∈ (φ x).target ∧ (φ x).symm (0, v) ∈ (φ y).source := by
      refine ⟨hv.1, ?_⟩
      have hh : ((slice x).symm v).val ∈ (φ y).source := hv.2
      rwa [hslice_symm x v hv.1] at hh
    have hfirst : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, E) 1 (fun v => (φ x).symm (0, v))
        ((slice x).symm.trans (slice y)).source :=
      ((hφ x).2.2.1 : ContMDiffOn 𝓘(ℂ, ℂ × F) 𝓘(ℂ, E) 1 _ _).comp
        ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn) (fun v hv => (hS v hv).1)
    have hsecond := ((hφ y).2.1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ × F) 1 _ _).comp hfirst
      (fun v hv => (hS v hv).2)
    have hfull : ContDiffOn ℂ 1 (fun v => ((φ y) ((φ x).symm (0, v))).2)
        ((slice x).symm.trans (slice y)).source :=
      (contDiff_snd.contMDiff.comp_contMDiffOn hsecond).contDiffOn
    have heq : ContDiffOn ℂ 1 ((slice x).symm.trans (slice y))
        ((slice x).symm.trans (slice y)).source := by
      apply hfull.congr
      intro v hv
      change ((φ y) ((slice x).symm v).val).2 = _
      rw [hslice_symm x v hv.1]
    simpa only [mfld_simps] using heq
  refine ⟨⟨cZ, hman⟩, ?_⟩
  let _z := cZ
  have _hm := hman
  show ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) 1 (Subtype.val : Z → N)
  intro x
  let s := slice x
  have hx : x ∈ s.source := ((hφ x).1 : x.val ∈ _)
  have hc : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) 1 s x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
  have ht : ((0 : ℂ), s x) ∈ (φ x).target := s.map_source hx
  have hslicem : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) 1 (fun v => (φ x).symm (0, v)) (s x) :=
    (((hφ x).2.2.1 : ContMDiffOn 𝓘(ℂ, ℂ × F) 𝓘(ℂ, E) 1 _ _).contMDiffAt
      ((φ x).open_target.mem_nhds ht)).comp (s x)
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hcomp := hslicem.comp x hc
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds hx] with y hy
  change y.val = (φ x).symm (0, ((φ x) y.val).2)
  rw [hpt x y hy]
  exact ((φ x).left_inv hy).symm

section Disc
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {R : RealForm V W} {r : ℝ} (hr : 0 < r)
variable (P : HolomorphicPeriodFamily F (discAtlas r) R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable {m : ℕ} (D : AffineData P Λ m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
variable (hb : ∀ z : discOpen r, (D.base z).val=ζ*z.val)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] in
include hb hζ in
/-- Under the affine action the base coordinate is rotated, so its `m`-th power is invariant. -/
private theorem affine_base_pow (g : Multiplicative (ZMod m)) (p : (discOpen r) × (V ⧸ Λ)) :
    letI := affineAction D
    ((g • p).1.val)^m = p.1.val^m := by
  have hiter : ∀ (k : ℕ) (z : discOpen r), ((D.base : discOpen r → discOpen r)^[k] z).val =
      ζ^k*z.val := by
    intro k
    induction k with
    | zero => intro z; rw [Function.iterate_zero_apply, pow_zero, one_mul]
    | succ k ih => intro z; rw [Function.iterate_succ_apply', hb, ih]; ring
  rw [affineAction_fst, hiter, mul_pow, ← pow_mul, mul_comm _ m, pow_mul, hζ.pow_eq_one, one_pow,
    one_mul]

/-- The projection `[(z, x)] ↦ z^m` from the affine quotient of the torus family over the disc. -/
def discProjection (hr : 0 < r) (P : HolomorphicPeriodFamily F (discAtlas r) R)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (D : AffineData P Λ m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (hb : ∀ z : discOpen r, (D.base z).val=ζ*z.val) :
    letI := affineAction D
    MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) ((discOpen r) × (V ⧸ Λ)) → ℂ :=
  letI := affineAction D
  Quotient.lift (fun p : (discOpen r) × (V ⧸ Λ) => p.1.val^m) (fun p p' h => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    show p.1.val^m = p'.1.val^m
    rw [← hg, affine_base_pow (D := D) (hζ := hζ) (hb := hb)])

/-- The projection of the orbit of `(z, x)` is `z^m`. -/
theorem discProjection_formula (z : discOpen r) (x : V ⧸ Λ) :
    letI := affineAction D
    discProjection hr P Λ D ζ hζ hb (Quotient.mk _ (z,x))=z.val^m := rfl

/-- The projection to the quotient disc coordinate is holomorphic. -/
theorem discProjection_holomorphic :
    letI := affineAction D
    Hol (affineAtlas D).charts (inferInstance : ChartedSpace ℂ ℂ)
      (discProjection hr P Λ D ζ hζ hb) := by
  let _i := affineAction D
  have hcov := affineAtlas_cover D
  have hfst := (torus_projection P Λ).1
  have hval := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ) (discOpen r)
  let _t := (torusAtlas P Λ).charts
  let _d := (discAtlas r).charts
  let _q := (affineAtlas D).charts
  have hlift : ContMDiff 𝓘(ℂ, ℂ × F) 𝓘(ℂ) 1
      (discProjection hr P Λ D ζ hζ hb ∘ Quotient.mk _) := by
    have h₁ : ContMDiff 𝓘(ℂ, ℂ × F) 𝓘(ℂ) 1
        (fun p : (discOpen r) × (V ⧸ Λ) => (p.1 : discOpen r).val) :=
      ContMDiff.comp (I' := 𝓘(ℂ)) hval hfst
    exact (contDiff_id.pow m).contMDiff.comp h₁
  intro y
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective (s := MulAction.orbitRel (Multiplicative (ZMod m))
    ((discOpen r) × (V ⧸ Λ))) y
  exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hcov p) (hlift p)

include hb hζ in
/-- In every quotient chart of the affine quotient the projection is the `m`-th power of the first
coordinate. -/
private theorem chart_power :
    letI := affineAction D
    letI := (affineAtlas D).charts
    ∀ (q p : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) ((discOpen r) × (V ⧸ Λ))),
      p ∈ (chartAt (ℂ × F) q).source →
      discProjection hr P Λ D ζ hζ hb p = ((chartAt (ℂ × F) q p).1)^m := by
  let _i := affineAction D
  let _q := (affineAtlas D).charts
  show ∀ (q p : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) ((discOpen r) × (V ⧸ Λ))),
      p ∈ (chartAt (ℂ × F) q).source →
      discProjection hr P Λ D ζ hζ hb p = ((chartAt (ℂ × F) q p).1)^m
  have hm : 0 < m := by have := D.at_least_two; omega
  have _n : NeZero m := ⟨hm.ne'⟩
  have _t2 : T2Space (V ⧸ Λ) := inferInstanceAs (T2Space (V ⧸ Λ.toAddSubgroup))
  let _t := (torusAtlas P Λ).charts
  have _s : ContinuousConstSMul (Multiplicative (ZMod m)) ((discOpen r) × (V ⧸ Λ)) :=
    ⟨fun g => by
      have h := affineAction_holomorphic D g
      unfold Hol at h
      exact h.continuous⟩
  have hfin := EquivariantQuotientGeometry.finiteFreeCover (Multiplicative (ZMod m))
    (affineAction_free D)
  intro q p hp
  change p ∈ (CoveringQuotient.chart (E := ℂ × F) hfin q).source at hp
  have hp1 : p ∈ (CoveringQuotient.localInverse hfin (CoveringQuotient.representative hfin q)).source :=
    hp.1
  have hw := CoveringQuotient.project_localInverse hfin (CoveringQuotient.representative hfin q) hp1
  have hp2 := hp.2
  let _f := fibreTranslation (B := discOpen r) Λ.toAddSubgroup
  let _v := (vectorAtlas P).charts
  have hlat := lattice_isQuotientCoveringMap (B := discOpen r) Λ
  set w := CoveringQuotient.localInverse hfin (CoveringQuotient.representative hfin q) p
  change w ∈ (CoveringQuotient.chart (E := ℂ × F) hlat (CoveringQuotient.representative hfin q)).source
    at hp2
  have hu := CoveringQuotient.project_localInverse hlat
    (CoveringQuotient.representative hlat (CoveringQuotient.representative hfin q)) hp2.1
  have hfst : (chartAt (ℂ × F) q p).1 =
      (CoveringQuotient.localInverse hlat (CoveringQuotient.representative hlat
        (CoveringQuotient.representative hfin q)) w).1.val := rfl
  rw [hfst, ← hw]
  show w.1.val^m = _
  rw [show w.1 = (CoveringQuotient.localInverse hlat (CoveringQuotient.representative hlat
    (CoveringQuotient.representative hfin q)) w).1 from (congrArg Prod.fst hu).symm]

/-- Near a point of the central fibre the projection is the `m`-th power of the first coordinate of
a quotient chart vanishing at the point: the central fibre has multiplicity `m`. -/
theorem discProjection_local_equation :
    letI := affineAction D
    ∀ q : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) ((discOpen r) × (V ⧸ Λ)),
      discProjection hr P Λ D ζ hζ hb q=0 →
      ∃ φ : OpenPartialHomeomorph
        (MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) ((discOpen r) × (V ⧸ Λ))) (ℂ × F),
        q ∈ φ.source ∧ (φ q).1=0 ∧
        HolOn (affineAtlas D).charts (inferInstance : ChartedSpace (ℂ × F) (ℂ × F)) φ φ.source ∧
        HolOn (inferInstance : ChartedSpace (ℂ × F) (ℂ × F)) (affineAtlas D).charts φ.symm φ.target ∧
        ∀ p ∈ φ.source, discProjection hr P Λ D ζ hζ hb p=(φ p).1^m := by
  let _i := affineAction D
  have hm : 0 < m := by have := D.at_least_two; omega
  have hpow := chart_power hr P Λ D ζ hζ hb
  let _q := (affineAtlas D).charts
  have _m := (affineAtlas D).manifold
  intro q hq
  have hq0 := hpow q q (mem_chart_source (ℂ × F) q)
  rw [hq] at hq0
  exact ⟨chartAt (ℂ × F) q, mem_chart_source (ℂ × F) q, (pow_eq_zero_iff hm.ne').1 hq0.symm,
    contMDiffOn_chart, contMDiffOn_chart_symm, fun p hp => hpow q p hp⟩

/-- The reduced central fibre `{f = 0}` is a complex manifold, cut out in the quotient charts by
the vanishing of the first coordinate, and its inclusion is holomorphic. -/
theorem discProjection_reduced_fibre :
    letI := affineAction D
    ∃ c : Atlas F {q : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
      ((discOpen r) × (V ⧸ Λ)) // discProjection hr P Λ D ζ hζ hb q=0},
      Hol c.charts (affineAtlas D).charts Subtype.val := by
  let _i := affineAction D
  have hm : 0 < m := by have := D.at_least_two; omega
  refine zero_slice_atlas (affineAtlas D) (discProjection hr P Λ D ζ hζ hb) hm fun q hq => ?_
  obtain ⟨φ, h₁, -, h₃, h₄, h₅⟩ := discProjection_local_equation hr P Λ D ζ hζ hb q hq
  exact ⟨φ, h₁, h₃, h₄, h₅⟩

end Disc
end ComplexGeometry.Finite
end
