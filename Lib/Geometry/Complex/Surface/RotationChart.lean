/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Topology.Covering.DiagonalQuotient
import Lib.Topology.Covering.StabilizerNeighborhood

/-!
# Rotation charts at points with finite stabilizer

Let a group act properly discontinuously by holomorphic maps on a Riemann surface. At a point `s`
with (finite) stabilizer `H`, averaging a centred chart `u` with the derivative character
`χ(h) = (u ∘ h ∘ u⁻¹)'(0)` gives a chart in which `H` acts by multiplication by `χ`
(`rotationChart_exists`): its source is a disc around `s`, invariant under `H` and disjoint from
its other translates, and the image of `χ` is the group of `n`-th roots of unity. The local orbit
space of the disc is the disc of radius `r ^ n` through `z ↦ z ^ n` (`rotationQuotient`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

/-- The orbit relation of `G`, restricted to a subset. -/
def localOrbitRel (G : Type u) [Group G] [MulAction G S] (U : Set S) : Setoid U :=
  (MulAction.orbitRel G S).comap Subtype.val

/-- A rotation chart at `s` adapted to a centred chart `u`: an `H`-invariant precisely invariant
disc around `s` on which the stabilizer `H` acts by multiplication by a character, obtained by
averaging `u`. -/
structure RotationChart (s : S) (u : OpenPartialHomeomorph S ℂ) where
  coordinate : OpenPartialHomeomorph S ℂ
  center : s ∈ coordinate.source
  value_center : coordinate s = 0
  radius : ℝ
  radius_pos : 0 < radius
  target : coordinate.target = Metric.ball 0 radius
  source_in_chart : coordinate.source ⊆ u.source
  invariant : ∀ h : MulAction.stabilizer G s, ∀ p ∈ coordinate.source,
    h.val • p ∈ coordinate.source
  precise : ∀ g : G, ((fun p : S => g • p) '' coordinate.source ∩ coordinate.source).Nonempty →
    g ∈ MulAction.stabilizer G s
  holomorphic : HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) coordinate coordinate.source
  inverse_holomorphic : HolOn (inferInstance : ChartedSpace ℂ ℂ) a.charts coordinate.symm coordinate.target
  normalized : HasDerivAt (coordinate ∘ u.symm) 1 0
  character : MulAction.stabilizer G s →* ℂˣ
  character_deriv : ∀ h, (character h : ℂ) = deriv (fun z => u (h.val • u.symm z)) 0
  equivariant : ∀ h : MulAction.stabilizer G s, ∀ p ∈ coordinate.source,
    coordinate (h.val • p) = (character h : ℂ) * coordinate p
  order : ℕ
  order_pos : 0 < order
  effective_image : ∀ z : ℂ, (∃ h, (character h : ℂ) = z) ↔ z ^ order = 1
  finite_stabilizer : Finite (MulAction.stabilizer G s)
  average : letI := finite_stabilizer; letI := Fintype.ofFinite (MulAction.stabilizer G s)
    ∀ p ∈ coordinate.source,
      coordinate p = (Fintype.card (MulAction.stabilizer G s) : ℂ)⁻¹ *
        ∑ h : MulAction.stabilizer G s, (character h : ℂ)⁻¹ * u (h.val • p)

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

include hG surfaceProper in
theorem rotationChart_exists (s : S) (u : OpenPartialHomeomorph S ℂ)
    (hs : s ∈ u.source) (hz : u s = 0)
    (hu : HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) u u.source)
    (hui : HolOn (inferInstance : ChartedSpace ℂ ℂ) a.charts u.symm u.target) :
    Nonempty (RotationChart (G := G) a s u) := by
  classical
  let _i := a.charts
  have _j := a.manifold
  haveI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  set H := MulAction.stabilizer G s with hHdef
  haveI hHfin : Finite H := (finite_stabilizers (G := G) s).to_subtype
  letI hHft : Fintype H := Fintype.ofFinite H
  have hu' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 u u.source := hu
  have hui' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 u.symm u.target := hui
  have hG' : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun p : S => g • p) := hG
  have hus : u.symm 0 = s := by rw [← hz, u.left_inv hs]
  have hHs : ∀ h : H, h.val • s = s := fun h => h.2
  -- a precisely invariant stable neighbourhood inside the chart
  obtain ⟨U₀, hsU₀, hU₀u, hU₀⟩ := StabilizerNeighborhood.preciselyInvariant_exists G S s
    ⟨u.source, u.open_source⟩ hs
  let N := StabilizerNeighborhood.symmetrize G S s U₀ hsU₀ hU₀
  have hNU₀ : (N.domain : Set S) ⊆ U₀ := by
    intro p hp
    have := Set.mem_iInter.mp hp 1
    obtain ⟨y, hy, rfl⟩ := this
    simpa using hy
  have hNu : (N.domain : Set S) ⊆ u.source := fun p hp => hU₀u (hNU₀ hp)
  have hsN : s ∈ N.domain := N.center
  -- the transformations of the stabilizer read in the chart
  let D : Set ℂ := u.target ∩ u.symm ⁻¹' (N.domain : Set S)
  have hD : IsOpen D := u.isOpen_inter_preimage_symm N.domain.2
  have h0D : (0 : ℂ) ∈ D := ⟨hz ▸ u.map_source hs, by show u.symm 0 ∈ (N.domain : Set S); rw [hus]; exact hsN⟩
  let f : H → ℂ → ℂ := fun h z => u (h.val • u.symm z)
  have hf : ∀ h : H, ContDiffOn ℂ 1 (f h) D := by
    intro h
    have h₁ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (u ∘ (fun p : S => h.val • p) ∘ u.symm) D :=
      hu'.comp (((hG' h.val).comp_contMDiffOn (hui'.mono inter_subset_left)))
        fun z hz => hNu (N.stable h _ hz.2)
    exact contMDiffOn_iff_contDiffOn.1 h₁
  have hf0 : ∀ h : H, f h 0 = 0 := fun h => by
    show u (h.val • u.symm 0) = 0
    rw [hus, hHs, hz]
  have hfd : ∀ h : H, DifferentiableAt ℂ (f h) 0 := fun h =>
    ((hf h).contDiffAt (hD.mem_nhds h0D)).differentiableAt one_ne_zero
  let χ₀ : H → ℂ := fun h => deriv (f h) 0
  have hfcomp : ∀ g h : H, f (g * h) =ᶠ[𝓝 0] f g ∘ f h := by
    intro g h
    filter_upwards [hD.mem_nhds h0D] with z hz
    show u ((g * h).val • u.symm z) = u (g.val • u.symm (u (h.val • u.symm z)))
    rw [u.left_inv (hNu (N.stable h _ hz.2)), Subgroup.coe_mul, mul_smul]
  have hχmul : ∀ g h : H, χ₀ (g * h) = χ₀ g * χ₀ h := by
    intro g h
    show deriv (f (g * h)) 0 = deriv (f g) 0 * deriv (f h) 0
    rw [(hfcomp g h).deriv_eq]
    have hg' : DifferentiableAt ℂ (f g) (f h 0) := by rw [hf0]; exact hfd g
    rw [deriv_comp (0 : ℂ) hg' (hfd h), hf0]
  have hχone : χ₀ 1 = 1 := by
    show deriv (f 1) 0 = 1
    have : f 1 =ᶠ[𝓝 0] id := by
      filter_upwards [u.open_target.mem_nhds h0D.1] with z hz
      show u ((1 : H).val • u.symm z) = z
      rw [OneMemClass.coe_one, one_smul, u.right_inv hz]
    rw [this.deriv_eq, deriv_id]
  have hχinv : ∀ h : H, χ₀ h * χ₀ h⁻¹ = 1 := fun h => by
    rw [← hχmul, mul_inv_cancel, hχone]
  let χ : H →* ℂˣ :=
    { toFun := fun h => ⟨χ₀ h, χ₀ h⁻¹, hχinv h, by rw [← hχmul, inv_mul_cancel, hχone]⟩
      map_one' := Units.ext hχone
      map_mul' := fun g h => Units.ext (hχmul g h) }
  have hχval : ∀ h : H, (χ h : ℂ) = χ₀ h := fun h => rfl
  have hχpow : ∀ h : H, (χ h : ℂ) ^ Nat.card H = 1 := fun h => by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have hcardH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hχnorm : ∀ h : H, ‖(χ h : ℂ)‖ = 1 := fun h => Complex.norm_eq_one_of_pow_eq_one (hχpow h) hcardH
  -- the averaged coordinate
  let φ : S → ℂ := fun p => (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (χ h : ℂ)⁻¹ * u (h.val • p)
  have hφeq : ∀ k : H, ∀ p : S, φ (k.val • p) = (χ k : ℂ) * φ p := by
    intro k p
    have key : ∑ h : H, (χ h : ℂ)⁻¹ * u (h.val • k.val • p) =
        (χ k : ℂ) * ∑ h : H, (χ h : ℂ)⁻¹ * u (h.val • p) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight k)
        (fun h : H => (χ k : ℂ) * ((χ h : ℂ)⁻¹ * u (h.val • p)))]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul, map_mul, Units.val_mul, mul_inv]
      have hk0 : (χ k : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
    show (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (χ h : ℂ)⁻¹ * u (h.val • k.val • p) =
      (χ k : ℂ) * ((Fintype.card H : ℂ)⁻¹ * ∑ h : H, (χ h : ℂ)⁻¹ * u (h.val • p))
    rw [key]
    ring
  let F : ℂ → ℂ := fun z => φ (u.symm z)
  have hF : ContDiffOn ℂ 1 F D := by
    have : ContDiffOn ℂ 1 (fun z => (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (χ h : ℂ)⁻¹ * f h z) D :=
      contDiffOn_const.mul (ContDiffOn.sum fun h _ => contDiffOn_const.mul (hf h))
    exact this
  have hFd : HasDerivAt F 1 0 := by
    have hsum : HasDerivAt (fun z => ∑ h : H, (χ h : ℂ)⁻¹ * f h z)
        (∑ h : H, (χ h : ℂ)⁻¹ * χ₀ h) 0 :=
      HasDerivAt.fun_sum fun h _ => ((hfd h).hasDerivAt).const_mul _
    have h₁ := hsum.const_mul ((Fintype.card H : ℂ)⁻¹)
    have hs1 : ∑ h : H, (χ h : ℂ)⁻¹ * χ₀ h = Fintype.card H := by
      have h1 : ∀ h : H, (χ h : ℂ)⁻¹ * χ₀ h = 1 := fun h => by
        rw [← hχval]
        exact inv_mul_cancel₀ (Units.ne_zero _)
      simp [h1]
    rw [hs1, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)] at h₁
    exact h₁
  -- the inverse function theorem
  have hFc : ContDiffAt ℂ 1 F 0 := hF.contDiffAt (hD.mem_nhds h0D)
  have hFstrict : HasStrictDerivAt F 1 0 := by
    have := hFc.hasStrictDerivAt one_ne_zero
    rwa [hFd.deriv] at this
  let D' : Set ℂ := D ∩ deriv F ⁻¹' {0}ᶜ
  have hD' : IsOpen D' :=
    (hF.continuousOn_deriv_of_isOpen hD le_rfl).isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  have h0D' : (0 : ℂ) ∈ D' := ⟨h0D, by
    show deriv F 0 ∉ ({0} : Set ℂ)
    rw [hFd.deriv]
    exact one_ne_zero⟩
  let ψ₁ := (hFstrict.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph F
  let ψ := ψ₁.restrOpen D' hD'
  have hψsrc : ψ.source ⊆ D' := fun z hz => hz.2
  have h0ψ : (0 : ℂ) ∈ ψ.source :=
    ⟨(hFstrict.hasStrictFDerivAt_equiv one_ne_zero).mem_toOpenPartialHomeomorph_source, h0D'⟩
  have hψhol : ContDiffOn ℂ 1 ψ ψ.source := hF.mono fun z hz => (hψsrc hz).1
  have hψshol : ContDiffOn ℂ 1 ψ.symm ψ.target := by
    have hdiff : DifferentiableOn ℂ ψ.symm ψ.target := fun w hw => by
      have hx := ψ.map_target hw
      have hne : deriv F (ψ.symm w) ≠ 0 := (hψsrc hx).2
      have hder : HasDerivAt ψ (deriv F (ψ.symm w)) (ψ.symm w) :=
        ((hF.contDiffAt (hD.mem_nhds (hψsrc hx).1)).differentiableAt one_ne_zero).hasDerivAt
      exact (ψ.hasDerivAt_symm hw hne hder).differentiableAt.differentiableWithinAt
    exact hdiff.contDiffOn ψ.open_target
  -- the averaged chart
  let c₀ := u.trans ψ
  have hc₀ : ∀ p ∈ c₀.source, c₀ p = φ p := fun p hp => by
    show φ (u.symm (u p)) = φ p
    rw [u.left_inv hp.1]
  have hc₀N : c₀.source ⊆ N.domain := fun p hp => by
    have h₁ : u p ∈ D := (hψsrc hp.2).1
    have h₂ := h₁.2
    rwa [mem_preimage, u.left_inv hp.1] at h₂
  have hsc₀ : s ∈ c₀.source := ⟨hs, by show u s ∈ ψ.source; rw [hz]; exact h0ψ⟩
  have hc₀s : c₀ s = 0 := by
    rw [hc₀ s hsc₀]
    show (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (χ h : ℂ)⁻¹ * u (h.val • s) = 0
    simp [hHs, hz]
  -- the stable set
  let W : Set S := ⋂ h : H, (fun p : S => h.val • p) ⁻¹' c₀.source
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun h => c₀.open_source.preimage (continuous_const_smul h.val)
  have hWsub : W ⊆ c₀.source := fun p hp => by
    have := Set.mem_iInter.mp hp 1
    simpa using this
  have hsW : s ∈ W := Set.mem_iInter.mpr fun h => by
    show h.val • s ∈ c₀.source
    rw [hHs]
    exact hsc₀
  have hWinv : ∀ k : H, ∀ p ∈ W, k.val • p ∈ W := fun k p hp => Set.mem_iInter.mpr fun h => by
    show h.val • k.val • p ∈ c₀.source
    rw [← mul_smul, ← Subgroup.coe_mul]
    exact Set.mem_iInter.mp hp (h * k)
  have hT : IsOpen (c₀ '' W) := c₀.isOpen_image_of_subset_source hW hWsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hT 0 ⟨s, hsW, hc₀s⟩
  let Ω : Set S := W ∩ (c₀.source ∩ c₀ ⁻¹' Metric.ball 0 ρ)
  have hΩ : IsOpen Ω := hW.inter (c₀.isOpen_inter_preimage Metric.isOpen_ball)
  let coord := c₀.restrOpen Ω hΩ
  have hcoord_src : coord.source = Ω := by
    show c₀.source ∩ Ω = Ω
    exact inter_eq_right.2 fun p hp => hp.2.1
  have hcoord_tgt' : coord.target = c₀.target ∩ c₀.symm ⁻¹' Ω := rfl
  have hcoord_tgt : coord.target = Metric.ball 0 ρ := by
    rw [hcoord_tgt']
    ext w
    constructor
    · rintro ⟨hw, hΩw⟩
      have := hΩw.2.2
      rwa [mem_preimage, c₀.right_inv hw] at this
    · intro hw
      obtain ⟨p, hpW, rfl⟩ := hball hw
      refine ⟨c₀.map_source (hWsub hpW), ?_⟩
      show c₀.symm (c₀ p) ∈ Ω
      rw [c₀.left_inv (hWsub hpW)]
      exact ⟨hpW, hWsub hpW, hw⟩
  have hcoord_c₀ : ∀ p, coord p = c₀ p := fun p => rfl
  -- the image of the character
  have : Finite χ.range :=
    (show (χ.range : Set ℂˣ).Finite by
      rw [MonoidHom.coe_range]
      exact Set.finite_range χ).to_subtype
  set n := Nat.card χ.range with hn
  have hnpos : 0 < n := Nat.card_pos
  have heff : ∀ z : ℂ, (∃ h, (χ h : ℂ) = z) ↔ z ^ n = 1 := by
    intro z
    constructor
    · rintro ⟨h, rfl⟩
      have h₁ : (⟨χ h, h, rfl⟩ : χ.range) ^ n = 1 := pow_card_eq_one'
      have h₂ := congrArg (fun x : χ.range => ((x : ℂˣ) : ℂ)) h₁
      simpa using h₂
    · intro hzn
      haveI : NeZero n := ⟨hnpos.ne'⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hnpos.ne'] at hzn
        exact zero_ne_one hzn
      have hle : χ.range ≤ rootsOfUnity n ℂ := by
        rintro _ ⟨h, rfl⟩
        rw [mem_rootsOfUnity]
        have h₁ : (⟨χ h, h, rfl⟩ : χ.range) ^ n = 1 := pow_card_eq_one'
        exact congrArg Subtype.val h₁
      have heq : χ.range = rootsOfUnity n ℂ :=
        Subgroup.eq_of_le_of_card_ge hle (by rw [Complex.card_rootsOfUnity])
      have hzmem : Units.mk0 z hz0 ∈ χ.range := by
        rw [heq, mem_rootsOfUnity]
        exact Units.ext (by simpa using hzn)
      obtain ⟨h, hh⟩ := hzmem
      exact ⟨h, by rw [hh]; rfl⟩
  refine ⟨{ coordinate := coord
            center := ?_
            value_center := hc₀s
            radius := ρ
            radius_pos := hρ
            target := hcoord_tgt
            source_in_chart := ?_
            invariant := ?_
            precise := ?_
            holomorphic := ?_
            inverse_holomorphic := ?_
            normalized := ?_
            character := χ
            character_deriv := fun h => rfl
            equivariant := ?_
            order := n
            order_pos := hnpos
            effective_image := heff
            finite_stabilizer := hHfin
            average := ?_ }⟩
  · rw [hcoord_src]
    exact ⟨hsW, hsc₀, by show c₀ s ∈ Metric.ball 0 ρ; rw [hc₀s]; exact Metric.mem_ball_self hρ⟩
  · rw [hcoord_src]
    exact fun p hp => hp.2.1.1
  · intro h p hp
    rw [hcoord_src] at hp ⊢
    have hhp : h.val • p ∈ W := hWinv h p hp.1
    refine ⟨hhp, hWsub hhp, ?_⟩
    show c₀ (h.val • p) ∈ Metric.ball 0 ρ
    rw [hc₀ _ (hWsub hhp), hφeq, ← hc₀ p hp.2.1, Metric.mem_ball, dist_zero_right, norm_mul,
      hχnorm, one_mul]
    have := hp.2.2
    rwa [mem_preimage, Metric.mem_ball, dist_zero_right] at this
  · intro g hne
    by_contra hg
    obtain ⟨_, ⟨p, hp, rfl⟩, hgp⟩ := hne
    rw [hcoord_src] at hp hgp
    exact Set.disjoint_left.1 (N.precise g hg) ⟨p, hc₀N (hWsub hp.1), rfl⟩
      (hc₀N (hWsub hgp.1))
  · show ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (ψ ∘ u) coord.source
    have h₁ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (ψ ∘ u) c₀.source :=
      hψhol.contMDiffOn.comp (hu'.mono fun p hp => hp.1) fun p hp => hp.2
    exact h₁.mono fun p hp => hp.1
  · show ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (u.symm ∘ ψ.symm) coord.target
    have h₁ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (u.symm ∘ ψ.symm) c₀.target :=
      hui'.comp (hψshol.contMDiffOn.mono fun w hw => hw.1) fun w hw => hw.2
    exact h₁.mono fun w hw => hw.1
  · refine hFd.congr_of_eventuallyEq ?_
    filter_upwards [u.open_target.mem_nhds h0D.1] with z hz
    show F (u (u.symm z)) = F z
    rw [u.right_inv hz]
  · intro h p hp
    rw [hcoord_src] at hp
    rw [hcoord_c₀, hcoord_c₀, hc₀ _ (hWsub (hWinv h p hp.1)), hc₀ _ hp.2.1, hφeq]
  · intro p hp
    rw [hcoord_src] at hp
    rw [hcoord_c₀, hc₀ _ hp.2.1]

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S)

/-- The power map of a rotation chart on its source. -/
def rotationPower {s : S} {u : OpenPartialHomeomorph S ℂ} (c : RotationChart (G := G) a s u) :
    c.coordinate.source → Metric.ball (0 : ℂ) (c.radius ^ c.order) := fun p =>
  ⟨c.coordinate p ^ c.order, by
    have hp : c.coordinate p ∈ Metric.ball (0 : ℂ) c.radius := by
      rw [← c.target]; exact c.coordinate.map_source p.2
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_pow]
    exact pow_lt_pow_left₀ hp (norm_nonneg _) c.order_pos.ne'⟩

theorem rotationPower_respects {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) (p p' : c.coordinate.source)
    (h : (localOrbitRel G c.coordinate.source) p p') :
    rotationPower a c p = rotationPower a c p' := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
  have hgH : g ∈ MulAction.stabilizer G s := c.precise g ⟨p.val, ⟨p'.val, p'.2, hg⟩, p.2⟩
  have heq : c.coordinate p = (c.character ⟨g, hgH⟩ : ℂ) * c.coordinate p' := by
    rw [← c.equivariant ⟨g, hgH⟩ p' p'.2]
    exact congrArg c.coordinate hg.symm
  have hpow : (c.character ⟨g, hgH⟩ : ℂ) ^ c.order = 1 := (c.effective_image _).1 ⟨_, rfl⟩
  apply Subtype.ext
  show c.coordinate p ^ c.order = c.coordinate p' ^ c.order
  rw [heq, mul_pow, hpow, one_mul]

/-- The local orbit space of a rotation chart is the disc of radius `r ^ n` through
`z ↦ z ^ n`. -/
def rotationQuotient {s : S} {u : OpenPartialHomeomorph S ℂ} (c : RotationChart (G := G) a s u) :
    Quotient (localOrbitRel G c.coordinate.source) ≃ₜ Metric.ball (0 : ℂ) (c.radius ^ c.order) :=
  let Φ : Quotient (localOrbitRel G c.coordinate.source) → Metric.ball (0 : ℂ) (c.radius ^ c.order) :=
    Quotient.lift (rotationPower a c) (rotationPower_respects a c)
  have hinj : Function.Injective Φ := by
    intro x x'
    induction x using Quotient.inductionOn with
    | h p =>
    induction x' using Quotient.inductionOn with
    | h p' =>
    intro hxx
    have hpow : c.coordinate p ^ c.order = c.coordinate p' ^ c.order := congrArg Subtype.val hxx
    apply Quotient.sound
    show MulAction.orbitRel G S p.val p'.val
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    by_cases h0 : c.coordinate p' = 0
    · have hp0 : c.coordinate p = 0 := by
        rw [h0, zero_pow c.order_pos.ne'] at hpow
        exact pow_eq_zero_iff c.order_pos.ne' |>.1 hpow
      exact ⟨1, by rw [one_smul]; exact c.coordinate.injOn p'.2 p.2 (h0.trans hp0.symm)⟩
    · obtain ⟨h, hh⟩ := (c.effective_image (c.coordinate p / c.coordinate p')).2 (by
        rw [div_pow, hpow, div_self (pow_ne_zero _ h0)])
      refine ⟨h.val, c.coordinate.injOn (c.invariant h p'.val p'.2) p.2 ?_⟩
      rw [c.equivariant h p' p'.2, hh, div_mul_cancel₀ _ h0]
  have hsurj : Function.Surjective Φ := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v c.order_pos
    have hwball : w ∈ Metric.ball (0 : ℂ) c.radius := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [← hw, norm_pow] at hv
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) c.radius_pos.le c.order_pos.ne').1 hv
    rw [← c.target] at hwball
    refine ⟨Quotient.mk _ ⟨c.coordinate.symm w, c.coordinate.map_target hwball⟩, Subtype.ext ?_⟩
    show c.coordinate (c.coordinate.symm w) ^ c.order = v
    rw [c.coordinate.right_inv hwball, hw]
  have hcont : Continuous Φ := by
    refine Continuous.quotient_lift ?_ _
    exact (((continuousOn_iff_continuous_domRestrict.1 c.coordinate.continuousOn).pow c.order)).subtype_mk _
  have hopen : IsOpenMap Φ := by
    intro V hV
    have hπV : IsOpen ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V) :=
      hV.preimage continuous_quotient_mk'
    have hA : IsOpen (Subtype.val '' ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V)) :=
      c.coordinate.open_source.isOpenMap_subtype_val _ hπV
    have hAsub : Subtype.val '' ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V) ⊆
        c.coordinate.source := by
      rintro _ ⟨p, -, rfl⟩
      exact p.2
    have hB := c.coordinate.isOpen_image_of_subset_source hA hAsub
    have hpowopen : IsOpenMap (fun z : ℂ => z ^ c.order) := by
      refine ((analyticOnNhd_id (𝕜 := ℂ) (s := univ)).pow c.order).is_constant_or_isOpenMap.resolve_left ?_
      rintro ⟨w, hw⟩
      have h₀ : (0 : ℂ) ^ c.order = w := hw 0
      have h₁ : (1 : ℂ) ^ c.order = w := hw 1
      rw [zero_pow c.order_pos.ne'] at h₀
      rw [one_pow] at h₁
      exact one_ne_zero (h₁.trans h₀.symm)
    have hC := hpowopen _ hB
    have heq : Φ '' V = Subtype.val ⁻¹' ((fun z : ℂ => z ^ c.order) ''
        (c.coordinate '' (Subtype.val '' ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V)))) := by
      ext ⟨v, hv⟩
      constructor
      · rintro ⟨x, hx, hxv⟩
        induction x using Quotient.inductionOn with
        | h p => exact ⟨c.coordinate p, ⟨p.val, ⟨p, hx, rfl⟩, rfl⟩, congrArg Subtype.val hxv⟩
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hpv⟩
        exact ⟨Quotient.mk _ p, hp, Subtype.ext hpv⟩
    rw [heq]
    exact hC.preimage continuous_subtype_val
  (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

theorem rotationQuotient_mk {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) (p : c.coordinate.source) :
    (rotationQuotient a c (Quotient.mk _ p)).val = c.coordinate p.val ^ c.order := rfl

end

end ComplexGeometry

end
