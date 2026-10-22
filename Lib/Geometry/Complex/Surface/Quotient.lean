/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.RotationChart

/-!
# Holomorphic quotients of Riemann surfaces

Let a group act properly discontinuously by holomorphic maps on a Riemann surface `S`. The
local orbit space of a rotation chart embeds openly into `S / G`; composed with `z ↦ z ^ n` it
is a chart of `S / G` (`surfaceOrbitChart`) whose pullback to the saturation of the disc is
`p ↦ c(g⁻¹ p) ^ n`, holomorphic upstairs (`saturated_coordinate`). The transitions between such
charts are holomorphic: away from the centre through a local branch of the `n`-th root, at the
centre because a holomorphic function on a disc invariant under the `n`-th roots of unity is a
holomorphic function of `z ^ n` (`powerSeries_descent`). This gives the complex structure on
`S / G` (`surfaceQuotientAtlas`), for which the projection is holomorphic
(`surface_quotient_holomorphic`), invariant holomorphic functions descend
(`surface_invariant_descent`), and which is determined by its orbit charts
(`surfaceQuotientAtlas_unique`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

/-! ### One complex variable -/

section

/-- The holomorphic inverse function theorem in one variable: a holomorphic map with nonzero
derivative restricts to a chart around the point with holomorphic inverse. -/
theorem holomorphic_local_inverse {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ContDiffOn ℂ 1 f D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hd : deriv f z₀ ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (⇑ψ = f) ∧ z₀ ∈ ψ.source ∧ ψ.source ⊆ D ∧
      ContDiffOn ℂ 1 ψ.symm ψ.target := by
  have hstrict : HasStrictDerivAt f (deriv f z₀) z₀ :=
    (hf.contDiffAt (hD.mem_nhds hz₀)).hasStrictDerivAt one_ne_zero
  let D' : Set ℂ := D ∩ deriv f ⁻¹' {0}ᶜ
  have hD' : IsOpen D' :=
    (hf.continuousOn_deriv_of_isOpen hD le_rfl).isOpen_inter_preimage hD
      isClosed_singleton.isOpen_compl
  let ψ₁ := (hstrict.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
  let ψ := ψ₁.restrOpen D' hD'
  refine ⟨ψ, rfl, ⟨(hstrict.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source,
    hz₀, hd⟩, fun z hz => hz.2.1, ?_⟩
  have hdiff : DifferentiableOn ℂ ψ.symm ψ.target := fun w hw => by
    have hx := ψ.map_target hw
    have hne : deriv f (ψ.symm w) ≠ 0 := hx.2.2
    have hder : HasDerivAt ψ (deriv f (ψ.symm w)) (ψ.symm w) :=
      ((hf.contDiffAt (hD.mem_nhds hx.2.1)).differentiableAt one_ne_zero).hasDerivAt
    exact (ψ.hasDerivAt_symm hw hne hder).differentiableAt.differentiableWithinAt
  exact hdiff.contDiffOn ψ.open_target

/-- A local branch of the `m`-th root near a nonzero point. -/
theorem local_root_branch (m : ℕ) (hm : 0 < m) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {r : ℝ}
    (hr : z₀ ∈ Metric.ball (0 : ℂ) r) :
    ∃ g : ℂ → ℂ, ∃ O : Set ℂ, IsOpen O ∧ z₀ ^ m ∈ O ∧ g (z₀ ^ m) = z₀ ∧
      ContDiffOn ℂ 1 g O ∧ ∀ w ∈ O, g w ^ m = w ∧ g w ∈ Metric.ball (0 : ℂ) r := by
  let D : Set ℂ := Metric.ball (0 : ℂ) r ∩ {0}ᶜ
  have hD : IsOpen D := Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl
  have hf : ContDiffOn ℂ 1 (fun z : ℂ => z ^ m) D := (contDiff_id.pow m).contDiffOn
  have hd : deriv (fun z : ℂ => z ^ m) z₀ ≠ 0 := by
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ hz₀)
  obtain ⟨ψ, hψ, hz₀ψ, hψD, hψs⟩ := holomorphic_local_inverse hD hf ⟨hr, hz₀⟩ hd
  have hw₀ : z₀ ^ m ∈ ψ.target := by
    have := ψ.map_source hz₀ψ
    rwa [hψ] at this
  refine ⟨ψ.symm, ψ.target, ψ.open_target, hw₀, ?_, hψs, fun w hw => ⟨?_, ?_⟩⟩
  · have := ψ.left_inv hz₀ψ
    rwa [hψ] at this
  · have := ψ.right_inv hw
    rwa [hψ] at this
  · exact (hψD (ψ.map_target hw)).1

end

section

/-- A holomorphic function on a disc which is invariant under multiplication by the `m`-th roots
of unity is a holomorphic function of `z ^ m`. -/
theorem powerSeries_descent (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hi : ∀ z : ℂ, z ^ m = 1 → ∀ w ∈ Metric.ball 0 r, f (z*w) = f w) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 (r^m)) ∧
      ∀ z ∈ Metric.ball 0 r, f z = H (z^m) := by
  let root : ℂ → ℂ := fun w => Classical.choose (IsAlgClosed.exists_pow_nat_eq w hm)
  have hroot : ∀ w, root w ^ m = w := fun w => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq w hm)
  have hnorm : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) r ↔ z ^ m ∈ Metric.ball (0 : ℂ) (r ^ m) := by
    intro z
    rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_pow]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne').symm
  have hroot_mem : ∀ w ∈ Metric.ball (0 : ℂ) (r ^ m), root w ∈ Metric.ball (0 : ℂ) r :=
    fun w hw => (hnorm _).2 (by rw [hroot]; exact hw)
  -- two `m`-th roots in the disc have the same value
  have hsame : ∀ z z' : ℂ, z ∈ Metric.ball (0 : ℂ) r → z ^ m = z' ^ m → f z = f z' := by
    intro z z' hz hzz'
    by_cases h0 : z' = 0
    · subst h0
      rw [zero_pow hm.ne'] at hzz'
      rw [pow_eq_zero_iff hm.ne' |>.1 hzz']
    · have hz'mem : z' ∈ Metric.ball (0 : ℂ) r := (hnorm _).2 (by rw [← hzz']; exact (hnorm _).1 hz)
      have hζ : (z / z') ^ m = 1 := by rw [div_pow, hzz', div_self (pow_ne_zero _ h0)]
      have := hi (z / z') hζ z' hz'mem
      rwa [div_mul_cancel₀ _ h0] at this
  let H : ℂ → ℂ := fun w => f (root w)
  have hHf : ∀ z ∈ Metric.ball (0 : ℂ) r, f z = H (z ^ m) := fun z hz =>
    hsame z (root (z ^ m)) hz (hroot _).symm
  refine ⟨H, ?_, hHf⟩
  have hball : Metric.ball (0 : ℂ) (r ^ m) ∈ 𝓝 (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (pow_pos hr m))
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1 ⟨?_, ?_⟩
  · intro w₀ hw₀
    have hw₀0 : w₀ ≠ 0 := hw₀.2
    have hz₀ : root w₀ ≠ 0 := fun h => hw₀0 (by rw [← hroot w₀, h, zero_pow hm.ne'])
    obtain ⟨g, O, hO, hw₀O, hgw₀, hg, hgO⟩ :=
      local_root_branch m hm hz₀ (hroot_mem w₀ hw₀.1)
    rw [hroot] at hw₀O hgw₀
    have hfg : DifferentiableAt ℂ (f ∘ g) w₀ := by
      refine DifferentiableAt.comp w₀ ?_ ((hg.differentiableOn one_ne_zero w₀ hw₀O).differentiableAt
        (hO.mem_nhds hw₀O))
      rw [hgw₀]
      exact hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hroot_mem w₀ hw₀.1))
    refine (hfg.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO.mem_nhds hw₀O] with w hw
    show f (root w) = f (g w)
    exact hsame _ _ (hroot_mem w (by rw [← (hgO w hw).1]; exact (hnorm _).1 (hgO w hw).2))
      (by rw [hroot, (hgO w hw).1])
  · have hroot0 : root 0 = 0 := pow_eq_zero_iff hm.ne' |>.1 (hroot 0)
    have hrootc : ContinuousAt root 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ m, pow_pos hε m, fun w hw => ?_⟩
      rw [hroot0, dist_zero_right]
      rw [dist_zero_right] at hw
      rw [← hroot w, norm_pow] at hw
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hm.ne').1 hw
    have hfc : ContinuousAt f (root 0) := by
      rw [hroot0]
      exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
    exact hfc.comp hrootc

end

/-! ### Chart representations -/

section
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map continuous at `x` whose representation in the preferred charts is holomorphic at the
image of `x` is holomorphic at `x`. -/
theorem surface_contMDiffAt_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x)) :
    ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

/-- The representation of a holomorphic map in the preferred charts is holomorphic. -/
theorem surface_chartRep_of_contMDiffAt {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x) :
    ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

/-! ### Orbit charts -/

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

/-- The local orbit space of a rotation chart, embedded in the orbit space. -/
def localEmbed {s : S} {u : OpenPartialHomeomorph S ℂ} (c : RotationChart (G := G) a s u) :
    Quotient (localOrbitRel G c.coordinate.source) → MulAction.orbitRel.Quotient G S :=
  Quotient.lift (fun p => Quotient.mk (MulAction.orbitRel G S) p.val) fun _ _ h => Quotient.sound h

omit [T2Space S] [SecondCountableTopology S] surfaceProper in
theorem localEmbed_isOpenEmbedding {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) : IsOpenEmbedding (localEmbed a c) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact Continuous.quotient_lift (continuous_quot_mk.comp continuous_subtype_val) _
  · intro x y
    induction x using Quotient.inductionOn with
    | h p =>
    induction y using Quotient.inductionOn with
    | h p' =>
    intro hpp
    have h' : (MulAction.orbitRel G S) p.val p'.val :=
      Quotient.exact (show Quotient.mk (MulAction.orbitRel G S) p.val = Quotient.mk _ p'.val from hpp)
    exact Quotient.sound h'
  · intro V hV
    have hπV : IsOpen ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V) :=
      hV.preimage continuous_quotient_mk'
    have hA : IsOpen (Subtype.val '' ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V)) :=
      c.coordinate.open_source.isOpenMap_subtype_val _ hπV
    have heq : localEmbed a c '' V = Quotient.mk (MulAction.orbitRel G S) ''
        (Subtype.val '' ((Quotient.mk (localOrbitRel G c.coordinate.source)) ⁻¹' V)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        induction y using Quotient.inductionOn with
        | h p => exact ⟨p.val, ⟨p, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨Quotient.mk _ p, hp, rfl⟩
    rw [heq]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hA

omit [T2Space S] [SecondCountableTopology S] surfaceProper in
theorem localEmbed_range {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) :
    range (localEmbed a c) = (Quotient.mk (MulAction.orbitRel G S)) '' c.coordinate.source := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | h p => exact ⟨p.val, p.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Quotient.mk _ ⟨p, hp⟩, rfl⟩

omit [T2Space S] [SecondCountableTopology S] surfaceProper in
theorem localQuotient_nonempty {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) : Nonempty (Quotient (localOrbitRel G c.coordinate.source)) :=
  ⟨Quotient.mk _ ⟨s, c.center⟩⟩

/-- The chart of the orbit space given by a rotation chart: the local orbit space through
`z ↦ z ^ n`. -/
def surfaceOrbitChart {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) :
    OpenPartialHomeomorph (MulAction.orbitRel.Quotient G S) ℂ :=
  haveI := localQuotient_nonempty a c
  haveI : Nonempty (Metric.ball (0 : ℂ) (c.radius ^ c.order)) :=
    ⟨⟨0, Metric.mem_ball_self (pow_pos c.radius_pos _)⟩⟩
  ((localEmbed_isOpenEmbedding a c).toOpenPartialHomeomorph (localEmbed a c)).symm.trans
    ((rotationQuotient a c).toOpenPartialHomeomorph.trans
      ((Metric.isOpen_ball.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val))

theorem surfaceOrbitChart_source {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) :
    (surfaceOrbitChart a c).source = (Quotient.mk (MulAction.orbitRel G S)) '' c.coordinate.source := by
  rw [← localEmbed_range a c]
  ext x
  simp [surfaceOrbitChart]

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

theorem surfaceOrbitChart_apply {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) {p : S} (hp : p ∈ c.coordinate.source) :
    surfaceOrbitChart a c (Quotient.mk _ p) = c.coordinate p ^ c.order := by
  haveI := localQuotient_nonempty a c
  show (rotationQuotient a c
    (((localEmbed_isOpenEmbedding a c).toOpenPartialHomeomorph (localEmbed a c)).symm
      (localEmbed a c (Quotient.mk _ ⟨p, hp⟩)))).val = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

theorem surfaceOrbitChart_symm_pow {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) c.radius) :
    (surfaceOrbitChart a c).symm (z ^ c.order) =
      Quotient.mk (MulAction.orbitRel G S) (c.coordinate.symm z) := by
  have hzt : z ∈ c.coordinate.target := by rw [c.target]; exact hz
  have hq : c.coordinate.symm z ∈ c.coordinate.source := c.coordinate.map_target hzt
  have hsrc : Quotient.mk (MulAction.orbitRel G S) (c.coordinate.symm z) ∈
      (surfaceOrbitChart a c).source := by
    rw [surfaceOrbitChart_source]
    exact ⟨_, hq, rfl⟩
  have h := (surfaceOrbitChart a c).left_inv hsrc
  rwa [surfaceOrbitChart_apply a c hq, c.coordinate.right_inv hzt] at h

/-- A point of the target of an orbit chart is the `n`-th power of a point of the disc. -/
theorem surfaceOrbitChart_target_pow {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) {w : ℂ} (hw : w ∈ (surfaceOrbitChart a c).target) :
    ∃ p ∈ c.coordinate.source, (surfaceOrbitChart a c).symm w = Quotient.mk _ p ∧
      w = c.coordinate p ^ c.order := by
  have hx := (surfaceOrbitChart a c).map_target hw
  rw [surfaceOrbitChart_source] at hx
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, hpx.symm, ?_⟩
  rw [← surfaceOrbitChart_apply a c hp, hpx, (surfaceOrbitChart a c).right_inv hw]

theorem mem_saturation_iff {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) (p : S) :
    Quotient.mk (MulAction.orbitRel G S) p ∈ (surfaceOrbitChart a c).source ↔
      p ∈ ⋃ g : G, (fun x : S => g • x) '' c.coordinate.source := by
  rw [surfaceOrbitChart_source, mem_iUnion]
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hqp))
    exact ⟨g⁻¹, q, hq, by show g⁻¹ • q = p; rw [← hg, inv_smul_smul]⟩
  · rintro ⟨g, q, hq, rfl⟩
    exact ⟨q, hq, Quotient.sound (MulAction.orbitRel_apply.2 ⟨g⁻¹, by simp⟩)⟩

include hG in
/-- On the saturation of a rotation disc, the orbit chart pulled back to `S` is
`p ↦ c(g⁻¹ p) ^ n`, holomorphic. -/
theorem saturated_coordinate {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) :
    (∀ (g : G) (p : S), p ∈ (fun x : S => g • x) '' c.coordinate.source →
      surfaceOrbitChart a c (Quotient.mk _ p) = c.coordinate (g⁻¹ • p) ^ c.order) ∧
    HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ)
      (fun p : S => surfaceOrbitChart a c (Quotient.mk _ p))
      (⋃ g : G, (fun x : S => g • x) '' c.coordinate.source) := by
  have hval : ∀ (g : G) (p : S), p ∈ (fun x : S => g • x) '' c.coordinate.source →
      surfaceOrbitChart a c (Quotient.mk _ p) = c.coordinate (g⁻¹ • p) ^ c.order := by
    rintro g _ ⟨q, hq, rfl⟩
    have hmk : Quotient.mk (MulAction.orbitRel G S) (g • q) = Quotient.mk _ (g⁻¹ • g • q) :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, by simp⟩)
    rw [hmk, inv_smul_smul, surfaceOrbitChart_apply a c hq]
  refine ⟨hval, ?_⟩
  let _i := a.charts
  have hcoord : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 c.coordinate c.coordinate.source := c.holomorphic
  intro p hp
  obtain ⟨g, hpg⟩ := mem_iUnion.1 hp
  have hO : IsOpen ((fun x : S => g⁻¹ • x) ⁻¹' c.coordinate.source) :=
    c.coordinate.open_source.preimage (continuous_const_smul g⁻¹)
  have hpO : p ∈ (fun x : S => g⁻¹ • x) ⁻¹' c.coordinate.source := by
    obtain ⟨q, hq, rfl⟩ := hpg
    show g⁻¹ • g • q ∈ c.coordinate.source
    rw [inv_smul_smul]
    exact hq
  have hg' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun x : S => g⁻¹ • x) := hG g⁻¹
  have h₁ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun x : S => c.coordinate (g⁻¹ • x) ^ c.order) p :=
    ((contDiff_id.pow c.order).contMDiff.contMDiffAt).comp p
      ((hcoord.contMDiffAt (c.coordinate.open_source.mem_nhds hpO)).comp p (hg' p))
  refine (h₁.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hO.mem_nhds hpO] with x hx
  exact hval g x ⟨g⁻¹ • x, hx, by simp⟩

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

include hG in
/-- An orbit chart, read through a rotation disc at a point of its domain, is holomorphic. -/
theorem orbitChart_comp_differentiableAt {s₁ s₂ : S} {u₁ u₂ : OpenPartialHomeomorph S ℂ}
    (c₁ : RotationChart (G := G) a s₁ u₁) (c₂ : RotationChart (G := G) a s₂ u₂) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) c₁.radius)
    (hz₂ : Quotient.mk (MulAction.orbitRel G S) (c₁.coordinate.symm z) ∈
      (surfaceOrbitChart a c₂).source) :
    DifferentiableAt ℂ (fun z => surfaceOrbitChart a c₂
      (Quotient.mk (MulAction.orbitRel G S) (c₁.coordinate.symm z))) z := by
  let _i := a.charts
  have hzt : z ∈ c₁.coordinate.target := by rw [c₁.target]; exact hz
  have hsat := (saturated_coordinate a hG c₂).2
  have hq : c₁.coordinate.symm z ∈ ⋃ g : G, (fun x : S => g • x) '' c₂.coordinate.source :=
    (mem_saturation_iff a c₂ _).1 hz₂
  have hopen : IsOpen (⋃ g : G, (fun x : S => g • x) '' c₂.coordinate.source) :=
    isOpen_iUnion fun g => isOpenMap_smul g _ c₂.coordinate.open_source
  have h₁ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1
      (fun p : S => surfaceOrbitChart a c₂ (Quotient.mk _ p)) (c₁.coordinate.symm z) :=
    (hsat : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt (hopen.mem_nhds hq)
  have h₂ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 c₁.coordinate.symm z :=
    (c₁.inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt
      (c₁.coordinate.open_target.mem_nhds hzt)
  exact (contMDiffAt_iff_contDiffAt.1 (h₁.comp z h₂)).differentiableAt one_ne_zero

include hG in
/-- The transition between two orbit charts is holomorphic. -/
theorem orbitChart_trans_contDiffOn {s₁ s₂ : S} {u₁ u₂ : OpenPartialHomeomorph S ℂ}
    (c₁ : RotationChart (G := G) a s₁ u₁) (c₂ : RotationChart (G := G) a s₂ u₂) :
    ContDiffOn ℂ 1 ((surfaceOrbitChart a c₁).symm.trans (surfaceOrbitChart a c₂))
      ((surfaceOrbitChart a c₁).symm.trans (surfaceOrbitChart a c₂)).source := by
  refine DifferentiableOn.contDiffOn (fun w hw => ?_)
    ((surfaceOrbitChart a c₁).symm.trans (surfaceOrbitChart a c₂)).open_source
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  obtain ⟨p, hp, hpx, hwp⟩ := surfaceOrbitChart_target_pow a c₁ hw.1
  have hx₂ : Quotient.mk (MulAction.orbitRel G S) p ∈ (surfaceOrbitChart a c₂).source := by
    rw [← hpx]; exact hw.2
  have hpt : c₁.coordinate p ∈ Metric.ball (0 : ℂ) c₁.radius := by
    rw [← c₁.target]; exact c₁.coordinate.map_source hp
  have hn := c₁.order_pos
  let f : ℂ → ℂ := fun z => surfaceOrbitChart a c₂
    (Quotient.mk (MulAction.orbitRel G S) (c₁.coordinate.symm z))
  have hT : ∀ z ∈ Metric.ball (0 : ℂ) c₁.radius,
      ((surfaceOrbitChart a c₁).symm.trans (surfaceOrbitChart a c₂)) (z ^ c₁.order) = f z := by
    intro z hz
    show surfaceOrbitChart a c₂ ((surfaceOrbitChart a c₁).symm (z ^ c₁.order)) = f z
    rw [surfaceOrbitChart_symm_pow a c₁ hz]
  by_cases h0 : c₁.coordinate p = 0
  · -- at the centre: descent of an invariant function
    have hw0 : w = 0 := by rw [hwp, h0, zero_pow hn.ne']
    have hp0 : c₁.coordinate.symm 0 = p := by rw [← h0, c₁.coordinate.left_inv hp]
    let O : Set ℂ := Metric.ball (0 : ℂ) c₁.radius ∩
      (fun z => Quotient.mk (MulAction.orbitRel G S) (c₁.coordinate.symm z)) ⁻¹'
        (surfaceOrbitChart a c₂).source
    have hO : IsOpen O := by
      refine ContinuousOn.isOpen_inter_preimage ?_ Metric.isOpen_ball
        (surfaceOrbitChart a c₂).open_source
      refine continuous_quot_mk.comp_continuousOn (c₁.coordinate.continuousOn_symm.mono ?_)
      rw [c₁.target]
    have h0O : (0 : ℂ) ∈ O := ⟨Metric.mem_ball_self c₁.radius_pos, by
      show Quotient.mk (MulAction.orbitRel G S) (c₁.coordinate.symm 0) ∈
        (surfaceOrbitChart a c₂).source
      rw [hp0]; exact hx₂⟩
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO 0 h0O
    have hfδ : DifferentiableOn ℂ f (Metric.ball 0 δ) := fun z hz =>
      (orbitChart_comp_differentiableAt a hG c₁ c₂ (hδO hz).1 (hδO hz).2).differentiableWithinAt
    have hinv : ∀ ζ : ℂ, ζ ^ c₁.order = 1 → ∀ z ∈ Metric.ball (0 : ℂ) δ, f (ζ * z) = f z := by
      intro ζ hζ z hz
      obtain ⟨h, hh⟩ := (c₁.effective_image ζ).2 hζ
      have hzt : z ∈ c₁.coordinate.target := by rw [c₁.target]; exact (hδO hz).1
      have hq := c₁.coordinate.map_target hzt
      have hhq := c₁.invariant h _ hq
      have heq : c₁.coordinate.symm (ζ * z) = h.val • c₁.coordinate.symm z := by
        rw [← hh, ← c₁.coordinate.right_inv hzt, ← c₁.equivariant h _ hq,
          c₁.coordinate.right_inv hzt, c₁.coordinate.left_inv hhq]
      show surfaceOrbitChart a c₂ (Quotient.mk _ (c₁.coordinate.symm (ζ * z))) =
        surfaceOrbitChart a c₂ (Quotient.mk _ (c₁.coordinate.symm z))
      rw [heq]
      congr 1
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨h.val, rfl⟩)
    obtain ⟨H, hH, hfH⟩ := powerSeries_descent c₁.order hn δ hδ f hfδ hinv
    rw [hw0]
    refine ((hH 0 (Metric.mem_ball_self (pow_pos hδ _))).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (pow_pos hδ _)))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (pow_pos hδ c₁.order))]
      with w' hw'
    obtain ⟨z', hz'⟩ := IsAlgClosed.exists_pow_nat_eq w' hn
    have hz'δ : z' ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right] at hw' ⊢
      rw [← hz', norm_pow] at hw'
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le hn.ne').1 hw'
    rw [← hz', hT z' (hδO hz'δ).1, hfH z' hz'δ]
  · -- away from the centre: a local branch of the root
    obtain ⟨g, O, hO, hwO, hgw, hg, hgO⟩ := local_root_branch c₁.order hn h0 hpt
    rw [← hwp] at hwO hgw
    have hfg : DifferentiableAt ℂ (f ∘ g) w := by
      refine DifferentiableAt.comp w ?_ ((hg.differentiableOn one_ne_zero w hwO).differentiableAt
        (hO.mem_nhds hwO))
      rw [hgw]
      refine orbitChart_comp_differentiableAt a hG c₁ c₂ hpt ?_
      rw [c₁.coordinate.left_inv hp]
      exact hx₂
    refine hfg.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hwO] with w' hw'
    show _ = f (g w')
    conv_lhs => rw [← (hgO w' hw').1]
    exact hT _ (hgO w' hw').2

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [surfaceProper : ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

/-- The preferred chart of `S` at a point, translated to vanish there. -/
def centeredChart (s : S) : OpenPartialHomeomorph S ℂ :=
  (@chartAt ℂ _ S _ a.charts s).trans
    (Homeomorph.addRight (-(@chartAt ℂ _ S _ a.charts s s))).toOpenPartialHomeomorph

omit [T2Space S] [SecondCountableTopology S] in
theorem centeredChart_spec (s : S) :
    s ∈ (centeredChart a s).source ∧ centeredChart a s s = 0 ∧
    HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) (centeredChart a s)
      (centeredChart a s).source ∧
    HolOn (inferInstance : ChartedSpace ℂ ℂ) a.charts (centeredChart a s).symm
      (centeredChart a s).target := by
  let _i := a.charts
  have _j := a.manifold
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) s
  refine ⟨⟨mem_chart_source ℂ s, trivial⟩, ?_, ?_, ?_⟩
  · show chartAt ℂ s s + -(chartAt ℂ s s) = 0
    rw [add_neg_cancel]
  · show ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun p => chartAt ℂ s p + -(chartAt ℂ s s)) _
    exact ((contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hm).mono fun p hp => hp.1))
  · show ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun w => (chartAt ℂ s).symm (w + -(-(chartAt ℂ s s)))) _
    exact (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
      ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) fun w hw => hw.2

include hG surfaceProper in
/-- A chosen rotation chart at the representative of each orbit. -/
def rotationChartAt (x : MulAction.orbitRel.Quotient G S) :
    RotationChart (G := G) a x.out (centeredChart a x.out) :=
  Classical.choice (rotationChart_exists a hG x.out (centeredChart a x.out)
    (centeredChart_spec a x.out).1 (centeredChart_spec a x.out).2.1
    (centeredChart_spec a x.out).2.2.1 (centeredChart_spec a x.out).2.2.2)

/-- The complex structure of the orbit space: the orbit charts of all rotation charts. -/
def surfaceQuotientAtlas (a : Atlas ℂ S)
    (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p)) [T2Space S] [SecondCountableTopology S] [ProperlyDiscontinuousSMul G S] :
    Atlas ℂ (MulAction.orbitRel.Quotient G S) where
  charts :=
    { atlas := {e | ∃ (s : S) (u : OpenPartialHomeomorph S ℂ) (c : RotationChart (G := G) a s u),
        e = surfaceOrbitChart a c}
      chartAt := fun x => surfaceOrbitChart a (rotationChartAt a hG x)
      mem_chart_source := fun x => by
        rw [surfaceOrbitChart_source]
        exact ⟨x.out, (rotationChartAt a hG x).center, Quotient.out_eq x⟩
      chart_mem_atlas := fun x => ⟨_, _, rotationChartAt a hG x, rfl⟩ }
  manifold := by
    letI : ChartedSpace ℂ (MulAction.orbitRel.Quotient G S) :=
      { atlas := {e | ∃ (s : S) (u : OpenPartialHomeomorph S ℂ) (c : RotationChart (G := G) a s u),
          e = surfaceOrbitChart a c}
        chartAt := fun x => surfaceOrbitChart a (rotationChartAt a hG x)
        mem_chart_source := fun x => by
          rw [surfaceOrbitChart_source]
          exact ⟨x.out, (rotationChartAt a hG x).center, Quotient.out_eq x⟩
        chart_mem_atlas := fun x => ⟨_, _, rotationChartAt a hG x, rfl⟩ }
    refine isManifold_of_contDiffOn 𝓘(ℂ, ℂ) 1 _ ?_
    rintro e e' ⟨s₁, u₁, c₁, rfl⟩ ⟨s₂, u₂, c₂, rfl⟩
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ] using
      orbitChart_trans_contDiffOn a hG c₁ c₂

theorem surface_quotient_holomorphic :
    Hol a.charts (surfaceQuotientAtlas a hG).charts (Quotient.mk (MulAction.orbitRel G S)) := by
  let _i := a.charts
  let _q := (surfaceQuotientAtlas a hG).charts
  intro p
  refine surface_contMDiffAt_of_chartRep continuous_quot_mk.continuousAt ?_
  let c := rotationChartAt a hG (Quotient.mk (MulAction.orbitRel G S) p)
  have hsat := (saturated_coordinate a hG c).2
  have hp : p ∈ ⋃ g : G, (fun x : S => g • x) '' c.coordinate.source :=
    (mem_saturation_iff a c p).1 (mem_chart_source ℂ (Quotient.mk (MulAction.orbitRel G S) p))
  have hopen : IsOpen (⋃ g : G, (fun x : S => g • x) '' c.coordinate.source) :=
    isOpen_iUnion fun g => isOpenMap_smul g _ c.coordinate.open_source
  have h₁ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1
      (fun q : S => surfaceOrbitChart a c (Quotient.mk _ q)) p :=
    (hsat : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt (hopen.mem_nhds hp)
  have h₂ := surface_chartRep_of_contMDiffAt h₁
  exact h₂

/-- An invariant holomorphic function descends to a holomorphic function on the orbit space. -/
theorem surface_invariant_descent (f : S → ℂ)
    (hf : Hol a.charts (inferInstance : ChartedSpace ℂ ℂ) f)
    (hi : ∀ (g : G) (p : S), f (g • p) = f p) :
    ∃ F : MulAction.orbitRel.Quotient G S → ℂ,
      Hol (surfaceQuotientAtlas a hG).charts (inferInstance : ChartedSpace ℂ ℂ) F ∧
      ∀ p, F (Quotient.mk _ p) = f p := by
  let _i := a.charts
  let _q := (surfaceQuotientAtlas a hG).charts
  have hf' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 f := hf
  let F : MulAction.orbitRel.Quotient G S → ℂ := Quotient.lift f fun p q h => by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact hi g q
  refine ⟨F, fun x => ?_, fun p => rfl⟩
  refine surface_contMDiffAt_of_chartRep
    (Continuous.quotient_lift hf'.continuous _).continuousAt ?_
  let c := rotationChartAt a hG x
  show ContDiffAt ℂ 1 (F ∘ (surfaceOrbitChart a c).symm) (surfaceOrbitChart a c x)
  have hn := c.order_pos
  let g : ℂ → ℂ := fun z => f (c.coordinate.symm z)
  have hg : DifferentiableOn ℂ g (Metric.ball 0 c.radius) := fun z hz => by
    have hzt : z ∈ c.coordinate.target := by rw [c.target]; exact hz
    have h₂ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 c.coordinate.symm z :=
      (c.inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt
        (c.coordinate.open_target.mem_nhds hzt)
    exact ((contMDiffAt_iff_contDiffAt.1 ((hf' _).comp z h₂)).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hinv : ∀ ζ : ℂ, ζ ^ c.order = 1 → ∀ z ∈ Metric.ball (0 : ℂ) c.radius, g (ζ * z) = g z := by
    intro ζ hζ z hz
    obtain ⟨h, hh⟩ := (c.effective_image ζ).2 hζ
    have hzt : z ∈ c.coordinate.target := by rw [c.target]; exact hz
    have hq := c.coordinate.map_target hzt
    have hhq := c.invariant h _ hq
    have heq : c.coordinate.symm (ζ * z) = h.val • c.coordinate.symm z := by
      rw [← hh, ← c.coordinate.right_inv hzt, ← c.equivariant h _ hq,
        c.coordinate.right_inv hzt, c.coordinate.left_inv hhq]
    show f (c.coordinate.symm (ζ * z)) = f (c.coordinate.symm z)
    rw [heq, hi]
  obtain ⟨H, hH, hgH⟩ := powerSeries_descent c.order hn c.radius c.radius_pos g hg hinv
  have hxt : surfaceOrbitChart a c x ∈ Metric.ball (0 : ℂ) (c.radius ^ c.order) := by
    obtain ⟨p, hp, hpx, hwp⟩ := surfaceOrbitChart_target_pow a c
      ((surfaceOrbitChart a c).map_source (mem_chart_source ℂ x))
    rw [hwp, Metric.mem_ball, dist_zero_right, norm_pow]
    have hpt : c.coordinate p ∈ Metric.ball (0 : ℂ) c.radius := by
      rw [← c.target]; exact c.coordinate.map_source hp
    rw [Metric.mem_ball, dist_zero_right] at hpt
    exact pow_lt_pow_left₀ hpt (norm_nonneg _) hn.ne'
  have hHd := hH.contDiffOn (n := 1) Metric.isOpen_ball
  refine ((hHd.contDiffAt (Metric.isOpen_ball.mem_nhds hxt))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hxt] with w hw
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  have hzr : z ∈ Metric.ball (0 : ℂ) c.radius := by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [← hz, norm_pow] at hw
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) c.radius_pos.le hn.ne').1 hw
  show F ((surfaceOrbitChart a c).symm w) = H w
  rw [← hz, surfaceOrbitChart_symm_pow a c hzr, ← hgH z hzr]
  rfl

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))

/-- Every orbit chart is a holomorphic chart of the orbit space. -/
theorem surfaceOrbitChart_holomorphic {s : S} {u : OpenPartialHomeomorph S ℂ}
    (c : RotationChart (G := G) a s u) :
    HolOn (surfaceQuotientAtlas a hG).charts (inferInstance : ChartedSpace ℂ ℂ)
      (surfaceOrbitChart a c) (surfaceOrbitChart a c).source ∧
    HolOn (inferInstance : ChartedSpace ℂ ℂ) (surfaceQuotientAtlas a hG).charts
      (surfaceOrbitChart a c).symm (surfaceOrbitChart a c).target := by
  let _q := (surfaceQuotientAtlas a hG).charts
  have _jq := (surfaceQuotientAtlas a hG).manifold
  have hm : surfaceOrbitChart a c ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1
      (MulAction.orbitRel.Quotient G S) :=
    StructureGroupoid.subset_maximalAtlas _ ⟨s, u, c, rfl⟩
  exact ⟨contMDiffOn_of_mem_maximalAtlas hm, contMDiffOn_symm_of_mem_maximalAtlas hm⟩

/-- A complex structure on the orbit space for which all orbit charts are holomorphic charts is
the quotient structure. -/
theorem surfaceQuotientAtlas_unique (c : Atlas ℂ (MulAction.orbitRel.Quotient G S))
    (hc : ∀ (s : S) (u : OpenPartialHomeomorph S ℂ)
      (r : RotationChart (G := G) a s u),
      HolOn c.charts (inferInstance : ChartedSpace ℂ ℂ)
        (surfaceOrbitChart a r) (surfaceOrbitChart a r).source ∧
      HolOn (inferInstance : ChartedSpace ℂ ℂ) c.charts
        (surfaceOrbitChart a r).symm (surfaceOrbitChart a r).target) :
    Hol c.charts (surfaceQuotientAtlas a hG).charts id ∧
    Hol (surfaceQuotientAtlas a hG).charts c.charts id := by
  constructor
  · intro x
    let r := rotationChartAt a hG x
    have h₁ : @ContMDiffAt ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ, ℂ) _ _ c.charts ℂ _ _ ℂ _ 𝓘(ℂ, ℂ) ℂ _ _ 1
        (surfaceOrbitChart a r) x := by
      let _c := c.charts
      exact ((hc _ _ r).1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt
        ((surfaceOrbitChart a r).open_source.mem_nhds
          (@mem_chart_source ℂ _ _ _ (surfaceQuotientAtlas a hG).charts x))
    have h₂ := @surface_chartRep_of_contMDiffAt ℂ _ _ ℂ _ _ _ _ c.charts ℂ _ _ _ x h₁
    exact @surface_contMDiffAt_of_chartRep ℂ _ _ ℂ _ _ _ _ c.charts _ _
      (surfaceQuotientAtlas a hG).charts id x continuousAt_id h₂
  · intro x
    let r := rotationChartAt a hG x
    let e := surfaceOrbitChart a r
    have hx : x ∈ e.source := @mem_chart_source ℂ _ _ _ (surfaceQuotientAtlas a hG).charts x
    have h₁ : @ContMDiffAt ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ, ℂ) ℂ _ _ ℂ _ _ ℂ _ 𝓘(ℂ, ℂ) _ _ c.charts 1
        e.symm (e x) := by
      let _c := c.charts
      exact ((hc _ _ r).2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hx))
    have h₂ := @surface_chartRep_of_contMDiffAt ℂ _ _ ℂ _ _ ℂ _ _ _ _ c.charts e.symm (e x) h₁
    rw [e.left_inv hx] at h₂
    refine @surface_contMDiffAt_of_chartRep ℂ _ _ ℂ _ _ _ _ (surfaceQuotientAtlas a hG).charts _ _
      c.charts id x continuousAt_id ?_
    refine (h₂.comp _ ?_).congr_of_eventuallyEq ?_
    · exact contDiffAt_id
    · filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with w hw
      rfl

end

end ComplexGeometry

end
