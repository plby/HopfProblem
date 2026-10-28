/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.GraphNormalization
import Lib.Geometry.Complex.Surface.Quotient
import Lib.Topology.Covering.StabilizerNeighborhood
import Lib.Topology.Covering.Quotient
import Lib.Topology.Homotopy.PuncturedPlaneCyclic
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Pushout

/-!
# Quotients and covers of Riemann surfaces

For a discrete group acting properly discontinuously on a Riemann surface: precisely invariant
stabilizer neighbourhoods and their local quotients, separation and countability of the
quotient, and its holomorphic quotient charts.
-/

noncomputable section
universe u v w w' h s t
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

namespace RiemannSurface
open HolomorphicGraph

section N29
variable (G : Type u) (S : Type s) [Group G] [TopologicalSpace S] [MulAction G S]
variable [ContinuousConstSMul G S] [T2Space S] [LocallyCompactSpace S] [ProperlyDiscontinuousSMul G S]

omit [ContinuousConstSMul G S] [T2Space S] [LocallyCompactSpace S] in
/-- A properly discontinuous action has finite stabilizers. -/
private theorem finite_stabilizer (x : S) : Finite (MulAction.stabilizer G x) := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (isCompact_singleton (x := x)) (isCompact_singleton (x := x))
  refine (hfin.subset fun g hg => ?_).to_subtype
  have : g • x = x := hg
  simp [Set.image_singleton, this]

/-- Every open neighbourhood of a point contains a precisely invariant neighbourhood of it. -/
theorem invariant_neighborhood (x : S) (O : TopologicalSpace.Opens S) (hx : x ∈ O) :
    ∃ U : StabilizerNeighborhood.Neighborhood G S x, U.domain ≤ O := by
  have := finite_stabilizer G S x
  obtain ⟨U, hxU, hUO, hU⟩ := StabilizerNeighborhood.preciselyInvariant_exists G S x O hx
  refine ⟨StabilizerNeighborhood.symmetrize G S x U hxU hU, fun y hy => hUO ?_⟩
  have hy' : y ∈ (⋂ h : MulAction.stabilizer G x, (fun z : S => h.val • z) '' (U : Set S)) := by
    rw [← StabilizerNeighborhood.symmetrize_domain G S x U hxU hU]
    exact hy
  obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.1 hy' 1
  simp only [OneMemClass.coe_one, one_smul] at hzy
  exact hzy ▸ hz

/-- The local quotient of a precisely invariant neighbourhood by its stabilizer embeds openly in
the orbit space. -/
theorem invariant_local_quotient (x : S) (U : StabilizerNeighborhood.Neighborhood G S x) :
    Topology.IsOpenEmbedding (StabilizerNeighborhood.baseChart G S x U) :=
  StabilizerNeighborhood.baseChart_openEmbedding G S x U

end N29

section N30
variable {S : Type s} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S] [FaithfulSMul G S]
variable (a : ComplexGeometry.Atlas ℂ S)
variable (hG : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun p : S => g • p))

omit [SecondCountableTopology S] in
/-- Identity principle: a holomorphic self-map of a connected Riemann surface which fixes a
nonempty open set is the identity. -/
private theorem fixed_of_open {f : S → S} (hf : ComplexGeometry.Hol a.charts a.charts f)
    (V : Set S) (hV : IsOpen V) (hne : V.Nonempty) (hfix : ∀ p ∈ V, f p = p) :
    ∀ p, f p = p := by
  let ch : ChartedSpace ℂ S := a.charts
  have hcont : Continuous f := ContMDiff.continuous hf
  let A : Set S := {p | ∀ᶠ q in 𝓝 p, f q = q}
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun p hp => hp.eventually_nhds
  have hAne : A.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, Filter.eventually_of_mem (hV.mem_nhds hp) hfix⟩
  have hFc : IsClosed {q | f q = q} := isClosed_eq hcont continuous_id
  have hAc : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have hpf : f p = p :=
      hFc.closure_subset (closure_mono (fun q (hq : q ∈ A) => hq.self_of_nhds) hp)
    by_contra hpA
    set φ := chartAt ℂ p
    have hsrc : p ∈ φ.source := mem_chart_source ℂ p
    have hrep : ContDiffAt ℂ 1 (φ ∘ f ∘ φ.symm) (φ p) := by
      have := ComplexGeometry.contDiffAt_chartRep_of_contMDiffAt_hol (hf p)
      rwa [hpf] at this
    have han : AnalyticAt ℂ (φ ∘ f ∘ φ.symm) (φ p) := by
      have hev := hrep.eventually (by simp)
      exact DifferentiableOn.analyticAt (s := {y | ContDiffAt ℂ 1 (φ ∘ f ∘ φ.symm) y})
        (fun y (hy : ContDiffAt ℂ 1 (φ ∘ f ∘ φ.symm) y) =>
          (hy.differentiableAt one_ne_zero).differentiableWithinAt) hev
    -- near `p`, the point and its image lie in the chart
    have hnear : ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ f q ∈ φ.source := by
      refine Filter.Eventually.and (φ.open_source.mem_nhds hsrc) ?_
      exact hcont.continuousAt.preimage_mem_nhds (by rw [hpf]; exact φ.open_source.mem_nhds hsrc)
    have hval : ∀ᶠ q in 𝓝 p, (φ ∘ f ∘ φ.symm) (φ q) = φ (f q) := by
      filter_upwards [hnear] with q hq
      simp [φ.left_inv hq.1]
    rcases han.eventually_eq_or_eventually_ne analyticAt_id with h | h
    · apply hpA
      have h' : ∀ᶠ q in 𝓝 p, (φ ∘ f ∘ φ.symm) (φ q) = φ q :=
        (φ.continuousAt hsrc).eventually h
      filter_upwards [h', hval, hnear] with q h1 h2 h3
      exact φ.injOn h3.2 h3.1 (h2.symm.trans h1)
    · have htend : Filter.Tendsto φ (𝓝[≠] p) (𝓝[≠] (φ p)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((φ.continuousAt hsrc).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hsrc), self_mem_nhdsWithin]
          with q hq hqp
        exact fun heq => hqp (φ.injOn hq hsrc heq)
      have hne' : ∀ᶠ q in 𝓝[≠] p, f q ≠ q := by
        filter_upwards [htend.eventually h, nhdsWithin_le_nhds hval, nhdsWithin_le_nhds hnear]
          with q h1 h2 h3 heq
        exact h1 (by rw [h2, heq]; rfl)
      have hfreq : ∃ᶠ q in 𝓝[≠] p, q ∈ A := by
        rw [← mem_closure_ne_iff_frequently_within]
        rwa [show A \ {p} = A from Set.sdiff_singleton_eq_self hpA]
      obtain ⟨q, hqA, hq⟩ := (hfreq.and_eventually hne').exists
      exact hq hqA.self_of_nhds
  have := (IsClopen.eq_univ ⟨hAc, hAo⟩ hAne)
  intro p
  have hp : p ∈ A := this ▸ Set.mem_univ p
  exact hp.self_of_nhds

include hG in
/-- At a point with a centered holomorphic coordinate, an effective action has a rotation chart
with faithful character; the stabilizer is cyclic of the order of the chart. -/
theorem effective_rotation (s : S) (u : OpenPartialHomeomorph S ℂ)
    (hs : s ∈ u.source) (hz : u s = 0)
    (hu : ComplexGeometry.HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) u u.source)
    (hui : ComplexGeometry.HolOn (inferInstance : ChartedSpace ℂ ℂ) a.charts u.symm u.target) :
    ∃ c : ComplexGeometry.RotationChart (G := G) a s u,
      Function.Injective c.character ∧ c.order = Nat.card (MulAction.stabilizer G s) ∧
      IsCyclic (MulAction.stabilizer G s) := by
  obtain ⟨c⟩ := ComplexGeometry.rotationChart_exists (G := G) a hG s u hs hz hu hui
  have hinj : Function.Injective c.character := by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hfix : ∀ p ∈ c.coordinate.source, h.val • p = p := by
      intro p hp
      refine c.coordinate.injOn (c.invariant h p hp) hp ?_
      rw [c.equivariant h p hp, hh, Units.val_one, one_mul]
    have hall := fixed_of_open a (hG h.val) _ c.coordinate.open_source
      ⟨s, c.center⟩ hfix
    exact Subtype.ext (eq_of_smul_eq_smul (fun p => by rw [hall p, one_smul]) : h.val = 1)
  have hfin := c.finite_stabilizer
  refine ⟨c, hinj, ?_, ?_⟩
  · have hpos : NeZero c.order := ⟨c.order_pos.ne'⟩
    let e : MulAction.stabilizer G s → rootsOfUnity c.order ℂ := fun h =>
      ⟨c.character h, (mem_rootsOfUnity _ _).2 (Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact (c.effective_image _).1 ⟨h, rfl⟩))⟩
    have he : Function.Bijective e := by
      refine ⟨fun h₁ h₂ heq => hinj (congrArg Subtype.val heq), fun ζ => ?_⟩
      have hζ : ((ζ : ℂˣ) : ℂ) ^ c.order = 1 := by
        have := (mem_rootsOfUnity _ _).1 ζ.2
        rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
      obtain ⟨h, hh⟩ := (c.effective_image _).2 hζ
      exact ⟨h, Subtype.ext (Units.ext hh)⟩
    rw [Nat.card_eq_of_bijective e he, Complex.card_rootsOfUnity]
  · exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp c.character)
      (Units.val_injective.comp hinj)

end N30

section N31
variable (G : Type u) (S : Type s) [Group G] [TopologicalSpace S] [MulAction G S]
variable [ContinuousConstSMul G S] [T2Space S] [LocallyCompactSpace S] [ProperlyDiscontinuousSMul G S]

/-- The orbit space of a properly discontinuous action on a locally compact Hausdorff space is
Hausdorff, and the quotient map is open. -/
theorem quotient_separation : T2Space (MulAction.orbitRel.Quotient G S) ∧
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G S)) :=
  ⟨t2Space_of_properlyDiscontinuousSMul_of_t2Space, MulAction.isOpenQuotientMap_quotientMk⟩

end N31

section N32
variable (G : Type u) (S : Type s) [Group G] [TopologicalSpace S] [MulAction G S]
variable [ContinuousConstSMul G S] [SecondCountableTopology S]

/-- The orbit space of a continuous action on a second-countable space is second countable. -/
theorem quotient_countability : SecondCountableTopology (MulAction.orbitRel.Quotient G S) :=
  ContinuousConstSMul.secondCountableTopology

/-- Every open subset of the orbit space is second countable. -/
theorem quotient_open_countability (O : TopologicalSpace.Opens (MulAction.orbitRel.Quotient G S)) :
    SecondCountableTopology O := by
  have := quotient_countability G S
  infer_instance

end N32

section N33
variable {S : Type s} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S]
variable (a : ComplexGeometry.Atlas ℂ S)
variable (hG : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun p : S => g • p))

/-- The coarse quotient atlas: the holomorphic atlas of the orbit space given by the power
coordinates of rotation charts. -/
def coarseAtlas {S : Type s} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S]
    [ContinuousConstSMul G S] [ProperlyDiscontinuousSMul G S]
    (a : ComplexGeometry.Atlas ℂ S)
    (hG : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun p : S => g • p)) :
    ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S) :=
  ComplexGeometry.surfaceQuotientAtlas (G := G) a hG

/-- Each quotient chart, including those at cone values, is biholomorphic onto its image for the
coarse atlas. -/
theorem coarse_chart_holomorphic [ConnectedSpace S] [FaithfulSMul G S] {x : S} {u : OpenPartialHomeomorph S ℂ}
    (c : ComplexGeometry.RotationChart (G := G) a x u) :
    ComplexGeometry.HolOn (coarseAtlas a hG).charts (inferInstance : ChartedSpace ℂ ℂ)
      (ComplexGeometry.surfaceOrbitChart a c) (ComplexGeometry.surfaceOrbitChart a c).source ∧
    ComplexGeometry.HolOn (inferInstance : ChartedSpace ℂ ℂ) (coarseAtlas a hG).charts
      (ComplexGeometry.surfaceOrbitChart a c).symm (ComplexGeometry.surfaceOrbitChart a c).target :=
  ComplexGeometry.surfaceOrbitChart_holomorphic a hG c

end N33

section N34
variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]

private theorem punctured_ball_isPathConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ {c}) := by
  have := PuncturedPlaneCyclic.puncturedBall_pathConnectedSpace r hr
  have h := isPathConnected_range (f := fun z : PuncturedPlaneCyclic.PuncturedBall r =>
    c + ((z.1 : Metric.ball (0 : ℂ) r) : ℂ)) (by fun_prop)
  convert h using 1
  ext w
  constructor
  · rintro ⟨hw, hne⟩
    refine ⟨⟨⟨w - c, ?_⟩, sub_ne_zero.2 hne⟩, by simp⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  · rintro ⟨⟨⟨z, hz⟩, hz0⟩, rfl⟩
    refine ⟨?_, by simpa using hz0⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hz

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] in
/-- Every point has arbitrarily small open coordinate discs: chart preimages of round balls. -/
private theorem exists_coordinate_disc (x : S) (O : Set S) (hO : IsOpen O) (hx : x ∈ O) :
    ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      (chartAt ℂ x).symm '' Metric.ball (chartAt ℂ x x) r ⊆ O := by
  set φ := chartAt ℂ x
  have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' O) := φ.continuousOn_symm.isOpen_inter_preimage
    φ.open_target hO
  have hmem : φ x ∈ φ.target ∩ φ.symm ⁻¹' O :=
    ⟨φ.map_source (mem_chart_source ℂ x), by simpa [φ.left_inv (mem_chart_source ℂ x)] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT _ hmem
  exact ⟨r, hr, fun z hz => (hball hz).1, by rintro _ ⟨z, hz, rfl⟩; exact (hball hz).2⟩

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] in
private theorem coordinate_disc_open (x : S) {r : ℝ}
    (hsub : Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    IsOpen ((chartAt ℂ x).symm '' Metric.ball (chartAt ℂ x x) r) := by
  rw [(chartAt ℂ x).symm_image_eq_source_inter_preimage hsub]
  exact (chartAt ℂ x).continuousOn.isOpen_inter_preimage (chartAt ℂ x).open_source
    Metric.isOpen_ball

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] in
/-- A punctured coordinate disc is path connected and nonempty. -/
private theorem coordinate_disc_punctured (x : S) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    (chartAt ℂ x).symm '' Metric.ball (chartAt ℂ x x) r \ {x} =
        (chartAt ℂ x).symm '' (Metric.ball (chartAt ℂ x x) r \ {chartAt ℂ x x}) ∧
      IsPathConnected ((chartAt ℂ x).symm '' Metric.ball (chartAt ℂ x x) r \ {x}) := by
  set φ := chartAt ℂ x
  have hsrc := mem_chart_source ℂ x
  have heq : φ.symm '' Metric.ball (φ x) r \ {x} = φ.symm '' (Metric.ball (φ x) r \ {φ x}) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      refine ⟨z, ⟨hz, fun hzx => hne ?_⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hzx ⊢
      rw [hzx, φ.left_inv hsrc]
    · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, fun hzx => hne ?_⟩
      rw [Set.mem_singleton_iff] at hzx ⊢
      rw [← hzx, φ.right_inv (hsub hz)]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (punctured_ball_isPathConnected _ hr).image' (φ.continuousOn_symm.mono
    (Set.sdiff_subset.trans hsub))

/-- The complement of a closed discrete subset of a connected Riemann surface is path connected:
paths are rerouted around the deleted points through punctured coordinate discs. -/
theorem discrete_complement_connected (D : Set S) (hc : IsClosed D) (hd : DiscreteTopology D)
    (hne : Dᶜ.Nonempty) : PathConnectedSpace ↥(Dᶜ) := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyPathConnectedSpace ↥(Dᶜ) := hc.isOpen_compl.locallyPathConnectedSpace
  rw [pathConnectedSpace_iff_connectedSpace, ← isConnected_iff_connectedSpace]
  refine ⟨hne, fun u v hu hv hcov hDu hDv => ?_⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  -- at a deleted point, small punctured discs avoid `D`
  have hdisc : ∀ d ∈ D, ∀ O : Set S, IsOpen O → d ∈ O → ∃ B : Set S, IsOpen B ∧ d ∈ B ∧ B ⊆ O ∧
      B \ {d} ⊆ Dᶜ ∧ IsPreconnected (B \ {d}) ∧ (B \ {d}).Nonempty := by
    intro d hdD O hO hdO
    obtain ⟨W, hW, hWD⟩ : ∃ W : Set S, IsOpen W ∧ W ∩ D = {d} := by
      have := isOpen_discrete ({⟨d, hdD⟩} : Set D)
      obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 this
      refine ⟨W, hW, Set.ext fun y => ⟨fun ⟨hyW, hyD⟩ => ?_, ?_⟩⟩
      · have : (⟨y, hyD⟩ : D) ∈ ({⟨d, hdD⟩} : Set D) := by
          rw [← hWe]; exact hyW
        simpa using this
      · intro hy
        rw [Set.mem_singleton_iff.1 hy]
        have : (⟨d, hdD⟩ : D) ∈ Subtype.val ⁻¹' W := by rw [hWe]; rfl
        exact ⟨this, hdD⟩
    have hdW : d ∈ W := (hWD.symm ▸ Set.mem_singleton d : d ∈ W ∩ D).1
    obtain ⟨r, hr, hsub, himg⟩ := exists_coordinate_disc d (O ∩ W) (hO.inter hW) ⟨hdO, hdW⟩
    obtain ⟨heq, hpc⟩ := coordinate_disc_punctured d hr hsub
    refine ⟨_, coordinate_disc_open d hsub, ⟨chartAt ℂ d d, Metric.mem_ball_self hr,
      (chartAt ℂ d).left_inv (mem_chart_source ℂ d)⟩, himg.trans Set.inter_subset_left,
      ?_, hpc.isConnected.isPreconnected, ?_⟩
    · rintro y ⟨hyB, hyd⟩ hyD
      exact hyd (by simpa [← hWD] using (⟨(himg hyB).2, hyD⟩ : y ∈ W ∩ D))
    · rw [heq]
      refine Set.Nonempty.image _ ⟨chartAt ℂ d d + (r / 2 : ℝ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · rw [Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact (by linarith : r / 2 ≠ 0)
  -- the two sides of a separation, extended over the deleted points
  let U' : Set S := {x | ∃ W ∈ 𝓝 x, W ∩ Dᶜ ⊆ u}
  let V' : Set S := {x | ∃ W ∈ 𝓝 x, W ∩ Dᶜ ⊆ v}
  have hU'o : IsOpen U' := isOpen_iff_mem_nhds.2 fun x ⟨W, hW, hWu⟩ => by
    filter_upwards [eventually_mem_nhds_iff.2 hW] with y hy using ⟨W, hy, hWu⟩
  have hV'o : IsOpen V' := isOpen_iff_mem_nhds.2 fun x ⟨W, hW, hWv⟩ => by
    filter_upwards [eventually_mem_nhds_iff.2 hW] with y hy using ⟨W, hy, hWv⟩
  have hcover : ∀ x, x ∈ U' ∨ x ∈ V' := by
    intro x
    by_cases hxD : x ∈ D
    · obtain ⟨B, hB, hxB, -, hBD, hBc, -⟩ := hdisc x hxD Set.univ isOpen_univ trivial
      have hsplit : B \ {x} ⊆ u ∩ Dᶜ ∨ B \ {x} ⊆ v ∩ Dᶜ := by
        refine hBc.subset_or_subset (hu.inter hc.isOpen_compl) (hv.inter hc.isOpen_compl) ?_ ?_
        · rw [Set.disjoint_left]
          rintro y ⟨hyu, hyD⟩ ⟨hyv, -⟩
          have : y ∈ Dᶜ ∩ (u ∩ v) := ⟨hyD, hyu, hyv⟩
          rw [hempty] at this
          exact this
        · exact fun y hy => (hcov (hBD hy)).elim (fun h => Or.inl ⟨h, hBD hy⟩)
            (fun h => Or.inr ⟨h, hBD hy⟩)
      have hB' : ∀ y ∈ B ∩ Dᶜ, y ∈ B \ {x} := fun y ⟨hyB, hyD⟩ =>
        ⟨hyB, fun hyx => hyD (by rw [Set.mem_singleton_iff.1 hyx]; exact hxD)⟩
      rcases hsplit with h | h
      · exact Or.inl ⟨B, hB.mem_nhds hxB, fun y hy => (h (hB' y hy)).1⟩
      · exact Or.inr ⟨B, hB.mem_nhds hxB, fun y hy => (h (hB' y hy)).1⟩
    · rcases hcov hxD with h | h
      · exact Or.inl ⟨u, hu.mem_nhds h, Set.inter_subset_left⟩
      · exact Or.inr ⟨v, hv.mem_nhds h, Set.inter_subset_left⟩
  have hdisj : ∀ x, x ∈ U' → x ∈ V' → False := by
    rintro x ⟨W₁, hW₁, hW₁u⟩ ⟨W₂, hW₂, hW₂v⟩
    obtain ⟨y, hyW, hyD⟩ : ∃ y, y ∈ W₁ ∩ W₂ ∧ y ∈ Dᶜ := by
      by_cases hxD : x ∈ D
      · obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.1 (Filter.inter_mem hW₁ hW₂)
        obtain ⟨B, -, -, hBO, hBD, -, ⟨y, hy⟩⟩ := hdisc x hxD O hO hxO
        exact ⟨y, hOsub (hBO hy.1), hBD hy⟩
      · exact ⟨x, ⟨mem_of_mem_nhds hW₁, mem_of_mem_nhds hW₂⟩, hxD⟩
    have : y ∈ Dᶜ ∩ (u ∩ v) := ⟨hyD, hW₁u ⟨hyW.1, hyD⟩, hW₂v ⟨hyW.2, hyD⟩⟩
    rw [hempty] at this
    exact this
  have hU'ne : U'.Nonempty := by
    obtain ⟨x, hxD, hxu⟩ := hDu
    exact ⟨x, u, hu.mem_nhds hxu, Set.inter_subset_left⟩
  have hV'ne : V'.Nonempty := by
    obtain ⟨x, hxD, hxv⟩ := hDv
    exact ⟨x, v, hv.mem_nhds hxv, Set.inter_subset_left⟩
  have hcl : IsClosed U' := by
    have : U'ᶜ = V' := Set.ext fun x =>
      ⟨fun hx => (hcover x).resolve_left hx, fun hx hxU => hdisj x hxU hx⟩
    rw [← isOpen_compl_iff, this]
    exact hV'o
  have huniv := IsClopen.eq_univ ⟨hcl, hU'o⟩ hU'ne
  obtain ⟨x, hx⟩ := hV'ne
  exact hdisj x (huniv ▸ Set.mem_univ x) hx

/-- A connected Riemann surface is path connected and locally path connected, and every point has
a simply connected open neighbourhood (a coordinate disc). -/
theorem surface_cover_prerequisites : PathConnectedSpace S ∧ LocallyPathConnectedSpace S ∧
    ∀ x : S, ∃ V : TopologicalSpace.Opens S, x ∈ V ∧ SimplyConnectedSpace V := by
  have hlpc : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  refine ⟨pathConnectedSpace_iff_connectedSpace.2 inferInstance, hlpc, fun x => ?_⟩
  set φ := chartAt ℂ x
  obtain ⟨r, hr, hsub, -⟩ := exists_coordinate_disc x Set.univ isOpen_univ trivial
  refine ⟨⟨_, coordinate_disc_open x hsub⟩, ⟨φ x, Metric.mem_ball_self hr,
    φ.left_inv (mem_chart_source ℂ x)⟩, ?_⟩
  have hs : φ.symm '' Metric.ball (φ x) r ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hsub hz)
  have hi : φ '' (φ.symm '' Metric.ball (φ x) r) = Metric.ball (φ x) r := by
    rw [Set.image_image, Set.image_congr (fun z hz => φ.right_inv (hsub hz)), Set.image_id']
  have : ContractibleSpace (Metric.ball (φ x) r) :=
    (convex_ball _ _).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
  have : ContractibleSpace (φ.symm '' Metric.ball (φ x) r) :=
    (φ.homeomorphOfImageSubsetSource hs hi).contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

end N34

section N37
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]

/-- The total space of a covering of a Hausdorff space is Hausdorff. -/
theorem covering_hausdorff (p : E → B) (hp : IsCoveringMap p) : T2Space E := by
  refine ⟨fun e₁ e₂ hne => ?_⟩
  by_cases hp12 : p e₁ = p e₂
  · obtain ⟨s₁, s₂, h₁, h₂, he₁, he₂, hdis⟩ := hp.isSeparatedMap e₁ e₂ hp12 hne
    exact ⟨s₁, s₂, h₁, h₂, he₁, he₂, hdis⟩
  · obtain ⟨u₁, u₂, h₁, h₂, hu₁, hu₂, hdis⟩ := t2_separation hp12
    exact ⟨p ⁻¹' u₁, p ⁻¹' u₂, h₁.preimage hp.continuous, h₂.preimage hp.continuous, hu₁, hu₂,
      hdis.preimage p⟩

end N37

section N40

/-- The positive circle of radius `r` about the origin, as a loop in the punctured plane. -/
private def circleLoop (r : ℝ) (hr : 0 < r) : C(unitInterval, {z : ℂ // z ≠ 0}) :=
  ⟨fun t => ⟨r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), mul_ne_zero
    (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)⟩, by fun_prop⟩

/-- The circle loop is not null-homotopic in the punctured plane: its lift through the
exponential covering ends at `log r + 2πi`, not at `log r`. -/
private theorem circleLoop_not_null (r : ℝ) (hr : 0 < r) :
    ¬ (circleLoop r hr).HomotopicRel
      (ContinuousMap.const unitInterval ⟨(r : ℂ), by exact_mod_cast hr.ne'⟩) {0, 1} := by
  intro h
  have cov := Complex.isCoveringMap_exp
  set e : ℂ := (Real.log r : ℂ)
  have hexp : Complex.exp e = r := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  have he : circleLoop r hr 0 = (⟨Complex.exp e, Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (by simp [circleLoop, hexp])
  have he' : ContinuousMap.const unitInterval
      (⟨(r : ℂ), by exact_mod_cast hr.ne'⟩ : {z : ℂ // z ≠ 0}) 0 =
      (⟨Complex.exp e, Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (by simp [hexp])
  have h1 := cov.liftPath_apply_one_eq_of_homotopicRel h e he he'
  let Γ : C(unitInterval, ℂ) := ⟨fun t => e + 2 * Real.pi * Complex.I * (t : ℝ), by fun_prop⟩
  have hΓ : Γ = cov.liftPath (circleLoop r hr) e he := by
    refine (cov.eq_liftPath_iff' he).2 ⟨funext fun t => Subtype.ext ?_, by simp [Γ]⟩
    simp only [Function.comp_apply, Γ, ContinuousMap.coe_mk, circleLoop, Complex.exp_add, hexp]
  have hconst : cov.liftPath (ContinuousMap.const unitInterval
      (⟨(r : ℂ), by exact_mod_cast hr.ne'⟩ : {z : ℂ // z ≠ 0})) e he' =
      ContinuousMap.const unitInterval e := cov.liftPath_const he'
  rw [← hΓ, hconst] at h1
  simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
    ContinuousMap.const_apply, add_eq_left] at h1
  have : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  exact this h1

/-- Deleting from a simply connected plane domain a nonempty closed discrete set leaves a domain
that is not simply connected: a small circle around a deleted point has winding number one. -/
theorem punctured_domain_not_simplyConnected (O : TopologicalSpace.Opens ℂ)
    (hO : SimplyConnectedSpace O) (D : Set ℂ) (hc : IsClosed D) (hd : DiscreteTopology D)
    (hne : (D ∩ (O : Set ℂ)).Nonempty) (hreg : ((O : Set ℂ) \ D).Nonempty) :
    ¬ SimplyConnectedSpace ↥((O : Set ℂ) \ D) := by
  intro hsc
  obtain ⟨p₀, hpD, hpO⟩ := hne
  obtain ⟨W, hW, hWD⟩ : ∃ W : Set ℂ, IsOpen W ∧ W ∩ D = {p₀} := by
    have := isOpen_discrete ({⟨p₀, hpD⟩} : Set D)
    obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 this
    refine ⟨W, hW, Set.ext fun y => ⟨fun ⟨hyW, hyD⟩ => ?_, fun hy => ?_⟩⟩
    · have : (⟨y, hyD⟩ : D) ∈ ({⟨p₀, hpD⟩} : Set D) := by rw [← hWe]; exact hyW
      simpa using this
    · rw [Set.mem_singleton_iff.1 hy]
      have : (⟨p₀, hpD⟩ : D) ∈ Subtype.val ⁻¹' W := by rw [hWe]; rfl
      exact ⟨this, hpD⟩
  have hpW : p₀ ∈ W := (hWD.symm ▸ Set.mem_singleton p₀ : p₀ ∈ W ∩ D).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW.inter O.isOpen) p₀ ⟨hpW, hpO⟩
  set r := ε / 2
  have hr : 0 < r := by positivity
  have hmem : ∀ t : unitInterval,
      p₀ + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) ∈ (O : Set ℂ) \ D := by
    intro t
    have hin : p₀ + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) ∈ Metric.ball p₀ ε := by
      have hn : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))‖ = 1 := by
        rw [show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hn, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      show ε / 2 < ε
      linarith
    refine ⟨(hball hin).2, fun hD => ?_⟩
    have : p₀ + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) ∈ W ∩ D := ⟨(hball hin).1, hD⟩
    rw [hWD, Set.mem_singleton_iff, add_eq_left] at this
    exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _) this
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((0 : unitInterval) : ℝ)) := by
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
      mul_zero, Complex.exp_zero]
    exact Complex.exp_two_pi_mul_I
  let x₀ : ↥((O : Set ℂ) \ D) := ⟨_, hmem 0⟩
  let c : Path x₀ x₀ :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := Subtype.ext (by simp only; rw [h1]) }
  have hh : c.Homotopic (Path.refl x₀) := SimplyConnectedSpace.paths_homotopic c (Path.refl x₀)
  let F : C(↥((O : Set ℂ) \ D), {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨z.1 - p₀, sub_ne_zero.2 fun h => z.2.2 (h ▸ hpD)⟩, by fun_prop⟩
  have h2 := hh.map F
  apply circleLoop_not_null r hr
  have e1 : (c.map F.continuous).toContinuousMap = circleLoop r hr := by
    ext t
    simp [c, F, circleLoop]
  have e2 : ((Path.refl x₀).map F.continuous).toContinuousMap =
      ContinuousMap.const unitInterval ⟨(r : ℂ), by exact_mod_cast hr.ne'⟩ := by
    ext t
    simp [x₀, F]
  rw [← e1, ← e2]
  exact h2

end N40

section N41
variable {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
variable {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
variable {E : Type u} {U : Type v} {W : Type w}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
variable [AddCommGroup W] [Module ℂ W]

/-- A holomorphic subbundle pulls back along a holomorphic map from a Riemann surface, and so does
its family of annihilators. -/
theorem plane_pullback [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,ℂ) 1 T] [T2Space T] [SecondCountableTopology T] [ConnectedSpace T] [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (P : S → Submodule ℂ E) (n : ℕ) (hP : HolPlane (H := H) P n)
    (f : T → S) (hf : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,H) 1 f) :
    HolPlane (H := ℂ) (P ∘ f) n ∧
    (fun t => (P (f t)).dualAnnihilator) = (fun s => (P s).dualAnnihilator) ∘ f := by
  refine ⟨fun t => ?_, rfl⟩
  obtain ⟨O, hO, A, hA, hfr⟩ := hP (f t)
  refine ⟨⟨f ⁻¹' O, O.isOpen.preimage hf.continuous⟩, hO, fun t => A (f t),
    fun v ell => (hA v ell).comp hf.contMDiffOn fun _ ht => ht, fun t' ht' => hfr (f t') ht'⟩

/-- On the inverse image of a graph domain, the pulled-back subbundle is the graph of the
pulled-back coordinate. -/
theorem local_graph_pullback [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,ℂ) 1 T] [T2Space T] [SecondCountableTopology T] [ConnectedSpace T] [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (P : S → Submodule ℂ (U × W)) (Z : S → U →ₗ[ℂ] W)
    (O : Set S) (hZ : ∀ s ∈ O, P s = kernelPlane (Z s)) (f : T → S) :
    ∀ t ∈ f ⁻¹' O, (P ∘ f) t = kernelPlane ((Z ∘ f) t) :=
  fun t ht => hZ (f t) ht

end N41

section N42
variable {S : Type s} {T : Type t} [TopologicalSpace S] [TopologicalSpace T]
variable [ChartedSpace ℂ S] [ChartedSpace ℂ T]
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
variable {H : Type v} {G : Type w} [Group H] [Group G] [MulAction H T] [MulAction G S]

/-- An equivariant holomorphic subbundle on an intermediate cover, invariant under the kernel of the
deck homomorphism, descends uniquely to a holomorphic equivariant subbundle of the base. -/
theorem equivariant_plane_descent [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ,ℂ) 1 T] [T2Space T] [SecondCountableTopology T] [ConnectedSpace T]
    [FiniteDimensional ℂ E] (f : T → S) (hf : IsQuotientMap f)
    (nu : H →* G) (hnu : Function.Surjective nu)
    (he : ∀ h t, f (h • t) = nu h • f t)
    (hfib : ∀ x y : T, f x = f y ↔ ∃ h : H, nu h = 1 ∧ h • x = y)
    (hlocal : ∀ s : S, ∃ e : OpenPartialHomeomorph T S, s ∈ e.target ∧
      (∀ t ∈ e.source, e t = f t) ∧ ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e.symm e.target)
    (A : G →* E ≃ₗ[ℂ] E) (P : T → Submodule ℂ E) (n : ℕ)
    (hP : HolPlane (H := ℂ) P n)
    (hc : ∀ h t, P (h • t) = (P t).map (A (nu h)).toLinearMap) :
    ∃! Q : S → Submodule ℂ E,
      HolPlane (H := ℂ) Q n ∧ Q ∘ f = P ∧
      ∀ g s, Q (g • s) = (Q s).map (A g).toLinearMap := by
  classical
  have hsurj := hf.surjective
  have hwd : ∀ x y : T, f x = f y → P x = P y := by
    intro x y hxy
    obtain ⟨h, hh, rfl⟩ := (hfib x y).1 hxy
    rw [hc, hh, map_one]
    ext v
    simp
  let Q : S → Submodule ℂ E := fun s => P (hsurj s).choose
  have hQf : Q ∘ f = P := funext fun t => hwd _ _ ((hsurj (f t)).choose_spec)
  have hQ : ∀ t, Q (f t) = P t := fun t => congrFun hQf t
  refine ⟨Q, ⟨fun s => ?_, hQf, fun g s => ?_⟩, fun Q' ⟨_, hQ'f, _⟩ => funext fun s => ?_⟩
  · obtain ⟨e, hse, hef, hesymm⟩ := hlocal s
    obtain ⟨O, hO, B, hB, hfr⟩ := hP (e.symm s)
    refine ⟨⟨e.target ∩ e.symm ⁻¹' O, e.continuousOn_symm.isOpen_inter_preimage e.open_target
      O.isOpen⟩, ⟨hse, hO⟩, fun s' => B (e.symm s'), fun v ell => ?_, fun s' hs' => ?_⟩
    · exact (hB v ell).comp (hesymm.mono Set.inter_subset_left) fun _ h => h.2
    · have hfs : f (e.symm s') = s' := by rw [← hef _ (e.map_target hs'.1), e.right_inv hs'.1]
      refine ⟨(hfr _ hs'.2).1, ?_⟩
      rw [(hfr _ hs'.2).2, ← hQ, hfs]
  · obtain ⟨t, rfl⟩ := hsurj s
    obtain ⟨h, rfl⟩ := hnu g
    rw [← he, hQ, hQ, hc]
  · obtain ⟨t, rfl⟩ := hsurj s
    rw [hQ, ← congrFun hQ'f t]
    rfl

end N42

end RiemannSurface
