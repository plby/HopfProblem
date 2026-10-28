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
import Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover
import Lib.Geometry.Complex.Surface.BranchedCover
import Lib.Topology.Homotopy.QuotientCoveringSpace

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

section N36
variable {B : Type s} [TopologicalSpace B]
abbrev PathCover (b : B) := Σ y : B, Path.Homotopic.Quotient b y
def pathCoverNeighborhood (b : B) (x : PathCover b) (V : TopologicalSpace.Opens B) : Set (PathCover b) :=
  {z | ∃ q : Path x.1 z.1, Set.range q ⊆ V ∧ z.2 = x.2.trans (Path.Homotopic.Quotient.mk q)}
def pathCoverTopology (b : B) : TopologicalSpace (PathCover b) :=
  TopologicalSpace.generateFrom {O | ∃ x : PathCover b, ∃ V : TopologicalSpace.Opens B,
    x.1 ∈ V ∧ SimplyConnectedSpace V ∧ O = pathCoverNeighborhood b x V}
attribute [local instance] pathCoverTopology
def pathCoverBase (b : B) : PathCover b := ⟨b, Path.Homotopic.Quotient.refl b⟩
def pathCoverProjection (b : B) : PathCover b → B := Sigma.fst

private theorem self_mem_neighborhood {b : B} (x : PathCover b) {V : TopologicalSpace.Opens B}
    (hx : x.1 ∈ V) : x ∈ pathCoverNeighborhood b x V :=
  ⟨Path.refl x.1, Set.range_subset_iff.2 fun _ => hx, by
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]⟩

private theorem neighborhood_fst {b : B} {x z : PathCover b} {V : TopologicalSpace.Opens B}
    (hz : z ∈ pathCoverNeighborhood b x V) : z.1 ∈ V := by
  obtain ⟨q, hq, -⟩ := hz
  have := hq ⟨1, rfl⟩
  rwa [Path.target] at this

private theorem neighborhood_mono {b : B} {x z : PathCover b} {W V : TopologicalSpace.Opens B}
    (hz : z ∈ pathCoverNeighborhood b x W) (hVW : V ≤ W) :
    pathCoverNeighborhood b z V ⊆ pathCoverNeighborhood b x W := by
  obtain ⟨r, hr, hzr⟩ := hz
  rintro w ⟨q, hq, hwq⟩
  refine ⟨r.trans q, ?_, ?_⟩
  · rw [Path.trans_range]
    exact Set.union_subset hr (hq.trans hVW)
  · rw [hwq, hzr, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]

/-- Coordinate discs are simply connected. -/
private theorem exists_simply_connected [ChartedSpace ℂ B] (x : B) (W : Set B) (hW : IsOpen W)
    (hx : x ∈ W) : ∃ V : TopologicalSpace.Opens B, x ∈ V ∧ (V : Set B) ⊆ W ∧
      SimplyConnectedSpace V := by
  set φ := chartAt ℂ x
  have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' W) := φ.continuousOn_symm.isOpen_inter_preimage
    φ.open_target hW
  have hmem : φ x ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨φ.map_source (mem_chart_source ℂ x), by simpa [φ.left_inv (mem_chart_source ℂ x)] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT _ hmem
  have hsub : Metric.ball (φ x) r ⊆ φ.target := fun z hz => (hball hz).1
  have hopen : IsOpen (φ.symm '' Metric.ball (φ x) r) := by
    rw [φ.symm_image_eq_source_inter_preimage hsub]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  refine ⟨⟨_, hopen⟩, ⟨φ x, Metric.mem_ball_self hr, φ.left_inv (mem_chart_source ℂ x)⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact (hball hz).2, ?_⟩
  change IsSimplyConnected (φ.symm '' Metric.ball (φ x) r)
  have hemb := φ.symm.isOpenEmbedding_restrict.isEmbedding
  have himg : φ.symm '' Metric.ball (φ x) r =
      (φ.symm.source.domRestrict φ.symm) '' ((↑) ⁻¹' Metric.ball (φ x) r) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg, hemb.isSimplyConnected_image]
  have hval : ((↑) : φ.symm.source → ℂ) '' ((↑) ⁻¹' Metric.ball (φ x) r) =
      Metric.ball (φ x) r := by
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 hsub
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, hval]
  have := (convex_ball (φ x) r).contractibleSpace (Metric.nonempty_ball.2 hr)
  exact SimplyConnectedSpace.ofContractible _

/-- A path inside a simply connected open set. -/
private def innerPath {V : TopologicalSpace.Opens B} (hV : SimplyConnectedSpace V) {a c : B}
    (ha : a ∈ V) (hc : c ∈ V) : Path a c :=
  (PathConnectedSpace.somePath (⟨a, ha⟩ : V) ⟨c, hc⟩).map continuous_subtype_val

private theorem innerPath_range {V : TopologicalSpace.Opens B} (hV : SimplyConnectedSpace V)
    {a c : B} (ha : a ∈ V) (hc : c ∈ V) : Set.range (innerPath hV ha hc) ⊆ V := by
  rintro _ ⟨t, rfl⟩
  exact (PathConnectedSpace.somePath (⟨a, ha⟩ : V) ⟨c, hc⟩ t).2

/-- Paths inside a simply connected open set are homotopic. -/
private theorem class_eq_of_range {V : TopologicalSpace.Opens B} (hV : SimplyConnectedSpace V)
    {a c : B} (p q : Path a c) (hp : Set.range p ⊆ V) (hq : Set.range q ⊆ V) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
  Path.Homotopic.Quotient.eq.2 (SimplyConnectedCover.homotopic_of_mem hV p q
    (fun t => hp ⟨t, rfl⟩) (fun t => hq ⟨t, rfl⟩))

private theorem isBasis_neighborhoods [ChartedSpace ℂ B] (b : B) :
    TopologicalSpace.IsTopologicalBasis {O : Set (PathCover b) | ∃ x : PathCover b,
      ∃ V : TopologicalSpace.Opens B, x.1 ∈ V ∧ SimplyConnectedSpace V ∧
        O = pathCoverNeighborhood b x V} where
  exists_subset_inter := by
    rintro _ ⟨x₁, W₁, hx₁, -, rfl⟩ _ ⟨x₂, W₂, hx₂, -, rfl⟩ z ⟨hz₁, hz₂⟩
    obtain ⟨V, hzV, hVW, hV⟩ := exists_simply_connected z.1 ((W₁ : Set B) ∩ W₂)
      (W₁.isOpen.inter W₂.isOpen) ⟨neighborhood_fst hz₁, neighborhood_fst hz₂⟩
    exact ⟨_, ⟨z, V, hzV, hV, rfl⟩, self_mem_neighborhood z hzV,
      fun w hw => ⟨neighborhood_mono hz₁ (fun y hy => (hVW hy).1) hw,
        neighborhood_mono hz₂ (fun y hy => (hVW hy).2) hw⟩⟩
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨V, hzV, -, hV⟩ := exists_simply_connected z.1 Set.univ isOpen_univ trivial
    exact ⟨_, ⟨z, V, hzV, hV, rfl⟩, self_mem_neighborhood z hzV⟩
  eq_generateFrom := rfl

private theorem neighborhood_isOpen {b : B} (x : PathCover b) {V : TopologicalSpace.Opens B}
    (hx : x.1 ∈ V) (hV : SimplyConnectedSpace V) : IsOpen (pathCoverNeighborhood b x V) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, V, hx, hV, rfl⟩

private theorem neighborhood_mem_nhds {b : B} (x : PathCover b) {V : TopologicalSpace.Opens B}
    (hx : x.1 ∈ V) (hV : SimplyConnectedSpace V) : pathCoverNeighborhood b x V ∈ 𝓝 x :=
  (neighborhood_isOpen x hx hV).mem_nhds (self_mem_neighborhood x hx)

/-- Every neighbourhood of a point contains one of its continuation neighbourhoods. -/
private theorem exists_neighborhood_subset [ChartedSpace ℂ B] {b : B} {z : PathCover b}
    {S : Set (PathCover b)} (hS : S ∈ 𝓝 z) : ∃ V : TopologicalSpace.Opens B, z.1 ∈ V ∧
      SimplyConnectedSpace V ∧ pathCoverNeighborhood b z V ⊆ S := by
  obtain ⟨_, ⟨x, W, -, hW, rfl⟩, hz, hsub⟩ := (isBasis_neighborhoods b).mem_nhds_iff.1 hS
  exact ⟨W, neighborhood_fst hz, hW, (neighborhood_mono hz le_rfl).trans hsub⟩

private theorem tendsto_pathCover [ChartedSpace ℂ B] {b : B} {Y : Type*} {l : Filter Y}
    {f : Y → PathCover b} {z : PathCover b}
    (h : ∀ V : TopologicalSpace.Opens B, z.1 ∈ V → SimplyConnectedSpace V →
      ∀ᶠ y in l, f y ∈ pathCoverNeighborhood b z V) :
    Filter.Tendsto f l (𝓝 z) := by
  intro S hS
  obtain ⟨V, hzV, hV, hsub⟩ := exists_neighborhood_subset hS
  exact Filter.mem_of_superset (h V hzV hV) fun y hy => hsub hy

private theorem continuous_pathCoverProjection [ChartedSpace ℂ B] (b : B) :
    Continuous (pathCoverProjection b) := by
  rw [continuous_iff_continuousAt]
  intro z U hU
  obtain ⟨W, hWU, hWo, hzW⟩ := mem_nhds_iff.1 hU
  obtain ⟨V, hzV, hVW, hV⟩ := exists_simply_connected z.1 W hWo hzW
  exact Filter.mem_map.2 (Filter.mem_of_superset (neighborhood_mem_nhds z hzV hV)
    fun w hw => hWU (hVW (neighborhood_fst hw)))

/-- The point of the sheet through `z` over `v`. -/
private def sheet {b : B} (z : PathCover b) {V : TopologicalSpace.Opens B}
    (hV : SimplyConnectedSpace V) (hz : z.1 ∈ V) (v : B) : PathCover b := by
  classical
  exact if hv : v ∈ V then ⟨v, z.2.trans (Path.Homotopic.Quotient.mk (innerPath hV hz hv))⟩ else z

private theorem sheet_of_mem {b : B} (z : PathCover b) {V : TopologicalSpace.Opens B}
    (hV : SimplyConnectedSpace V) (hz : z.1 ∈ V) {v : B} (hv : v ∈ V) :
    sheet z hV hz v = ⟨v, z.2.trans (Path.Homotopic.Quotient.mk (innerPath hV hz hv))⟩ := by
  simp [sheet, hv]

private theorem sheet_mem {b : B} (z : PathCover b) {V : TopologicalSpace.Opens B}
    (hV : SimplyConnectedSpace V) (hz : z.1 ∈ V) {v : B} (hv : v ∈ V) :
    sheet z hV hz v ∈ pathCoverNeighborhood b z V := by
  rw [sheet_of_mem z hV hz hv]
  exact ⟨innerPath hV hz hv, innerPath_range hV hz hv, rfl⟩

/-- Points of a continuation neighbourhood are determined by their projection. -/
private theorem eq_sheet {b : B} (z : PathCover b) {V : TopologicalSpace.Opens B}
    (hV : SimplyConnectedSpace V) (hz : z.1 ∈ V) {w : PathCover b}
    (hw : w ∈ pathCoverNeighborhood b z V) : sheet z hV hz w.1 = w := by
  obtain ⟨q, hq, hwq⟩ := hw
  have hw1 : w.1 ∈ V := neighborhood_fst ⟨q, hq, hwq⟩
  rw [sheet_of_mem z hV hz hw1]
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [hwq, class_eq_of_range hV _ q (innerPath_range hV hz hw1) hq]

private theorem continuousOn_sheet [ChartedSpace ℂ B] {b : B} (z : PathCover b)
    {V : TopologicalSpace.Opens B} (hV : SimplyConnectedSpace V) (hz : z.1 ∈ V) :
    ContinuousOn (sheet z hV hz) V := by
  intro v hv
  refine tendsto_pathCover fun V' hv' hV' => ?_
  rw [sheet_of_mem z hV hz hv] at hv'
  obtain ⟨D, hvD, hDsub, hD⟩ := exists_simply_connected v ((V : Set B) ∩ V')
    (V.isOpen.inter V'.isOpen) ⟨hv, hv'⟩
  filter_upwards [nhdsWithin_le_nhds (D.isOpen.mem_nhds hvD)] with v' hv'D
  have hv'V : v' ∈ V := (hDsub hv'D).1
  rw [sheet_of_mem z hV hz hv'V, sheet_of_mem z hV hz hv]
  refine ⟨innerPath hD hvD hv'D, (innerPath_range hD hvD hv'D).trans fun y hy => (hDsub hy).2, ?_⟩
  change z.2.trans _ = (z.2.trans _).trans _
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  refine class_eq_of_range hV _ _ (innerPath_range hV hz hv'V) ?_
  rw [Path.trans_range]
  exact Set.union_subset (innerPath_range hV hz hv)
    ((innerPath_range hD hvD hv'D).trans fun y hy => (hDsub hy).1)

/-- The sheet through `z` over a simply connected open set, as a local inverse of the
projection. -/
private def sheetHomeomorph [ChartedSpace ℂ B] {b : B} (z : PathCover b)
    {V : TopologicalSpace.Opens B} (hV : SimplyConnectedSpace V) (hz : z.1 ∈ V) :
    OpenPartialHomeomorph (PathCover b) B where
  toFun := pathCoverProjection b
  invFun := sheet z hV hz
  source := pathCoverNeighborhood b z V
  target := V
  map_source' _ hw := neighborhood_fst hw
  map_target' _ hv := sheet_mem z hV hz hv
  left_inv' _ hw := eq_sheet z hV hz hw
  right_inv' v hv := by rw [sheet_of_mem z hV hz hv]; rfl
  open_source := neighborhood_isOpen z hz hV
  open_target := V.isOpen
  continuousOn_toFun := (continuous_pathCoverProjection b).continuousOn
  continuousOn_invFun := continuousOn_sheet z hV hz

private theorem isLocalHomeomorph_pathCoverProjection [ChartedSpace ℂ B] (b : B) :
    IsLocalHomeomorph (pathCoverProjection b) := by
  intro z
  obtain ⟨V, hzV, -, hV⟩ := exists_simply_connected z.1 Set.univ isOpen_univ trivial
  exact ⟨sheetHomeomorph z hV hzV, self_mem_neighborhood z hzV, rfl⟩

def pathCoverAtlas [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B] (b : B) :
    ComplexGeometry.Atlas ℂ (PathCover b) :=
  Classical.choose (ComplexGeometry.liftGerm_localHomeomorph_atlas
    ⟨inferInstance, inferInstance⟩ (pathCoverProjection b) (isLocalHomeomorph_pathCoverProjection b))

private theorem pathCoverAtlas_hol [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B] (b : B) :
    ComplexGeometry.Hol (pathCoverAtlas b).charts (inferInstance : ChartedSpace ℂ B)
      (pathCoverProjection b) :=
  Classical.choose_spec (ComplexGeometry.liftGerm_localHomeomorph_atlas
    ⟨inferInstance, inferInstance⟩ (pathCoverProjection b) (isLocalHomeomorph_pathCoverProjection b))

private theorem quotient_trans_left_cancel {x y z : B} (a : Path.Homotopic.Quotient x y)
    {c c' : Path.Homotopic.Quotient y z} (h : a.trans c = a.trans c') : c = c' := by
  have := congrArg (fun d => a.symm.trans d) h
  simpa [← Path.Homotopic.Quotient.trans_assoc] using this

private theorem quotient_trans_right_cancel {x y z : B} {a a' : Path.Homotopic.Quotient x y}
    (c : Path.Homotopic.Quotient y z) (h : a.trans c = a'.trans c) : a = a' := by
  have := congrArg (fun d => d.trans c.symm) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using this

/-- Prepending loops at the base point: the deck action on the path cover. -/
private abbrev prependAction (b : B) : MulAction (FundamentalGroup B b)ᵐᵒᵖ (PathCover b) where
  smul a z := ⟨z.1, a.unop.trans z.2⟩
  one_smul z := by
    change (⟨z.1, Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.refl b) z.2⟩ :
      PathCover b) = z
    rw [Path.Homotopic.Quotient.refl_trans]
  mul_smul a c z := by
    change (⟨z.1, Path.Homotopic.Quotient.trans (a.unop.trans c.unop) z.2⟩ : PathCover b) =
      ⟨z.1, a.unop.trans (c.unop.trans z.2)⟩
    rw [Path.Homotopic.Quotient.trans_assoc]

attribute [local instance] prependAction

private theorem prepend_apply {b : B} (a : (FundamentalGroup B b)ᵐᵒᵖ) (z : PathCover b) :
    a • z = ⟨z.1, a.unop.trans z.2⟩ := rfl

private theorem prepend_mem {b : B} (a : (FundamentalGroup B b)ᵐᵒᵖ) {z w : PathCover b}
    {V : TopologicalSpace.Opens B} (hw : w ∈ pathCoverNeighborhood b z V) :
    a • w ∈ pathCoverNeighborhood b (a • z) V := by
  obtain ⟨q, hq, hwq⟩ := hw
  refine ⟨q, hq, ?_⟩
  change a.unop.trans w.2 = (a.unop.trans z.2).trans _
  rw [hwq]
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

private theorem continuous_prepend [ChartedSpace ℂ B] {b : B} (a : (FundamentalGroup B b)ᵐᵒᵖ) :
    Continuous fun z : PathCover b => a • z := by
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_pathCover fun V hV hV' => ?_
  filter_upwards [neighborhood_mem_nhds z hV hV'] with w hw
  exact prepend_mem a hw

/-- A deck translate meeting a continuation neighbourhood is trivial. -/
private theorem prepend_disjoint {b : B} (z : PathCover b) {V : TopologicalSpace.Opens B}
    (hV : SimplyConnectedSpace V) (a : (FundamentalGroup B b)ᵐᵒᵖ) {w : PathCover b}
    (hw : w ∈ pathCoverNeighborhood b z V) (haw : a • w ∈ pathCoverNeighborhood b z V) :
    a = 1 := by
  obtain ⟨q, hq, hwq⟩ := hw
  obtain ⟨q', hq', hwq'⟩ := haw
  change a.unop.trans w.2 = z.2.trans _ at hwq'
  rw [hwq, class_eq_of_range hV q' q hq' hq, ← Path.Homotopic.Quotient.trans_assoc] at hwq'
  have h1 := quotient_trans_right_cancel _ hwq'
  have h2 : a.unop.trans z.2 = (Path.Homotopic.Quotient.refl b).trans z.2 := by
    rw [h1, Path.Homotopic.Quotient.refl_trans]
  exact MulOpposite.unop_injective (quotient_trans_right_cancel _ h2)

private theorem prepend_fiber {b : B} {x y : PathCover b} (h : x.1 = y.1) :
    ∃ a : (FundamentalGroup B b)ᵐᵒᵖ, a • y = x := by
  obtain ⟨c, α⟩ := x
  obtain ⟨c', β⟩ := y
  change c = c' at h
  subst h
  refine ⟨MulOpposite.op (α.trans β.symm), ?_⟩
  change (⟨c, (α.trans β.symm).trans β⟩ : PathCover b) = ⟨c, α⟩
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- A quotient map of the path cover whose fibres are orbits of a group of deck translations is
a principal covering. -/
private theorem isQuotientCoveringMap_of_orbits [ChartedSpace ℂ B] {b : B} {Y : Type*}
    [TopologicalSpace Y] (K : Subgroup (FundamentalGroup B b)ᵐᵒᵖ) (f : PathCover b → Y)
    (hq : IsQuotientMap f) (hfib : ∀ {x y}, f x = f y ↔ x ∈ MulAction.orbit K y) :
    IsQuotientCoveringMap f K where
  __ := hq
  continuous_const_smul a := continuous_prepend (a : (FundamentalGroup B b)ᵐᵒᵖ)
  apply_eq_iff_mem_orbit := hfib
  disjoint z := by
    obtain ⟨V, hzV, -, hV⟩ := exists_simply_connected z.1 Set.univ isOpen_univ trivial
    refine ⟨_, neighborhood_mem_nhds z hzV hV, fun a ⟨_, ⟨w, hw, rfl⟩, haw⟩ => ?_⟩
    exact Subtype.ext (prepend_disjoint z hV (a : (FundamentalGroup B b)ᵐᵒᵖ) hw haw)

private theorem isQuotientCoveringMap_projection [ChartedSpace ℂ B] (b : B)
    (hs : Surjective (pathCoverProjection b)) :
    IsQuotientCoveringMap (pathCoverProjection b) (FundamentalGroup B b)ᵐᵒᵖ where
  __ := (isLocalHomeomorph_pathCoverProjection b).isOpenMap.isQuotientMap
    (continuous_pathCoverProjection b) hs
  continuous_const_smul a := continuous_prepend a
  apply_eq_iff_mem_orbit := fun {x y} => by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := prepend_fiber h
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      rfl
  disjoint z := by
    obtain ⟨V, hzV, -, hV⟩ := exists_simply_connected z.1 Set.univ isOpen_univ trivial
    exact ⟨_, neighborhood_mem_nhds z hzV hV, fun a ⟨_, ⟨w, hw, rfl⟩, haw⟩ =>
      prepend_disjoint z hV a hw haw⟩

/-- Monodromy of the path cover appends the path class. -/
private def MonodromyFormula {b : B} (cov : IsCoveringMap (pathCoverProjection b)) {x y : B}
    (γ : Path.Homotopic.Quotient x y) : Prop :=
  ∀ (z : PathCover b) (hz : z.1 = x),
    (cov.monodromy γ ⟨z, hz⟩).1 = ⟨y, z.2.trans (γ.cast hz rfl)⟩

private theorem monodromyFormula_local [ChartedSpace ℂ B] {b : B}
    (cov : IsCoveringMap (pathCoverProjection b)) {x y : B} (α : Path x y)
    {V : TopologicalSpace.Opens B} (hV : SimplyConnectedSpace V) (hα : Set.range α ⊆ V) :
    MonodromyFormula cov (Path.Homotopic.Quotient.mk α) := by
  intro z hz
  subst hz
  have hz : z.1 ∈ V := by
    have := hα ⟨0, rfl⟩
    rwa [Path.source] at this
  have hy : y ∈ V := by
    have := hα ⟨1, rfl⟩
    rwa [Path.target] at this
  let Γ : C(unitInterval, PathCover b) := ⟨fun t => sheet z hV hz (α t),
    (continuousOn_sheet z hV hz).comp_continuous α.continuous fun t => hα ⟨t, rfl⟩⟩
  have hΓ : Γ = cov.liftPath α z (α.source.trans rfl) := by
    refine (cov.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · change (sheet z hV hz (α t)).1 = α t
      rw [sheet_of_mem z hV hz (hα ⟨t, rfl⟩)]
    · change sheet z hV hz (α 0) = z
      rw [Path.source]
      exact eq_sheet z hV hz (self_mem_neighborhood z hz)
  change cov.liftPath α z (α.source.trans rfl) 1 = _
  rw [← hΓ]
  change sheet z hV hz (α 1) = _
  rw [Path.target, sheet_of_mem z hV hz hy, Path.Homotopic.Quotient.cast_rfl_rfl,
    class_eq_of_range hV _ α (innerPath_range hV hz hy) hα]

private theorem monodromyFormula_refl {b : B} (cov : IsCoveringMap (pathCoverProjection b))
    (x : B) : MonodromyFormula cov (Path.Homotopic.Quotient.refl x) := by
  intro z hz
  subst hz
  rw [cov.monodromy_refl, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_refl]
  rfl

private theorem monodromyFormula_trans {b : B} (cov : IsCoveringMap (pathCoverProjection b))
    {x y w : B} {γ : Path.Homotopic.Quotient x y} {γ' : Path.Homotopic.Quotient y w}
    (h : MonodromyFormula cov γ) (h' : MonodromyFormula cov γ') :
    MonodromyFormula cov (γ.trans γ') := by
  intro z hz
  subst hz
  rw [cov.monodromy_trans_apply]
  have he := h z rfl
  generalize cov.monodromy γ ⟨z, rfl⟩ = e at he ⊢
  obtain ⟨⟨c, δ⟩, hc⟩ := e
  change c = y at hc
  subst hc
  obtain ⟨-, hδ⟩ := Sigma.mk.inj he
  have hδ := eq_of_heq hδ
  have h'' := h' ⟨c, δ⟩ rfl
  rw [h'', Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
  change (⟨w, δ.trans γ'⟩ : PathCover b) = ⟨w, z.2.trans (γ.trans γ')⟩
  rw [hδ, Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc]

private theorem monodromyFormula_of_cast {b : B} (cov : IsCoveringMap (pathCoverProjection b))
    {x y x' y' : B} (γ : Path.Homotopic.Quotient x y) (hx : x' = x) (hy : y' = y)
    (h : MonodromyFormula cov (γ.cast hx hy)) : MonodromyFormula cov γ := by
  subst hx
  subst hy
  simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using h

private theorem monodromyFormula_all [ChartedSpace ℂ B] {b : B}
    (cov : IsCoveringMap (pathCoverProjection b)) {x y : B} (γ : Path.Homotopic.Quotient x y) :
    MonodromyFormula cov γ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk α => ?_
  choose V hcV _ hV using fun c : B => exists_simply_connected c Set.univ isOpen_univ trivial
  have hpre : Set.univ ⊆ ⋃ c, α ⁻¹' (V c : Set B) := fun t _ => Set.mem_iUnion.2 ⟨α t, hcV _⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun c => (V c).isOpen.preimage α.continuous) hpre
  have hwalk : ∀ k, MonodromyFormula cov (Path.Homotopic.Quotient.mk (α.subpath 0 (t k))) := by
    intro k
    induction k with
    | zero =>
      rw [ht0, Path.subpath_self, Path.Homotopic.Quotient.mk_refl]
      exact monodromyFormula_refl cov _
    | succ k ih =>
      obtain ⟨c, hc⟩ := hsub k
      have hloc := monodromyFormula_local cov (α.subpath (t k) (t (k + 1))) (hV c) (by
        rw [α.range_subpath_of_le _ _ (hmono (Nat.le_succ k))]
        exact Set.image_subset_iff.2 hc)
      have hconcat :
          (Path.Homotopic.Quotient.mk (α.subpath 0 (t k))).trans
              (Path.Homotopic.Quotient.mk (α.subpath (t k) (t (k + 1)))) =
            Path.Homotopic.Quotient.mk (α.subpath 0 (t (k + 1))) := by
        rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨Path.Homotopy.subpathTransSubpath α 0 (t k) (t (k + 1))⟩
      rw [← hconcat]
      exact monodromyFormula_trans cov ih hloc
  have h := hwalk n
  rw [hn n le_rfl, Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast] at h
  exact monodromyFormula_of_cast cov _ α.source α.target h

private theorem pathCoverProjection_surjective [ChartedSpace ℂ B] [ConnectedSpace B] (b : B) :
    Surjective (pathCoverProjection b) := by
  have : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  have : PathConnectedSpace B := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  intro y
  exact ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b y)⟩, rfl⟩

private theorem isCoveringMap_pathCoverProjection [ChartedSpace ℂ B] (b : B)
    (hs : Surjective (pathCoverProjection b)) : IsCoveringMap (pathCoverProjection b) :=
  (isQuotientCoveringMap_projection b hs).isCoveringMap

private theorem monodromy_base [ChartedSpace ℂ B] {b : B}
    (cov : IsCoveringMap (pathCoverProjection b)) {y : B} (γ : Path.Homotopic.Quotient b y) :
    (cov.monodromy γ ⟨pathCoverBase b, rfl⟩).1 = ⟨y, γ⟩ := by
  have h := monodromyFormula_all cov γ (pathCoverBase b) rfl
  change _ = (⟨y, (Path.Homotopic.Quotient.refl b).trans (γ.cast rfl rfl)⟩ : PathCover b) at h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h
  rw [h]
  change (⟨y, (Path.Homotopic.Quotient.refl b).trans γ⟩ : PathCover b) = _
  rw [Path.Homotopic.Quotient.refl_trans]

private theorem pathConnectedSpace_pathCover [ChartedSpace ℂ B] {b : B}
    (cov : IsCoveringMap (pathCoverProjection b)) : PathConnectedSpace (PathCover b) := by
  have hj : ∀ z : PathCover b, Joined (pathCoverBase b) z := fun z => by
    obtain ⟨y, γ⟩ := z
    have hf := monodromy_base cov γ
    obtain ⟨Γ, -⟩ := Path.Homotopic.Quotient.mk_surjective
      (cov.liftPathQuotient γ ⟨pathCoverBase b, rfl⟩)
    exact hf ▸ ⟨Γ⟩
  exact ⟨⟨pathCoverBase b⟩, fun z w => (hj z).symm.trans (hj w)⟩

theorem universal_path_cover [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B]
    [ConnectedSpace B] (b : B) :
    IsCoveringMap (pathCoverProjection b) ∧ Function.Surjective (pathCoverProjection b) ∧
      SimplyConnectedSpace (PathCover b) ∧
      ComplexGeometry.Hol (pathCoverAtlas b).charts (inferInstance : ChartedSpace ℂ B) (pathCoverProjection b) := by
  have hs := pathCoverProjection_surjective b
  have hp := isQuotientCoveringMap_projection b hs
  have : PathConnectedSpace (PathCover b) := pathConnectedSpace_pathCover hp.isCoveringMap
  refine ⟨hp.isCoveringMap, hs, ?_, pathCoverAtlas_hol b⟩
  refine hp.simplyConnectedSpace_of_fundamentalGroupToMulOpposite_injective (x := b)
    ⟨pathCoverBase b, rfl⟩ fun γ γ' hγ => ?_
  have h₁ := hp.unop_fundamentalGroupToMulOpposite_smul (x := b) (e := ⟨pathCoverBase b, rfl⟩) (γ := γ)
  have h₂ := hp.unop_fundamentalGroupToMulOpposite_smul (x := b) (e := ⟨pathCoverBase b, rfl⟩) (γ := γ')
  rw [hγ, h₂, monodromy_base, monodromy_base] at h₁
  obtain ⟨-, h⟩ := Sigma.mk.inj h₁
  exact (eq_of_heq h).symm

def intermediateMap {S : Type t} [TopologicalSpace S] (p : S → B) (hp : IsCoveringMap p)
    (b : B) (s : S) (hs : p s = b) : PathCover b → S :=
  fun z => (hp.monodromy z.2 ⟨s,hs⟩).val

/-- Inside the target of a local inverse, monodromy is the local inverse. -/
private theorem monodromy_local_inverse {S : Type t} [TopologicalSpace S] {p : S → B}
    (hp : IsCoveringMap p) (e : OpenPartialHomeomorph S B) (he : ∀ y ∈ e.source, e y = p y)
    {x : S} (hx : x ∈ e.source) {c y : B} (hxc : p x = c) (q : Path c y)
    (hq : Set.range q ⊆ e.target) :
    (hp.monodromy (Path.Homotopic.Quotient.mk q) ⟨x, hxc⟩).1 = e.symm y := by
  subst hxc
  let Γ : C(unitInterval, S) := ⟨fun t => e.symm (q t),
    e.continuousOn_symm.comp_continuous q.continuous fun t => hq ⟨t, rfl⟩⟩
  have hΓ : Γ = hp.liftPath q x (q.source.trans rfl) := by
    refine (hp.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · change p (e.symm (q t)) = q t
      rw [← he _ (e.map_target (hq ⟨t, rfl⟩)), e.right_inv (hq ⟨t, rfl⟩)]
    · change e.symm (q 0) = x
      rw [q.source, ← he x hx, e.left_inv hx]
  change hp.liftPath q x (q.source.trans rfl) 1 = _
  rw [← hΓ]
  change e.symm (q 1) = _
  rw [q.target]

private theorem intermediateMap_trans {S : Type t} [TopologicalSpace S] (p : S → B)
    (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) (z : PathCover b) {y : B}
    (q : Path z.1 y) :
    intermediateMap p hp b s hs ⟨y, z.2.trans (Path.Homotopic.Quotient.mk q)⟩ =
      (hp.monodromy (Path.Homotopic.Quotient.mk q) (hp.monodromy z.2 ⟨s, hs⟩)).1 := by
  simp only [intermediateMap, IsCoveringMap.monodromy_trans_apply]

/-- On a continuation neighbourhood inside the target of a local inverse of `p`, the intermediate
map is the local inverse composed with the projection. -/
private theorem intermediateMap_eq_local {S : Type t} [TopologicalSpace S] (p : S → B)
    (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) (z : PathCover b)
    (e : OpenPartialHomeomorph S B) (he : ∀ y ∈ e.source, e y = p y)
    (hz : intermediateMap p hp b s hs z ∈ e.source) {V : TopologicalSpace.Opens B}
    (hVe : (V : Set B) ⊆ e.target) {w : PathCover b} (hw : w ∈ pathCoverNeighborhood b z V) :
    intermediateMap p hp b s hs w = e.symm w.1 := by
  obtain ⟨q, hq, hwq⟩ := hw
  have hw' : w = ⟨w.1, z.2.trans (Path.Homotopic.Quotient.mk q)⟩ := Sigma.ext rfl (heq_of_eq hwq)
  rw [hw', intermediateMap_trans]
  exact monodromy_local_inverse hp e he hz (hp.monodromy z.2 ⟨s, hs⟩).2 q (hq.trans hVe)

private theorem intermediateMap_over {S : Type t} [TopologicalSpace S] (p : S → B)
    (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) (z : PathCover b) :
    p (intermediateMap p hp b s hs z) = z.1 :=
  (hp.monodromy z.2 ⟨s, hs⟩).2

private theorem localInverse_of_covering {S : Type t} [TopologicalSpace S] {p : S → B}
    (hp : IsCoveringMap p) (x : S) :
    ∃ e : OpenPartialHomeomorph S B, x ∈ e.source ∧ ∀ y ∈ e.source, e y = p y := by
  obtain ⟨e, hx, rfl⟩ := hp.isLocalHomeomorph x
  exact ⟨e, hx, fun _ _ => rfl⟩

private theorem continuous_intermediateMap [ChartedSpace ℂ B] {S : Type t} [TopologicalSpace S]
    (p : S → B) (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) :
    Continuous (intermediateMap p hp b s hs) := by
  rw [continuous_iff_continuousAt]
  intro z W hW
  obtain ⟨e, hze, he⟩ := localInverse_of_covering hp (intermediateMap p hp b s hs z)
  obtain ⟨W', hW'W, hW'o, hzW'⟩ := mem_nhds_iff.1 hW
  have hz1 : z.1 ∈ e.target ∩ e.symm ⁻¹' W' := by
    rw [← intermediateMap_over p hp b s hs z, ← he _ hze]
    exact ⟨e.map_source hze, by rw [Set.mem_preimage, e.left_inv hze]; exact hzW'⟩
  obtain ⟨V, hzV, hVsub, hV⟩ := exists_simply_connected z.1 _
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target hW'o) hz1
  refine Filter.mem_map.2 (Filter.mem_of_superset (neighborhood_mem_nhds z hzV hV) fun w hw => ?_)
  change intermediateMap p hp b s hs w ∈ W
  rw [intermediateMap_eq_local p hp b s hs z e he hze (fun y hy => (hVsub hy).1) hw]
  exact hW'W (hVsub (neighborhood_fst hw)).2

private theorem isOpenMap_intermediateMap [ChartedSpace ℂ B] {S : Type t} [TopologicalSpace S]
    (p : S → B) (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) :
    IsOpenMap (intermediateMap p hp b s hs) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzO, rfl⟩
  obtain ⟨e, hze, he⟩ := localInverse_of_covering hp (intermediateMap p hp b s hs z)
  obtain ⟨V₀, hzV₀, hV₀, hsub⟩ := exists_neighborhood_subset (hO.mem_nhds hzO)
  have hz1 : z.1 ∈ e.target := by
    rw [← intermediateMap_over p hp b s hs z, ← he _ hze]
    exact e.map_source hze
  obtain ⟨V, hzV, hVsub, hV⟩ := exists_simply_connected z.1 _ (V₀.isOpen.inter e.open_target)
    ⟨hzV₀, hz1⟩
  have himg : e.symm '' (e.target ∩ V) ⊆ intermediateMap p hp b s hs '' O := by
    rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    have hw := sheet_mem z hV hzV hv
    refine ⟨sheet z hV hzV v, hsub (neighborhood_mono (self_mem_neighborhood z hzV₀)
      (fun y hy => (hVsub hy).1) hw), ?_⟩
    rw [intermediateMap_eq_local p hp b s hs z e he hze (fun y hy => (hVsub hy).2) hw,
      sheet_of_mem z hV hzV hv]
  refine Filter.mem_of_superset ((e.symm.isOpen_image_source_inter V.isOpen).mem_nhds ?_) himg
  refine ⟨z.1, ⟨hz1, hzV⟩, ?_⟩
  rw [← intermediateMap_over p hp b s hs z, ← he _ hze, e.left_inv hze]

/-- The loops whose monodromy fixes `s`. -/
private def deckStabilizer {S : Type t} [TopologicalSpace S] (p : S → B) (hp : IsCoveringMap p)
    (b : B) (s : S) (hs : p s = b) : Subgroup (FundamentalGroup B b)ᵐᵒᵖ where
  carrier := {a | hp.monodromy a.unop ⟨s, hs⟩ = ⟨s, hs⟩}
  one_mem' := by
    change hp.monodromy (Path.Homotopic.Quotient.refl b) ⟨s, hs⟩ = ⟨s, hs⟩
    rw [hp.monodromy_refl]
    rfl
  mul_mem' {a c} ha hc := by
    change hp.monodromy (a.unop.trans c.unop) ⟨s, hs⟩ = ⟨s, hs⟩
    rw [hp.monodromy_trans_apply]
    change hp.monodromy a.unop ⟨s, hs⟩ = ⟨s, hs⟩ at ha
    change hp.monodromy c.unop ⟨s, hs⟩ = ⟨s, hs⟩ at hc
    rw [ha, hc]
  inv_mem' {a} ha := by
    change hp.monodromy a.unop ⟨s, hs⟩ = ⟨s, hs⟩ at ha
    change hp.monodromy (Path.Homotopic.Quotient.symm a.unop) ⟨s, hs⟩ = ⟨s, hs⟩
    have h := hp.monodromy_trans_apply a.unop (Path.Homotopic.Quotient.symm a.unop) ⟨s, hs⟩
    rw [Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl, ha] at h
    exact h.symm

private theorem intermediateMap_fibre [ChartedSpace ℂ B] {S : Type t} [TopologicalSpace S]
    (p : S → B) (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) {x y : PathCover b} :
    intermediateMap p hp b s hs x = intermediateMap p hp b s hs y ↔
      x ∈ MulAction.orbit (deckStabilizer p hp b s hs) y := by
  constructor
  · intro h
    have h1 : x.1 = y.1 := by
      rw [← intermediateMap_over p hp b s hs x, h, intermediateMap_over p hp b s hs y]
    obtain ⟨a, rfl⟩ := prepend_fiber h1
    refine ⟨⟨a, ?_⟩, rfl⟩
    change hp.monodromy a.unop ⟨s, hs⟩ = ⟨s, hs⟩
    change (hp.monodromy (a.unop.trans y.2) ⟨s, hs⟩).1 = (hp.monodromy y.2 ⟨s, hs⟩).1 at h
    rw [hp.monodromy_trans_apply] at h
    exact (hp.monodromy_bijective y.2).1 (Subtype.ext h)
  · rintro ⟨⟨a, ha⟩, rfl⟩
    change (hp.monodromy (a.unop.trans y.2) ⟨s, hs⟩).1 = (hp.monodromy y.2 ⟨s, hs⟩).1
    change hp.monodromy a.unop ⟨s, hs⟩ = ⟨s, hs⟩ at ha
    rw [hp.monodromy_trans_apply, ha]

private theorem intermediateMap_surjective {S : Type t} [TopologicalSpace S]
    [PathConnectedSpace S] (p : S → B) (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) :
    Surjective (intermediateMap p hp b s hs) := by
  intro s'
  let σ : Path s s' := PathConnectedSpace.somePath s s'
  let γ : Path.Homotopic.Quotient b (p s') :=
    ((Path.Homotopic.Quotient.mk σ).map ⟨p, hp.continuous⟩).cast hs.symm rfl
  refine ⟨⟨p s', γ⟩, ?_⟩
  have := hp.monodromy_eq_of_map_eq (γ := γ) (ex := ⟨s, hs⟩) (ey := ⟨s', rfl⟩)
    (Path.Homotopic.Quotient.mk σ) (by
      simp only [γ]
      rfl)
  exact congrArg Subtype.val this

theorem intermediate_cover {S : Type t} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [PathConnectedSpace S]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B] [ConnectedSpace B]
    (p : S → B) (hp : IsCoveringMap p)
    (hph : ∀ x : S, ∃ e : OpenPartialHomeomorph S B, x ∈ e.source ∧
      (∀ y ∈ e.source, e y = p y) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e e.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e.symm e.target)
    (b : B) (s : S) (hs : p s = b) :
    p ∘ intermediateMap p hp b s hs = pathCoverProjection b ∧
    intermediateMap p hp b s hs (pathCoverBase b) = s ∧
    Function.Surjective (intermediateMap p hp b s hs) ∧
    IsCoveringMap (intermediateMap p hp b s hs) ∧
    ComplexGeometry.Hol (pathCoverAtlas b).charts (inferInstance : ChartedSpace ℂ S)
      (intermediateMap p hp b s hs) ∧
    (∀ f : PathCover b → S, Continuous f → p ∘ f = pathCoverProjection b →
      f (pathCoverBase b) = s → f = intermediateMap p hp b s hs) := by
  have hsurj := intermediateMap_surjective p hp b s hs
  have hcont := continuous_intermediateMap p hp b s hs
  have hover : p ∘ intermediateMap p hp b s hs = pathCoverProjection b :=
    funext (intermediateMap_over p hp b s hs)
  refine ⟨hover, ?_, hsurj, ?_, ?_, ?_⟩
  · change (hp.monodromy (Path.Homotopic.Quotient.refl b) ⟨s, hs⟩).1 = s
    rw [hp.monodromy_refl]
    rfl
  · exact (isQuotientCoveringMap_of_orbits (deckStabilizer p hp b s hs) _
      ((isOpenMap_intermediateMap p hp b s hs).isQuotientMap hcont hsurj)
      (intermediateMap_fibre p hp b s hs)).isCoveringMap
  · intro z
    obtain ⟨e, hze, he, -, hsym⟩ := hph (intermediateMap p hp b s hs z)
    have hz1 : z.1 ∈ e.target := by
      rw [← intermediateMap_over p hp b s hs z, ← he _ hze]
      exact e.map_source hze
    obtain ⟨V, hzV, hVsub, hV⟩ := exists_simply_connected z.1 _ e.open_target hz1
    let _ := (pathCoverAtlas b).charts
    have hc : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (e.symm ∘ pathCoverProjection b) z :=
      (hsym.contMDiffAt (e.open_target.mem_nhds hz1)).comp z (pathCoverAtlas_hol b z)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [neighborhood_mem_nhds z hzV hV] with w hw
    exact intermediateMap_eq_local p hp b s hs z e he hze hVsub hw
  · intro f hf hpf hf0
    have : PreconnectedSpace (PathCover b) := by
      have hsB := pathCoverProjection_surjective (B := B) b
      have := pathConnectedSpace_pathCover (isQuotientCoveringMap_projection b hsB).isCoveringMap
      infer_instance
    refine hp.eq_of_comp_eq hf hcont (hpf.trans hover.symm) (pathCoverBase b) ?_
    rw [hf0]
    change s = (hp.monodromy (Path.Homotopic.Quotient.refl b) ⟨s, hs⟩).1
    rw [hp.monodromy_refl]
    rfl

theorem holomorphic_cover_localInverse {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (a : ComplexGeometry.Atlas ℂ X) (c : ComplexGeometry.Atlas ℂ Y)
    (p : X → Y) (hp : IsCoveringMap p) (hh : ComplexGeometry.Hol a.charts c.charts p) (x : X) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧
      (∀ y ∈ e.source, e y = p y) ∧
      ComplexGeometry.HolOn a.charts c.charts e e.source ∧
      ComplexGeometry.HolOn c.charts a.charts e.symm e.target := by
  obtain ⟨e, hx, rfl⟩ := hp.isLocalHomeomorph x
  have he : ComplexGeometry.HolOn a.charts c.charts e e.source := by
    let _ := a.charts
    let _ := c.charts
    exact hh.contMDiffOn
  exact ⟨e, hx, fun _ _ => rfl, he, ComplexGeometry.liftGerm_curve_inverse a c e he⟩

end N36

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

section N38
variable {B : Type s} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B]
variable [T2Space B] [SecondCountableTopology B] [ConnectedSpace B]
attribute [local instance] pathCoverTopology

omit [IsManifold 𝓘(ℂ,ℂ) 1 B] [T2Space B] [ConnectedSpace B] in
/-- An open set of a second countable Riemann surface has countably many path components. -/
private theorem components_countable (W : Set B) (hW : IsOpen W) :
    (Set.range (fun x : ↥W => pathComponentIn W x.val)).Countable := by
  have : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine Set.disjoint_left.2 fun z hzx hzy => hne ?_
    exact (pathComponentIn_congr hzx).symm.trans (pathComponentIn_congr hzy)
  · rintro _ ⟨x, rfl⟩
    exact hW.pathComponentIn x
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_pathComponentIn_self x.2⟩

omit [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B] [T2Space B] [SecondCountableTopology B]
  [ConnectedSpace B] in
private theorem range_cast_trans_symm {x y z x' : B} (p : Path x y) (hx : x' = x) (q : Path z y) :
    Set.range ((p.cast hx rfl).trans q.symm) = Set.range p ∪ Set.range q := by
  rw [Path.trans_range, Path.symm_range]
  rfl

theorem surface_fundamentalGroup_countable (b : B) : Countable (FundamentalGroup B b) := by
  classical
  have : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  have : PathConnectedSpace B := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose V hxV _ hV using fun x : B => exists_simply_connected x Set.univ isOpen_univ trivial
  obtain ⟨T, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x => (V x : Set B)) fun x => (V x).isOpen
  have hcov : ∀ y : B, ∃ i ∈ T, y ∈ V i := by
    intro y
    have : y ∈ ⋃ i ∈ T, (V i : Set B) := by
      rw [hTU]
      exact Set.mem_iUnion.2 ⟨y, hxV y⟩
    simpa using this
  let comps : B → B → Set (Set B) := fun i j =>
    Set.range (fun x : ↥((V i : Set B) ∩ V j) => pathComponentIn ((V i : Set B) ∩ V j) x.val)
  let pick : Set B → B := fun C => if h : C.Nonempty then h.some else b
  let P : Set B := insert b (⋃ i ∈ T, ⋃ j ∈ T, pick '' comps i j)
  have hPc : P.Countable := (hTc.biUnion fun i _ => hTc.biUnion fun j _ =>
    (components_countable _ ((V i).isOpen.inter (V j).isOpen)).image _).insert b
  have : Countable ↥T := hTc.to_subtype
  have : Countable ↥P := hPc.to_subtype
  let κ : B → (x y : B) → Path.Homotopic.Quotient x y := fun i x y =>
    if h : x ∈ V i ∧ y ∈ V i then Path.Homotopic.Quotient.mk (innerPath (hV i) h.1 h.2)
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  have hκ : ∀ {i x y : B} (hx : x ∈ V i) (hy : y ∈ V i) (q : Path x y),
      Set.range q ⊆ V i → κ i x y = Path.Homotopic.Quotient.mk q := by
    intro i x y hx hy q hq
    simp only [κ, dif_pos (And.intro hx hy)]
    exact class_eq_of_range (hV i) _ _ (innerPath_range _ _ _) hq
  let step : PathCover b → B × B → PathCover b := fun z iy => ⟨iy.2, z.2.trans (κ iy.1 z.1 iy.2)⟩
  let eval : List (↥T × ↥P) → PathCover b := fun l =>
    (l.map fun a => ((a.1 : B), (a.2 : B))).foldl step (pathCoverBase b)
  have heval : ∀ l a, eval (l ++ [a]) = step (eval l) ((a.1 : B), (a.2 : B)) := by
    intro l a
    simp [eval, List.foldl_append]
  have hmain : ∀ γ : Path b b, (⟨b, Path.Homotopic.Quotient.mk γ⟩ : PathCover b) ∈
      Set.range eval := by
    intro γ
    obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i : ↥T => γ ⁻¹' V i)
        (fun i => (V i).isOpen.preimage γ.continuous) (by
          intro u _
          obtain ⟨i, hi, hu⟩ := hcov (γ u)
          exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hu⟩)
    choose idx hidx using hsub
    let F : ℕ → Set B := fun k => (V (idx (k - 1)) : Set B) ∩ V (idx k)
    have hmemk : ∀ k, γ (t k) ∈ F k := by
      intro k
      refine ⟨hidx (k - 1) ?_, hidx k ⟨le_rfl, hmono (Nat.le_succ k)⟩⟩
      rcases k with _ | k
      · exact ⟨le_rfl, hmono (Nat.zero_le 1)⟩
      · exact ⟨hmono (Nat.le_succ k), le_rfl⟩
    let C : ℕ → Set B := fun k => pathComponentIn (F k) (γ (t k))
    let c : ℕ → B := fun k => pick (C k)
    have hcC : ∀ k, c k ∈ C k := fun k => by
      have hne : (C k).Nonempty := ⟨_, mem_pathComponentIn_self (hmemk k)⟩
      simp only [c, pick, dif_pos hne]
      exact hne.some_mem
    have hcP : ∀ k, c k ∈ P := fun k => Set.mem_insert_of_mem _ (Set.mem_iUnion₂.2
      ⟨idx (k - 1), (idx (k - 1)).2, Set.mem_iUnion₂.2 ⟨idx k, (idx k).2,
        ⟨C k, ⟨⟨γ (t k), hmemk k⟩, rfl⟩, rfl⟩⟩⟩)
    let δ : ∀ k, Path (c k) (γ (t k)) := fun k => (hcC k).symm.somePath
    have hδ : ∀ k, Set.range (δ k) ⊆ F k := fun k => by
      rintro _ ⟨u, rfl⟩
      exact (hcC k).symm.somePath_mem u
    let Fp : ∀ k, Path b (c k) := fun k =>
      ((γ.subpath 0 (t k)).cast γ.source.symm rfl).trans (δ k).symm
    have hclaim : ∀ k, ∃ l, eval l = ⟨c k, Path.Homotopic.Quotient.mk (Fp k)⟩ := by
      intro k
      induction k with
      | zero =>
        refine ⟨[(idx 0, ⟨c 0, hcP 0⟩)], ?_⟩
        change step (pathCoverBase b) ((idx 0 : B), c 0) = _
        have hb : b ∈ V (idx 0) := by
          have := (hmemk 0).2
          rwa [ht0, γ.source] at this
        have hrange : Set.range (Fp 0) ⊆ V (idx 0) := by
          rw [range_cast_trans_symm]
          refine Set.union_subset ?_ ((hδ 0).trans Set.inter_subset_right)
          rw [γ.range_subpath_of_le _ _ (by rw [ht0])]
          rintro _ ⟨u, hu, rfl⟩
          exact hidx 0 ⟨by rw [ht0]; exact hu.1, hu.2.trans (hmono (Nat.zero_le 1))⟩
        change (⟨c 0, (Path.Homotopic.Quotient.refl b).trans (κ (idx 0) b (c 0))⟩ : PathCover b) = _
        rw [Path.Homotopic.Quotient.refl_trans, hκ hb ((hδ 0 ⟨0, (δ 0).source⟩).2) (Fp 0) hrange]
      | succ k ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨l ++ [(idx k, ⟨c (k + 1), hcP (k + 1)⟩)], ?_⟩
        rw [heval, hl]
        let sk : Path (γ (t k)) (γ (t (k + 1))) := γ.subpath (t k) (t (k + 1))
        have hsk : Set.range sk ⊆ V (idx k) := by
          rw [γ.range_subpath_of_le _ _ (hmono (Nat.le_succ k))]
          rintro _ ⟨u, hu, rfl⟩
          exact hidx k hu
        have hF1 : F (k + 1) ⊆ V (idx k) := Set.inter_subset_left
        have hstep : κ (idx k) (c k) (c (k + 1)) =
            Path.Homotopic.Quotient.mk ((δ k).trans (sk.trans (δ (k + 1)).symm)) := by
          refine hκ ((hδ k ⟨0, (δ k).source⟩).2) (hF1 (hδ (k + 1) ⟨0, (δ (k + 1)).source⟩)) _ ?_
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact Set.union_subset ((hδ k).trans Set.inter_subset_right)
            (Set.union_subset hsk ((hδ (k + 1)).trans hF1))
        have hconcat : (Path.Homotopic.Quotient.mk (γ.subpath 0 (t (k + 1)))) =
            (Path.Homotopic.Quotient.mk (γ.subpath 0 (t k))).trans (Path.Homotopic.Quotient.mk sk) := by
          rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
          exact ⟨(Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm⟩
        change (⟨c (k + 1), (Path.Homotopic.Quotient.mk (Fp k)).trans
          (κ (idx k) (c k) (c (k + 1)))⟩ : PathCover b) = ⟨c (k + 1), Path.Homotopic.Quotient.mk (Fp (k + 1))⟩
        congr 1
        simp only [hstep, Fp, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.mk_cast, hconcat,
          SimplyConnectedCover.quotient_cast_trans _ _ γ.source.symm rfl rfl,
          Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    obtain ⟨l, hl⟩ := hclaim n
    have hbn : b = γ (t n) := by rw [hn n le_rfl, γ.target]
    have hbV : b ∈ V (idx n) := hbn ▸ (hmemk n).2
    refine ⟨l ++ [(idx n, ⟨b, Set.mem_insert b _⟩)], ?_⟩
    rw [heval, hl]
    change (⟨b, (Path.Homotopic.Quotient.mk (Fp n)).trans (κ (idx n) (c n) b)⟩ : PathCover b) = _
    have hlast : κ (idx n) (c n) b = Path.Homotopic.Quotient.mk ((δ n).cast rfl hbn) := by
      refine hκ ((hδ n ⟨0, (δ n).source⟩).2) hbV _ ?_
      rw [show Set.range ((δ n).cast rfl hbn) = Set.range (δ n) from rfl]
      exact (hδ n).trans Set.inter_subset_right
    rw [hlast]
    congr 1
    have hfin : ∀ (u : unitInterval) (hu : u = 1) (hb : b = γ u),
        (Path.Homotopic.Quotient.mk (γ.subpath 0 u)).cast γ.source.symm hb =
          Path.Homotopic.Quotient.mk γ := by
      intro u hu hb
      subst hu
      rw [Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    rw [← hfin (t n) (hn n le_rfl) hbn]
    simp only [Fp, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.trans_assoc]
    have e1 : (Path.Homotopic.Quotient.mk (δ n)).symm.trans
        ((Path.Homotopic.Quotient.mk (δ n)).cast rfl hbn) =
          (Path.Homotopic.Quotient.refl _).cast rfl hbn := by
      rw [← Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.mk (δ n)),
        SimplyConnectedCover.quotient_cast_trans _ _ rfl rfl hbn,
        Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [e1]
    have e2 := SimplyConnectedCover.quotient_cast_trans
      ((Path.Homotopic.Quotient.mk (γ.subpath 0 (t n))).cast γ.source.symm rfl)
      (Path.Homotopic.Quotient.refl _) rfl rfl hbn
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.cast_rfl_rfl] at e2
    rw [← e2, Path.Homotopic.Quotient.cast_cast]
  have hR : (Set.range eval).Countable := Set.countable_range eval
  have : Countable ↥(Set.range eval) := hR.to_subtype
  have hmem : ∀ α : FundamentalGroup B b, (⟨b, α⟩ : PathCover b) ∈ Set.range eval := by
    intro α
    induction α using Path.Homotopic.Quotient.ind with | mk γ => exact hmain γ
  refine Function.Injective.countable
    (f := fun α : FundamentalGroup B b => (⟨⟨b, α⟩, hmem α⟩ : ↥(Set.range eval))) ?_
  intro α β h
  have := congrArg Subtype.val h
  exact eq_of_heq (Sigma.mk.inj this).2

theorem path_cover_countability (b : B) :
    SecondCountableTopology (PathCover b) ∧ PathConnectedSpace (PathCover b) := by
  classical
  have : PathConnectedSpace B := by
    have : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcovB := isCoveringMap_pathCoverProjection b (pathCoverProjection_surjective b)
  refine ⟨?_, pathConnectedSpace_pathCover hcovB⟩
  have : Countable (Path.Homotopic.Quotient b b) := surface_fundamentalGroup_countable b
  have hQ : ∀ x : B, Countable (Path.Homotopic.Quotient b x) := fun x =>
    Function.Injective.countable (f := fun α : Path.Homotopic.Quotient b x =>
      α.trans (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x b)))
      fun α β h => quotient_trans_right_cancel _ h
  obtain ⟨𝔅, h𝔅c, -, h𝔅⟩ := TopologicalSpace.exists_countable_basis B
  choose W hxW hWU hW using fun (U : ↥𝔅) (x : ↥(U : Set B)) =>
    exists_simply_connected x.1 U.1 (h𝔅.isOpen U.2) x.2
  have hT : ∀ U : ↥𝔅, ∃ T : Set ↥(U : Set B), T.Countable ∧
      ⋃ i ∈ T, (W U i : Set B) = ⋃ i, (W U i : Set B) := fun U =>
    TopologicalSpace.isOpen_iUnion_countable (fun i => (W U i : Set B)) fun i => (W U i).isOpen
  choose T hTc hTU using hT
  have : Countable ↥𝔅 := h𝔅c.to_subtype
  have : ∀ U, Countable ↥(T U) := fun U => (hTc U).to_subtype
  let J := Σ U : ↥𝔅, ↥(T U)
  let 𝔑 : Set (Set (PathCover b)) := ⋃ j : J,
    Set.range (fun α : Path.Homotopic.Quotient b j.2.1.1 =>
      pathCoverNeighborhood b ⟨j.2.1.1, α⟩ (W j.1 j.2.1))
  have h𝔑c : 𝔑.Countable := Set.countable_iUnion fun j => Set.countable_range _
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s := 𝔑) ?_ ?_).secondCountableTopology
    h𝔑c
  · intro O hO
    obtain ⟨j, α, rfl⟩ := Set.mem_iUnion.1 hO
    exact neighborhood_isOpen _ (hxW j.1 j.2.1) (hW j.1 j.2.1)
  · intro z O hzO hO
    obtain ⟨W₀, hzW₀, -, hsub⟩ := exists_neighborhood_subset (hO.mem_nhds hzO)
    obtain ⟨U, hU, hzU, hUW₀⟩ := h𝔅.exists_subset_of_mem_open hzW₀ W₀.isOpen
    have hzT : z.1 ∈ ⋃ i ∈ T ⟨U, hU⟩, (W ⟨U, hU⟩ i : Set B) := by
      rw [hTU]
      exact Set.mem_iUnion.2 ⟨⟨z.1, hzU⟩, hxW _ _⟩
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 hzT
    let j : J := ⟨⟨U, hU⟩, ⟨i, hi⟩⟩
    have hWW₀ : W j.1 j.2.1 ≤ W₀ := fun y hy => hUW₀ (hWU j.1 j.2.1 hy)
    have hV := hW j.1 j.2.1
    have hxj : (i : B) ∈ W j.1 j.2.1 := hxW j.1 j.2.1
    let z' : PathCover b := ⟨i, z.2.trans (Path.Homotopic.Quotient.mk (innerPath hV hzi hxj))⟩
    have hz'z : z' ∈ pathCoverNeighborhood b z (W j.1 j.2.1) :=
      ⟨innerPath hV hzi hxj, innerPath_range hV hzi hxj, rfl⟩
    refine ⟨pathCoverNeighborhood b z' (W j.1 j.2.1),
      Set.mem_iUnion.2 ⟨j, _, rfl⟩, ?_, fun w hw => hsub ?_⟩
    · refine ⟨innerPath hV hxj hzi, innerPath_range hV hxj hzi, ?_⟩
      change z.2 = (z.2.trans _).trans _
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
        class_eq_of_range hV _ (Path.refl _) _ (Set.range_subset_iff.2 fun _ => hzi),
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      rw [Path.trans_range]
      exact Set.union_subset (innerPath_range hV hzi hxj) (innerPath_range hV hxj hzi)
    · exact neighborhood_mono (self_mem_neighborhood z hzW₀) hWW₀
        (neighborhood_mono hz'z le_rfl hw)

theorem overlap_components_countable (U V : TopologicalSpace.Opens B) :
    (Set.range (fun x : ↥((U : Set B) ∩ V) =>
      pathComponentIn ((U : Set B) ∩ V) x.val)).Countable :=
  components_countable _ (U.isOpen.inter V.isOpen)

end N38

section N39
variable {B : Type s} [TopologicalSpace B] {S : Type t} [TopologicalSpace S]
variable {G : Type u} [Group G] [MulAction G S]
abbrev TraversalGroup (b : B) := (FundamentalGroup B b)ᵐᵒᵖ
def endpointHom (p : S → B) (hp : IsQuotientCoveringMap p G) (b : B) (s : S) (hs : p s = b) :
    TraversalGroup b →* G where
  toFun a := (hp.fundamentalGroupToMulOpposite ⟨s,hs⟩ a.unop).unop
  map_one' := by
    change (hp.fundamentalGroupToMulOpposite ⟨s,hs⟩ 1).unop = 1
    rw [map_one]
    rfl
  map_mul' a c := by
    change (hp.fundamentalGroupToMulOpposite ⟨s,hs⟩ (c.unop * a.unop)).unop = _
    rw [map_mul, MulOpposite.unop_mul]
theorem endpointHom_apply (p : S → B) (hp : IsQuotientCoveringMap p G) (b : B) (s : S)
    (hs : p s = b) (a : TraversalGroup b) :
    endpointHom p hp b s hs a = (hp.fundamentalGroupToMulOpposite ⟨s,hs⟩ a.unop).unop := rfl
def prepend (b : B) (a : TraversalGroup b) (x : PathCover b) : PathCover b :=
  ⟨x.1, a.unop.trans x.2⟩
theorem traversal_mul (b : B) (a c : TraversalGroup b) :
    (a*c).unop = a.unop.trans c.unop := rfl

/-- Monodromy of a loop moves the base lift by its endpoint. -/
private theorem monodromy_loop (p : S → B) (hp : IsQuotientCoveringMap p G) (b : B) (s : S)
    (hs : p s = b) (a : TraversalGroup b) :
    hp.isCoveringMap.monodromy a.unop ⟨s, hs⟩ =
      hp.toPermFiber b (endpointHom p hp b s hs a) ⟨s, hs⟩ := by
  refine Subtype.ext ?_
  rw [hp.toPermFiber_apply_apply_coe]
  exact (hp.unop_fundamentalGroupToMulOpposite_smul (e := ⟨s, hs⟩) (γ := a.unop)).symm

theorem intermediate_equivariance (p : S → B) (hp : IsQuotientCoveringMap p G)
    (b : B) (s : S) (hs : p s = b) (a : TraversalGroup b) (x : PathCover b) :
    intermediateMap p hp.isCoveringMap b s hs (prepend b a x) =
      endpointHom p hp b s hs a • intermediateMap p hp.isCoveringMap b s hs x := by
  change (hp.isCoveringMap.monodromy (a.unop.trans x.2) ⟨s, hs⟩).1 = _
  rw [IsCoveringMap.monodromy_trans_apply, monodromy_loop p hp b s hs a, hp.monodromy_toPermFiber,
    hp.toPermFiber_apply_apply_coe]
  rfl

private theorem endpointHom_eq_one_iff (p : S → B) (hp : IsQuotientCoveringMap p G)
    (b : B) (s : S) (hs : p s = b) (a : TraversalGroup b) :
    endpointHom p hp b s hs a = 1 ↔ hp.isCoveringMap.monodromy a.unop ⟨s, hs⟩ = ⟨s, hs⟩ := by
  rw [endpointHom_apply, ← hp.fundamentalGroupToMulOpposite_eq_one_iff, ← MulOpposite.unop_one,
    MulOpposite.unop_inj]

theorem endpoint_exact [PathConnectedSpace S] (p : S → B) (hp : IsQuotientCoveringMap p G)
    (b : B) (s : S) (hs : p s = b) :
    Function.Surjective (endpointHom p hp b s hs) ∧
    Function.Injective (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ hs) ∧
    (∀ a : TraversalGroup b, a ∈ (endpointHom p hp b s hs).ker ↔
      a.unop ∈ (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ hs).range) := by
  refine ⟨fun g => ?_, fun γ γ' hγ => ?_, fun a => ?_⟩
  · obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective ⟨s, hs⟩ (MulOpposite.op g)
    exact ⟨MulOpposite.op γ, by rw [endpointHom_apply, MulOpposite.unop_op, hγ,
      MulOpposite.unop_op]⟩
  · apply hp.isCoveringMap.injective_path_homotopic_map s s
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at hγ
    have hγ' := congrArg (fun q : Path.Homotopic.Quotient b b => q.cast hs hs) hγ
    simpa using hγ'
  · rw [MonoidHom.mem_ker, endpointHom_apply, ← MulOpposite.unop_one, MulOpposite.unop_inj,
      ← MonoidHom.mem_ker, hp.ker_fundamentalGroupToMulOpposite,
      hp.ker_monodromyPerm ⟨s, hs⟩]

def intermediateRel (p : S → B) (hp : IsQuotientCoveringMap p G)
    (b : B) (s : S) (hs : p s = b) : Setoid (PathCover b) where
  r x y := ∃ a : TraversalGroup b, endpointHom p hp b s hs a = 1 ∧ prepend b a x = y
  iseqv := by
    refine ⟨fun x => ⟨1, map_one _, ?_⟩, ?_, ?_⟩
    · change (⟨x.1, (Path.Homotopic.Quotient.refl b).trans x.2⟩ : PathCover b) = x
      rw [Path.Homotopic.Quotient.refl_trans]
    · rintro x _ ⟨a, ha, rfl⟩
      refine ⟨a⁻¹, by rw [map_inv, ha, inv_one], ?_⟩
      change (⟨x.1, (Path.Homotopic.Quotient.symm a.unop).trans (a.unop.trans x.2)⟩ :
        PathCover b) = x
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    · rintro x _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
      refine ⟨c * a, by rw [map_mul, ha, hc, mul_one], ?_⟩
      change (⟨x.1, (c.unop.trans a.unop).trans x.2⟩ : PathCover b) =
        ⟨x.1, c.unop.trans (a.unop.trans x.2)⟩
      rw [Path.Homotopic.Quotient.trans_assoc]
attribute [local instance] pathCoverTopology

private theorem intermediateRel_iff [ChartedSpace ℂ B] (p : S → B)
    (hp : IsQuotientCoveringMap p G) (b : B) (s : S) (hs : p s = b) (x y : PathCover b) :
    intermediateRel p hp b s hs x y ↔
      intermediateMap p hp.isCoveringMap b s hs x = intermediateMap p hp.isCoveringMap b s hs y := by
  rw [intermediateMap_fibre]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a⁻¹, ?_⟩, ?_⟩
    · change hp.isCoveringMap.monodromy a⁻¹.unop ⟨s, hs⟩ = ⟨s, hs⟩
      rw [← endpointHom_eq_one_iff p hp b s hs a⁻¹, map_inv, ha, inv_one]
    · change (⟨x.1, (Path.Homotopic.Quotient.symm a.unop).trans (a.unop.trans x.2)⟩ :
        PathCover b) = x
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
  · rintro ⟨⟨a, ha⟩, hax⟩
    refine ⟨a⁻¹, ?_, ?_⟩
    · rw [map_inv, (endpointHom_eq_one_iff p hp b s hs a).2 ha, inv_one]
    · rw [← hax]
      change (⟨y.1, (Path.Homotopic.Quotient.symm a.unop).trans (a.unop.trans y.2)⟩ :
        PathCover b) = y
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]

private theorem isQuotientMap_intermediateMap [ChartedSpace ℂ B] [PathConnectedSpace S]
    (p : S → B) (hp : IsCoveringMap p) (b : B) (s : S) (hs : p s = b) :
    IsQuotientMap (intermediateMap p hp b s hs) :=
  (isOpenMap_intermediateMap p hp b s hs).isQuotientMap (continuous_intermediateMap p hp b s hs)
    (intermediateMap_surjective p hp b s hs)

def intermediateQuotientEquiv [PathConnectedSpace S] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ,ℂ) 1 B] (p : S → B) (hp : IsQuotientCoveringMap p G)
    (b : B) (s : S) (hs : p s = b) :
    Quotient (intermediateRel p hp b s hs) ≃ₜ S where
  toFun := Quotient.lift (intermediateMap p hp.isCoveringMap b s hs) fun x y h =>
    (intermediateRel_iff p hp b s hs x y).1 h
  invFun y := Quotient.mk _ (Function.surjInv (intermediateMap_surjective p hp.isCoveringMap b s hs) y)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine Quotient.sound ((intermediateRel_iff p hp b s hs _ _).2 ?_)
      exact Function.surjInv_eq _ _
  right_inv y := by
    change Quotient.lift (intermediateMap p hp.isCoveringMap b s hs)
      (fun x y h => (intermediateRel_iff p hp b s hs x y).1 h)
      (Quotient.mk (intermediateRel p hp b s hs) _) = y
    rw [Quotient.lift_mk]
    exact Function.surjInv_eq (intermediateMap_surjective p hp.isCoveringMap b s hs) y
  continuous_toFun := continuous_quot_lift _ (continuous_intermediateMap p hp.isCoveringMap b s hs)
  continuous_invFun := by
    rw [(isQuotientMap_intermediateMap p hp.isCoveringMap b s hs).continuous_iff]
    have : (fun y => (Quotient.mk (intermediateRel p hp b s hs)
        (Function.surjInv (intermediateMap_surjective p hp.isCoveringMap b s hs) y))) ∘
          intermediateMap p hp.isCoveringMap b s hs = Quotient.mk _ := by
      funext x
      refine Quotient.sound ((intermediateRel_iff p hp b s hs _ _).2 ?_)
      exact Function.surjInv_eq _ _
    rw [this]
    exact continuous_quot_mk
theorem intermediateQuotientEquiv_mk [PathConnectedSpace S] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ,ℂ) 1 B] (p : S → B) (hp : IsQuotientCoveringMap p G)
    (b : B) (s : S) (hs : p s = b) (x : PathCover b) :
    intermediateQuotientEquiv p hp b s hs (Quotient.mk _ x) =
      intermediateMap p hp.isCoveringMap b s hs x := by
  change Quotient.lift (intermediateMap p hp.isCoveringMap b s hs)
    (fun x y h => (intermediateRel_iff p hp b s hs x y).1 h)
    (Quotient.mk (intermediateRel p hp b s hs) x) = _
  exact Quotient.lift_mk _ _ x
def intermediateQuotientAtlas [PathConnectedSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B]
    (p : S → B) (hp : IsQuotientCoveringMap p G) (b : B) (s : S) (hs : p s = b) :
    ComplexGeometry.Atlas ℂ (Quotient (intermediateRel p hp b s hs)) :=
  Classical.choose (ComplexGeometry.liftGerm_localHomeomorph_atlas ⟨inferInstance, inferInstance⟩
    (intermediateQuotientEquiv p hp b s hs)
    (intermediateQuotientEquiv p hp b s hs).isLocalHomeomorph)

private theorem intermediateQuotientAtlas_hol [PathConnectedSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B]
    (p : S → B) (hp : IsQuotientCoveringMap p G) (b : B) (s : S) (hs : p s = b) :
    ComplexGeometry.Hol (intermediateQuotientAtlas p hp b s hs).charts
      (inferInstance : ChartedSpace ℂ S) (intermediateQuotientEquiv p hp b s hs) :=
  Classical.choose_spec (ComplexGeometry.liftGerm_localHomeomorph_atlas
    ⟨inferInstance, inferInstance⟩ (intermediateQuotientEquiv p hp b s hs)
    (intermediateQuotientEquiv p hp b s hs).isLocalHomeomorph)

theorem intermediate_quotient_biholomorphic [PathConnectedSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B]
    (p : S → B) (hp : IsQuotientCoveringMap p G) (b : B) (s : S) (hs : p s = b) :
    ComplexGeometry.Bihol (intermediateQuotientAtlas p hp b s hs).charts
      (inferInstance : ChartedSpace ℂ S) (intermediateQuotientEquiv p hp b s hs) := by
  let e := intermediateQuotientEquiv p hp b s hs
  have he := intermediateQuotientAtlas_hol p hp b s hs
  refine ⟨he, ?_⟩
  have hon : ComplexGeometry.HolOn (intermediateQuotientAtlas p hp b s hs).charts
      (inferInstance : ChartedSpace ℂ S) e.toOpenPartialHomeomorph
      e.toOpenPartialHomeomorph.source := by
    let _ := (intermediateQuotientAtlas p hp b s hs).charts
    exact he.contMDiffOn
  have hinv := ComplexGeometry.liftGerm_curve_inverse (intermediateQuotientAtlas p hp b s hs)
    ⟨inferInstance, inferInstance⟩ e.toOpenPartialHomeomorph hon
  let _ := (intermediateQuotientAtlas p hp b s hs).charts
  intro y
  exact (hinv y (by simp)).contMDiffAt (by simp)

theorem intermediate_quotient_projection_holomorphic [PathConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ,ℂ) 1 B]
    (p : S → B) (hp : IsQuotientCoveringMap p G)
    (hh : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 p) (b : B) (s : S) (hs : p s = b) :
    ComplexGeometry.Hol (pathCoverAtlas b).charts
      (intermediateQuotientAtlas p hp b s hs).charts
      (Quotient.mk (intermediateRel p hp b s hs)) := by
  have : ConnectedSpace B := hp.surjective.connectedSpace hp.continuous
  have hph : ∀ x : S, ∃ e : OpenPartialHomeomorph S B, x ∈ e.source ∧
      (∀ y ∈ e.source, e y = p y) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e e.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e.symm e.target := fun x =>
    holomorphic_cover_localInverse ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩
      p hp.isCoveringMap hh x
  have hf := (intermediate_cover p hp.isCoveringMap hph b s hs).2.2.2.2.1
  let e := intermediateQuotientEquiv p hp b s hs
  have hsymm := (intermediate_quotient_biholomorphic p hp b s hs).2
  have hcomp : Quotient.mk (intermediateRel p hp b s hs) =
      e.symm ∘ intermediateMap p hp.isCoveringMap b s hs := by
    funext x
    exact (e.symm_apply_eq.2 (intermediateQuotientEquiv_mk p hp b s hs x).symm).symm
  rw [hcomp]
  let _ := (pathCoverAtlas b).charts
  let _ := (intermediateQuotientAtlas p hp b s hs).charts
  exact hsymm.comp hf
end N39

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

section N43

/-- The essential graph `t ↦ exp (t⁻ᵃ)` on the punctured plane, as a point of the Riemann sphere. -/
def essentialGraph (a : ℕ) (z : ℂ) : OnePoint ℂ := (Complex.exp (z⁻¹ ^ a) : ℂ)

/-- The essential graph is invariant under the rotations of order `a`. -/
theorem essential_graph_invariant (a : ℕ) (ha : 0 < a) (xi z : ℂ) (hxi : xi^a = 1) :
    essentialGraph a (xi*z) = essentialGraph a z := by
  unfold essentialGraph
  rw [mul_inv, mul_pow, inv_pow, hxi, inv_one, one_mul]

private theorem tendsto_coe_infty_of_norm {α : Type*} {l : Filter α} {f : α → ℂ}
    (hf : Filter.Tendsto (fun x => ‖f x‖) l Filter.atTop) :
    Filter.Tendsto (fun x => (f x : OnePoint ℂ)) l (𝓝 OnePoint.infty) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.1 hf

/-- The essential graph has distinct limits along two rays into the origin, so it admits no
continuous extension to the origin. -/
theorem essential_graph_no_extension (a : ℕ) (ha : 0 < a) :
    ¬ ∃ F : ℂ → OnePoint ℂ, ContinuousAt F 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, F z = essentialGraph a z := by
  rintro ⟨F, hF, hFe⟩
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  -- the two rays: `z t = t^(-1/a)` and `w t = ζ z t` with `ζᵃ = -1`
  let ρ : ℝ → ℝ := fun t => (t ^ ((a : ℝ)⁻¹))⁻¹
  have hρ0 : Filter.Tendsto ρ Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (inv_pos.2 (by exact_mod_cast ha)))
  have hρpos : ∀ᶠ t in Filter.atTop, 0 < ρ t := by
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    exact inv_pos.2 (Real.rpow_pos_of_pos ht _)
  have hρpow : ∀ᶠ t in Filter.atTop, (((ρ t : ℝ) : ℂ)⁻¹) ^ a = (t : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    simp only [ρ, Complex.ofReal_inv, inv_inv]
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht.le ha.ne']
  have ha'' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set ζ : ℂ := Complex.exp (Real.pi / a * Complex.I)
  have hζ : ζ ^ a = -1 := by
    rw [← Complex.exp_nat_mul, show (a : ℂ) * (Real.pi / a * Complex.I) = Real.pi * Complex.I by
      field_simp, Complex.exp_pi_mul_I]
  have hζn : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp (((Real.pi / a : ℝ) : ℂ) * Complex.I) by simp only [ζ]; push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I]
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  -- both rays tend to `0` inside the punctured unit disc
  have hz : Filter.Tendsto (fun t => ((ρ t : ℝ) : ℂ)) Filter.atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hρ0
    rw [Complex.ofReal_zero] at this
    exact this
  have hw : Filter.Tendsto (fun t => ζ * ((ρ t : ℝ) : ℂ)) Filter.atTop (𝓝 0) := by
    simpa using hz.const_mul ζ
  have hin : ∀ c : ℂ, ‖c‖ = 1 → ∀ᶠ t in Filter.atTop,
      c * ((ρ t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    intro c hc
    have h1 : ∀ᶠ t in Filter.atTop, ρ t < 1 := hρ0.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, hρpos] with t ht1 ht0
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, hc, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht0]
      exact ht1
    · rw [Set.mem_singleton_iff, mul_eq_zero, not_or]
      exact ⟨fun h0 => by simp [h0] at hc, by exact_mod_cast ht0.ne'⟩
  -- along the first ray the graph tends to `∞`, along the second to `0`
  have hlim1 : Filter.Tendsto (fun t => F ((ρ t : ℝ) : ℂ)) Filter.atTop (𝓝 OnePoint.infty) := by
    have : Filter.Tendsto (fun t : ℝ => ((Complex.exp (t : ℂ) : ℂ) : OnePoint ℂ)) Filter.atTop
        (𝓝 OnePoint.infty) :=
      tendsto_coe_infty_of_norm (by simpa [Complex.norm_exp_ofReal] using Real.tendsto_exp_atTop)
    refine this.congr' ?_
    filter_upwards [hin 1 (by simp), hρpow] with t ht hpow
    rw [one_mul] at ht
    rw [hFe _ ht, essentialGraph, hpow]
  have hlim2 : Filter.Tendsto (fun t => F (ζ * ((ρ t : ℝ) : ℂ))) Filter.atTop
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have : Filter.Tendsto (fun t : ℝ => ((Complex.exp (-(t : ℂ)) : ℂ) : OnePoint ℂ)) Filter.atTop
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      refine (OnePoint.continuous_coe.tendsto 0).comp ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Complex.norm_exp] using Real.tendsto_exp_neg_atTop_nhds_zero
    refine this.congr' ?_
    filter_upwards [hin ζ hζn, hρpow] with t ht hpow
    rw [hFe _ ht, essentialGraph, mul_inv, mul_pow, hpow, inv_pow, hζ, inv_neg, inv_one,
      neg_one_mul]
  have e1 := tendsto_nhds_unique (hF.tendsto.comp hz) hlim1
  have e2 := tendsto_nhds_unique (hF.tendsto.comp hw) hlim2
  rw [e1] at e2
  exact OnePoint.infty_ne_coe 0 e2

/-- Two continuous maps to a Hausdorff space that agree on a dense set are equal. -/
theorem continuous_extension_unique {S : Type s} {Y : Type u}
    [TopologicalSpace S] [TopologicalSpace Y] [T2Space Y]
    (O : Set S) (hO : Dense O) (f g : S → Y) (hf : Continuous f) (hg : Continuous g)
    (he : Set.EqOn f g O) : f = g :=
  Continuous.ext_on hO hf hg he

/-- A continuous map equivariant on a dense set is equivariant, and its values at fixed points are
fixed. -/
theorem extension_equivariant {G : Type v} [Group G] {S : Type s} {Y : Type u}
    [TopologicalSpace S] [TopologicalSpace Y] [T2Space Y]
    [MulAction G S] [MulAction G Y] [ContinuousConstSMul G S] [ContinuousConstSMul G Y]
    (O : Set S) (hO : Dense O) (f : S → Y) (hf : Continuous f)
    (he : ∀ (g : G) (x : S), x ∈ O → f (g • x) = g • f x) :
    (∀ (g : G) (x : S), f (g • x) = g • f x) ∧
    (∀ (g : G) (x : S), g • x = x → g • f x = f x) := by
  have h1 : ∀ (g : G) (x : S), f (g • x) = g • f x := fun g x =>
    congrFun (Continuous.ext_on hO (hf.comp (continuous_const_smul g))
      ((continuous_const_smul g).comp hf) fun y hy => he g y hy) x
  exact ⟨h1, fun g x hx => by rw [← h1, hx]⟩

/-- The quotient topology of the projective line `ℙ(ℂ²)`. -/
def lineTopology : TopologicalSpace (Projectivization ℂ (ℂ × ℂ)) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : ℂ × ℂ // v ≠ 0} → Projectivization ℂ (ℂ × ℂ)) inferInstance

attribute [local instance] lineTopology

/-- `z ↦ [1 : -z]`, `∞ ↦ [0 : 1]`. -/
private def graphLine (x : OnePoint ℂ) : Projectivization ℂ (ℂ × ℂ) :=
  Option.elim x (Projectivization.mk ℂ ((0 : ℂ), (1 : ℂ)) (by simp))
    (fun z => Projectivization.mk ℂ ((1 : ℂ), -z) (by simp))

private theorem graphLine_infty :
    graphLine OnePoint.infty = Projectivization.mk ℂ ((0 : ℂ), (1 : ℂ)) (by simp) := rfl

private theorem graphLine_coe (z : ℂ) :
    graphLine (z : OnePoint ℂ) = Projectivization.mk ℂ ((1 : ℂ), -z) (by simp) := rfl

/-- `[u : w] ↦ -w/u`, and `∞` when `u = 0`. -/
private def lineGraph : Projectivization ℂ (ℂ × ℂ) → OnePoint ℂ :=
  Projectivization.lift
    (fun v => if v.1.1 = 0 then OnePoint.infty else ((-v.1.2 / v.1.1 : ℂ) : OnePoint ℂ)) (by
      rintro ⟨⟨u, w⟩, ha⟩ ⟨⟨u', w'⟩, hb⟩ t h
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ht : t ≠ 0 := by
        rintro rfl
        simp at ha
      by_cases hu : u' = 0
      · simp [hu]
      · simp only [mul_eq_zero, ht, hu, or_self, if_false]
        congr 1
        field_simp)

private theorem lineGraph_graphLine (x : OnePoint ℂ) : lineGraph (graphLine x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [graphLine_infty, lineGraph]
  | coe z => simp [graphLine_coe, lineGraph]

private theorem graphLine_lineGraph (p : Projectivization ℂ (ℂ × ℂ)) : graphLine (lineGraph p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨u, w⟩ := v
    by_cases hu : u = 0
    · subst hu
      have hw : w ≠ 0 := fun hw => hv (by simp [hw])
      simp only [lineGraph, Projectivization.lift_mk, if_true]
      rw [graphLine_infty, Projectivization.mk_eq_mk_iff']
      exact ⟨w⁻¹, by simp [hw]⟩
    · simp only [lineGraph, Projectivization.lift_mk, hu, if_false]
      change Projectivization.mk ℂ ((1 : ℂ), -(-w / u)) _ = _
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨u⁻¹, ?_⟩
      simp only [Prod.smul_mk, smul_eq_mul]
      rw [inv_mul_cancel₀ hu, div_eq_inv_mul]
      simp

private theorem continuous_mk' :
    Continuous (Projectivization.mk' ℂ : {v : ℂ × ℂ // v ≠ 0} → Projectivization ℂ (ℂ × ℂ)) :=
  continuous_coinduced_rng

private theorem continuous_graphLine : Continuous graphLine := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty]
    intro V hV
    obtain ⟨V', hV'V, hV'o, hV'⟩ := mem_nhds_iff.1 hV
    have hpre : IsOpen ((Projectivization.mk' ℂ) ⁻¹' V' : Set {v : ℂ × ℂ // v ≠ 0}) := hV'o
    have h01 : (⟨((0 : ℂ), (1 : ℂ)), by simp⟩ : {v : ℂ × ℂ // v ≠ 0}) ∈
        (Projectivization.mk' ℂ) ⁻¹' V' := hV'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre _ h01
    refine ⟨Metric.closedBall 0 ε⁻¹, Metric.isClosed_closedBall,
      isCompact_closedBall _ _, fun z hz => hV'V ?_⟩
    have hz' : ε⁻¹ < ‖z‖ := by simpa using hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz'
      linarith [inv_pos.2 hε]
    have hmem : (⟨(-z⁻¹, (1 : ℂ)), by simp⟩ : {v : ℂ × ℂ // v ≠ 0}) ∈
        (Projectivization.mk' ℂ) ⁻¹' V' := by
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        dist_zero_right, norm_neg, norm_inv]
      rw [inv_lt_comm₀ (norm_pos_iff.2 hz0) hε]
      exact hz'
    have heq : Projectivization.mk' ℂ (⟨(-z⁻¹, (1 : ℂ)), by simp⟩ : {v : ℂ × ℂ // v ≠ 0}) =
        graphLine z := by
      rw [Projectivization.mk'_eq_mk]
      change _ = Projectivization.mk ℂ ((1 : ℂ), -z) _
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨-z⁻¹, ?_⟩
      simp [hz0]
    rw [Function.comp_apply, ← heq]
    exact hmem
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    have : (graphLine ∘ ((↑) : ℂ → OnePoint ℂ)) = fun z : ℂ =>
        Projectivization.mk' ℂ (⟨((1 : ℂ), -z), by simp⟩ : {v : ℂ × ℂ // v ≠ 0}) := rfl
    rw [this]
    exact (continuous_mk'.comp (by fun_prop)).continuousAt

private theorem continuous_lineGraph : Continuous lineGraph := by
  refine continuous_coinduced_dom.2 ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨u₀, w₀⟩, hv₀⟩
  have hfun : lineGraph ∘ Projectivization.mk' ℂ = fun v : {v : ℂ × ℂ // v ≠ 0} =>
      if v.1.1 = 0 then OnePoint.infty else ((-v.1.2 / v.1.1 : ℂ) : OnePoint ℂ) := rfl
  rw [hfun]
  by_cases hu : u₀ = 0
  · subst hu
    have hw : w₀ ≠ 0 := fun hw => hv₀ (by simp [hw])
    simp only [ContinuousAt, if_true]
    rw [Filter.Tendsto, OnePoint.le_nhds_infty]
    intro K hKc hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hR' : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hnear : ∀ᶠ v : {v : ℂ × ℂ // v ≠ 0} in 𝓝 ⟨(0, w₀), hv₀⟩,
        ‖v.1.1‖ < ‖w₀‖ / (2 * max R 1) ∧ ‖w₀‖ / 2 < ‖v.1.2‖ := by
      have h1 : Continuous fun v : {v : ℂ × ℂ // v ≠ 0} => ‖v.1.1‖ := by fun_prop
      have h2 : Continuous fun v : {v : ℂ × ℂ // v ≠ 0} => ‖v.1.2‖ := by fun_prop
      refine (h1.continuousAt.eventually (gt_mem_nhds ?_)).and
        (h2.continuousAt.eventually (lt_mem_nhds ?_))
      · simp only [norm_zero]
        exact div_pos (norm_pos_iff.2 hw) (by positivity)
      · simp only
        linarith [norm_pos_iff.2 hw]
    refine Filter.mem_map.2 ?_
    filter_upwards [hnear] with v hv
    rw [Set.mem_preimage]
    by_cases hv0 : v.1.1 = 0
    · simp [hv0]
    · simp only [hv0, if_false]
      refine Or.inl ⟨_, fun hK' => ?_, rfl⟩
      have := hR hK'
      rw [Metric.mem_closedBall, dist_zero_right, norm_div, norm_neg] at this
      have hpos : 0 < ‖v.1.1‖ := norm_pos_iff.2 hv0
      rw [div_le_iff₀ hpos] at this
      have : ‖w₀‖ / 2 < R * (‖w₀‖ / (2 * max R 1)) := by
        calc ‖w₀‖ / 2 < ‖v.1.2‖ := hv.2
          _ ≤ R * ‖v.1.1‖ := this
          _ ≤ R * (‖w₀‖ / (2 * max R 1)) := by
            rcases le_or_gt R 0 with hR0 | hR0
            · nlinarith [norm_nonneg v.1.1, hv.1, norm_nonneg w₀]
            · exact mul_le_mul_of_nonneg_left hv.1.le hR0.le
      have hw' : 0 < ‖w₀‖ := norm_pos_iff.2 hw
      rw [mul_div_assoc', div_lt_div_iff₀ two_pos (by positivity)] at this
      nlinarith [le_max_left R 1, le_max_right R 1]
  · have hev : ∀ᶠ v : {v : ℂ × ℂ // v ≠ 0} in 𝓝 ⟨(u₀, w₀), hv₀⟩, v.1.1 ≠ 0 :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.eventually_ne hu
    refine ContinuousAt.congr (f := fun v : {v : ℂ × ℂ // v ≠ 0} =>
      ((-v.1.2 / v.1.1 : ℂ) : OnePoint ℂ)) ?_ ?_
    · exact OnePoint.continuous_coe.continuousAt.comp
        ((ContinuousAt.div (by fun_prop) (by fun_prop) hu))
    · filter_upwards [hev] with v hv
      simp [hv]

/-- The projective line is the Riemann sphere: `z ↦ [1 : -z]`, `∞ ↦ [0 : 1]`. -/
def graphLineCompactification : OnePoint ℂ ≃ₜ Projectivization ℂ (ℂ × ℂ) where
  toFun := graphLine
  invFun := lineGraph
  left_inv := lineGraph_graphLine
  right_inv := graphLine_lineGraph
  continuous_toFun := continuous_graphLine
  continuous_invFun := continuous_lineGraph

/-- The finite points of the projective line are the graph lines `ker [z, 1]`. -/
theorem graphLineCompactification_submodule (z : ℂ) :
    (graphLineCompactification (z : OnePoint ℂ)).submodule =
      kernelPlane (LinearMap.mul ℂ ℂ z) := by
  change (Projectivization.mk ℂ ((1 : ℂ), -z) _).submodule = _
  rw [Projectivization.submodule_mk]
  ext ⟨u, w⟩
  rw [Submodule.mem_span_singleton, kernelPlane, LinearMap.mem_ker, quotientMap_apply]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq, LinearMap.mul_apply']
  constructor
  · rintro ⟨c, rfl, rfl⟩
    ring
  · intro h
    exact ⟨u, rfl, by linear_combination -h⟩

/-- Through the identification with the Riemann sphere, the essential graph line has no
continuous extension to the origin. -/
theorem essential_graph_no_projective_extension (a : ℕ) (ha : 0 < a) :
    ¬ ∃ F : ℂ → Projectivization ℂ (ℂ × ℂ), ContinuousAt F 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        F z = graphLineCompactification (essentialGraph a z) := by
  rintro ⟨F, hF, hFe⟩
  refine essential_graph_no_extension a ha
    ⟨graphLineCompactification.symm ∘ F, graphLineCompactification.symm.continuous.continuousAt.comp hF,
      fun z hz => ?_⟩
  rw [Function.comp_apply, hFe z hz, Homeomorph.symm_apply_apply]

/-- On a common frame neighbourhood, a frame vector of `P` paired with a frame functional of the
annihilators of `Q` is continuous. -/
private theorem frame_pairing_continuousOn {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
    {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {n m : ℕ}
    (A : S → (Fin n → ℂ) →ₗ[ℂ] E) (B : S → (Fin m → ℂ) →ₗ[ℂ] Module.Dual ℂ E)
    (O : Set S) (hA : HolLinear (H := H) A O) (hB : HolLinear (H := H) B O)
    (a : Fin n → ℂ) (b : Fin m → ℂ) :
    ContinuousOn (fun t => B t b (A t a)) O := by
  let e := Module.finBasis ℂ E
  have hsum : (fun t => B t b (A t a)) =
      fun t => ∑ j, Module.Dual.eval ℂ E (e j) (B t b) * e.coord j (A t a) := by
    funext t
    conv_lhs => rw [← e.sum_repr (A t a), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [hsum]
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((hB b) (Module.Dual.eval ℂ E (e j))).continuousOn.mul ((hA a) (e.coord j)).continuousOn

private theorem holPlane_finrank {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
    {E : Type u} [AddCommGroup E] [Module ℂ E] {P : S → Submodule ℂ E} {n : ℕ}
    (hP : HolPlane (H := H) P n) (x : S) : Module.finrank ℂ (P x) = n := by
  obtain ⟨O, hx, A, -, hfr⟩ := hP x
  rw [← (hfr x hx).2, LinearMap.finrank_range_of_inj (hfr x hx).1, Module.finrank_fin_fun]

private theorem holPlane_le_of_eqOn {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
    [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S]
    {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (P Q : S → Submodule ℂ E) (n : ℕ) (hP : HolPlane (H := H) P n) (hQ : HolPlane (H := H) Q n)
    (O : Set S) (hO : Dense O) (he : Set.EqOn P Q O) (x : S) : P x ≤ Q x := by
  obtain ⟨O₁, hx₁, A, hA, hAfr⟩ := hP x
  obtain ⟨O₂, hx₂, B, hB, hBfr⟩ := holomorphic_annihilator Q n hQ x
  simp only at hBfr
  intro v hv
  rw [← double_annihilator (Q x), Submodule.mem_dualCoannihilator]
  intro ell hell
  rw [← (hAfr x hx₁).2] at hv
  obtain ⟨a, rfl⟩ := hv
  rw [← (hBfr x hx₂).2] at hell
  obtain ⟨b, rfl⟩ := hell
  let W : Set S := (O₁ : Set S) ∩ O₂
  have hW : IsOpen W := O₁.isOpen.inter O₂.isOpen
  have hc : ContinuousOn (fun t => B t b (A t a)) W :=
    frame_pairing_continuousOn A B W (fun u ell => (hA u ell).mono inter_subset_left)
      (fun u ell => (hB u ell).mono inter_subset_right) a b
  by_contra hne
  have hev : ∀ᶠ t in 𝓝 x, B t b (A t a) ≠ 0 :=
    ((hc.continuousAt (hW.mem_nhds ⟨hx₁, hx₂⟩)).eventually_ne hne)
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hev.and (hW.mem_nhds ⟨hx₁, hx₂⟩))
  obtain ⟨t, htN, htO⟩ := hO.inter_open_nonempty N hNo ⟨x, hxN⟩
  obtain ⟨hne', ht₁, ht₂⟩ := hNsub htN
  refine hne' ?_
  have hmem : A t a ∈ Q t := by
    rw [← he htO, ← (hAfr t ht₁).2]
    exact ⟨a, rfl⟩
  have hann : B t b ∈ (Q t).dualAnnihilator := by
    rw [← (hBfr t ht₂).2]
    exact ⟨b, rfl⟩
  exact (Submodule.mem_dualAnnihilator _).1 hann _ hmem

/-- Holomorphic rank-`n` subbundles agreeing on a dense set agree everywhere. -/
theorem holomorphic_plane_extension_unique {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
    [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S]
    {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (P Q : S → Submodule ℂ E) (n : ℕ) (hP : HolPlane (H := H) P n) (hQ : HolPlane (H := H) Q n)
    (O : Set S) (hO : Dense O) (he : Set.EqOn P Q O) : P = Q := by
  funext x
  exact Submodule.eq_of_le_of_finrank_eq (holPlane_le_of_eqOn P Q n hP hQ O hO he x)
    ((holPlane_finrank hP x).trans (holPlane_finrank hQ x).symm)

/-- A holomorphic subbundle equivariant on a dense set is equivariant, and its fibres at fixed
points are invariant. -/
theorem holomorphic_plane_extension_equivariant {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
    [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S]
    {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {G : Type v} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,H) 1 (fun x : S => g • x))
    (A : G →* E ≃ₗ[ℂ] E) (P : S → Submodule ℂ E) (n : ℕ) (hP : HolPlane (H := H) P n)
    (O : Set S) (hO : Dense O) (he : ∀ (g : G) x, x ∈ O → P (g • x) = (P x).map (A g).toLinearMap) :
    (∀ (g : G) x, P (g • x) = (P x).map (A g).toLinearMap) ∧
    (∀ (g : G) x, g • x = x → (P x).map (A g).toLinearMap = P x) := by
  have hall : ∀ (g : G) x, P (g • x) = (P x).map (A g).toLinearMap := by
    intro g
    have h₁ : HolPlane (H := H) (fun x => P (g • x)) n := by
      intro x
      obtain ⟨V, hxV, F, hF, hFfr⟩ := hP (g • x)
      refine ⟨⟨(fun y : S => g • y) ⁻¹' V, V.isOpen.preimage (continuous_const_smul g)⟩, hxV,
        fun y => F (g • y), fun u ell => ?_, fun y hy => hFfr _ hy⟩
      exact ((hF u) ell).comp (hG g).contMDiffOn (fun y hy => hy)
    have h₂ : HolPlane (H := H) (fun x => (P x).map (A g).toLinearMap) n := by
      intro x
      obtain ⟨V, hxV, F, hF, hFfr⟩ := hP x
      refine ⟨V, hxV, fun y => (A g).toLinearMap.comp (F y), fun u ell => ?_, fun y hy => ?_⟩
      · exact (hF u) (ell.comp (A g).toLinearMap)
      · refine ⟨(A g).injective.comp (hFfr y hy).1, ?_⟩
        rw [LinearMap.range_comp, (hFfr y hy).2]
    exact congrFun (holomorphic_plane_extension_unique _ _ n h₁ h₂ O hO fun x hx => he g x hx)
  refine ⟨hall, fun g x hx => ?_⟩
  rw [← hall g x, hx]

end N43

section N44
variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
variable [IsManifold 𝓘(ℂ,ℂ) 1 S] [SimplyConnectedSpace S]

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
private theorem contMDiff_of_exp {F L : S → ℂ} (hF : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 F)
    (hL : Continuous L) (he : ∀ x, Complex.exp (L x) = F x) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 L := by
  intro x
  have hFx : F x ≠ 0 := by
    rw [← he x]
    exact Complex.exp_ne_zero _
  let g : ℂ → ℂ := fun w => L x + Complex.log (w / F x)
  have hg : ContDiffAt ℂ 1 g (F x) := by
    refine contDiffAt_const.add ((Complex.contDiffAt_log ?_).comp _ (contDiffAt_id.div_const _))
    simp [hFx]
  refine (hg.comp_contMDiffAt (hF x)).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ y in 𝓝 x, ‖L y - L x‖ < 1 := by
    have : Continuous fun y => ‖L y - L x‖ := by fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hnear] with y hy
  have him : |(L y - L x).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hy
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  rw [abs_lt] at him
  simp only [Function.comp_apply, g]
  rw [← he y, ← he x, ← Complex.exp_sub, Complex.log_exp (by linarith) (by linarith)]
  ring

/-- Nonvanishing holomorphic functions on simply connected Riemann surfaces have holomorphic
logarithms, unique given the value at one point. -/
theorem holomorphic_logarithm [T2Space S] [SecondCountableTopology S] (F : S → ℂ) (hF : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 F)
    (hn : ∀ s, F s ≠ 0) (s : S) (c : ℂ) (hc : Complex.exp c = F s) :
    ∃! L : S → ℂ, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 L ∧
      (∀ x, Complex.exp (L x) = F x) ∧ L s = c := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  obtain ⟨L, ⟨hLs, hLF⟩, huniq⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨F, hF.continuous⟩
      (a₀ := s) (e₀ := c) hc (fun a => hn a)
  have hLF' : ∀ x, Complex.exp (L x) = F x := fun x => congrFun hLF x
  refine ⟨L, ⟨contMDiff_of_exp hF L.continuous hLF', hLF', hLs⟩, ?_⟩
  rintro L' ⟨hL', hL'F, hL's⟩
  have := huniq ⟨L', hL'.continuous⟩ ⟨hL's, funext hL'F⟩
  exact congrArg (fun f : C(S, ℂ) => (f : S → ℂ)) this

/-- The periods of a continuous logarithm of an invariant function form a homomorphism to `ℤ`. -/
theorem logarithm_periods [T2Space S] [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
    (F L : S → ℂ) (hL : Continuous L) (he : ∀ s, Complex.exp (L s) = F s)
    (hinv : ∀ (g : G) (s : S), F (g • s) = F s) :
    ∃ k : G →* Multiplicative ℤ,
      ∀ g s, L (g • s) - L s = 2*Real.pi*Complex.I*((Multiplicative.toAdd (k g) : ℤ) : ℂ) := by
  let T : Set ℂ := (AddSubgroup.zmultiples (2 * Real.pi * Complex.I) : Set ℂ)
  have hTd : IsDiscrete T := isDiscrete_iff_discreteTopology.2
    (NormedSpace.discreteTopology_zmultiples _)
  have hT : ∀ (g : G) s, L (g • s) - L s ∈ T := by
    intro g s
    have h1 : Complex.exp (L (g • s) - L s) = 1 := by
      rw [Complex.exp_sub, he, he, hinv, div_self]
      rw [← he s]
      exact Complex.exp_ne_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn, zsmul_eq_mul]⟩
  have hconst : ∀ (g : G) s t, L (g • s) - L s = L (g • t) - L t := by
    intro g s t
    exact isPreconnected_univ.constant_of_mapsTo hTd
      (f := fun x => L (g • x) - L x)
      ((hL.comp (continuous_const_smul g)).sub hL).continuousOn
      (fun x _ => hT g x) (mem_univ s) (mem_univ t)
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  have hn : ∀ g : G, ∃ n : ℤ, L (g • s₀) - L s₀ = 2 * Real.pi * Complex.I * n := by
    intro g
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hT g s₀)
    exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_comm]⟩
  choose n hn using hn
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcancel : ∀ a b : ℤ, 2 * Real.pi * Complex.I * (a : ℂ) = 2 * Real.pi * Complex.I * b →
      a = b := fun a b h => by exact_mod_cast mul_left_cancel₀ hne h
  refine ⟨{ toFun := fun g => Multiplicative.ofAdd (n g), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · change Multiplicative.ofAdd (n 1) = Multiplicative.ofAdd 0
    congr 1
    apply hcancel
    rw [← hn, one_smul, sub_self]
    simp
  · intro g h
    change Multiplicative.ofAdd (n (g * h)) = Multiplicative.ofAdd (n g + n h)
    congr 1
    apply hcancel
    rw [← hn, mul_smul, Int.cast_add, mul_add, ← hn, ← hn, ← hconst g (h • s₀) s₀]
    ring
  · intro g s
    rw [hconst g s s₀]
    exact hn g

/-- A function descends to the orbit space exactly when it is invariant. -/
theorem logarithm_descent_iff [T2Space S] [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S]
    (L : S → ℂ) :
    (∃ l : MulAction.orbitRel.Quotient G S → ℂ,
      ∀ s, l (Quotient.mk (MulAction.orbitRel G S) s) = L s) ↔
      ∀ (g : G) (s : S), L (g • s) - L s = 0 := by
  constructor
  · rintro ⟨l, hl⟩ g s
    rw [← hl, ← hl, sub_eq_zero]
    exact congrArg l (Quotient.sound ⟨g, rfl⟩)
  · intro h
    refine ⟨Quotient.lift L fun a b hab => ?_, fun s => rfl⟩
    obtain ⟨g, rfl⟩ := hab
    exact sub_eq_zero.1 (h g b)

/-- A holomorphic function constant on the fibres of a covering with holomorphic local sections
descends to a unique holomorphic function. -/
theorem holomorphic_log_descent [T2Space S] [SecondCountableTopology S] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ,ℂ) 1 T] [T2Space T] [SecondCountableTopology T] [ConnectedSpace T]
    (p : S → T) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hloc : ∀ t : T, ∃ e : OpenPartialHomeomorph S T, t ∈ e.target ∧
      (∀ x ∈ e.source, e x = p x) ∧ ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e.symm e.target)
    (L : S → ℂ) (hL : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 L)
    (hper : ∀ x y : S, p x = p y → L y - L x = 0) :
    ∃! l : T → ℂ, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 l ∧ l ∘ p = L := by
  choose q hq using hs
  have hfib : ∀ x y : S, p x = p y → L x = L y := fun x y h => (sub_eq_zero.1 (hper x y h)).symm
  refine ⟨fun t => L (q t), ⟨fun t => ?_, funext fun x => hfib _ _ (hq (p x))⟩, ?_⟩
  · obtain ⟨e, ht, hep, hsym⟩ := hloc t
    have hc : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (L ∘ e.symm) t :=
      (hL.comp_contMDiffOn hsym).contMDiffAt (e.open_target.mem_nhds ht)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    refine hfib _ _ ?_
    rw [hq, ← hep _ (e.map_target hy), e.right_inv hy]
  · rintro l ⟨-, hl⟩
    funext t
    rw [← hq t]
    simpa using (congrFun hl (q t)).trans (hfib _ _ (by rw [hq, hq])).symm

end N44

end RiemannSurface
