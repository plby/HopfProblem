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
import Lib.AlgebraicTopology.FundamentalGroup.MapOfEq
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity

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

section N35
variable {S : Type s} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S] [IsCancelSMul G S]

/-- A free properly discontinuous action on a locally compact Hausdorff space gives a principal
covering of its orbit space. -/
theorem regular_principal_cover :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G S)) G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

omit [T2Space S] [LocallyCompactSpace S] in
/-- The quotient projection of a free holomorphic action is locally biholomorphic for the coarse
quotient atlas. -/
theorem regular_local_inverse [T2Space S] [SecondCountableTopology S]
    (a : ComplexGeometry.Atlas ℂ S)
    (hG : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun p : S => g • p))
    (s : S) :
    ∃ e : OpenPartialHomeomorph S (MulAction.orbitRel.Quotient G S),
      s ∈ e.source ∧ (∀ x ∈ e.source, e x = Quotient.mk (MulAction.orbitRel G S) x) ∧
      ComplexGeometry.HolOn a.charts (coarseAtlas a hG).charts e e.source ∧
      ComplexGeometry.HolOn (coarseAtlas a hG).charts a.charts e.symm e.target := by
  letI := a.charts
  letI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨e, hs, heq⟩ := (regular_principal_cover (G := G) (S := S)).isCoveringMap.isLocalHomeomorph s
  have he : ComplexGeometry.HolOn a.charts (coarseAtlas a hG).charts e e.source := by
    letI := (coarseAtlas a hG).charts
    rw [← heq]
    exact (ComplexGeometry.surface_quotient_holomorphic a hG).contMDiffOn
  exact ⟨e, hs, fun _ _ => (congrFun heq _).symm, he,
    ComplexGeometry.liftGerm_curve_inverse a (coarseAtlas a hG) e he⟩

/-- A complex power of order greater than one is not a local homeomorphism at zero. -/
theorem power_not_covering (a : ℕ) (ha : 1 < a) : ¬ IsLocalHomeomorph (fun z : ℂ => z^a) := by
  intro h
  obtain ⟨e, he, heq⟩ := h 0
  apply ComplexGeometry.liftGerm_power_not_inj ha (e.open_source.mem_nhds he)
  simpa only [heq] using e.injOn

omit [IsCancelSMul G S] in
/-- Restricting a properly discontinuous action to an invariant free open locus gives a principal
covering of that locus's orbit space. -/
theorem restrict_free_locus (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x ∈ O, ∀ g : G, g • x = x → g = 1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G O)) G := by
  letI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  letI : ContinuousConstSMul G O := ⟨fun g =>
    continuous_induced_rng.2 (by
      simpa only [Function.comp_def, hact] using
        (continuous_const_smul g).comp continuous_subtype_val)⟩
  letI : ProperlyDiscontinuousSMul G O := ⟨fun {K L} hK hL => by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hK.image continuous_subtype_val) (hL.image continuous_subtype_val)).subset ?_
    rintro g ⟨x, ⟨y, hyK, hyx⟩, hxL⟩
    refine ⟨(x : S), ⟨(y : S), ⟨y, hyK, rfl⟩, ?_⟩, ⟨x, hxL, rfl⟩⟩
    simpa only [hact] using congrArg Subtype.val hyx⟩
  letI : IsCancelSMul G O := isCancelSMul_iff_eq_one_of_smul_eq.2 (by
    intro g x hx
    exact hfree x x.property g (by simpa only [hact] using congrArg Subtype.val hx))
  exact regular_principal_cover

end N35

section N36
variable {B : Type s} [TopologicalSpace B]
abbrev PathCover (b : B) := Σ y : B, Path.Homotopic.Quotient b y
def pathCoverNeighborhood (b : B) (x : PathCover b) (V : TopologicalSpace.Opens B) : Set (PathCover b) :=
  {z | ∃ q : Path x.1 z.1, Set.range q ⊆ V ∧ z.2 = x.2.trans (Path.Homotopic.Quotient.mk q)}
/-- The topology generated by path-cover neighbourhoods over simply connected open sets.
Use `attribute [local instance] pathCoverTopology` when working with this topology. -/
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

/-- The image of a round ball in the target of a chart is simply connected. -/
private theorem ball_image_simply {X : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph X ℂ)
    (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ φ.target) : IsSimplyConnected (φ.symm '' Metric.ball c r) := by
  have hemb := φ.symm.isOpenEmbedding_restrict.isEmbedding
  have himg : φ.symm '' Metric.ball c r =
      (φ.symm.source.domRestrict φ.symm) '' ((↑) ⁻¹' Metric.ball c r) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg, hemb.isSimplyConnected_image]
  have hval : ((↑) : φ.symm.source → ℂ) '' ((↑) ⁻¹' Metric.ball c r) = Metric.ball c r := by
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 hsub
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, hval]
  have := (convex_ball c r).contractibleSpace (Metric.nonempty_ball.2 hr)
  exact SimplyConnectedSpace.ofContractible _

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
  exact ball_image_simply φ (φ x) hr hsub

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
  have h1 := FundamentalGroup.VanKampen.Cocone.PathClass.quotient_trans_right_cancel _ hwq'
  have h2 : a.unop.trans z.2 = (Path.Homotopic.Quotient.refl b).trans z.2 := by
    rw [h1, Path.Homotopic.Quotient.refl_trans]
  exact MulOpposite.unop_injective (FundamentalGroup.VanKampen.Cocone.PathClass.quotient_trans_right_cancel _ h2)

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

omit [IsManifold 𝓘(ℂ,ℂ) 1 B] [T2Space B] in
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
      fun α β h => FundamentalGroup.VanKampen.Cocone.PathClass.quotient_trans_right_cancel _ h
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

omit [IsManifold 𝓘(ℂ,ℂ) 1 B] [T2Space B] [ConnectedSpace B] in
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
theorem essential_graph_invariant (a : ℕ) (xi z : ℂ) (hxi : xi^a = 1) :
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

/-- The quotient topology of the projective line `ℙ(ℂ²)`.
Use `attribute [local instance] lineTopology` when working with this topology. -/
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
    (p : S → T) (hs : Function.Surjective p)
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

section N45
abbrev TwicePuncturedPlane := {z : ℂ // z ≠ 0 ∧ z ≠ 1}
def IsPositiveMeridian (b : TwicePuncturedPlane) (p : ℂ)
    (alpha : TraversalGroup b) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∃ x : TwicePuncturedPlane, x.val = p+r ∧
    ∃ q : Path b x, ∃ c : Path x x,
      (∀ t : unitInterval, (c t).val = p + r*Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) ∧
      alpha.unop = Path.Homotopic.Quotient.mk ((q.trans c).trans q.symm)
def IsPositiveInfinityMeridian (b : TwicePuncturedPlane) (alpha : TraversalGroup b) : Prop :=
  ∃ r : ℝ, 2 < r ∧ ∃ x : TwicePuncturedPlane, x.val = r ∧
    ∃ q : Path b x, ∃ c : Path x x,
      (∀ t : unitInterval, (c t).val = r*Complex.exp (-2*Real.pi*Complex.I*(t : ℝ))) ∧
      alpha.unop = Path.Homotopic.Quotient.mk ((q.trans c).trans q.symm)

/-- A path of the twice-punctured plane given by a formula. -/
private def planePath {a c : TwicePuncturedPlane} (f : ℝ → ℂ) (hf : Continuous f)
    (hmem : ∀ t : unitInterval, f t ≠ 0 ∧ f t ≠ 1) (h0 : f 0 = a.1) (h1 : f 1 = c.1) :
    Path a c where
  toFun t := ⟨f t, hmem t⟩
  continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simpa using h0)
  target' := Subtype.ext (by simpa using h1)

private theorem planePath_apply {a c : TwicePuncturedPlane} (f : ℝ → ℂ) (hf : Continuous f)
    (hmem : ∀ t : unitInterval, f t ≠ 0 ∧ f t ≠ 1) (h0 : f 0 = a.1) (h1 : f 1 = c.1)
    (t : unitInterval) : (planePath f hf hmem h0 h1 t).1 = f t := rfl

private theorem ne_zero_one_of_norm {z c : ℂ} {r : ℝ} (hz : ‖z - c‖ = r)
    (h0 : ‖(0 : ℂ) - c‖ ≠ r) (h1 : ‖(1 : ℂ) - c‖ ≠ r) : z ≠ 0 ∧ z ≠ 1 :=
  ⟨fun h => h0 (h ▸ hz), fun h => h1 (h ▸ hz)⟩

private theorem norm_circle (c : ℂ) (r θ : ℝ) (hr : 0 ≤ r) :
    ‖(c + r * Complex.exp (θ * Complex.I)) - c‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-- Upward closed sets containing the upper half-plane are simply connected. -/
private theorem isSimplyConnected_of_up (s : Set ℂ)
    (hup : ∀ z ∈ s, ∀ τ : ℝ, 0 ≤ τ → z + τ * Complex.I ∈ s)
    (hH : ∀ z : ℂ, 0 < z.im → z ∈ s) : IsSimplyConnected s := by
  have hI : Complex.I ∈ s := hH _ (by simp)
  have : ContractibleSpace s := by
    rw [contractible_iff_id_nullhomotopic]
    let push : C(s, s) := ⟨fun z => ⟨z.1 + (|z.1.im| + 1 : ℝ) * Complex.I,
      hup z.1 z.2 _ (by positivity)⟩, by fun_prop⟩
    have hpush_im : ∀ z : s, 1 ≤ (push z).1.im := fun z => by
      simp only [push, ContinuousMap.coe_mk, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, mul_one]
      linarith [le_abs_self z.1.im, neg_abs_le z.1.im]
    let H₁ : ContinuousMap.Homotopy (ContinuousMap.id s) push :=
      { toFun := fun p => ⟨p.2.1 + ((p.1 : ℝ) * (|p.2.1.im| + 1) : ℝ) * Complex.I,
          hup p.2.1 p.2.2 _ (mul_nonneg p.1.2.1 (by positivity))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by ext; simp
        map_one_left := fun z => by ext; simp [push] }
    let H₂ : ContinuousMap.Homotopy push (ContinuousMap.const s ⟨Complex.I, hI⟩) :=
      { toFun := fun p => ⟨(1 - (p.1 : ℝ) : ℝ) * (push p.2).1 + (p.1 : ℝ) * Complex.I, hH _ (by
          have h1 := hpush_im p.2
          have ht0 := p.1.2.1
          have ht1 := p.1.2.2
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_im, Complex.I_re, zero_mul, add_zero, mul_one, mul_zero]
          nlinarith)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by ext; simp
        map_one_left := fun z => by ext; simp }
    exact ⟨⟨Complex.I, hI⟩, ⟨H₁.trans H₂⟩⟩
  exact SimplyConnectedSpace.ofContractible _

/-- The two vertical slit cover of the twice-punctured plane. -/
private def upperSlits : Set ℂ := {w | 0 < w.im ∨ (w.re ≠ 0 ∧ w.re ≠ 1)}
private def lowerSlits : Set ℂ := {w | w.im < 0 ∨ (w.re ≠ 0 ∧ w.re ≠ 1)}

private theorem upperSlits_simply : IsSimplyConnected upperSlits := by
  refine isSimplyConnected_of_up _ (fun z hz τ hτ => ?_) (fun z hz => Or.inl hz)
  rcases hz with hz | hz
  · left
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    linarith
  · right
    simpa [Complex.add_re] using hz

private theorem lowerSlits_eq : lowerSlits = (starRingEnd ℂ) '' upperSlits := by
  ext w
  constructor
  · intro hw
    refine ⟨(starRingEnd ℂ) w, ?_, by simp⟩
    rcases hw with hw | hw
    · left
      simpa using hw
    · right
      simpa using hw
  · rintro ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · left
      simpa using hz
    · right
      simpa using hz

private theorem lowerSlits_simply : IsSimplyConnected lowerSlits := by
  rw [lowerSlits_eq]
  have := (Complex.conjCLE.toHomeomorph).isSimplyConnected_image (s := upperSlits)
  exact this.2 upperSlits_simply

private def slitU : TopologicalSpace.Opens TwicePuncturedPlane :=
  ⟨{z | z.1 ∈ upperSlits}, by
    refine (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).union
      ((isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
        (isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const))⟩

private def slitV : TopologicalSpace.Opens TwicePuncturedPlane :=
  ⟨{z | z.1 ∈ lowerSlits}, by
    refine (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const).union
      ((isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
        (isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const))⟩

private theorem image_slit (S : Set ℂ) (hS : ∀ w ∈ S, w ≠ 0 ∧ w ≠ 1) :
    Subtype.val '' {z : TwicePuncturedPlane | z.1 ∈ S} = S := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    exact ⟨⟨w, hS w hw⟩, hw, rfl⟩

private theorem upperSlits_ne (w : ℂ) (hw : w ∈ upperSlits) : w ≠ 0 ∧ w ≠ 1 := by
  rcases hw with hw | hw
  · exact ⟨fun h => by simp [h] at hw, fun h => by simp [h] at hw⟩
  · exact ⟨fun h => hw.1 (by simp [h]), fun h => hw.2 (by simp [h])⟩

private theorem lowerSlits_ne (w : ℂ) (hw : w ∈ lowerSlits) : w ≠ 0 ∧ w ≠ 1 := by
  rcases hw with hw | hw
  · exact ⟨fun h => by simp [h] at hw, fun h => by simp [h] at hw⟩
  · exact ⟨fun h => hw.1 (by simp [h]), fun h => hw.2 (by simp [h])⟩

private def baseQuarter : TwicePuncturedPlane := ⟨1/4, by norm_num, by norm_num⟩

private abbrev slitCover : FundamentalGroup.VanKampen.Cocone.TwoSimplyConnectedCover
    TwicePuncturedPlane where
  U := slitU
  V := slitV
  cover := by
    refine Set.eq_univ_of_forall fun z => ?_
    by_cases hre : z.1.re ≠ 0 ∧ z.1.re ≠ 1
    · exact Or.inl (Or.inr hre)
    · have him : z.1.im ≠ 0 := by
        intro him
        apply hre
        constructor
        · intro h0
          exact z.2.1 (Complex.ext (by simpa using h0) (by simpa using him))
        · intro h1
          exact z.2.2 (Complex.ext (by simpa using h1) (by simpa using him))
      rcases lt_or_gt_of_ne him with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
  simplyU := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
    change IsSimplyConnected (Subtype.val '' {z : TwicePuncturedPlane | z.1 ∈ upperSlits})
    rw [image_slit _ upperSlits_ne]
    exact upperSlits_simply
  simplyV := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
    change IsSimplyConnected (Subtype.val '' {z : TwicePuncturedPlane | z.1 ∈ lowerSlits})
    rw [image_slit _ lowerSlits_ne]
    exact lowerSlits_simply
  base := baseQuarter
  baseU := Or.inr ⟨by norm_num [baseQuarter], by norm_num [baseQuarter]⟩
  baseV := Or.inr ⟨by norm_num [baseQuarter], by norm_num [baseQuarter]⟩

private theorem arc_im (c : ℝ) (r θ : ℝ) :
    ((c : ℂ) + r * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

private theorem arc_re (c : ℝ) (r θ : ℝ) :
    ((c : ℂ) + r * Complex.exp (θ * Complex.I)).re = c + r * Real.cos θ := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem cos_of_sin_eq_zero {θ : ℝ} (h : Real.sin θ = 0) :
    Real.cos θ = 1 ∨ Real.cos θ = -1 := by
  have := Real.sin_sq_add_cos_sq θ
  rw [h] at this
  have h2 : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left; linarith
  · right; linarith

private theorem arc_mem_upper (c r θ : ℝ) (hr : 0 < r) (hs : 0 ≤ Real.sin θ)
    (hp : c + r ≠ 0 ∧ c + r ≠ 1) (hm : c - r ≠ 0 ∧ c - r ≠ 1) :
    (c : ℂ) + r * Complex.exp (θ * Complex.I) ∈ upperSlits := by
  rcases hs.lt_or_eq with hs | hs
  · left
    rw [arc_im]
    positivity
  · right
    rw [arc_re]
    rcases cos_of_sin_eq_zero hs.symm with hc | hc <;> rw [hc]
    · simpa using hp
    · simpa [← sub_eq_add_neg] using hm

private theorem arc_mem_lower (c r θ : ℝ) (hr : 0 < r) (hs : Real.sin θ ≤ 0)
    (hp : c + r ≠ 0 ∧ c + r ≠ 1) (hm : c - r ≠ 0 ∧ c - r ≠ 1) :
    (c : ℂ) + r * Complex.exp (θ * Complex.I) ∈ lowerSlits := by
  rcases hs.lt_or_eq with hs | hs
  · left
    rw [arc_im]
    nlinarith
  · right
    rw [arc_re]
    rcases cos_of_sin_eq_zero hs with hc | hc <;> rw [hc]
    · simpa using hp
    · simpa [← sub_eq_add_neg] using hm

/-- A circular arc `c + r e^{i(θ₀ + om t)}`. -/
private def arcPath (c r θ₀ om : ℝ) {a d : TwicePuncturedPlane} (hr : 0 < r)
    (h0 : r ≠ |c|) (h1 : r ≠ |1 - c|)
    (ha : (c : ℂ) + r * Complex.exp (θ₀ * Complex.I) = a.1)
    (hd : (c : ℂ) + r * Complex.exp (((θ₀ + om : ℝ)) * Complex.I) = d.1) : Path a d :=
  planePath (fun t => (c : ℂ) + r * Complex.exp (((θ₀ + om * t : ℝ)) * Complex.I)) (by fun_prop)
    (fun t => by
      have hn := norm_circle (c : ℂ) r (θ₀ + om * t) hr.le
      refine ne_zero_one_of_norm hn ?_ ?_
      · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact fun h => h0 h.symm
      · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact fun h => h1 h.symm)
    (by simpa using ha) (by simpa using hd)

private theorem arcPath_apply (c r θ₀ om : ℝ) {a d : TwicePuncturedPlane} (hr : 0 < r)
    (h0 : r ≠ |c|) (h1 : r ≠ |1 - c|)
    (ha : (c : ℂ) + r * Complex.exp (θ₀ * Complex.I) = a.1)
    (hd : (c : ℂ) + r * Complex.exp (((θ₀ + om : ℝ)) * Complex.I) = d.1) (t : unitInterval) :
    (arcPath c r θ₀ om hr h0 h1 ha hd t).1 =
      (c : ℂ) + r * Complex.exp (((θ₀ + om * t : ℝ)) * Complex.I) := rfl


private theorem exp_pi_I : Complex.exp ((Real.pi : ℝ) * Complex.I) = -1 := Complex.exp_pi_mul_I

private theorem exp_two_pi_I : Complex.exp (((2 * Real.pi : ℝ)) * Complex.I) = 1 := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]

private theorem exp_neg_pi_I : Complex.exp (((-Real.pi : ℝ)) * Complex.I) = -1 := by
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, exp_pi_I]
  norm_num


private def xLeft : TwicePuncturedPlane := ⟨-1/4, by norm_num, by norm_num⟩
private def xMid : TwicePuncturedPlane := ⟨3/4, by norm_num, by norm_num⟩
private def xRight : TwicePuncturedPlane := ⟨5/4, by norm_num, by norm_num⟩
private def xFar : TwicePuncturedPlane := ⟨3, by norm_num, by norm_num⟩
private def xFarLeft : TwicePuncturedPlane := ⟨-3, by norm_num, by norm_num⟩

private def up0 : Path baseQuarter xLeft :=
  arcPath 0 (1/4) 0 Real.pi (by norm_num) (by norm_num) (by norm_num)
    (by simp [baseQuarter]) (by rw [zero_add, exp_pi_I]; simp [xLeft]; norm_num)
private def lo0 : Path baseQuarter xLeft :=
  arcPath 0 (1/4) 0 (-Real.pi) (by norm_num) (by norm_num) (by norm_num)
    (by simp [baseQuarter]) (by rw [zero_add, exp_neg_pi_I]; simp [xLeft]; norm_num)
private def loop0 : Path baseQuarter baseQuarter :=
  arcPath 0 (1/4) 0 (2 * Real.pi) (by norm_num) (by norm_num) (by norm_num)
    (by simp [baseQuarter]) (by rw [zero_add, exp_two_pi_I]; simp [baseQuarter])
private def segMid : Path baseQuarter xMid :=
  planePath (fun t => ((1/4 + t/2 : ℝ) : ℂ)) (by fun_prop)
    (fun t => by
      have h0 := t.2.1
      have h1 := t.2.2
      constructor
      · rw [Ne, Complex.ofReal_eq_zero]; linarith
      · rw [Ne, ← Complex.ofReal_one, Complex.ofReal_inj]; linarith)
    (by simp [baseQuarter]) (by simp [xMid]; norm_num)
private def up1 : Path xMid xRight :=
  arcPath 1 (1/4) Real.pi (-Real.pi) (by norm_num) (by norm_num) (by norm_num)
    (by rw [exp_pi_I]; simp [xMid]; norm_num) (by simp [xRight]; norm_num)
private def lo1 : Path xMid xRight :=
  arcPath 1 (1/4) Real.pi Real.pi (by norm_num) (by norm_num) (by norm_num)
    (by rw [exp_pi_I]; simp [xMid]; norm_num)
    (by rw [show Real.pi + Real.pi = 2 * Real.pi by ring, exp_two_pi_I]; simp [xRight]; norm_num)
private def loop1 : Path xRight xRight :=
  arcPath 1 (1/4) 0 (2 * Real.pi) (by norm_num) (by norm_num) (by norm_num)
    (by simp [xRight]; norm_num) (by rw [zero_add, exp_two_pi_I]; simp [xRight]; norm_num)
private def arcUp : Path xFar xFarLeft :=
  arcPath 0 3 0 Real.pi (by norm_num) (by norm_num) (by norm_num)
    (by simp [xFar]) (by rw [zero_add, exp_pi_I]; simp [xFarLeft])
private def arcDown : Path xFarLeft xFar :=
  arcPath 0 3 Real.pi Real.pi (by norm_num) (by norm_num) (by norm_num)
    (by rw [exp_pi_I]; simp [xFarLeft])
    (by rw [show Real.pi + Real.pi = 2 * Real.pi by ring, exp_two_pi_I]; simp [xFar])
private def loopFar : Path xFar xFar :=
  arcPath 0 3 0 (-(2 * Real.pi)) (by norm_num) (by norm_num) (by norm_num)
    (by simp [xFar]) (by
      rw [zero_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg, exp_two_pi_I]; simp [xFar])

private theorem arc_eq_of_angle (c : ℂ) (r : ℝ) {θ θ' : ℝ} (k : ℤ) (h : θ' = θ + 2 * Real.pi * k) :
    c + r * Complex.exp (θ' * Complex.I) = c + r * Complex.exp (θ * Complex.I) := by
  rw [h, show ((θ + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I = θ * Complex.I + k * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem loop0_eq : loop0 = up0.trans lo0.symm := by
  ext t
  rw [Path.trans_apply]
  split_ifs with ht
  · change (loop0 t).1 = (up0 _).1
    simp only [loop0, up0, arcPath_apply]
    exact (arc_eq_of_angle _ _ 0 (by simp; ring)).symm
  · change (loop0 t).1 = (lo0.symm _).1
    rw [Path.symm_apply]
    simp only [loop0, lo0, arcPath_apply]
    exact arc_eq_of_angle _ _ 1 (by rw [unitInterval.coe_symm_eq]; push_cast; ring)

private theorem loop1_eq : loop1 = up1.symm.trans lo1 := by
  ext t
  rw [Path.trans_apply]
  split_ifs with ht
  · change (loop1 t).1 = (up1.symm _).1
    rw [Path.symm_apply]
    simp only [loop1, up1, arcPath_apply]
    exact (arc_eq_of_angle _ _ 0 (by rw [unitInterval.coe_symm_eq]; simp; ring)).symm
  · change (loop1 t).1 = (lo1 _).1
    simp only [loop1, lo1, arcPath_apply]
    exact (arc_eq_of_angle _ _ 0 (by simp; ring)).symm

private theorem loopFar_eq : loopFar = (arcUp.trans arcDown).symm := by
  ext t
  rw [Path.symm_apply, Function.comp_apply, Path.trans_apply]
  split_ifs with ht
  · show ((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp (((0 + -(2 * Real.pi) * t : ℝ)) * Complex.I) =
      ((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) *
        Complex.exp (((0 + Real.pi * (2 * (unitInterval.symm t : ℝ)) : ℝ)) * Complex.I)
    exact (arc_eq_of_angle _ _ 1 (by rw [unitInterval.coe_symm_eq]; push_cast; ring)).symm
  · show ((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp (((0 + -(2 * Real.pi) * t : ℝ)) * Complex.I) =
      ((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) *
        Complex.exp (((Real.pi + Real.pi * (2 * (unitInterval.symm t : ℝ) - 1)) : ℝ) * Complex.I)
    exact (arc_eq_of_angle _ _ 1 (by rw [unitInterval.coe_symm_eq]; push_cast; ring)).symm

private theorem up0_mem (t : unitInterval) : up0 t ∈ slitU := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  exact arc_mem_upper 0 (1/4) _ (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    (by norm_num) (by norm_num)

private theorem lo0_mem (t : unitInterval) : lo0 t ∈ slitV := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  exact arc_mem_lower 0 (1/4) _ (by norm_num)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    (by norm_num) (by norm_num)

private theorem up1_mem (t : unitInterval) : up1 t ∈ slitU := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  exact arc_mem_upper 1 (1/4) _ (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    (by norm_num) (by norm_num)

private theorem lo1_mem (t : unitInterval) : lo1 t ∈ slitV := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  refine arc_mem_lower 1 (1/4) _ (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show Real.pi + Real.pi * t = (Real.pi * t - Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

private theorem arcUp_mem (t : unitInterval) : arcUp t ∈ slitU := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  exact arc_mem_upper 0 3 _ (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    (by norm_num) (by norm_num)

private theorem arcDown_mem (t : unitInterval) : arcDown t ∈ slitV := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  refine arc_mem_lower 0 3 _ (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show Real.pi + Real.pi * t = (Real.pi * t - Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

private theorem real_mem_slits {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    (x : ℂ) ∈ upperSlits ∧ (x : ℂ) ∈ lowerSlits :=
  ⟨Or.inr ⟨by simpa using h0, by simpa using h1⟩, Or.inr ⟨by simpa using h0, by simpa using h1⟩⟩

private theorem segMid_mem (t : unitInterval) : segMid t ∈ slitU ∧ segMid t ∈ slitV := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  exact real_mem_slits (x := 1/4 + t/2) (by linarith) (by linarith)

/-- Points of the overlap with real parts in a common convex range are joined in the overlap. -/
private theorem joined_overlap (P : ℝ → Prop)
    (hP : ∀ a c s : ℝ, P a → P c → 0 ≤ s → s ≤ 1 → P ((1 - s) * a + s * c))
    (hP01 : ∀ a, P a → a ≠ 0 ∧ a ≠ 1) {x y : TwicePuncturedPlane} (hx : P x.1.re) (hy : P y.1.re) :
    JoinedIn ((slitCover.U : Set TwicePuncturedPlane) ∩ slitCover.V) x y := by
  have hre : ∀ t : unitInterval,
      ((1 - (t : ℂ)) * x.1 + (t : ℂ) * y.1).re = (1 - t) * x.1.re + t * y.1.re := fun t => by
    simp [Complex.add_re, Complex.mul_re]
  have hmem : ∀ t : unitInterval, P ((1 - (t : ℂ)) * x.1 + (t : ℂ) * y.1).re := fun t => by
    rw [hre]
    exact hP _ _ _ hx hy t.2.1 t.2.2
  have hne : ∀ t : unitInterval, (1 - (t : ℂ)) * x.1 + (t : ℂ) * y.1 ≠ 0 ∧
      (1 - (t : ℂ)) * x.1 + (t : ℂ) * y.1 ≠ 1 := fun t => by
    obtain ⟨h0, h1⟩ := hP01 _ (hmem t)
    exact ⟨fun h => h0 (by rw [h]; simp), fun h => h1 (by rw [h]; simp)⟩
  let γ : Path x y := planePath (fun t => (1 - (t : ℂ)) * x.1 + (t : ℂ) * y.1) (by fun_prop) hne
    (by simp) (by simp)
  refine ⟨γ, fun t => ?_⟩
  obtain ⟨h0, h1⟩ := hP01 _ (hmem t)
  exact ⟨Or.inr ⟨h0, h1⟩, Or.inr ⟨h0, h1⟩⟩

private theorem overlap_re {x : TwicePuncturedPlane} (hU : x ∈ slitCover.U) (hV : x ∈ slitCover.V) :
    x.1.re ≠ 0 ∧ x.1.re ≠ 1 := by
  rcases hU with hU | hU
  · rcases hV with hV | hV
    · exact absurd (hU.trans hV) (lt_irrefl _)
    · exact hV
  · exact hU

private theorem quotient_symm_trans' {x y z : TwicePuncturedPlane} (a : Path.Homotopic.Quotient x y)
    (c : Path.Homotopic.Quotient y z) : (a.trans c).symm = c.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

private theorem quotient_symm_symm' {x y : TwicePuncturedPlane}
    (a : Path.Homotopic.Quotient x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

private theorem quotient_trans_symm_trans {x y z : TwicePuncturedPlane}
    (a : Path.Homotopic.Quotient x y) (c : Path.Homotopic.Quotient x z) :
    a.trans (a.symm.trans c) = c := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private def meridian0 : FundamentalGroup TwicePuncturedPlane baseQuarter :=
  Path.Homotopic.Quotient.mk loop0
private def tail1 : Path baseQuarter xRight := segMid.trans lo1
private def meridian1 : FundamentalGroup TwicePuncturedPlane baseQuarter :=
  Path.Homotopic.Quotient.mk ((tail1.trans loop1).trans tail1.symm)

private theorem xLeft_mem : xLeft ∈ slitCover.U ∧ xLeft ∈ slitCover.V :=
  ⟨Or.inr ⟨by norm_num [xLeft], by norm_num [xLeft]⟩, Or.inr ⟨by norm_num [xLeft], by norm_num [xLeft]⟩⟩
private theorem xRight_mem : xRight ∈ slitCover.U ∧ xRight ∈ slitCover.V :=
  ⟨Or.inr ⟨by norm_num [xRight], by norm_num [xRight]⟩,
    Or.inr ⟨by norm_num [xRight], by norm_num [xRight]⟩⟩
private theorem xFar_mem : xFar ∈ slitCover.U ∧ xFar ∈ slitCover.V :=
  ⟨Or.inr ⟨by norm_num [xFar], by norm_num [xFar]⟩, Or.inr ⟨by norm_num [xFar], by norm_num [xFar]⟩⟩
private theorem xFarLeft_mem : xFarLeft ∈ slitCover.U ∧ xFarLeft ∈ slitCover.V :=
  ⟨Or.inr ⟨by norm_num [xFarLeft], by norm_num [xFarLeft]⟩,
    Or.inr ⟨by norm_num [xFarLeft], by norm_num [xFarLeft]⟩⟩

private theorem switch_left :
    slitCover.switchClass xLeft xLeft_mem.1 xLeft_mem.2 = meridian0 := by
  rw [slitCover.switchClass_eq_of_paths xLeft_mem.1 xLeft_mem.2 up0 lo0 up0_mem lo0_mem, meridian0,
    loop0_eq]

private theorem switch_right :
    slitCover.switchClass xRight xRight_mem.1 xRight_mem.2 = meridian1⁻¹ := by
  rw [slitCover.switchClass_eq_of_paths xRight_mem.1 xRight_mem.2 (segMid.trans up1)
    (segMid.trans lo1)
    (SimplyConnectedCover.trans_mem _ _ (fun t => (segMid_mem t).1) up1_mem)
    (SimplyConnectedCover.trans_mem _ _ (fun t => (segMid_mem t).2) lo1_mem)]
  rw [meridian1, tail1, loop1_eq, FundamentalGroup.inv_def]
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk _)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, quotient_symm_trans',
    quotient_symm_symm', Path.Homotopic.Quotient.trans_assoc, quotient_trans_symm_trans]

private theorem convex_lt {a c B s : ℝ} (ha : a < B) (hc : c < B) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * a + s * c < B := by
  rcases eq_or_lt_of_le hs1 with rfl | hs
  · simpa using hc
  · have h1 : (1 - s) * a < (1 - s) * B := mul_lt_mul_of_pos_left ha (by linarith)
    have h2 : s * c ≤ s * B := mul_le_mul_of_nonneg_left hc.le hs0
    linarith

private theorem convex_gt {a c B s : ℝ} (ha : B < a) (hc : B < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    B < (1 - s) * a + s * c := by
  have := convex_lt (a := -a) (c := -c) (B := -B) (by linarith) (by linarith) hs0 hs1
  linarith

private theorem switch_cases (x : TwicePuncturedPlane) (hU : x ∈ slitCover.U)
    (hV : x ∈ slitCover.V) :
    slitCover.switchClass x hU hV = meridian0 ∨ slitCover.switchClass x hU hV = 1 ∨
      slitCover.switchClass x hU hV = meridian1⁻¹ := by
  obtain ⟨h0, h1⟩ := overlap_re hU hV
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · left
    rw [← switch_left]
    refine slitCover.switchClass_eq_of_joinedIn hU hV _ _
      (joined_overlap (· < 0) (fun a c s ha hc hs0 hs1 => convex_lt ha hc hs0 hs1)
        (fun a ha => ⟨ha.ne, by linarith⟩) hneg (by norm_num [xLeft]))
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · right; left
      rw [← slitCover.switchClass_base]
      refine slitCover.switchClass_eq_of_joinedIn hU hV _ _
        (joined_overlap (fun a => 0 < a ∧ a < 1)
          (fun a c s ha hc hs0 hs1 => ⟨convex_gt ha.1 hc.1 hs0 hs1, convex_lt ha.2 hc.2 hs0 hs1⟩)
          (fun a ha => ⟨ha.1.ne', ha.2.ne⟩) ⟨hpos, hlt⟩
          (by norm_num [slitCover, baseQuarter]))
    · right; right
      rw [← switch_right]
      refine slitCover.switchClass_eq_of_joinedIn hU hV _ _
        (joined_overlap (1 < ·) (fun a c s ha hc hs0 hs1 => convex_gt ha hc hs0 hs1)
          (fun a ha => ⟨by linarith, ha.ne'⟩) hgt (by norm_num [xRight]))

/-- The marking of the two finite meridians. -/
private def markHom : FreeGroup (Fin 2) →* TraversalGroup baseQuarter :=
  FreeGroup.lift ![MulOpposite.op meridian0, MulOpposite.op meridian1]

private theorem markHom_surjective : Surjective markHom := by
  have htop := slitCover.subgroup_eq_top_of_switchClass_mem markHom.range.unop
    (fun x hU hV => by
      rcases switch_cases x hU hV with h | h | h <;> rw [h]
      · exact Subgroup.mem_unop.2 ⟨FreeGroup.of 0, by simp [markHom]⟩
      · exact one_mem _
      · exact inv_mem (Subgroup.mem_unop.2 ⟨FreeGroup.of 1, by simp [markHom]⟩))
  intro g
  have : g.unop ∈ markHom.range.unop := by
    rw [htop]
    exact Subgroup.mem_top _
  exact Subgroup.mem_unop.1 this

private theorem infinity_relation :
    Path.Homotopic.Quotient.mk (((slitCover.pathU xFar xFar_mem.1).trans loopFar).trans
      (slitCover.pathU xFar xFar_mem.1).symm) =
    Path.Homotopic.Quotient.symm
      (Path.Homotopic.Quotient.trans (meridian0 : Path.Homotopic.Quotient baseQuarter baseQuarter)
        (meridian1 : Path.Homotopic.Quotient baseQuarter baseQuarter)) := by
  set PUF := Path.Homotopic.Quotient.mk (slitCover.pathU xFar xFar_mem.1)
  set PUL := Path.Homotopic.Quotient.mk (slitCover.pathU xFarLeft xFarLeft_mem.1)
  set PVF := Path.Homotopic.Quotient.mk (slitCover.pathV xFar xFar_mem.2)
  set PVL := Path.Homotopic.Quotient.mk (slitCover.pathV xFarLeft xFarLeft_mem.2)
  have hU : PUF.trans (Path.Homotopic.Quotient.mk arcUp) = PUL :=
    slitCover.pathU_trans xFar_mem.1 xFarLeft_mem.1 arcUp arcUp_mem
  have hV : PVL.trans (Path.Homotopic.Quotient.mk arcDown) = PVF :=
    slitCover.pathV_trans xFarLeft_mem.2 xFar_mem.2 arcDown arcDown_mem
  have sL : PUL.trans PVL.symm = (meridian0 : Path.Homotopic.Quotient baseQuarter baseQuarter) := by
    rw [← switch_left]
    exact slitCover.switchClass_eq_of_joinedIn xFarLeft_mem.1 xFarLeft_mem.2 _ _
      (joined_overlap (· < 0) (fun a c s ha hc hs0 hs1 => convex_lt ha hc hs0 hs1)
        (fun a ha => ⟨ha.ne, by linarith⟩) (by norm_num [xFarLeft]) (by norm_num [xLeft]))
  have sR : PUF.trans PVF.symm =
      Path.Homotopic.Quotient.symm (meridian1 : Path.Homotopic.Quotient baseQuarter baseQuarter) := by
    rw [← FundamentalGroup.inv_def, ← switch_right]
    exact slitCover.switchClass_eq_of_joinedIn xFar_mem.1 xFar_mem.2 _ _
      (joined_overlap (1 < ·) (fun a c s ha hc hs0 hs1 => convex_gt ha hc hs0 hs1)
        (fun a ha => ⟨by linarith, ha.ne'⟩) (by norm_num [xFar]) (by norm_num [xRight]))
  have h1 : (meridian1 : Path.Homotopic.Quotient baseQuarter baseQuarter) =
      (PUF.trans PVF.symm).symm := by
    rw [sR, quotient_symm_symm']
  have e1 : (Path.Homotopic.Quotient.mk arcUp).symm.trans PUF.symm = PUL.symm := by
    rw [← hU, quotient_symm_trans']
  have e2 : (Path.Homotopic.Quotient.mk arcDown).symm = PVF.symm.trans PVL := by
    rw [← hV, quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [h1, ← sL, loopFar_eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    quotient_symm_trans', quotient_symm_symm', Path.Homotopic.Quotient.trans_assoc]
  rw [e2, show (Path.Homotopic.Quotient.mk arcUp).symm.trans
      (Path.Homotopic.Quotient.mk (slitCover.pathU xFar xFar_mem.1)).symm = PUL.symm from e1]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rfl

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

/-- The plane minus the two outer real rays. -/
private def middleCond (w : ℂ) : Prop := ¬(w.im = 0 ∧ (w.re ≤ 0 ∨ 1 ≤ w.re))

private theorem middleCond_ne {w : ℂ} (hw : middleCond w) : w ≠ 0 ∧ w ≠ 1 :=
  ⟨fun h => hw ⟨by simp [h], Or.inl (by simp [h])⟩, fun h => hw ⟨by simp [h], Or.inr (by simp [h])⟩⟩

private theorem middleCond_star {w : ℂ} (hw : middleCond w) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    middleCond ((1 - s) * (1/4 : ℂ) + s * w) := by
  rintro ⟨him, hre⟩
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul, add_zero,
    Complex.add_re, Complex.mul_re] at him hre
  norm_num at him hre
  rcases eq_or_lt_of_le hs0 with rfl | hs
  · rcases hre with h | h <;> norm_num at h
  · have hwim : w.im = 0 := by
      rcases him with h | h
      · exact absurd h hs.ne'
      · exact h
    have hwre : 0 < w.re ∧ w.re < 1 := by
      by_contra hc
      apply hw
      refine ⟨hwim, ?_⟩
      by_cases h0 : w.re ≤ 0
      · exact Or.inl h0
      · exact Or.inr (by
          by_contra h1
          exact hc ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩)
    rcases hre with h | h <;> nlinarith [hwre.1, hwre.2]

private def outerU : TopologicalSpace.Opens TwicePuncturedPlane :=
  ⟨{z | ¬(z.1.im = 0 ∧ 1 ≤ z.1.re)}, by
    have : IsClosed {z : TwicePuncturedPlane | z.1.im = 0 ∧ 1 ≤ z.1.re} :=
      (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val))
    exact this.isOpen_compl⟩

private def outerV : TopologicalSpace.Opens TwicePuncturedPlane :=
  ⟨{z | ¬(z.1.im = 0 ∧ z.1.re ≤ 0)}, by
    have : IsClosed {z : TwicePuncturedPlane | z.1.im = 0 ∧ z.1.re ≤ 0} :=
      (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const).inter
        (isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const)
    exact this.isOpen_compl⟩

private theorem mem_outer_inter {z : TwicePuncturedPlane} :
    z ∈ (outerU : Set TwicePuncturedPlane) ∩ outerV ↔ middleCond z.1 := by
  constructor
  · rintro ⟨hU, hV⟩ ⟨him, hre⟩
    rcases hre with h | h
    · exact hV ⟨him, h⟩
    · exact hU ⟨him, h⟩
  · intro h
    exact ⟨fun hU => h ⟨hU.1, Or.inr hU.2⟩, fun hV => h ⟨hV.1, Or.inl hV.2⟩⟩

private theorem middle_joined {z : TwicePuncturedPlane} (hz : middleCond z.1) :
    JoinedIn ((outerU : Set TwicePuncturedPlane) ∩ outerV) baseQuarter z := by
  let γ : Path baseQuarter z := planePath (fun s => (1 - (s : ℂ)) * (1/4 : ℂ) + s * z.1)
    (by fun_prop) (fun t => middleCond_ne (middleCond_star hz t t.2.1 t.2.2))
    (by simp [baseQuarter]) (by simp)
  exact ⟨γ, fun t => mem_outer_inter.2 (middleCond_star hz t t.2.1 t.2.2)⟩

/-- A vertical path from a point of an outer real ray into the middle region. -/
private theorem vertical_joined {z : TwicePuncturedPlane} (S : Set TwicePuncturedPlane)
    (hz : z.1.im = 0) (hzS : z ∈ S) (hS : ∀ w : TwicePuncturedPlane, w.1.im ≠ 0 → w ∈ S)
    (hmid : middleCond (z.1 + Complex.I)) :
    JoinedIn S z ⟨z.1 + Complex.I, middleCond_ne hmid⟩ := by
  have hne : ∀ t : unitInterval, z.1 + (t : ℂ) * Complex.I ≠ 0 ∧ z.1 + (t : ℂ) * Complex.I ≠ 1 := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · have : (t : ℝ) = 0 := h0.symm
      simp only [this, Complex.ofReal_zero, zero_mul, add_zero]
      exact z.2
    · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      · have := congrArg Complex.im h
        simp [hz] at this
        exact h0.ne' (by rw [this]; simp)
  let γ : Path z ⟨z.1 + Complex.I, middleCond_ne hmid⟩ :=
    planePath (fun s => z.1 + (s : ℂ) * Complex.I) (by fun_prop) hne (by simp) (by simp)
  refine ⟨γ, fun t => ?_⟩
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · have : γ t = z := by
      apply Subtype.ext
      change z.1 + ((t : ℝ) : ℂ) * Complex.I = z.1
      rw [← h0]
      simp
    rw [this]
    exact hzS
  · refine hS _ ?_
    change (z.1 + ((t : ℝ) : ℂ) * Complex.I).im ≠ 0
    simp [hz, h0.ne']

private theorem not_middle_re {y : TwicePuncturedPlane} (hy : ¬ middleCond y.1) :
    y.1.im = 0 ∧ (y.1.re < 0 ∨ 1 < y.1.re) := by
  unfold middleCond at hy
  push Not at hy
  refine ⟨hy.1, ?_⟩
  rcases hy.2 with h | h
  · rcases eq_or_lt_of_le h with h | h
    · exact absurd (Complex.ext (by simpa using h) (by simpa using hy.1)) y.2.1
    · exact Or.inl h
  · rcases eq_or_lt_of_le h with h | h
    · exact absurd (Complex.ext (by simpa using h.symm) (by simpa using hy.1)) y.2.2
    · exact Or.inr h

private theorem middle_up (y : TwicePuncturedPlane) (hy : y.1.im = 0) :
    middleCond (y.1 + Complex.I) := by
  rintro ⟨h, -⟩
  simp [hy] at h

private theorem outerU_pathConnected : IsPathConnected (outerU : Set TwicePuncturedPlane) := by
  refine ⟨baseQuarter, fun h => (by norm_num [baseQuarter] at h), fun {y} hy => ?_⟩
  by_cases hmid : middleCond y.1
  · exact (middle_joined hmid).mono Set.inter_subset_left
  · obtain ⟨him, hre⟩ := not_middle_re hmid
    have hv := vertical_joined (outerU : Set TwicePuncturedPlane) him hy
      (fun w hw h => hw h.1) (middle_up y him)
    exact ((middle_joined (middle_up y him)).mono Set.inter_subset_left).trans hv.symm

private theorem outerV_pathConnected : IsPathConnected (outerV : Set TwicePuncturedPlane) := by
  refine ⟨baseQuarter, fun h => (by norm_num [baseQuarter] at h), fun {y} hy => ?_⟩
  by_cases hmid : middleCond y.1
  · exact (middle_joined hmid).mono Set.inter_subset_right
  · obtain ⟨him, hre⟩ := not_middle_re hmid
    have hv := vertical_joined (outerV : Set TwicePuncturedPlane) him hy
      (fun w hw h => hw h.1) (middle_up y him)
    exact ((middle_joined (middle_up y him)).mono Set.inter_subset_right).trans hv.symm

private abbrev outerCover : FundamentalGroup.VanKampen.Cocone.TwoOpenCover TwicePuncturedPlane where
  U := outerU
  V := outerV
  cover := by
    refine Set.eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ outerU
    · exact Or.inl hz
    · right
      intro hV
      have hz' : z.1.im = 0 ∧ 1 ≤ z.1.re := not_not.1 hz
      linarith [hz'.2, hV.2]
  pathConnectedU := outerU_pathConnected
  pathConnectedV := outerV_pathConnected
  pathConnectedIntersection :=
    ⟨baseQuarter, mem_outer_inter.2 (by norm_num [middleCond, baseQuarter]),
      fun {y} hy => middle_joined (mem_outer_inter.1 hy)⟩
  base := baseQuarter
  baseU := fun h => by norm_num [baseQuarter] at h
  baseV := fun h => by norm_num [baseQuarter] at h

private theorem outer_overlap_simply :
    SimplyConnectedSpace outerCover.overlap := by
  change IsSimplyConnected ((outerU ⊓ outerV : TopologicalSpace.Opens TwicePuncturedPlane) :
    Set TwicePuncturedPlane)
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
  have himg : Subtype.val '' ((outerU ⊓ outerV : TopologicalSpace.Opens TwicePuncturedPlane) :
      Set TwicePuncturedPlane) = {w : ℂ | middleCond w} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_outer_inter.1 hz
    · intro hw
      exact ⟨⟨w, middleCond_ne hw⟩, mem_outer_inter.2 hw, rfl⟩
  rw [himg]
  have hstar : StarConvex ℝ (1/4 : ℂ) {w : ℂ | middleCond w} := by
    intro y hy a c ha hc hac
    have := middleCond_star hy c hc (by linarith)
    rw [show (1 - (c : ℂ)) = (a : ℂ) by rw [show a = 1 - c by linarith]; push_cast; ring] at this
    simpa [smul_eq_mul, Complex.real_smul] using this
  have := hstar.contractibleSpace ⟨(1/4 : ℂ), by norm_num [middleCond]⟩
  exact SimplyConnectedSpace.ofContractible _

/-- A path in the plane given by a formula on the unit interval. -/
private def cPath {a c : ℂ} (f : unitInterval → ℂ) (hf : Continuous f) (h0 : f 0 = a)
    (h1 : f 1 = c) : Path a c where
  toFun := f
  continuous_toFun := hf
  source' := h0
  target' := h1

private theorem exp_log_real {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Complex.exp ((Real.log r : ℂ) + θ * Complex.I) = r * Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

private theorem exp_trans {a b c : ℂ} {x y z : TwicePuncturedPlane} (g : TwicePuncturedPlane → ℂ)
    (Γ₁ : Path a b) (Γ₂ : Path b c) (γ₁ : Path x y) (γ₂ : Path y z)
    (h₁ : ∀ t, Complex.exp (Γ₁ t) = g (γ₁ t)) (h₂ : ∀ t, Complex.exp (Γ₂ t) = g (γ₂ t)) :
    ∀ t, Complex.exp ((Γ₁.trans Γ₂) t) = g ((γ₁.trans γ₂) t) := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

private theorem exp_symm {a b : ℂ} {x y : TwicePuncturedPlane} (g : TwicePuncturedPlane → ℂ)
    (Γ : Path a b) (γ : Path x y) (h : ∀ t, Complex.exp (Γ t) = g (γ t)) :
    ∀ t, Complex.exp (Γ.symm t) = g (γ.symm t) := fun t => by
  rw [Path.symm_apply, Path.symm_apply]
  exact h _

private def windU : C(outerCover.U, {z : ℂ // z ≠ 0}) :=
  ⟨fun z => ⟨z.1.1, z.1.2.1⟩, by fun_prop⟩
private def windV : C(outerCover.V, {z : ℂ // z ≠ 0}) :=
  ⟨fun z => ⟨z.1.1 - 1, sub_ne_zero.2 z.1.2.2⟩, by fun_prop⟩

private theorem windU_base : Complex.exp ((Real.log (1/4) : ℝ) : ℂ) = windU outerCover.baseUPoint := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  simp [windU, baseQuarter]

private theorem windV_base :
    Complex.exp (((Real.log (3/4) : ℝ) : ℂ) + Real.pi * Complex.I) = windV outerCover.baseVPoint := by
  rw [exp_log_real (by norm_num), exp_pi_I]
  simp [windV, baseQuarter]
  norm_num

private def rhoU : outerCover.UGroup →* FreeGroup (Fin 2) :=
  (zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of 0)).comp
    (windingHom windU outerCover.baseUPoint _ windU_base)
private def rhoV : outerCover.VGroup →* FreeGroup (Fin 2) :=
  (zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of 1)).comp
    (windingHom windV outerCover.baseVPoint _ windV_base)

private theorem rho_compatible : outerCover.Compatible rhoU rhoV := by
  have := outer_overlap_simply
  ext g
  rw [Subsingleton.elim g 1, map_one, map_one]

/-- The free coordinates of the fundamental group, from the van Kampen decomposition along the
two outer real rays. -/
private def rho : FundamentalGroup TwicePuncturedPlane baseQuarter →* FreeGroup (Fin 2) :=
  outerCover.lift rhoU rhoV rho_compatible

private theorem loop0_memU (t : unitInterval) : loop0 t ∈ outerCover.U := by
  rintro ⟨-, h⟩
  have hn : ‖(loop0 t).1‖ = 1/4 := by
    have := norm_circle 0 (1/4) (0 + 2 * Real.pi * t) (by norm_num)
    simpa [loop0, arcPath_apply] using this
  have := Complex.re_le_norm (loop0 t).1
  linarith

private theorem rho_meridian0 : rho meridian0 = FreeGroup.of 0 := by
  let γ := FundamentalGroup.VanKampen.Cocone.pathIn (S := outerCover.U) loop0
    outerCover.baseU outerCover.baseU loop0_memU
  have hγ : meridian0 = outerCover.inclusionHomU
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    change Path.Homotopic.Quotient.mk loop0 =
      Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)
    congr 1
  rw [hγ]
  have := DFunLike.congr_fun (outerCover.lift_comp_inclusionU rhoU rhoV rho_compatible)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [MonoidHom.comp_apply] at this
  rw [rho, this, rhoU, MonoidHom.comp_apply]
  let Γ : Path ((Real.log (1/4) : ℝ) : ℂ) (((Real.log (1/4) : ℝ) : ℂ) + 2 * Real.pi * Complex.I) :=
    cPath (fun t => ((Real.log (1/4) : ℝ) : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (by fun_prop) (by simp) (by simp)
  rw [windingHom_mk windU _ _ windU_base γ Γ (fun t => by
    change Complex.exp (((Real.log (1/4) : ℝ) : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
      (0 : ℝ) + ((1/4 : ℝ) : ℂ) * Complex.exp (((0 + 2 * Real.pi * t : ℝ)) * Complex.I)
    rw [exp_log_real (by norm_num), zero_add]
    simp)]
  simp

private def liftStart : ℂ := ((Real.log (3/4) : ℝ) : ℂ) + Real.pi * Complex.I
private def liftOne : ℂ := ((Real.log (1/4) : ℝ) : ℂ) + Real.pi * Complex.I
private def liftTwo : ℂ := ((Real.log (1/4) : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I

private def liftSeg : Path liftStart liftOne :=
  cPath (fun t => ((Real.log (3/4 - (t : ℝ)/2) : ℝ) : ℂ) + Real.pi * Complex.I)
    (by
      have : Continuous fun t : unitInterval => Real.log (3/4 - (t : ℝ)/2) :=
        Continuous.log (by fun_prop) (fun t => by have := t.2.2; linarith)
      fun_prop)
    (by simp [liftStart]) (by simp only [liftOne, Set.Icc.coe_one]; congr 3; norm_num)
private def liftLo : Path liftOne liftTwo :=
  cPath (fun t => ((Real.log (1/4) : ℝ) : ℂ) + ((Real.pi + Real.pi * t : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp [liftOne]) (by simp [liftTwo]; ring)
private def liftLoop : Path liftTwo (liftTwo + 2 * Real.pi * Complex.I) :=
  cPath (fun t => liftTwo + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
private def liftBack : Path (liftStart + 2 * Real.pi * Complex.I)
    (liftTwo + 2 * Real.pi * Complex.I) :=
  cPath (fun t => (liftSeg.trans liftLo) t + 2 * Real.pi * Complex.I) (by fun_prop) (by simp)
    (by simp)

private theorem exp_add_two_pi_I (z : ℂ) : Complex.exp (z + 2 * Real.pi * Complex.I) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem liftSeg_exp (t : unitInterval) :
    Complex.exp (liftSeg t) = (segMid t).1 - 1 := by
  have ht := t.2.2
  change Complex.exp (((Real.log (3/4 - (t : ℝ)/2) : ℝ) : ℂ) + Real.pi * Complex.I) =
    ((1/4 + (t : ℝ)/2 : ℝ) : ℂ) - 1
  rw [exp_log_real (by linarith), exp_pi_I]
  push_cast
  ring

private theorem liftLo_exp (t : unitInterval) : Complex.exp (liftLo t) = (lo1 t).1 - 1 := by
  change Complex.exp (((Real.log (1/4) : ℝ) : ℂ) + ((Real.pi + Real.pi * t : ℝ) : ℂ) * Complex.I) =
    ((1 : ℝ) : ℂ) + ((1/4 : ℝ) : ℂ) * Complex.exp (((Real.pi + Real.pi * t : ℝ)) * Complex.I) - 1
  rw [exp_log_real (by norm_num)]
  push_cast
  ring

private theorem liftLoop_exp (t : unitInterval) : Complex.exp (liftLoop t) = (loop1 t).1 - 1 := by
  change Complex.exp (liftTwo + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
    ((1 : ℝ) : ℂ) + ((1/4 : ℝ) : ℂ) * Complex.exp (((0 + 2 * Real.pi * t : ℝ)) * Complex.I) - 1
  rw [liftTwo, add_assoc, ← add_mul, ← Complex.ofReal_add, exp_log_real (by norm_num)]
  have := arc_eq_of_angle 0 (1/4) 1 (θ := 0 + 2 * Real.pi * t) (θ' := 2 * Real.pi + 2 * Real.pi * t)
    (by push_cast; ring)
  simp only [zero_add] at this
  rw [this]
  push_cast
  ring_nf

private theorem loopOne_memV (t : unitInterval) :
    ((tail1.trans loop1).trans tail1.symm) t ∈ outerCover.V := by
  have hseg : ∀ t, segMid t ∈ outerCover.V := fun t h => by
    have := t.2.1
    have hre : (segMid t).1.re = 1/4 + (t : ℝ)/2 := by simp [segMid, planePath_apply]
    linarith [h.2]
  have harc : ∀ θ : ℝ, 0 < ((1 : ℝ) + ((1/4 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)).re := fun θ => by
    rw [arc_re]
    nlinarith [Real.neg_one_le_cos θ]
  have hlo : ∀ t, lo1 t ∈ outerCover.V := fun t h => by
    have := harc (Real.pi + Real.pi * t)
    exact absurd (show ((1 : ℝ) + ((1/4 : ℝ) : ℂ) *
      Complex.exp (((Real.pi + Real.pi * t : ℝ)) * Complex.I)).re ≤ 0 from h.2) (not_le.2 this)
  have hloop : ∀ t, loop1 t ∈ outerCover.V := fun t h => by
    have := harc (0 + 2 * Real.pi * t)
    exact absurd (show ((1 : ℝ) + ((1/4 : ℝ) : ℂ) *
      Complex.exp (((0 + 2 * Real.pi * t : ℝ)) * Complex.I)).re ≤ 0 from h.2) (not_le.2 this)
  have htail : ∀ t, tail1 t ∈ outerCover.V := SimplyConnectedCover.trans_mem _ _ hseg hlo
  refine SimplyConnectedCover.trans_mem _ _ (SimplyConnectedCover.trans_mem _ _ htail hloop)
    (fun t => ?_) t
  rw [Path.symm_apply]
  exact htail _

private theorem rho_meridian1 : rho meridian1 = FreeGroup.of 1 := by
  let γ := FundamentalGroup.VanKampen.Cocone.pathIn (S := outerCover.V)
    ((tail1.trans loop1).trans tail1.symm) outerCover.baseV outerCover.baseV loopOne_memV
  have hγ : meridian1 = outerCover.inclusionHomV
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    change Path.Homotopic.Quotient.mk _ =
      Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)
    congr 1
  rw [hγ]
  have := DFunLike.congr_fun (outerCover.lift_comp_inclusionV rhoU rhoV rho_compatible)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [MonoidHom.comp_apply] at this
  rw [rho, this, rhoV, MonoidHom.comp_apply]
  let Γ : Path liftStart (liftStart + 2 * Real.pi * Complex.I) :=
    ((liftSeg.trans liftLo).trans liftLoop).trans liftBack.symm
  have hq : ∀ t, Complex.exp (liftBack t) = (tail1 t).1 - 1 := fun t => by
    change Complex.exp ((liftSeg.trans liftLo) t + 2 * Real.pi * Complex.I) = _
    rw [exp_add_two_pi_I]
    exact exp_trans (fun x => x.1 - 1) liftSeg liftLo segMid lo1 liftSeg_exp liftLo_exp t
  rw [windingHom_mk windV _ _ windV_base γ Γ (fun t =>
    exp_trans (fun x => x.1 - 1) _ _ _ _
      (exp_trans (fun x => x.1 - 1) _ _ _ _
        (exp_trans (fun x => x.1 - 1) _ _ _ _ liftSeg_exp liftLo_exp) liftLoop_exp)
      (exp_symm (fun x => x.1 - 1) _ _ hq) t)]
  simp

private theorem markHom_of0 : markHom (FreeGroup.of 0) = MulOpposite.op meridian0 := by
  rw [markHom, FreeGroup.lift_apply_of]
  rfl

private theorem markHom_of1 : markHom (FreeGroup.of 1) = MulOpposite.op meridian1 := by
  rw [markHom, FreeGroup.lift_apply_of]
  rfl

private theorem markHom_injective : Injective markHom := by
  let τ : TraversalGroup baseQuarter →* FreeGroup (Fin 2) :=
    { toFun := fun g => (rho g.unop)⁻¹
      map_one' := by
        change (rho 1)⁻¹ = 1
        rw [map_one, inv_one]
      map_mul' := fun g h => by
        change (rho (h.unop * g.unop))⁻¹ = _
        rw [map_mul, mul_inv_rev] }
  let σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift fun i => (FreeGroup.of i)⁻¹
  have hτ : τ.comp markHom = σ := by
    ext i
    fin_cases i
    · change (rho (markHom (FreeGroup.of 0)).unop)⁻¹ = σ (FreeGroup.of 0)
      rw [markHom_of0, MulOpposite.unop_op, rho_meridian0, FreeGroup.lift_apply_of]
    · change (rho (markHom (FreeGroup.of 1)).unop)⁻¹ = σ (FreeGroup.of 1)
      rw [markHom_of1, MulOpposite.unop_op, rho_meridian1, FreeGroup.lift_apply_of]
  have hσ : ∀ x, σ (σ x) = x := by
    have : σ.comp σ = MonoidHom.id _ := by
      ext i
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_inv, FreeGroup.lift_apply_of, inv_inv]
      rfl
    exact fun x => DFunLike.congr_fun this x
  intro x y h
  have : σ (τ (markHom x)) = σ (τ (markHom y)) := by rw [h]
  rw [← MonoidHom.comp_apply τ markHom, ← MonoidHom.comp_apply τ markHom, hτ, hσ, hσ] at this
  exact this


private theorem conj_mul_aux {x y : TwicePuncturedPlane} (a : Path.Homotopic.Quotient y x)
    (g h : Path.Homotopic.Quotient x x) :
    a.trans ((h.trans g).trans a.symm) = (a.trans (h.trans a.symm)).trans (a.trans (g.trans a.symm)) := by
  simp only [Path.Homotopic.Quotient.trans_assoc, FundamentalGroup.VanKampen.Cocone.PathClass.quotient_symm_trans_cancel]

/-- Conjugation by a path, on fundamental groups. -/
private def pathConj {x y : TwicePuncturedPlane} (σ : Path y x) :
    FundamentalGroup TwicePuncturedPlane x ≃* FundamentalGroup TwicePuncturedPlane y where
  toFun g := (Path.Homotopic.Quotient.mk σ).trans
    (Path.Homotopic.Quotient.trans g (Path.Homotopic.Quotient.mk σ).symm)
  invFun g := (Path.Homotopic.Quotient.mk σ).symm.trans
    (Path.Homotopic.Quotient.trans g (Path.Homotopic.Quotient.mk σ))
  left_inv g := by
    change Path.Homotopic.Quotient.trans _ _ = g
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  right_inv g := by
    change Path.Homotopic.Quotient.trans _ _ = g
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  map_mul' g h := conj_mul_aux _ _ _

private theorem pathConj_apply_mk {x y z : TwicePuncturedPlane} (σ : Path y x) (q : Path x z)
    (c : Path z z) :
    pathConj σ (Path.Homotopic.Quotient.mk ((q.trans c).trans q.symm)) =
      Path.Homotopic.Quotient.mk (((σ.trans q).trans c).trans (σ.trans q).symm) := by
  show (Path.Homotopic.Quotient.mk σ).trans ((Path.Homotopic.Quotient.mk ((q.trans c).trans q.symm)).trans
    (Path.Homotopic.Quotient.mk σ).symm) = _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, quotient_symm_trans',
    Path.Homotopic.Quotient.trans_assoc]

private theorem isPositiveMeridian_conj {x y : TwicePuncturedPlane} (σ : Path y x) (p : ℂ)
    (α : TraversalGroup x) (h : IsPositiveMeridian x p α) :
    IsPositiveMeridian y p (MulEquiv.op (pathConj σ) α) := by
  obtain ⟨r, hr0, hr1, z, hz, q, c, hc, hα⟩ := h
  refine ⟨r, hr0, hr1, z, hz, σ.trans q, c, hc, ?_⟩
  change pathConj σ α.unop = _
  rw [hα, pathConj_apply_mk]

private theorem isPositiveInfinityMeridian_conj {x y : TwicePuncturedPlane} (σ : Path y x)
    (α : TraversalGroup x) (h : IsPositiveInfinityMeridian x α) :
    IsPositiveInfinityMeridian y (MulEquiv.op (pathConj σ) α) := by
  obtain ⟨r, hr, z, hz, q, c, hc, hα⟩ := h
  refine ⟨r, hr, z, hz, σ.trans q, c, hc, ?_⟩
  change pathConj σ α.unop = _
  rw [hα, pathConj_apply_mk]

theorem pair_of_pants_marking (b : TwicePuncturedPlane) :
    ∃ e : FreeGroup (Fin 2) ≃* TraversalGroup b,
      IsPositiveMeridian b 0 (e (FreeGroup.of 0)) ∧
      IsPositiveMeridian b 1 (e (FreeGroup.of 1)) ∧
      IsPositiveInfinityMeridian b ((e (FreeGroup.of 0)*e (FreeGroup.of 1))⁻¹) := by
  let e₀ : FreeGroup (Fin 2) ≃* TraversalGroup baseQuarter :=
    MulEquiv.ofBijective markHom ⟨markHom_injective, markHom_surjective⟩
  have he₀ : ∀ x, e₀ x = markHom x := fun x => rfl
  have h0 : IsPositiveMeridian baseQuarter 0 (e₀ (FreeGroup.of 0)) := by
    refine ⟨1/4, by norm_num, by norm_num, baseQuarter, by simp [baseQuarter], Path.refl _, loop0,
      fun t => ?_, ?_⟩
    · change ((0 : ℝ) : ℂ) + ((1/4 : ℝ) : ℂ) * Complex.exp (((0 + 2 * Real.pi * t : ℝ)) * Complex.I) = _
      push_cast
      ring_nf
    · rw [he₀, markHom_of0, MulOpposite.unop_op, meridian0, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.refl_symm, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_refl]
  have h1 : IsPositiveMeridian baseQuarter 1 (e₀ (FreeGroup.of 1)) := by
    refine ⟨1/4, by norm_num, by norm_num, xRight, by simp [xRight]; norm_num, tail1, loop1,
      fun t => ?_, by rw [he₀, markHom_of1, MulOpposite.unop_op]; rfl⟩
    change ((1 : ℝ) : ℂ) + ((1/4 : ℝ) : ℂ) * Complex.exp (((0 + 2 * Real.pi * t : ℝ)) * Complex.I) = _
    push_cast
    ring_nf
  have hinf : IsPositiveInfinityMeridian baseQuarter
      ((e₀ (FreeGroup.of 0) * e₀ (FreeGroup.of 1))⁻¹) := by
    refine ⟨3, by norm_num, xFar, by simp [xFar], slitCover.pathU xFar xFar_mem.1, loopFar,
      fun t => ?_, ?_⟩
    · change ((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp (((0 + -(2 * Real.pi) * t : ℝ)) * Complex.I) = _
      push_cast
      ring_nf
    · rw [infinity_relation, he₀, he₀, markHom_of0,
        markHom_of1, MulOpposite.unop_inv, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
        FundamentalGroup.inv_def, FundamentalGroup.mul_def]
  have hb : ∃ σ : Path b baseQuarter, True := by
    rcases (slitCover.cover.symm ▸ Set.mem_univ b : b ∈ (slitCover.U : Set _) ∪ slitCover.V) with
      hb | hb
    · exact ⟨(slitCover.pathU b hb).symm, trivial⟩
    · exact ⟨(slitCover.pathV b hb).symm, trivial⟩
  obtain ⟨σ, -⟩ := hb
  refine ⟨e₀.trans (MulEquiv.op (pathConj σ)), isPositiveMeridian_conj σ 0 _ h0,
    isPositiveMeridian_conj σ 1 _ h1, ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← map_mul, ← map_inv]
  exact isPositiveInfinityMeridian_conj σ _ hinf

def traversalMap {B : Type s} {C : Type t} [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B,C)) (b : B) : TraversalGroup b →* TraversalGroup (f b) where
  toFun a := MulOpposite.op (Path.Homotopic.Quotient.map a.unop f)
  map_one' := by
    change MulOpposite.op (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (Path.refl b)) f) =
      MulOpposite.op (Path.Homotopic.Quotient.mk (Path.refl (f b)))
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  map_mul' a c := by
    change MulOpposite.op (Path.Homotopic.Quotient.map (a.unop.trans c.unop) f) =
      MulOpposite.op ((Path.Homotopic.Quotient.map a.unop f).trans (Path.Homotopic.Quotient.map c.unop f))
    congr 1
    induction a.unop using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction c.unop using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans]
theorem traversalMap_apply {B : Type s} {C : Type t} [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B,C)) (b : B) (a : TraversalGroup b) :
    (traversalMap f b a).unop = Path.Homotopic.Quotient.map a.unop f := rfl

end N45

section N46
variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
variable [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [SimplyConnectedSpace S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S] [FaithfulSMul G S]

/-- The punctured disc of radius `1/2` about a puncture of the twice-punctured plane. -/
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

/-- Van Kampen, kernel half: a loop of `U` which is trivial in `U ∪ V` lies in the normal closure
of the loops of `U ∩ V`. -/
private theorem vanKampen_kernel {X : Type*} [TopologicalSpace X]
    (D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover X) :
    D.inclusionHomU.ker ≤ Subgroup.normalClosure (Set.range D.overlapHomU) := by
  set N := Subgroup.normalClosure (Set.range D.overlapHomU)
  let fU : D.UGroup →* D.UGroup ⧸ N := QuotientGroup.mk' N
  let fV : D.VGroup →* D.UGroup ⧸ N := 1
  have hc : D.Compatible fU fV := by
    ext g
    change (QuotientGroup.mk' N) (D.overlapHomU g) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨g, rfl⟩
  intro g hg
  have h := DFunLike.congr_fun (D.lift_comp_inclusionU fU fV hc) g
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one] at h
  exact (QuotientGroup.eq_one_iff g).1 h.symm

/-- Van Kampen, surjectivity half, when the second open set is simply connected. -/
private theorem vanKampen_surjective {X : Type*} [TopologicalSpace X]
    (D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover X) (hV : SimplyConnectedSpace D.V) :
    Function.Surjective D.inclusionHomU :=
  D.inclusionHomU_surjective_of_overlapHomV_surjective fun g =>
    ⟨1, by rw [map_one]; exact Subsingleton.elim _ _⟩

/-- The complement of the deleted points together with finitely many of them. -/
private def zSet {Y : Type*} [TopologicalSpace Y] (O : TopologicalSpace.Opens Y)
    (W : Y → TopologicalSpace.Opens Y) (F : Finset Y) : TopologicalSpace.Opens Y :=
  ⟨(O : Set Y) ∪ ⋃ f ∈ F, ⋃ (_ : f ∉ O), (W f : Set Y),
    O.isOpen.union (isOpen_biUnion fun f _ => isOpen_iUnion fun _ => (W f).isOpen)⟩

private theorem mem_zSet {Y : Type*} [TopologicalSpace Y] {O : TopologicalSpace.Opens Y}
    {W : Y → TopologicalSpace.Opens Y} (hWc : ∀ d, d ∉ O → d ∈ W d)
    (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O) {F : Finset Y} {s : Y} :
    s ∈ zSet O W F ↔ s ∈ O ∨ (s ∈ F ∧ s ∉ O) := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨f, hf, h⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨hfO, h⟩ := Set.mem_iUnion.1 h
      by_cases hsf : s = f
      · subst hsf
        exact Or.inr ⟨hf, hfO⟩
      · exact Or.inl (hWO f hfO s h hsf)
  · rintro (h | ⟨hF, hO⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨s, hF, Set.mem_iUnion.2 ⟨hO, hWc s hO⟩⟩)

private theorem zSet_pathConnected {Y : Type*} [TopologicalSpace Y] {O : TopologicalSpace.Opens Y}
    [PathConnectedSpace O] {W : Y → TopologicalSpace.Opens Y} (hWc : ∀ d, d ∉ O → d ∈ W d)
    (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O)
    (hWs : ∀ d, d ∉ O → SimplyConnectedSpace (W d))
    (hWp : ∀ d, d ∉ O → IsPathConnected ((W d : Set Y) \ {d})) (F : Finset Y) :
    IsPathConnected (zSet O W F : Set Y) := by
  have hO : IsPathConnected (O : Set Y) := by
    rw [isPathConnected_iff_pathConnectedSpace]
    infer_instance
  obtain ⟨o, ho, hoj⟩ := hO
  refine ⟨o, Or.inl ho, fun {y} hy => ?_⟩
  rcases (mem_zSet hWc hWO).1 hy with hyO | ⟨hyF, hyO⟩
  · exact (hoj hyO).mono Set.subset_union_left
  · have hW : IsPathConnected (W y : Set Y) := by
      have := hWs y hyO
      rw [isPathConnected_iff_pathConnectedSpace]
      infer_instance
    obtain ⟨w, hw, hwy⟩ := (hWp y hyO).nonempty
    have hwO : w ∈ O := hWO y hyO w hw hwy
    have hsub : (W y : Set Y) ⊆ zSet O W F := fun v hv => (mem_zSet hWc hWO).2 (by
      by_cases hvy : v = y
      · subst hvy
        exact Or.inr ⟨hyF, hyO⟩
      · exact Or.inl (hWO y hyO v hv hvy))
    exact ((hoj hwO).mono Set.subset_union_left).trans
      ((hW.joinedIn w hw y (hWc y hyO)).mono hsub)

/-- The inclusion of the complement of the deleted points into a filling. -/
private def zIncl {Y : Type*} [TopologicalSpace Y] (O : TopologicalSpace.Opens Y)
    (W : Y → TopologicalSpace.Opens Y) (F : Finset Y) : C(O, zSet O W F) :=
  ⟨fun o => ⟨o.1, Or.inl o.2⟩, by fun_prop⟩

private theorem basepointChange_mk {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (p : Path x₀ x₁)
    (γ : Path x₀ x₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk (p.symm.trans (γ.trans p)) := rfl

/-- Filling one more deleted point: van Kampen for the filling minus that point and a disc. -/
private theorem fill_point {Y : Type*} [TopologicalSpace Y] [T2Space Y] [DecidableEq Y]
    {O : TopologicalSpace.Opens Y} [PathConnectedSpace O] {W : Y → TopologicalSpace.Opens Y}
    (hWc : ∀ d, d ∉ O → d ∈ W d) (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O)
    (hWs : ∀ d, d ∉ O → SimplyConnectedSpace (W d))
    (hWp : ∀ d, d ∉ O → IsPathConnected ((W d : Set Y) \ {d}))
    (x : O) (F : Finset Y) (d : Y) (hd : d ∉ O) (hdF : d ∉ F)
    (NL : Subgroup (FundamentalGroup O x)) [NL.Normal]
    (hgen : ∀ (y : O), (y : Y) ∈ W d → ∀ (τ : Path x y) (ℓ : Path y y), (∀ t, (ℓ t : Y) ∈ W d) →
      (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm) : FundamentalGroup O x) ∈ NL)
    (IH₁ : ∀ γ, FundamentalGroup.map (zIncl O W F) x γ = 1 → γ ∈ NL)
    (IH₂ : Function.Surjective (FundamentalGroup.map (zIncl O W F) x)) :
    (∀ γ, FundamentalGroup.map (zIncl O W (insert d F)) x γ = 1 → γ ∈ NL) ∧
      Function.Surjective (FundamentalGroup.map (zIncl O W (insert d F)) x) := by
  classical
  set Z := zSet O W F
  set Z' := zSet O W (insert d F)
  have memZ : ∀ s, s ∈ Z ↔ s ∈ O ∨ (s ∈ F ∧ s ∉ O) := fun s => mem_zSet hWc hWO
  have memZ' : ∀ s, s ∈ Z' ↔ s ∈ O ∨ (s ∈ insert d F ∧ s ∉ O) := fun s => mem_zSet hWc hWO
  have hZd : ∀ s ∈ Z, s ≠ d := by
    intro s hs hsd
    subst hsd
    rcases (memZ s).1 hs with h | ⟨h, -⟩
    · exact hd h
    · exact hdF h
  let k : C(Z, Z') := ⟨fun z => ⟨z.1, (memZ' z.1).2 (by
      rcases (memZ z.1).1 z.2 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨Finset.mem_insert_of_mem h, h'⟩)⟩, by fun_prop⟩
  have hk : k.comp (zIncl O W F) = zIncl O W (insert d F) := rfl
  have hWZ' : ∀ w ∈ W d, w ∈ Z' := fun w hw => (memZ' w).2 (by
    by_cases hwd : w = d
    · subst hwd
      exact Or.inr ⟨Finset.mem_insert_self _ _, hd⟩
    · exact Or.inl (hWO d hd w hw hwd))
  obtain ⟨z₀, hz₀W, hz₀d⟩ := (hWp d hd).nonempty
  have hz₀O : z₀ ∈ O := hWO d hd z₀ hz₀W hz₀d
  let zo : O := ⟨z₀, hz₀O⟩
  let τ₀ : Path x zo := PathConnectedSpace.somePath x zo
  let U' : TopologicalSpace.Opens Z' :=
    ⟨{y | y.1 ≠ d}, isOpen_ne_fun continuous_subtype_val continuous_const⟩
  let V' : TopologicalSpace.Opens Z' := ⟨{y | y.1 ∈ W d}, (W d).isOpen.preimage continuous_subtype_val⟩
  have himU : Subtype.val '' (U' : Set Z') = (Z : Set Y) := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (memZ' y.1).1 y.2 with h | ⟨h, h'⟩
      · exact (memZ _).2 (Or.inl h)
      · rcases Finset.mem_insert.1 h with h | h
        · exact absurd h hy
        · exact (memZ _).2 (Or.inr ⟨h, h'⟩)
    · intro hs
      exact ⟨⟨s, (k ⟨s, hs⟩).2⟩, hZd s hs, rfl⟩
  have himV : Subtype.val '' (V' : Set Z') = (W d : Set Y) := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hs
      exact ⟨⟨s, hWZ' s hs⟩, hs, rfl⟩
  have himUV : Subtype.val '' ((U' : Set Z') ∩ V') = (W d : Set Y) \ {d} := by
    ext s
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2, hy1⟩
    · rintro ⟨hs, hsd⟩
      exact ⟨⟨s, hWZ' s hs⟩, ⟨hsd, hs⟩, rfl⟩
  have hind : Topology.IsInducing (Subtype.val : Z' → Y) := Topology.IsInducing.subtypeVal
  let D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover Z' :=
    { U := U'
      V := V'
      cover := by
        refine Set.eq_univ_of_forall fun y => ?_
        by_cases hy : y.1 = d
        · right
          change y.1 ∈ W d
          rw [hy]
          exact hWc d hd
        · exact Or.inl hy
      pathConnectedU := by
        rw [hind.isPathConnected_iff, himU]
        exact zSet_pathConnected hWc hWO hWs hWp F
      pathConnectedV := by
        rw [hind.isPathConnected_iff, himV, isPathConnected_iff_pathConnectedSpace]
        have := hWs d hd
        infer_instance
      pathConnectedIntersection := by
        rw [hind.isPathConnected_iff, himUV]
        exact hWp d hd
      base := k (zIncl O W F zo)
      baseU := hz₀d
      baseV := hz₀W }
  have hVsimply : SimplyConnectedSpace D.V := by
    have := hWs d hd
    let e : D.V ≃ₜ W d :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        invFun := fun w => ⟨⟨w.1, hWZ' w.1 w.2⟩, w.2⟩
        left_inv := fun v => rfl
        right_inv := fun w => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.toHomotopyEquiv.simplyConnectedSpace
  let eU : Z ≃ₜ D.U :=
    { toFun := fun z => ⟨k z, hZd z.1 z.2⟩
      invFun := fun u => ⟨u.1.1, by
        have : u.1.1 ∈ Subtype.val '' (U' : Set Z') := ⟨u.1, u.2, rfl⟩
        rw [himU] at this
        exact this⟩
      left_inv := fun z => rfl
      right_inv := fun u => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eUm : FundamentalGroup Z (zIncl O W F zo) →* D.UGroup :=
    FundamentalGroup.map (⟨eU, eU.continuous⟩ : C(Z, D.U)) (zIncl O W F zo)
  let eUs : D.UGroup →* FundamentalGroup Z (zIncl O W F zo) :=
    FundamentalGroup.map (⟨eU.symm, eU.symm.continuous⟩ : C(D.U, Z)) D.baseUPoint
  have heUs : ∀ g, eUs (eUm g) = g := by
    intro g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  have heUm : ∀ g, eUm (eUs g) = g := by
    intro g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  -- the map `k` on fundamental groups at the disc base point
  have hkU : ∀ g : FundamentalGroup Z (zIncl O W F zo),
      D.inclusionHomU (eUm g) = FundamentalGroup.map k _ g := by
    intro g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  -- functoriality of the two inclusions
  have hcomp : ∀ γ : FundamentalGroup O x,
      FundamentalGroup.map k _ (FundamentalGroup.map (zIncl O W F) x γ) =
        FundamentalGroup.map (zIncl O W (insert d F)) x γ := by
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  set τ₀' : Path (zIncl O W F x) (zIncl O W F zo) := τ₀.map (zIncl O W F).continuous
  set c₁ := FundamentalGroup.fundamentalGroupMulEquivOfPath τ₀'
  -- surjectivity of `k` at the disc base point, then everywhere
  have hksurj₀ : Function.Surjective (FundamentalGroup.map k (zIncl O W F zo)) := by
    intro g
    obtain ⟨u, hu⟩ := vanKampen_surjective D hVsimply g
    refine ⟨eUs u, ?_⟩
    rw [← hkU, heUm]
    exact hu
  have hksurj : Function.Surjective (FundamentalGroup.map k (zIncl O W F x)) :=
    FundamentalGroup.map_surjective_at_of_path k τ₀'.symm hksurj₀
  refine ⟨fun γ hγ => ?_, fun g => ?_⟩
  · set γ' := FundamentalGroup.map (zIncl O W F) x γ
    have hγ' : FundamentalGroup.map k _ γ' = 1 := by rw [hcomp]; exact hγ
    have hγ'' : FundamentalGroup.map k _ (c₁ γ') = 1 := by
      rw [← FundamentalGroup.basepointChange_naturality_apply, hγ', map_one]
    have hδ : eUm (c₁ γ') ∈ Subgroup.normalClosure (Set.range D.overlapHomU) := by
      refine vanKampen_kernel D ?_
      rw [MonoidHom.mem_ker, hkU]
      exact hγ''
    have hφsurj : Function.Surjective eUs := fun g => ⟨eUm g, heUs g⟩
    let ψ : FundamentalGroup O x →* FundamentalGroup Z (zIncl O W F zo) :=
      c₁.toMonoidHom.comp (FundamentalGroup.map (zIncl O W F) x)
    have hψsurj : Function.Surjective ψ := c₁.surjective.comp IH₂
    have hMnormal : (NL.map ψ).Normal := Subgroup.Normal.map inferInstance ψ hψsurj
    have hgenM : Subgroup.normalClosure (eUs '' Set.range D.overlapHomU) ≤ NL.map ψ := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      induction g using Path.Homotopic.Quotient.ind with | mk ℓ'' => ?_
      let ℓ : Path zo zo :=
        { toFun := fun t => ⟨(ℓ'' t).1.1, hWO d hd _ (ℓ'' t).2.2 (ℓ'' t).2.1⟩
          continuous_toFun := by fun_prop
          source' := by
            apply Subtype.ext
            change (ℓ'' 0).1.1 = z₀
            rw [ℓ''.source]
            rfl
          target' := by
            apply Subtype.ext
            change (ℓ'' 1).1.1 = z₀
            rw [ℓ''.target]
            rfl }
      refine ⟨_, hgen zo hz₀W τ₀ ℓ fun t => (ℓ'' t).2.2, ?_⟩
      show Path.Homotopic.Quotient.mk ((τ₀.map (zIncl O W F).continuous).symm.trans
          ((((τ₀.trans ℓ).trans τ₀.symm).map (zIncl O W F).continuous).trans
            (τ₀.map (zIncl O W F).continuous))) =
        Path.Homotopic.Quotient.mk (ℓ.map (zIncl O W F).continuous)
      have hs : Path.Homotopic.Quotient.mk (τ₀.symm.map (zIncl O W F).continuous) =
          (Path.Homotopic.Quotient.mk (τ₀.map (zIncl O W F).continuous)).symm := rfl
      rw [Path.map_trans, Path.map_trans]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hs,
        Path.Homotopic.Quotient.trans_assoc,
        FundamentalGroup.VanKampen.Cocone.PathClass.quotient_symm_trans_cancel,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    have hmem : c₁ γ' ∈ NL.map ψ := by
      rw [← heUs (c₁ γ')]
      have := Subgroup.mem_map_of_mem eUs hδ
      rw [Subgroup.map_normalClosure _ eUs hφsurj] at this
      exact hgenM this
    obtain ⟨κ, hκ, hκψ⟩ := hmem
    have hγκ : FundamentalGroup.map (zIncl O W F) x (γ * κ⁻¹) = 1 := by
      have : FundamentalGroup.map (zIncl O W F) x κ = γ' := c₁.injective hκψ
      rw [map_mul, map_inv, this, mul_inv_cancel]
    have := NL.mul_mem (IH₁ _ hγκ) hκ
    rwa [inv_mul_cancel_right] at this
  · obtain ⟨g', rfl⟩ := hksurj g
    obtain ⟨γ, rfl⟩ := IH₂ g'
    exact ⟨γ, (hcomp γ).symm⟩

/-- Loops of the complement of the deleted points which are trivial in the surface lie in every
normal subgroup containing the conjugated loops of the punctured discs about the deleted points. -/
private theorem loops_normally_generated {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {O : TopologicalSpace.Opens Y} [PathConnectedSpace O] {W : Y → TopologicalSpace.Opens Y}
    (hWc : ∀ d, d ∉ O → d ∈ W d) (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O)
    (hWs : ∀ d, d ∉ O → SimplyConnectedSpace (W d))
    (hWp : ∀ d, d ∉ O → IsPathConnected ((W d : Set Y) \ {d}))
    (x : O) (NL : Subgroup (FundamentalGroup O x)) [NL.Normal]
    (hgen : ∀ d, d ∉ O → ∀ (y : O), (y : Y) ∈ W d → ∀ (τ : Path x y) (ℓ : Path y y),
      (∀ t, (ℓ t : Y) ∈ W d) →
        (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm) : FundamentalGroup O x) ∈ NL)
    (γ : FundamentalGroup O x)
    (hγ : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(O, Y)) x γ = 1) :
    γ ∈ NL := by
  classical
  have key : ∀ F : Finset Y, (∀ f ∈ F, f ∉ O) →
      (∀ γ, FundamentalGroup.map (zIncl O W F) x γ = 1 → γ ∈ NL) ∧
        Function.Surjective (FundamentalGroup.map (zIncl O W F) x) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      let r : C(zSet O W ∅, O) := ⟨fun z => ⟨z.1, ((mem_zSet hWc hWO).1 z.2).resolve_right
        (by simp)⟩, by fun_prop⟩
      have hr : ∀ γ, FundamentalGroup.map r _ (FundamentalGroup.map (zIncl O W ∅) x γ) = γ := by
        intro γ
        induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
      have hr' : ∀ g, FundamentalGroup.map (zIncl O W ∅) x (FundamentalGroup.map r _ g) = g := by
        intro g
        induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
      refine ⟨fun γ h => ?_, fun g => ⟨_, hr' g⟩⟩
      rw [← hr γ, h, map_one]
      exact NL.one_mem
    | insert d F hdF ih =>
      intro hF
      have ih' := ih fun f hf => hF f (Finset.mem_insert_of_mem hf)
      exact fill_point hWc hWO hWs hWp x F d (hF d (Finset.mem_insert_self _ _)) hdF NL
        (hgen d (hF d (Finset.mem_insert_self _ _))) ih'.1 ih'.2
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  have hhom : Path.Homotopic (p.map continuous_subtype_val) (Path.refl (x : Y)) :=
    Path.Homotopic.Quotient.eq.1 hγ
  obtain ⟨H⟩ := hhom
  let Uc : Y → Set Y := fun i => if i ∈ O then (O : Set Y) else (W i : Set Y)
  have hUc : ∀ i, IsOpen (Uc i) := fun i => by
    by_cases hi : i ∈ O
    · simp only [Uc, if_pos hi]
      exact O.isOpen
    · simp only [Uc, if_neg hi]
      exact (W i).isOpen
  have hK : IsCompact (Set.range H) := isCompact_range H.continuous
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Uc hUc (fun k _ => Set.mem_iUnion.2 ⟨k, by
    by_cases hk : k ∈ O
    · simp only [Uc, if_pos hk]
      exact hk
    · simp only [Uc, if_neg hk]
      exact hWc k hk⟩)
  set F := t.filter (· ∉ O)
  have hFO : ∀ f ∈ F, f ∉ O := fun f hf => (Finset.mem_filter.1 hf).2
  have hKZ : ∀ s ∈ Set.range H, s ∈ zSet O W F := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.1 (ht hs)
    by_cases hiO : i ∈ O
    · simp only [Uc, if_pos hiO] at hsi
      exact Or.inl hsi
    · simp only [Uc, if_neg hiO] at hsi
      refine (mem_zSet hWc hWO).2 ?_
      by_cases hsI : s = i
      · subst hsI
        exact Or.inr ⟨Finset.mem_filter.2 ⟨hi, hiO⟩, hiO⟩
      · exact Or.inl (hWO i hiO s hsi hsI)
  have hH' : Path.Homotopic (p.map (zIncl O W F).continuous) (Path.refl (zIncl O W F x)) :=
    ⟨{ toFun := fun st => ⟨H st, hKZ _ ⟨st, rfl⟩⟩
       continuous_toFun := H.continuous.subtype_mk _
       map_zero_left := fun t => Subtype.ext (H.apply_zero t)
       map_one_left := fun t => Subtype.ext (H.apply_one t)
       prop' := fun t u hu => Subtype.ext (H.prop' t u hu) }⟩
  refine (key F hFO).1 _ ?_
  change Path.Homotopic.Quotient.mk (p.map (zIncl O W F).continuous) = _
  exact Path.Homotopic.Quotient.eq.2 hH'

/-- The deck element of a conjugated loop is that of the loop at the transported lift. -/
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

/-- A lift of a loop inside the projection of a translation-stable open set stays in it. -/
private theorem lift_stays {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*}
    [Group H] [MulAction H E] {p : E → X} (hp : IsQuotientCoveringMap p H) (W : Set E)
    (hWo : IsOpen W) (hst : ∀ g : H, ((fun w => g • w) '' W ∩ W).Nonempty → ∀ w ∈ W, g • w ∈ W)
    {x : X} (γ : Path x x) (hγ : ∀ t, γ t ∈ p '' W) (e : p ⁻¹' {x}) (he : e.1 ∈ W) :
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e).1 ∈ W := by
  set L := hp.isCoveringMap.liftPath γ e.1 (γ.source.trans e.2.symm)
  have hL : ∀ t, p (L t) = γ t := fun t =>
    congrFun (hp.isCoveringMap.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) t
  have hT : IsClopen {t | L t ∈ W} := by
    refine ⟨?_, hWo.preimage L.continuous⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨w, hw, hpw⟩ := hγ t
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 ((hL t).trans hpw.symm)
    have : ContinuousConstSMul H E := hp.toContinuousConstSMul
    have hgo : IsOpen ((fun w => g • w) '' W) := isOpenMap_smul g W hWo
    refine Filter.mem_of_superset ((hgo.preimage L.continuous).mem_nhds ⟨w, hw, hg⟩)
      fun s hs hsW => ht ?_
    change L t ∈ W
    rw [← hg]
    exact hst g ⟨L s, hs, hsW⟩ w hw
  have h0 : (0 : unitInterval) ∈ {t | L t ∈ W} := by
    change L 0 ∈ W
    rw [hp.isCoveringMap.liftPath_zero]
    exact he
  have := hT.eq_univ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ {t | L t ∈ W} := by rw [this]; exact Set.mem_univ _
  exact h1

/-- Winding numbers are invariant under conjugation by paths. -/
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

/-- In the twice-punctured plane, a loop in the punctured disc about a puncture is, up to
conjugation, a power of any round positive meridian about that puncture. -/
private theorem pdisc_loop_conj {c : ℂ} (hc : c = 0 ∨ c = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2)
    {b z : TwicePuncturedPlane} (q₀ : Path b z) (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    {p₀ : TwicePuncturedPlane} (Q : Path b p₀) (γ : Path p₀ p₀) (hγ : ∀ t, γ t ∈ pDisc c) :
    ∃ (g : FundamentalGroup TwicePuncturedPlane b) (w : ℤ),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q.trans γ).trans Q.symm)) =
        g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm)) ^ w *
          g⁻¹ := by
  have hCmem : ∀ t, C t ∈ pDisc c := fun t => by
    change ‖(C t).1 - c‖ < 1/2
    rw [hC t, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr
  have hp₀ : p₀ ∈ pDisc c := γ.source ▸ hγ 0
  have hz' : z ∈ pDisc c := C.source ▸ hCmem 0
  have := pDisc_pathConnected hc
  let ι : C(pDisc c, TwicePuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let γ' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) γ
    hp₀ hp₀ hγ
  let C' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C
    hz' hz' hCmem
  let σ' : Path (⟨p₀, hp₀⟩ : pDisc c) ⟨z, hz'⟩ := PathConnectedSpace.somePath _ _
  have hβ : pDiscWind hc ⟨p₀, hp₀⟩
      (Path.Homotopic.Quotient.mk ((σ'.trans C').trans σ'.symm)) = Multiplicative.ofAdd 1 :=
    (windingHom_conj (pDiscCoord hc) _ _ (Complex.exp_log (pDisc_ne hc ⟨p₀, hp₀⟩))
      (Complex.exp_log (pDisc_ne hc ⟨z, hz'⟩)) σ' C').trans (pDisc_circle_wind hc hr0 ⟨z, hz'⟩ C' hC)
  have hpow := pDisc_eq_pow hc ⟨p₀, hp₀⟩ (Path.Homotopic.Quotient.mk γ') _ hβ
  set w := Multiplicative.toAdd (pDiscWind hc ⟨p₀, hp₀⟩ (Path.Homotopic.Quotient.mk γ'))
  set σT := σ'.map ι.continuous
  have e1 : FundamentalGroup.map ι ⟨p₀, hp₀⟩ (Path.Homotopic.Quotient.mk γ') =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := rfl
  have e2 : FundamentalGroup.map ι ⟨p₀, hp₀⟩
      (Path.Homotopic.Quotient.mk ((σ'.trans C').trans σ'.symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)) := by
    change Path.Homotopic.Quotient.mk (((σ'.trans C').trans σ'.symm).map ι.continuous) = _
    rw [Path.map_trans, Path.map_trans]
    rfl
  have hpowT : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)) ^ w := by
    rw [← e1, hpow, map_zpow, e2]
  set cQ := FundamentalGroup.fundamentalGroupMulEquivOfPath Q.symm
  have hQ : ∀ δ : Path p₀ p₀, cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q.trans δ).trans Q.symm)) := by
    intro δ
    rw [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, basepointChange_mk, Path.symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  set g : FundamentalGroup TwicePuncturedPlane b :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q₀.trans σT.symm).trans Q.symm))
  have hconj : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Q.trans ((σT.trans C).trans σT.symm)).trans Q.symm)) =
      g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm)) * g⁻¹ := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
    simp only [g, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      quotient_symm_trans', quotient_symm_symm', Path.Homotopic.Quotient.trans_assoc,
      FundamentalGroup.VanKampen.Cocone.PathClass.quotient_symm_trans_cancel]
  refine ⟨g, w, ?_⟩
  calc FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q.trans γ).trans Q.symm))
      = cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := (hQ γ).symm
    _ = cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)) ^ w) := by
        rw [hpowT]
    _ = (cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)))) ^ w :=
        map_zpow _ _ _
    _ = _ := by rw [hQ, hconj, conj_zpow]

private theorem circle_mem {c : ℂ} (hc : c = 0 ∨ c = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2) (θ : ℝ) :
    c + ρ * Complex.exp (θ * Complex.I) ≠ 0 ∧ c + ρ * Complex.exp (θ * Complex.I) ≠ 1 := by
  have hn : ‖ρ * Complex.exp (θ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  rcases hc with rfl | rfl
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [zero_add] at h
      rw [h, norm_zero] at hn
      linarith
    · rw [zero_add] at h
      rw [h, norm_one] at hn
      linarith
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have : ρ * Complex.exp (θ * Complex.I) = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hn
      linarith
    · have : ρ * Complex.exp (θ * Complex.I) = 0 := by linear_combination h
      rw [this, norm_zero] at hn
      linarith

/-- The positive round circle of radius `ρ < 1/2` about a puncture. -/
private def circlePath {c : ℂ} (hc : c = 0 ∨ c = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2) :
    Path (⟨c + ρ, by simpa using circle_mem hc hρ0 hρ 0⟩ : TwicePuncturedPlane)
      ⟨c + ρ, by simpa using circle_mem hc hρ0 hρ 0⟩ :=
  planePath (fun t => c + ρ * Complex.exp (((2 * Real.pi * t : ℝ)) * Complex.I)) (by fun_prop)
    (fun t => circle_mem hc hρ0 hρ _) (by simp) (by simp)

private theorem circlePath_apply {c : ℂ} (hc : c = 0 ∨ c = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2)
    (t : unitInterval) :
    (circlePath hc hρ0 hρ t).1 = c + ρ * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by
  change c + ρ * Complex.exp (((2 * Real.pi * t : ℝ)) * Complex.I) = _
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

/-- Two positive round circles about the same puncture are conjugate. -/
private theorem circles_conj {c : ℂ} (hc : c = 0 ∨ c = 1) {r r₁ : ℝ} (hr0 : 0 < r) (hr : r < 1/2)
    (hr₁0 : 0 < r₁) (hr₁ : r₁ < 1/2) {z z₁ : TwicePuncturedPlane} (C : Path z z) (C₁ : Path z₁ z₁)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    (hC₁ : ∀ t : unitInterval, (C₁ t).1 = c + r₁ * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) :
    ∃ σ : Path z z₁, Path.Homotopic.Quotient.mk C = Path.Homotopic.Quotient.mk ((σ.trans C₁).trans σ.symm) := by
  have hCm := circle_in_pDisc hr0 hr C hC
  have hC₁m := circle_in_pDisc hr₁0 hr₁ C₁ hC₁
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
      (Complex.exp_log (pDisc_ne hc ⟨z₁, hz₁⟩)) σ' C₁').trans
        (pDisc_circle_wind hc hr₁0 ⟨z₁, hz₁⟩ C₁' hC₁)
  have hpow := pDisc_eq_pow hc ⟨z, hz⟩ (Path.Homotopic.Quotient.mk C') _ hβ
  rw [hα, toAdd_ofAdd, zpow_one] at hpow
  refine ⟨σ'.map ι.continuous, ?_⟩
  have := congrArg (FundamentalGroup.map ι ⟨z, hz⟩) hpow
  change Path.Homotopic.Quotient.mk (C'.map ι.continuous) =
    Path.Homotopic.Quotient.mk (((σ'.trans C₁').trans σ'.symm).map ι.continuous) at this
  rw [Path.map_trans, Path.map_trans] at this
  exact this

/-- Deck elements are unchanged by composing the covering with a homeomorphism of the base. -/
private theorem deck_homeomorph_comp {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] {H : Type*} [Group H] [MulAction H E] {p : E → X}
    (hp : IsQuotientCoveringMap p H) (h : X ≃ₜ Y) (o : E) (γ : FundamentalGroup X (p o)) :
    (hp.homeomorph_comp h).fundamentalGroupToMulOpposite (⟨o, rfl⟩ : (h ∘ p) ⁻¹' {h (p o)})
      (FundamentalGroup.map ⟨h, h.continuous⟩ (p o) γ) =
      hp.fundamentalGroupToMulOpposite (⟨o, rfl⟩ : p ⁻¹' {p o}) γ := by
  set hP := hp.homeomorph_comp h
  rw [hP.fundamentalGroupToMulOpposite_apply_eq_Iff, hp.unop_fundamentalGroupToMulOpposite_smul]
  induction γ using Path.Homotopic.Quotient.ind with | mk γ₀ => ?_
  have hL : hP.isCoveringMap.liftPath ((γ₀.map h.continuous : Path (h (p o)) (h (p o))) :
      C(unitInterval, Y)) o (by simp) =
      hp.isCoveringMap.liftPath γ₀ o (by simp) := by
    symm
    refine (hP.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · change h (p (hp.isCoveringMap.liftPath γ₀ o _ t)) = h (γ₀ t)
      rw [← Function.comp_apply (f := p), hp.isCoveringMap.liftPath_lifts]
      rfl
    · exact hp.isCoveringMap.liftPath_zero _ _ _
  change hp.isCoveringMap.liftPath γ₀ o _ 1 = hP.isCoveringMap.liftPath _ o _ 1
  rw [hL]

/-- A cyclic group of order `n` maps to any group element of order dividing `n`. -/
private def zmodHom {Q : Type*} [Group Q] (n : ℕ) (g : Q) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* Q :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift n ⟨zmultiplesHom (Additive Q) (Additive.ofMul g), by
      change ((n : ℤ) • Additive.ofMul g : Additive Q) = 0
      rw [natCast_zsmul, ← ofMul_pow, hg]
      rfl⟩)

private theorem zmodHom_one {Q : Type*} [Group Q] (n : ℕ) (g : Q) (hg : g ^ n = 1) :
    zmodHom n g hg (Multiplicative.ofAdd 1) = g := by
  change Additive.toMul (ZMod.lift n _ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod n)))) = g
  rw [toAdd_ofAdd, show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm, ZMod.lift_coe]
  simp

private theorem multiplicative_zmod_ext {Q : Type*} [Group Q] (n : ℕ)
    {φ ψ : Multiplicative (ZMod n) →* Q} (h : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1)) :
    φ = ψ := by
  refine MonoidHom.ext fun z => ?_
  have hz : z = (Multiplicative.ofAdd (1 : ZMod n)) ^ ((Multiplicative.toAdd z).cast : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [hz, map_zpow, map_zpow, h]

/-- The free product of two finite cyclic groups is the quotient of the free group of rank two
by the normal closure of the powers of the generators. -/
private def coprodQuotientEquiv (a b : ℕ) :
    FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
        ({FreeGroup.of 0 ^ a, FreeGroup.of 1 ^ b} : Set (FreeGroup (Fin 2))) ≃*
      Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) := by
  set R := Subgroup.normalClosure
    ({FreeGroup.of 0 ^ a, FreeGroup.of 1 ^ b} : Set (FreeGroup (Fin 2)))
  let φ₀ : FreeGroup (Fin 2) →* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) :=
    FreeGroup.lift ![Monoid.Coprod.inl (Multiplicative.ofAdd 1),
      Monoid.Coprod.inr (Multiplicative.ofAdd 1)]
  have hR : R ≤ φ₀.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro r (rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
      change (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod a))) ^ a = 1
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      simp
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
      change (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod b))) ^ b = 1
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      simp
  let Φ := QuotientGroup.lift R φ₀ hR
  have h0 : ((QuotientGroup.mk (FreeGroup.of 0) : FreeGroup (Fin 2) ⧸ R)) ^ a = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
  have h1 : ((QuotientGroup.mk (FreeGroup.of 1) : FreeGroup (Fin 2) ⧸ R)) ^ b = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)
  let Ψ : Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) →*
      FreeGroup (Fin 2) ⧸ R :=
    Monoid.Coprod.lift (zmodHom a _ h0) (zmodHom b _ h1)
  refine MulEquiv.ofBijective Φ ⟨?_, ?_⟩
  · have hΨΦ : Ψ.comp Φ = MonoidHom.id _ := by
      refine QuotientGroup.monoidHom_ext R ?_
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · change Ψ (φ₀ (FreeGroup.of 0)) = (QuotientGroup.mk (FreeGroup.of 0) : FreeGroup (Fin 2) ⧸ R)
        rw [FreeGroup.lift_apply_of]
        change Ψ (Monoid.Coprod.inl _) = _
        rw [Monoid.Coprod.lift_apply_inl, zmodHom_one]
      · change Ψ (φ₀ (FreeGroup.of 1)) = (QuotientGroup.mk (FreeGroup.of 1) : FreeGroup (Fin 2) ⧸ R)
        rw [FreeGroup.lift_apply_of]
        change Ψ (Monoid.Coprod.inr _) = _
        rw [Monoid.Coprod.lift_apply_inr, zmodHom_one]
    intro u v huv
    have := congrArg Ψ huv
    rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hΨΦ] at this
  · have hΦΨ : Φ.comp Ψ = MonoidHom.id _ := by
      refine Monoid.Coprod.hom_ext (multiplicative_zmod_ext a ?_) (multiplicative_zmod_ext b ?_)
      · change Φ (Ψ (Monoid.Coprod.inl _)) = Monoid.Coprod.inl _
        rw [Monoid.Coprod.lift_apply_inl, zmodHom_one]
        change φ₀ (FreeGroup.of 0) = _
        rw [FreeGroup.lift_apply_of]
        rfl
      · change Φ (Ψ (Monoid.Coprod.inr _)) = Monoid.Coprod.inr _
        rw [Monoid.Coprod.lift_apply_inr, zmodHom_one]
        change φ₀ (FreeGroup.of 1) = _
        rw [FreeGroup.lift_apply_of]
        rfl
    intro w
    exact ⟨Ψ w, by rw [← MonoidHom.comp_apply, hΦΨ, MonoidHom.id_apply]⟩


/-- Small rotation discs about a point: precisely invariant, stable under the stabilizer, free
off the centre, simply connected, connected when punctured. -/
private theorem rotation_disc
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun x : S => g • x))
    (d : S) (N : Set S) (hN : IsOpen N) (hdN : d ∈ N) :
    ∃ W : TopologicalSpace.Opens S, d ∈ W ∧ (W : Set S) ⊆ N ∧
      (∀ g : G, ((fun w => g • w) '' (W : Set S) ∩ W).Nonempty → g ∈ MulAction.stabilizer G d) ∧
      (∀ g ∈ MulAction.stabilizer G d, ∀ w ∈ W, g • w ∈ W) ∧
      (∀ w ∈ W, w ≠ d → ∀ g : G, g • w = w → g = 1) ∧
      SimplyConnectedSpace W ∧ IsPathConnected ((W : Set S) \ {d}) := by
  let a : ComplexGeometry.Atlas ℂ S := ⟨inferInstance, inferInstance⟩
  have hG : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun p : S => g • p) := hhol
  have hspec := ComplexGeometry.centeredChart_spec a d
  obtain ⟨c, hinj, -, -⟩ := effective_rotation (G := G) a hG d (ComplexGeometry.centeredChart a d)
    hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
  set κ := c.coordinate
  have hd0 : κ d = 0 := c.value_center
  have hopen : IsOpen (κ '' (κ.source ∩ N)) := κ.isOpen_image_source_inter hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen 0 ⟨d, ⟨c.center, hdN⟩, hd0⟩
  have hsubT : Metric.ball (0 : ℂ) ρ ⊆ κ.target := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := hball hz
    exact κ.map_source hv.1
  have hWo : IsOpen (κ.symm '' Metric.ball 0 ρ) := by
    rw [κ.symm_image_eq_source_inter_preimage hsubT]
    exact κ.continuousOn.isOpen_inter_preimage κ.open_source Metric.isOpen_ball
  have hWsrc : κ.symm '' Metric.ball 0 ρ ⊆ κ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact κ.map_target (hsubT hz)
  have hmemW : ∀ w ∈ κ.source, ‖κ w‖ < ρ → w ∈ κ.symm '' Metric.ball 0 ρ := fun w hw hwρ =>
    ⟨κ w, by simpa using hwρ, κ.left_inv hw⟩
  have hnormW : ∀ w ∈ κ.symm '' Metric.ball 0 ρ, ‖κ w‖ < ρ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [κ.right_inv (hsubT hz)]
    simpa using hz
  have hchar : ∀ h : MulAction.stabilizer G d, ‖(c.character h : ℂ)‖ = 1 := fun h =>
    Complex.norm_eq_one_of_pow_eq_one ((c.effective_image _).1 ⟨h, rfl⟩) c.order_pos.ne'
  refine ⟨⟨_, hWo⟩, ⟨0, Metric.mem_ball_self hρ, by rw [← hd0]; exact κ.left_inv c.center⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, hvz⟩ := hball hz
    rw [← hvz, κ.left_inv hv.1]
    exact hv.2
  · intro g ⟨w, ⟨v, hv, hvw⟩, hw⟩
    exact c.precise g ⟨w, ⟨v, hWsrc hv, hvw⟩, hWsrc hw⟩
  · intro g hg w hw
    have hgs := c.invariant ⟨g, hg⟩ w (hWsrc hw)
    refine hmemW _ hgs ?_
    rw [c.equivariant ⟨g, hg⟩ w (hWsrc hw), norm_mul, hchar, one_mul]
    exact hnormW w hw
  · intro w hw hwd g hg
    have hgs : g ∈ MulAction.stabilizer G d := c.precise g ⟨w, ⟨w, hWsrc hw, hg⟩, hWsrc hw⟩
    have hκw : κ w ≠ 0 := by
      intro h0
      apply hwd
      rw [← κ.left_inv (hWsrc hw), h0, ← hd0, κ.left_inv c.center]
    have hχ : (c.character ⟨g, hgs⟩ : ℂ) = 1 := by
      have := c.equivariant ⟨g, hgs⟩ w (hWsrc hw)
      change κ (g • w) = _ at this
      rw [hg] at this
      have h2 : (c.character ⟨g, hgs⟩ : ℂ) * κ w = 1 * κ w := by rw [← this, one_mul]
      exact mul_right_cancel₀ hκw h2
    have h1 : c.character ⟨g, hgs⟩ = 1 := Units.ext hχ
    have := hinj (h1.trans (map_one c.character).symm)
    exact congrArg Subtype.val this
  · exact ball_image_simply κ 0 hρ hsubT
  · have himg : (κ.symm '' Metric.ball 0 ρ) \ {d} = κ.symm '' (Metric.ball 0 ρ \ {0}) := by
      ext w
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hzd⟩
        refine ⟨z, ⟨hz, fun hz0 => hzd ?_⟩, rfl⟩
        rw [Set.mem_singleton_iff] at hz0 ⊢
        rw [hz0, ← hd0, κ.left_inv c.center]
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun hzd => hz0 ?_⟩
        rw [Set.mem_singleton_iff] at hzd ⊢
        rw [← hd0, ← hzd, κ.right_inv (hsubT hz)]
    change IsPathConnected ((κ.symm '' Metric.ball 0 ρ) \ {d})
    rw [himg]
    exact (punctured_ball_isPathConnected 0 hρ).image' (κ.continuousOn_symm.mono
      (Set.sdiff_subset.trans hsubT))

/-- The deck transformation of a positive meridian about a cone value generates the stabilizer of
a cone point, so its order is the cone order. -/
private theorem cone_order
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun x : S => g • x))
    (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x : S, x ∈ O ↔ ∀ g : G, g • x = x → g = 1)
    (P : O → TwicePuncturedPlane) (hP : IsQuotientCoveringMap P G)
    (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (hPf : ∀ o : O, (P o).1 = full (Quotient.mk _ (o : S)))
    {c : ℂ} (hc : c = 0 ∨ c = 1) (n : ℕ)
    (hn : ∀ y : S, full (Quotient.mk _ y) = c → Nat.card (MulAction.stabilizer G y) = n)
    (x : O) {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2) {z : TwicePuncturedPlane}
    (q₀ : Path (P x) z) (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) :
    orderOf (hP.fundamentalGroupToMulOpposite (⟨x, rfl⟩ : P ⁻¹' {P x})
      (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm))).unop = n := by
  classical
  set πS : S → MulAction.orbitRel.Quotient G S := Quotient.mk _
  -- a cone point over `c` and a small rotation disc about it
  set y : S := (full.symm c).out
  have hy : full (πS y) = c := by
    change full (Quotient.mk _ (full.symm c).out) = c
    rw [Quotient.out_eq, Homeomorph.apply_symm_apply]
  have hcont : Continuous fun w : S => full (πS w) := full.continuous.comp continuous_quotient_mk'
  obtain ⟨W₁, hyW, hWN, hprec, hstab, hfreeW, -, hWp⟩ := rotation_disc hhol y
    ((fun w : S => full (πS w)) ⁻¹' Metric.ball c (1/2))
    (Metric.isOpen_ball.preimage hcont) (by simp [hy])
  have hWO : ∀ w ∈ W₁, w ≠ y → w ∈ O := fun w hw hwy => (hfree w).2 (hfreeW w hw hwy)
  have hAo : IsOpen ((fun w : S => full (πS w)) '' (W₁ : Set S)) := by
    rw [← Set.image_image full πS]
    exact full.isOpenMap _ (isOpenMap_quotient_mk'_mul _ W₁.isOpen)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hAo c ⟨y, hyW, hy⟩
  set r' := min (r₁ / 2) (1/4)
  have hr'0 : 0 < r' := lt_min (by linarith) (by norm_num)
  have hr' : r' < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr'r₁ : r' < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set z₁ : TwicePuncturedPlane := ⟨c + r', by simpa using circle_mem hc hr'0 hr' 0⟩
  let C₁ : Path z₁ z₁ := circlePath hc hr'0 hr'
  -- every point of the small circle comes from the disc minus its centre
  have hfrom : ∀ v : TwicePuncturedPlane, ‖v.1 - c‖ < r₁ → ∃ o : O, (o : S) ∈ W₁ ∧ P o = v := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hball (show v.1 ∈ Metric.ball c r₁ by rwa [Metric.mem_ball, dist_eq_norm])
    have hwy : w ≠ y := by
      rintro rfl
      have hvc : v.1 = c := hwv.symm.trans hy
      rcases hc with rfl | rfl
      · exact v.2.1 hvc
      · exact v.2.2 hvc
    refine ⟨⟨w, hWO w hw hwy⟩, hw, Subtype.ext ?_⟩
    rw [hPf]
    exact hwv
  have hC₁r : ∀ t, ‖(C₁ t).1 - c‖ < r₁ := fun t => by
    rw [circlePath_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr'0.le,
      show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr'r₁
  obtain ⟨o₁, ho₁W, ho₁⟩ := hfrom z₁ (by
    change ‖c + (r' : ℂ) - c‖ < r₁
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr'0.le]
    exact hr'r₁)
  -- the lift of the small circle stays in the disc
  set W : Set O := {o | (o : S) ∈ W₁}
  have hWopen : IsOpen W := W₁.isOpen.preimage continuous_subtype_val
  have hst : ∀ g : G, ((fun w => g • w) '' W ∩ W).Nonempty → ∀ w ∈ W, g • w ∈ W := by
    rintro g ⟨_, ⟨w, hw, rfl⟩, hgw⟩ v hv
    have hg : g ∈ MulAction.stabilizer G y :=
      hprec g ⟨g • (w : S), ⟨w, hw, rfl⟩, by rw [← hact]; exact hgw⟩
    change ((g • v : O) : S) ∈ W₁
    rw [hact]
    exact hstab g hg v hv
  set e₁ : P ⁻¹' {z₁} := ⟨o₁, ho₁⟩
  have hstays := lift_stays hP W hWopen hst C₁ (fun t => by
    obtain ⟨o, ho, hPo⟩ := hfrom _ (hC₁r t)
    exact ⟨o, ho, hPo⟩) e₁ ho₁W
  set m₁ := hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk C₁) e₁
  obtain ⟨k₁, hk₁⟩ := hP.apply_eq_iff_mem_orbit.1 (m₁.2.trans e₁.2.symm)
  have hk₁stab : k₁ ∈ MulAction.stabilizer G y := by
    refine hprec k₁ ⟨(m₁ : O), ⟨o₁, ho₁W, ?_⟩, hstays⟩
    show k₁ • (o₁ : S) = ((m₁ : O) : S)
    rw [← hact]
    exact congrArg Subtype.val hk₁
  set h₁ := (hP.fundamentalGroupToMulOpposite e₁ (Path.Homotopic.Quotient.mk C₁)).unop
  have hh₁ : h₁ = k₁ := by
    have := (hP.fundamentalGroupToMulOpposite_apply_eq_Iff (e := e₁)
      (γ := Path.Homotopic.Quotient.mk C₁) (g := MulOpposite.op k₁)).2 (by
        rw [MulOpposite.unop_op]
        exact hk₁)
    change (hP.fundamentalGroupToMulOpposite e₁ _).unop = k₁
    rw [this, MulOpposite.unop_op]
  -- the stabilizer is generated by `h₁`
  have ho₁y : (o₁ : S) ≠ y := by
    intro h
    have h1 : full (πS (o₁ : S)) = c + r' := by rw [← hPf, ho₁]
    rw [h, hy] at h1
    have : (r' : ℂ) = 0 := by linear_combination -h1
    exact hr'0.ne' (by exact_mod_cast this)
  have hC₁disc : ∀ t, C₁ t ∈ pDisc c :=
    circle_in_pDisc hr'0 hr' C₁ (circlePath_apply hc hr'0 hr')
  have hz₁ : z₁ ∈ pDisc c := C₁.source ▸ hC₁disc 0
  have hdisc : ∀ o : O, (o : S) ∈ W₁ → P o ∈ pDisc c := fun o ho => by
    change ‖(P o).1 - c‖ < 1/2
    rw [hPf]
    have := hWN ho
    rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  -- the stabilizer is generated by `h₁`
  have hgen : ∀ k ∈ MulAction.stabilizer G y, k ∈ Subgroup.zpowers h₁ := by
    intro k hk
    have hky : k • (o₁ : S) ∈ W₁ := hstab k hk o₁ ho₁W
    have hkne : k • (o₁ : S) ≠ y := by
      intro h
      apply ho₁y
      have : (o₁ : S) = k⁻¹ • y := by rw [← h, inv_smul_smul]
      rw [this]
      exact (MulAction.mem_stabilizer_iff.1 (inv_mem hk))
    obtain ⟨lamS, hlamS⟩ := hWp.joinedIn (o₁ : S) ⟨ho₁W, ho₁y⟩ (k • (o₁ : S)) ⟨hky, hkne⟩
    let lam : Path o₁ (k • o₁) :=
      { toFun := fun t => ⟨lamS t, hWO _ (hlamS t).1 (hlamS t).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext lamS.source
        target' := Subtype.ext (by rw [hact]; exact lamS.target) }
    have hPk : P (k • o₁) = z₁ := (hP.map_smul k).trans ho₁
    have hdeck := deck_of_path hP ho₁ hPk lam k rfl
    let ℓ : Path z₁ z₁ := (lam.map hP.continuous).cast ho₁.symm hPk.symm
    have hℓ : ∀ t, ℓ t ∈ pDisc c := fun t => hdisc (lam t) (hlamS t).1
    let ι : C(pDisc c, TwicePuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
    let ℓ' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) ℓ
      hz₁ hz₁ hℓ
    let C₁' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C₁
      hz₁ hz₁ hC₁disc
    have hpow := pDisc_eq_pow hc ⟨z₁, hz₁⟩ (Path.Homotopic.Quotient.mk ℓ')
      (Path.Homotopic.Quotient.mk C₁')
      (pDisc_circle_wind hc hr'0 ⟨z₁, hz₁⟩ C₁' (circlePath_apply hc hr'0 hr'))
    set w := Multiplicative.toAdd (pDiscWind hc ⟨z₁, hz₁⟩ (Path.Homotopic.Quotient.mk ℓ'))
    have hpowT : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk C₁) ^ w := by
      have := congrArg (FundamentalGroup.map ι ⟨z₁, hz₁⟩) hpow
      rw [map_zpow] at this
      exact this
    refine Subgroup.mem_zpowers_iff.2 ⟨w, ?_⟩
    rw [← hdeck]
    change _ = (hP.fundamentalGroupToMulOpposite e₁
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))).unop
    rw [hpowT, map_zpow, MulOpposite.unop_zpow]
  have hzp : Subgroup.zpowers h₁ = MulAction.stabilizer G y := by
    refine le_antisymm ?_ hgen
    rw [Subgroup.zpowers_le, hh₁]
    exact hk₁stab
  have hord₁ : orderOf h₁ = n := by
    rw [← Nat.card_zpowers, hzp]
    exact hn y hy
  -- the given meridian is conjugate to the small circle
  obtain ⟨σ, hσ⟩ := circles_conj hc hr0 hr hr'0 hr' C C₁ hC (circlePath_apply hc hr'0 hr')
  set e₀ : P ⁻¹' {P x} := ⟨x, rfl⟩
  have hν : (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm) :
      Path.Homotopic.Quotient (P x) (P x)) =
      ((Path.Homotopic.Quotient.mk (q₀.trans σ)).trans (Path.Homotopic.Quotient.mk C₁)).trans
        (Path.Homotopic.Quotient.mk (q₀.trans σ)).symm := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hσ]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨g, hg⟩ := hP.exists_toPermFiber_eq e₁
    (hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (q₀.trans σ)) e₀)
  have hconj : (hP.fundamentalGroupToMulOpposite e₀
      (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm))).unop = g * h₁ * g⁻¹ := by
    rw [hν, deck_conj, ← hg, deck_translate]
  rw [hconj, ← hord₁]
  exact (MulEquiv.orderOf_eq (MulAut.conj g) h₁)

theorem peripheral_normal_closure
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun x : S => g • x))
    (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x : S, x ∈ O ↔ ∀ g : G, g • x = x → g = 1)
    (hdisc : DiscreteTopology ↥((O : Set S)ᶜ))
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G O)) G)
    (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (reg : MulAction.orbitRel.Quotient G O ≃ₜ TwicePuncturedPlane)
    (hreg : ∀ x : O, (reg (Quotient.mk _ x)).val = full (Quotient.mk _ (x : S)))
    (a b : ℕ)
    (horders : ∀ x : S,
      Nat.card (MulAction.stabilizer G x) =
        if full (Quotient.mk _ x) = 0 then a else if full (Quotient.mk _ x) = 1 then b else 1)
    (x : O) (mark : FreeGroup (Fin 2) ≃* TraversalGroup (Quotient.mk (MulAction.orbitRel G O) x))
    (hm0 : IsPositiveMeridian (reg (Quotient.mk _ x)) 0
      (traversalMap ⟨reg,reg.continuous⟩ (Quotient.mk _ x) (mark (FreeGroup.of 0))))
    (hm1 : IsPositiveMeridian (reg (Quotient.mk _ x)) 1
      (traversalMap ⟨reg,reg.continuous⟩ (Quotient.mk _ x) (mark (FreeGroup.of 1)))) :
    (endpointHom (Quotient.mk (MulAction.orbitRel G O)) hp (Quotient.mk _ x) x rfl).ker =
      Subgroup.normalClosure {mark (FreeGroup.of 0)^a, mark (FreeGroup.of 1)^b} ∧
    Nonempty (G ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))) := by
  classical
  let πS : S → MulAction.orbitRel.Quotient G S := Quotient.mk _
  let q : O → MulAction.orbitRel.Quotient G O := Quotient.mk (MulAction.orbitRel G O)
  let x₀ := q x
  -- the complement of the deleted points is path connected
  have hOpc : PathConnectedSpace O := by
    have := discrete_complement_connected (S := S) ((O : Set S)ᶜ) O.isOpen.isClosed_compl hdisc
      ⟨x, by simp⟩
    exact (Homeomorph.setCongr (compl_compl (O : Set S))).surjective.pathConnectedSpace
      (Homeomorph.setCongr (compl_compl (O : Set S))).continuous
  -- the covering in the coordinates of the twice-punctured plane
  let P : O → TwicePuncturedPlane := reg ∘ q
  have hP : IsQuotientCoveringMap P G := hp.homeomorph_comp reg
  have hPf : ∀ o : O, (P o).1 = full (πS (o : S)) := fun o => hreg o
  let E := endpointHom q hp x₀ x rfl
  have hex := endpoint_exact q hp x₀ x rfl
  -- deck elements of the two meridians
  have hdeck : ∀ μ : FundamentalGroup _ x₀,
      (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ μ) =
        hP.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ μ) :=
    fun μ => (deck_homeomorph_comp hp reg x μ).symm
  have hcard : ∀ (i : Fin 2) (y : S), full (πS y) = (i : ℂ) →
      Nat.card (MulAction.stabilizer G y) = ![a, b] i := by
    intro i y hy
    rw [horders y]
    fin_cases i
    · simp only [Nat.cast_zero] at hy
      simp [πS] at hy
      simp [hy]
    · simp only [Nat.cast_one] at hy
      simp [πS] at hy
      simp [hy]
  have hmark : ∀ i : Fin 2, IsPositiveMeridian (reg x₀) (i : ℂ)
      (traversalMap ⟨reg, reg.continuous⟩ x₀ (mark (FreeGroup.of i))) := by
    intro i
    fin_cases i
    · simpa using hm0
    · simpa using hm1
  have hci : ∀ i : Fin 2, ((i : ℂ) = 0 ∨ (i : ℂ) = 1) := by
    intro i
    fin_cases i <;> simp
  have horder : ∀ i : Fin 2, orderOf (E (mark (FreeGroup.of i))) = ![a, b] i := by
    intro i
    obtain ⟨r, hr0, hr, z, hz, q₀, C, hC, hα⟩ := hmark i
    rw [endpointHom_apply, hdeck]
    have hmap : FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ (mark (FreeGroup.of i)).unop =
        Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm) := by
      rw [← hα, traversalMap_apply]
      rfl
    rw [hmap]
    exact cone_order hhol O hact hfree P hP full hPf (hci i) _ (hcard i) x hr0 hr q₀ C hC
  set NC := Subgroup.normalClosure
    ({mark (FreeGroup.of 0) ^ a, mark (FreeGroup.of 1) ^ b} : Set (TraversalGroup x₀))
  have hgenNC : ∀ i : Fin 2, mark (FreeGroup.of i) ^ (![a, b] i) ∈ NC := by
    intro i
    fin_cases i
    · exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
    · exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)
  -- the finite powers are killed
  have hle : NC ≤ E.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      have := pow_orderOf_eq_one (E (mark (FreeGroup.of 0)))
      rwa [horder 0] at this
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      have := pow_orderOf_eq_one (E (mark (FreeGroup.of 1)))
      rwa [horder 1] at this
  -- the subgroup of loops of the free locus mapping into `NC`
  have hNCunop : NC.unop.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_unop] at hn ⊢
    have := (Subgroup.normalClosure_normal (G := TraversalGroup x₀)).conj_mem _ hn
      (MulOpposite.op g)⁻¹
    rw [inv_inv] at this
    rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv, ← mul_assoc]
    exact this⟩
  let qmap := FundamentalGroup.mapOfEq (⟨q, hp.continuous⟩ : C(O, _)) (rfl : q x = x₀)
  let NL : Subgroup (FundamentalGroup O x) := NC.unop.comap qmap
  have hNL : NL.Normal := Subgroup.Normal.comap hNCunop qmap
  -- rotation discs at all points, small enough for the punctured discs of the cone values
  have hW := fun d : S => rotation_disc hhol d
    ((fun w : S => full (πS w)) ⁻¹' Metric.ball (full (πS d)) (1/2))
    (Metric.isOpen_ball.preimage (full.continuous.comp continuous_quotient_mk'))
    (by simp)
  choose W hdW hWN hprec hstab hfreeW hWs hWp using hW
  have hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O := fun d _ w hw hwd =>
    (hfree w).2 (hfreeW d w hw hwd)
  -- the regular endpoint data
  have hR : ∀ γ : FundamentalGroup O x,
      FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ (qmap γ) =
        FundamentalGroup.mapOfEq (⟨P, hP.continuous⟩ : C(O, TwicePuncturedPlane)) rfl γ := by
    intro γ
    rw [FundamentalGroup.map_eq_mapOfEq, FundamentalGroup.mapOfEq_comp]
    rfl
  have hgen : ∀ d, d ∉ O → ∀ (y : O), (y : S) ∈ W d → ∀ (τ : Path x y) (ℓ : Path y y),
      (∀ t, (ℓ t : S) ∈ W d) →
        (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm) : FundamentalGroup O x) ∈ NL := by
    intro d hd y hy τ ℓ hℓ
    -- the cone value of `d`
    have hcone : full (πS d) = 0 ∨ full (πS d) = 1 := by
      obtain ⟨g, hgd, hg1⟩ : ∃ g : G, g • d = d ∧ g ≠ 1 := by
        by_contra hcon
        push Not at hcon
        exact hd ((hfree d).2 fun g hg => hcon g hg)
      have hne : Nat.card (MulAction.stabilizer G d) ≠ 1 := by
        rw [Ne, Subgroup.card_eq_one]
        intro h
        have : g ∈ MulAction.stabilizer G d := hgd
        rw [h, Subgroup.mem_bot] at this
        exact hg1 this
      rw [horders d] at hne
      by_cases h0 : full (πS d) = 0
      · exact Or.inl h0
      · by_cases h1 : full (πS d) = 1
        · exact Or.inr h1
        · simp [πS, h0, h1] at hne
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (i : ℂ) = full (πS d) := by
      rcases hcone with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    obtain ⟨r, hr0, hr, z, hz, q₀, C, hC, hα⟩ := hmark i
    have hmap : FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ (mark (FreeGroup.of i)).unop =
        Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm) := by
      rw [← hα, traversalMap_apply]
      rfl
    have hℓP : ∀ t, (ℓ.map hP.continuous) t ∈ pDisc (i : ℂ) := fun t => by
      change ‖(P (ℓ t)).1 - (i : ℂ)‖ < 1/2
      rw [hPf, hi]
      have := hWN d (hℓ t)
      rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    obtain ⟨g, w, hgw⟩ := pdisc_loop_conj (hci i) hr0 hr q₀ C hC (τ.map hP.continuous)
      (ℓ.map hP.continuous) hℓP
    set Γ := qmap (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm))
    set μ := (mark (FreeGroup.of i)).unop
    let R := FundamentalGroup.mulEquivOfHomeomorph reg (rfl : reg x₀ = reg x₀)
    have hRapp : ∀ u, R u = FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ u := fun u => by
      rw [FundamentalGroup.mulEquivOfHomeomorph_apply, FundamentalGroup.map_eq_mapOfEq]
    have hRΓ : R Γ = R (R.symm g * μ ^ w * (R.symm g)⁻¹) := by
      have h1 : R Γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((τ.map hP.continuous).trans (ℓ.map hP.continuous)).trans (τ.map hP.continuous).symm)) := by
        rw [hRapp, hR, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
        change Path.Homotopic.Quotient.mk ((((τ.trans ℓ).trans τ.symm).map hP.continuous)) = _
        rw [Path.map_trans, Path.map_trans]
        rfl
      have h2 : R (R.symm g * μ ^ w * (R.symm g)⁻¹) = g * FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm)) ^ w * g⁻¹ := by
        rw [map_mul, map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, hRapp μ, hmap]
      rw [h1, h2]
      exact hgw
    have hΓ := R.injective hRΓ
    -- the endpoint of `Γ` is trivial
    have hEΓ : E (MulOpposite.op Γ) = 1 := (hex.2.2 _).2 ⟨_, rfl⟩
    rw [endpointHom_apply, MulOpposite.unop_op, hΓ, map_mul, map_mul, map_zpow, map_inv,
      MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_zpow] at hEΓ
    have hpow1 : ((hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ μ).unop) ^ w = 1 := by
      have := congrArg (fun u => (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (R.symm g)).unop * u *
        ((hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (R.symm g)).unop)⁻¹) hEΓ
      simpa [mul_assoc] using this
    have hdvd : ((![a, b] i : ℕ) : ℤ) ∣ w := by
      rw [← horder i]
      exact orderOf_dvd_iff_zpow_eq_one.2 hpow1
    obtain ⟨k, hk⟩ := hdvd
    change MulOpposite.op Γ ∈ NC
    rw [hΓ, MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv, MulOpposite.op_zpow,
      MulOpposite.op_unop, hk, zpow_mul, zpow_natCast]
    have hmem := Subgroup.zpow_mem _ (hgenNC i) k
    have := (Subgroup.normalClosure_normal (G := TraversalGroup x₀)).conj_mem _ hmem
      (MulOpposite.op (R.symm g))⁻¹
    simpa [mul_assoc] using this
  -- every loop of the free locus maps into `NC`
  have hall : ∀ γ : FundamentalGroup O x, γ ∈ NL := fun γ =>
    loops_normally_generated (fun d _ => hdW d) hWO (fun d _ => hWs d) (fun d _ => hWp d) x NL hgen
      γ (Subsingleton.elim _ _)
  have hker : E.ker = NC := by
    refine le_antisymm (fun t ht => ?_) hle
    obtain ⟨γ, hγ⟩ := (hex.2.2 t).1 ht
    have := hall γ
    change MulOpposite.op (qmap γ) ∈ NC at this
    rw [show qmap γ = t.unop from hγ, MulOpposite.op_unop] at this
    exact this
  refine ⟨hker, ⟨?_⟩⟩
  -- the group as a free product of two cyclic groups
  have hmapNC : NC.map mark.symm.toMonoidHom = Subgroup.normalClosure
      ({FreeGroup.of 0 ^ a, FreeGroup.of 1 ^ b} : Set (FreeGroup (Fin 2))) := by
    rw [Subgroup.map_normalClosure _ _ mark.symm.surjective, Set.image_pair]
    simp
  exact (QuotientGroup.quotientKerEquivOfSurjective E hex.1).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      ((QuotientGroup.congr NC _ mark.symm hmapNC).trans (coprodQuotientEquiv a b)))

end N46

end RiemannSurface

namespace HolomorphicCover
open Filter

/-- A holomorphic map from a simply connected, locally path connected Riemann surface lifts
uniquely through a holomorphic covering map once a lift of one point is chosen, and the lift is
holomorphic: on each sheet it is the holomorphic inverse of the covering composed with the map. -/
theorem pointed_lift
    {X : Type u} {Y : Type v} {B : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
    (c : ComplexGeometry.Atlas ℂ B)
    (p : Y → B) (hp : IsCoveringMap p) (hhp : ComplexGeometry.Hol b.charts c.charts p)
    (q : X → B) (hhq : ComplexGeometry.Hol a.charts c.charts q)
    (x : X) (y : Y) (hxy : q x = p y) :
    ∃! f : X → Y, ComplexGeometry.Hol a.charts b.charts f ∧ p ∘ f = q ∧ f x = y := by
  let _ := a.charts
  let _ := b.charts
  let _ := c.charts
  have hqc : Continuous q := ContMDiff.continuous (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := 1) hhq
  obtain ⟨F, ⟨hFx, hFq⟩, hFu⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hqc⟩ x y hxy.symm
  have hFq' : p ∘ F = q := hFq
  have hhol : ComplexGeometry.Hol a.charts b.charts F := by
    intro x'
    obtain ⟨e, he, hpe⟩ := hp.isLocalHomeomorph (F x')
    have heh : ComplexGeometry.HolOn b.charts c.charts e e.source := by
      have : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (⇑e) := hpe ▸ hhp
      exact this.contMDiffOn
    have hinv := ComplexGeometry.liftGerm_curve_inverse b c e heh
    have hqx : q x' ∈ e.target := by
      rw [← hFq', Function.comp_apply, hpe]; exact e.map_source he
    have hev : (fun w => e.symm (q w)) =ᶠ[𝓝 x'] F := by
      filter_upwards [F.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)]
        with w hw
      rw [← hFq', Function.comp_apply, hpe]
      exact e.left_inv hw
    have hA : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun w => e.symm (q w)) x' :=
      ((hinv (q x') hqx).contMDiffAt (e.open_target.mem_nhds hqx)).comp x' (hhq x')
    exact hA.congr_of_eventuallyEq hev.symm
  refine ⟨F, ⟨hhol, hFq', hFx⟩, ?_⟩
  rintro f ⟨hf, hfq, hfx⟩
  have hfc : Continuous f := ContMDiff.continuous (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := 1) hf
  have := hFu ⟨f, hfc⟩ ⟨hfx, hfq⟩
  exact congrArg (fun g : C(X, Y) => (g : X → Y)) this

end HolomorphicCover
