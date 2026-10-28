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

end RiemannSurface
