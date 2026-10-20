/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.FiniteQuotientGeometry
import Lib.Topology.Covering.DiagonalQuotient
import Mathlib.GroupTheory.Coprod.Basic
import Lib.GroupTheory.FreeProduct.Centralizer
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Precisely invariant neighbourhoods of a point with finite stabilizer

For a properly discontinuous action of `G` on a locally compact Hausdorff space `B` and a point
`p` with stabilizer `H`, every neighbourhood of `p` contains an open `U ∋ p` with `g U ∩ U = ∅`
for `g ∉ H` (`preciselyInvariant_exists`); intersecting its finitely many `H`-translates gives an
`H`-invariant such neighbourhood (`symmetrize`).  The quotient `U/H` then embeds as an open
subset of `B/G` (`baseChart`, `baseChart_openEmbedding`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Topology TopologicalSpace
open scoped ContinuousMap Manifold

namespace StabilizerNeighborhood

/-- Every neighbourhood of `p` contains an open neighbourhood whose translates by the elements
outside the stabilizer are disjoint from it. -/
theorem preciselyInvariant_exists (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) [T2Space B] [LocallyCompactSpace B]
    [ProperlyDiscontinuousSMul G B] (O : Opens B) (hp : p ∈ O) :
    ∃ U : Opens B, p ∈ U ∧ U ≤ O ∧ ∀ g : G, g ∉ MulAction.stabilizer G p →
      Disjoint ((fun x : B => g • x) '' (U : Set B)) (U : Set B) := by
  obtain ⟨V, hV, hdisj⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image G p
  refine ⟨⟨interior (V ∩ O), isOpen_interior⟩, ?_, ?_, ?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV (O.isOpen.mem_nhds hp))
  · exact fun x hx => (interior_subset hx).2
  · intro g hg
    have hgp : g • p ≠ p := fun h => hg (MulAction.mem_stabilizer_iff.mpr h)
    exact (hdisj g hgp).mono (Set.image_mono (interior_subset.trans Set.inter_subset_left))
      (interior_subset.trans Set.inter_subset_left)

/-- An open neighbourhood of `p` which is invariant under the stabilizer of `p` and disjoint from
its translates by the other group elements. -/
structure Neighborhood (G : Type u) (B : Type v) [Group G]
    [TopologicalSpace B] [MulAction G B] (p : B) where
  domain : Opens B
  center : p ∈ domain
  stable : ∀ h : MulAction.stabilizer G p, ∀ x ∈ domain, h.val • x ∈ domain
  precise : ∀ g : G, g ∉ MulAction.stabilizer G p →
    Disjoint ((fun x : B => g • x) '' (domain : Set B)) (domain : Set B)

/-- The intersection of the stabilizer translates of a precisely invariant neighbourhood. -/
def symmetrize (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) [Finite (MulAction.stabilizer G p)] (U : Opens B) (hp : p ∈ U)
    (hU : ∀ g : G, g ∉ MulAction.stabilizer G p → Disjoint ((fun x : B => g • x) '' (U : Set B)) (U : Set B)) :
    Neighborhood G B p where
  domain := ⟨⋂ h : MulAction.stabilizer G p, (fun x : B => h.val • x) '' (U : Set B),
    isOpen_iInter_of_finite fun h => (isOpenMap_smul h.val) _ U.isOpen⟩
  center := Set.mem_iInter.mpr fun h => ⟨p, hp, h.property⟩
  stable := by
    intro h x hx
    change x ∈ ⋂ h : MulAction.stabilizer G p, (fun x : B => h.val • x) '' (U : Set B) at hx
    change h.val • x ∈ ⋂ h : MulAction.stabilizer G p, (fun x : B => h.val • x) '' (U : Set B)
    rw [Set.mem_iInter] at hx ⊢
    intro k
    obtain ⟨y, hy, rfl⟩ := hx (h⁻¹ * k)
    refine ⟨y, hy, ?_⟩
    show k.val • y = h.val • (h⁻¹ * k).val • y
    rw [smul_smul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  precise := by
    intro g hg
    have h1 : (⋂ h : MulAction.stabilizer G p, (fun x : B => h.val • x) '' (U : Set B)) ⊆ U := by
      intro x hx
      have := Set.mem_iInter.mp hx 1
      obtain ⟨y, hy, rfl⟩ := this
      simpa using hy
    exact (hU g hg).mono (Set.image_mono h1) h1

theorem symmetrize_domain (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) [Finite (MulAction.stabilizer G p)] (U : Opens B) (hp : p ∈ U)
    (hU : ∀ g : G, g ∉ MulAction.stabilizer G p → Disjoint ((fun x : B => g • x) '' (U : Set B)) (U : Set B)) :
    ((symmetrize G B p U hp hU).domain : Set B) =
      ⋂ h : MulAction.stabilizer G p, (fun x : B => h.val • x) '' (U : Set B) :=
  rfl

/-- The stabilizer acts on a stable neighbourhood. -/
instance neighborhoodAction (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) : MulAction (MulAction.stabilizer G p) U.domain :=
  { smul := fun g x => ⟨g.val • x.val, U.stable g x.val x.property⟩,
    one_smul := by intro x; apply Subtype.ext; exact one_smul G x.val,
    mul_smul := by intro g h x; apply Subtype.ext; exact mul_smul g.val h.val x.val }

theorem neighborhoodAction_smul_val (G : Type u) (B : Type v) [Group G] [TopologicalSpace B]
    [MulAction G B] [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p)
    (g : MulAction.stabilizer G p) (x : U.domain) : ((g • x : U.domain) : B) = g.val • x.val :=
  rfl

/-- The action of the stabilizer on a stable neighbourhood is continuous. -/
instance neighborhoodContinuous (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) : ContinuousConstSMul (MulAction.stabilizer G p) U.domain :=
  ⟨fun g => ((continuous_const_smul g.val).comp continuous_subtype_val).subtype_mk _⟩

/-- The chart `U/H → B/G`, `[u] ↦ [u]`. -/
def baseChart (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) : C(MulAction.orbitRel.Quotient (MulAction.stabilizer G p) U.domain,
    DiagonalQuotient.BaseSpace G B) :=
  ⟨Quotient.lift (fun x : U.domain => DiagonalQuotient.baseQuotient G B x.val) (by
      rintro x y ⟨h, rfl⟩
      exact Quotient.sound ⟨h.val, rfl⟩),
    continuous_quot_lift _ ((DiagonalQuotient.baseQuotient_continuous G B).comp continuous_subtype_val)⟩

theorem baseChart_mk (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) (x : U.domain) :
    baseChart G B p U (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) U.domain) x) = DiagonalQuotient.baseQuotient G B x.val :=
  rfl

theorem baseChart_injective (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) :
    Function.Injective (baseChart G B p U) := by
  rintro ⟨x⟩ ⟨y⟩ hxy
  change DiagonalQuotient.baseQuotient G B x.val = DiagonalQuotient.baseQuotient G B y.val at hxy
  obtain ⟨g, hg⟩ := Quotient.exact hxy
  change g • y.val = x.val at hg
  by_cases hgp : g ∈ MulAction.stabilizer G p
  · exact Quotient.sound ⟨⟨g, hgp⟩, Subtype.ext hg⟩
  · exfalso
    have hdisj := U.precise g hgp
    exact Set.disjoint_left.mp hdisj ⟨y.val, y.property, hg⟩ x.property

theorem baseChart_isOpenMap (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) :
    IsOpenMap (baseChart G B p U) := by
  intro V hV
  have hpre : IsOpen (Subtype.val '' (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) U.domain) ⁻¹' V)) :=
    U.domain.isOpen.isOpenMap_subtype_val _ (hV.preimage continuous_quotient_mk')
  have himg : baseChart G B p U '' V =
      DiagonalQuotient.baseQuotient G B '' (Subtype.val '' (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) U.domain) ⁻¹' V)) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Quotient.inductionOn with
      | h x => exact ⟨x.val, ⟨x, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Quotient.mk _ x, hx, rfl⟩
  rw [himg]
  exact isOpenMap_quotient_mk'_mul _ hpre

/-- The chart `U/H → B/G` is an open embedding. -/
theorem baseChart_openEmbedding (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) : Topology.IsOpenEmbedding (baseChart G B p U) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (baseChart G B p U).continuous
    (baseChart_injective G B p U) (baseChart_isOpenMap G B p U)

/-- The image of the neighbourhood in `B/G`. -/
def baseImage (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) : Opens (DiagonalQuotient.BaseSpace G B) :=
  ⟨DiagonalQuotient.baseQuotient G B '' (U.domain : Set B), isOpenMap_quotient_mk'_mul _ U.domain.isOpen⟩

/-! ## The chart of the total space over the neighbourhood -/

section Chart

variable (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
    [ContinuousConstSMul G B] (p : B) (U : Neighborhood G B p) (F : Type w) [TopologicalSpace F]
    [MulAction G F] [ContinuousConstSMul G F]

/-- The map `(U × F)/H → (B × F)/G`. -/
def chartMap : DiagonalQuotient.Space (MulAction.stabilizer G p) U.domain F →
    DiagonalQuotient.Space G B F :=
  Quotient.lift (fun z : U.domain × F => DiagonalQuotient.quotient G B F (z.1.val, z.2)) (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h, hh⟩
    apply Quotient.sound
    refine ⟨h.val, ?_⟩
    have h1 : h.val • x'.val = x.val := congrArg (fun z : U.domain × F => z.1.val) hh
    have h2 : h.val • y' = y := congrArg Prod.snd hh
    exact Prod.ext h1 h2)

omit [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem chartMap_mk (x : U.domain) (y : F) :
    chartMap G B p U F (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F (x, y)) =
      DiagonalQuotient.quotient G B F (x.val, y) :=
  rfl

omit [ContinuousConstSMul G F] in
theorem chartMap_continuous : Continuous (chartMap G B p U F) :=
  continuous_quot_lift _ ((DiagonalQuotient.quotient_continuous G B F).comp
    (continuous_subtype_val.prodMap continuous_id))

omit [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem chartMap_injective : Function.Injective (chartMap G B p U F) := by
  rintro ⟨⟨x, y⟩⟩ ⟨⟨x', y'⟩⟩ hxy
  change DiagonalQuotient.quotient G B F (x.val, y) = DiagonalQuotient.quotient G B F (x'.val, y') at hxy
  obtain ⟨g, hg⟩ := (DiagonalQuotient.quotient_eq_iff G B F _ _).mp hxy
  have hgx : g • x'.val = x.val := congrArg Prod.fst hg
  have hgy : g • y' = y := congrArg Prod.snd hg
  by_cases hgp : g ∈ MulAction.stabilizer G p
  · apply Quotient.sound
    exact ⟨⟨g, hgp⟩, Prod.ext (Subtype.ext hgx) hgy⟩
  · exfalso
    exact Set.disjoint_left.mp (U.precise g hgp) ⟨x'.val, x'.property, hgx⟩ x.property

omit [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem chartMap_image (V : Set (DiagonalQuotient.Space (MulAction.stabilizer G p) U.domain F)) :
    chartMap G B p U F '' V = DiagonalQuotient.quotient G B F ''
      (Prod.map Subtype.val id ''
        (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F ⁻¹' V)) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    induction q using Quotient.inductionOn with
    | h w => exact ⟨(w.1.val, w.2), ⟨w, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨DiagonalQuotient.quotient _ _ _ w, hw, rfl⟩

theorem chartMap_isOpenMap : IsOpenMap (chartMap G B p U F) := by
  intro V hV
  rw [chartMap_image]
  apply isOpenMap_quotient_mk'_mul
  exact (U.domain.isOpen.isOpenMap_subtype_val.prodMap IsOpenMap.id) _
    (hV.preimage (DiagonalQuotient.quotient_continuous _ _ _))

theorem chartMap_isOpenEmbedding : Topology.IsOpenEmbedding (chartMap G B p U F) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (chartMap_continuous G B p U F)
    (chartMap_injective G B p U F) (chartMap_isOpenMap G B p U F)

omit [TopologicalSpace F] [ContinuousConstSMul G F] in
/-- The range of the chart map is the part of the total space over the image of `U`. -/
theorem chartMap_range : Set.range (chartMap G B p U F) =
    DiagonalQuotient.projection G B F ⁻¹' (baseImage G B p U : Set (DiagonalQuotient.BaseSpace G B)) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | h w => exact ⟨w.1.val, w.1.property, rfl⟩
  · intro hz
    induction z using Quotient.inductionOn with
    | h w =>
      obtain ⟨u, hu, huw⟩ := hz
      change DiagonalQuotient.baseQuotient G B u = DiagonalQuotient.baseQuotient G B w.1 at huw
      obtain ⟨g, hg⟩ := Quotient.exact huw
      change g • w.1 = u at hg
      refine ⟨DiagonalQuotient.quotient _ _ _ (⟨u, hu⟩, g • w.2), ?_⟩
      rw [chartMap_mk]
      apply Quotient.sound
      exact ⟨g, Prod.ext hg rfl⟩

/-- The chart `(U × F)/H ≃ π⁻¹(U/H)` of the total space over the neighbourhood. -/
def chart :
    DiagonalQuotient.Space (MulAction.stabilizer G p) U.domain F ≃ₜ
      (DiagonalQuotient.projection G B F ⁻¹' (baseImage G B p U : Set (DiagonalQuotient.BaseSpace G B))) :=
  (chartMap_isOpenEmbedding G B p U F).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (chartMap_range G B p U F))

theorem chart_mk (x : U.domain) (y : F) :
    (chart G B p U F (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F (x,y))).val =
      DiagonalQuotient.quotient G B F (x.val,y) :=
  rfl

/-- The chart lies over the identification `U/H → B/G`. -/
theorem chart_projection (x : U.domain) (y : F) :
    DiagonalQuotient.projection G B F
      (chart G B p U F (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F (x,y))).val =
        DiagonalQuotient.baseQuotient G B x.val :=
  rfl

/-! ## The central fibre -/

/-- The map `F/H → (B × F)/G`, `[y] ↦ [(p, y)]`. -/
def fibreMap : MulAction.orbitRel.Quotient (MulAction.stabilizer G p) F → DiagonalQuotient.Space G B F :=
  Quotient.lift (fun y : F => DiagonalQuotient.quotient G B F (p, y)) (by
    rintro y y' ⟨h, rfl⟩
    apply Quotient.sound
    exact ⟨h.val, Prod.ext (MulAction.mem_stabilizer_iff.mp h.property) rfl⟩)

omit [TopologicalSpace B] [ContinuousConstSMul G B] [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem fibreMap_mk (y : F) :
    fibreMap G B p F (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) y) =
      DiagonalQuotient.quotient G B F (p, y) :=
  rfl

omit [TopologicalSpace B] [ContinuousConstSMul G B] [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem fibreMap_mem_fibre (q : MulAction.orbitRel.Quotient (MulAction.stabilizer G p) F) :
    fibreMap G B p F q ∈ DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p} := by
  induction q using Quotient.inductionOn with
  | h y => exact rfl

omit [TopologicalSpace B] [ContinuousConstSMul G B] [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem fibreMap_injective : Function.Injective (fibreMap G B p F) := by
  rintro ⟨y⟩ ⟨y'⟩ hyy
  change DiagonalQuotient.quotient G B F (p, y) = DiagonalQuotient.quotient G B F (p, y') at hyy
  obtain ⟨g, hg⟩ := (DiagonalQuotient.quotient_eq_iff G B F _ _).mp hyy
  have hgp : g • p = p := congrArg Prod.fst hg
  have hgy : g • y' = y := congrArg Prod.snd hg
  apply Quotient.sound
  exact ⟨⟨g, MulAction.mem_stabilizer_iff.mpr hgp⟩, hgy⟩

omit [TopologicalSpace B] [ContinuousConstSMul G B] [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem fibreMap_surjective (z : DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p}) :
    ∃ q, fibreMap G B p F q = z.val := by
  obtain ⟨z, hz⟩ := z
  induction z using Quotient.inductionOn with
  | h w =>
    have hw : DiagonalQuotient.baseQuotient G B w.1 = DiagonalQuotient.baseQuotient G B p := hz
    obtain ⟨g, hg⟩ := Quotient.exact hw.symm
    change g • w.1 = p at hg
    refine ⟨Quotient.mk _ (g • w.2), ?_⟩
    rw [fibreMap_mk]
    apply Quotient.sound
    exact ⟨g, Prod.ext hg rfl⟩

omit [ContinuousConstSMul G B] [TopologicalSpace F] [ContinuousConstSMul G F] in
/-- The image of an open set of `F/H` in the fibre is the trace of an open set of the total
space. -/
theorem fibreMap_image_eq (W : Set (MulAction.orbitRel.Quotient (MulAction.stabilizer G p) F)) :
    fibreMap G B p F '' W =
      (DiagonalQuotient.quotient G B F '' ((U.domain : Set B) ×ˢ
        (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) ⁻¹' W))) ∩
        (DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p}) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    induction q using Quotient.inductionOn with
    | h y => exact ⟨⟨(p, y), ⟨U.center, hq⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩, hz⟩
    have hw : DiagonalQuotient.baseQuotient G B u = DiagonalQuotient.baseQuotient G B p := hz
    obtain ⟨g, hg⟩ := Quotient.exact hw.symm
    change g • u = p at hg
    have hgp : g ∈ MulAction.stabilizer G p := by
      by_contra hgp
      exact Set.disjoint_left.mp (U.precise g hgp) ⟨u, hu, hg⟩ U.center
    refine ⟨Quotient.mk _ (g • y), ?_, ?_⟩
    · have : Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) (g • y) =
          Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) y :=
        Quotient.sound ⟨⟨g, hgp⟩, rfl⟩
      rw [this]
      exact hy
    · rw [fibreMap_mk]
      apply Quotient.sound
      exact ⟨g, Prod.ext hg rfl⟩

omit [ContinuousConstSMul G B] [TopologicalSpace F] [ContinuousConstSMul G F] in
/-- The image of an open set of `F/H` in the fibre, as a subspace of the total space. -/
theorem fibreMap_subtype_image (W : Set (MulAction.orbitRel.Quotient (MulAction.stabilizer G p) F)) :
    (fun q => (⟨fibreMap G B p F q, fibreMap_mem_fibre G B p F q⟩ :
      DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p})) '' W =
      Subtype.val ⁻¹' (DiagonalQuotient.quotient G B F '' ((U.domain : Set B) ×ˢ
        (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) ⁻¹' W))) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ((fibreMap_image_eq G B p U F W).subset ⟨q, hq, rfl⟩).1
  · intro hz
    obtain ⟨q, hq, hqz⟩ := (fibreMap_image_eq G B p U F W).symm.subset ⟨hz, z.property⟩
    exact ⟨q, hq, Subtype.ext hqz⟩

/-- The central fibre of the total space over `[p]` is `F/H`. -/
def fibreHomeomorph (U : Neighborhood G B p) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G p) F ≃ₜ
      (DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p}) :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (fun q => ⟨fibreMap G B p F q, fibreMap_mem_fibre G B p F q⟩)
      ⟨fun q q' h => fibreMap_injective G B p F (congrArg Subtype.val h), fun z => by
        obtain ⟨q, hq⟩ := fibreMap_surjective G B p F z
        exact ⟨q, Subtype.ext hq⟩⟩)
    ((continuous_quot_lift _ ((DiagonalQuotient.quotient_continuous G B F).comp
      (continuous_const.prodMk continuous_id))).subtype_mk _)
    (by
      intro W hW
      change IsOpen ((fun q => (⟨fibreMap G B p F q, fibreMap_mem_fibre G B p F q⟩ :
        DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p})) '' W)
      rw [fibreMap_subtype_image G B p U F W]
      exact continuous_subtype_val.isOpen_preimage _ (isOpenMap_quotient_mk'_mul _
        (U.domain.isOpen.prod (hW.preimage continuous_quotient_mk'))))

theorem fibreHomeomorph_mk (U : Neighborhood G B p) (y : F) :
    (fibreHomeomorph G B p F U (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) y)).val = DiagonalQuotient.quotient G B F (p,y) :=
  rfl

/-- The chart and the fibre homeomorphism agree on the central fibre. -/
theorem central_square (y : F) :
    (chart G B p U F (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F (⟨p,U.center⟩,y))).val =
      (fibreHomeomorph G B p F U (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G p) F) y)).val :=
  rfl

end Chart

/-! ## Centralizers in a free product -/

/-- The centralizer of a nontrivial element of the first factor of a free product `A * B` is the
image of its centralizer in `A`. -/
theorem centralizer_inl (A : Type u) (B : Type v) [Group A] [Group B] (a : A) (ha : a ≠ 1) :
    Subgroup.centralizer ({Monoid.Coprod.inl a} : Set (Monoid.Coprod A B)) =
      (Subgroup.centralizer ({a} : Set A)).map Monoid.Coprod.inl :=
  Monoid.Coprod.centralizer_inl a ha

/-! ## The hyperbolic exponential map and the radial contraction -/

section HyperbolicExp

open UpperHalfPlane

/-- The disc coordinate of a tangent vector `v` at a point of imaginary part `a`:
`-i (v/‖v‖) tanh(‖v‖/(2a))`, of modulus `tanh(‖v‖/(2a)) < 1`. -/
def discCoord (a : ℝ) (v : ℂ) : ℂ :=
  -Complex.I * (v / (‖v‖ : ℂ)) * (Real.tanh (‖v‖ / (2*a)) : ℂ)

theorem norm_discCoord (a : ℝ) (v : ℂ) : ‖discCoord a v‖ = |Real.tanh (‖v‖ / (2*a))| := by
  unfold discCoord
  by_cases hv : v = 0
  · simp [hv]
  · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hv), Complex.norm_real,
      Real.norm_eq_abs]
    ring

theorem norm_discCoord_lt_one (a : ℝ) (v : ℂ) : ‖discCoord a v‖ < 1 := by
  rw [norm_discCoord]; exact Real.abs_tanh_lt_one _

theorem discCoord_zero (a : ℝ) : discCoord a 0 = 0 := by simp [discCoord]

theorem tanh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le

theorem norm_discCoord_of_pos {a : ℝ} (ha : 0 < a) (v : ℂ) :
    ‖discCoord a v‖ = Real.tanh (‖v‖ / (2*a)) := by
  rw [norm_discCoord, abs_of_nonneg (tanh_nonneg_of_nonneg (by positivity))]

theorem continuous_tanh : Continuous Real.tanh := by
  have : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext fun t => Real.tanh_eq_sinh_div_cosh t
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun t => (Real.cosh_pos t).ne'

theorem continuous_discCoord (a : ℝ) : Continuous (discCoord a) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, discCoord_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h : Filter.Tendsto (fun v : ℂ => |Real.tanh (‖v‖ / (2*a))|) (nhds 0) (nhds 0) := by
      have : (0 : ℝ) = |Real.tanh (‖(0 : ℂ)‖ / (2*a))| := by simp
      rw [this]
      exact (continuous_abs.comp (continuous_tanh.comp
        (continuous_norm.div_const _))).continuousAt
    exact h.congr fun v => (norm_discCoord a v).symm
  · unfold discCoord
    have h1 : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) v :=
      continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
    exact (continuousAt_const.mul h1).mul
      (Complex.continuous_ofReal.comp (continuous_tanh.comp (continuous_norm.div_const _))).continuousAt

/-- The inverse of the disc coordinate: `w ↦ 2a artanh(‖w‖) · (i w/‖w‖)`. -/
def invDiscCoord (a : ℝ) (w : ℂ) : ℂ :=
  ((2 * a * Real.artanh ‖w‖ : ℝ) : ℂ) * (Complex.I * w / (‖w‖ : ℂ))

theorem invDiscCoord_zero (a : ℝ) : invDiscCoord a 0 = 0 := by simp [invDiscCoord]

theorem norm_invDiscCoord {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ‖invDiscCoord a w‖ = 2 * a * Real.artanh ‖w‖ := by
  unfold invDiscCoord
  by_cases hw : w = 0
  · simp [hw]
  · have hart : 0 ≤ Real.artanh ‖w‖ := Real.artanh_nonneg (norm_nonneg w)
    simp only [norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    rw [div_self (norm_ne_zero_iff.mpr hw), mul_one, abs_of_nonneg hart, abs_of_pos ha]
    norm_num

theorem discCoord_invDiscCoord {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : ‖w‖ < 1) :
    discCoord a (invDiscCoord a w) = w := by
  by_cases hw0 : w = 0
  · rw [hw0, invDiscCoord_zero, discCoord_zero]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hart : Real.artanh ‖w‖ ≠ 0 := by
    intro h
    rcases Real.artanh_eq_zero_iff.mp h with h | h | h
    · linarith [norm_nonneg w]
    · exact hn h
    · linarith
  have hnorm : ‖invDiscCoord a w‖ = 2 * a * Real.artanh ‖w‖ := norm_invDiscCoord ha w
  have htanh : Real.tanh (‖invDiscCoord a w‖ / (2 * a)) = ‖w‖ := by
    rw [hnorm, mul_comm (2 * a), mul_div_assoc, div_self (by positivity), mul_one]
    exact Real.tanh_artanh ⟨by linarith [norm_nonneg w], hw⟩
  unfold discCoord
  rw [htanh, hnorm]
  unfold invDiscCoord
  have h2 : ((2 * a * Real.artanh ‖w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by positivity) hart)
  have hwc : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem invDiscCoord_discCoord {a : ℝ} (ha : 0 < a) (v : ℂ) :
    invDiscCoord a (discCoord a v) = v := by
  by_cases hv : v = 0
  · rw [hv, discCoord_zero, invDiscCoord_zero]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : ‖discCoord a v‖ = Real.tanh (‖v‖ / (2 * a)) := norm_discCoord_of_pos ha v
  have hart : Real.artanh ‖discCoord a v‖ = ‖v‖ / (2 * a) := by
    rw [hnorm, Real.artanh_tanh]
  have htanh : Real.tanh (‖v‖ / (2 * a)) ≠ 0 := by
    intro h
    have := Real.artanh_tanh (‖v‖ / (2 * a))
    rw [h, Real.artanh_zero] at this
    have : ‖v‖ = 0 := by
      have h2 : (0 : ℝ) < 2 * a := by positivity
      field_simp at this
      linarith
    exact hn this
  unfold invDiscCoord
  rw [hart, hnorm]
  unfold discCoord
  have hvc : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hscal : 2 * a * (‖v‖ / (2 * a)) = ‖v‖ := by field_simp
  rw [hscal]
  generalize Real.tanh (‖v‖ / (2 * a)) = t at htanh ⊢
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htanh
  have hI : Complex.I * (-Complex.I * (v / (‖v‖ : ℂ)) * (t : ℂ)) = v / (‖v‖ : ℂ) * (t : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hI, mul_div_cancel_right₀ _ htc, mul_div_cancel₀ _ hvc]

/-- `artanh` is continuous on `(-1, 1)`. -/
theorem continuousOn_artanh : ContinuousOn Real.artanh (Set.Ioo (-1) 1) := by
  have h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, Real.artanh x = Real.log ((1 + x) / (1 - x)) / 2 := by
    intro x hx
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)]
    ring
  refine ContinuousOn.congr ?_ h
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.log ?_ ?_
  · exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun x hx => sub_ne_zero.mpr (ne_of_gt hx.2)
  · intro x hx
    exact (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

theorem continuousOn_invDiscCoord {a : ℝ} (ha : 0 < a) :
    ContinuousOn (invDiscCoord a) (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  by_cases hw0 : w = 0
  · subst hw0
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, invDiscCoord_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h : Filter.Tendsto (fun w : ℂ => 2 * a * Real.artanh ‖w‖) (nhds 0) (nhds 0) := by
      have : (0 : ℝ) = 2 * a * Real.artanh ‖(0 : ℂ)‖ := by simp
      rw [this]
      refine (continuousAt_const.mul ?_)
      exact (continuousOn_artanh.continuousAt (isOpen_Ioo.mem_nhds (by
        simp only [norm_zero]; exact ⟨by norm_num, by norm_num⟩))).comp
        continuous_norm.continuousAt
    exact h.congr fun w => (norm_invDiscCoord ha w).symm
  · refine ContinuousAt.continuousWithinAt ?_
    unfold invDiscCoord
    have hart : ContinuousAt (fun w : ℂ => Real.artanh ‖w‖) w :=
      (continuousOn_artanh.continuousAt (isOpen_Ioo.mem_nhds
        ⟨by linarith [norm_nonneg w], hw⟩)).comp continuous_norm.continuousAt
    have h1 : ContinuousAt (fun w : ℂ => ((2 * a * Real.artanh ‖w‖ : ℝ) : ℂ)) w :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hart)
    have h2 : ContinuousAt (fun w : ℂ => Complex.I * w / (‖w‖ : ℂ)) w :=
      (continuousAt_const.mul continuousAt_id).div
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
    exact h1.mul h2

/-- The Cayley map of the unit disc onto the upper half-plane, centred at `p`. -/
def cayley (p : ℍ) (w : ℂ) : ℂ :=
  (p.re : ℂ) + (p.im : ℂ) * Complex.I * (1 + w) / (1 - w)

/-- The inverse Cayley map `z ↦ (z - p)/(z - p̄)`. -/
def cayleyInv (p : ℍ) (z : ℂ) : ℂ :=
  (z - (p.re : ℂ) - (p.im : ℂ) * Complex.I) / (z - (p.re : ℂ) + (p.im : ℂ) * Complex.I)

theorem coe_eq_re_add_im (p : ℍ) : (p : ℂ) = (p.re : ℂ) + (p.im : ℂ) * Complex.I :=
  (UpperHalfPlane.re_add_im p).symm

theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : (1 : ℂ) - w ≠ 0 := by
  intro h
  have : w = 1 := (sub_eq_zero.mp h).symm
  rw [this, norm_one] at hw
  exact lt_irrefl _ hw

theorem cayley_zero (p : ℍ) : cayley p 0 = p := by
  rw [coe_eq_re_add_im]
  simp [cayley]

theorem cayley_im (p : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    (cayley p w).im = p.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1 : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  have hw2 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hd2 : ‖(1 : ℂ) - w‖ ^ 2 = (1 - w.re) * (1 - w.re) + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  have hpos : (1 - w.re) * (1 - w.re) + w.im * w.im ≠ 0 := by
    rw [← hd2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)
  unfold cayley
  rw [hw2, hd2, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_im, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re,
    Complex.sub_im, mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero, zero_sub]
  field_simp
  ring

theorem cayley_im_pos (p : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayley p w).im := by
  rw [cayley_im p hw]
  have h1 : (0 : ℝ) < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h2 : (0 : ℝ) < ‖(1 : ℂ) - w‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw)
  have := p.im_pos
  positivity

theorem cayley_sub_coe (p : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    cayley p w - (p : ℂ) = (p.im : ℂ) * Complex.I * (2 * w) / (1 - w) := by
  have h1 : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  rw [coe_eq_re_add_im]
  unfold cayley
  field_simp
  ring

theorem norm_cayley_sub_coe (p : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖cayley p w - (p : ℂ)‖ = 2 * p.im * ‖w‖ / ‖1 - w‖ := by
  rw [cayley_sub_coe p hw, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.im_pos, Complex.norm_ofNat]
  ring

theorem cayleyInv_denom_ne_zero (p : ℍ) {z : ℂ} (hz : 0 < z.im) :
    z - (p.re : ℂ) + (p.im : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.zero_im] at this
  linarith [p.im_pos]

theorem norm_cayleyInv_lt_one (p : ℍ) {z : ℂ} (hz : 0 < z.im) : ‖cayleyInv p z‖ < 1 := by
  unfold cayleyInv
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (cayleyInv_denom_ne_zero p hz))]
  have hsq : ‖z - (p.re : ℂ) - (p.im : ℂ) * Complex.I‖ ^ 2 <
      ‖z - (p.re : ℂ) + (p.im : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.sub_im,
      Complex.mul_im, zero_add, add_zero, zero_mul]
    nlinarith [p.im_pos, hz]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

theorem cayley_cayleyInv (p : ℍ) {z : ℂ} (hz : 0 < z.im) : cayley p (cayleyInv p z) = z := by
  have hd := cayleyInv_denom_ne_zero p hz
  have h1 : (1 : ℂ) - cayleyInv p z ≠ 0 := one_sub_ne_zero_of_norm_lt_one (norm_cayleyInv_lt_one p hz)
  have hI : (p.im : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr p.im_pos.ne') Complex.I_ne_zero
  unfold cayley
  rw [add_div' _ _ _ h1, div_eq_iff h1]
  unfold cayleyInv
  field_simp
  ring

theorem cayleyInv_cayley (p : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : cayleyInv p (cayley p w) = w := by
  have h1 : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  have hd : cayley p w - (p.re : ℂ) + (p.im : ℂ) * Complex.I ≠ 0 :=
    cayleyInv_denom_ne_zero p (cayley_im_pos p hw)
  have hI : (p.im : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr p.im_pos.ne') Complex.I_ne_zero
  unfold cayleyInv
  rw [div_eq_iff hd]
  unfold cayley
  field_simp
  ring

theorem continuous_cayley_comp {X : Type*} [TopologicalSpace X] (p : ℍ) {f : X → ℂ}
    (hf : Continuous f) (hlt : ∀ x, ‖f x‖ < 1) : Continuous fun x => cayley p (f x) := by
  unfold cayley
  refine continuous_const.add ((continuous_const.mul (continuous_const.add hf)).div
    (continuous_const.sub hf) fun x => one_sub_ne_zero_of_norm_lt_one (hlt x))

theorem continuous_cayleyInv_coe (p : ℍ) : Continuous fun z : ℍ => cayleyInv p (z : ℂ) := by
  unfold cayleyInv
  exact ((UpperHalfPlane.continuous_coe.sub continuous_const).sub continuous_const).div
    ((UpperHalfPlane.continuous_coe.sub continuous_const).add continuous_const)
    fun z : ℍ => cayleyInv_denom_ne_zero p z.im_pos

/-- The hyperbolic exponential map at `p`: tangent vectors to points, through the disc
coordinate and the Cayley map centred at `p`. -/
def hyperbolicExp (p : UpperHalfPlane) : ℂ ≃ₜ UpperHalfPlane where
  toFun v := UpperHalfPlane.mk (cayley p (discCoord p.im v)) (cayley_im_pos p (norm_discCoord_lt_one _ v))
  invFun z := invDiscCoord p.im (cayleyInv p z)
  left_inv v := by
    simp only
    rw [cayleyInv_cayley p (norm_discCoord_lt_one _ v), invDiscCoord_discCoord p.im_pos]
  right_inv z := by
    apply UpperHalfPlane.ext
    simp only
    rw [UpperHalfPlane.coe_mk, discCoord_invDiscCoord p.im_pos (norm_cayleyInv_lt_one p z.im_pos),
      cayley_cayleyInv p z.im_pos]
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact continuous_cayley_comp p (continuous_discCoord p.im) fun v => norm_discCoord_lt_one _ v
  continuous_invFun :=
    (continuousOn_invDiscCoord p.im_pos).comp_continuous (continuous_cayleyInv_coe p)
      fun z => by rw [Metric.mem_ball, dist_zero_right]; exact norm_cayleyInv_lt_one p z.im_pos

theorem hyperbolicExp_coe (p : UpperHalfPlane) (v : ℂ) :
    (hyperbolicExp p v : ℂ) = cayley p (discCoord p.im v) :=
  rfl

theorem hyperbolicExp_zero (p : UpperHalfPlane) : hyperbolicExp p 0 = p := by
  apply UpperHalfPlane.ext
  rw [hyperbolicExp_coe, discCoord_zero, cayley_zero]

theorem hyperbolicExp_formula (p : UpperHalfPlane) (v : ℂ) (_hv : v ≠ 0) :
    (hyperbolicExp p v : ℂ) =
      let w : ℂ := -Complex.I * (v / (‖v‖ : ℂ)) * (Real.tanh (‖v‖ / (2*p.im)) : ℂ)
      (p.re : ℂ) + (p.im : ℂ) * Complex.I * (1+w)/(1-w) :=
  rfl

theorem hyperbolicExp_symm_apply (p : UpperHalfPlane) (z : UpperHalfPlane) :
    (hyperbolicExp p).symm z = invDiscCoord p.im (cayleyInv p z) :=
  rfl

/-- The hyperbolic distance from `p` to `exp_p v` is `‖v‖ / im p`. -/
theorem hyperbolicExp_distance (p : UpperHalfPlane) (v : ℂ) : dist p (hyperbolicExp p v) = ‖v‖ / p.im := by
  set w := discCoord p.im v with hw
  have hw1 : ‖w‖ < 1 := norm_discCoord_lt_one _ v
  have hwt : ‖w‖ = Real.tanh (‖v‖ / (2 * p.im)) := norm_discCoord_of_pos p.im_pos v
  have ha := p.im_pos
  have hdn : (0 : ℝ) < ‖(1 : ℂ) - w‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw1)
  have h1w : (0 : ℝ) < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [UpperHalfPlane.dist_eq, Complex.dist_eq, hyperbolicExp_coe, ← hw, norm_sub_rev,
    norm_cayley_sub_coe p hw1]
  have him : (hyperbolicExp p v).im = p.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hyperbolicExp_coe, ← hw, cayley_im p hw1]
  rw [him]
  have hsqrt : √(p.im * (p.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2)) = p.im * √(1 - ‖w‖ ^ 2) / ‖1 - w‖ := by
    rw [show p.im * (p.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2) = (p.im / ‖1 - w‖) ^ 2 * (1 - ‖w‖ ^ 2) by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  rw [hsqrt]
  have hsinh : 2 * p.im * ‖w‖ / ‖1 - w‖ / (2 * (p.im * √(1 - ‖w‖ ^ 2) / ‖1 - w‖)) =
      Real.sinh (‖v‖ / (2 * p.im)) := by
    have hs : (0 : ℝ) < √(1 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr h1w
    rw [← Real.artanh_tanh (‖v‖ / (2 * p.im)), Real.sinh_artanh
      ⟨by linarith [Real.neg_one_lt_tanh (‖v‖ / (2 * p.im))], Real.tanh_lt_one _⟩, ← hwt]
    field_simp
  rw [hsinh, Real.arsinh_sinh]
  field_simp

/-- The radial contraction of `ℍ` to `p`, `r_s(exp_p v) = exp_p((1 - s) v)`. -/
def radialContraction (p : UpperHalfPlane) : C(unitInterval × UpperHalfPlane,UpperHalfPlane) :=
  ⟨fun z => hyperbolicExp p ((1-z.1.val) • (hyperbolicExp p).symm z.2), by fun_prop⟩

theorem radialContraction_apply (p : UpperHalfPlane) (s : unitInterval) (z : UpperHalfPlane) :
    radialContraction p (s,z) = hyperbolicExp p ((1 - s.val) • (hyperbolicExp p).symm z) :=
  rfl

theorem radial_zero (p z : UpperHalfPlane) : radialContraction p (0,z) = z := by
  rw [radialContraction_apply]
  simp

theorem radial_one (p z : UpperHalfPlane) : radialContraction p (1,z) = p := by
  rw [radialContraction_apply]
  simp [hyperbolicExp_zero]

theorem hyperbolicExp_symm_self (p : UpperHalfPlane) : (hyperbolicExp p).symm p = 0 := by
  have h := (hyperbolicExp p).symm_apply_apply 0
  rwa [hyperbolicExp_zero] at h

theorem radial_center (p : UpperHalfPlane) (s : unitInterval) : radialContraction p (s,p) = p := by
  rw [radialContraction_apply, hyperbolicExp_symm_self, smul_zero, hyperbolicExp_zero]

/-- The radial contraction shrinks every disc about `p` into itself. -/
theorem radial_shrinks (p : UpperHalfPlane) (r : ℝ) (s : unitInterval) (z : UpperHalfPlane)
    (hz : z ∈ Metric.ball p r) : radialContraction p (s,z) ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_comm] at hz ⊢
  rw [radialContraction_apply, hyperbolicExp_distance]
  have hz' : dist p z = ‖(hyperbolicExp p).symm z‖ / p.im := by
    conv_lhs => rw [← (hyperbolicExp p).apply_symm_apply z]
    exact hyperbolicExp_distance p _
  rw [hz'] at hz
  have h1 : 0 ≤ 1 - s.val := by linarith [s.property.2]
  have h2 : 1 - s.val ≤ 1 := by linarith [s.property.1]
  calc ‖(1 - s.val) • (hyperbolicExp p).symm z‖ / p.im
      = (1 - s.val) * (‖(hyperbolicExp p).symm z‖ / p.im) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, mul_div_assoc]
    _ ≤ ‖(hyperbolicExp p).symm z‖ / p.im := by
        have := div_nonneg (norm_nonneg ((hyperbolicExp p).symm z)) p.im_pos.le
        nlinarith
    _ < r := hz

/-! ### Equivariance under Möbius transformations fixing the centre -/

open scoped MatrixGroups in
/-- The denominator `c z + d` of a Möbius transformation. -/
def slDenom (m : SL(2, ℝ)) (z : ℂ) : ℂ := ((m 1 0 : ℝ) : ℂ) * z + ((m 1 1 : ℝ) : ℂ)

open scoped MatrixGroups in
theorem sl_smul_coe (m : SL(2, ℝ)) (z : UpperHalfPlane) :
    ((m • z : UpperHalfPlane) : ℂ) = (((m 0 0 : ℝ) : ℂ) * z + ((m 0 1 : ℝ) : ℂ)) / slDenom m z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, slDenom]

open scoped MatrixGroups in
theorem sl_det (m : SL(2, ℝ)) : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
  have h := m.2
  rwa [Matrix.det_fin_two] at h

open scoped MatrixGroups in
theorem slDenom_ne_zero (m : SL(2, ℝ)) {z : ℂ} (hz : z.im ≠ 0) : slDenom m z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [slDenom, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have hc : m 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact h0
    · exact absurd h0 hz
  have hre := congrArg Complex.re h
  simp only [slDenom, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, hc, zero_add] at hre
  have hdet := sl_det m
  rw [hc, hre] at hdet
  norm_num at hdet

open scoped MatrixGroups in
/-- `m z - m w = (z - w)/((c z + d)(c w + d))`. -/
theorem sl_sub_sl (m : SL(2, ℝ)) {z w : ℂ} (hz : slDenom m z ≠ 0) (hw : slDenom m w ≠ 0) :
    (((m 0 0 : ℝ) : ℂ) * z + ((m 0 1 : ℝ) : ℂ)) / slDenom m z -
      (((m 0 0 : ℝ) : ℂ) * w + ((m 0 1 : ℝ) : ℂ)) / slDenom m w =
      (z - w) / (slDenom m z * slDenom m w) := by
  have hdet : ((m 0 0 : ℝ) : ℂ) * ((m 1 1 : ℝ) : ℂ) - ((m 0 1 : ℝ) : ℂ) * ((m 1 0 : ℝ) : ℂ) = 1 := by
    exact_mod_cast sl_det m
  rw [div_sub_div _ _ hz hw]
  congr 1
  unfold slDenom
  linear_combination (z - w) * hdet

open scoped MatrixGroups in
/-- The rotation factor of a Möbius transformation fixing `p`, in the disc coordinate. -/
def rotationFactor (p : UpperHalfPlane) (m : SL(2, ℝ)) : ℂ :=
  slDenom m (starRingEnd ℂ (p : ℂ)) / slDenom m (p : ℂ)

open scoped MatrixGroups in
theorem slDenom_conj (m : SL(2, ℝ)) (z : ℂ) : slDenom m (starRingEnd ℂ z) = starRingEnd ℂ (slDenom m z) := by
  unfold slDenom
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

open scoped MatrixGroups in
theorem norm_rotationFactor (p : UpperHalfPlane) (m : SL(2, ℝ)) : ‖rotationFactor p m‖ = 1 := by
  unfold rotationFactor
  rw [slDenom_conj, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (slDenom_ne_zero m p.im_pos.ne'))]

open scoped MatrixGroups in
theorem sl_smul_conj (m : SL(2, ℝ)) (p : UpperHalfPlane) (hm : m • p = p) :
    (((m 0 0 : ℝ) : ℂ) * starRingEnd ℂ (p : ℂ) + ((m 0 1 : ℝ) : ℂ)) / slDenom m (starRingEnd ℂ (p : ℂ)) =
      starRingEnd ℂ (p : ℂ) := by
  have h : starRingEnd ℂ ((m • p : UpperHalfPlane) : ℂ) = starRingEnd ℂ (p : ℂ) :=
    congrArg (fun z : UpperHalfPlane => starRingEnd ℂ (z : ℂ)) hm
  rw [sl_smul_coe, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    ← slDenom_conj] at h
  exact h

open scoped MatrixGroups in
theorem cayleyInv_sl_smul (p : UpperHalfPlane) (m : SL(2, ℝ)) (hm : m • p = p) (z : UpperHalfPlane) :
    cayleyInv p ((m • z : UpperHalfPlane) : ℂ) = rotationFactor p m * cayleyInv p (z : ℂ) := by
  have hp : (p.re : ℂ) + (p.im : ℂ) * Complex.I = (p : ℂ) := UpperHalfPlane.re_add_im p
  have hpbar : (p.re : ℂ) - (p.im : ℂ) * Complex.I = starRingEnd ℂ (p : ℂ) := by
    apply Complex.ext <;> simp
  have hpim : (starRingEnd ℂ (p : ℂ)).im ≠ 0 := by
    rw [Complex.conj_im]; exact neg_ne_zero.mpr p.im_pos.ne'
  have hdz : slDenom m (z : ℂ) ≠ 0 := slDenom_ne_zero m z.im_pos.ne'
  have hdp : slDenom m (p : ℂ) ≠ 0 := slDenom_ne_zero m p.im_pos.ne'
  have hdpb : slDenom m (starRingEnd ℂ (p : ℂ)) ≠ 0 := slDenom_ne_zero m hpim
  have hz1 : (z : ℂ) - starRingEnd ℂ (p : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, UpperHalfPlane.coe_im] at this
    linarith [z.im_pos, p.im_pos]
  have hmz : ((m • z : UpperHalfPlane) : ℂ) - (p : ℂ) = ((z : ℂ) - p) / (slDenom m z * slDenom m p) := by
    conv_lhs => rw [← hm]
    rw [sl_smul_coe, sl_smul_coe]
    exact sl_sub_sl m hdz hdp
  have hmzb : ((m • z : UpperHalfPlane) : ℂ) - starRingEnd ℂ (p : ℂ) =
      ((z : ℂ) - starRingEnd ℂ (p : ℂ)) / (slDenom m z * slDenom m (starRingEnd ℂ (p : ℂ))) := by
    conv_lhs => rw [← sl_smul_conj m p hm]
    rw [sl_smul_coe]
    exact sl_sub_sl m hdz hdpb
  have e1 : ∀ w : ℂ, w - (p.re : ℂ) - (p.im : ℂ) * Complex.I = w - (p : ℂ) := fun w => by
    rw [sub_sub, hp]
  have e2 : ∀ w : ℂ, w - (p.re : ℂ) + (p.im : ℂ) * Complex.I = w - starRingEnd ℂ (p : ℂ) :=
    fun w => by rw [← hpbar]; ring
  unfold cayleyInv
  rw [e1, e2, e1, e2, hmz, hmzb]
  unfold rotationFactor
  field_simp

theorem invDiscCoord_mul_of_norm_eq_one (a : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    invDiscCoord a (u * w) = u * invDiscCoord a w := by
  unfold invDiscCoord
  rw [norm_mul, hu, one_mul]
  ring

open scoped MatrixGroups in
theorem hyperbolicExp_symm_sl_smul (p : UpperHalfPlane) (m : SL(2, ℝ)) (hm : m • p = p) (z : UpperHalfPlane) :
    (hyperbolicExp p).symm (m • z) = rotationFactor p m * (hyperbolicExp p).symm z := by
  rw [hyperbolicExp_symm_apply, hyperbolicExp_symm_apply, cayleyInv_sl_smul p m hm,
    invDiscCoord_mul_of_norm_eq_one _ (norm_rotationFactor p m)]

open scoped MatrixGroups in
theorem hyperbolicExp_sl_smul (p : UpperHalfPlane) (m : SL(2, ℝ)) (hm : m • p = p) (v : ℂ) :
    m • hyperbolicExp p v = hyperbolicExp p (rotationFactor p m * v) := by
  apply (hyperbolicExp p).symm.injective
  rw [hyperbolicExp_symm_sl_smul p m hm, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

open scoped MatrixGroups in
/-- The radial contraction commutes with the Möbius transformations fixing the centre. -/
theorem radialContraction_sl_smul (p : UpperHalfPlane) (m : SL(2, ℝ)) (hm : m • p = p)
    (s : unitInterval) (z : UpperHalfPlane) :
    radialContraction p (s, m • z) = m • radialContraction p (s, z) := by
  rw [radialContraction_apply, radialContraction_apply, hyperbolicExp_symm_sl_smul p m hm,
    hyperbolicExp_sl_smul p m hm, mul_smul_comm]

end HyperbolicExp

end StabilizerNeighborhood

end
