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

end StabilizerNeighborhood

end
