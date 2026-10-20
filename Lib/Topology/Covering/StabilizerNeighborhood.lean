/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.FiniteQuotientGeometry
import Lib.Topology.Covering.DiagonalQuotient
import Mathlib.GroupTheory.Coprod.Basic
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

end StabilizerNeighborhood

end
