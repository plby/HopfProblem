/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.LatticeModel
import Lib.Topology.Covering.Quotient

/-!
# The lattice covering of a torus

For a discrete `ℤ`-submodule `Λ` of a real normed space `E`, the quotient map `E → E / Λ` is an
open covering map and a local diffeomorphism for the quotient charts.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data

/-- Local inverses of the real quotient map are smooth. -/
private theorem contMDiffOn_localInverse (L : Submodule ℤ E) [DiscreteTopology L] (a : E) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      ((DiscreteQuotient.quotient_localHomeomorph L).localInverseAt a)
      ((DiscreteQuotient.quotient_localHomeomorph L).localInverseAt a).source := by
  set e := (DiscreteQuotient.quotient_localHomeomorph L).localInverseAt a
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply DiscreteQuotient.contMDiffAt_of_comp_mkQ L 𝓘(ℝ, E) ∞ y
  have hw : L.mkQ (DiscreteQuotient.chart L y y) = y :=
    DiscreteQuotient.mkQ_chart L y y (mem_chart_source E y)
  have hopen : IsOpen (L.mkQ ⁻¹' e.source) := e.open_source.preimage L.continuous_mkQ
  have hmem : DiscreteQuotient.chart L y y ∈ L.mkQ ⁻¹' e.source := by
    change L.mkQ _ ∈ e.source
    rw [hw]
    exact hy
  have h : ContDiffOn ℝ ∞ (e ∘ L.mkQ) (L.mkQ ⁻¹' e.source) := by
    apply contDiffOn_of_sub_mem_discrete L
    · exact e.continuousOn.comp L.continuous_mkQ.continuousOn (fun z hz => hz)
    · intro z hz
      have h := (DiscreteQuotient.quotient_localHomeomorph L).apply_localInverseAt_of_mem
        (x := a) (y := L.mkQ z) hz
      exact (Submodule.Quotient.eq L).mp h
  exact (h.contDiffAt (hopen.mem_nhds hmem)).contMDiffAt

/-- The quotient map of a discrete lattice is an open covering map. -/
theorem lattice_covering (D : Data E) [DiscreteTopology D.lattice] :
    IsCoveringMap (D.lattice.mkQ : E → D.Fibre) ∧ IsOpenMap (D.lattice.mkQ : E → D.Fibre) := by
  have : DiscreteTopology D.lattice.toAddSubgroup := inferInstanceAs (DiscreteTopology D.lattice)
  refine ⟨?_, D.lattice.isOpenMap_mkQ⟩
  exact (AddSubgroup.isAddQuotientCoveringMap_of_comm D.lattice.toAddSubgroup
    DiscreteTopology.isDiscrete).isCoveringMap

/-- The torus is a smooth manifold and the quotient map is a smooth local diffeomorphism. -/
theorem lattice_smooth (D : Data E) [DiscreteTopology D.lattice] :
    IsManifold (𝓘(ℝ, E)) ∞ D.Fibre ∧
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (D.lattice.mkQ : E → D.Fibre) ∧
      IsLocalDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (D.lattice.mkQ : E → D.Fibre) := by
  refine ⟨DiscreteQuotient.isManifold D.lattice ∞, DiscreteQuotient.contMDiff_mkQ D.lattice ∞, ?_⟩
  intro x
  set hq := DiscreteQuotient.quotient_localHomeomorph D.lattice
  let Φ : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) E D.Fibre ∞ :=
    { toPartialEquiv := (hq.localInverseAt x).symm.toPartialEquiv
      open_source := (hq.localInverseAt x).open_target
      open_target := (hq.localInverseAt x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (hq.localInverseAt x).symm
          (hq.localInverseAt x).target
        rw [hq.localInverseAt_symm]
        exact (DiscreteQuotient.contMDiff_mkQ D.lattice ∞).contMDiffOn
      contMDiffOn_invFun := contMDiffOn_localInverse D.lattice x }
  refine ⟨Φ, hq.self_mem_localInverseAt_target, ?_⟩
  intro y _
  change D.lattice.mkQ y = (hq.localInverseAt x).symm y
  rw [hq.localInverseAt_symm]

/-- Balls of a fixed positive radius about distinct lattice points are disjoint. -/
theorem lattice_disjoint_balls (D : Data E) [DiscreteTopology D.lattice] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l m : D.lattice, l ≠ m →
      Disjoint (Metric.ball (l : E) ε) (Metric.ball (m : E) ε) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set D.lattice)) 0 rfl
  refine ⟨r / 2, half_pos hr, fun l m hlm => ?_⟩
  rw [Set.disjoint_left]
  intro z hzl hzm
  apply hlm
  have hdist : dist (l - m) (0 : D.lattice) < r := by
    rw [dist_zero_right]
    change ‖((l - m : D.lattice) : E)‖ < r
    rw [Metric.mem_ball] at hzl hzm
    calc ‖((l - m : D.lattice) : E)‖ = ‖(l : E) - m‖ := rfl
      _ = dist (l : E) m := (dist_eq_norm _ _).symm
      _ ≤ dist (l : E) z + dist z m := dist_triangle _ _ _
      _ < r / 2 + r / 2 := by rw [dist_comm] at hzl; exact add_lt_add hzl hzm
      _ = r := add_halves r
  have h0 : l - m = 0 := hball hdist
  exact sub_eq_zero.mp h0

/-- The parallelepiped of a basis spanning the lattice is compact and maps onto the torus. -/
theorem parallelepiped_surjective (D : Data E) {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℝ E) (hb : Submodule.span ℤ (Set.range b) = D.lattice) :
    IsCompact (parallelepiped b) ∧ D.lattice.mkQ '' parallelepiped b = Set.univ := by
  refine ⟨by simpa using b.parallelepiped.isCompact, ?_⟩
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := D.lattice.mkQ_surjective y
  refine ⟨ZSpan.fract b x, ZSpan.fundamentalDomain_subset_parallelepiped b
    (ZSpan.fract_mem_fundamentalDomain b x), ?_⟩
  apply (Submodule.Quotient.eq D.lattice).mpr
  rw [ZSpan.fract_apply, sub_sub_cancel_left, ← hb]
  exact Submodule.neg_mem _ (ZSpan.floor b x).2

/-- A full lattice has a compact set of representatives. -/
theorem compact_fundamental_domain (D : Data E) [FiniteDimensional ℝ E]
    [DiscreteTopology D.lattice] [IsZLattice ℝ D.lattice] :
    ∃ K : Set E, IsCompact K ∧ D.lattice.mkQ '' K = Set.univ := by
  let b := (Module.Free.chooseBasis ℤ D.lattice).ofZLatticeBasis ℝ D.lattice
  exact ⟨_, D.parallelepiped_surjective b
    ((Module.Free.chooseBasis ℤ D.lattice).ofZLatticeBasis_span ℝ)⟩

/-- The torus of a full lattice is Hausdorff, second countable and compact. -/
theorem fibre_topology (D : Data E) [FiniteDimensional ℝ E]
    [DiscreteTopology D.lattice] [IsZLattice ℝ D.lattice] :
    T2Space D.Fibre ∧ SecondCountableTopology D.Fibre ∧ CompactSpace D.Fibre := by
  have hclosed : IsClosed (D.lattice : Set E) :=
    @AddSubgroup.isClosed_of_discrete _ _ _ _ _ D.lattice.toAddSubgroup
      (inferInstanceAs (DiscreteTopology D.lattice))
  refine ⟨?_, ?_, ?_⟩
  · have : IsClosed (D.lattice.toAddSubgroup : Set E) := hclosed
    exact inferInstanceAs (T2Space (E ⧸ D.lattice.toAddSubgroup))
  · exact inferInstanceAs (SecondCountableTopology (E ⧸ D.lattice.toAddSubgroup))
  · obtain ⟨K, hK, hKu⟩ := D.compact_fundamental_domain
    refine ⟨?_⟩
    rw [← hKu]
    exact hK.image D.lattice.continuous_mkQ

/-- A map from a simply connected, locally path-connected space into the torus has a unique
continuous lift through a prescribed point of the fibre. -/
theorem lift_unique (D : Data E) [DiscreteTopology D.lattice]
    {U : Type v} [TopologicalSpace U] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (f : C(U, D.Fibre)) (a : U) (x : E) (hx : D.lattice.mkQ x = f a) :
    ∃! b : C(U, E), b a = x ∧ ∀ y, D.lattice.mkQ (b y) = f y := by
  obtain ⟨b, ⟨hba, hbf⟩, huniq⟩ :=
    (D.lattice_covering.1).existsUnique_continuousMap_lifts f a x hx
  refine ⟨b, ⟨hba, fun y => congrFun hbf y⟩, ?_⟩
  rintro b' ⟨hb'a, hb'f⟩
  exact huniq b' ⟨hb'a, funext hb'f⟩

/-- Two lifts of the same map on a connected space differ by one lattice vector. -/
theorem lifts_differ (D : Data E) [DiscreteTopology D.lattice]
    {U : Type v} [TopologicalSpace U] [ConnectedSpace U]
    (b b' : C(U, E)) (h : ∀ y, D.lattice.mkQ (b y) = D.lattice.mkQ (b' y)) :
    ∃ l : D.lattice, ∀ y, b' y = b y + l := by
  let g : U → D.lattice := fun y => ⟨b' y - b y, (Submodule.Quotient.eq D.lattice).mp (h y).symm⟩
  have hg : Continuous g := ((b'.continuous.sub b.continuous)).subtype_mk _
  obtain ⟨y₀⟩ := (inferInstance : Nonempty U)
  refine ⟨g y₀, fun y => ?_⟩
  have hc : g y = g y₀ := PreconnectedSpace.constant inferInstance hg
  have := congrArg Subtype.val hc
  simp only [g] at this
  change b' y = b y + (b' y₀ - b y₀)
  rw [← this]
  abel

/-- A continuous lift of a smooth map into the torus is smooth. -/
theorem lift_smooth (D : Data E) [DiscreteTopology D.lattice]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {U : Type*} [TopologicalSpace U] [ChartedSpace H U]
    (I : ModelWithCorners ℝ F H) (f : U → D.Fibre) (b : C(U, E))
    (hf : ContMDiff I (𝓘(ℝ, E)) ∞ f) (hb : ∀ y, D.lattice.mkQ (b y) = f y) :
    ContMDiff I (𝓘(ℝ, E)) ∞ b := by
  intro y
  set hq := DiscreteQuotient.quotient_localHomeomorph D.lattice
  set e := hq.localInverseAt (b y)
  have hsrc : f y ∈ e.source := by
    rw [← hb y]
    exact hq.apply_self_mem_localInverseAt_source
  have hsmooth : ContMDiffAt I (𝓘(ℝ, E)) ∞ (e ∘ f) y :=
    ((contMDiffOn_localInverse D.lattice (b y)).contMDiffAt (e.open_source.mem_nhds hsrc)).comp
      y (hf y)
  apply hsmooth.congr_of_eventuallyEq
  have htgt : ∀ᶠ z in 𝓝 y, b z ∈ e.target :=
    b.continuous.continuousAt (e.open_target.mem_nhds hq.self_mem_localInverseAt_target)
  filter_upwards [htgt] with z hz
  rw [Function.comp_apply, ← hb z]
  have h1 := e.right_inv hz
  have h2 : e.symm (b z) = D.lattice.mkQ (b z) := congrFun (hq.localInverseAt_symm (b y)) (b z)
  rw [h2] at h1
  exact h1.symm

end Data

end MappingTorus.LatticeModel

end
