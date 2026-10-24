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

/-- A continuous map differing from the identity by values in a discrete submodule is smooth. -/
private theorem contDiffOn_of_sub_mem (L : Submodule ℤ E) [DiscreteTopology L] {f : E → E}
    {s : Set E} (hf : ContinuousOn f s) (hL : ∀ x ∈ s, f x - x ∈ L) :
    ContDiffOn ℝ ∞ f s := by
  let g : s → L := fun x => ⟨f x - x, hL x x.property⟩
  have hg : Continuous g := (hf.domRestrict.sub continuous_subtype_val).subtype_mk _
  have hg' : IsLocallyConstant g := (IsLocallyConstant.iff_continuous g).mpr hg
  intro x hx
  have heq : ∀ᶠ y in 𝓝[s] x, f y - y = f x - x := by
    apply (eventually_nhds_subtype_iff s ⟨x, hx⟩ _).mp
    exact (hg'.eventually_eq ⟨x, hx⟩).mono fun y hy => congrArg Subtype.val hy
  apply
    (contDiff_id.add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq_of_mem (s := s) (f :=
      fun y => y + (f x - x)) ?_ hx
  exact heq.mono fun y hy => (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)

/-- The torus is a real smooth manifold for the quotient charts. -/
private theorem isManifold_fibre (L : Submodule ℤ E) [DiscreteTopology L] :
    IsManifold (𝓘(ℝ, E)) ∞ (E ⧸ L) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  have h :=
    contDiffOn_of_sub_mem L
      ((DiscreteQuotient.chart L x).symm.trans (DiscreteQuotient.chart L y)).continuousOn
      (DiscreteQuotient.transition_sub_mem L x y)
  simpa using h

/-- The real quotient map is smooth. -/
private theorem contMDiff_mkQ (L : Submodule ℤ E) [DiscreteTopology L] :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (L.mkQ : E → E ⧸ L) := by
  have := isManifold_fibre L
  apply contMDiff_iff.mpr
  refine ⟨L.continuous_mkQ, ?_⟩
  intro x y
  have h : ContDiffOn ℝ ∞ (DiscreteQuotient.chart L y ∘ L.mkQ)
      (L.mkQ ⁻¹' (DiscreteQuotient.chart L y).source) := by
    apply contDiffOn_of_sub_mem L
    · exact (DiscreteQuotient.chart L y).continuousOn.comp L.continuous_mkQ.continuousOn
        (fun z hz => hz)
    · intro z hz
      exact (Submodule.Quotient.eq L).mp (DiscreteQuotient.mkQ_chart L y (L.mkQ z) hz)
  have hchart : chartAt E y = DiscreteQuotient.chart L y := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, chartAt_self_eq] using h

/-- A map out of the torus is smooth at a point when its composition with the quotient map is
smooth at the chart image of that point. -/
private theorem contMDiffAt_of_comp_mkQ (L : Submodule ℤ E) [DiscreteTopology L] {f : E ⧸ L → E}
    (x : E ⧸ L) (hf : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (f ∘ L.mkQ)
      (DiscreteQuotient.chart L x x)) :
    ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ f x := by
  rw [contMDiffAt_iff_source]
  have hchart : chartAt E x = DiscreteQuotient.chart L x := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, DiscreteQuotient.chart_symm] using
    (hf.contMDiffWithinAt (s := Set.univ))

/-- Local inverses of the real quotient map are smooth. -/
private theorem contMDiffOn_localInverse (L : Submodule ℤ E) [DiscreteTopology L] (a : E) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      ((DiscreteQuotient.quotient_localHomeomorph L).localInverseAt a)
      ((DiscreteQuotient.quotient_localHomeomorph L).localInverseAt a).source := by
  set e := (DiscreteQuotient.quotient_localHomeomorph L).localInverseAt a
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_of_comp_mkQ L y
  have hw : L.mkQ (DiscreteQuotient.chart L y y) = y :=
    DiscreteQuotient.mkQ_chart L y y (mem_chart_source E y)
  have hopen : IsOpen (L.mkQ ⁻¹' e.source) := e.open_source.preimage L.continuous_mkQ
  have hmem : DiscreteQuotient.chart L y y ∈ L.mkQ ⁻¹' e.source := by
    change L.mkQ _ ∈ e.source
    rw [hw]
    exact hy
  have h : ContDiffOn ℝ ∞ (e ∘ L.mkQ) (L.mkQ ⁻¹' e.source) := by
    apply contDiffOn_of_sub_mem L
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
  refine ⟨isManifold_fibre D.lattice, contMDiff_mkQ D.lattice, ?_⟩
  have := isManifold_fibre D.lattice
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
        exact (contMDiff_mkQ D.lattice).contMDiffOn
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
  have := isManifold_fibre D.lattice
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
