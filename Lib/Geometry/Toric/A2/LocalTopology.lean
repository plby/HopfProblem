/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Sets.Opens
import Lib.Geometry.Toric.A2.Model

/-!
# Normal crossings and the local topology of the `A₂` cusp cap

Every point of the central fibre `W` has a neighbourhood in the cap on which `W` is the union of
`k` coordinate hyperplanes, `1 ≤ k ≤ 3` (`cap_normalCrossing`): lift the point to a chart of `Y`;
the action of `L` on the tube is free and properly discontinuous, so the quotient map
`Tube → Cap` is a covering map and the chart descends to an open partial homeomorphism of the
cap with `ℂ³`, on which the height is the product of the coordinates; shrinking the nonvanishing
coordinates away from zero, `W` becomes `∏_{i ∈ I} xᵢ = 0`.  In a polydisc centred at the point
the straight-line contraction preserves this union of hyperplanes, so `W` has a basis of
contractible open neighbourhoods (`fibre_contractible_basis`, `fibre_locallyContractible`); the
same chart gives contractible bases for the open tubes (`tube_locallyContractible`).

The fan has countably many charts, so `Y` and the cap are second countable; the cap is
Hausdorff (properly discontinuous action on the locally compact Hausdorff tube), locally compact,
hence regular, hence metrizable by the regular second-countable metrization theorem
(`cap_local_topology`); the central fibre and the tubes inherit metrics.

## Main definitions and results

* `Geometry.Toric.A2.NormalCrossingAt`: a function is a product of chart coordinates near a point.
* `Geometry.Toric.A2.cap_normalCrossing`: the height is a normal crossing at every point of `W`.
* `Geometry.Toric.A2.cap_local_topology` and the instances `cap_t2`, `cap_metric`,
  `cap_secondCountable`, `fibre_metric`, `tube_metric`.
* `Geometry.Toric.A2.fibre_locallyContractible`, `tube_locallyContractible`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### The glued threefold under the model hypotheses -/

instance instT2SpaceY [ModelHypotheses] : T2Space Y := ModelHypotheses.hausdorff

/-- The quotient map of the glued charts. -/
theorem isOpenMap_quotientMk [ModelHypotheses] :
    IsOpenMap (Quotient.mk (Setoid.ker chartInv) : Tri × C3 → Y) := by
  intro U hU
  have : Quotient.mk (Setoid.ker chartInv) '' U = ⋃ σ : Tri, chart σ '' (Prod.mk σ ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨⟨σ, x⟩, hx, rfl⟩
      exact mem_iUnion.mpr ⟨σ, x, hx, rfl⟩
    · intro hy
      obtain ⟨σ, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨(σ, x), hx, rfl⟩
  rw [this]
  exact isOpen_iUnion fun σ => (ModelHypotheses.charts σ).isOpenMap _
    (hU.preimage (continuous_const.prodMk continuous_id))

instance instSecondCountableY [ModelHypotheses] : SecondCountableTopology Y :=
  (isQuotientMap_quotient_mk' (s := Setoid.ker chartInv)).secondCountableTopology
    isOpenMap_quotientMk

instance instLocallyCompactY [ModelHypotheses] : LocallyCompactSpace Y := by
  refine ⟨fun y n hn => ?_⟩
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    change n ∈ 𝓝 (chart σ x) at hn
    rw [← (ModelHypotheses.charts σ).map_nhds_eq, Filter.mem_map] at hn
    obtain ⟨s, hs, hsn, hsc⟩ := LocallyCompactSpace.local_compact_nhds x _ hn
    exact ⟨chart σ '' s, (ModelHypotheses.charts σ).isOpenMap.image_mem_nhds hs,
      image_subset_iff.mpr hsn, hsc.image (ModelHypotheses.charts σ).continuous⟩

/-- The tube is open in `Y`. -/
theorem isOpen_tube : IsOpen {y : Y | ‖height y‖ < 1} :=
  isOpen_lt height.continuous.norm continuous_const

instance instLocallyCompactTube [ModelHypotheses] : LocallyCompactSpace Tube :=
  isOpen_tube.locallyCompactSpace

instance instSecondCountableTube [ModelHypotheses] : SecondCountableTopology Tube :=
  inferInstanceAs (SecondCountableTopology {y : Y | ‖height y‖ < 1})

instance instNonemptyTube : Nonempty Tube :=
  ⟨⟨chart (0,0,true) 0, by
    rw [height_chart, Finset.prod_eq_zero (Finset.mem_univ 0) rfl, norm_zero]
    exact zero_lt_one⟩⟩

/-! ### The deck action on the tube -/

/-- The translation `μ` of the tube. -/
def deckTube (μ : L) (y : Tube) : Tube :=
  ⟨deck μ y.1, by rw [height_deck_apply]; exact y.2⟩

theorem deckTube_val (μ : L) (y : Tube) : (deckTube μ y).1 = deck μ y.1 := rfl

theorem continuous_deckTube (μ : L) : Continuous (deckTube μ) :=
  ((deck μ).continuous.comp continuous_subtype_val).subtype_mk _

/-- The lattice `L`, written multiplicatively for Mathlib's group actions. -/
abbrev DeckGroup := Multiplicative L

instance instMulActionDeckGroupTube : MulAction DeckGroup Tube where
  smul g y := deckTube g.toAdd y
  one_smul y := Subtype.ext (deck_zero_apply y.1)
  mul_smul g h y := Subtype.ext (by
    show deck (g * h).toAdd y.1 = deck g.toAdd (deck h.toAdd y.1)
    rw [deck_deck, toAdd_mul])

theorem deckGroup_smul_def (g : DeckGroup) (y : Tube) : g • y = deckTube g.toAdd y := rfl

instance instContinuousConstSMulDeckGroupTube : ContinuousConstSMul DeckGroup Tube :=
  ⟨fun g => continuous_deckTube g.toAdd⟩

instance instIsCancelSMulDeckGroupTube [ModelHypotheses] : IsCancelSMul DeckGroup Tube :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g y h => by
    have h' : deck g.toAdd y.1 = y.1 := congrArg Subtype.val h
    have := ModelHypotheses.free g.toAdd y.1 y.2 h'
    exact Multiplicative.toAdd.injective (by rw [this]; rfl)

instance instProperlyDiscontinuousSMulDeckGroupTube [ModelHypotheses] :
    ProperlyDiscontinuousSMul DeckGroup Tube where
  finite_disjoint_inter_image {K M} hK hM := by
    have hfin := ModelHypotheses.proper (K ∪ M) (hK.union hM)
    refine (hfin.preimage (f := Multiplicative.toAdd) (fun g _ h _ hgh => ?_)).subset ?_
    · exact Multiplicative.toAdd.injective hgh
    · rintro g ⟨z, ⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, Or.inl hx, g • x, Or.inr hz, rfl⟩

/-- The cap relation is the orbit relation of the deck group. -/
theorem capRel_eq_orbitRel : capRel = MulAction.orbitRel DeckGroup Tube := by
  ext y z
  show (∃ μ : L, deck μ y.1 = z.1) ↔ y ∈ MulAction.orbit DeckGroup z
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨μ, h⟩
    refine ⟨Multiplicative.ofAdd (-μ), Subtype.ext ?_⟩
    show deck (-μ) z.1 = y.1
    rw [← h, deck_deck, neg_add_cancel, deck_zero_apply]
  · rintro ⟨g, rfl⟩
    exact ⟨-g.toAdd, by rw [deckGroup_smul_def, deckTube_val, deck_deck, neg_add_cancel,
      deck_zero_apply]⟩

/-- Two tube points have the same class in the cap exactly when they lie in one orbit. -/
theorem capMk_eq_iff_mem_orbit (y z : Tube) : capMk y = capMk z ↔ y ∈ MulAction.orbit DeckGroup z := by
  rw [← MulAction.orbitRel_apply, ← capRel_eq_orbitRel]
  exact Quotient.eq

/-- The quotient map of the cap is a quotient covering map for the deck group. -/
theorem isQuotientCoveringMap_capMk [ModelHypotheses] : IsQuotientCoveringMap (⇑capMk) DeckGroup :=
  (isQuotientMap_quotient_mk' (s := capRel)).isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (fun {y z} => capMk_eq_iff_mem_orbit y z)

theorem isOpenMap_capMk [ModelHypotheses] : IsOpenMap capMk :=
  isQuotientCoveringMap_capMk.isCoveringMap.isOpenMap

theorem capMk_surjective : Function.Surjective capMk := Quotient.mk_surjective

theorem isOpenQuotientMap_capMk [ModelHypotheses] : IsOpenQuotientMap capMk :=
  ⟨capMk_surjective, capMk.continuous, isOpenMap_capMk⟩

/-- The quotient map of the cap is a local homeomorphism. -/
theorem isLocalHomeomorph_capMk [ModelHypotheses] : IsLocalHomeomorph (⇑capMk) :=
  isQuotientCoveringMap_capMk.isCoveringMap.isLocalHomeomorph

/-! ### Separation, countability and metrizability of the cap -/

instance cap_t2 [ModelHypotheses] : T2Space Cap := by
  change T2Space (Quotient capRel)
  rw [capRel_eq_orbitRel]
  infer_instance

instance cap_secondCountable [ModelHypotheses] : SecondCountableTopology Cap :=
  (isQuotientMap_quotient_mk' (s := capRel)).secondCountableTopology isOpenMap_capMk

instance instLocallyCompactCap [ModelHypotheses] : LocallyCompactSpace Cap :=
  isOpenQuotientMap_capMk.locallyCompactSpace

instance cap_metric [ModelHypotheses] : MetrizableSpace Cap :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable Cap

instance fibre_metric [ModelHypotheses] : MetrizableSpace W :=
  inferInstanceAs (MetrizableSpace {x : Cap | q x = 0})

instance tube_metric [ModelHypotheses] (ε : ℝ) : MetrizableSpace (TubeAt ε) :=
  inferInstanceAs (MetrizableSpace {x : Cap | ‖q x‖ < ε})

theorem cap_outside_zero [ModelHypotheses] (p : Cap) (hp : q p ≠ 0) : ∃ U : Opens Cap, p ∈ U ∧ ∀ x ∈ U, q x ≠ 0 :=
  ⟨⟨q ⁻¹' {0}ᶜ, isClosed_singleton.isOpen_compl.preimage q.continuous⟩, hp, fun _ hx => hx⟩

/-! ### Charts of the cap -/

/-- The chart `ℂ³ → Y` of a maximal cone as an open partial homeomorphism. -/
def chartHomeomorph [ModelHypotheses] (σ : Tri) : OpenPartialHomeomorph C3 Y :=
  (ModelHypotheses.charts σ).toOpenPartialHomeomorph (chart σ)

/-- The inclusion of the tube is an open embedding. -/
theorem isOpenEmbedding_tubeVal : IsOpenEmbedding (Subtype.val : Tube → Y) :=
  isOpen_tube.isOpenEmbedding_subtypeVal

/-- The inclusion of the tube as an open partial homeomorphism. -/
def tubeHomeomorph : OpenPartialHomeomorph Tube Y :=
  isOpenEmbedding_tubeVal.toOpenPartialHomeomorph Subtype.val

/-- The chart of a maximal cone, as a partial homeomorphism of `ℂ³` with the tube. -/
def tubeChart [ModelHypotheses] (σ : Tri) : OpenPartialHomeomorph C3 Tube :=
  (chartHomeomorph σ).trans tubeHomeomorph.symm

theorem mem_tubeChart_source [ModelHypotheses] (σ : Tri) (x : C3) :
    x ∈ (tubeChart σ).source ↔ ‖∏ i, x i‖ < 1 := by
  simp only [tubeChart, OpenPartialHomeomorph.trans_source, chartHomeomorph,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, tubeHomeomorph,
    OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    univ_inter, mem_preimage, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Subtype.range_coe_subtype, mem_ofPred_eq, height_chart]

theorem tubeChart_apply [ModelHypotheses] (σ : Tri) (x : C3) (hx : ‖∏ i, x i‖ < 1) :
    tubeChart σ x = ⟨chart σ x, by rw [height_chart]; exact hx⟩ := by
  show tubeHomeomorph.symm (chartHomeomorph σ x) = _
  have : chartHomeomorph σ x = (⟨chart σ x, by rw [height_chart]; exact hx⟩ : Tube).1 := rfl
  rw [this]
  exact isOpenEmbedding_tubeVal.toOpenPartialHomeomorph_left_inv

/-- The height of a chart point of the tube is the product of its coordinates. -/
theorem height_tubeChart [ModelHypotheses] (σ : Tri) (x : C3) (hx : x ∈ (tubeChart σ).source) :
    height (tubeChart σ x).1 = ∏ i, x i := by
  rw [tubeChart_apply σ x ((mem_tubeChart_source σ x).mp hx), height_chart]

/-- The point of the cap over a chart point `x ∈ ℂ³` lies in the source of an open partial
homeomorphism with `ℂ³` sending it to `x`, on which the height is the product of the
coordinates. -/
theorem exists_chart [ModelHypotheses] (σ : Tri) (x : C3) (hx : x ∈ (tubeChart σ).source) :
    ∃ e : OpenPartialHomeomorph Cap C3, capMk (tubeChart σ x) ∈ e.source ∧
      e (capMk (tubeChart σ x)) = x ∧ ∀ z ∈ e.source, q z = ∏ i, e z i := by
  obtain ⟨eQ, hy, heQ⟩ := isLocalHomeomorph_capMk (tubeChart σ x)
  set f := (tubeChart σ).trans eQ with hf
  have hxf : x ∈ f.source := by
    rw [hf, OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hy⟩
  have hfw : ∀ w ∈ f.source, f w = capMk (tubeChart σ w) := fun w _ => by
    rw [hf, OpenPartialHomeomorph.trans_apply, ← heQ]
  refine ⟨f.symm, ?_, ?_, ?_⟩
  · rw [← hfw x hxf]
    exact f.map_source hxf
  · rw [← hfw x hxf]
    exact f.left_inv hxf
  · intro z hz
    have hz' : f.symm z ∈ f.source := f.map_target hz
    have h1 : f.symm z ∈ (tubeChart σ).source := by
      rw [hf, OpenPartialHomeomorph.trans_source] at hz'
      exact hz'.1
    conv_lhs => rw [← f.right_inv hz, hfw _ hz']
    rw [q_capMk, height_tubeChart σ _ h1]

/-- Every point of the cap is the class of a chart point of the tube. -/
theorem exists_tubeChart_eq [ModelHypotheses] (p : Cap) :
    ∃ (σ : Tri) (x : C3), x ∈ (tubeChart σ).source ∧ capMk (tubeChart σ x) = p := by
  obtain ⟨y, rfl⟩ := capMk_surjective p
  obtain ⟨y, hy⟩ := y
  induction y using Quotient.inductionOn with
  | h q =>
    obtain ⟨σ, x⟩ := q
    have hx : ‖∏ i, x i‖ < 1 := hy
    refine ⟨σ, x, (mem_tubeChart_source σ x).mpr hx, ?_⟩
    rw [tubeChart_apply σ x hx]
    rfl

/-- Every point of the cap lies in the source of an open partial homeomorphism with `ℂ³` on
which the height is the product of the coordinates. -/
theorem exists_chart_mem [ModelHypotheses] (p : Cap) :
    ∃ e : OpenPartialHomeomorph Cap C3, p ∈ e.source ∧ ∀ z ∈ e.source, q z = ∏ i, e z i := by
  obtain ⟨σ, x, hx, rfl⟩ := exists_tubeChart_eq p
  obtain ⟨e, he, -, hq⟩ := exists_chart σ x hx
  exact ⟨e, he, hq⟩

/-! ### Normal crossings -/

/-- A function `f` is a normal crossing at `p`: in a chart `e` to `ℂ³` around `p` it is the product
of the coordinates, the coordinates outside `I` do not vanish near `p`, those in `I` vanish at `p`,
and `f = 0` exactly on the union of the hyperplanes `xᵢ = 0`, `i ∈ I`. -/
def NormalCrossingAt {X : Type} [TopologicalSpace X] (f : C(X,ℂ)) (p : X) : Prop :=
  ∃ (e : OpenPartialHomeomorph X C3) (I : Finset (Fin 3)),
    p ∈ e.source ∧ I.Nonempty ∧
    (∀ i ∈ I, e p i = 0) ∧ (∀ i ∉ I, e p i ≠ 0) ∧
    (∀ x ∈ e.source, f x = ∏ i, e x i) ∧
    (∀ x ∈ e.source, ∀ i ∉ I, e x i ≠ 0) ∧
    (∀ x ∈ e.source, f x = 0 ↔ ∃ i ∈ I, e x i = 0)

/-- The set of points of `ℂ³` whose coordinates outside `I` are nonzero is open. -/
theorem isOpen_nonvanishing_outside (I : Finset (Fin 3)) :
    IsOpen {w : C3 | ∀ i, i ∉ I → w i ≠ 0} := by
  have : {w : C3 | ∀ i, i ∉ I → w i ≠ 0} = ⋂ i, {w : C3 | i ∉ I → w i ≠ 0} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases hi : i ∈ I
  · simp [hi]
  · simp only [hi, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply i) continuous_const

theorem cap_normalCrossing [ModelHypotheses] (p : W) : NormalCrossingAt q p.1 := by
  obtain ⟨σ, x, hx, hp⟩ := exists_tubeChart_eq p.1
  obtain ⟨e, he, hex, hq⟩ := exists_chart σ x hx
  rw [hp] at he hex
  have hx0 : ∏ i, x i = 0 := by rw [← hex, ← hq _ he]; exact p.2
  obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hx0
  set I : Finset (Fin 3) := Finset.univ.filter fun i => x i = 0 with hI
  have hmemI : ∀ i, i ∈ I ↔ x i = 0 := fun i => by simp [hI]
  set S : Set C3 := {w | ∀ i, i ∉ I → w i ≠ 0} with hS
  have hSopen : IsOpen S := isOpen_nonvanishing_outside I
  have hxS : x ∈ S := fun i hi => by rwa [hmemI] at hi
  refine ⟨e.restrOpen (e.source ∩ e ⁻¹' S) (e.isOpen_inter_preimage hSopen), I, ?_,
    ⟨i₀, (hmemI i₀).mpr hi₀⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨he, he, by rw [mem_preimage, hex]; exact hxS⟩
  · intro i hi
    rw [OpenPartialHomeomorph.coe_restrOpen, hex]
    exact (hmemI i).mp hi
  · intro i hi
    rw [OpenPartialHomeomorph.coe_restrOpen, hex]
    exact hxS i hi
  · intro z hz
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact hq z hz.1
  · intro z hz i hi
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact hz.2.2 i hi
  · intro z hz
    have hz' := hz
    rw [OpenPartialHomeomorph.restrOpen_source] at hz'
    rw [OpenPartialHomeomorph.coe_restrOpen, hq z hz'.1, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, -, hi⟩
      refine ⟨i, ?_, hi⟩
      by_contra hiI
      exact hz'.2.2 i hiI hi
    · rintro ⟨i, -, hi⟩
      exact ⟨i, Finset.mem_univ i, hi⟩

/-! ### Local contractibility -/

/-- A space in which every point has arbitrarily small contractible neighbourhoods is locally
contractible. -/
theorem locallyContractibleSpace_of_contractible_nhds {X : Type} [TopologicalSpace X]
    (h : ∀ (x : X) (U : Set X), U ∈ 𝓝 x → ∃ V ⊆ U, V ∈ 𝓝 x ∧ ContractibleSpace V) :
    LocallyContractibleSpace X := by
  intro x U hU
  obtain ⟨V, hVU, hVmem, hVc⟩ := h x U hU
  refine ⟨V, hVU, hVmem, ?_⟩
  obtain ⟨v₀, hid⟩ := id_nullhomotopic V
  refine ⟨ContinuousMap.inclusion hVU v₀, ?_⟩
  convert! ContinuousMap.Homotopic.comp (.refl _) hid
  ext
  simp

/-- The subspace of a chart source cut out by a star-convex model set, intersected with a ball,
is homeomorphic to the star-convex set. -/
def chartSubspaceHomeomorph {X : Type} [TopologicalSpace X] {E : Type} [TopologicalSpace E]
    (e : OpenPartialHomeomorph X E)
    {Z : Set X} {T : Set E} (hZ : ∀ x ∈ e.source, x ∈ Z ↔ e x ∈ T) {B : Set E}
    (hB : B ⊆ e.target) :
    (Subtype.val ⁻¹' (e.source ∩ e ⁻¹' B) : Set Z) ≃ₜ (B ∩ T : Set E) where
  toFun v := ⟨e v.1.1, v.2.2, (hZ _ v.2.1).mp v.1.2⟩
  invFun w := ⟨⟨e.symm w.1, (hZ _ (e.map_target (hB w.2.1))).mpr
      (by rw [e.right_inv (hB w.2.1)]; exact w.2.2)⟩,
    e.map_target (hB w.2.1), by
      show e (e.symm w.1) ∈ B
      rw [e.right_inv (hB w.2.1)]
      exact w.2.1⟩
  left_inv v := Subtype.ext (Subtype.ext (e.left_inv v.2.1))
  right_inv w := Subtype.ext (e.right_inv (hB w.2.1))
  continuous_toFun :=
    (e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun v => v.2.1).subtype_mk _
  continuous_invFun :=
    ((e.continuousOn_symm.comp_continuous continuous_subtype_val fun w => hB w.2.1).subtype_mk
      _).subtype_mk _

/-- Through a chart to `ℂ³` in which a subspace is modelled by a star-convex set, the subspace has
arbitrarily small contractible open neighbourhoods. -/
theorem exists_contractible_open_nhd {X : Type} [TopologicalSpace X] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {Z : Set X} {T : Set E}
    (hZ : ∀ x ∈ e.source, x ∈ Z ↔ e x ∈ T) (z : Z) (hz : z.1 ∈ e.source)
    (hT : StarConvex ℝ (e z.1) T) (U : Set Z) (hU : U ∈ 𝓝 z) :
    ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ContractibleSpace V := by
  obtain ⟨U', hU', hU'U⟩ := (mem_nhds_subtype _ _ _).mp hU
  obtain ⟨W', hW'U', hW'open, hzW'⟩ := mem_nhds_iff.mp hU'
  have hopen : IsOpen (e.symm.source ∩ e.symm ⁻¹' W') := e.symm.isOpen_inter_preimage hW'open
  have hmem : e z.1 ∈ e.symm.source ∩ e.symm ⁻¹' W' := by
    refine ⟨e.map_source hz, ?_⟩
    show e.symm (e z.1) ∈ W'
    rw [e.left_inv hz]
    exact hzW'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hB : Metric.ball (e z.1) δ ⊆ e.target := fun w hw => (hball hw).1
  refine ⟨Subtype.val ⁻¹' (e.source ∩ e ⁻¹' Metric.ball (e z.1) δ),
    (e.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val,
    ⟨hz, Metric.mem_ball_self hδ⟩, ?_, ?_⟩
  · rintro v ⟨hv1, hv2⟩
    have : e.symm (e v.1) ∈ W' := (hball hv2).2
    rw [e.left_inv hv1] at this
    exact hU'U (hW'U' this)
  · have hT' : StarConvex ℝ (e z.1) (Metric.ball (e z.1) δ ∩ T) :=
      ((convex_ball _ _).starConvex (Metric.mem_ball_self hδ)).inter hT
    have hc : ContractibleSpace (Metric.ball (e z.1) δ ∩ T : Set E) :=
      hT'.contractibleSpace ⟨e z.1, Metric.mem_ball_self hδ, (hZ _ hz).mp z.2⟩
    exact (chartSubspaceHomeomorph e hZ hB).contractibleSpace

/-- The source of a chart over a subset of its target is homeomorphic to that subset. -/
def chartSubsetHomeomorph {X : Type} [TopologicalSpace X] {E : Type} [TopologicalSpace E]
    (e : OpenPartialHomeomorph X E) {B : Set E} (hB : B ⊆ e.target) :
    (e.source ∩ e ⁻¹' B : Set X) ≃ₜ B where
  toFun v := ⟨e v.1, v.2.2⟩
  invFun w := ⟨e.symm w.1, e.map_target (hB w.2), by
    show e (e.symm w.1) ∈ B
    rw [e.right_inv (hB w.2)]
    exact w.2⟩
  left_inv v := Subtype.ext (e.left_inv v.2.1)
  right_inv w := Subtype.ext (e.right_inv (hB w.2))
  continuous_toFun :=
    (e.continuousOn.comp_continuous continuous_subtype_val fun v => v.2.1).subtype_mk _
  continuous_invFun :=
    (e.continuousOn_symm.comp_continuous continuous_subtype_val fun w => hB w.2).subtype_mk _

/-- A space with a chart to a real normed space at every point is locally contractible. -/
theorem locallyContractibleSpace_of_charts {X : Type} [TopologicalSpace X] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source) :
    LocallyContractibleSpace X := by
  refine locallyContractibleSpace_of_contractible_nhds fun x U hU => ?_
  obtain ⟨e, he⟩ := h x
  obtain ⟨W', hW'U, hW'open, hxW'⟩ := mem_nhds_iff.mp hU
  have hopen : IsOpen (e.symm.source ∩ e.symm ⁻¹' W') := e.symm.isOpen_inter_preimage hW'open
  have hmem : e x ∈ e.symm.source ∩ e.symm ⁻¹' W' := by
    refine ⟨e.map_source he, ?_⟩
    show e.symm (e x) ∈ W'
    rw [e.left_inv he]
    exact hxW'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hB : Metric.ball (e x) δ ⊆ e.target := fun w hw => (hball hw).1
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) δ, ?_,
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨he, Metric.mem_ball_self hδ⟩, ?_⟩
  · rintro v ⟨hv1, hv2⟩
    have : e.symm (e v) ∈ W' := (hball hv2).2
    rw [e.left_inv hv1] at this
    exact hW'U this
  · have hc : ContractibleSpace (Metric.ball (e x) δ : Set E) :=
      (convex_ball _ _).contractibleSpace ⟨_, Metric.mem_ball_self hδ⟩
    exact (chartSubsetHomeomorph e hB).contractibleSpace

/-- Local contractibility transports along homeomorphisms. -/
theorem locallyContractibleSpace_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (hX : LocallyContractibleSpace X) :
    LocallyContractibleSpace Y := by
  intro y U hU
  have hU' : h ⁻¹' U ∈ 𝓝 (h.symm y) := by
    refine h.continuous.continuousAt.preimage_mem_nhds ?_
    rwa [h.apply_symm_apply]
  obtain ⟨V, hVU, hV, hnull⟩ := hX (h.symm y) (h ⁻¹' U) hU'
  have hsub : h '' V ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact hVU hv
  refine ⟨h '' V, hsub, ?_, ?_⟩
  · have := h.isOpenMap.image_mem_nhds hV
    rwa [h.apply_symm_apply] at this
  · have hmem : ∀ z : h '' V, h.symm z.1 ∈ V := fun z => by
      obtain ⟨v, hv, hz⟩ := z.2
      rw [← hz, h.symm_apply_apply]
      exact hv
    let f₁ : C(h '' V, V) :=
      ⟨fun z => ⟨h.symm z.1, hmem z⟩,
        (h.symm.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
    let f₂ : C(h ⁻¹' U, U) :=
      ⟨fun x => ⟨h x.1, x.2⟩, (h.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2⟩
    have : ContinuousMap.inclusion hsub = f₂.comp ((ContinuousMap.inclusion hVU).comp f₁) := by
      ext z
      show z.1 = h (h.symm z.1)
      rw [h.apply_symm_apply]
    rw [this]
    exact (hnull.comp_left f₁).comp_right f₂

theorem fibre_contractible_basis [ModelHypotheses] (p : W) (U : Opens W) (hp : p ∈ U) :
  ∃ V : Opens W, p ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
  obtain ⟨e, I, he, hI, hpI, hpI', hq, hne, hiff⟩ := cap_normalCrossing p
  have hZ : ∀ x ∈ e.source, x ∈ {x : Cap | q x = 0} ↔ e x ∈ {w : C3 | ∃ i ∈ I, w i = 0} :=
    fun x hx => hiff x hx
  have hT : StarConvex ℝ (e p.1) {w : C3 | ∃ i ∈ I, w i = 0} := by
    rintro w ⟨i, hi, hw⟩ a b _ _ _
    refine ⟨i, hi, ?_⟩
    simp [hpI i hi, hw]
  obtain ⟨V, hVopen, hpV, hVU, hVc⟩ :=
    exists_contractible_open_nhd e hZ p he hT (U : Set W) (U.isOpen.mem_nhds hp)
  exact ⟨⟨V, hVopen⟩, hpV, hVU, hVc⟩

theorem fibre_locallyContractible [ModelHypotheses] : LocallyContractibleSpace W := by
  refine locallyContractibleSpace_of_contractible_nhds fun p U hU => ?_
  obtain ⟨e, I, he, hI, hpI, hpI', hq, hne, hiff⟩ := cap_normalCrossing p
  have hZ : ∀ x ∈ e.source, x ∈ {x : Cap | q x = 0} ↔ e x ∈ {w : C3 | ∃ i ∈ I, w i = 0} :=
    fun x hx => hiff x hx
  have hT : StarConvex ℝ (e p.1) {w : C3 | ∃ i ∈ I, w i = 0} := by
    rintro w ⟨i, hi, hw⟩ a b _ _ _
    refine ⟨i, hi, ?_⟩
    simp [hpI i hi, hw]
  obtain ⟨V, hVopen, hpV, hVU, hVc⟩ := exists_contractible_open_nhd e hZ p he hT U hU
  exact ⟨V, hVU, hVopen.mem_nhds hpV, hVc⟩

theorem tube_locallyContractible [ModelHypotheses] (ε : ℝ) : LocallyContractibleSpace (TubeAt ε) := by
  refine locallyContractibleSpace_of_contractible_nhds fun p U hU => ?_
  obtain ⟨e, he, -⟩ := exists_chart_mem p.1
  have hZopen : IsOpen {x : Cap | ‖q x‖ < ε} := isOpen_lt q.continuous.norm continuous_const
  set e' := e.restrOpen {x : Cap | ‖q x‖ < ε} hZopen with he'
  have hZ : ∀ x ∈ e'.source, x ∈ {x : Cap | ‖q x‖ < ε} ↔ e' x ∈ (univ : Set C3) := fun x hx => by
    rw [he', OpenPartialHomeomorph.restrOpen_source] at hx
    exact ⟨fun _ => mem_univ _, fun _ => hx.2⟩
  have he'p : p.1 ∈ e'.source := by
    rw [he', OpenPartialHomeomorph.restrOpen_source]
    exact ⟨he, p.2⟩
  obtain ⟨V, hVopen, hpV, hVU, hVc⟩ :=
    exists_contractible_open_nhd e' hZ p he'p (starConvex_univ _) U hU
  exact ⟨V, hVU, hVopen.mem_nhds hpV, hVc⟩

/-- Every point of a tube has a basis of contractible open neighbourhoods. -/
theorem tube_contractible_basis [ModelHypotheses] (ε : ℝ) (p : TubeAt ε) (U : Opens (TubeAt ε))
    (hp : p ∈ U) : ∃ V : Opens (TubeAt ε), p ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
  obtain ⟨e, he, -⟩ := exists_chart_mem p.1
  have hZopen : IsOpen {x : Cap | ‖q x‖ < ε} := isOpen_lt q.continuous.norm continuous_const
  set e' := e.restrOpen {x : Cap | ‖q x‖ < ε} hZopen with he'
  have hZ : ∀ x ∈ e'.source, x ∈ {x : Cap | ‖q x‖ < ε} ↔ e' x ∈ (univ : Set C3) := fun x hx => by
    rw [he', OpenPartialHomeomorph.restrOpen_source] at hx
    exact ⟨fun _ => mem_univ _, fun _ => hx.2⟩
  have he'p : p.1 ∈ e'.source := by
    rw [he', OpenPartialHomeomorph.restrOpen_source]
    exact ⟨he, p.2⟩
  obtain ⟨V, hVopen, hpV, hVU, hVc⟩ :=
    exists_contractible_open_nhd e' hZ p he'p (starConvex_univ _) (U : Set (TubeAt ε))
      (U.isOpen.mem_nhds hp)
  exact ⟨⟨V, hVopen⟩, hpV, hVU, hVc⟩

theorem cap_local_topology [ModelHypotheses] :
  SecondCountableTopology Cap ∧ RegularSpace Cap ∧ MetrizableSpace Cap ∧
  MetrizableSpace W ∧ LocallyContractibleSpace W ∧
  (∀ ε : ℝ, MetrizableSpace (TubeAt ε) ∧ LocallyContractibleSpace (TubeAt ε)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fibre_locallyContractible,
    fun ε => ⟨inferInstance, tube_locallyContractible ε⟩⟩

end Geometry.Toric.A2
