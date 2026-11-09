/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Conifold.LocalModel

/-!
# Contracting the zero section of a conifold neighbourhood

A conifold neighbourhood of a curve in a space `M` is an open holomorphic embedding
`j : {x ∈ Ĉ | ‖π x‖ < ε} → M` of an open disc bundle of the column resolution `π : Ĉ → C` of the
node `C = {det A = 0}`; its curve is the image of the zero section `ℙ¹ = π⁻¹(0)`.

* The contraction `M → M / curve` collapsing the curve to a point (`Collapse`, `collapse`,
  `collapsedPoint`, `collapse_equations`).
* For Hausdorff `M` the curve is compact, hence closed; the contraction is a closed map
  (`collapse_closed`) and the contracted space is Hausdorff (`collapse_hausdorff`).
* Off the curve the contraction is a homeomorphism onto the complement of the collapsed point
  (`exteriorHomeomorph`).
* On the image of the disc bundle the contraction is the resolution: the image of `j` in the
  contracted space is homeomorphic to the node ball `{A ∈ C | ‖A‖ < ε}` by `j x ↦ π x`
  (`collapseNodeChart`, `collapseNodeChart_value`), compatibly with the exterior homeomorphism
  (`collapseTransition`). Both quotient descriptions are quotient maps with the same fibres: the
  resolution is proper, and the image of the saturated open set `range j` is open.
* The contracted space is covered by these two open sets, so it is second countable when `M` is
  (`collapse_secondCountable`).
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexGeometry.Conifold

/-- A conifold neighbourhood: an open holomorphic embedding of an open disc bundle of the column
resolution into a complex threefold. -/
structure Neighborhood (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type) [TopologicalSpace M] where
  atlas : Atlas E M
  dimension : Module.finrank ℂ E = 3
  radius : ℝ
  positive : 0 < radius
  j : openDisc false radius → M
  embedding : IsOpenEmbedding j
  holomorphic : letI := (incidenceAtlas false).charts
    Hol (openDiscAtlas false radius).charts atlas.charts j

theorem columnZero_mem_openDisc {r : ℝ} (hr : 0 < r) (l : Line) : columnZero l ∈ openDisc false r := by
  show ‖(columnProjection (columnZero l)).val‖ < r
  simpa [columnProjection, columnZero] using hr

theorem openDisc_projection_eq_zero_iff {r : ℝ} (hr : 0 < r) (x : openDisc false r) :
    (columnProjection x.val).val = 0 ↔ ∃ l, x = ⟨columnZero l, columnZero_mem_openDisc hr l⟩ := by
  constructor
  · intro h
    refine ⟨x.val.val.2, Subtype.ext ?_⟩
    exact (columnProjection_eq_zero_iff x.val).1 (Subtype.ext h)
  · rintro ⟨l, rfl⟩
    rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

/-- The zero section of the neighbourhood. -/
def Neighborhood.section (K : Neighborhood E M) (l : Line) : M :=
  K.j ⟨columnZero l, columnZero_mem_openDisc K.positive l⟩

/-- The curve: the image of the zero section. -/
def Neighborhood.curve (K : Neighborhood E M) : Set M := range K.section

/-- Points are identified when they are equal or both on the curve. -/
def Neighborhood.collapseRel (K : Neighborhood E M) : Setoid M where
  r x y := x = y ∨ x ∈ K.curve ∧ y ∈ K.curve
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun h => ?_, fun h1 h2 => ?_⟩
    · rcases h with rfl | ⟨hx, hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rcases h1 with rfl | ⟨hx, hy⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩

/-- The contracted space. -/
abbrev Collapse (K : Neighborhood E M) := Quotient K.collapseRel

/-- The contraction. -/
def collapse (K : Neighborhood E M) : M → Collapse K := Quotient.mk K.collapseRel

/-- The image of the curve. -/
def collapsedPoint (K : Neighborhood E M) : Collapse K := collapse K (K.section (Geometry.Toric.A2.projectiveSouth 0))

theorem collapse_equations (K : Neighborhood E M) (x y : M) :
    (collapse K x = collapse K y ↔ x = y ∨ x ∈ K.curve ∧ y ∈ K.curve) ∧
    (collapse K x = collapsedPoint K ↔ x ∈ K.curve) ∧ Surjective (collapse K) := by
  have h1 : ∀ x y, collapse K x = collapse K y ↔ x = y ∨ x ∈ K.curve ∧ y ∈ K.curve :=
    fun x y => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  refine ⟨h1 x y, ?_, fun q => Quotient.inductionOn q fun x => ⟨x, rfl⟩⟩
  rw [collapsedPoint, h1]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · exact ⟨_, rfl⟩
    · exact h
  · exact fun h => Or.inr ⟨h, _, rfl⟩

theorem continuous_collapse (K : Neighborhood E M) : Continuous (collapse K) := continuous_quotient_mk'

theorem isQuotientMap_collapse (K : Neighborhood E M) : IsQuotientMap (collapse K) := isQuotientMap_quotient_mk'

theorem collapse_surjective (K : Neighborhood E M) : Surjective (collapse K) := (isQuotientMap_collapse K).surjective

theorem Neighborhood.j_mem_curve_iff (K : Neighborhood E M) (x : openDisc false K.radius) :
    K.j x ∈ K.curve ↔ (columnProjection x.val).val = 0 := by
  rw [openDisc_projection_eq_zero_iff K.positive]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, K.embedding.injective hl.symm⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, rfl⟩

theorem Neighborhood.curve_subset_range (K : Neighborhood E M) : K.curve ⊆ range K.j := by
  rintro _ ⟨l, rfl⟩
  exact ⟨_, rfl⟩

theorem Neighborhood.curve_compact (K : Neighborhood E M) : IsCompact K.curve := by
  have hc : Continuous (fun l : Line => (⟨columnZero l, columnZero_mem_openDisc K.positive l⟩ : openDisc false K.radius)) :=
    (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _).subtype_mk _
  exact isCompact_range (K.embedding.continuous.comp hc)

/-- The preimage of the image of a set disjoint from the curve is the set. -/
theorem collapse_preimage_image_of_disjoint (K : Neighborhood E M) {s : Set M} (hs : Disjoint s K.curve) :
    collapse K ⁻¹' (collapse K '' s) = s := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases ((collapse_equations K x y).1.1 hxy) with rfl | ⟨hx', -⟩
    · exact hx
    · exact absurd hx' (Set.disjoint_left.1 hs hx)
  · exact fun hy => ⟨y, hy, rfl⟩

/-- The preimage of the image of a set containing the curve is the set. -/
theorem collapse_preimage_image_of_subset (K : Neighborhood E M) {s : Set M} (hs : K.curve ⊆ s) :
    collapse K ⁻¹' (collapse K '' s) = s := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases ((collapse_equations K x y).1.1 hxy) with rfl | ⟨-, hy⟩
    · exact hx
    · exact hs hy
  · exact fun hy => ⟨y, hy, rfl⟩

theorem collapse_isOpen_image (K : Neighborhood E M) {s : Set M} (ho : IsOpen s)
    (hs : Disjoint s K.curve ∨ K.curve ⊆ s) : IsOpen (collapse K '' s) := by
  rw [← (isQuotientMap_collapse K).isOpen_preimage]
  rcases hs with hs | hs
  · rw [collapse_preimage_image_of_disjoint K hs]; exact ho
  · rw [collapse_preimage_image_of_subset K hs]; exact ho

theorem collapse_disjoint_image (K : Neighborhood E M) {u v : Set M}
    (h : ∀ p ∈ u, ∀ q ∈ v, collapse K p = collapse K q → False) :
    Disjoint (collapse K '' u) (collapse K '' v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
  exact h p hp q hq hpq.symm

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem Neighborhood.curve_closed (K : Neighborhood E M) : IsClosed K.curve := K.curve_compact.isClosed

theorem collapse_closed (K : Neighborhood E M) : IsClosedMap (collapse K) := by
  intro F hF
  rw [← (isQuotientMap_collapse K).isClosed_preimage]
  by_cases h : Disjoint F K.curve
  · rw [collapse_preimage_image_of_disjoint K h]; exact hF
  · obtain ⟨x₀, hx₀F, hx₀C⟩ := Set.not_disjoint_iff.1 h
    have : collapse K ⁻¹' (collapse K '' F) = F ∪ K.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        rcases ((collapse_equations K x y).1.1 hxy) with rfl | ⟨-, hy⟩
        · exact Or.inl hx
        · exact Or.inr hy
      · rintro (hy | hy)
        · exact ⟨y, hy, rfl⟩
        · exact ⟨x₀, hx₀F, (collapse_equations K x₀ y).1.2 (Or.inr ⟨hx₀C, hy⟩)⟩
    rw [this]
    exact hF.union K.curve_closed

/-- A point off the curve and the collapsed curve have disjoint neighbourhoods. -/
private theorem collapse_separate (K : Neighborhood E M) {x y : M} (hx : x ∈ K.curve) (hy : y ∉ K.curve) :
    ∃ u v : Set (Collapse K), IsOpen u ∧ IsOpen v ∧ collapse K x ∈ u ∧ collapse K y ∈ v ∧ Disjoint u v := by
  obtain ⟨U, V, hU, hV, hCU, hyV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact K.curve_compact
    isCompact_singleton (Set.disjoint_singleton_right.2 hy)
  have hVC : Disjoint V K.curve := Disjoint.mono_right hCU hUV.symm
  refine ⟨_, _, collapse_isOpen_image K hU (Or.inr hCU), collapse_isOpen_image K hV (Or.inl hVC),
    ⟨x, hCU hx, rfl⟩, ⟨y, hyV rfl, rfl⟩, collapse_disjoint_image K fun p hp q hq hpq => ?_⟩
  rcases ((collapse_equations K p q).1.1 hpq) with rfl | ⟨-, hq'⟩
  · exact Set.disjoint_left.1 hUV hp hq
  · exact Set.disjoint_left.1 hVC hq hq'

theorem collapse_hausdorff (K : Neighborhood E M) : T2Space (Collapse K) := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := collapse_surjective K a
  obtain ⟨y, rfl⟩ := collapse_surjective K b
  have hne : ¬ (x = y ∨ x ∈ K.curve ∧ y ∈ K.curve) := fun h => hab ((collapse_equations K x y).1.2 h)
  by_cases hx : x ∈ K.curve
  · have hy : y ∉ K.curve := fun hy => hne (Or.inr ⟨hx, hy⟩)
    exact collapse_separate K hx hy
  by_cases hy : y ∈ K.curve
  · obtain ⟨u, v, hu, hv, hyu, hxv, huv⟩ := collapse_separate K hy hx
    exact ⟨v, u, hv, hu, hxv, hyu, huv.symm⟩
  have hxy : x ≠ y := fun h => hne (Or.inl h)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hxy
  have hu' : Disjoint (u ∩ K.curveᶜ) K.curve := Set.disjoint_left.2 fun _ h => h.2
  have hv' : Disjoint (v ∩ K.curveᶜ) K.curve := Set.disjoint_left.2 fun _ h => h.2
  refine ⟨_, _, collapse_isOpen_image K (hu.inter K.curve_closed.isOpen_compl) (Or.inl hu'),
    collapse_isOpen_image K (hv.inter K.curve_closed.isOpen_compl) (Or.inl hv'),
    ⟨x, ⟨hxu, hx⟩, rfl⟩, ⟨y, ⟨hyv, hy⟩, rfl⟩, collapse_disjoint_image K fun p hp q hq hpq => ?_⟩
  rcases ((collapse_equations K p q).1.1 hpq) with rfl | ⟨hp', -⟩
  · exact Set.disjoint_left.1 huv hp.1 hq.1
  · exact hp.2 hp'

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The complement of the curve. -/
def exterior (K : Neighborhood E M) : TopologicalSpace.Opens M := ⟨K.curveᶜ,K.curve_closed.isOpen_compl⟩

/-- The complement of the collapsed point. -/
def collapseExterior (K : Neighborhood E M) : TopologicalSpace.Opens (Collapse K) :=
  ⟨{z | z ≠ collapsedPoint K},by
    have := collapse_hausdorff K
    exact isOpen_ne⟩

theorem collapse_mem_exterior (K : Neighborhood E M) (x : exterior K) : collapse K x.val ∈ collapseExterior K :=
  fun h => x.property ((collapse_equations K x.val x.val).2.1.1 h)

/-- The contraction off the curve, as an equivalence. -/
def exteriorEquiv (K : Neighborhood E M) : exterior K ≃ collapseExterior K where
  toFun x := ⟨collapse K x.val, collapse_mem_exterior K x⟩
  invFun z := ⟨Classical.choose (collapse_surjective K z.val), fun h => z.property (by
    rw [← Classical.choose_spec (collapse_surjective K z.val)]
    exact (collapse_equations K (Classical.choose (collapse_surjective K z.val))
      (Classical.choose (collapse_surjective K z.val))).2.1.2 h)⟩
  left_inv x := by
    apply Subtype.ext
    have h := Classical.choose_spec (collapse_surjective K (collapse K x.val))
    rcases (collapse_equations K _ _).1.1 h with h' | ⟨-, h'⟩
    · exact h'
    · exact absurd h' x.property
  right_inv z := Subtype.ext (Classical.choose_spec (collapse_surjective K z.val))

theorem exteriorEquiv_isOpenMap (K : Neighborhood E M) : IsOpenMap (exteriorEquiv K) := by
  intro U hU
  have hU' : IsOpen (Subtype.val '' U) := (exterior K).isOpen.isOpenMap_subtype_val _ hU
  have hdisj : Disjoint (Subtype.val '' U) K.curve := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have : exteriorEquiv K '' U = Subtype.val ⁻¹' (collapse K '' (Subtype.val '' U)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, hx, Subtype.ext hz⟩
  rw [this]
  exact (collapse_isOpen_image K hU' (Or.inl hdisj)).preimage continuous_subtype_val

/-- The contraction is a homeomorphism off the curve. -/
def exteriorHomeomorph (K : Neighborhood E M) : exterior K ≃ₜ collapseExterior K :=
  (exteriorEquiv K).toHomeomorphOfContinuousOpen
    (((continuous_collapse K).comp continuous_subtype_val).subtype_mk _) (exteriorEquiv_isOpenMap K)

theorem exteriorHomeomorph_value (K : Neighborhood E M) (x : exterior K) :
    (exteriorHomeomorph K x).val = collapse K x.val := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The image of the disc bundle in the contracted space. -/
def nodeChartDomain (K : Neighborhood E M) : TopologicalSpace.Opens (Collapse K) :=
  ⟨collapse K '' range K.j,collapse_isOpen_image K K.embedding.isOpen_range (Or.inr K.curve_subset_range)⟩

/-- The contraction on the disc bundle. -/
def nodeChartQuotient (K : Neighborhood E M) (x : openDisc false K.radius) : nodeChartDomain K :=
  ⟨collapse K (K.j x), K.j x, ⟨x, rfl⟩, rfl⟩

/-- The resolution on the disc bundle. -/
def nodeChartResolution (K : Neighborhood E M) (x : openDisc false K.radius) : nodeBall K.radius :=
  ⟨columnProjection x.val, x.property⟩

omit [T2Space M] in
theorem nodeChartQuotient_isQuotientMap (K : Neighborhood E M) : IsQuotientMap (nodeChartQuotient K) := by
  have hsurj : Surjective (nodeChartQuotient K) := by
    rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  have hcont : Continuous (nodeChartQuotient K) :=
    ((continuous_collapse K).comp K.embedding.continuous).subtype_mk _
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun s => ⟨fun hs => ?_, fun hs => hs.preimage hcont⟩, hsurj⟩
  rw [(nodeChartDomain K).isOpen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
    ← (isQuotientMap_collapse K).isOpen_preimage]
  have : collapse K ⁻¹' (Subtype.val '' s) = K.j '' (nodeChartQuotient K ⁻¹' s) := by
    ext m
    constructor
    · rintro ⟨z, hz, hzm⟩
      have hm : m ∈ collapse K ⁻¹' (collapse K '' range K.j) := by
        show collapse K m ∈ collapse K '' range K.j
        rw [← hzm]; exact z.property
      rw [collapse_preimage_image_of_subset K K.curve_subset_range] at hm
      obtain ⟨x, rfl⟩ := hm
      refine ⟨x, ?_, rfl⟩
      show nodeChartQuotient K x ∈ s
      have : nodeChartQuotient K x = z := Subtype.ext hzm.symm
      rw [this]; exact hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  have key := K.embedding.isOpenMap _ hs
  rw [← this] at key
  exact key

omit [T2Space M] in
theorem nodeChartResolution_isQuotientMap (K : Neighborhood E M) : IsQuotientMap (nodeChartResolution K) := by
  have hp : IsProperMap ((nodeBall K.radius : Set Node).restrictPreimage columnProjection) :=
    columnProjection_proper.restrictPreimage _
  have hsurj : Surjective (nodeChartResolution K) := by
    intro A
    obtain ⟨x, hx⟩ := columnProjection_surjective A.val
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    show ‖(columnProjection x).val‖ < K.radius
    rw [hx]; exact A.property
  exact IsClosedMap.isQuotientMap hp.isClosedMap hp.continuous hsurj

omit [T2Space M] in
theorem nodeChart_fibres (K : Neighborhood E M) (x y : openDisc false K.radius) :
    nodeChartQuotient K x = nodeChartQuotient K y ↔ nodeChartResolution K x = nodeChartResolution K y := by
  have h1 : nodeChartQuotient K x = nodeChartQuotient K y ↔
      x = y ∨ (columnProjection x.val).val = 0 ∧ (columnProjection y.val).val = 0 := by
    rw [Subtype.ext_iff]
    show collapse K (K.j x) = collapse K (K.j y) ↔ _
    rw [(collapse_equations K _ _).1, K.embedding.injective.eq_iff, K.j_mem_curve_iff, K.j_mem_curve_iff]
  rw [h1]
  constructor
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact Subtype.ext (Subtype.ext (hx.trans hy.symm))
  · intro h
    have h' : (columnProjection x.val).val = (columnProjection y.val).val :=
      congrArg Subtype.val (congrArg Subtype.val h)
    by_cases h0 : (columnProjection x.val).val = 0
    · exact Or.inr ⟨h0, h'.symm.trans h0⟩
    · exact Or.inl (Subtype.ext (incidence_eq_of_projection false h' h0))

/-- The contracted disc bundle is the node ball. -/
def collapseNodeChart (K : Neighborhood E M) : nodeChartDomain K ≃ₜ nodeBall K.radius :=
  have hq := (nodeChartQuotient_isQuotientMap K).surjective
  have hr := (nodeChartResolution_isQuotientMap K).surjective
  { toFun := fun z => nodeChartResolution K (Classical.choose (hq z))
    invFun := fun w => nodeChartQuotient K (Classical.choose (hr w))
    left_inv := fun z => by
      have h := (nodeChart_fibres K _ _).2 (Classical.choose_spec (hr (nodeChartResolution K (Classical.choose (hq z)))))
      exact h.trans (Classical.choose_spec (hq z))
    right_inv := fun w => by
      have h := (nodeChart_fibres K _ _).1 (Classical.choose_spec (hq (nodeChartQuotient K (Classical.choose (hr w)))))
      exact h.trans (Classical.choose_spec (hr w))
    continuous_toFun := by
      rw [(nodeChartQuotient_isQuotientMap K).continuous_iff]
      have : (fun z => nodeChartResolution K (Classical.choose (hq z))) ∘ nodeChartQuotient K =
          nodeChartResolution K :=
        funext fun x => (nodeChart_fibres K _ _).1 (Classical.choose_spec (hq (nodeChartQuotient K x)))
      rw [this]
      exact (nodeChartResolution_isQuotientMap K).continuous
    continuous_invFun := by
      rw [(nodeChartResolution_isQuotientMap K).continuous_iff]
      have : (fun w => nodeChartQuotient K (Classical.choose (hr w))) ∘ nodeChartResolution K =
          nodeChartQuotient K :=
        funext fun x => (nodeChart_fibres K _ _).2 (Classical.choose_spec (hr (nodeChartResolution K x)))
      rw [this]
      exact (nodeChartQuotient_isQuotientMap K).continuous }

set_option linter.unusedSectionVars false in
theorem collapseNodeChart_value (K : Neighborhood E M) (x : openDisc false K.radius) :
    (collapseNodeChart K ⟨collapse K (K.j x),K.j x, ⟨x, rfl⟩, rfl⟩).val = columnProjection x.val := by
  have := (nodeChart_fibres K _ _).1
    (Classical.choose_spec ((nodeChartQuotient_isQuotientMap K).surjective (nodeChartQuotient K x)))
  exact congrArg Subtype.val this

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem collapseTransition (K : Neighborhood E M) (x : openDisc false K.radius)
    (hx : (columnProjection x.val).val ≠ 0) :
    (collapseNodeChart K ⟨(exteriorHomeomorph K ⟨K.j x,(K.j_mem_curve_iff x).not.2 hx⟩).val,
      K.j x, ⟨x, rfl⟩, rfl⟩).val = columnProjection x.val :=
  collapseNodeChart_value K x

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

theorem collapse_secondCountable (K : Neighborhood E M) : SecondCountableTopology (Collapse K) := by
  have h1 : SecondCountableTopology (collapseExterior K) := (exteriorHomeomorph K).symm.secondCountableTopology
  have hMat : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hball : SecondCountableTopology (nodeBall K.radius) :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (fun x : nodeBall K.radius => x.val.val)).secondCountableTopology
  have h2 : SecondCountableTopology (nodeChartDomain K) := (collapseNodeChart K).secondCountableTopology
  let U : Bool → Set (Collapse K) := fun b => Bool.rec (nodeChartDomain K : Set (Collapse K)) (collapseExterior K) b
  have hU : ∀ b, SecondCountableTopology ↥(U b) := fun b => by
    cases b
    · exact h2
    · exact h1
  have hcover : ⋃ b, U b = univ := by
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ?_
    by_cases hz : z = collapsedPoint K
    · refine ⟨false, ?_⟩
      rw [hz]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · exact ⟨true, hz⟩
  exact @TopologicalSpace.secondCountableTopology_of_countable_cover _ _ Bool _ U hU
    (fun b => by cases b <;> exact TopologicalSpace.Opens.isOpen _) hcover

end ComplexGeometry.Conifold
