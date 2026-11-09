/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Conifold.LocalModel
import Lib.Geometry.Complex.Transport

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
* Its structure sheaf: pairs of a locally extendible function on the node part and a holomorphic
  function on the exterior part agreeing through the disc bundle (`collapseSectionRing`,
  `collapsePresheaf`); the sheaf condition is unique gluing of both parts, germs are evaluated
  through the two charts, a germ is a unit exactly when its value is nonzero, and the stalks are
  local (`collapseEvaluated`). Sections are functions (`collapseModel`).
* The image of the disc bundle is the node ball and the exterior is `M` off the curve, as reduced
  spaces (`collapseNodeIso`, `collapseExteriorIso`); the contraction is holomorphic and proper
  (`collapseHolomorphic`, `collapse_proper`), compact when `M` is (`collapse_compact`), reduced
  analytic (`collapse_reducedAnalytic`: zero models from the node and from charts of `M`), and its
  singular locus is the collapsed point (`collapse_singular`: the node is not smooth at `0`).
* Uniqueness: any other quotient map with the same fibres onto a reduced space which is locally the
  node and `M` is uniquely isomorphic to the contraction (`AlternativeCollapse`,
  `collapseUniqueIso`). Sections of a reduced space are determined by their values (`valueModel`),
  and isomorphisms between spaces whose sections are functions are determined by their maps of
  points (`evaluatedIso_ext`).
* Radii `0 < a < r < b < ε` (`Radii`): the compact exterior `M ∖ j{‖·‖ < r}` is a real manifold
  with boundary the sphere bundle of radius `r` (`compactExteriorCharts`, `compactExterior_manifold`:
  charts of `M` off the closed disc bundle and an outward radial collar transported by `j` near the
  boundary), compact when `M` is, with a collar `(q, t) ↦ j((1 + t/r) q)` (`exteriorCollar`,
  `exteriorCollar_spec`; the half line `[0, δ)` has one chart `icoChart`). The node annulus
  `a < ‖A‖ < b` is isomorphic to its image in `M` (`attachingIso`), `M` is the annular exterior
  glued to the disc bundle of radius `b` (`originalReconstruction`, `originalAnnularAtlas`), the
  contracted space is the annular exterior glued to the node ball (`nodeReconstruction`), and the
  contraction is the identity on the exterior and the resolution on the disc bundle in these
  gluings (`annularCollapse_square`). A gluing is homeomorphic to a space covered by two open
  embeddings agreeing on the overlap (`glueHomeomorph`); biholomorphisms of open subsets of complex
  manifolds are isomorphisms of reduced spaces (`manifoldOpensIso`).
* The flop (`Opposite`): the exterior glued to the row disc bundle along its punctured part by
  `y ↦ j(column lift of the row projection of y)` (`oppositeAttach`), whose graph is closed
  (`oppositeGraph_closed`), so the glued space is Hausdorff; its complex structure glues the charts of
  `M` and the row charts with the model changed to `E` (`oppositeAtlas`, `opposite_structure`; the
  transition is the punctured flop, holomorphic by `evaluatedIso_base_hol`). The flop maps to the
  contracted space by the row resolution (`oppositeCollapse`), holomorphically and properly
  (`oppositeCollapseHolomorphic`, `oppositeCollapse_proper`), compactly when `M` is
  (`opposite_compact`), and it is the annular exterior glued to the row disc bundle of radius `b`
  (`oppositeReconstruction`, `oppositeReconstruction_spec`).
* Tools: restriction of restrictions and of subsets (`restrictRestrictIso`, `subsetRestrictIso`),
  smoothness and zero models under restriction and isomorphism (`smooth_restrict`,
  `smooth_of_restrict`, `HasZeroModelAt`), and charts of a complex manifold as reduced spaces
  (`manifoldChartIso`, `manifold_smooth`).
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

theorem collapse_eq_collapsedPoint_iff (K : Neighborhood E M) (x : M) :
    collapse K x = collapsedPoint K ↔ x ∈ K.curve := (collapse_equations K x x).2.1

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

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem collapseNodeChart_symm_projection (K : Neighborhood E M) (x : openDisc false K.radius) :
    (collapseNodeChart K).symm ⟨columnProjection x.val, x.property⟩ = ⟨collapse K (K.j x), K.j x, ⟨x, rfl⟩, rfl⟩ := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext (collapseNodeChart_value K x).symm

/-- The part of the node ball corresponding to an open subset of the contracted space. -/
def collapseNodeOpen (K : Neighborhood E M) (U : Opens (Collapse K)) : Opens Node :=
  ⟨{A | ∃ hA : A ∈ nodeBall K.radius, ((collapseNodeChart K).symm ⟨A,hA⟩).val ∈ U},by
    have : {A | ∃ hA : A ∈ nodeBall K.radius, ((collapseNodeChart K).symm ⟨A,hA⟩).val ∈ U} =
        Subtype.val '' ((fun B : nodeBall K.radius => ((collapseNodeChart K).symm B).val) ⁻¹'
          (U : Set (Collapse K))) := by
      ext A
      constructor
      · rintro ⟨hA, h⟩; exact ⟨⟨A, hA⟩, h, rfl⟩
      · rintro ⟨B, hB, rfl⟩; exact ⟨B.property, hB⟩
    rw [this]
    exact (nodeBall K.radius).isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage
      (continuous_subtype_val.comp (collapseNodeChart K).symm.continuous))⟩

/-- The part of the exterior corresponding to an open subset of the contracted space. -/
def collapseExteriorOpen (K : Neighborhood E M) (U : Opens (Collapse K)) : Opens M :=
  ⟨{x | x ∉ K.curve ∧ collapse K x ∈ U},K.curve_closed.isOpen_compl.inter (U.isOpen.preimage (continuous_collapse K))⟩

theorem projection_mem_collapseNodeOpen (K : Neighborhood E M) {U : Opens (Collapse K)} (x : openDisc false K.radius)
    (hx : collapse K (K.j x) ∈ U) : columnProjection x.val ∈ collapseNodeOpen K U :=
  ⟨x.property, by rw [collapseNodeChart_symm_projection]; exact hx⟩

omit [T2Space M] in
theorem collapseNodeOpen_mono (K : Neighborhood E M) {U V : Opens (Collapse K)} (h : U ≤ V) :
    collapseNodeOpen K U ≤ collapseNodeOpen K V := fun _ hA => ⟨hA.1, h hA.2⟩

theorem collapseExteriorOpen_mono (K : Neighborhood E M) {U V : Opens (Collapse K)} (h : U ≤ V) :
    collapseExteriorOpen K U ≤ collapseExteriorOpen K V := fun _ hx => ⟨hx.1, h hx.2⟩

/-- Sections of the contracted space: a locally extendible function on the node part and a
holomorphic function on the exterior part which agree through the disc bundle. -/
def collapseSectionRing (K : Neighborhood E M) (U : Opens (Collapse K)) :
    Subring ((collapseNodeOpen K U → ℂ) × (collapseExteriorOpen K U → ℂ)) where
  carrier := {fg | fg.1 ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K U) ∧
    (letI := K.atlas.charts
     _root_.ComplexGeometry.Hol (inferInstance : ChartedSpace E (collapseExteriorOpen K U)) complexCharts fg.2) ∧
    ∀ x : openDisc false K.radius, ∀ hx : K.j x ∈ collapseExteriorOpen K U,
      fg.1 ⟨columnProjection x.val,projection_mem_collapseNodeOpen K x hx.2⟩ = fg.2 ⟨K.j x,hx⟩}
  zero_mem' := ⟨(sectionRing _ _).zero_mem, by let := K.atlas.charts; exact contMDiff_const, fun _ _ => rfl⟩
  one_mem' := ⟨(sectionRing _ _).one_mem, by let := K.atlas.charts; exact contMDiff_const, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨(sectionRing _ _).add_mem ha.1 hb.1, by
      let := K.atlas.charts
      exact (ha.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 a.2).add hb.2.1,
    fun x hx => by
      show a.1 _ + b.1 _ = a.2 _ + b.2 _
      rw [ha.2.2 x hx, hb.2.2 x hx]⟩
  mul_mem' {a b} ha hb := ⟨(sectionRing _ _).mul_mem ha.1 hb.1, by
      let := K.atlas.charts
      exact (ha.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 a.2).mul hb.2.1,
    fun x hx => by
      show a.1 _ * b.1 _ = a.2 _ * b.2 _
      rw [ha.2.2 x hx, hb.2.2 x hx]⟩
  neg_mem' {a} ha := ⟨(sectionRing _ _).neg_mem ha.1, by
      let := K.atlas.charts
      exact (ha.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 a.2).neg,
    fun x hx => by
      show -a.1 _ = -a.2 _
      rw [ha.2.2 x hx]⟩

/-- Restriction of sections of the contracted space. -/
def collapseRestriction (K : Neighborhood E M) {U V : Opens (Collapse K)} (h : U ≤ V) :
    collapseSectionRing K V →+* collapseSectionRing K U where
  toFun fg := ⟨((fun x => fg.val.1 ⟨x.val,collapseNodeOpen_mono K h x.property⟩),
      (fun x => fg.val.2 ⟨x.val,collapseExteriorOpen_mono K h x.property⟩)),
    locallyExtendible_restrict _ (collapseNodeOpen_mono K h) fg.property.1, by
      let := K.atlas.charts
      exact (fg.property.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 fg.val.2).comp
        (contMDiff_inclusion (collapseExteriorOpen_mono K h)),
    fun x hx => fg.property.2.2 x ⟨hx.1, h hx.2⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The presheaf of the contracted space. -/
def collapsePresheaf (K : Neighborhood E M) : TopCat.Presheaf CommRingCat (TopCat.of (Collapse K)) where
  obj U := CommRingCat.of (collapseSectionRing K (unop U))
  map h := CommRingCat.ofHom (collapseRestriction K (leOfHom h.unop))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- Holomorphy on an open subset of a charted space is local. -/
theorem contMDiff_opens_of_local {N : Type} [TopologicalSpace N] [ChartedSpace E N] (W : Opens N) (g : W → ℂ)
    (h : ∀ x : W, ∃ V : Opens N, ∃ hV : V ≤ W, x.val ∈ V ∧
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun y : V => g ⟨y.val, hV y.property⟩)) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g := by
  classical
  intro x
  obtain ⟨V, hV, hxV, hg⟩ := h x
  let G : N → ℂ := fun y => if hy : y ∈ W then g ⟨y, hy⟩ else 0
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun y : V => G y.val) ⟨x.val, hxV⟩ := by
    have : (fun y : V => G y.val) = (fun y : V => g ⟨y.val, hV y.property⟩) :=
      funext fun y => dif_pos (hV y.property)
    rw [this]; exact hg _
  rw [contMDiffAt_subtype_iff] at h1
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun y : W => G y.val) x := contMDiffAt_subtype_iff.2 h1
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  show g y = (if hy : y.val ∈ W then g ⟨y.val, hy⟩ else 0)
  rw [dif_pos y.property]

theorem collapsePresheaf_isSheaf (K : Neighborhood E M) : (collapsePresheaf K).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hnode : ∀ i j (A : Node) (hi : A ∈ collapseNodeOpen K (U i)) (hj : A ∈ collapseNodeOpen K (U j)),
      (sf i).val.1 ⟨A, hi⟩ = (sf j).val.1 ⟨A, hj⟩ := fun i j A hi hj =>
    congrArg (fun t : collapseSectionRing K (U i ⊓ U j) => t.val.1 ⟨A, hi.1, hi.2, hj.2⟩) (hsf i j)
  have hext : ∀ i j (x : M) (hi : x ∈ collapseExteriorOpen K (U i)) (hj : x ∈ collapseExteriorOpen K (U j)),
      (sf i).val.2 ⟨x, hi⟩ = (sf j).val.2 ⟨x, hj⟩ := fun i j x hi hj =>
    congrArg (fun t : collapseSectionRing K (U i ⊓ U j) => t.val.2 ⟨x, hi.1, hi.2, hj.2⟩) (hsf i j)
  have hcovN : ∀ A : collapseNodeOpen K (iSup U), ∃ i, A.val ∈ collapseNodeOpen K (U i) := fun A => by
    obtain ⟨hA, h⟩ := A.property
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
    exact ⟨i, hA, hi⟩
  have hcovE : ∀ x : collapseExteriorOpen K (iSup U), ∃ i, x.val ∈ collapseExteriorOpen K (U i) := fun x => by
    obtain ⟨hx, h⟩ := x.property
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
    exact ⟨i, hx, hi⟩
  let f : collapseNodeOpen K (iSup U) → ℂ := fun A => (sf (hcovN A).choose).val.1 ⟨A.val, (hcovN A).choose_spec⟩
  let g : collapseExteriorOpen K (iSup U) → ℂ := fun x => (sf (hcovE x).choose).val.2 ⟨x.val, (hcovE x).choose_spec⟩
  have hf : ∀ (i : ι) (A : collapseNodeOpen K (iSup U)) (hA : A.val ∈ collapseNodeOpen K (U i)),
      f A = (sf i).val.1 ⟨A.val, hA⟩ :=
    fun i A hA => hnode (hcovN A).choose i A.val (hcovN A).choose_spec hA
  have hg : ∀ (i : ι) (x : collapseExteriorOpen K (iSup U)) (hx : x.val ∈ collapseExteriorOpen K (U i)),
      g x = (sf i).val.2 ⟨x.val, hx⟩ :=
    fun i x hx => hext (hcovE x).choose i x.val (hcovE x).choose_spec hx
  have hle : ∀ i, U i ≤ iSup U := fun i => le_iSup U i
  have hmem : (f, g) ∈ collapseSectionRing K (iSup U) := by
    refine ⟨fun A => ?_, ?_, fun x hx => ?_⟩
    · obtain ⟨i, hi⟩ := hcovN A
      obtain ⟨W, hW, hAW, h, hh, he⟩ := (sf i).property.1 ⟨A.val, hi⟩
      obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (collapseNodeOpen K (U i)).isOpen
      have hAO : A.val.val ∈ O := (Set.ext_iff.1 hOV A.val).2 hi
      refine ⟨W ∩ O, hW.inter hO, ⟨hAW, hAO⟩, h, hh.mono inter_subset_left, fun B hB => ?_⟩
      have hBi : B.val ∈ collapseNodeOpen K (U i) := (Set.ext_iff.1 hOV B.val).1 hB.2
      exact (he ⟨B.val, hBi⟩ hB.1).trans (hf i B hBi).symm
    · let := K.atlas.charts
      refine contMDiff_opens_of_local _ g fun x => ?_
      obtain ⟨i, hi⟩ := hcovE x
      refine ⟨collapseExteriorOpen K (U i), collapseExteriorOpen_mono K (hle i), hi, ?_⟩
      have : (fun y : collapseExteriorOpen K (U i) => g ⟨y.val, collapseExteriorOpen_mono K (hle i) y.property⟩) =
          (sf i).val.2 := funext fun y =>
        hg i ⟨y.val, collapseExteriorOpen_mono K (hle i) y.property⟩ y.property
      rw [this]
      exact (sf i).property.2.1
    · obtain ⟨i, hi⟩ := hcovE ⟨K.j x, hx⟩
      refine (hf i ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩
        (projection_mem_collapseNodeOpen K x hi.2)).trans (((sf i).property.2.2 x hi).trans ?_)
      exact (hg i ⟨K.j x, hx⟩ hi).symm
  refine ⟨⟨(f, g), hmem⟩, fun i => ?_, fun s hs => ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · funext A
      exact hf i ⟨A.val, collapseNodeOpen_mono K (hle i) A.property⟩ A.property
    · funext x
      exact hg i ⟨x.val, collapseExteriorOpen_mono K (hle i) x.property⟩ x.property
  · apply Subtype.ext
    apply Prod.ext
    · funext A
      obtain ⟨i, hi⟩ := hcovN A
      have := congrArg (fun t : collapseSectionRing K (U i) => t.val.1 ⟨A.val, hi⟩) (hs i)
      exact this.trans (hf i A hi).symm
    · funext x
      obtain ⟨i, hi⟩ := hcovE x
      have := congrArg (fun t : collapseSectionRing K (U i) => t.val.2 ⟨x.val, hi⟩) (hs i)
      exact this.trans (hg i x hi).symm

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
theorem chart_mem_collapseNodeOpen (K : Neighborhood E M) (U : Opens (Collapse K)) (z : U)
    (hz : z.val ∈ nodeChartDomain K) : (collapseNodeChart K ⟨z.val,hz⟩).val ∈ collapseNodeOpen K U :=
  ⟨(collapseNodeChart K ⟨z.val,hz⟩).property, by
    show ((collapseNodeChart K).symm (collapseNodeChart K ⟨z.val, hz⟩)).val ∈ U
    rw [Homeomorph.symm_apply_apply]; exact z.property⟩

omit [T2Space M] in
theorem collapsedPoint_mem_nodeChartDomain (K : Neighborhood E M) : collapsedPoint K ∈ nodeChartDomain K :=
  ⟨_, ⟨_, rfl⟩, rfl⟩

theorem mem_collapseExterior_of_not_mem (K : Neighborhood E M) {z : Collapse K} (hz : z ∉ nodeChartDomain K) :
    z ∈ collapseExterior K :=
  fun h => hz (h ▸ collapsedPoint_mem_nodeChartDomain K)

theorem exteriorSymm_mem_collapseExteriorOpen (K : Neighborhood E M) (U : Opens (Collapse K)) (z : U)
    (hz : z.val ∈ collapseExterior K) :
    ((exteriorHomeomorph K).symm ⟨z.val,hz⟩).val ∈ collapseExteriorOpen K U :=
  ⟨((exteriorHomeomorph K).symm ⟨z.val,hz⟩).property, by
    rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]; exact z.property⟩

/-- The value of a section of the contracted space at a point. -/
def collapseSectionValue (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U) (z : U) : ℂ := by
  classical
  exact if hz : z.val ∈ nodeChartDomain K then fg.val.1 ⟨(collapseNodeChart K ⟨z.val,hz⟩).val,chart_mem_collapseNodeOpen K U z hz⟩
  else fg.val.2 ⟨((exteriorHomeomorph K).symm ⟨z.val,mem_collapseExterior_of_not_mem K hz⟩).val,
    exteriorSymm_mem_collapseExteriorOpen K U z _⟩

theorem collapseSectionValue_node (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U)
    (z : U) (hz : z.val ∈ nodeChartDomain K) :
    collapseSectionValue K U fg z = fg.val.1 ⟨(collapseNodeChart K ⟨z.val,hz⟩).val, chart_mem_collapseNodeOpen K U z hz⟩ :=
  dif_pos hz

theorem collapseSectionValue_disc (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U)
    (x : openDisc false K.radius) (hx : collapse K (K.j x) ∈ U) :
    collapseSectionValue K U fg ⟨collapse K (K.j x), hx⟩ =
      fg.val.1 ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx⟩ := by
  rw [collapseSectionValue_node K U fg _ ⟨K.j x, ⟨x, rfl⟩, rfl⟩]
  exact congrArg fg.val.1 (Subtype.ext (collapseNodeChart_value K x))

theorem collapseSectionValue_exterior (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U)
    (z : U) (hz : z.val ∈ collapseExterior K) :
    collapseSectionValue K U fg z = fg.val.2 ⟨((exteriorHomeomorph K).symm ⟨z.val,hz⟩).val,
      exteriorSymm_mem_collapseExteriorOpen K U z hz⟩ := by
  by_cases hn : z.val ∈ nodeChartDomain K
  · rw [collapseSectionValue_node K U fg z hn]
    have hn' := hn
    obtain ⟨_, ⟨x, rfl⟩, hxz⟩ := hn'
    have hjx : K.j x ∉ K.curve := fun h => hz (by rw [← hxz]; exact (collapse_eq_collapsedPoint_iff K _).2 h)
    have h1 : ((exteriorHomeomorph K).symm ⟨z.val, hz⟩).val = K.j x := by
      have : (exteriorHomeomorph K) ⟨K.j x, hjx⟩ = ⟨z.val, hz⟩ := Subtype.ext hxz
      rw [← this, Homeomorph.symm_apply_apply]
    have h2 : (collapseNodeChart K ⟨z.val, hn⟩).val = columnProjection x.val := by
      have e : (⟨z.val, hn⟩ : nodeChartDomain K) = ⟨collapse K (K.j x), K.j x, ⟨x, rfl⟩, rfl⟩ :=
        Subtype.ext hxz.symm
      rw [e]; exact collapseNodeChart_value K x
    have hxU : collapse K (K.j x) ∈ U := by rw [hxz]; exact z.property
    have hc := fg.property.2.2 x ⟨hjx, hxU⟩
    exact (congrArg fg.val.1 (Subtype.ext h2)).trans (hc.trans (congrArg fg.val.2 (Subtype.ext h1.symm)))
  · exact dif_neg hn

theorem collapseSectionValue_off (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U)
    (x : M) (hx : x ∈ collapseExteriorOpen K U) :
    collapseSectionValue K U fg ⟨collapse K x, hx.2⟩ = fg.val.2 ⟨x, hx⟩ := by
  rw [collapseSectionValue_exterior K U fg _ (exteriorHomeomorph K ⟨x, hx.1⟩).property]
  apply congrArg fg.val.2
  apply Subtype.ext
  show ((exteriorHomeomorph K).symm (exteriorHomeomorph K ⟨x, hx.1⟩)).val = x
  rw [Homeomorph.symm_apply_apply]

theorem collapseSectionValue_restrict (K : Neighborhood E M) {U V : Opens (Collapse K)} (h : U ≤ V)
    (fg : collapseSectionRing K V) (z : U) :
    collapseSectionValue K U (collapseRestriction K h fg) z = collapseSectionValue K V fg ⟨z.val, h z.property⟩ := by
  unfold collapseSectionValue
  split_ifs <;> rfl

/-- Evaluation of sections at a point, as a ring homomorphism. -/
def collapseValueHom (K : Neighborhood E M) {U : Opens (Collapse K)} (z : U) : collapseSectionRing K U →+* ℂ where
  toFun fg := collapseSectionValue K U fg z
  map_one' := by unfold collapseSectionValue; split_ifs <;> rfl
  map_mul' _ _ := by unfold collapseSectionValue; split_ifs <;> rfl
  map_zero' := by unfold collapseSectionValue; split_ifs <;> rfl
  map_add' _ _ := by unfold collapseSectionValue; split_ifs <;> rfl

/-- The evaluation cocone over the neighbourhoods of a point. -/
def collapseEvaluateCocone (K : Neighborhood E M) (z : TopCat.of (Collapse K)) :
    Limits.Cocone ((OpenNhds.inclusion z).op ⋙ collapsePresheaf K) :=
  ⟨CommRingCat.of ℂ, ⟨fun U => CommRingCat.ofHom (collapseValueHom K (U := (unop U).1) ⟨z, (unop U).2⟩),
    fun U V i => by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro fg
      exact collapseSectionValue_restrict K (leOfHom i.unop) fg ⟨z, (unop V).2⟩⟩⟩

/-- Evaluation of germs of the contracted space. -/
def collapseEvaluation (K : Neighborhood E M) (z : Collapse K) : (collapsePresheaf K).stalk z →+* ℂ :=
  (Limits.colimit.desc _ (collapseEvaluateCocone K z)).hom

theorem collapseEvaluation_germ (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U) (z : U) :
    collapseEvaluation K z.val ((collapsePresheaf K).germ U z.val z.property fg) = collapseSectionValue K U fg z := by
  have h : (collapsePresheaf K).germ U z.val z.property ≫ Limits.colimit.desc _ (collapseEvaluateCocone K z.val) =
      CommRingCat.ofHom (collapseValueHom K z) := Limits.colimit.ι_desc _ _
  exact congrArg (fun a => a.hom fg) h

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem nodeChart_symm_exists (K : Neighborhood E M) (B : Node) (hB : B ∈ nodeBall K.radius) :
    ∃ y : openDisc false K.radius, columnProjection y.val = B ∧
      ((collapseNodeChart K).symm ⟨B, hB⟩).val = collapse K (K.j y) := by
  obtain ⟨y, hy⟩ := (nodeChartResolution_isQuotientMap K).surjective ⟨B, hB⟩
  have hy' : columnProjection y.val = B := congrArg Subtype.val hy
  refine ⟨y, hy', ?_⟩
  have : (⟨B, hB⟩ : nodeBall K.radius) = ⟨columnProjection y.val, y.property⟩ := Subtype.ext hy'.symm
  rw [this, collapseNodeChart_symm_projection]

omit [T2Space M] in
theorem collapse_mem_range_of_nodeChartDomain (K : Neighborhood E M) {x : M}
    (hx : collapse K x ∈ nodeChartDomain K) : x ∈ range K.j := by
  have : x ∈ collapse K ⁻¹' (collapse K '' range K.j) := hx
  rwa [collapse_preimage_image_of_subset K K.curve_subset_range] at this

theorem locallyExtendible_inv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (Z : Set F) (U : Opens Z)
    {f : U → ℂ} (hf : LocallyExtendible Z U f) (h0 : ∀ y, f y ≠ 0) : LocallyExtendible Z U (fun y => (f y)⁻¹) := by
  intro y
  obtain ⟨W, hW, hyW, h, hh, he⟩ := hf y
  have hO : IsOpen (W ∩ h ⁻¹' {0}ᶜ) := (hh.continuousOn).isOpen_inter_preimage hW isOpen_compl_singleton
  refine ⟨W ∩ h ⁻¹' {0}ᶜ, hO, ⟨hyW, ?_⟩, fun z => (h z)⁻¹, (hh.mono inter_subset_left).inv (fun z hz => hz.2),
    fun y' hy' => ?_⟩
  · show h y.val.val ≠ 0
    rw [he y hyW]; exact h0 y
  · show (h y'.val.val)⁻¹ = (f y')⁻¹
    rw [he y' hy'.1]

theorem collapseSection_isUnit (K : Neighborhood E M) {V : Opens (Collapse K)} (fg : collapseSectionRing K V)
    (h1 : ∀ A, fg.val.1 A ≠ 0) (h2 : ∀ x, fg.val.2 x ≠ 0) : IsUnit fg := by
  have hmem : ((fun A => (fg.val.1 A)⁻¹, fun x => (fg.val.2 x)⁻¹) :
      (collapseNodeOpen K V → ℂ) × (collapseExteriorOpen K V → ℂ)) ∈ collapseSectionRing K V := by
    refine ⟨locallyExtendible_inv _ _ fg.property.1 h1, ?_, fun x hx => ?_⟩
    · let := K.atlas.charts
      exact (fg.property.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 fg.val.2).inv₀ h2
    · show (fg.val.1 _)⁻¹ = (fg.val.2 _)⁻¹
      rw [fg.property.2.2 x hx]
  refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (Prod.ext (funext fun A => ?_) (funext fun x => ?_)))
  · exact mul_inv_cancel₀ (h1 A)
  · exact mul_inv_cancel₀ (h2 x)

/-- Near a point where a section does not vanish there is a smaller neighbourhood on which its
restriction vanishes nowhere. -/
theorem collapseSection_nonvanishing (K : Neighborhood E M) (U : Opens (Collapse K)) (fg : collapseSectionRing K U)
    (z : U) (hv : collapseSectionValue K U fg z ≠ 0) :
    ∃ V : Opens (Collapse K), ∃ hVU : V ≤ U, z.val ∈ V ∧
      (∀ A, (collapseRestriction K hVU fg).val.1 A ≠ 0) ∧ ∀ x, (collapseRestriction K hVU fg).val.2 x ≠ 0 := by
  by_cases hn : z.val ∈ nodeChartDomain K
  · rw [collapseSectionValue_node K U fg z hn] at hv
    obtain ⟨W, hW, hAW, h, hh, he⟩ := fg.property.1 ⟨_, chart_mem_collapseNodeOpen K U z hn⟩
    let S : Set Mat := W ∩ h ⁻¹' {0}ᶜ
    have hS : IsOpen S := (hh.continuousOn).isOpen_inter_preimage hW isOpen_compl_singleton
    let T : Set (nodeChartDomain K) := {w | w.val ∈ U ∧ (collapseNodeChart K w).val.val ∈ S}
    have hT : IsOpen T := (U.isOpen.preimage continuous_subtype_val).inter
      (hS.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp (collapseNodeChart K).continuous)))
    let V : Opens (Collapse K) := ⟨Subtype.val '' T, (nodeChartDomain K).isOpen.isOpenMap_subtype_val _ hT⟩
    have hVU : V ≤ U := by rintro _ ⟨w, hw, rfl⟩; exact hw.1
    have hnode : ∀ A : collapseNodeOpen K V, (collapseRestriction K hVU fg).val.1 A ≠ 0 := by
      intro A
      obtain ⟨hB, w, hw, hwB⟩ := A.property
      have hw' : w = (collapseNodeChart K).symm ⟨A.val, hB⟩ := Subtype.ext hwB
      have hcw : (collapseNodeChart K w).val.val = A.val.val := by rw [hw', Homeomorph.apply_symm_apply]
      have hS' : A.val.val ∈ S := hcw ▸ hw.2
      show fg.val.1 ⟨A.val, _⟩ ≠ 0
      rw [← he ⟨A.val, collapseNodeOpen_mono K hVU A.property⟩ hS'.1]
      exact hS'.2
    refine ⟨V, hVU, ⟨⟨z.val, hn⟩, ⟨z.property, hAW, ?_⟩, rfl⟩, hnode, fun x => ?_⟩
    · show h _ ≠ 0
      rw [he _ hAW]; exact hv
    · obtain ⟨y, hy⟩ := collapse_mem_range_of_nodeChartDomain K
        (show collapse K x.val ∈ nodeChartDomain K from by obtain ⟨w, -, hw⟩ := x.property.2; rw [← hw]; exact w.property)
      have hjext : K.j y ∈ collapseExteriorOpen K V := by rw [hy]; exact x.property
      have hc := fg.property.2.2 y (collapseExteriorOpen_mono K hVU hjext)
      have e : (⟨x.val, collapseExteriorOpen_mono K hVU x.property⟩ : collapseExteriorOpen K U) =
          ⟨K.j y, collapseExteriorOpen_mono K hVU hjext⟩ := Subtype.ext hy.symm
      show fg.val.2 ⟨x.val, _⟩ ≠ 0
      rw [e, ← hc]
      exact hnode ⟨columnProjection y.val, projection_mem_collapseNodeOpen K y hjext.2⟩
  · have hz := mem_collapseExterior_of_not_mem K hn
    rw [collapseSectionValue_exterior K U fg z hz] at hv
    have hcont : Continuous fg.val.2 := by
      let := K.atlas.charts
      exact (fg.property.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 fg.val.2).continuous
    let N : Set M := Subtype.val '' {x : collapseExteriorOpen K U | fg.val.2 x ≠ 0}
    have hN : IsOpen N := (collapseExteriorOpen K U).isOpen.isOpenMap_subtype_val _
      (isOpen_ne.preimage hcont)
    have hNC : Disjoint N K.curve := by
      rw [Set.disjoint_left]; rintro _ ⟨x, -, rfl⟩; exact x.property.1
    let V : Opens (Collapse K) := ⟨collapse K '' N, collapse_isOpen_image K hN (Or.inl hNC)⟩
    have hVU : V ≤ U := by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact x.property.2
    have hext : ∀ x : collapseExteriorOpen K V, (collapseRestriction K hVU fg).val.2 x ≠ 0 := by
      intro x
      have hxN : x.val ∈ N := by
        have : x.val ∈ collapse K ⁻¹' (collapse K '' N) := x.property.2
        rwa [collapse_preimage_image_of_disjoint K hNC] at this
      obtain ⟨w, hw, hwx⟩ := hxN
      show fg.val.2 ⟨x.val, _⟩ ≠ 0
      have : (⟨x.val, collapseExteriorOpen_mono K hVU x.property⟩ : collapseExteriorOpen K U) = w :=
        Subtype.ext hwx.symm
      rw [this]; exact hw
    refine ⟨V, hVU, ?_, fun A => ?_, hext⟩
    · refine ⟨((exteriorHomeomorph K).symm ⟨z.val, hz⟩).val, ⟨_, hv, rfl⟩, ?_⟩
      rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]
    · obtain ⟨hB, hBV⟩ := A.property
      obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K A.val hB
      rw [hyc] at hBV
      have hjN : K.j y ∈ N := by
        have : K.j y ∈ collapse K ⁻¹' (collapse K '' N) := hBV
        rwa [collapse_preimage_image_of_disjoint K hNC] at this
      have hjext : K.j y ∈ collapseExteriorOpen K V := ⟨fun h => hNC.ne_of_mem hjN h rfl, hBV⟩
      have hc := (collapseRestriction K hVU fg).property.2.2 y hjext
      have e : (⟨columnProjection y.val, projection_mem_collapseNodeOpen K y hjext.2⟩ : collapseNodeOpen K V) = A :=
        Subtype.ext hy
      rw [e] at hc
      rw [hc]
      exact hext ⟨K.j y, hjext⟩

theorem collapseEvaluation_isUnit (K : Neighborhood E M) (z : Collapse K) (a : (collapsePresheaf K).stalk z) :
    IsUnit a ↔ collapseEvaluation K z a ≠ 0 := by
  constructor
  · intro ha
    exact (ha.map (collapseEvaluation K z)).ne_zero
  · intro ha
    obtain ⟨U, hzU, fg, rfl⟩ := (collapsePresheaf K).exists_germ_eq a
    have hv : collapseSectionValue K U fg ⟨z, hzU⟩ ≠ 0 := by
      rw [← collapseEvaluation_germ K U fg ⟨z, hzU⟩]; exact ha
    obtain ⟨V, hVU, hzV, h1, h2⟩ := collapseSection_nonvanishing K U fg ⟨z, hzU⟩ hv
    have hres : (collapsePresheaf K).germ U z hzU fg =
        (collapsePresheaf K).germ V z hzV (collapseRestriction K hVU fg) :=
      (TopCat.Presheaf.germ_res_apply (collapsePresheaf K) (homOfLE hVU) z hzV fg).symm
    rw [hres]
    exact (collapseSection_isUnit K _ h1 h2).map (ConcreteCategory.hom ((collapsePresheaf K).germ V z hzV))

theorem collapse_isLocalRing (K : Neighborhood E M) (z : Collapse K) :
    IsLocalRing ((collapsePresheaf K).stalk z) := by
  have hu := collapseEvaluation_isUnit K z
  have : Nontrivial ((collapsePresheaf K).stalk z) := ⟨⟨0, 1, fun h => by
    have := congrArg (collapseEvaluation K z) h
    simp at this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : collapseEvaluation K z a = 0
  · right; rw [hu, map_sub, map_one, ha]; simp
  · left; exact (hu a).2 ha

/-- The contracted space as an evaluated space. -/
def collapseEvaluated (K : Neighborhood E M) : EvaluatedSpace where
  ringed :=
    { carrier := TopCat.of (Collapse K)
      presheaf := collapsePresheaf K
      IsSheaf := collapsePresheaf_isSheaf K
      isLocalRing := collapse_isLocalRing K }
  evaluate := collapseEvaluation K

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem collapseSectionValue_chartSymm (K : Neighborhood E M) (V : Opens (Collapse K)) (fg : collapseSectionRing K V)
    (A : collapseNodeOpen K V) :
    collapseSectionValue K V fg ⟨((collapseNodeChart K).symm ⟨A.val, A.property.1⟩).val, A.property.2⟩ = fg.val.1 A := by
  rw [collapseSectionValue_node K V fg _ ((collapseNodeChart K).symm ⟨A.val, A.property.1⟩).property]
  apply congrArg fg.val.1
  apply Subtype.ext
  show (collapseNodeChart K ((collapseNodeChart K).symm ⟨A.val, A.property.1⟩)).val = A.val
  rw [Homeomorph.apply_symm_apply]

/-- Sections of the contracted space are functions. -/
def collapseModel (K : Neighborhood E M) : FunctionModel (collapseEvaluated K) where
  val V := RingHom.pi fun z => collapseValueHom K (U := V) z
  injective V s t hst := by
    have hv : ∀ z, collapseSectionValue K V s z = collapseSectionValue K V t z := fun z => congrFun hst z
    apply Subtype.ext
    apply Prod.ext
    · funext A
      have h := hv ⟨((collapseNodeChart K).symm ⟨A.val, A.property.1⟩).val, A.property.2⟩
      exact (collapseSectionValue_chartSymm K V s A).symm.trans (h.trans (collapseSectionValue_chartSymm K V t A))
    · funext x
      have h := hv ⟨collapse K x.val, x.property.2⟩
      exact (collapseSectionValue_off K V s x.val x.property).symm.trans
        (h.trans (collapseSectionValue_off K V t x.val x.property))
  restrict {V W} i s := funext fun z => collapseSectionValue_restrict K (leOfHom i) s z
  evaluate V x hx s := collapseEvaluation_germ K V s ⟨x, hx⟩

theorem collapse_proper (K : Neighborhood E M) : IsProperMap (collapse K) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_collapse K, collapse_closed K, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := collapse_surjective K z
  by_cases hx : x ∈ K.curve
  · have : collapse K ⁻¹' {collapse K x} = K.curve := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      rw [(collapse_equations K y x).1]
      constructor
      · rintro (rfl | ⟨hy, -⟩)
        · exact hx
        · exact hy
      · exact fun hy => Or.inr ⟨hy, hx⟩
    rw [this]; exact K.curve_compact
  · have : collapse K ⁻¹' {collapse K x} = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      rw [(collapse_equations K y x).1]
      constructor
      · rintro (rfl | ⟨-, h⟩)
        · rfl
        · exact absurd h hx
      · rintro rfl; exact Or.inl rfl
    rw [this]; exact isCompact_singleton

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [CompactSpace M]

theorem collapse_compact (K : Neighborhood E M) : CompactSpace (Collapse K) := Quotient.compactSpace

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

theorem Neighborhood.finiteDimensional (K : Neighborhood E M) : FiniteDimensional ℂ E :=
  FiniteDimensional.of_finrank_pos (by rw [K.dimension]; norm_num)

/-- The image of the disc bundle. -/
def Neighborhood.image (K : Neighborhood E M) : TopologicalSpace.Opens M := ⟨range K.j, K.embedding.isOpen_range⟩

/-- The disc bundle onto its image. -/
def Neighborhood.onto (K : Neighborhood E M) (x : openDisc false K.radius) : K.image := ⟨K.j x, x, rfl⟩

/-- The disc bundle is biholomorphic to its image. -/
def Neighborhood.discIso (K : Neighborhood E M) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    Diffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) (openDisc false K.radius) K.image 1 :=
  letI := K.atlas.charts
  letI := (incidenceAtlas false).charts
  haveI := K.atlas.manifold
  haveI := incidenceAtlas_manifold false
  haveI := K.finiteDimensional
  have hhol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.onto :=
    (ComplexManifold.holomorphic_into_open_iff K.image K.onto).2 K.holomorphic
  have hinj : Injective K.onto := fun x y h => K.embedding.injective (congrArg Subtype.val h)
  have hsurj : Surjective K.onto := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have hdim : Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ E := by rw [K.dimension]; simp
  (isLocalDiffeomorph_of_bijective_mfderiv K.onto hhol
    (bijective_mfderiv_of_injective hdim _ hhol hinj)).diffeomorphOfBijective ⟨hinj, hsurj⟩

theorem Neighborhood.discIso_apply (K : Neighborhood E M) (x : openDisc false K.radius) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    (K.discIso x).val = K.j x := rfl

theorem Neighborhood.discIso_symm (K : Neighborhood E M) (x : openDisc false K.radius) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    K.discIso.symm (K.onto x) = x :=
  letI := K.atlas.charts
  letI := (incidenceAtlas false).charts
  K.discIso.symm_apply_apply x

theorem Neighborhood.j_discIso_symm (K : Neighborhood E M) (y : K.image) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    K.j (K.discIso.symm y) = y.val :=
  letI := K.atlas.charts
  letI := (incidenceAtlas false).charts
  congrArg Subtype.val (K.discIso.apply_symm_apply y)

/-- A locally extendible function composed with a holomorphic map is holomorphic. -/
theorem locallyExtendible_comp_hol {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (Z : Set F) (V : TopologicalSpace.Opens Z) {s : V → ℂ}
    (hs : LocallyExtendible Z V s) {N : Type} [TopologicalSpace N] [ChartedSpace G N] (g : N → V)
    (hg : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,F) 1 (fun y => ((g y).val.val : F))) :
    ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,ℂ) 1 (s ∘ g) := by
  intro y
  obtain ⟨W, hW, hyW, h, hh, he⟩ := hs (g y)
  have hev : (fun y' => h ((g y').val.val)) =ᶠ[𝓝 y] s ∘ g := by
    filter_upwards [(hW.preimage hg.continuous).mem_nhds hyW] with y' hy'
    exact he (g y') hy'
  have hc : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,ℂ) 1 (fun y' => h ((g y').val.val)) y :=
    ((hh.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y (hg y)
  exact hc.congr_of_eventuallyEq hev.symm

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

attribute [local instance] matSelfCharted

theorem collapseSectionValue_congr (K : Neighborhood E M) (V : Opens (Collapse K)) (s : collapseSectionRing K V)
    {z z' : Collapse K} (h : z = z') (hz : z ∈ V) (hz' : z' ∈ V) :
    collapseSectionValue K V s ⟨z, hz⟩ = collapseSectionValue K V s ⟨z', hz'⟩ := by
  subst h; rfl

/-- The values of a section of the contracted space, pulled back to `M`, are holomorphic. -/
theorem collapseSectionValue_hol (K : Neighborhood E M) (V : Opens (Collapse K)) (s : collapseSectionRing K V)
    (W : Opens M) (hW : ∀ y ∈ W, collapse K y ∈ V) :
    letI := K.atlas.charts
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun y : W => collapseSectionValue K V s ⟨collapse K y.val, hW y.val y.property⟩) := by
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  have := K.atlas.manifold
  refine contMDiff_opens_of_local W _ fun y => ?_
  by_cases hy : y.val ∈ K.curve
  · refine ⟨W ⊓ K.image, inf_le_left, ⟨y.property, K.curve_subset_range hy⟩, ?_⟩
    have hmem : ∀ y' : (W ⊓ K.image : Opens M),
        collapse K (K.j (K.discIso.symm ⟨y'.val, y'.property.2⟩)) ∈ V := fun y' => by
      rw [K.j_discIso_symm]; exact hW _ y'.property.1
    let g : (W ⊓ K.image : Opens M) → collapseNodeOpen K V := fun y' =>
      ⟨columnProjection (K.discIso.symm ⟨y'.val, y'.property.2⟩).val,
        projection_mem_collapseNodeOpen K _ (hmem y')⟩
    have key : (fun y' : (W ⊓ K.image : Opens M) =>
        collapseSectionValue K V s ⟨collapse K y'.val, hW y'.val (inf_le_left (a := W) y'.property)⟩) =
        s.val.1 ∘ g := by
      funext y'
      have e : collapse K y'.val = collapse K (K.j (K.discIso.symm ⟨y'.val, y'.property.2⟩)) := by
        rw [K.j_discIso_symm]
      rw [collapseSectionValue_congr K V s e _ (hmem y'), collapseSectionValue_disc]
      rfl
    rw [key]
    refine locallyExtendible_comp_hol _ _ s.property.1 g ?_
    have h1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1
        (fun y' : (W ⊓ K.image : Opens M) => K.discIso.symm ⟨y'.val, y'.property.2⟩) :=
      K.discIso.symm.contMDiff.comp (contMDiff_inclusion (inf_le_right : W ⊓ K.image ≤ K.image))
    exact (incidence_matrix_holomorphic false).comp (contMDiff_subtype_val.comp h1)
  · let X : Opens M := ⟨K.curveᶜ, K.curve_closed.isOpen_compl⟩
    have hle : W ⊓ X ≤ collapseExteriorOpen K V := fun x hx => ⟨hx.2, hW x hx.1⟩
    refine ⟨W ⊓ X, inf_le_left, ⟨y.property, hy⟩, ?_⟩
    have key : (fun y' : (W ⊓ X : Opens M) =>
        collapseSectionValue K V s ⟨collapse K y'.val, hW y'.val (inf_le_left (a := W) y'.property)⟩) =
        s.val.2 ∘ TopologicalSpace.Opens.inclusion hle := by
      funext y'
      exact collapseSectionValue_off K V s y'.val (hle y'.property)
    rw [key]
    exact (s.property.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 s.val.2).comp (contMDiff_inclusion hle)

/-- The contraction is holomorphic. -/
def collapseHolomorphic (K : Neighborhood E M) : ReducedAnalytic.EvaluatedMap (ReducedAnalytic.manifoldEvaluated K.atlas) (collapseEvaluated K) :=
  EvaluatedMap.ofModels (manifoldModel K.atlas) (collapseModel K)
    (TopCat.ofHom ⟨collapse K, continuous_collapse K⟩)
    (fun V s => ⟨⟨fun y => collapseSectionValue K V s ⟨collapse K y.val, y.property⟩, by
        let := K.atlas.charts
        have := K.atlas.manifold
        have := K.finiteDimensional
        exact contMDiff_infty_of_one (collapseSectionValue_hol K V s _ fun y hy => hy)⟩, rfl⟩)
    (fun y a ha => (collapseEvaluation_isUnit K y a).2 ha)

theorem collapseHolomorphic_base (K : Neighborhood E M) (x : M) : (collapseHolomorphic K).map.base x = collapse K x := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

attribute [local instance] matSelfCharted

theorem collapseExteriorOpen_le_image (K : Neighborhood E M) {Q : Opens (Collapse K)} (hQ : Q ≤ nodeChartDomain K) :
    collapseExteriorOpen K Q ≤ K.image := fun _x hx => collapse_mem_range_of_nodeChartDomain K (hQ hx.2)

/-- The node part of a section over an open subset of the node chart domain, transported to the
exterior part through the disc bundle. -/
theorem nodeSection_extend (K : Neighborhood E M) {Q : Opens (Collapse K)} (hQ : Q ≤ nodeChartDomain K)
    (f : collapseNodeOpen K Q → ℂ) (hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K Q)) :
    ∃ g : collapseExteriorOpen K Q → ℂ, (f, g) ∈ collapseSectionRing K Q := by
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  have := K.atlas.manifold
  have hle := collapseExteriorOpen_le_image K hQ
  have hmem : ∀ x : collapseExteriorOpen K Q,
      collapse K (K.j (K.discIso.symm (TopologicalSpace.Opens.inclusion hle x))) ∈ Q := fun x => by
    rw [K.j_discIso_symm]; exact x.property.2
  let φ : collapseExteriorOpen K Q → collapseNodeOpen K Q := fun x =>
    ⟨columnProjection (K.discIso.symm (TopologicalSpace.Opens.inclusion hle x)).val,
      projection_mem_collapseNodeOpen K _ (hmem x)⟩
  refine ⟨f ∘ φ, hf, ?_, fun x hx => ?_⟩
  · refine locallyExtendible_comp_hol _ _ hf φ ?_
    have h1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1
        (fun x : collapseExteriorOpen K Q => K.discIso.symm (TopologicalSpace.Opens.inclusion hle x)) :=
      K.discIso.symm.contMDiff.comp (contMDiff_inclusion hle)
    exact (incidence_matrix_holomorphic false).comp (contMDiff_subtype_val.comp h1)
  · show f _ = f _
    congr 1
    apply Subtype.ext
    show columnProjection x.val = columnProjection (K.discIso.symm (K.onto x)).val
    rw [K.discIso_symm]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- On the image of the disc bundle the contracted space is the node ball. -/
def collapseNodeIso (K : Neighborhood E M) :
    EvaluatedIso ((collapseEvaluated K).restrict (nodeChartDomain K)) (nodeEvaluated.restrict (nodeBall K.radius)) := by
  classical
  let mA := restrictModel (collapseModel K) (nodeChartDomain K)
  let mB := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated) (nodeBall K.radius)
  let h : ((collapseEvaluated K).restrict (nodeChartDomain K)).Space ≃ₜ (nodeEvaluated.restrict (nodeBall K.radius)).Space :=
    collapseNodeChart K
  refine EvaluatedIso.ofModels mA mB h ?_ ?_
  · intro W s
    let X : Opens (collapseEvaluated K).Space :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((nodeChartDomain K).isOpen.isOpenEmbedding_subtypeVal (X := (collapseEvaluated K).Space)).isOpenMap).obj
        ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    let Y : Opens nodeEvaluated.Space :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((nodeBall K.radius).isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap).obj W
    have hQ : X ≤ nodeChartDomain K := by rintro _ ⟨p, -, rfl⟩; exact p.property
    have hXY : collapseNodeOpen K X ≤ Y := by
      rintro A ⟨hA, p, hp, hpA⟩
      have hp' : p = (collapseNodeChart K).symm ⟨A, hA⟩ := Subtype.ext hpA
      refine ⟨⟨A, hA⟩, ?_, rfl⟩
      have h2 : h p = ⟨A, hA⟩ := by rw [hp']; exact (collapseNodeChart K).apply_symm_apply _
      rw [← h2]; exact hp
    let s' : sectionRing {A : Mat | A.det = 0} Y := s
    let f : collapseNodeOpen K X → ℂ := fun A => s'.val ⟨A.val, hXY A.property⟩
    have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K X) :=
      locallyExtendible_restrict _ hXY s'.property
    obtain ⟨g, hg⟩ := nodeSection_extend K hQ f hf
    refine ⟨⟨(f, g), hg⟩, ?_⟩
    funext y
    show collapseSectionValue K X ⟨(f, g), hg⟩ ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ =
      s'.val ⟨(h y.val).val, ⟨h y.val, y.property, rfl⟩⟩
    rw [collapseSectionValue_node K X _ _ y.val.property]
    rfl
  · intro W t
    let X : Opens (collapseEvaluated K).Space :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((nodeChartDomain K).isOpen.isOpenEmbedding_subtypeVal (X := (collapseEvaluated K).Space)).isOpenMap).obj
        ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    let Y : Opens nodeEvaluated.Space :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((nodeBall K.radius).isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap).obj W
    have hYX : Y ≤ collapseNodeOpen K X := by
      rintro A ⟨w, hw, rfl⟩
      refine ⟨w.property, (collapseNodeChart K).symm w, ?_, rfl⟩
      show h ((collapseNodeChart K).symm w) ∈ W
      rw [show h ((collapseNodeChart K).symm w) = w from (collapseNodeChart K).apply_symm_apply w]
      exact hw
    let t' : collapseSectionRing K X := t
    refine ⟨⟨fun A => t'.val.1 ⟨A.val, hYX A.property⟩, locallyExtendible_restrict _ hYX t'.property.1⟩, ?_⟩
    funext y
    show collapseSectionValue K X t' ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ =
      t'.val.1 ⟨(h y.val).val, hYX ⟨h y.val, y.property, rfl⟩⟩
    rw [collapseSectionValue_node K X _ _ y.val.property]
    rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem collapseNodeIso_base (K : Neighborhood E M) (x : nodeChartDomain K) :
    (collapseNodeIso K).iso.hom.base x = collapseNodeChart K x := rfl

theorem collapseNodeOpen_ne_zero (K : Neighborhood E M) {Y : Opens (Collapse K)} (hY : Y ≤ collapseExterior K)
    (A : collapseNodeOpen K Y) : A.val.val ≠ 0 := by
  intro h0
  obtain ⟨hA, hAY⟩ := A.property
  obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K A.val hA
  have hcurve : K.j y ∈ K.curve := (K.j_mem_curve_iff y).2 (by rw [hy]; exact h0)
  apply hY hAY
  rw [hyc]; exact (collapse_eq_collapsedPoint_iff K _).2 hcurve

/-- The part of the disc bundle mapped into an open subset of `M`, as an open subset of the column
resolution. -/
def discPart (K : Neighborhood E M) (X : Opens M) : Opens ColumnIncidence :=
  ⟨{q | ∃ hq : q ∈ openDisc false K.radius, K.j ⟨q, hq⟩ ∈ X},by
    have : {q | ∃ hq : q ∈ openDisc false K.radius, K.j ⟨q, hq⟩ ∈ X} =
        Subtype.val '' (K.j ⁻¹' (X : Set M)) := by
      ext q
      constructor
      · rintro ⟨hq, h⟩; exact ⟨⟨q, hq⟩, h, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    rw [this]
    exact (openDisc false K.radius).isOpen.isOpenMap_subtype_val _ (X.isOpen.preimage K.embedding.continuous)⟩

omit [T2Space M] in
theorem discPart_le (K : Neighborhood E M) (X : Opens M) : discPart K X ≤ openDisc false K.radius :=
  fun _ hq => hq.1

/-- A Hausdorff complex manifold is Hausdorff as an evaluated space. -/
instance manifoldEvaluated_t2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type} [TopologicalSpace N]
    [T2Space N] (a : Atlas F N) : T2Space (ReducedAnalytic.manifoldEvaluated a).Space :=
  inferInstanceAs (T2Space N)

/-- Off the curve the contracted space is the exterior. -/
def collapseExteriorIso (K : Neighborhood E M) :
    EvaluatedIso ((manifoldEvaluated K.atlas).restrict (exterior K)) ((collapseEvaluated K).restrict (collapseExterior K)) := by
  classical
  let mA := restrictModel (manifoldModel K.atlas) (exterior K : Opens M)
  let mB := restrictModel (collapseModel K) (collapseExterior K)
  let h : ((manifoldEvaluated K.atlas).restrict (exterior K : Opens M)).Space ≃ₜ
      ((collapseEvaluated K).restrict (collapseExterior K)).Space := exteriorHomeomorph K
  have hextOpen : IsOpen ((exterior K : Opens M) : Set M) := (exterior K).isOpen
  refine EvaluatedIso.ofModels mA mB h ?_ ?_
  · intro W s
    let := K.atlas.charts
    have := K.atlas.manifold
    have := K.finiteDimensional
    let X : Opens M :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        hextOpen.isOpenEmbedding_subtypeVal.isOpenMap).obj
        ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    let Y : Opens (Collapse K) :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((collapseExterior K).isOpen.isOpenEmbedding_subtypeVal (X := (collapseEvaluated K).Space)).isOpenMap).obj W
    let s' : collapseSectionRing K Y := s
    have hW : ∀ y ∈ X, collapse K y ∈ Y := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨h p, hp, rfl⟩
    refine ⟨⟨fun y => collapseSectionValue K Y s' ⟨collapse K y.val, hW y.val y.property⟩,
      contMDiff_infty_of_one (collapseSectionValue_hol K Y s' X hW)⟩, ?_⟩
    funext y
    rfl
  · intro W u
    let := K.atlas.charts
    have := K.atlas.manifold
    have := K.finiteDimensional
    let X : Opens M :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        hextOpen.isOpenEmbedding_subtypeVal.isOpenMap).obj
        ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    let Y : Opens (Collapse K) :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((collapseExterior K).isOpen.isOpenEmbedding_subtypeVal (X := (collapseEvaluated K).Space)).isOpenMap).obj W
    let u' : ContMDiffMap 𝓘(ℂ, E) 𝓘(ℂ, ℂ) X ℂ ∞ := u
    have hextX : collapseExteriorOpen K Y ≤ X := by
      rintro x ⟨hx1, w, hw, hwx⟩
      refine ⟨⟨x, hx1⟩, ?_, rfl⟩
      show h ⟨x, hx1⟩ ∈ W
      have : h ⟨x, hx1⟩ = w := Subtype.ext hwx.symm
      rw [this]; exact hw
    have hY : Y ≤ collapseExterior K := by rintro _ ⟨w, -, rfl⟩; exact w.property
    let g : collapseExteriorOpen K Y → ℂ := fun x => u' ⟨x.val, hextX x.property⟩
    have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g :=
      ((u'.contMDiff.of_le (by exact_mod_cast le_top)).comp (contMDiff_inclusion hextX))
    have hlift : ∀ A : collapseNodeOpen K Y,
        K.j ⟨columnLiftOf A.val (collapseNodeOpen_ne_zero K hY A), A.property.1⟩ ∈ collapseExteriorOpen K Y :=
      fun A => by
        refine ⟨(K.j_mem_curve_iff _).not.2 (collapseNodeOpen_ne_zero K hY A), ?_⟩
        have e : collapse K (K.j ⟨columnLiftOf A.val (collapseNodeOpen_ne_zero K hY A), A.property.1⟩) =
            ((collapseNodeChart K).symm ⟨A.val, A.property.1⟩).val :=
          (congrArg Subtype.val (collapseNodeChart_symm_projection K
            ⟨columnLiftOf A.val (collapseNodeOpen_ne_zero K hY A), A.property.1⟩)).symm
        rw [e]; exact A.property.2
    let f : collapseNodeOpen K Y → ℂ := fun A => g ⟨_, hlift A⟩
    have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K Y) := by
      intro A0
      let Uc := discPart K (collapseExteriorOpen K Y)
      let fc : Uc → ℂ := fun q => g ⟨K.j ⟨q.val, q.property.1⟩, q.property.2⟩
      have hfc : letI := columnAtlas.charts; ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 fc := by
        let := columnAtlas.charts
        have := columnAtlas.manifold
        have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1
            (fun q : Uc => (⟨K.j ⟨q.val, q.property.1⟩, q.property.2⟩ : collapseExteriorOpen K Y)) :=
          (ComplexManifold.holomorphic_into_open_iff _ _).2
            ((K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j).comp
              (contMDiff_inclusion (discPart_le K (collapseExteriorOpen K Y))))
        exact hg.comp h1
      have hmemU : ∀ A : collapseNodeOpen K Y, columnLiftOf A.val (collapseNodeOpen_ne_zero K hY A) ∈ Uc :=
        fun A => ⟨A.property.1, hlift A⟩
      obtain ⟨W', hW', hAW', g', hg', he'⟩ :=
        node_localExtension Uc fc hfc A0.val (collapseNodeOpen_ne_zero K hY A0) (hmemU A0)
      exact ⟨W', hW', hAW', g', hg', fun B hB => he' B.val (collapseNodeOpen_ne_zero K hY B) (hmemU B) hB⟩
    have hcompat : ∀ x : openDisc false K.radius, ∀ hx : K.j x ∈ collapseExteriorOpen K Y,
        f ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩ = g ⟨K.j x, hx⟩ := by
      intro x hx
      show g _ = g _
      congr 1
      apply Subtype.ext
      show K.j _ = K.j x
      congr 1
      apply Subtype.ext
      exact columnLiftOf_eq _ (collapseNodeOpen_ne_zero K hY
        ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩) x.val rfl
    refine ⟨⟨(f, g), hf, hg, hcompat⟩, ?_⟩
    funext y
    show u' ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ = collapseSectionValue K Y ⟨(f, g), hf, hg, hcompat⟩
      ⟨(h y.val).val, ⟨h y.val, y.property, rfl⟩⟩
    rw [collapseSectionValue_exterior K Y _ _ (h y.val).property]
    show u' _ = u' _
    have e : (y.val : exterior K).val = ((exteriorHomeomorph K).symm (exteriorHomeomorph K y.val)).val :=
      congrArg (fun q : exterior K => q.val) ((exteriorHomeomorph K).symm_apply_apply y.val).symm
    exact congrArg u' (Subtype.ext e)

theorem collapseExteriorIso_base (K : Neighborhood E M) (x : exterior K) :
    (collapseExteriorIso K).iso.hom.base x = exteriorHomeomorph K x := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section RestrictTools

variable {A : EvaluatedSpace}

/-- The image in `A` of an open subset of a restriction of `A`. -/
abbrev restrictImage (V : Opens A.Space) (U : Opens (A.restrict V).Space) : Opens A.Space :=
  (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    (V.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap).obj U

/-- A restriction of a restriction is homeomorphic to the restriction to the image. -/
def restrictRestrictHomeo (V : Opens A.Space) (U : Opens (A.restrict V).Space) :
    ((A.restrict V).restrict U).Space ≃ₜ (A.restrict (restrictImage V U)).Space where
  toFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  invFun y := ⟨⟨y.val, by obtain ⟨u, -, hu⟩ := y.property; rw [← hu]; exact u.property⟩, by
    obtain ⟨u, hu, hu'⟩ := y.property
    have : (⟨y.val, by rw [← hu']; exact u.property⟩ : V) = u := Subtype.ext hu'.symm
    rw [this]; exact hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- A restriction of a restriction is the restriction to the image. -/
def restrictRestrictIso (m : FunctionModel A) (V : Opens A.Space) (U : Opens (A.restrict V).Space) :
    EvaluatedIso ((A.restrict V).restrict U) (A.restrict (restrictImage V U)) := by
  let h := restrictRestrictHomeo V U
  refine EvaluatedIso.ofModels (restrictModel (restrictModel m V) U) (restrictModel m (restrictImage V U)) h ?_ ?_
  · intro W s
    have hle : (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        (V.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap).obj
        ((IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        (U.isOpen.isOpenEmbedding_subtypeVal (X := (A.restrict V).Space)).isOpenMap).obj
        ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)) ≤
        (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((restrictImage V U).isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap).obj W := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨h u, hu, rfl⟩
    refine ⟨A.ringed.presheaf.map (homOfLE hle).op s, ?_⟩
    funext y
    exact congrFun (m.restrict (homOfLE hle) s) ⟨y.val.val.val, _⟩
  · intro W t
    have hle : (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        ((restrictImage V U).isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap).obj W ≤
        (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        (V.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap).obj
        ((IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
        (U.isOpen.isOpenEmbedding_subtypeVal (X := (A.restrict V).Space)).isOpenMap).obj
        ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(h.symm z).val, ⟨h.symm z, ?_, rfl⟩, rfl⟩
      show h (h.symm z) ∈ W
      exact cast (congrArg (· ∈ W) (h.apply_symm_apply z).symm) hz
    refine ⟨A.ringed.presheaf.map (homOfLE hle).op t, ?_⟩
    funext y
    exact (congrFun (m.restrict (homOfLE hle) t) ⟨y.val.val.val, _⟩).symm

theorem restrictRestrictIso_base (m : FunctionModel A) (V : Opens A.Space) (U : Opens (A.restrict V).Space)
    (x : ((A.restrict V).restrict U).Space) :
    ((restrictRestrictIso m V U).iso.hom.base x).val = x.val.val := rfl

/-- Restrictions to equal open subsets are isomorphic. -/
def restrictEqIso (m : FunctionModel A) {U U' : Opens A.Space} (h : U = U') :
    EvaluatedIso (A.restrict U) (A.restrict U') := by
  subst h
  exact EvaluatedIso.ofModels (restrictModel m U) (restrictModel m U) (Homeomorph.refl _)
    (fun _ s => ⟨s, rfl⟩) (fun _ t => ⟨t, rfl⟩)

theorem smooth_of_restrict (m : FunctionModel A) {V : Opens A.Space} {d : ℕ} {x : (A.restrict V).Space}
    (h : ReducedAnalytic.Smooth (A.restrict V) d x) : ReducedAnalytic.Smooth A d x.val := by
  obtain ⟨U, hxU, Ω, ⟨f⟩⟩ := h
  exact ⟨restrictImage V U, ⟨x, hxU, rfl⟩, Ω, ⟨(restrictRestrictIso m V U).symm.trans f⟩⟩

end RestrictTools

section SubsetTools

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The points of an open subset of a subset. -/
def subsetImage (S : Set F) (V : Opens (evaluatedSubset S).Space) : Set F :=
  (Subtype.val : S → F) '' (V : Set (evaluatedSubset S).Space)

/-- An open subset of a subset, as a subset. -/
def subsetRestrictHomeo (S : Set F) (V : Opens (evaluatedSubset S).Space) :
    ((evaluatedSubset S).restrict V).Space ≃ₜ (evaluatedSubset (subsetImage S V)).Space where
  toFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  invFun y := ⟨⟨y.val, by obtain ⟨u, -, hu⟩ := y.property; rw [← hu]; exact u.property⟩, by
    obtain ⟨u, hu, hu'⟩ := y.property
    have : (⟨y.val, by rw [← hu']; exact u.property⟩ : S) = u := Subtype.ext hu'.symm
    rw [this]; exact hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- The restriction of a subset to an open subset is the smaller subset. -/
def subsetRestrictIso (S : Set F) (V : Opens (evaluatedSubset S).Space) :
    EvaluatedIso ((evaluatedSubset S).restrict V) (evaluatedSubset (subsetImage S V)) := by
  let h := subsetRestrictHomeo S V
  refine EvaluatedIso.ofModels (restrictModel (subsetModel S) V) (subsetModel _) h ?_ ?_
  · intro W s
    let Q : Opens S := (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (V.isOpen.isOpenEmbedding_subtypeVal (X := (evaluatedSubset S).Space)).isOpenMap).obj
      ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    have hpt : ∀ x : Q, ∃ hx : x.val.val ∈ subsetImage S V, (⟨x.val.val, hx⟩ : subsetImage S V) ∈ W :=
      fun x => by
        obtain ⟨v, hv, hvx⟩ := x.property
        have hvx' : v.val.val = x.val.val := congrArg (fun q : S => q.val) hvx
        refine ⟨⟨v.val, v.property, hvx'⟩, ?_⟩
        have : h v = ⟨x.val.val, ⟨v.val, v.property, hvx'⟩⟩ := Subtype.ext hvx'
        rw [← this]; exact hv
    let s' : sectionRing (subsetImage S V) W := s
    refine ⟨⟨fun x => s'.val ⟨⟨x.val.val, (hpt x).1⟩, (hpt x).2⟩, fun x => ?_⟩, rfl⟩
    obtain ⟨W₀, hW₀, hxW₀, g, hg, he⟩ := s'.property ⟨⟨x.val.val, (hpt x).1⟩, (hpt x).2⟩
    exact ⟨W₀, hW₀, hxW₀, g, hg, fun y hy => he ⟨⟨y.val.val, (hpt y).1⟩, (hpt y).2⟩ hy⟩
  · intro W t
    let Q : Opens S := (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (V.isOpen.isOpenEmbedding_subtypeVal (X := (evaluatedSubset S).Space)).isOpenMap).obj
      ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    have hqt : ∀ w : W, ∃ hw : w.val.val ∈ S, (⟨w.val.val, hw⟩ : S) ∈ Q := fun w => by
      obtain ⟨u, hu, hu'⟩ := w.val.property
      refine ⟨hu' ▸ u.property, (h.symm w.val), ?_, ?_⟩
      · show h (h.symm w.val) ∈ W
        exact cast (congrArg (· ∈ W) (h.apply_symm_apply w.val).symm) w.property
      · rfl
    let t' : sectionRing S Q := t
    refine ⟨⟨fun w => t'.val ⟨⟨w.val.val, (hqt w).1⟩, (hqt w).2⟩, fun w => ?_⟩, rfl⟩
    obtain ⟨W₀, hW₀, hwW₀, g, hg, he⟩ := t'.property ⟨⟨w.val.val, (hqt w).1⟩, (hqt w).2⟩
    exact ⟨W₀, hW₀, hwW₀, g, hg, fun w' hw' => he ⟨⟨w'.val.val, (hqt w').1⟩, (hqt w').2⟩ hw'⟩

theorem subsetRestrictIso_base (S : Set F) (V : Opens (evaluatedSubset S).Space)
    (x : ((evaluatedSubset S).restrict V).Space) :
    ((subsetRestrictIso S V).iso.hom.base x).val = x.val.val := rfl

end SubsetTools

section SmoothRestrict

variable {A : EvaluatedSpace}

theorem smooth_restrict (m : FunctionModel A) {V : Opens A.Space} {d : ℕ} {x : A.Space} (hxV : x ∈ V)
    (h : ReducedAnalytic.Smooth A d x) : ReducedAnalytic.Smooth (A.restrict V) d ⟨x, hxV⟩ := by
  obtain ⟨U, hxU, Ω, ⟨f⟩⟩ := h
  let U' : Opens (A.restrict V).Space := ⟨{y | y.val ∈ U}, U.isOpen.preimage continuous_subtype_val⟩
  let V' : Opens (A.restrict U).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
  have heq : restrictImage V U' = restrictImage U V' := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.val, hy⟩, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.val, hy⟩, y.property, rfl⟩
  let e4 := f.symm.restrictModels (subsetModel _) (restrictModel m U) V'
  let V'' := (Opens.map f.symm.iso.hom.base).obj V'
  let Ω'' : Opens (Fin d → ℂ) := ⟨subsetImage (Ω : Set (Fin d → ℂ)) V'', Ω.isOpen.isOpenMap_subtype_val _ V''.isOpen⟩
  exact ⟨U', hxU, Ω'', ⟨(restrictRestrictIso m V U').trans ((restrictEqIso m heq).trans
    ((restrictRestrictIso m U V').symm.trans (e4.symm.trans (subsetRestrictIso _ V''))))⟩⟩

end SmoothRestrict

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section ManifoldChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type} [TopologicalSpace N]

/-- A chart domain of a complex manifold is isomorphic to the chart image. -/
def manifoldChartIso (a : Atlas F N) (p : N) :
    letI := a.charts
    EvaluatedIso ((manifoldEvaluated a).restrict ⟨(chartAt F p).source, (chartAt F p).open_source⟩)
      (evaluatedSubset (chartAt F p).target) := by
  classical
  letI := a.charts
  haveI := a.manifold
  let c := chartAt F p
  let O : Opens N := ⟨c.source, c.open_source⟩
  let Ω₀ : Opens F := ⟨c.target, c.open_target⟩
  let h : ((manifoldEvaluated a).restrict O).Space ≃ₜ (evaluatedSubset (c.target)).Space := c.toHomeomorphSourceTarget
  refine EvaluatedIso.ofModels (restrictModel (manifoldModel a) O) (subsetModel _) h ?_ ?_
  · intro V s
    let X : Opens N := (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (O.isOpen.isOpenEmbedding_subtypeVal (X := (manifoldEvaluated a).Space)).isOpenMap).obj
      ((Opens.map (TopCat.isoOfHomeo h).hom).obj V)
    have hX : ∀ y : X, ∃ hy : y.val ∈ c.source, (⟨c y.val, c.map_source hy⟩ : Ω₀) ∈ V := fun y => by
      obtain ⟨u, hu, huy⟩ := y.property
      have huy' : u.val = y.val := huy
      refine ⟨huy' ▸ u.property, ?_⟩
      have : h u = ⟨c y.val, c.map_source (huy' ▸ u.property)⟩ :=
        Subtype.ext (show c u.val = c y.val from congrArg c huy')
      rw [← this]; exact hu
    let s' : sectionRing (Ω₀ : Set F) V := s
    let g : X → V := fun y => ⟨⟨c y.val, c.map_source (hX y).1⟩, (hX y).2⟩
    have hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (fun y => ((g y).val.val : F)) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, F)) (n := 1) (x := p)).comp_contMDiff contMDiff_subtype_val
        (fun y => (hX y).1)
    refine ⟨⟨fun y => s'.val (g y), contMDiff_infty_of_one
      (locallyExtendible_comp_holomorphic Ω₀ V s'.property g hg)⟩, rfl⟩
  · intro V t
    let X : Opens N := (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (O.isOpen.isOpenEmbedding_subtypeVal (X := (manifoldEvaluated a).Space)).isOpenMap).obj
      ((Opens.map (TopCat.isoOfHomeo h).hom).obj V)
    let t' : ContMDiffMap 𝓘(ℂ, F) 𝓘(ℂ, ℂ) X ℂ ∞ := t
    have hmem : ∀ w : V, c.symm w.val.val ∈ X := fun w => by
      refine ⟨h.symm w.val, ?_, rfl⟩
      show h (h.symm w.val) ∈ V
      exact cast (congrArg (· ∈ V) (h.apply_symm_apply w.val).symm) w.property
    let f : V → ℂ := fun w => t' ⟨c.symm w.val.val, hmem w⟩
    have hf : LocallyExtendible (Ω₀ : Set F) V f := by
      refine locallyExtendible_of_holomorphic Ω₀ V f fun O' hO' => ?_
      have h1 : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1
          (fun w : O' => (⟨c.symm w.val, hmem ⟨⟨w.val, (hO' w.val w.property).1⟩, (hO' w.val w.property).2⟩⟩ : X)) :=
        (ComplexManifold.holomorphic_into_open_iff X _).2
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, F)) (n := 1) (x := p)).comp_contMDiff contMDiff_subtype_val
            (fun w => (hO' w.val w.property).1))
      exact (t'.contMDiff.of_le (by exact_mod_cast le_top)).comp h1
    refine ⟨⟨f, hf⟩, ?_⟩
    funext y
    show t' ⟨y.val.val, _⟩ = t' ⟨c.symm (c y.val.val), _⟩
    exact congrArg t' (Subtype.ext (c.left_inv y.val.property).symm)

theorem manifold_smooth (a : Atlas F N) (d : ℕ) (hd : Module.finrank ℂ F = d) (p : N) :
    ReducedAnalytic.Smooth (manifoldEvaluated a) d p := by
  let := a.charts
  let c := chartAt F p
  let L : F ≃L[ℂ] (Fin d → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hd])
  let Ω : Opens (Fin d → ℂ) := ⟨L '' c.target, L.toHomeomorph.isOpenMap _ c.open_target⟩
  refine ⟨⟨c.source, c.open_source⟩, mem_chart_source F p, Ω, ⟨(manifoldChartIso a p).trans
    (linearSubsetIso L c.target (L '' c.target) fun z => ⟨fun hz => ⟨z, hz, rfl⟩, ?_⟩)⟩⟩
  rintro ⟨w, hw, hwz⟩
  rw [← L.injective hwz]; exact hw

end ManifoldChart

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section ZeroModels

/-- A zero model with its domain cut down to an open set. -/
def zeroModelShrink (Z : ZeroModel) (O : Opens (Fin Z.dimension → ℂ)) : ZeroModel where
  dimension := Z.dimension
  equations := Z.equations
  domain := Z.domain ⊓ O
  defining := Z.defining
  holomorphic := Z.holomorphic.mono inf_le_left

/-- `x` has a neighbourhood isomorphic to a zero model. -/
def HasZeroModelAt (A : EvaluatedSpace) (x : A.Space) : Prop :=
  ∃ U : Opens A.Space, x ∈ U ∧ ∃ Z : ZeroModel, Nonempty (EvaluatedIso (A.restrict U) (evaluatedSubset Z.support))

theorem zeroModel_restrict (Z : ZeroModel) (V : Opens (evaluatedSubset Z.support).Space) :
    ∃ Z' : ZeroModel, Nonempty (EvaluatedIso ((evaluatedSubset Z.support).restrict V) (evaluatedSubset Z'.support)) := by
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 V.isOpen
  refine ⟨zeroModelShrink Z ⟨O, hO⟩, ⟨(subsetRestrictIso _ V).trans
    (linearSubsetIso (ContinuousLinearEquiv.refl ℂ _) _ _ fun y => ?_)⟩⟩
  show y ∈ subsetImage Z.support V ↔ (y ∈ Z.domain ∧ y ∈ O) ∧ Z.defining y = 0
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvO : v.val ∈ O := (Set.ext_iff.1 hOV v).2 hv
    exact ⟨⟨v.property.1, hvO⟩, v.property.2⟩
  · rintro ⟨⟨hd, hyO⟩, hz⟩
    exact ⟨⟨y, hd, hz⟩, (Set.ext_iff.1 hOV ⟨y, hd, hz⟩).1 hyO, rfl⟩

variable {A : EvaluatedSpace}

theorem hasZeroModelAt_of_restrict (m : FunctionModel A) {V : Opens A.Space} {x : (A.restrict V).Space}
    (h : HasZeroModelAt (A.restrict V) x) : HasZeroModelAt A x.val := by
  obtain ⟨U, hxU, Z, ⟨f⟩⟩ := h
  exact ⟨restrictImage V U, ⟨x, hxU, rfl⟩, Z, ⟨(restrictRestrictIso m V U).symm.trans f⟩⟩

theorem hasZeroModelAt_restrict (m : FunctionModel A) {V : Opens A.Space} {x : A.Space} (hxV : x ∈ V)
    (h : HasZeroModelAt A x) : HasZeroModelAt (A.restrict V) ⟨x, hxV⟩ := by
  obtain ⟨U, hxU, Z, ⟨f⟩⟩ := h
  let U' : Opens (A.restrict V).Space := ⟨{y | y.val ∈ U}, U.isOpen.preimage continuous_subtype_val⟩
  let V' : Opens (A.restrict U).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
  have heq : restrictImage V U' = restrictImage U V' := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.val, hy⟩, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.val, hy⟩, y.property, rfl⟩
  let e4 := f.symm.restrictModels (subsetModel _) (restrictModel m U) V'
  obtain ⟨Z', ⟨g⟩⟩ := zeroModel_restrict Z ((Opens.map f.symm.iso.hom.base).obj V')
  exact ⟨U', hxU, Z', ⟨(restrictRestrictIso m V U').trans ((restrictEqIso m heq).trans
    ((restrictRestrictIso m U V').symm.trans (e4.symm.trans g)))⟩⟩

theorem hasZeroModelAt_of_iso {B : EvaluatedSpace} (e : EvaluatedIso A B) (mA : FunctionModel A)
    (mB : FunctionModel B) {x : A.Space} (h : HasZeroModelAt B (e.iso.hom.base x)) : HasZeroModelAt A x := by
  obtain ⟨U, hxU, Z, ⟨f⟩⟩ := h
  exact ⟨(Opens.map e.iso.hom.base).obj U, hxU, Z, ⟨(e.restrictModels mA mB U).trans f⟩⟩

theorem hasZeroModelAt_of_smooth {d : ℕ} {x : A.Space} (h : ReducedAnalytic.Smooth A d x) : HasZeroModelAt A x := by
  obtain ⟨U, hxU, Ω, ⟨f⟩⟩ := h
  let Z : ZeroModel := ⟨d, 0, Ω, fun _ => 0, contDiffOn_const⟩
  refine ⟨U, hxU, Z, ⟨f.trans (linearSubsetIso (ContinuousLinearEquiv.refl ℂ _) _ _ fun y => ?_)⟩⟩
  show y ∈ Ω ↔ y ∈ Ω ∧ (0 : Fin 0 → ℂ) = 0
  exact ⟨fun hy => ⟨hy, rfl⟩, fun hy => hy.1⟩

end ZeroModels

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- Off the collapsed point the contracted space is smooth of dimension three. -/
theorem collapse_smooth_exterior (K : Neighborhood E M) (z : Collapse K) (hz : z ∈ collapseExterior K) :
    ReducedAnalytic.Smooth (collapseEvaluated K) 3 z := by
  have := K.finiteDimensional
  let p : exterior K := (exteriorHomeomorph K).symm ⟨z, hz⟩
  have h2 := smooth_restrict (manifoldModel K.atlas) (V := exterior K) p.property
    (manifold_smooth K.atlas 3 K.dimension p.val)
  have hb : (collapseExteriorIso K).iso.inv.base ⟨z, hz⟩ = p := by
    have : exteriorHomeomorph K ((collapseExteriorIso K).iso.inv.base ⟨z, hz⟩) = ⟨z, hz⟩ :=
      (collapseExteriorIso_base K _).symm.trans ((collapseExteriorIso K).inv_hom_base _)
    exact ((exteriorHomeomorph K).eq_symm_apply).2 this
  have h3 : ReducedAnalytic.Smooth ((collapseEvaluated K).restrict (collapseExterior K)) 3 ⟨z, hz⟩ := by
    refine smooth_of_iso (collapseExteriorIso K).symm (restrictModel (collapseModel K) _)
      (restrictModel (manifoldModel K.atlas) _) ?_
    exact cast (congrArg (fun w => ReducedAnalytic.Smooth ((manifoldEvaluated K.atlas).restrict (exterior K)) 3 w)
      hb.symm) h2
  exact smooth_of_restrict (collapseModel K) h3

theorem collapse_hasZeroModel_node (K : Neighborhood E M) (z : Collapse K) (hz : z ∈ nodeChartDomain K) :
    HasZeroModelAt (collapseEvaluated K) z := by
  let x := collapseNodeChart K ⟨z, hz⟩
  have h1 : HasZeroModelAt nodeEvaluated x.val := node_isReducedAnalytic.2.2 x.val
  have h2 := hasZeroModelAt_restrict (subsetModel _) (V := nodeBall K.radius) x.property h1
  have h3 : HasZeroModelAt ((collapseEvaluated K).restrict (nodeChartDomain K)) ⟨z, hz⟩ :=
    hasZeroModelAt_of_iso (collapseNodeIso K) (restrictModel (collapseModel K) _)
      (restrictModel (subsetModel _) _) h2
  exact hasZeroModelAt_of_restrict (collapseModel K) h3

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

set_option linter.unusedSectionVars false in
theorem collapse_reducedAnalytic (K : Neighborhood E M) : ReducedAnalytic.IsReducedAnalytic (collapseEvaluated K) := by
  refine ⟨collapse_hausdorff K, collapse_secondCountable K, fun z => ?_⟩
  by_cases hz : z ∈ nodeChartDomain K
  · exact collapse_hasZeroModel_node K z hz
  · exact hasZeroModelAt_of_smooth (collapse_smooth_exterior K z (mem_collapseExterior_of_not_mem K hz))

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

set_option linter.unusedSectionVars false in
theorem collapse_singular (K : Neighborhood E M) : ReducedAnalytic.singularLocus (collapseEvaluated K) = {collapsedPoint K} := by
  ext z
  constructor
  · intro hz
    by_contra hne
    exact hz 3 (collapse_smooth_exterior K z hne)
  · rintro rfl d hs
    have hcp := collapsedPoint_mem_nodeChartDomain K
    have h1 := smooth_restrict (collapseModel K) hcp hs
    let x0 : nodeBall K.radius := ⟨⟨0, by simp⟩, by
      show ‖(0 : Mat)‖ < K.radius
      simpa using K.positive⟩
    have hb : (collapseNodeIso K).iso.inv.base x0 = ⟨collapsedPoint K, hcp⟩ := by
      have : collapseNodeChart K ((collapseNodeIso K).iso.inv.base x0) = x0 :=
        (collapseNodeIso_base K _).symm.trans ((collapseNodeIso K).inv_hom_base _)
      have h' : (collapseNodeIso K).iso.inv.base x0 = (collapseNodeChart K).symm x0 :=
        ((collapseNodeChart K).eq_symm_apply).2 this
      refine h'.trans (Subtype.ext ?_)
      obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K x0.val x0.property
      exact hyc.trans ((collapse_eq_collapsedPoint_iff K _).2 ((K.j_mem_curve_iff y).2 (by rw [hy])))
    have h2 : ReducedAnalytic.Smooth (nodeEvaluated.restrict (nodeBall K.radius)) d x0 :=
      smooth_of_iso (collapseNodeIso K).symm (restrictModel (subsetModel _) _)
        (restrictModel (collapseModel K) _)
        (cast (congrArg (fun w => ReducedAnalytic.Smooth ((collapseEvaluated K).restrict (nodeChartDomain K)) d w)
          hb.symm) h1)
    exact nodeZeroNotSmooth d (smooth_of_restrict (subsetModel _) h2)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section ValueModel

theorem evaluatedIso_inv_c_injective {A B : EvaluatedSpace} (e : EvaluatedIso A B) (W : Opens A.Space) :
    Function.Injective (ConcreteCategory.hom (e.iso.inv.c.app (op W))) := by
  let F := AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace ⋙
    AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace
  have hc : IsIso (F.map e.iso.inv).c := AlgebraicGeometry.PresheafedSpace.c_isIso_of_iso _
  have := NatIso.isIso_app_of_isIso (F.map e.iso.inv).c (op W)
  exact (ConcreteCategory.bijective_of_isIso ((F.map e.iso.inv).c.app (op W))).1

/-- Sections of a reduced analytic space are functions, through their values. -/
def valueModel (Z : EvaluatedSpace) (hZ : IsReducedAnalytic Z) : FunctionModel Z where
  val V := RingHom.pi fun z : V => (Z.evaluate z.val).comp (ConcreteCategory.hom (Z.ringed.presheaf.germ V z.val z.property))
  injective V s t hst := by
    have hv : ∀ z : V, Z.evaluate z.val (Z.ringed.presheaf.germ V z.val z.property s) =
        Z.evaluate z.val (Z.ringed.presheaf.germ V z.val z.property t) := fun z => congrFun hst z
    refine TopCat.Presheaf.IsSheaf.section_ext Z.ringed.IsSheaf (U := op V) fun z hz => ?_
    obtain ⟨U, hzU, Zm, ⟨f⟩⟩ := hZ.2.2 z
    let W' : Opens (Z.restrict U).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
    have hV' : restrictImage U W' ≤ V := by rintro _ ⟨y, hy, rfl⟩; exact hy
    refine ⟨restrictImage U W', hV', ⟨⟨z, hzU⟩, hz, rfl⟩, ?_⟩
    have key : ∀ (u : Z.ringed.presheaf.obj (op V)) (y : (Opens.map f.iso.inv.base).obj W'),
        (subsetModel Zm.support).val _ (f.iso.inv.c.app (op W') (Z.ringed.presheaf.map (homOfLE hV').op u)) y =
          Z.evaluate (f.iso.inv.base y.val).val (Z.ringed.presheaf.germ V (f.iso.inv.base y.val).val y.property u) := by
      intro u y
      have e1 := ((subsetModel Zm.support).evaluate _ y.val y.property
        (f.iso.inv.c.app (op W') (Z.ringed.presheaf.map (homOfLE hV').op u))).symm
      have e2 := f.inv_value W' y.val y.property (Z.ringed.presheaf.map (homOfLE hV').op u)
      have e3 := Z.restrict_evaluate_germ U W' (f.iso.inv.base y.val) y.property
        (Z.ringed.presheaf.map (homOfLE hV').op u)
      have e4 := congrArg (Z.evaluate (f.iso.inv.base y.val).val) (TopCat.Presheaf.germ_res_apply Z.ringed.presheaf
        (homOfLE hV') (f.iso.inv.base y.val).val ⟨_, y.property, rfl⟩ u)
      exact e1.trans (e2.trans (e3.trans e4))
    apply evaluatedIso_inv_c_injective f W'
    apply (subsetModel Zm.support).injective
    funext y
    rw [key s y, key t y]
    exact hv ⟨_, y.property⟩
  restrict {V W} i s := funext fun z => congrArg (Z.evaluate z.val) (TopCat.Presheaf.germ_res_apply _ _ _ _ _)
  evaluate _ _ _ _ := rfl

end ValueModel

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

/-- Isomorphisms of evaluated spaces with function models are determined by their maps of points. -/
theorem evaluatedIso_ext {A B : EvaluatedSpace} (mA : FunctionModel A) (mB : FunctionModel B) (f g : EvaluatedIso A B)
    (h : ∀ x, f.iso.hom.base x = g.iso.hom.base x) : f.iso = g.iso := by
  apply Iso.ext
  apply AlgebraicGeometry.LocallyRingedSpace.Hom.ext'
  have hb : f.iso.hom.base = g.iso.hom.base := by ext x; exact h x
  refine AlgebraicGeometry.PresheafedSpace.Hom.ext _ _ hb ?_
  ext V s
  apply mA.injective
  rw [NatTrans.comp_app, CommRingCat.hom_comp, RingHom.comp_apply, Functor.whiskerRight_app]
  generalize_proofs hp
  have key : ∀ (j : op ((Opens.map f.iso.hom.base).obj V) ⟶ op ((Opens.map g.iso.hom.base).obj V)),
      mA.val _ (A.ringed.presheaf.map j (f.iso.hom.c.app (op V) s)) = mA.val _ (g.iso.hom.c.app (op V) s) := by
    intro j
    refine (mA.restrict j.unop (f.iso.hom.c.app (op V) s)).trans ?_
    rw [f.model_hom mA mB, g.model_hom mA mB]
    funext y
    exact congrArg (mB.val V s) (Subtype.ext (h y.val))
  exact key _

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic TopologicalSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- Another contraction of the curve: a quotient map with the same fibres onto an evaluated space,
locally the node on the image of the disc bundle and `M` off the curve. -/
structure AlternativeCollapse (K : Neighborhood E M) (Z : EvaluatedSpace) where
  c : C(M,Z.Space)
  quotient : IsQuotientMap c
  fibres : ∀ x y, c x = c y ↔ K.collapseRel.r x y
  nodeRegion : Opens Z.Space
  exteriorRegion : Opens Z.Space
  cover : nodeRegion ⊔ exteriorRegion = ⊤
  nodeIso : EvaluatedIso (Z.restrict nodeRegion) (nodeEvaluated.restrict (nodeBall K.radius))
  exteriorIso : EvaluatedIso ((manifoldEvaluated K.atlas).restrict (exterior K)) (Z.restrict exteriorRegion)
  nodePreimage : c ⁻¹' nodeRegion = range K.j
  exteriorPreimage : c ⁻¹' exteriorRegion = (exterior K : Set M)
  nodeValue : ∀ x : openDisc false K.radius, ∃ hx : c (K.j x) ∈ nodeRegion,
    (nodeIso.iso.hom.base ⟨c (K.j x),hx⟩).val = columnProjection x.val
  exteriorValue : ∀ x : exterior K, (exteriorIso.iso.hom.base x).val = c x.val

/-- The contracted space is homeomorphic to the target of another contraction. -/
def alternativeHomeo (K : Neighborhood E M) {Z : EvaluatedSpace} (P : AlternativeCollapse K Z) :
    Collapse K ≃ₜ Z.Space where
  toFun := Quotient.lift P.c (fun x y h => (P.fibres x y).2 h)
  invFun z := collapse K (Classical.choose (P.quotient.surjective z))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      show collapse K _ = collapse K x
      exact (collapse_equations K _ _).1.2 ((P.fibres _ _).1 (Classical.choose_spec (P.quotient.surjective (P.c x))))
  right_inv z := Classical.choose_spec (P.quotient.surjective z)
  continuous_toFun := Continuous.quotient_lift P.c.continuous _
  continuous_invFun := by
    rw [P.quotient.continuous_iff]
    have : (fun z => collapse K (Classical.choose (P.quotient.surjective z))) ∘ P.c = collapse K := by
      funext x
      exact (collapse_equations K _ _).1.2 ((P.fibres _ _).1 (Classical.choose_spec (P.quotient.surjective (P.c x))))
    rw [this]; exact continuous_collapse K

theorem alternativeHomeo_collapse (K : Neighborhood E M) {Z : EvaluatedSpace} (P : AlternativeCollapse K Z) (x : M) :
    alternativeHomeo K P (collapse K x) = P.c x := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem alternative_nodeValue (K : Neighborhood E M) {Z : EvaluatedSpace} (P : AlternativeCollapse K Z)
    (b : nodeBall K.radius) :
    (P.nodeIso.iso.inv.base b).val = alternativeHomeo K P ((collapseNodeChart K).symm b).val := by
  obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K b.val b.property
  obtain ⟨hx, hxv⟩ := P.nodeValue y
  have h1 : P.nodeIso.iso.hom.base ⟨P.c (K.j y), hx⟩ = b := Subtype.ext (hxv.trans hy)
  have h2 : P.nodeIso.iso.inv.base b = ⟨P.c (K.j y), hx⟩ := by
    rw [← h1]; exact P.nodeIso.hom_inv_base _
  rw [h2]
  show P.c (K.j y) = alternativeHomeo K P ((collapseNodeChart K).symm ⟨b.val, b.property⟩).val
  rw [hyc]; rfl

theorem alternative_exteriorValue (K : Neighborhood E M) {Z : EvaluatedSpace} (P : AlternativeCollapse K Z)
    (w : P.exteriorRegion) : P.c (P.exteriorIso.iso.inv.base w).val = w.val := by
  have h1 := P.exteriorValue (P.exteriorIso.iso.inv.base w)
  have h2 : (P.exteriorIso.iso.hom.base (P.exteriorIso.iso.inv.base w)).val = w.val :=
    congrArg Subtype.val (P.exteriorIso.inv_hom_base w)
  exact h1.symm.trans h2

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem alternative_pullback (K : Neighborhood E M) {Z : EvaluatedSpace} (hZ : IsReducedAnalytic Z)
    (P : AlternativeCollapse K Z) (V : Opens Z.Space) (s : Z.ringed.presheaf.obj (op V)) :
    ∃ t : (collapseEvaluated K).ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo
        (X := (collapseEvaluated K).Space) (Y := Z.Space) (alternativeHomeo K P)).hom).obj V)),
      (collapseModel K).val _ t = fun y => (valueModel Z hZ).val V s
        ⟨(TopCat.isoOfHomeo (X := (collapseEvaluated K).Space) (Y := Z.Space) (alternativeHomeo K P)).hom y.val,
          y.property⟩ := by
  classical
  let := K.atlas.charts
  have := K.atlas.manifold
  have := K.finiteDimensional
  let H := alternativeHomeo K P
  let mZ := valueModel Z hZ
  let Q : Opens (Collapse K) := (Opens.map (TopCat.isoOfHomeo
    (X := (collapseEvaluated K).Space) (Y := Z.Space) H).hom).obj V
  let sv : ∀ w : Z.Space, w ∈ V → ℂ := fun w hw => mZ.val V s ⟨w, hw⟩
  have sv_congr : ∀ (w w' : Z.Space) (_ : w = w') (hw : w ∈ V) (hw' : w' ∈ V), sv w hw = sv w' hw' := by
    intro w w' h _ _; subst h; rfl
  -- the exterior part
  let X := P.exteriorRegion
  let WX : Opens (Z.restrict X).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
  have hWX : restrictImage X WX ≤ V := by rintro _ ⟨y, hy, rfl⟩; exact hy
  let sX : (Z.restrict X).ringed.presheaf.obj (op WX) := Z.ringed.presheaf.map (homOfLE hWX).op s
  let PX := (Opens.map P.exteriorIso.iso.hom.base).obj WX
  let X0 : Opens M := restrictImage (A := manifoldEvaluated K.atlas) (exterior K) PX
  let σ : ContMDiffMap 𝓘(ℂ, E) 𝓘(ℂ, ℂ) X0 ℂ ∞ := P.exteriorIso.iso.hom.c.app (op WX) sX
  have hσ : ∀ (x : M) (hx : x ∈ X0) (hc : P.c x ∈ V), σ ⟨x, hx⟩ = sv (P.c x) hc := by
    intro x hx hc
    obtain ⟨u, hu, hux⟩ := hx
    subst hux
    have h1 := congrFun (P.exteriorIso.model_hom (restrictModel (manifoldModel K.atlas) (exterior K))
      (restrictModel mZ X) WX sX) ⟨u, hu⟩
    have h2 := congrFun (mZ.restrict (homOfLE hWX) s) ⟨(P.exteriorIso.iso.hom.base u).val,
      ⟨P.exteriorIso.iso.hom.base u, hu, rfl⟩⟩
    exact (h1.trans h2).trans (sv_congr _ _ (P.exteriorValue u) _ _)
  have hleX : collapseExteriorOpen K Q ≤ X0 := fun x hx =>
    ⟨⟨x, hx.1⟩, cast (congrArg (· ∈ V) (P.exteriorValue ⟨x, hx.1⟩).symm) hx.2, rfl⟩
  let g : collapseExteriorOpen K Q → ℂ := fun x => σ ⟨x.val, hleX x.property⟩
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g := by
    exact (σ.contMDiff.of_le (by exact_mod_cast le_top)).comp (contMDiff_inclusion hleX)
  have hgv : ∀ x : collapseExteriorOpen K Q, g x = sv (P.c x.val) x.property.2 := fun x =>
    hσ x.val (hleX x.property) x.property.2
  -- the node part
  let N := P.nodeRegion
  let WN : Opens (Z.restrict N).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
  have hWN : restrictImage N WN ≤ V := by rintro _ ⟨y, hy, rfl⟩; exact hy
  let sN : (Z.restrict N).ringed.presheaf.obj (op WN) := Z.ringed.presheaf.map (homOfLE hWN).op s
  let PN := (Opens.map P.nodeIso.iso.inv.base).obj WN
  let Y0 : Opens Node := restrictImage (A := nodeEvaluated) (nodeBall K.radius) PN
  let τ : sectionRing {A : Mat | A.det = 0} Y0 := P.nodeIso.iso.inv.c.app (op WN) sN
  have hτ : ∀ (b : nodeBall K.radius) (hb : b.val ∈ Y0)
      (hc : H ((collapseNodeChart K).symm b).val ∈ V), τ.val ⟨b.val, hb⟩ = sv _ hc := by
    intro b hb hc
    obtain ⟨b', hb', hbb⟩ := hb
    have hbeq : b' = b := Subtype.ext hbb
    subst hbeq
    have h1 := congrFun (P.nodeIso.model_inv (restrictModel mZ N)
      (restrictModel (subsetModel {A : Mat | A.det = 0}) (nodeBall K.radius)) WN sN) ⟨b', hb'⟩
    have h2 := congrFun (mZ.restrict (homOfLE hWN) s) ⟨(P.nodeIso.iso.inv.base b').val,
      ⟨P.nodeIso.iso.inv.base b', hb', rfl⟩⟩
    exact (h1.trans h2).trans (sv_congr _ _ (alternative_nodeValue K P b') _ _)
  have hleN : collapseNodeOpen K Q ≤ Y0 := fun A hA =>
    ⟨⟨A, hA.1⟩, cast (congrArg (· ∈ V) (alternative_nodeValue K P ⟨A, hA.1⟩).symm) hA.2, rfl⟩
  let f : collapseNodeOpen K Q → ℂ := fun A => τ.val ⟨A.val, hleN A.property⟩
  have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K Q) :=
    locallyExtendible_restrict _ hleN τ.property
  have hfv : ∀ A : collapseNodeOpen K Q, f A = sv _ A.property.2 := fun A =>
    hτ ⟨A.val, A.property.1⟩ (hleN A.property) A.property.2
  have hcompat : ∀ x : openDisc false K.radius, ∀ hx : K.j x ∈ collapseExteriorOpen K Q,
      f ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩ = g ⟨K.j x, hx⟩ := by
    intro x hx
    refine (hfv _).trans ((sv_congr _ _ ?_ _ _).trans (hgv ⟨K.j x, hx⟩).symm)
    exact congrArg (fun q => H q.val) (collapseNodeChart_symm_projection K x)
  refine ⟨⟨(f, g), hf, hg, hcompat⟩, ?_⟩
  funext z
  show collapseSectionValue K Q ⟨(f, g), hf, hg, hcompat⟩ z = sv (H z.val) z.property
  by_cases hn : z.val ∈ nodeChartDomain K
  · refine (collapseSectionValue_node K Q _ z hn).trans ((hfv _).trans (sv_congr _ _ ?_ _ _))
    exact congrArg (fun q => H q.val) ((collapseNodeChart K).symm_apply_apply ⟨z.val, hn⟩)
  · have hz := mem_collapseExterior_of_not_mem K hn
    refine (collapseSectionValue_exterior K Q _ z hz).trans ((hgv _).trans (sv_congr _ _ ?_ _ _))
    show H (collapse K ((exteriorHomeomorph K).symm ⟨z.val, hz⟩).val) = H z.val
    rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem alternative_pushforward (K : Neighborhood E M) {Z : EvaluatedSpace} (hZ : IsReducedAnalytic Z)
    (P : AlternativeCollapse K Z) (V : Opens Z.Space)
    (t : (collapseEvaluated K).ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo
        (X := (collapseEvaluated K).Space) (Y := Z.Space) (alternativeHomeo K P)).hom).obj V))) :
    ∃ s : Z.ringed.presheaf.obj (op V),
      (collapseModel K).val _ t = fun y => (valueModel Z hZ).val V s
        ⟨(TopCat.isoOfHomeo (X := (collapseEvaluated K).Space) (Y := Z.Space) (alternativeHomeo K P)).hom y.val,
          y.property⟩ := by
  classical
  let := K.atlas.charts
  have := K.atlas.manifold
  have := K.finiteDimensional
  let H := alternativeHomeo K P
  let mZ := valueModel Z hZ
  let Q : Opens (Collapse K) := (Opens.map (TopCat.isoOfHomeo
    (X := (collapseEvaluated K).Space) (Y := Z.Space) H).hom).obj V
  let t' : collapseSectionRing K Q := t
  -- the exterior part
  let X := P.exteriorRegion
  let WX : Opens (Z.restrict X).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
  let PX := (Opens.map P.exteriorIso.iso.hom.base).obj WX
  let X0 : Opens M := restrictImage (A := manifoldEvaluated K.atlas) (exterior K) PX
  have hle0 : X0 ≤ collapseExteriorOpen K Q := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u.property, cast (congrArg (· ∈ V) (P.exteriorValue u)) hu⟩
  let ρ : ContMDiffMap 𝓘(ℂ, E) 𝓘(ℂ, ℂ) X0 ℂ ∞ := ⟨fun x => t'.val.2 ⟨x.val, hle0 x.property⟩,
    contMDiff_infty_of_one ((t'.property.2.1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 t'.val.2).comp
      (contMDiff_inclusion hle0))⟩
  have hWX : WX ≤ (Opens.map P.exteriorIso.iso.inv.base).obj PX := fun y hy =>
    cast (congrArg (· ∈ WX) (P.exteriorIso.inv_hom_base y).symm) hy
  let sX : Z.ringed.presheaf.obj (op (restrictImage X WX)) :=
    (Z.restrict X).ringed.presheaf.map (homOfLE hWX).op (P.exteriorIso.iso.inv.c.app (op PX) ρ)
  have hsX : ∀ (w : Z.Space) (hw : w ∈ restrictImage X WX) (hwX : w ∈ X),
      mZ.val _ sX ⟨w, hw⟩ = t'.val.2 ⟨(P.exteriorIso.iso.inv.base ⟨w, hwX⟩).val,
        hle0 ⟨_, hWX (show (⟨w, hwX⟩ : X) ∈ WX from by obtain ⟨y, hy, rfl⟩ := hw; exact hy), rfl⟩⟩ := by
    intro w hw hwX
    have hy : (⟨w, hwX⟩ : X) ∈ WX := by obtain ⟨y, hy, rfl⟩ := hw; exact hy
    have h1 := congrFun ((restrictModel mZ X).restrict (homOfLE hWX) (P.exteriorIso.iso.inv.c.app (op PX) ρ))
      ⟨⟨w, hwX⟩, hy⟩
    have h2 := congrFun (P.exteriorIso.model_inv (restrictModel (manifoldModel K.atlas) (exterior K))
      (restrictModel mZ X) PX ρ) ⟨⟨w, hwX⟩, hWX hy⟩
    exact h1.trans h2
  -- the node part
  let N := P.nodeRegion
  let WN : Opens (Z.restrict N).Space := ⟨{y | y.val ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
  let PN := (Opens.map P.nodeIso.iso.inv.base).obj WN
  let Y0 : Opens Node := restrictImage (A := nodeEvaluated) (nodeBall K.radius) PN
  have hleY : Y0 ≤ collapseNodeOpen K Q := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b.property, cast (congrArg (· ∈ V) (alternative_nodeValue K P b)) hb⟩
  let υ : sectionRing {A : Mat | A.det = 0} Y0 :=
    ⟨fun A => t'.val.1 ⟨A.val, hleY A.property⟩, locallyExtendible_restrict _ hleY t'.property.1⟩
  have hWN : WN ≤ (Opens.map P.nodeIso.iso.hom.base).obj PN := fun y hy =>
    cast (congrArg (· ∈ WN) (P.nodeIso.hom_inv_base y).symm) hy
  let sN : Z.ringed.presheaf.obj (op (restrictImage N WN)) :=
    (Z.restrict N).ringed.presheaf.map (homOfLE hWN).op (P.nodeIso.iso.hom.c.app (op PN) υ)
  have hsN : ∀ (w : Z.Space) (hw : w ∈ restrictImage N WN) (hwN : w ∈ N),
      mZ.val _ sN ⟨w, hw⟩ = t'.val.1 ⟨(P.nodeIso.iso.hom.base ⟨w, hwN⟩).val,
        hleY ⟨_, hWN (show (⟨w, hwN⟩ : N) ∈ WN from by obtain ⟨y, hy, rfl⟩ := hw; exact hy), rfl⟩⟩ := by
    intro w hw hwN
    have hy : (⟨w, hwN⟩ : N) ∈ WN := by obtain ⟨y, hy, rfl⟩ := hw; exact hy
    have h1 := congrFun ((restrictModel mZ N).restrict (homOfLE hWN) (P.nodeIso.iso.hom.c.app (op PN) υ))
      ⟨⟨w, hwN⟩, hy⟩
    have h2 := congrFun (P.nodeIso.model_hom (restrictModel mZ N)
      (restrictModel (subsetModel {A : Mat | A.det = 0}) (nodeBall K.radius)) PN υ) ⟨⟨w, hwN⟩, hWN hy⟩
    exact h1.trans h2
  -- gluing
  let VN := restrictImage N WN
  let VX := restrictImage X WX
  have hVN : VN ≤ V := by rintro _ ⟨y, hy, rfl⟩; exact hy
  have hVX : VX ≤ V := by rintro _ ⟨y, hy, rfl⟩; exact hy
  have hcommon : ∀ (w : Z.Space) (hN : w ∈ VN) (hX : w ∈ VX), mZ.val VN sN ⟨w, hN⟩ = mZ.val VX sX ⟨w, hX⟩ := by
    intro w hN hX
    have hwN : w ∈ N := by obtain ⟨y, -, rfl⟩ := hN; exact y.property
    have hwX : w ∈ X := by obtain ⟨y, -, rfl⟩ := hX; exact y.property
    rw [hsN w hN hwN, hsX w hX hwX]
    let m := (P.exteriorIso.iso.inv.base ⟨w, hwX⟩).val
    have hcm : P.c m = w := alternative_exteriorValue K P ⟨w, hwX⟩
    have hmN : m ∈ range K.j := by
      rw [← P.nodePreimage]; show P.c m ∈ N; rw [hcm]; exact hwN
    obtain ⟨x, hx⟩ := hmN
    obtain ⟨hx', hxv⟩ := P.nodeValue x
    have hjx : K.j x ∈ collapseExteriorOpen K Q := by
      rw [hx]; exact hle0 ⟨_, hWX (show (⟨w, hwX⟩ : X) ∈ WX from by obtain ⟨y, hy, rfl⟩ := hX; exact hy), rfl⟩
    have e1 : (P.nodeIso.iso.hom.base ⟨w, hwN⟩).val = columnProjection x.val := by
      have : (⟨w, hwN⟩ : N) = ⟨P.c (K.j x), hx'⟩ := Subtype.ext (show w = P.c (K.j x) by rw [hx, hcm])
      rw [this]; exact hxv
    refine (congrArg t'.val.1 (Subtype.ext e1)).trans ((t'.property.2.2 x hjx).trans ?_)
    exact congrArg t'.val.2 (Subtype.ext hx)
  let U : Bool → Opens Z.Space := fun b => cond b VX VN
  let sf : ∀ b, ToType (Z.ringed.presheaf.obj (op (U b))) := fun b => match b with
    | true => sX
    | false => sN
  have hcompat : TopCat.Presheaf.IsCompatible Z.ringed.presheaf U sf := by
    intro i j
    apply mZ.injective
    rw [mZ.restrict, mZ.restrict]
    funext w
    cases i <;> cases j
    · rfl
    · exact hcommon _ _ _
    · exact (hcommon _ _ _).symm
    · rfl
  have hcover : V ≤ iSup U := by
    intro w hw
    have hw' : w ∈ N ⊔ X := by rw [P.cover]; trivial
    rcases (Opens.mem_sup.1 hw') with h | h
    · exact Opens.mem_iSup.2 ⟨false, ⟨⟨w, h⟩, hw, rfl⟩⟩
    · exact Opens.mem_iSup.2 ⟨true, ⟨⟨w, h⟩, hw, rfl⟩⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' Z.ringed.toSheafedSpace.sheaf U V
    (fun b => homOfLE (by cases b; exacts [hVN, hVX])) hcover sf hcompat
  have hsVN : ∀ (w : Z.Space) (hw : w ∈ VN), mZ.val V s ⟨w, hVN hw⟩ = mZ.val VN sN ⟨w, hw⟩ := fun w hw =>
    (congrFun (mZ.restrict (homOfLE hVN) s) ⟨w, hw⟩).symm.trans
      (congrArg (fun q => mZ.val VN q ⟨w, hw⟩) (hs false))
  have hsVX : ∀ (w : Z.Space) (hw : w ∈ VX), mZ.val V s ⟨w, hVX hw⟩ = mZ.val VX sX ⟨w, hw⟩ := fun w hw =>
    (congrFun (mZ.restrict (homOfLE hVX) s) ⟨w, hw⟩).symm.trans
      (congrArg (fun q => mZ.val VX q ⟨w, hw⟩) (hs true))
  refine ⟨s, ?_⟩
  funext z
  show collapseSectionValue K Q t' z = mZ.val V s ⟨H z.val, z.property⟩
  by_cases hn : z.val ∈ nodeChartDomain K
  · have hn' := hn
    obtain ⟨_, ⟨x, rfl⟩, hxz⟩ := hn'
    obtain ⟨hx', hxv⟩ := P.nodeValue x
    have hHz : H z.val = P.c (K.j x) := by rw [← hxz]; rfl
    have hVNz : P.c (K.j x) ∈ VN := ⟨⟨_, hx'⟩, show P.c (K.j x) ∈ V by rw [← hHz]; exact z.property, rfl⟩
    refine (collapseSectionValue_node K Q t' z hn).trans ?_
    refine Eq.trans ?_ ((congrArg (mZ.val V s) (Subtype.ext hHz)).trans (hsVN _ hVNz)).symm
    rw [hsN _ hVNz hx']
    apply congrArg t'.val.1
    apply Subtype.ext
    refine Eq.trans ?_ hxv.symm
    have e : (⟨z.val, hn⟩ : nodeChartDomain K) = ⟨collapse K (K.j x), K.j x, ⟨x, rfl⟩, rfl⟩ := Subtype.ext hxz.symm
    show (collapseNodeChart K ⟨z.val, hn⟩).val = columnProjection x.val
    rw [e]; exact collapseNodeChart_value K x
  · have hz := mem_collapseExterior_of_not_mem K hn
    let m := (exteriorHomeomorph K).symm ⟨z.val, hz⟩
    have hcm : collapse K m.val = z.val := by
      rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]
    have hHz : H z.val = P.c m.val := by rw [← hcm]; rfl
    have hmX : P.c m.val ∈ X := by
      show m.val ∈ P.c ⁻¹' X; rw [P.exteriorPreimage]; exact m.property
    have hVXz : P.c m.val ∈ VX := ⟨⟨_, hmX⟩, show P.c m.val ∈ V by rw [← hHz]; exact z.property, rfl⟩
    refine (collapseSectionValue_exterior K Q t' z hz).trans ?_
    refine Eq.trans ?_ ((congrArg (mZ.val V s) (Subtype.ext hHz)).trans (hsVX _ hVXz)).symm
    rw [hsX _ hVXz hmX]
    apply congrArg t'.val.2
    apply Subtype.ext
    have h1 : P.exteriorIso.iso.hom.base m = ⟨P.c m.val, hmX⟩ := Subtype.ext (P.exteriorValue m)
    have h2 : P.exteriorIso.iso.inv.base ⟨P.c m.val, hmX⟩ = m := by
      rw [← h1]; exact P.exteriorIso.hom_inv_base m
    exact (congrArg Subtype.val h2).symm

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic TopologicalSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The contraction is unique: any other contraction onto a reduced space is uniquely isomorphic to
it, compatibly with the maps from `M`. -/
def collapseUniqueIso (K : Neighborhood E M) (Z : EvaluatedSpace) (hZ : IsReducedAnalytic Z) (P : AlternativeCollapse K Z) :
    {e : EvaluatedIso (collapseEvaluated K) Z //
      (∀ x, e.iso.hom.base (collapse K x) = P.c x) ∧
      ∀ f : EvaluatedIso (collapseEvaluated K) Z, (∀ x, f.iso.hom.base (collapse K x) = P.c x) → f.iso = e.iso} :=
  let e := EvaluatedIso.ofModels (collapseModel K) (valueModel Z hZ) (alternativeHomeo K P)
    (alternative_pullback K hZ P) (alternative_pushforward K hZ P)
  ⟨e, fun _ => rfl, fun f hf => evaluatedIso_ext (collapseModel K) (valueModel Z hZ) f e fun z => by
    obtain ⟨x, rfl⟩ := collapse_surjective K z
    exact hf x⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- Three radii `0 < a < r < b < ε`. -/
structure Radii (ε : ℝ) where
  a : ℝ
  r : ℝ
  b : ℝ
  positive : 0 < a
  a_r : a < r
  r_b : r < b
  b_ε : b < ε

/-- The image of the open disc bundle of radius `r`. -/
def Neighborhood.openImage (K : Neighborhood E M) (r : ℝ) : Set M := K.j '' {x | incidenceNorm false x.val < r}

/-- The image of the closed disc bundle of radius `r`. -/
def Neighborhood.closedImage (K : Neighborhood E M) (r : ℝ) : Set M := K.j '' {x | incidenceNorm false x.val ≤ r}

/-- The complement of the open disc bundle of radius `r`. -/
def compactExterior (K : Neighborhood E M) (R : Radii K.radius) : Set M := (K.openImage R.r)ᶜ

omit [T2Space M] in
theorem Neighborhood.openImage_isOpen (K : Neighborhood E M) (r : ℝ) : IsOpen (K.openImage r) :=
  K.embedding.isOpenMap _ (isOpen_lt ((continuous_incidenceNorm false).comp continuous_subtype_val) continuous_const)

omit [T2Space M] in
theorem Neighborhood.closedImage_isCompact (K : Neighborhood E M) {r : ℝ} (hr : 0 < r) (hrε : r < K.radius) :
    IsCompact (K.closedImage r) := by
  have hc : IsCompact (closedDisc false r) := closedDisc_compact false r hr
  have hsub : closedDisc false r ⊆ (openDisc false K.radius : Set (Incidence false)) := fun x hx =>
    lt_of_le_of_lt (show incidenceNorm false x ≤ r from hx) hrε
  have hc' : IsCompact (Subtype.val ⁻¹' closedDisc false r : Set (openDisc false K.radius)) :=
    (openDisc false K.radius).isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hc
      (by rw [Subtype.range_coe]; exact hsub)
  exact hc'.image K.embedding.continuous

theorem Neighborhood.closedImage_isClosed (K : Neighborhood E M) {r : ℝ} (hr : 0 < r) (hrε : r < K.radius) :
    IsClosed (K.closedImage r) := (K.closedImage_isCompact hr hrε).isClosed

/-- The complement of the closed disc bundle of radius `a`. -/
def annularExterior (K : Neighborhood E M) (R : Radii K.radius) : TopologicalSpace.Opens M :=
  ⟨(K.closedImage R.a)ᶜ,(K.closedImage_isClosed R.positive (R.a_r.trans (R.r_b.trans R.b_ε))).isOpen_compl⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

set_option linter.unusedSectionVars false in
theorem compactExterior_compact [CompactSpace M] (K : Neighborhood E M) (R : Radii K.radius) :
    IsCompact (compactExterior K R) :=
  (K.openImage_isOpen R.r).isClosed_compl.isCompact

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section ManifoldOpens

variable {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {N₁ N₂ : Type} [TopologicalSpace N₁] [TopologicalSpace N₂]

theorem opensImage_mem {N : Type} [TopologicalSpace N] {U : Opens N} {P : Set U} {x : N}
    (hx : x ∈ (Subtype.val : U → N) '' P) : ∃ hxU : x ∈ U, (⟨x, hxU⟩ : U) ∈ P := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u.property, hu⟩

/-- A biholomorphism between open subsets of complex manifolds is an isomorphism of reduced
spaces. -/
def manifoldOpensIso (a₁ : Atlas F₁ N₁) (a₂ : Atlas F₂ N₂) (U₁ : Opens N₁) (U₂ : Opens N₂) (φ : U₁ ≃ₜ U₂)
    (hφ : letI := a₁.charts; letI := a₂.charts; ContMDiff 𝓘(ℂ, F₁) 𝓘(ℂ, F₂) 1 φ)
    (hψ : letI := a₁.charts; letI := a₂.charts; ContMDiff 𝓘(ℂ, F₂) 𝓘(ℂ, F₁) 1 φ.symm) :
    EvaluatedIso ((manifoldEvaluated a₁).restrict U₁) ((manifoldEvaluated a₂).restrict U₂) := by
  classical
  letI := a₁.charts
  letI := a₂.charts
  haveI := a₁.manifold
  haveI := a₂.manifold
  let h : ((manifoldEvaluated a₁).restrict U₁).Space ≃ₜ ((manifoldEvaluated a₂).restrict U₂).Space := φ
  refine EvaluatedIso.ofModels (restrictModel (manifoldModel a₁) U₁) (restrictModel (manifoldModel a₂) U₂) h ?_ ?_
  · intro W s
    let X₂ : Opens N₂ := restrictImage (A := manifoldEvaluated a₂) U₂ W
    let X₁ : Opens N₁ := restrictImage (A := manifoldEvaluated a₁) U₁ ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    let s' : ContMDiffMap 𝓘(ℂ, F₂) 𝓘(ℂ, ℂ) X₂ ℂ ∞ := s
    have hm : ∀ x : X₁, ∃ hxU : x.val ∈ U₁, ((φ ⟨x.val, hxU⟩).val ∈ X₂) :=
      fun x => by
        obtain ⟨hxU, hx⟩ := opensImage_mem x.property
        exact ⟨hxU, ⟨φ ⟨x.val, hxU⟩, hx, rfl⟩⟩
    let g : X₁ → X₂ := fun x => ⟨(φ ⟨x.val, (hm x).1⟩).val, (hm x).2⟩
    have hg : ContMDiff 𝓘(ℂ, F₁) 𝓘(ℂ, F₂) 1 g := by
      refine (ComplexManifold.holomorphic_into_open_iff X₂ g).2 ?_
      have hi : ContMDiff 𝓘(ℂ, F₁) 𝓘(ℂ, F₁) 1 (fun x : X₁ => (⟨x.val, (hm x).1⟩ : U₁)) :=
        (ComplexManifold.holomorphic_into_open_iff U₁ _).2 contMDiff_subtype_val
      have e : (Subtype.val ∘ g) = (Subtype.val ∘ φ ∘ (fun x : X₁ => (⟨x.val, (hm x).1⟩ : U₁))) := rfl
      rw [e]
      exact contMDiff_subtype_val.comp (hφ.comp hi)
    refine ⟨⟨fun x => s' (g x), contMDiff_infty_of_one ((s'.contMDiff.of_le (by exact_mod_cast le_top)).comp hg)⟩, rfl⟩
  · intro W t
    let X₂ : Opens N₂ := restrictImage (A := manifoldEvaluated a₂) U₂ W
    let X₁ : Opens N₁ := restrictImage (A := manifoldEvaluated a₁) U₁ ((Opens.map (TopCat.isoOfHomeo h).hom).obj W)
    let t' : ContMDiffMap 𝓘(ℂ, F₁) 𝓘(ℂ, ℂ) X₁ ℂ ∞ := t
    have hm : ∀ x : X₂, ∃ hxU : x.val ∈ U₂, ((φ.symm ⟨x.val, hxU⟩).val ∈ X₁) :=
      fun x => by
        obtain ⟨hxU, hx⟩ := opensImage_mem x.property
        refine ⟨hxU, ⟨φ.symm ⟨x.val, hxU⟩, ?_, rfl⟩⟩
        show h (φ.symm ⟨x.val, hxU⟩) ∈ W
        exact cast (congrArg (· ∈ W) (φ.apply_symm_apply ⟨x.val, hxU⟩).symm) hx
    let g : X₂ → X₁ := fun x => ⟨(φ.symm ⟨x.val, (hm x).1⟩).val, (hm x).2⟩
    have hg : ContMDiff 𝓘(ℂ, F₂) 𝓘(ℂ, F₁) 1 g := by
      refine (ComplexManifold.holomorphic_into_open_iff X₁ g).2 ?_
      have hi : ContMDiff 𝓘(ℂ, F₂) 𝓘(ℂ, F₂) 1 (fun x : X₂ => (⟨x.val, (hm x).1⟩ : U₂)) :=
        (ComplexManifold.holomorphic_into_open_iff U₂ _).2 contMDiff_subtype_val
      have e : (Subtype.val ∘ g) = (Subtype.val ∘ φ.symm ∘ (fun x : X₂ => (⟨x.val, (hm x).1⟩ : U₂))) := rfl
      rw [e]
      exact contMDiff_subtype_val.comp (hψ.comp hi)
    refine ⟨⟨fun x => t' (g x), contMDiff_infty_of_one ((t'.contMDiff.of_le (by exact_mod_cast le_top)).comp hg)⟩, ?_⟩
    funext y
    show t' ⟨y.val.val, _⟩ = t' ⟨(φ.symm ⟨(φ y.val).val, _⟩).val, _⟩
    have e : (y.val : U₁).val = (φ.symm (φ y.val)).val :=
      congrArg (fun q : U₁ => q.val) (φ.symm_apply_apply y.val).symm
    exact congrArg t' (Subtype.ext e)

theorem manifoldOpensIso_base (a₁ : Atlas F₁ N₁) (a₂ : Atlas F₂ N₂) (U₁ : Opens N₁) (U₂ : Opens N₂) (φ : U₁ ≃ₜ U₂)
    (hφ) (hψ) (x : ((manifoldEvaluated a₁).restrict U₁).Space) :
    (manifoldOpensIso a₁ a₂ U₁ U₂ φ hφ hψ).iso.hom.base x = φ x := rfl

end ManifoldOpens

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The image of the annulus `a < ‖·‖ < b` of the disc bundle. -/
def attachingImage (K : Neighborhood E M) (R : Radii K.radius) : TopologicalSpace.Opens M :=
  ⟨(annularExterior K R : Set M) ∩ K.openImage R.b,(annularExterior K R).isOpen.inter (K.openImage_isOpen R.b)⟩

omit [T2Space M] in
theorem attaching_mem_disc (K : Neighborhood E M) (R : Radii K.radius) (A : nodeAnnulus R.a R.b) :
    incidenceInverse false A.val (nodeAnnulus_ne_zero R.positive A) ∈ openDisc false K.radius := by
  show incidenceNorm false _ < K.radius
  rw [incidenceNorm_inverse]; exact A.property.2.trans R.b_ε

/-- The annulus of the node mapped into `M` through the column resolution. -/
def attachingMap (K : Neighborhood E M) (R : Radii K.radius) : nodeAnnulus R.a R.b → M :=
  fun A => K.j ⟨incidenceInverse false A.val (nodeAnnulus_ne_zero R.positive A),attaching_mem_disc K R A⟩

omit [T2Space M] in
theorem radialAnnulus_le_disc (K : Neighborhood E M) (R : Radii K.radius) :
    radialAnnulus false R.a R.b ≤ openDisc false K.radius := fun _ hy => hy.2.trans R.b_ε

theorem attaching_j_mem (K : Neighborhood E M) (R : Radii K.radius) (y : radialAnnulus false R.a R.b) :
    K.j ⟨y.val, radialAnnulus_le_disc K R y.property⟩ ∈ attachingImage K R := by
  show K.j _ ∉ K.closedImage R.a ∧ K.j _ ∈ K.openImage R.b
  refine ⟨fun h => ?_, ⟨⟨y.val, radialAnnulus_le_disc K R y.property⟩, y.property.2, rfl⟩⟩
  obtain ⟨y', hy', he⟩ := h
  have h2 : y'.val = y.val := congrArg (fun q : openDisc false K.radius => q.val) (K.embedding.injective he)
  have h1 : incidenceNorm false y.val ≤ R.a := h2 ▸ hy'
  exact absurd y.property.1 (not_lt.2 h1)

theorem attachingImage_le_image (K : Neighborhood E M) (R : Radii K.radius) : attachingImage K R ≤ K.image := by
  rintro _ ⟨-, ⟨y, -, rfl⟩⟩; exact ⟨y, rfl⟩

theorem attaching_symm_mem (K : Neighborhood E M) (R : Radii K.radius) (z : attachingImage K R) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    (K.discIso.symm ⟨z.val, attachingImage_le_image K R z.property⟩).val ∈ radialAnnulus false R.a R.b := by
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  obtain ⟨hz1, ⟨y, hy, hyz⟩⟩ := z.property
  have e : K.discIso.symm ⟨z.val, attachingImage_le_image K R z.property⟩ = y := by
    have : (⟨z.val, attachingImage_le_image K R z.property⟩ : K.image) = K.onto y := Subtype.ext hyz.symm
    rw [this, K.discIso_symm]
  rw [e]
  refine ⟨?_, hy⟩
  by_contra h
  exact hz1 ⟨y, not_lt.1 h, hyz⟩

/-- The disc bundle over the annulus, onto its image. -/
def attachingHomeo (K : Neighborhood E M) (R : Radii K.radius) :
    radialAnnulus false R.a R.b ≃ₜ attachingImage K R :=
  letI := K.atlas.charts
  letI := (incidenceAtlas false).charts
  { toFun := fun y => ⟨K.j ⟨y.val, radialAnnulus_le_disc K R y.property⟩, attaching_j_mem K R y⟩
    invFun := fun z => ⟨(K.discIso.symm ⟨z.val, attachingImage_le_image K R z.property⟩).val,
      attaching_symm_mem K R z⟩
    left_inv := fun y => Subtype.ext (congrArg (fun q : openDisc false K.radius => q.val)
      (K.discIso_symm ⟨y.val, radialAnnulus_le_disc K R y.property⟩))
    right_inv := fun z => Subtype.ext (K.j_discIso_symm ⟨z.val, attachingImage_le_image K R z.property⟩)
    continuous_toFun := (K.embedding.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (K.discIso.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))).subtype_mk _ }

/-- The node annulus is isomorphic to its image in `M`. -/
def attachingIso (K : Neighborhood E M) (R : Radii K.radius) :
    ReducedAnalytic.EvaluatedIso (nodeEvaluated.restrict (nodeAnnulus R.a R.b))
      ((ReducedAnalytic.manifoldEvaluated K.atlas).restrict (attachingImage K R)) :=
  haveI := K.finiteDimensional
  (annularColumnIso R.a R.b R.positive).val.trans
    (manifoldOpensIso (incidenceAtlas false) K.atlas (radialAnnulus false R.a R.b) (attachingImage K R)
      (attachingHomeo K R)
      (by
        let := K.atlas.charts
        let := (incidenceAtlas false).charts
        have := K.atlas.manifold
        have := incidenceAtlas_manifold false
        refine (ComplexManifold.holomorphic_into_open_iff _ _).2 ?_
        exact (K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j).comp
          (contMDiff_inclusion (radialAnnulus_le_disc K R)))
      (by
        let := K.atlas.charts
        let := (incidenceAtlas false).charts
        have := K.atlas.manifold
        have := incidenceAtlas_manifold false
        refine (ComplexManifold.holomorphic_into_open_iff _ _).2 ?_
        have e : (Subtype.val ∘ (attachingHomeo K R).symm) =
            Subtype.val ∘ K.discIso.symm ∘ TopologicalSpace.Opens.inclusion (attachingImage_le_image K R) := rfl
        rw [e]
        exact contMDiff_subtype_val.comp (K.discIso.symm.contMDiff.comp
          (contMDiff_inclusion (attachingImage_le_image K R)))))

theorem attachingIso_base (K : Neighborhood E M) (R : Radii K.radius) (A : nodeAnnulus R.a R.b) :
    ((attachingIso K R).iso.hom.base A).val = attachingMap K R A := by
  show (attachingHomeo K R ((annularColumnIso R.a R.b R.positive).val.iso.hom.base A)).val = _
  rw [(annularColumnIso R.a R.b R.positive).property A]
  rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

section GlueHomeo

variable {A X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {e : A → X} {f : A → Y}

theorem glue_lift_isOpenMap (g : X → Z) (h : Y → Z) (hgh : ∀ q, g (e q) = h (f q))
    (hg : IsOpenMap g) (hh : IsOpenMap h) : IsOpenMap (Glue.lift g h hgh) := by
  intro S hS
  have : Glue.lift g h hgh '' S = g '' (Glue.inl e f ⁻¹' S) ∪ h '' (Glue.inr e f ⁻¹' S) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨w, rfl⟩ := Glue.mk_surjective e f w
      rcases w with x | y
      · exact Or.inl ⟨x, hw, rfl⟩
      · exact Or.inr ⟨y, hw, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨_, hx, rfl⟩
      · exact ⟨_, hy, rfl⟩
  rw [this]
  exact (hg _ (hS.preimage (Glue.continuous_inl e f))).union (hh _ (hS.preimage (Glue.continuous_inr e f)))

/-- A gluing is homeomorphic to a space covered by two open embeddings agreeing on the overlap. -/
def glueHomeomorph (g : X → Z) (h : Y → Z) (hgh : ∀ q, g (e q) = h (f q))
    (hg : Topology.IsOpenEmbedding g) (hh : Topology.IsOpenEmbedding h)
    (hinj : Function.Injective (Glue.lift g h hgh)) (hsurj : Function.Surjective (Glue.lift g h hgh)) :
    Glue e f ≃ₜ Z :=
  (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (Glue.continuous_lift g h hgh hg.continuous hh.continuous)
    (glue_lift_isOpenMap g h hgh hg.isOpenMap hh.isOpenMap)

theorem glueHomeomorph_apply (g : X → Z) (h : Y → Z) (hgh : ∀ q, g (e q) = h (f q)) (hg hh hinj hsurj)
    (w : Glue e f) : glueHomeomorph g h hgh hg hh hinj hsurj w = Glue.lift g h hgh w := rfl

end GlueHomeo

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem incidenceInverse_of_projection (row : Bool) (x : Incidence row) (h : (incidenceProjection row x).val ≠ 0) :
    incidenceInverse row (incidenceProjection row x) h = x :=
  incidence_eq_of_projection row (by rw [incidenceInverse_projection]) (by rw [incidenceInverse_projection]; exact h)

theorem attachingMap_mem (K : Neighborhood E M) (R : Radii K.radius) (A : nodeAnnulus R.a R.b) :
    attachingMap K R A ∈ annularExterior K R := by
  have hy : incidenceInverse false A.val (nodeAnnulus_ne_zero R.positive A) ∈ radialAnnulus false R.a R.b := by
    show R.a < incidenceNorm false _ ∧ incidenceNorm false _ < R.b
    rw [incidenceNorm_inverse]; exact A.property
  exact (attaching_j_mem K R ⟨_, hy⟩).1

omit [T2Space M] in
theorem radialAnnulus_projection_mem (row : Bool) (K : Neighborhood E M) (R : Radii K.radius)
    (x : radialAnnulus row R.a R.b) : incidenceProjection row x.val ∈ nodeAnnulus R.a R.b := x.property

/-- The annulus of an incidence variety mapped to the annular exterior. -/
def annularLeft (row : Bool) (K : Neighborhood E M) (R : Radii K.radius) : radialAnnulus row R.a R.b → annularExterior K R :=
  fun x => ⟨attachingMap K R ⟨incidenceProjection row x.val,radialAnnulus_projection_mem row K R x⟩,
    attachingMap_mem K R _⟩

/-- The annulus as a part of the disc bundle of radius `b`. -/
def annularRight (row : Bool) (K : Neighborhood E M) (R : Radii K.radius) : radialAnnulus row R.a R.b → openDisc row R.b :=
  fun x => ⟨x.val,x.property.2⟩

/-- The annular exterior glued to a disc bundle along the annulus. -/
abbrev AnnularFilling (row : Bool) (K : Neighborhood E M) (R : Radii K.radius) := Glue (annularLeft row K R) (annularRight row K R)

/-- The annular exterior in the filling. -/
def annularInl (row : Bool) (K : Neighborhood E M) (R : Radii K.radius) : annularExterior K R → AnnularFilling row K R := Glue.inl _ _

/-- The disc bundle in the filling. -/
def annularInr (row : Bool) (K : Neighborhood E M) (R : Radii K.radius) : openDisc row R.b → AnnularFilling row K R := Glue.inr _ _

omit [T2Space M] in
theorem openDisc_b_le (K : Neighborhood E M) (R : Radii K.radius) : openDisc false R.b ≤ openDisc false K.radius :=
  fun _ hy => lt_trans hy R.b_ε

theorem originalReconstruction_compat (K : Neighborhood E M) (R : Radii K.radius) (q : radialAnnulus false R.a R.b) :
    (Subtype.val : annularExterior K R → M) (annularLeft false K R q) =
      (fun y : openDisc false R.b => K.j ⟨y.val, openDisc_b_le K R y.property⟩) (annularRight false K R q) := by
  show K.j _ = K.j _
  congr 1
  apply Subtype.ext
  exact incidenceInverse_of_projection false q.val _

/-- The original space is the annular exterior glued to the disc bundle. -/
def originalReconstruction (K : Neighborhood E M) (R : Radii K.radius) : AnnularFilling false K R ≃ₜ M :=
  glueHomeomorph (Subtype.val : annularExterior K R → M)
    (fun y : openDisc false R.b => K.j ⟨y.val, openDisc_b_le K R y.property⟩) (originalReconstruction_compat K R)
    (annularExterior K R).isOpen.isOpenEmbedding_subtypeVal
    (K.embedding.comp (Topology.IsOpenEmbedding.of_comp _ (openDisc false K.radius).isOpen.isOpenEmbedding_subtypeVal
      (openDisc false R.b).isOpen.isOpenEmbedding_subtypeVal))
    (Glue.lift_injective _ _ _ Subtype.val_injective
      (fun y y' h => Subtype.ext (congrArg (fun q : openDisc false K.radius => q.val) (K.embedding.injective h)))
      (fun x y hxy => by
        have hy : y.val ∈ radialAnnulus false R.a R.b := by
          refine ⟨?_, y.property⟩
          by_contra hle
          exact x.property ⟨⟨y.val, openDisc_b_le K R y.property⟩, not_lt.1 hle, hxy.symm⟩
        refine ⟨⟨y.val, hy⟩, ?_, rfl⟩
        apply Subtype.ext
        exact hxy.trans (originalReconstruction_compat K R ⟨y.val, hy⟩).symm))
    (Glue.lift_surjective _ _ _ (by
      refine Set.eq_univ_of_forall fun m => ?_
      by_cases hm : m ∈ K.closedImage R.a
      · obtain ⟨y, hy, rfl⟩ := hm
        exact Or.inr ⟨⟨y.val, lt_of_le_of_lt hy R.a_r |>.trans R.r_b⟩, rfl⟩
      · exact Or.inl ⟨⟨m, hm⟩, rfl⟩))

theorem originalReconstruction_inl (K : Neighborhood E M) (R : Radii K.radius) (x : annularExterior K R) :
    originalReconstruction K R (annularInl false K R x) = x.val := rfl

theorem originalReconstruction_inr (K : Neighborhood E M) (R : Radii K.radius) (y : openDisc false R.b) :
    originalReconstruction K R (annularInr false K R y) = K.j ⟨y.val, openDisc_b_le K R y.property⟩ := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The complex structure of the original filling. -/
def originalAnnularAtlas (K : Neighborhood E M) (R : Radii K.radius) : Atlas E (AnnularFilling false K R) :=
  CuspFilling.pullbackAtlas K.atlas (originalReconstruction K R)

theorem originalReconstruction_bihol (K : Neighborhood E M) (R : Radii K.radius) :
    Bihol (originalAnnularAtlas K R).charts K.atlas.charts (originalReconstruction K R) := by
  let H := originalReconstruction K R
  let _ := K.atlas.charts
  have := K.atlas.manifold
  change Bihol (ManifoldAtlasTransport.chartedSpace (H := E) H.symm) K.atlas.charts H
  let _ := ManifoldAtlasTransport.chartedSpace (H := E) H.symm
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := E) H.symm
  exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm, he, Homeomorph.symm_symm] using e.symm.contMDiff,
    by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph, he] using e.contMDiff⟩

theorem originalReconstruction_spec (K : Neighborhood E M) (R : Radii K.radius) :
    Bihol (originalAnnularAtlas K R).charts K.atlas.charts (originalReconstruction K R) ∧
    (∀ x, originalReconstruction K R (annularInl false K R x) = x.val) ∧
    (∀ y, originalReconstruction K R (annularInr false K R y) = K.j ⟨y.val,openDisc_b_le K R y.property⟩) ∧
    Hol (restrictComplexAtlas K.atlas (annularExterior K R)).charts (originalAnnularAtlas K R).charts (annularInl false K R) ∧
    Hol (openDiscAtlas false R.b).charts (originalAnnularAtlas K R).charts (annularInr false K R) := by
  have hB := originalReconstruction_bihol K R
  let H := originalReconstruction K R
  refine ⟨hB, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · have e : annularInl false K R = H.symm ∘ (Subtype.val : annularExterior K R → M) := by
      funext x; exact (H.symm_apply_eq.2 rfl).symm
    rw [e]
    let _ := K.atlas.charts
    let _ := (originalAnnularAtlas K R).charts
    exact (hB.2 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 H.symm).comp contMDiff_subtype_val
  · have e : annularInr false K R = H.symm ∘ (fun y : openDisc false R.b => K.j ⟨y.val, openDisc_b_le K R y.property⟩) := by
      funext y; exact (H.symm_apply_eq.2 rfl).symm
    rw [e]
    let _ := K.atlas.charts
    let _ := (originalAnnularAtlas K R).charts
    let _ := (incidenceAtlas false).charts
    exact (hB.2 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 H.symm).comp
      ((K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j).comp (contMDiff_inclusion (openDisc_b_le K R)))

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The node annulus mapped to the annular exterior. -/
def annularNodeLeft (K : Neighborhood E M) (R : Radii K.radius) : nodeAnnulus R.a R.b → annularExterior K R :=
  fun A => ⟨attachingMap K R A,attachingMap_mem K R A⟩

/-- The node annulus inside the node ball of radius `b`. -/
def annularNodeRight (K : Neighborhood E M) (R : Radii K.radius) : nodeAnnulus R.a R.b → nodeBall R.b := fun A => ⟨A.val,A.property.2⟩

/-- The annular exterior glued to the node ball. -/
abbrev AnnularNode (K : Neighborhood E M) (R : Radii K.radius) := Glue (annularNodeLeft K R) (annularNodeRight K R)

/-- The annular exterior in the node gluing. -/
def annularNodeInl (K : Neighborhood E M) (R : Radii K.radius) : annularExterior K R → AnnularNode K R := Glue.inl _ _

/-- The node ball in the node gluing. -/
def annularNodeInr (K : Neighborhood E M) (R : Radii K.radius) : nodeBall R.b → AnnularNode K R := Glue.inr _ _

omit [T2Space M] in
theorem nodeBall_b_le (K : Neighborhood E M) (R : Radii K.radius) : nodeBall R.b ≤ nodeBall K.radius :=
  fun _ hA => lt_trans hA R.b_ε

omit [T2Space M] in
theorem curve_subset_closedImage (K : Neighborhood E M) (R : Radii K.radius) : K.curve ⊆ K.closedImage R.a := by
  rintro _ ⟨l, rfl⟩
  refine ⟨⟨columnZero l, columnZero_mem_openDisc K.positive l⟩, ?_, rfl⟩
  show ‖(columnProjection (columnZero l)).val‖ ≤ R.a
  simpa [columnProjection, columnZero] using R.positive.le

theorem nodeReconstruction_compat (K : Neighborhood E M) (R : Radii K.radius) (q : nodeAnnulus R.a R.b) :
    (fun x : annularExterior K R => collapse K x.val) (annularNodeLeft K R q) =
      (fun A : nodeBall R.b => ((collapseNodeChart K).symm ⟨A.val, nodeBall_b_le K R A.property⟩).val)
        (annularNodeRight K R q) := by
  show collapse K (K.j _) = _
  have := congrArg Subtype.val (collapseNodeChart_symm_projection K
    ⟨incidenceInverse false q.val (nodeAnnulus_ne_zero R.positive q), attaching_mem_disc K R q⟩)
  refine this.symm.trans ?_
  congr 2

/-- The contracted space is the annular exterior glued to the node ball. -/
def nodeReconstruction (K : Neighborhood E M) (R : Radii K.radius) : AnnularNode K R ≃ₜ Collapse K :=
  glueHomeomorph (fun x : annularExterior K R => collapse K x.val)
    (fun A : nodeBall R.b => ((collapseNodeChart K).symm ⟨A.val, nodeBall_b_le K R A.property⟩).val)
    (nodeReconstruction_compat K R)
    (by
      have hle : (annularExterior K R : Set M) ⊆ exterior K := fun x hx hc =>
        hx (curve_subset_closedImage K R hc)
      have h1 : Topology.IsOpenEmbedding (fun x : annularExterior K R => (⟨x.val, hle x.property⟩ : exterior K)) :=
        Topology.IsOpenEmbedding.of_comp _ (exterior K).isOpen.isOpenEmbedding_subtypeVal
          (annularExterior K R).isOpen.isOpenEmbedding_subtypeVal
      exact (collapseExterior K).isOpen.isOpenEmbedding_subtypeVal.comp
        ((exteriorHomeomorph K).isOpenEmbedding.comp h1))
    (by
      have h1 : Topology.IsOpenEmbedding (fun A : nodeBall R.b => (⟨A.val, nodeBall_b_le K R A.property⟩ : nodeBall K.radius)) :=
        Topology.IsOpenEmbedding.of_comp _ (nodeBall K.radius).isOpen.isOpenEmbedding_subtypeVal
          (nodeBall R.b).isOpen.isOpenEmbedding_subtypeVal
      exact (nodeChartDomain K).isOpen.isOpenEmbedding_subtypeVal.comp
        ((collapseNodeChart K).symm.isOpenEmbedding.comp h1))
    (Glue.lift_injective _ _ _
      (fun x y h => by
        have hx : x.val ∉ K.curve := fun hc => x.property (curve_subset_closedImage K R hc)
        rcases (collapse_equations K _ _).1.1 h with h' | ⟨h', -⟩
        · exact Subtype.ext h'
        · exact absurd h' hx)
      (fun A B h => by
        have := (collapseNodeChart K).symm.injective (Subtype.ext h)
        exact Subtype.ext (congrArg (fun q : nodeBall K.radius => q.val) this))
      (fun x A hxA => by
        obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K A.val (nodeBall_b_le K R A.property)
        have hx : x.val ∉ K.curve := fun hc => x.property (curve_subset_closedImage K R hc)
        have h2 : collapse K x.val = collapse K (K.j y) := hxA.trans hyc
        rcases (collapse_equations K _ _).1.1 h2 with h' | ⟨h', -⟩
        · have hya : R.a < incidenceNorm false y.val := by
            by_contra hle
            exact x.property ⟨y, not_lt.1 hle, h'.symm⟩
          have hA : A.val ∈ nodeAnnulus R.a R.b := by
            refine ⟨?_, A.property⟩
            show R.a < ‖A.val.val‖
            rw [← hy]; exact hya
          refine ⟨⟨A.val, hA⟩, ?_, rfl⟩
          apply Subtype.ext
          show x.val = K.j _
          rw [h']
          congr 1
          apply Subtype.ext
          show y.val = incidenceInverse false A.val _
          have hinv : ∀ (B C : Node) (_ : B = C) (hB : B.val ≠ 0) (hC : C.val ≠ 0),
              incidenceInverse false B hB = incidenceInverse false C hC := by
            intro B C h _ _; subst h; rfl
          have hne : (incidenceProjection false y.val).val ≠ 0 := by
            intro h0
            have : incidenceNorm false y.val = 0 := by rw [incidenceNorm, h0, norm_zero]
            linarith [R.positive]
          exact (incidenceInverse_of_projection false y.val hne).symm.trans (hinv _ _ hy _ _)
        · exact absurd h' hx))
    (Glue.lift_surjective _ _ _ (by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨m, rfl⟩ := collapse_surjective K z
      by_cases hm : m ∈ K.closedImage R.a
      · obtain ⟨y, hy, rfl⟩ := hm
        have hyb : columnProjection y.val ∈ nodeBall R.b := lt_of_le_of_lt hy (R.a_r.trans R.r_b)
        refine Or.inr ⟨⟨columnProjection y.val, hyb⟩, ?_⟩
        show ((collapseNodeChart K).symm ⟨columnProjection y.val, _⟩).val = collapse K (K.j y)
        rw [collapseNodeChart_symm_projection]
      · exact Or.inl ⟨⟨m, hm⟩, rfl⟩))

/-- The contracted space as the node gluing. -/
def annularNodeEvaluated (K : Neighborhood E M) (R : Radii K.radius) : ReducedAnalytic.EvaluatedSpace :=
  ReducedAnalytic.transportEvaluated (collapseEvaluated K) (nodeReconstruction K R)

/-- The node gluing is isomorphic to the contracted space. -/
def nodeReconstructionIso (K : Neighborhood E M) (R : Radii K.radius) : ReducedAnalytic.EvaluatedIso (annularNodeEvaluated K R) (collapseEvaluated K) :=
  ReducedAnalytic.transportEvaluatedIso (collapseEvaluated K) (nodeReconstruction K R)

theorem nodeReconstruction_spec (K : Neighborhood E M) (R : Radii K.radius) :
    (∀ x, nodeReconstruction K R (annularNodeInl K R x) = collapse K x.val) ∧
    ∀ A, nodeReconstruction K R (annularNodeInr K R A) = ((collapseNodeChart K).symm ⟨A.val,nodeBall_b_le K R A.property⟩).val :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The contraction between the two gluings. -/
def annularCollapse (K : Neighborhood E M) (R : Radii K.radius) : AnnularFilling false K R → AnnularNode K R :=
  (nodeReconstruction K R).symm ∘ collapse K ∘ originalReconstruction K R

theorem annularCollapse_square (K : Neighborhood E M) (R : Radii K.radius) :
    nodeReconstruction K R ∘ annularCollapse K R = collapse K ∘ originalReconstruction K R ∧
    (∀ x, annularCollapse K R (annularInl false K R x) = annularNodeInl K R x) ∧
    ∀ y, annularCollapse K R (annularInr false K R y) =
      annularNodeInr K R ⟨columnProjection y.val,show ‖(columnProjection y.val).val‖ < R.b from y.property⟩ := by
  refine ⟨funext fun w => (nodeReconstruction K R).apply_symm_apply _, fun x => ?_, fun y => ?_⟩
  · exact (nodeReconstruction K R).symm_apply_eq.2 rfl
  · refine (nodeReconstruction K R).symm_apply_eq.2 ?_
    show collapse K (K.j _) = ((collapseNodeChart K).symm ⟨columnProjection y.val, _⟩).val
    rw [collapseNodeChart_symm_projection K ⟨y.val, openDisc_b_le K R y.property⟩]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

section OuterCollar

/-- The half-space parametrization around a boundary point of the complement of the open disc
bundle, by the radial collar of half-width `δ`. -/
def outerCollarParam (row : Bool) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r) (q0 : discBoundary row r) :
    letI := (incidenceAtlas row).charts
    HalfParam (F := Fin 3 → ℂ) (openDisc row r : Set (Incidence row))ᶜ := by
  classical
  letI := (incidenceAtlas row).charts
  have := incidence_realManifold row
  letI := (discBoundaryAtlas row r hr).charts
  have := (discBoundaryAtlas row r hr).smooth
  letI iI : ChartedSpace ℝ (Set.Ioo (-δ) δ) :=
    inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  letI iP : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-δ) δ) :=
    prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-δ) δ)
  let E := (radialCollar row r δ hr hδ hδr)
  let e := E.val
  let U := radialAnnulus row (r - δ) (r + δ)
  let ψ := chartAt (RModel 5) q0
  have hI0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  let A : Incidence row → RModel 6 := fun y =>
    if h : y ∈ U then splitEquiv ((e.symm ⟨y,h⟩).2.val, ψ (e.symm ⟨y,h⟩).1) else 0
  let τ : RModel 6 → Set.Ioo (-δ) δ := fun v =>
    if h : (splitEquiv.symm v).1 ∈ Set.Ioo (-δ) δ then ⟨(splitEquiv.symm v).1, h⟩ else ⟨0, hI0⟩
  let σ : RModel 6 → discBoundary row r × Set.Ioo (-δ) δ := fun v =>
    (ψ.symm (splitEquiv.symm v).2, τ v)
  let B : RModel 6 → Incidence row := fun v => (e (σ v)).val
  have hAz : ∀ z : U, A z.val = splitEquiv ((e.symm z).2.val, ψ (e.symm z).1) := fun z => by
    simp only [A, dif_pos z.property]; rfl
  let O : Set (RModel 6) := {v | (splitEquiv.symm v).1 ∈ Set.Ioo (-δ) δ ∧ (splitEquiv.symm v).2 ∈ ψ.target}
  have hτ : ∀ v ∈ O, (τ v).val = (splitEquiv.symm v).1 := fun v hv => by
    simp only [τ, dif_pos hv.1]
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage (continuous_fst.comp splitEquiv.symm.continuous)).inter
      (ψ.open_target.preimage (continuous_snd.comp splitEquiv.symm.continuous))
  refine
    { W := Subtype.val '' {z : U | (e.symm z).1 ∈ ψ.source}
      O := O
      A := A
      B := B
      hW := U.isOpen.isOpenMap_subtype_val _
        (ψ.open_source.preimage (continuous_fst.comp e.symm.continuous))
      hO := hO
      mapsA := ?_
      mapsB := ?_
      leftAB := ?_
      rightAB := ?_
      smA := ?_
      smB := ?_
      half := ?_ }
  · rintro _ ⟨z, hz, rfl⟩
    rw [hAz]
    refine ⟨?_, ?_⟩
    · show (splitEquiv.symm (splitEquiv _)).1 ∈ _
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact (e.symm z).2.property
    · show (splitEquiv.symm (splitEquiv _)).2 ∈ _
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact ψ.map_source hz
  · intro v hv
    refine ⟨e (σ v), ?_, rfl⟩
    show (e.symm (e (σ v))).1 ∈ ψ.source
    rw [Diffeomorph.symm_apply_apply]
    exact ψ.map_target hv.2
  · rintro _ ⟨z, hz, rfl⟩
    have hv : A z.val ∈ O := by
      rw [hAz]
      refine ⟨?_, ?_⟩
      · show (splitEquiv.symm (splitEquiv _)).1 ∈ _
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact (e.symm z).2.property
      · show (splitEquiv.symm (splitEquiv _)).2 ∈ _
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact ψ.map_source hz
    have hσ : σ (A z.val) = e.symm z := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show ψ.symm (splitEquiv.symm (A z.val)).2 = _
        rw [hAz, ContinuousLinearEquiv.symm_apply_apply]; exact ψ.left_inv hz
      · rw [hτ _ hv, hAz, ContinuousLinearEquiv.symm_apply_apply]
    show (e (σ (A z.val))).val = z.val
    rw [hσ, Diffeomorph.apply_symm_apply]
  · intro v hv
    have hU : B v ∈ U := (e (σ v)).property
    have he : (⟨B v, hU⟩ : U) = e (σ v) := rfl
    show A (B v) = v
    have h1 := hAz ⟨B v, hU⟩
    rw [h1, he, Diffeomorph.symm_apply_apply]
    show splitEquiv ((τ v).val, ψ (ψ.symm (splitEquiv.symm v).2)) = v
    rw [hτ v hv, ψ.right_inv hv.2]
    exact splitEquiv.apply_symm_apply v
  · have hfst : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, RModel 5) ∞
        (Prod.fst : discBoundary row r × Set.Ioo (-δ) δ → discBoundary row r) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_fst
    have hsnd : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : discBoundary row r × Set.Ioo (-δ) δ => p.2.val) := by
      have hI : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Set.Ioo (-δ) δ → ℝ) :=
        contMDiff_subtype_val (U := (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      have h2 : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : discBoundary row r × Set.Ioo (-δ) δ => p.2.val) := by
        rw [modelWithCornersSelf_prod]; exact hI.comp contMDiff_snd
      exact h2
    rintro _ ⟨z, hz, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (U := U)]
    have hψ : ContMDiffAt 𝓘(ℝ, RModel 5) 𝓘(ℝ, RModel 5) ∞ ψ (e.symm z).1 :=
      contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hz)
    have hG : ContMDiffAt 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, RModel 6) ∞
        (fun p : discBoundary row r × Set.Ioo (-δ) δ => splitEquiv (p.2.val, ψ p.1)) (e.symm z) :=
      splitEquiv.contDiff.contMDiff.contMDiffAt.comp _ ((hsnd _).prodMk_space (hψ.comp _ (hfst _)))
    have e1 : (fun x : U => A x.val) =
        (fun p : discBoundary row r × Set.Ioo (-δ) δ => splitEquiv (p.2.val, ψ p.1)) ∘ e.symm :=
      funext hAz
    rw [e1]
    exact hG.comp z (e.symm.contMDiff z)
  · intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    have hψs : ContMDiffAt 𝓘(ℝ, RModel 5) 𝓘(ℝ, RModel 5) ∞ ψ.symm (splitEquiv.symm v).2 :=
      contMDiffOn_chart_symm.contMDiffAt (ψ.open_target.mem_nhds hv.2)
    have h1 : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, RModel 5) ∞ (fun v => ψ.symm (splitEquiv.symm v).2) v :=
      hψs.comp v ((contDiff_snd.comp splitEquiv.symm.contDiff).contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, ℝ) ∞ τ v := by
      rw [real_contMDiffAt_into_open (U := (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))]
      refine ((contDiff_fst.comp splitEquiv.symm.contDiff).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hv] with w hw
      exact hτ w hw
    have hσ : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, RModel 5 × ℝ) ∞ σ v := by
      rw [modelWithCornersSelf_prod (E := RModel 5) (F := ℝ)]
      exact h1.prodMk h2
    exact (contMDiff_subtype_val _).comp v ((e.contMDiff _).comp v hσ)
  · rintro _ ⟨z, hz, rfl⟩
    have h := E.property.2.2.2.1 (e.symm z)
    rw [Diffeomorph.apply_symm_apply] at h
    show ¬ (z.val ∈ openDisc row r) ↔ 0 ≤ A z.val 0
    rw [h, hAz, splitEquiv_zero]
    exact not_lt

theorem outerCollarParam_W_sub (row : Bool) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r)
    (q0 : discBoundary row r) :
    letI := (incidenceAtlas row).charts
    (outerCollarParam row r δ hr hδ hδr q0).W ⊆ radialAnnulus row (r - δ) (r + δ) := by
  rintro _ ⟨z, -, rfl⟩; exact z.property

theorem outerCollarParam_mem (row : Bool) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r)
    (q0 : discBoundary row r) :
    letI := (incidenceAtlas row).charts
    q0.val ∈ (outerCollarParam row r δ hr hδ hδr q0).W := by
  let := (incidenceAtlas row).charts
  let := (discBoundaryAtlas row r hr).charts
  let iI : ChartedSpace ℝ (Set.Ioo (-δ) δ) :=
    inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  let iP : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-δ) δ) :=
    prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-δ) δ)
  have hx : incidenceNorm row q0.val = r := q0.property
  have hU : q0.val ∈ radialAnnulus row (r - δ) (r + δ) := by
    show r - δ < incidenceNorm row q0.val ∧ incidenceNorm row q0.val < r + δ
    rw [hx]; constructor <;> linarith
  let E := radialCollar row r δ hr hδ hδr
  refine ⟨⟨q0.val, hU⟩, ?_, rfl⟩
  have h1 := congrArg Prod.fst (E.property.2.1 ⟨q0.val, hU⟩)
  have h2 : (E.val.symm ⟨q0.val, hU⟩).1 = q0 := by
    apply Subtype.ext
    refine h1.trans ?_
    show scaleIncidence row (r / incidenceNorm row q0.val) q0.val = q0.val
    rw [hx, div_self hr.ne', scaleIncidence_one]
  show (E.val.symm ⟨q0.val, hU⟩).1 ∈ (chartAt (RModel 5) q0).source
  rw [h2]; exact mem_chart_source _ _

end OuterCollar

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

section HalfTransport

open ReducedAnalytic


theorem Neighborhood.discIso_symm_j (K : Neighborhood E M) (y : openDisc false K.radius) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    K.discIso.symm ⟨K.j y, y, rfl⟩ = y := K.discIso_symm y

theorem Neighborhood.discIso_symm_real (K : Neighborhood E M) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun m : K.image => (K.discIso.symm m).val) := by
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  have := K.atlas.manifold
  have := incidenceAtlas_manifold false
  have := K.finiteDimensional
  have h := contMDiff_infty_of_one (contMDiff_subtype_val.comp K.discIso.symm.contMDiff :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun m : K.image => (K.discIso.symm m).val))
  exact fun m => contMDiffAt_real_of_complex (n := ⊤) (h m)

theorem Neighborhood.j_real (K : Neighborhood E M) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) ∞ K.j := by
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  have := K.atlas.manifold
  have := incidenceAtlas_manifold false
  have := K.finiteDimensional
  have := (openDiscAtlas false K.radius).manifold
  have h := contMDiff_infty_of_one (K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j)
  exact fun m => contMDiffAt_real_of_complex (n := ⊤) (h m)

/-- The complex charts of the column resolution. -/
@[instance_reducible]
def columnCharts : ChartedSpace (Fin 3 → ℂ) (Incidence false) := (incidenceAtlas false).charts

attribute [local instance] columnCharts

/-- A half-space parametrization inside the disc bundle, transported to `M`. -/
def Neighborhood.halfTransport (K : Neighborhood E M) {T : Set (Incidence false)} {S : Set M}
    (P : HalfParam (F := Fin 3 → ℂ) T)
    (hW : P.W ⊆ openDisc false K.radius)
    (hST : ∀ y (hy : y ∈ openDisc false K.radius), y ∈ P.W → (K.j ⟨y, hy⟩ ∈ S ↔ y ∈ T)) :
    letI := K.atlas.charts
    HalfParam (F := E) S := by
  classical
  letI := K.atlas.charts
  letI := (incidenceAtlas false).charts
  let A : M → RModel 6 := fun m => if h : m ∈ K.image then P.A (K.discIso.symm ⟨m, h⟩).val else 0
  let y₀ : openDisc false K.radius := ⟨columnZero (Geometry.Toric.A2.projectiveSouth 0), columnZero_mem_openDisc K.positive _⟩
  let Q : RModel 6 → openDisc false K.radius := fun v => if h : P.B v ∈ openDisc false K.radius then ⟨P.B v, h⟩ else y₀
  have hAj : ∀ y : openDisc false K.radius, A (K.j y) = P.A y.val := fun y => by
    show (if h : K.j y ∈ K.image then P.A (K.discIso.symm ⟨K.j y, h⟩).val else 0) = _
    rw [dif_pos ⟨y, rfl⟩, K.discIso_symm_j]
  have hQ : ∀ v ∈ P.O, (Q v).val = P.B v := fun v hv => by
    show (if h : P.B v ∈ openDisc false K.radius then (⟨P.B v, h⟩ : openDisc false K.radius) else y₀).val = _
    split_ifs with h
    · rfl
    · exact absurd (hW (P.mapsB hv)) h
  refine
    { W := K.j '' {y : openDisc false K.radius | y.val ∈ P.W}
      O := P.O
      A := A
      B := fun v => K.j (Q v)
      hW := K.embedding.isOpenMap _ (P.hW.preimage continuous_subtype_val)
      hO := P.hO
      mapsA := ?_
      mapsB := ?_
      leftAB := ?_
      rightAB := ?_
      smA := ?_
      smB := ?_
      half := ?_ }
  · rintro _ ⟨y, hy, rfl⟩
    rw [hAj]; exact P.mapsA hy
  · intro v hv
    refine ⟨Q v, ?_, rfl⟩
    show (Q v).val ∈ P.W
    rw [hQ v hv]; exact P.mapsB hv
  · rintro _ ⟨y, hy, rfl⟩
    show K.j (Q (A (K.j y))) = K.j y
    congr 1
    apply Subtype.ext
    rw [hAj, hQ _ (P.mapsA hy), P.leftAB _ hy]
  · intro v hv
    show A (K.j (Q v)) = v
    rw [hAj, hQ v hv, P.rightAB _ hv]
  · rintro _ ⟨y, hy, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    have hP : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, RModel 6) ∞ P.A y.val :=
      P.smA.contMDiffAt (P.hW.mem_nhds hy)
    have hG : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, RModel 6) ∞ (fun m : K.image => P.A (K.discIso.symm m).val) ⟨K.j y, y, rfl⟩ := by
      have h1 := K.discIso_symm_real ⟨K.j y, y, rfl⟩
      have e1 : (K.discIso.symm ⟨K.j y, y, rfl⟩).val = y.val := congrArg Subtype.val (K.discIso_symm_j y)
      rw [← e1] at hP
      exact hP.comp (⟨K.j y, y, rfl⟩ : K.image) h1
    rw [← contMDiffAt_subtype_iff (U := K.image) (x := ⟨K.j y, y, rfl⟩)]
    refine hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => ?_)
    show A m.val = P.A (K.discIso.symm m).val
    simp only [A, dif_pos m.property]
  · intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    have hQs : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, Fin 3 → ℂ) ∞ Q v := by
      rw [real_contMDiffAt_into_open]
      refine (P.smB.contMDiffAt (P.hO.mem_nhds hv)).congr_of_eventuallyEq ?_
      filter_upwards [P.hO.mem_nhds hv] with w hw
      exact hQ w hw
    exact (K.j_real (Q v)).comp v hQs
  · rintro _ ⟨y, hy, rfl⟩
    rw [hAj]
    exact (hST y.val y.property hy).trans (P.half y.val hy)

end HalfTransport

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

section CompactExteriorCharts

/-- A real linear identification of the model of `M` with `ℝ⁶`. -/
def Neighborhood.realLinear (K : Neighborhood E M) : E ≃L[ℝ] RModel 6 :=
  haveI := K.finiteDimensional
  haveI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let L₀ : E ≃L[ℂ] (Fin 3 → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by rw [K.dimension]; simp)
  (L₀.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv.trans realSix

theorem Radii.r_pos {ε : ℝ} (R : Radii ε) : 0 < R.r := R.positive.trans R.a_r

theorem Radii.r_lt {ε : ℝ} (R : Radii ε) : R.r < ε := R.r_b.trans R.b_ε

/-- The half-space parametrization of the compact exterior off the closed disc bundle, by a chart
of `M`. -/
def exteriorInteriorParam (K : Neighborhood E M) (R : Radii K.radius) (y0 : M) :
    letI := K.atlas.charts
    HalfParam (F := E) (compactExterior K R) :=
  letI := K.atlas.charts
  haveI := K.atlas.manifold
  haveI := K.finiteDimensional
  have := isManifold_real_of_complex (E := E) (M := M)
  let c := chartAt E y0
  let L := K.realLinear
  let C : Set M := (K.closedImage R.r)ᶜ
  have hC : IsOpen C := (K.closedImage_isClosed R.r_pos R.r_lt).isOpen_compl
  { W := c.source ∩ C
    O := {v | 0 < v 0 ∧ L.symm (logFirst v) ∈ c.target ∧ c.symm (L.symm (logFirst v)) ∈ C}
    A := fun y => expFirst (L (c y))
    B := fun v => c.symm (L.symm (logFirst v))
    hW := c.open_source.inter hC
    hO := by
      have h1 : ContinuousOn (fun v => L.symm (logFirst v)) {v : RModel 6 | 0 < v 0} :=
        L.symm.continuous.comp_continuousOn contDiffOn_logFirst.continuousOn
      have h2 : IsOpen (c.target ∩ c.symm ⁻¹' C) :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target hC
      have := h1.isOpen_inter_preimage isOpen_firstPos h2
      convert this using 1
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    mapsA := fun y hy => by
      refine ⟨by rw [expFirst_zero]; exact Real.exp_pos _, ?_, ?_⟩
      · show L.symm (logFirst (expFirst (L (c y)))) ∈ c.target
        rw [logFirst_expFirst, ContinuousLinearEquiv.symm_apply_apply]; exact c.map_source hy.1
      · show c.symm (L.symm (logFirst (expFirst (L (c y))))) ∈ C
        rw [logFirst_expFirst, ContinuousLinearEquiv.symm_apply_apply, c.left_inv hy.1]; exact hy.2
    mapsB := fun v hv => ⟨c.map_target hv.2.1, hv.2.2⟩
    leftAB := fun y hy => by
      show c.symm (L.symm (logFirst (expFirst (L (c y))))) = y
      rw [logFirst_expFirst, ContinuousLinearEquiv.symm_apply_apply, c.left_inv hy.1]
    rightAB := fun v hv => by
      show expFirst (L (c (c.symm (L.symm (logFirst v))))) = v
      rw [c.right_inv hv.2.1, ContinuousLinearEquiv.apply_symm_apply, expFirst_logFirst hv.1]
    smA := by
      have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_chart
      exact ((contDiff_expFirst.comp L.contDiff).contMDiff.comp_contMDiffOn hc).mono inter_subset_left
    smB := by
      have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
      have hl : ContMDiffOn 𝓘(ℝ, RModel 6) 𝓘(ℝ, E) ∞ (fun v => L.symm (logFirst v)) {v | 0 < v 0} :=
        (L.symm.contDiff.comp_contDiffOn contDiffOn_logFirst).contMDiffOn
      exact hc.comp (hl.mono fun v hv => hv.1) (fun v hv => hv.2.1)
    half := fun y hy => by
      have h1 : y ∈ compactExterior K R := fun ⟨z, hz, hzy⟩ =>
        hy.2 ⟨z, le_of_lt (show incidenceNorm false z.val < R.r from hz), hzy⟩
      have h2 : 0 ≤ expFirst (L (c y)) 0 := by rw [expFirst_zero]; exact (Real.exp_pos _).le
      exact ⟨fun _ => h2, fun _ => h1⟩ }

/-- The width of the collar at the middle radius. -/
def collarWidth (K : Neighborhood E M) (R : Radii K.radius) : ℝ := min (R.r / 2) ((K.radius - R.r) / 2)

omit [T2Space M] in
theorem collarWidth_pos (K : Neighborhood E M) (R : Radii K.radius) : 0 < collarWidth K R :=
  lt_min (half_pos R.r_pos) (half_pos (sub_pos.2 R.r_lt))

omit [T2Space M] in
theorem collarWidth_lt (K : Neighborhood E M) (R : Radii K.radius) : collarWidth K R < R.r :=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self R.r_pos)

omit [T2Space M] in
theorem collarWidth_add (K : Neighborhood E M) (R : Radii K.radius) : R.r + collarWidth K R < K.radius := by
  have := min_le_right (R.r / 2) ((K.radius - R.r) / 2)
  have h := sub_pos.2 R.r_lt
  unfold collarWidth; linarith

omit [T2Space M] in
theorem compactExterior_boundary (K : Neighborhood E M) (R : Radii K.radius) (x : compactExterior K R)
    (h : x.val ∈ K.closedImage R.r) : incidenceNorm false (Classical.choose h).val = R.r :=
  le_antisymm (Classical.choose_spec h).1 (not_lt.1 fun hlt => x.property ⟨_, hlt, (Classical.choose_spec h).2⟩)

omit [T2Space M] in
theorem compactExterior_j_iff (K : Neighborhood E M) (R : Radii K.radius) (y : Incidence false)
    (hy : y ∈ openDisc false K.radius) :
    K.j ⟨y, hy⟩ ∈ compactExterior K R ↔ y ∈ (openDisc false R.r : Set (Incidence false))ᶜ := by
  constructor
  · intro h hlt; exact h ⟨⟨y, hy⟩, hlt, rfl⟩
  · rintro h ⟨z, hz, he⟩
    have : z = ⟨y, hy⟩ := K.embedding.injective he
    rw [this] at hz
    exact h hz

/-- The half-space parametrization of the compact exterior at a point. -/
def compactExteriorParamAt (K : Neighborhood E M) (R : Radii K.radius) (x : compactExterior K R) :
    letI := K.atlas.charts
    HalfParam (F := E) (compactExterior K R) := by
  classical
  letI := K.atlas.charts
  letI := (incidenceAtlas false).charts
  exact if h : x.val ∈ K.closedImage R.r then
    K.halfTransport (outerCollarParam false R.r (collarWidth K R) R.r_pos (collarWidth_pos K R) (collarWidth_lt K R)
        ⟨(Classical.choose h).val, compactExterior_boundary K R x h⟩)
      (fun y hy => lt_trans (outerCollarParam_W_sub false _ _ _ _ _ _ hy).2 (collarWidth_add K R))
      (fun y hy _ => compactExterior_j_iff K R y hy)
  else exteriorInteriorParam K R x.val

theorem compactExteriorParamAt_mem (K : Neighborhood E M) (R : Radii K.radius) (x : compactExterior K R) :
    letI := K.atlas.charts
    x.val ∈ (compactExteriorParamAt K R x).W := by
  classical
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  by_cases h : x.val ∈ K.closedImage R.r
  · simp only [compactExteriorParamAt, dif_pos h]
    refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).2⟩
    exact outerCollarParam_mem false R.r (collarWidth K R) R.r_pos (collarWidth_pos K R) (collarWidth_lt K R) _
  · simp only [compactExteriorParamAt, dif_neg h]
    exact ⟨mem_chart_source E x.val, h⟩

/-- The charts of the compact exterior, a manifold with boundary. -/
@[instance_reducible]
def compactExteriorCharts (K : Neighborhood E M) (R : Radii K.radius) : ChartedSpace (EuclideanHalfSpace 6) (compactExterior K R) :=
  letI := K.atlas.charts
  halfCharts (compactExteriorParamAt K R) (compactExteriorParamAt_mem K R)

end CompactExteriorCharts

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem compactExterior_closure_iff (K : Neighborhood E M) (R : Radii K.radius) {x : M}
    (hx : x ∈ compactExterior K R) :
    x ∈ closure (compactExterior K R)ᶜ ↔ ∃ y : openDisc false K.radius, incidenceNorm false y.val = R.r ∧ K.j y = x := by
  have hc : (compactExterior K R)ᶜ = K.openImage R.r := compl_compl _
  rw [hc]
  constructor
  · intro h
    have hsub : K.openImage R.r ⊆ K.closedImage R.r := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨z, le_of_lt (show incidenceNorm false z.val < R.r from hz), rfl⟩
    obtain ⟨y, hy, rfl⟩ := closure_minimal hsub (K.closedImage_isClosed R.r_pos R.r_lt) h
    exact ⟨y, le_antisymm hy (not_lt.1 fun hlt => hx ⟨y, hlt, rfl⟩), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine map_mem_closure K.embedding.continuous ?_ (fun z hz => ⟨z, hz, rfl⟩)
    rw [closure_subtype]
    have hcont : Continuous fun t : ℝ => scaleIncidence false (1 - t) y.val :=
      continuous_scaleIncidence_comp false (continuous_const.sub continuous_id) continuous_const
    have hlim : Filter.Tendsto (fun t : ℝ => scaleIncidence false (1 - t) y.val) (𝓝[>] 0) (𝓝 y.val) := by
      have := hcont.tendsto 0
      simp only [sub_zero, scaleIncidence_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    have hr := R.r_pos
    have hrε := R.r_lt
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hn : incidenceNorm false (scaleIncidence false (1 - t) y.val) = (1 - t) * R.r := by
      rw [incidenceNorm_scale, hy, abs_of_pos (by linarith [ht.2])]
    have hlt : (1 - t) * R.r < R.r := by nlinarith [ht.1]
    refine ⟨⟨scaleIncidence false (1 - t) y.val,
      show incidenceNorm false (scaleIncidence false (1 - t) y.val) < K.radius by rw [hn]; linarith⟩, ?_, rfl⟩
    show incidenceNorm false (scaleIncidence false (1 - t) y.val) < R.r
    rw [hn]; exact hlt

theorem compactExterior_manifold (K : Neighborhood E M) (R : Radii K.radius) :
    letI := K.atlas.charts
    letI := compactExteriorCharts K R
    IsManifold (𝓡∂ 6) ∞ (compactExterior K R) ∧
    ContMDiff (𝓡∂ 6) 𝓘(ℝ,E) ∞ (Subtype.val : compactExterior K R → M) ∧
    (∀ x : compactExterior K R, Injective (mfderiv (𝓡∂ 6) 𝓘(ℝ,E) Subtype.val x)) ∧
    ∀ x : compactExterior K R, (chartAt (EuclideanHalfSpace 6) x x).val 0 = 0 ↔
      ∃ y : openDisc false K.radius, incidenceNorm false y.val = R.r ∧ K.j y = x.val := by
  let := K.atlas.charts
  have := K.atlas.manifold
  have := K.finiteDimensional
  have := isManifold_real_of_complex (E := E) (M := M)
  let := compactExteriorCharts K R
  refine ⟨halfCharts_isManifold _ _, halfCharts_val_smooth _ _, halfCharts_val_injective _ _, fun x => ?_⟩
  have e1 : (chartAt (EuclideanHalfSpace 6) x x).val = (compactExteriorParamAt K R x).A x.val :=
    halfParam_chart_apply _ x (compactExteriorParamAt_mem K R x)
  rw [e1, halfParam_boundary_iff _ (compactExteriorParamAt_mem K R x), compactExterior_closure_iff K R x.property]
  exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

section IntoOpens

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y]

/-- A map into an open subset is smooth exactly when its composite with the inclusion is. -/
theorem contMDiffAt_into_opens {U : TopologicalSpace.Opens Y} {f : X → U} {x : X} :
    ContMDiffAt I 𝓘(ℝ, F) ∞ f x ↔ ContMDiffAt I 𝓘(ℝ, F) ∞ (fun z => (f z : Y)) x := by
  rw [contMDiffAt_iff, contMDiffAt_iff, Topology.IsInducing.subtypeVal.continuousAt_iff]
  rfl

end IntoOpens

section HalfChartMaps

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y]
  {S : Set Y}

/-- A map into a subset with half-space charts is smooth when its composite with the inclusion is. -/
theorem halfCharts_contMDiffAt_of_val (paramAt : S → HalfParam (F := F) S) (hmem : ∀ x, x.val ∈ (paramAt x).W)
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (f : X → S) (x : X) (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun z => (f z).val) x) :
    letI := halfCharts paramAt hmem
    ContMDiffAt I (𝓡∂ 6) ∞ f x := by
  let := halfCharts paramAt hmem
  set P := paramAt (f x)
  have hcont : ContinuousAt f x := (Topology.IsInducing.subtypeVal.continuousAt_iff).2 hf.continuousAt
  rw [contMDiffAt_iff_target]
  refine ⟨hcont, ?_⟩
  have hsrc : {z : S | z.val ∈ P.W} ∈ 𝓝 (f x) := (P.hW.preimage continuous_subtype_val).mem_nhds (hmem (f x))
  have hA : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, RModel 6) ∞ P.A (f x).val := P.smA.contMDiffAt (P.hW.mem_nhds (hmem (f x)))
  refine (hA.comp x hf).congr_of_eventuallyEq ?_
  filter_upwards [hcont hsrc] with z hz
  exact halfParam_chart_apply P (f x) hz

end HalfChartMaps

section HalfLine

theorem halfLine_symm_val {v : RModel 1} (hv : 0 ≤ v 0) : ((𝓡∂ 1).symm v).val = v := by
  have : v ∈ range (𝓡∂ 1) := by rw [range_modelWithCornersEuclideanHalfSpace]; exact hv
  exact (𝓡∂ 1).right_inv this

/-- The chart of the half-open interval `[0, δ)`. -/
def icoChart (δ : ℝ) (hδ : 0 < δ) : OpenPartialHomeomorph (Set.Ico (0:ℝ) δ) (EuclideanHalfSpace 1) where
  source := univ
  target := {z | z.val 0 < δ}
  toFun z := ⟨WithLp.toLp 2 fun _ => z.val, by simpa using z.property.1⟩
  invFun z := if h : z.val 0 < δ then ⟨z.val 0, z.property, h⟩ else ⟨0, le_refl 0, hδ⟩
  map_source' z _ := by simpa using z.property.2
  map_target' _ _ := trivial
  left_inv' z _ := by
    have h : (WithLp.toLp 2 fun _ : Fin 1 => z.val) 0 < δ := by simpa using z.property.2
    simp only [dif_pos h]
  right_inv' z hz := by
    have h : z.val 0 < δ := hz
    simp only [dif_pos h]
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
  open_source := isOpen_univ
  open_target := by
    have : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < δ} :=
      isOpen_lt (@PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0) continuous_const
    exact this.preimage continuous_subtype_val
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_subtype_val)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : {z : EuclideanHalfSpace 1 | z.val 0 < δ} =>
      (⟨z.val.val 0, z.val.property, z.property⟩ : Set.Ico (0:ℝ) δ)) ?_
      fun z => by
        show _ = (if h : (z.val : EuclideanHalfSpace 1).val 0 < δ then (⟨(z.val : EuclideanHalfSpace 1).val 0,
          (z.val : EuclideanHalfSpace 1).property, h⟩ : Set.Ico (0:ℝ) δ) else ⟨0, le_refl 0, hδ⟩)
        rw [dif_pos (show (z.val : EuclideanHalfSpace 1).val 0 < δ from z.property)]
    exact Continuous.subtype_mk ((@PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0).comp
      (continuous_subtype_val.comp continuous_subtype_val)) _

/-- The half-open interval `[0, δ)` with its one chart. -/
@[instance_reducible]
def icoCharts (δ : ℝ) (hδ : 0 < δ) : ChartedSpace (EuclideanHalfSpace 1) (Set.Ico (0:ℝ) δ) where
  atlas := {icoChart δ hδ}
  chartAt _ := icoChart δ hδ
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

theorem ico_val_smooth (δ : ℝ) (hδ : 0 < δ) :
    letI := icoCharts δ hδ
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Set.Ico (0:ℝ) δ → ℝ) := by
  let := icoCharts δ hδ
  intro x
  rw [contMDiffAt_iff_source]
  have hlin : ContDiff ℝ ∞ (fun v : RModel 1 => v 0) := contDiff_piLp_apply 2 (i := (0 : Fin 1))
  refine (hlin.contDiffWithinAt.contMDiffWithinAt).congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  have hx : (extChartAt (𝓡∂ 1) x x) 0 < δ := by
    show (WithLp.toLp 2 fun _ : Fin 1 => x.val) 0 < δ
    simpa using x.property.2
  have hO : IsOpen {v : RModel 1 | v 0 < δ} := isOpen_lt (@PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0) continuous_const
  filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hx), self_mem_nhdsWithin] with v hv hvr
  have hv0 : 0 ≤ v 0 := by
    have : v ∈ range (𝓡∂ 1) := hvr
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  show ((icoChart δ hδ).symm ((𝓡∂ 1).symm v)).val = v 0
  have h1 : ((𝓡∂ 1).symm v).val 0 < δ := by rw [halfLine_symm_val hv0]; exact hv
  show (if h : ((𝓡∂ 1).symm v).val 0 < δ then (⟨((𝓡∂ 1).symm v).val 0, ((𝓡∂ 1).symm v).property, h⟩ : Set.Ico (0:ℝ) δ)
    else ⟨0, le_refl 0, hδ⟩).val = v 0
  rw [dif_pos h1]
  show ((𝓡∂ 1).symm v).val 0 = v 0
  rw [halfLine_symm_val hv0]

end HalfLine

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
theorem collar_scale_norm (K : Neighborhood E M) (R : Radii K.radius) (δ : ℝ)
    (p : discBoundary false R.r × Set.Ico (0:ℝ) δ) :
    incidenceNorm false (scaleIncidence false (1 + p.2.val / R.r) p.1.val) = R.r + p.2.val := by
  have hr := R.r_pos
  have ht := p.2.property.1
  rw [incidenceNorm_scale, show incidenceNorm false p.1.val = R.r from p.1.property,
    abs_of_pos (by positivity)]
  field_simp

omit [T2Space M] in
theorem collar_lt (K : Neighborhood E M) (R : Radii K.radius) (δ : ℝ)
    (hδR : δ < min (R.r-R.a) (R.b-R.r)) (t : Set.Ico (0:ℝ) δ) : R.r + t.val < R.b := by
  have := min_le_right (R.r - R.a) (R.b - R.r)
  linarith [t.property.2]

/-- The collar of the compact exterior along its boundary sphere bundle. -/
def exteriorCollar (K : Neighborhood E M) (R : Radii K.radius) (δ : ℝ) (_hδ : 0 < δ)
    (hδR : δ < min (R.r-R.a) (R.b-R.r)) : discBoundary false R.r × Set.Ico (0:ℝ) δ → compactExterior K R :=
  fun p => ⟨K.j ⟨scaleIncidence false (1+p.2.val/R.r) p.1.val,
      show incidenceNorm false _ < K.radius by
        rw [collar_scale_norm]; exact (collar_lt K R δ hδR p.2).trans R.b_ε⟩,
    (compactExterior_j_iff K R _ _).2 (show ¬ (incidenceNorm false _ < R.r) by
      rw [collar_scale_norm]; linarith [p.2.property.1])⟩

/-- The charts of the collar parameter space. -/
@[instance_reducible]
def exteriorCollarCharts (K : Neighborhood E M) (R : Radii K.radius) (δ : ℝ) (hδ : 0 < δ) :
    ChartedSpace (ModelProd (RModel 5) (EuclideanHalfSpace 1)) (discBoundary false R.r × Set.Ico (0:ℝ) δ) :=
  letI := (discBoundaryAtlas false R.r R.r_pos).charts
  letI := icoCharts δ hδ
  prodChartedSpace (RModel 5) (discBoundary false R.r) (EuclideanHalfSpace 1) (Set.Ico (0:ℝ) δ)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem exteriorCollar_spec (K : Neighborhood E M) (R : Radii K.radius) (δ : ℝ) (hδ : 0 < δ)
    (hδR : δ < min (R.r-R.a) (R.b-R.r)) :
    letI := exteriorCollarCharts K R δ hδ
    letI := compactExteriorCharts K R
    IsOpenEmbedding (exteriorCollar K R δ hδ hδR) ∧
    ContMDiff (𝓘(ℝ,RModel 5).prod (𝓡∂ 1)) (𝓡∂ 6) ∞ (exteriorCollar K R δ hδ hδR) ∧
    (∀ x, (exteriorCollar K R δ hδ hδR (x,⟨0,le_refl 0,hδ⟩)).val =
      K.j ⟨x.val,show incidenceNorm false x.val < K.radius by rw [show incidenceNorm false x.val = R.r from x.property]; exact R.r_lt⟩) ∧
    ∀ p, ((chartAt (EuclideanHalfSpace 6) (exteriorCollar K R δ hδ hδR p)) (exteriorCollar K R δ hδ hδR p)).val 0 = 0 ↔
      p.2.val = 0 := by
  have hr := R.r_pos
  have hδr : δ < R.r := by
    have := min_le_left (R.r - R.a) (R.b - R.r); linarith [R.positive]
  let := (incidenceAtlas false).charts
  let := (discBoundaryAtlas false R.r hr).charts
  let iI : ChartedSpace ℝ (Set.Ioo (-δ) δ) :=
    inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  let iP : ChartedSpace (RModel 5 × ℝ) (discBoundary false R.r × Set.Ioo (-δ) δ) :=
    prodChartedSpace (RModel 5) (discBoundary false R.r) ℝ (Set.Ioo (-δ) δ)
  let Ecol := radialCollar false R.r δ hr hδ hδr
  let e := Ecol.val
  have hIco : Set.Ico (0:ℝ) δ ⊆ Set.Ioo (-δ) δ := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  let incl : Set.Ico (0:ℝ) δ → Set.Ioo (-δ) δ := Set.inclusion hIco
  let ι : discBoundary false R.r × Set.Ico (0:ℝ) δ → openDisc false K.radius := fun p =>
    ⟨(e (p.1, incl p.2)).val, show incidenceNorm false _ < K.radius by
      rw [Ecol.property.1, collar_scale_norm]; exact (collar_lt K R δ hδR p.2).trans R.b_ε⟩
  have hιv : ∀ p, (exteriorCollar K R δ hδ hδR p).val = K.j (ι p) := fun _ => rfl
  have hgemb : Topology.IsEmbedding (fun p : discBoundary false R.r × Set.Ico (0:ℝ) δ => (e (p.1, incl p.2)).val) :=
    Topology.IsEmbedding.subtypeVal.comp (e.toHomeomorph.isEmbedding.comp
      (Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion hIco)))
  have hιemb : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal.of_comp_iff.1 hgemb
  have hemb : Topology.IsEmbedding (exteriorCollar K R δ hδ hδR) := by
    refine Topology.IsEmbedding.subtypeVal.of_comp_iff.1 ?_
    have : (Subtype.val ∘ exteriorCollar K R δ hδ hδR) = K.j ∘ ι := funext hιv
    rw [this]
    exact K.embedding.isEmbedding.comp hιemb
  refine ⟨⟨hemb, ?_⟩, ?_, ?_, ?_⟩
  · -- the range is the part of the compact exterior of radius `< r + δ`
    have hrange : range (exteriorCollar K R δ hδ hδR) =
        {x : compactExterior K R | x.val ∈ K.openImage (R.r + δ)} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨ι p, ?_, (hιv p).symm⟩
        show incidenceNorm false (ι p).val < R.r + δ
        show incidenceNorm false (e (p.1, incl p.2)).val < R.r + δ
        rw [Ecol.property.1, collar_scale_norm]; linarith [p.2.property.2]
      · rintro ⟨y, hy, hyx⟩
        have hyr : R.r ≤ incidenceNorm false y.val := not_lt.1 fun hlt => x.property ⟨y, hlt, hyx⟩
        have hyU : y.val ∈ radialAnnulus false (R.r - δ) (R.r + δ) :=
          ⟨by linarith, show incidenceNorm false y.val < R.r + δ from hy⟩
        let q := e.symm ⟨y.val, hyU⟩
        have hq := Ecol.property.2.1 ⟨y.val, hyU⟩
        have hq2 : q.2.val = incidenceNorm false y.val - R.r := congrArg Prod.snd hq
        have hq2' : q.2.val ∈ Set.Ico (0:ℝ) δ := ⟨by rw [hq2]; linarith, q.2.property.2⟩
        refine ⟨(q.1, ⟨q.2.val, hq2'⟩), Subtype.ext ?_⟩
        rw [hιv]
        refine Eq.trans ?_ hyx
        congr 1
        apply Subtype.ext
        show (e (q.1, incl ⟨q.2.val, hq2'⟩)).val = y.val
        have : (q.1, incl ⟨q.2.val, hq2'⟩) = q := Prod.ext rfl (Subtype.ext rfl)
        rw [this, Diffeomorph.apply_symm_apply]
    rw [hrange]
    exact (K.openImage_isOpen _).preimage continuous_subtype_val
  · let := K.atlas.charts
    let := exteriorCollarCharts K R δ hδ
    let := icoCharts δ hδ
    intro p
    refine halfCharts_contMDiffAt_of_val (compactExteriorParamAt K R) (compactExteriorParamAt_mem K R) _ p ?_
    have hincl : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ incl := fun t => by
      rw [contMDiffAt_into_opens (U := (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))]
      exact ico_val_smooth δ hδ t
    have hprod : ContMDiff (𝓘(ℝ, RModel 5).prod (𝓡∂ 1)) 𝓘(ℝ, RModel 5 × ℝ) ∞
        (fun p : discBoundary false R.r × Set.Ico (0:ℝ) δ => (p.1, incl p.2)) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_id.prodMap hincl
    have hι : ContMDiffAt (𝓘(ℝ, RModel 5).prod (𝓡∂ 1)) 𝓘(ℝ, Fin 3 → ℂ) ∞ ι p := by
      rw [contMDiffAt_into_opens (U := openDisc false K.radius)]
      exact (contMDiff_subtype_val.comp (e.contMDiff.comp hprod)) p
    have := (K.j_real (ι p)).comp p hι
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    exact hιv q
  · intro x
    show K.j _ = K.j _
    congr 1
    apply Subtype.ext
    show scaleIncidence false (1 + 0 / R.r) x.val = x.val
    rw [zero_div, add_zero, scaleIncidence_one]
  · intro p
    let := K.atlas.charts
    let := compactExteriorCharts K R
    rw [(compactExterior_manifold K R).2.2.2]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h1 : y = ι p := K.embedding.injective (hyx.trans (hιv p))
      have h2 : incidenceNorm false (ι p).val = R.r + p.2.val := by
        show incidenceNorm false (e (p.1, incl p.2)).val = _
        rw [Ecol.property.1, collar_scale_norm]
      rw [h1, h2] at hy
      linarith
    · intro h0
      refine ⟨ι p, ?_, (hιv p).symm⟩
      show incidenceNorm false (e (p.1, incl p.2)).val = R.r
      rw [Ecol.property.1, collar_scale_norm, h0, add_zero]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section IsoHolomorphic

variable {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {N₁ N₂ : Type} [TopologicalSpace N₁] [TopologicalSpace N₂]

omit [FiniteDimensional ℂ F₁] in
/-- The map of points of an isomorphism between open subsets of complex manifolds is holomorphic:
it pulls back the coordinate functions of the charts. -/
theorem evaluatedIso_base_hol (a₁ : Atlas F₁ N₁) (a₂ : Atlas F₂ N₂) (U₁ : Opens N₁) (U₂ : Opens N₂)
    (e : EvaluatedIso ((manifoldEvaluated a₁).restrict U₁) ((manifoldEvaluated a₂).restrict U₂)) :
    letI := a₁.charts
    letI := a₂.charts
    ContMDiff 𝓘(ℂ, F₁) 𝓘(ℂ, F₂) 1
      (fun x : U₁ => (⟨(e.iso.hom.base x).val, (e.iso.hom.base x).property⟩ : U₂)) := by
  let := a₁.charts
  let := a₂.charts
  have := a₁.manifold
  have := a₂.manifold
  let mA := restrictModel (manifoldModel a₁) U₁
  let mB := restrictModel (manifoldModel a₂) U₂
  let g : U₁ → U₂ := fun x' => ⟨(e.iso.hom.base x').val, (e.iso.hom.base x').property⟩
  refine (ComplexManifold.holomorphic_into_open_iff U₂ g).2 fun x => ?_
  let f : U₁ → N₂ := fun x' => (e.iso.hom.base x').val
  let c := chartAt F₂ (f x)
  let V : Opens ((manifoldEvaluated a₂).restrict U₂).Space :=
    ⟨{z | z.val ∈ c.source}, c.open_source.preimage continuous_subtype_val⟩
  let XV : Opens N₂ := restrictImage (A := manifoldEvaluated a₂) U₂ V
  have hXV : ∀ w ∈ XV, w ∈ c.source := by rintro _ ⟨z, hz, rfl⟩; exact hz
  have hcomp : ∀ ℓ : F₂ →L[ℂ] ℂ, ContMDiffAt 𝓘(ℂ, F₁) 𝓘(ℂ, ℂ) 1 (fun x' => ℓ (c (f x'))) x := by
    intro ℓ
    have h1 : ContMDiff 𝓘(ℂ, F₂) 𝓘(ℂ, ℂ) 1 (fun w : XV => ℓ (c w.val)) :=
      ℓ.contDiff.contMDiff.comp ((contMDiffOn_chart (I := 𝓘(ℂ, F₂)) (n := 1) (x := f x)).comp_contMDiff
        contMDiff_subtype_val fun w => hXV w.val w.property)
    let s : ContMDiffMap 𝓘(ℂ, F₂) 𝓘(ℂ, ℂ) XV ℂ ∞ := ⟨_, contMDiff_infty_of_one h1⟩
    let t := e.iso.hom.c.app (op V) s
    have hval := e.model_hom mA mB V s
    let P := (Opens.map e.iso.hom.base).obj V
    have hxP : x ∈ P := show (e.iso.hom.base x).val ∈ c.source from mem_chart_source F₂ (f x)
    let XP : Opens N₁ := restrictImage (A := manifoldEvaluated a₁) U₁ P
    let t' : ContMDiffMap 𝓘(ℂ, F₁) 𝓘(ℂ, ℂ) XP ℂ ∞ := t
    let P' : Opens U₁ := ⟨{x' : U₁ | x' ∈ P}, P.isOpen⟩
    let ι : P' → XP := fun x' => ⟨x'.val.val, x'.val, x'.property, rfl⟩
    have hι : ContMDiff 𝓘(ℂ, F₁) 𝓘(ℂ, F₁) 1 ι := by
      refine (ComplexManifold.holomorphic_into_open_iff XP ι).2 ?_
      have e1 : Subtype.val ∘ ι = Subtype.val ∘ (Subtype.val : P' → U₁) := rfl
      rw [e1]
      exact contMDiff_subtype_val.comp contMDiff_subtype_val
    have h2 : ContMDiffAt 𝓘(ℂ, F₁) 𝓘(ℂ, ℂ) 1 (fun x' : P' => t' (ι x')) ⟨x, hxP⟩ :=
      ((t'.contMDiff.of_le (by exact_mod_cast le_top)).comp hι) _
    have h3 : ∀ x' : P', t' (ι x') = ℓ (c (f x'.val)) := fun x' => congrFun hval ⟨x'.val, x'.property⟩
    have h4 : ContMDiffAt 𝓘(ℂ, F₁) 𝓘(ℂ, ℂ) 1 (fun x' : P' => (fun y : U₁ => ℓ (c (f y))) x'.val) ⟨x, hxP⟩ := by
      have : (fun x' : P' => t' (ι x')) = (fun x' : P' => (fun y : U₁ => ℓ (c (f y))) x'.val) := funext h3
      rw [← this]; exact h2
    exact (contMDiffAt_subtype_iff (U := P') (f := fun y : U₁ => ℓ (c (f y))) (x := ⟨x, hxP⟩)).1 h4
  have hcont : ContinuousAt f x :=
    ((continuous_subtype_val (p := fun z : N₂ => z ∈ U₂)).comp e.homeo.continuous).continuousAt
  rw [contMDiffAt_iff_target]
  refine ⟨hcont, ?_⟩
  let L : F₂ ≃L[ℂ] (Fin (Module.finrank ℂ F₂) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hpi : ContMDiffAt 𝓘(ℂ, F₁) 𝓘(ℂ, Fin (Module.finrank ℂ F₂) → ℂ) 1 (fun x' => L (c (f x'))) x := by
    rw [contMDiffAt_pi_space]
    intro i
    exact hcomp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap)
  have := L.symm.contDiff.contMDiff.contMDiffAt.comp x hpi
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => ?_)
  show (extChartAt 𝓘(ℂ, F₂) (f x)) (f x') = L.symm (L (c (f x')))
  rw [L.symm_apply_apply]
  rfl

end IsoHolomorphic

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem columnProjection_matrix_proper' :
    IsProperMap (fun x : ColumnIncidence => (columnProjection x).val) := by
  have h2 : Topology.IsClosedEmbedding (Subtype.val : Node → Mat) :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).isClosedEmbedding_subtypeVal
  exact h2.isProperMap.comp columnProjection_proper

/-- The row disc bundle off its zero section. -/
def puncturedRowDisc (K : Neighborhood E M) : TopologicalSpace.Opens RowIncidence :=
  ⟨{y | 0 < incidenceNorm true y ∧ incidenceNorm true y < K.radius},
    (isOpen_lt continuous_const (continuous_incidenceNorm true)).inter
      (isOpen_lt (continuous_incidenceNorm true) continuous_const)⟩

omit [T2Space M] in
theorem puncturedRow_ne (K : Neighborhood E M) (y : puncturedRowDisc K) : (rowProjection y.val).val ≠ 0 := by
  intro h0
  have h1 : incidenceNorm true y.val = 0 := by
    show ‖(rowProjection y.val).val‖ = 0
    rw [h0, norm_zero]
  linarith [y.property.1]

omit [T2Space M] in
theorem puncturedRow_mem (K : Neighborhood E M) (y : puncturedRowDisc K) :
    incidenceInverse false (rowProjection y.val) (puncturedRow_ne K y) ∈ openDisc false K.radius := by
  show incidenceNorm false _ < K.radius
  rw [incidenceNorm_inverse]; exact y.property.2

theorem puncturedRow_exterior (K : Neighborhood E M) (y : puncturedRowDisc K) :
    K.j ⟨incidenceInverse false (rowProjection y.val) (puncturedRow_ne K y), puncturedRow_mem K y⟩ ∈ exterior K := by
  refine (K.j_mem_curve_iff _).not.2 ?_
  show (incidenceProjection false (incidenceInverse false (rowProjection y.val) _)).val ≠ 0
  rw [incidenceInverse_projection]; exact puncturedRow_ne K y

/-- The punctured row disc bundle attached to the exterior through the flop. -/
def oppositeAttach (K : Neighborhood E M) : puncturedRowDisc K → exterior K :=
  fun y => ⟨K.j ⟨incidenceInverse false (rowProjection y.val) (puncturedRow_ne K y),puncturedRow_mem K y⟩,
    puncturedRow_exterior K y⟩

/-- The punctured row disc bundle inside the row disc bundle. -/
def oppositeInclude (K : Neighborhood E M) : puncturedRowDisc K → openDisc true K.radius := fun y => ⟨y.val,y.property.2⟩

theorem continuous_oppositeAttach (K : Neighborhood E M) : Continuous (oppositeAttach K) := by
  apply Continuous.subtype_mk
  refine K.embedding.continuous.comp (Continuous.subtype_mk ?_ _)
  exact continuous_incidenceInverse_comp false
    ((continuous_incidenceProjection true).comp continuous_subtype_val) _

theorem oppositeGraph_closed (K : Neighborhood E M) :
    IsClosed {p : exterior K × openDisc true K.radius | ∃ y : puncturedRowDisc K, oppositeAttach K y = p.1 ∧ oppositeInclude K y = p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, z⟩ hxz
  by_cases hz : 0 < incidenceNorm true z.val
  · let z' : puncturedRowDisc K := ⟨z.val, hz, z.property⟩
    have hne : x ≠ oppositeAttach K z' := fun h => hxz ⟨z', h.symm, rfl⟩
    obtain ⟨U, V, hU, hV, hxU, hzV, hUV⟩ := t2_separation hne
    let W : Set (openDisc true K.radius) :=
      {w | 0 < incidenceNorm true w.val ∧ ∀ hw : 0 < incidenceNorm true w.val, oppositeAttach K ⟨w.val, hw, w.property⟩ ∈ V}
    have hW : IsOpen W := by
      have h1 : IsOpen {w : openDisc true K.radius | 0 < incidenceNorm true w.val} :=
        isOpen_lt continuous_const ((continuous_incidenceNorm true).comp continuous_subtype_val)
      let φ : {w : openDisc true K.radius | 0 < incidenceNorm true w.val} → exterior K :=
        fun w => oppositeAttach K ⟨w.val.val, w.property, w.val.property⟩
      have hφ : Continuous φ := (continuous_oppositeAttach K).comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      have h2 : IsOpen (Subtype.val '' (φ ⁻¹' V)) := h1.isOpenMap_subtype_val _ (hV.preimage hφ)
      convert h2 using 1
      ext w
      constructor
      · rintro ⟨hw, hwV⟩; exact ⟨⟨w, hw⟩, hwV hw, rfl⟩
      · rintro ⟨w', hw', rfl⟩; exact ⟨w'.property, fun _ => hw'⟩
    refine Filter.mem_of_superset (prod_mem_nhds (hU.mem_nhds hxU) (hW.mem_nhds ⟨hz, fun _ => hzV⟩)) ?_
    rintro ⟨x', z''⟩ ⟨hx', hw, hwV⟩ ⟨y, hy1, hy2⟩
    have hyz : y.val = z''.val := congrArg Subtype.val hy2
    have h3 : oppositeAttach K y ∈ V := by
      have : y = ⟨z''.val, hw, z''.property⟩ := Subtype.ext hyz
      rw [this]; exact hwV hw
    rw [hy1] at h3
    exact Set.disjoint_left.1 hUV hx' h3
  · have hz0 : incidenceNorm true z.val = 0 :=
      le_antisymm (not_lt.1 hz) (norm_nonneg _)
    obtain ⟨U, V, hU, hV, hCU, hxV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact K.curve_compact
      isCompact_singleton (Set.disjoint_singleton_right.2 x.property)
    let S := discPart K ⟨U, hU⟩
    have hzS : (fun c : ColumnIncidence => (columnProjection c).val) ⁻¹' {0} ⊆ (S : Set ColumnIncidence) := by
      intro c hc
      have h0 : c.val.1.val = 0 := hc
      have hc' : c = columnZero c.val.2 := Subtype.ext (Prod.ext (Subtype.ext h0) rfl)
      refine ⟨hc' ▸ columnZero_mem_openDisc K.positive c.val.2, hCU ?_⟩
      refine ⟨c.val.2, ?_⟩
      show K.j _ = K.j _
      congr 1
      exact Subtype.ext hc'.symm
    obtain ⟨ρ, hρ, hρS⟩ := exists_closedBall_preimage_subset _ columnProjection_matrix_proper' _ S.isOpen hzS
    have hN : IsOpen {w : openDisc true K.radius | incidenceNorm true w.val < ρ} :=
      isOpen_lt ((continuous_incidenceNorm true).comp continuous_subtype_val) continuous_const
    refine Filter.mem_of_superset (prod_mem_nhds ((hV.preimage continuous_subtype_val).mem_nhds (hxV rfl))
      (hN.mem_nhds (by show incidenceNorm true z.val < ρ; rw [hz0]; exact hρ))) ?_
    rintro ⟨x', z''⟩ ⟨hx'V, hz''⟩ ⟨y, hy1, hy2⟩
    have hyz : y.val = z''.val := congrArg Subtype.val hy2
    have hnorm : ‖(columnProjection (incidenceInverse false (rowProjection y.val) (puncturedRow_ne K y))).val‖ ≤ ρ := by
      have := incidenceNorm_inverse false (rowProjection y.val) (puncturedRow_ne K y)
      have hy' : incidenceNorm true y.val < ρ := by rw [hyz]; exact hz''
      exact le_of_lt (lt_of_eq_of_lt this (by exact hy'))
    have hmem := hρS (show (columnProjection (incidenceInverse false (rowProjection y.val) (puncturedRow_ne K y))).val ∈
      Metric.closedBall 0 ρ by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm)
    obtain ⟨hc1, hc2⟩ := hmem
    have hU' : (oppositeAttach K y).val ∈ U := hc2
    rw [hy1] at hU'
    exact Set.disjoint_left.1 hUV hU' hx'V

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic TopologicalSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem puncturedFlop_hol :
    letI := columnAtlas.charts
    letI := rowAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 puncturedFlop := by
  have h := evaluatedIso_base_hol columnAtlas rowAtlas columnPuncture rowPuncture puncturedFlopHol.val
  have e : (fun x : columnPuncture => (⟨(puncturedFlopHol.val.iso.hom.base x).val,
      (puncturedFlopHol.val.iso.hom.base x).property⟩ : rowPuncture)) = puncturedFlop :=
    funext fun x => Subtype.ext (congrArg Subtype.val (puncturedFlopHol.property x))
  rw [e] at h; exact h

theorem puncturedFlop_symm_hol :
    letI := columnAtlas.charts
    letI := rowAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 puncturedFlop.symm := by
  have h := evaluatedIso_base_hol rowAtlas columnAtlas rowPuncture columnPuncture puncturedFlopHol.val.symm
  have e : (fun x : rowPuncture => (⟨(puncturedFlopHol.val.symm.iso.hom.base x).val,
      (puncturedFlopHol.val.symm.iso.hom.base x).property⟩ : columnPuncture)) = puncturedFlop.symm := by
    funext y
    apply Subtype.ext
    show (puncturedFlopHol.val.iso.inv.base y).val = (puncturedFlop.symm y).val
    congr 1
  rw [e] at h; exact h

/-- A complex linear identification of `ℂ³` with the model of `M`. -/
def Neighborhood.modelLinear (K : Neighborhood E M) : (Fin 3 → ℂ) ≃L[ℂ] E :=
  haveI := K.finiteDimensional
  (ContinuousLinearEquiv.ofFinrankEq (by rw [K.dimension]; simp) : E ≃L[ℂ] (Fin 3 → ℂ)).symm

/-- The row disc bundle with the model of `M`. -/
def rowDiscAtlas (K : Neighborhood E M) : Atlas E (openDisc true K.radius) :=
  letI := (openDiscAtlas true K.radius).charts
  haveI := (openDiscAtlas true K.radius).manifold
  ⟨ComplexManifold.modelChange (M := openDisc true K.radius) K.modelLinear,
    ComplexManifold.modelChange_isManifold K.modelLinear⟩

omit [T2Space M] in
theorem rowDiscAtlas_identity (K : Neighborhood E M) :
    Bihol (openDiscAtlas true K.radius).charts (rowDiscAtlas K).charts (Homeomorph.refl _) := by
  let _ := (openDiscAtlas true K.radius).charts
  have := (openDiscAtlas true K.radius).manifold
  let _ := ComplexManifold.modelChange (M := openDisc true K.radius) K.modelLinear
  obtain ⟨d, hd⟩ := ComplexManifold.modelChange_identity (M := openDisc true K.radius) K.modelLinear
  have h1 : ⇑d = id := congrArg (fun φ : openDisc true K.radius ≃ₜ openDisc true K.radius => (φ : _ → _)) hd
  have h2 : ⇑d.symm = id := by
    funext x
    have h := congrFun h1 (d.symm x)
    exact h.symm.trans (d.apply_symm_apply x)
  refine ⟨?_, ?_⟩
  · have := d.contMDiff
    rw [h1] at this; exact this
  · have := d.symm.contMDiff
    rw [h2] at this; exact this

omit [T2Space M] in
theorem puncturedRowDisc_le (K : Neighborhood E M) : puncturedRowDisc K ≤ openDisc true K.radius := fun _ hy => hy.2

omit [T2Space M] in
theorem puncturedRowDisc_le_puncture (K : Neighborhood E M) : puncturedRowDisc K ≤ rowPuncture :=
  fun y hy => puncturedRow_ne K ⟨y, hy⟩

omit [T2Space M] in
theorem oppositeInclude_isOpenEmbedding (K : Neighborhood E M) : Topology.IsOpenEmbedding (oppositeInclude K) :=
  Topology.IsOpenEmbedding.of_comp _ (openDisc true K.radius).isOpen.isOpenEmbedding_subtypeVal
    (puncturedRowDisc K).isOpen.isOpenEmbedding_subtypeVal

/-- The column point attached to a point of the punctured row disc bundle. -/
def oppositeColumn (K : Neighborhood E M) (y : puncturedRowDisc K) : columnPuncture :=
  puncturedFlop.symm ⟨y.val, puncturedRowDisc_le_puncture K y.property⟩

omit [T2Space M] in
theorem oppositeColumn_val (K : Neighborhood E M) (y : puncturedRowDisc K) :
    (oppositeColumn K y).val = incidenceInverse false (rowProjection y.val) (puncturedRow_ne K y) := rfl

theorem oppositeAttach_isOpenEmbedding (K : Neighborhood E M) : Topology.IsOpenEmbedding (oppositeAttach K) := by
  let incl : puncturedRowDisc K → rowPuncture := fun y => ⟨y.val, puncturedRowDisc_le_puncture K y.property⟩
  have hincl : Topology.IsOpenEmbedding incl :=
    Topology.IsOpenEmbedding.of_comp _ rowPuncture.isOpen.isOpenEmbedding_subtypeVal
      (puncturedRowDisc K).isOpen.isOpenEmbedding_subtypeVal
  have hΦ : Topology.IsOpenEmbedding (fun y : puncturedRowDisc K => (oppositeColumn K y).val) :=
    columnPuncture.isOpen.isOpenEmbedding_subtypeVal.comp (puncturedFlop.symm.isOpenEmbedding.comp hincl)
  have hψ : Topology.IsOpenEmbedding (fun y : puncturedRowDisc K =>
      (⟨(oppositeColumn K y).val, puncturedRow_mem K y⟩ : openDisc false K.radius)) :=
    Topology.IsOpenEmbedding.of_comp _ (openDisc false K.radius).isOpen.isOpenEmbedding_subtypeVal hΦ
  exact Topology.IsOpenEmbedding.of_comp _ (exterior K).isOpen.isOpenEmbedding_subtypeVal (K.embedding.comp hψ)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic TopologicalSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
theorem rowDisc_hol_changed (K : Neighborhood E M) :
    Hol (openDiscAtlas true K.radius).charts (rowDiscAtlas K).charts (id : openDisc true K.radius → _) :=
  (rowDiscAtlas_identity K).1

omit [T2Space M] in
theorem rowDisc_hol_orig (K : Neighborhood E M) :
    Hol (rowDiscAtlas K).charts (openDiscAtlas true K.radius).charts (id : openDisc true K.radius → _) :=
  (rowDiscAtlas_identity K).2

omit [T2Space M] in
/-- The column point of a point of `M` in the image of the attaching map. -/
theorem opposite_rowpt (K : Neighborhood E M) (u : M) (hu : u ∈ K.image) (hc : u ∉ K.curve) :
    letI := K.atlas.charts
    letI := (incidenceAtlas false).charts
    (columnProjection (K.discIso.symm ⟨u, hu⟩).val).val ≠ 0 := by
  let := K.atlas.charts
  let := (incidenceAtlas false).charts
  intro h0
  apply hc
  have e : K.j (K.discIso.symm ⟨u, hu⟩) = u := K.j_discIso_symm ⟨u, hu⟩
  rw [← e]
  exact (K.j_mem_curve_iff _).2 h0

theorem opposite_overlap (K : Neighborhood E M) :
    letI := K.atlas.charts
    letI := (rowDiscAtlas K).charts
    ComplexManifold.overlapHolomorphic (E := E) (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K) := by
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  let cI := (incidenceAtlas false).charts
  have := K.atlas.manifold
  have := incidenceAtlas_manifold false
  have := (rowDiscAtlas K).manifold
  have he := oppositeAttach_isOpenEmbedding K
  have hf := oppositeInclude_isOpenEmbedding K
  let U : Opens (exterior K) := ⟨Set.range (oppositeAttach K), he.isOpen_range⟩
  let V : Opens (openDisc true K.radius) := ⟨Set.range (oppositeInclude K), hf.isOpen_range⟩
  -- points
  have hUimg : ∀ u : U, u.val.val ∈ K.image := fun u => by
    obtain ⟨y, hy⟩ := u.property
    rw [← hy]; exact ⟨_, rfl⟩
  have hUc : ∀ u : U, (columnProjection (K.discIso.symm ⟨u.val.val, hUimg u⟩).val).val ≠ 0 := fun u =>
    opposite_rowpt K u.val.val (hUimg u) u.val.property
  let colpt : U → columnPuncture := fun u => ⟨(K.discIso.symm ⟨u.val.val, hUimg u⟩).val, hUc u⟩
  have hrow : ∀ u : U, (puncturedFlop (colpt u)).val ∈ puncturedRowDisc K := fun u => by
    have h1 : incidenceNorm true (puncturedFlop (colpt u)).val = incidenceNorm false (colpt u).val := rfl
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact lt_of_le_of_ne (norm_nonneg _) (fun h => hUc u (norm_eq_zero.1 h.symm))
    · rw [h1]; exact (K.discIso.symm ⟨u.val.val, hUimg u⟩).property
  let rowpt : U → puncturedRowDisc K := fun u => ⟨(puncturedFlop (colpt u)).val, hrow u⟩
  have hattach : ∀ u : U, oppositeAttach K (rowpt u) = u.val := fun u => by
    apply Subtype.ext
    show K.j _ = u.val.val
    rw [← K.j_discIso_symm ⟨u.val.val, hUimg u⟩]
    congr 1
    apply Subtype.ext
    show incidenceInverse false (rowProjection (puncturedFlop (colpt u)).val) _ = (colpt u).val
    have : rowProjection (puncturedFlop (colpt u)).val = columnProjection (colpt u).val := flopOverIdentity _
    have hinv : ∀ (B C : Node) (_ : B = C) (hB : B.val ≠ 0) (hC : C.val ≠ 0),
        incidenceInverse false B hB = incidenceInverse false C hC := by
      intro B C h _ _; subst h; rfl
    exact (hinv _ _ this _ (hUc u)).trans (incidenceInverse_of_projection false (colpt u).val (hUc u))
  have hθ : ∀ u : U, (he.toIsEmbedding.toHomeomorph.symm u) = rowpt u := fun u => by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hattach u).symm
  refine ⟨?_, ?_⟩
  · -- the forward transition
    let G : U → V := fun u => ⟨oppositeInclude K (rowpt u), rowpt u, rfl⟩
    have hG : (⇑(he.toIsEmbedding.toHomeomorph.symm.trans hf.toIsEmbedding.toHomeomorph) : U → V) = G := by
      funext u
      show hf.toIsEmbedding.toHomeomorph (he.toIsEmbedding.toHomeomorph.symm u) = G u
      rw [hθ u]; rfl
    rw [hG]
    refine (ComplexManifold.holomorphic_into_open_iff V G).2 ?_
    -- into the row disc bundle with its own charts, then the model change
    let G₀ : U → openDisc true K.radius := fun u => oppositeInclude K (rowpt u)
    have hG₀ : Hol (inferInstance : ChartedSpace E U) (openDiscAtlas true K.radius).charts G₀ := by
      let := (openDiscAtlas true K.radius).charts
      let := columnAtlas.charts
      let := rowAtlas.charts
      have := (openDiscAtlas true K.radius).manifold
      have := rowAtlas.manifold
      have := columnAtlas.manifold
      have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun u : U => (⟨u.val.val, hUimg u⟩ : K.image)) := by
        refine (ComplexManifold.holomorphic_into_open_iff K.image _).2 ?_
        have e0 : (Subtype.val ∘ fun u : U => (⟨u.val.val, hUimg u⟩ : K.image)) =
            Subtype.val ∘ (Subtype.val : U → exterior K) := rfl
        rw [e0]
        exact contMDiff_subtype_val.comp contMDiff_subtype_val
      have hcol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1 colpt := by
        refine (ComplexManifold.holomorphic_into_open_iff columnPuncture colpt).2 ?_
        have e1 : Subtype.val ∘ colpt = (fun m : openDisc false K.radius => m.val) ∘ K.discIso.symm ∘
            (fun u : U => (⟨u.val.val, hUimg u⟩ : K.image)) := rfl
        rw [e1]
        exact contMDiff_subtype_val.comp (K.discIso.symm.contMDiff.comp hi)
      refine (ComplexManifold.holomorphic_into_open_iff (openDisc true K.radius) G₀).2 ?_
      have e2 : Subtype.val ∘ G₀ = Subtype.val ∘ puncturedFlop ∘ colpt := rfl
      rw [e2]
      exact contMDiff_subtype_val.comp (puncturedFlop_hol.comp hcol)
    have h := hol_comp (inferInstance : ChartedSpace E U) (openDiscAtlas true K.radius).charts
      (rowDiscAtlas K).charts hG₀ (rowDisc_hol_changed K)
    exact h
  · -- the backward transition
    have hVr : ∀ v : V, v.val.val ∈ puncturedRowDisc K := fun v => by
      obtain ⟨y, hy⟩ := v.property
      rw [← hy]; exact y.property
    let rowpt' : V → puncturedRowDisc K := fun v => ⟨v.val.val, hVr v⟩
    have hθ' : ∀ v : V, hf.toIsEmbedding.toHomeomorph.symm v = rowpt' v := fun v => by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext rfl
    let H : V → U := fun v => ⟨oppositeAttach K (rowpt' v), rowpt' v, rfl⟩
    have hH : (⇑(he.toIsEmbedding.toHomeomorph.symm.trans hf.toIsEmbedding.toHomeomorph).symm : V → U) = H := by
      funext v
      show he.toIsEmbedding.toHomeomorph (hf.toIsEmbedding.toHomeomorph.symm v) = H v
      rw [hθ' v]; rfl
    rw [hH]
    refine (ComplexManifold.holomorphic_into_open_iff U H).2 ?_
    refine (ComplexManifold.holomorphic_into_open_iff (exterior K) _).2 ?_
    -- through the row disc bundle with its own charts
    have hV₀ : Hol (inferInstance : ChartedSpace E V) (openDiscAtlas true K.radius).charts
        (fun v : V => v.val) :=
      hol_comp (inferInstance : ChartedSpace E V) (rowDiscAtlas K).charts (openDiscAtlas true K.radius).charts
        (show Hol (inferInstance : ChartedSpace E V) (rowDiscAtlas K).charts (fun v : V => v.val) from
          contMDiff_subtype_val) (rowDisc_hol_orig K)
    let := (openDiscAtlas true K.radius).charts
    let := columnAtlas.charts
    let := rowAtlas.charts
    have := (openDiscAtlas true K.radius).manifold
    have := rowAtlas.manifold
    have hrp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1
        (fun v : V => (⟨v.val.val, puncturedRowDisc_le_puncture K (hVr v)⟩ : rowPuncture)) := by
      refine (ComplexManifold.holomorphic_into_open_iff rowPuncture _).2 ?_
      have e4 : (Subtype.val ∘ fun v : V => (⟨v.val.val, puncturedRowDisc_le_puncture K (hVr v)⟩ : rowPuncture)) =
          Subtype.val ∘ (fun v : V => v.val) := rfl
      rw [e4]
      exact contMDiff_subtype_val.comp (hV₀ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun v : V => v.val))
    have hcp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1
        (fun v : V => (⟨(oppositeColumn K (rowpt' v)).val, puncturedRow_mem K (rowpt' v)⟩ : openDisc false K.radius)) := by
      refine (ComplexManifold.holomorphic_into_open_iff (openDisc false K.radius) _).2 ?_
      have e3 : (Subtype.val ∘ fun v : V => (⟨(oppositeColumn K (rowpt' v)).val, puncturedRow_mem K (rowpt' v)⟩ :
          openDisc false K.radius)) = Subtype.val ∘ puncturedFlop.symm ∘
            (fun v : V => (⟨v.val.val, puncturedRowDisc_le_puncture K (hVr v)⟩ : rowPuncture)) := rfl
      rw [e3]
      exact contMDiff_subtype_val.comp (puncturedFlop_symm_hol.comp hrp)
    exact (K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j).comp hcp

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The flop: the exterior glued to the row disc bundle through the attaching map. -/
abbrev Opposite (K : Neighborhood E M) := Glue (oppositeAttach K) (oppositeInclude K)

/-- The exterior in the flop. -/
def oppositeInl (K : Neighborhood E M) : exterior K → Opposite K := Glue.inl _ _

/-- The row disc bundle in the flop. -/
def oppositeInr (K : Neighborhood E M) : openDisc true K.radius → Opposite K := Glue.inr _ _

/-- The complex structure of the flop. -/
def oppositeAtlas (K : Neighborhood E M) : Atlas E (Opposite K) :=
  letI := K.atlas.charts
  letI := (rowDiscAtlas K).charts
  haveI := K.atlas.manifold
  haveI := (rowDiscAtlas K).manifold
  ⟨ComplexManifold.glueAtlas (E := E) (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K),
    (ComplexManifold.holomorphic_gluing (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)
      (opposite_overlap K)).1⟩

theorem opposite_pieces (K : Neighborhood E M) :
    letI := K.atlas.charts
    letI := (rowDiscAtlas K).charts
    letI := (oppositeAtlas K).charts
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (oppositeInl K) ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (oppositeInr K) := by
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  have := K.atlas.manifold
  have := (rowDiscAtlas K).manifold
  exact (ComplexManifold.holomorphic_gluing (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)
    (opposite_overlap K)).2

theorem opposite_graph (K : Neighborhood E M) :
    IsClosed (Set.range fun a : puncturedRowDisc K => (oppositeAttach K a, oppositeInclude K a)) := by
  convert oppositeGraph_closed K using 1
  ext p
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl, rfl⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, Prod.ext h1 h2⟩

theorem opposite_t2 (K : Neighborhood E M) : T2Space (Opposite K) := by
  have : T2Space RowIncidence := rowCharts.1
  exact (ComplexManifold.glue_t2_iff_graph_closed (oppositeAttach_isOpenEmbedding K)
    (oppositeInclude_isOpenEmbedding K)).2 (opposite_graph K)

theorem opposite_structure [SecondCountableTopology M] (K : Neighborhood E M) :
    T2Space (Opposite K) ∧ SecondCountableTopology (Opposite K) ∧
    IsOpenEmbedding (oppositeInl K) ∧ IsOpenEmbedding (oppositeInr K) ∧
    Hol (restrictComplexAtlas K.atlas (exterior K)).charts (oppositeAtlas K).charts (oppositeInl K) ∧
    Hol (openDiscAtlas true K.radius).charts (oppositeAtlas K).charts (oppositeInr K) ∧
    range (oppositeInl K) ∪ range (oppositeInr K) = univ := by
  have : SecondCountableTopology RowIncidence := rowCharts.2.1
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  let := (oppositeAtlas K).charts
  have hp := opposite_pieces K
  refine ⟨opposite_t2 K, Glue.secondCountableTopology (oppositeAttach_isOpenEmbedding K)
      (oppositeInclude_isOpenEmbedding K),
    Glue.isOpenEmbedding_inl (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K),
    Glue.isOpenEmbedding_inr (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K),
    hp.1.contMDiff, ?_, ?_⟩
  · have h : Hol (rowDiscAtlas K).charts (oppositeAtlas K).charts (oppositeInr K) := hp.2.contMDiff
    exact hol_comp _ _ _ (rowDisc_hol_changed K) h
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem oppositeCollapse_compat (K : Neighborhood E M) (q : puncturedRowDisc K) :
    (fun x : exterior K => collapse K x.val) (oppositeAttach K q) =
      (fun y : openDisc true K.radius => ((collapseNodeChart K).symm ⟨rowProjection y.val, y.property⟩).val)
        (oppositeInclude K q) :=
  (congrArg Subtype.val (collapseNodeChart_symm_projection K ⟨_, puncturedRow_mem K q⟩)).symm

/-- The flop over the contracted space. -/
def oppositeCollapse (K : Neighborhood E M) : Opposite K → Collapse K :=
  Glue.lift (fun x : exterior K => collapse K x.val)
    (fun y : openDisc true K.radius => ((collapseNodeChart K).symm ⟨rowProjection y.val, y.property⟩).val)
    (oppositeCollapse_compat K)

theorem continuous_oppositeCollapse (K : Neighborhood E M) : Continuous (oppositeCollapse K) :=
  Glue.continuous_lift _ _ _ ((continuous_collapse K).comp continuous_subtype_val)
    (continuous_subtype_val.comp ((collapseNodeChart K).symm.continuous.comp
      (Continuous.subtype_mk ((continuous_incidenceProjection true).comp continuous_subtype_val) _)))

theorem collapseNodeChart_symm_eq_iff (K : Neighborhood E M) (A : nodeBall K.radius) :
    ((collapseNodeChart K).symm A).val = collapsedPoint K ↔ A.val.val = 0 := by
  obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K A.val A.property
  have e : ((collapseNodeChart K).symm A).val = collapse K (K.j y) := hyc
  rw [e, collapse_eq_collapsedPoint_iff, K.j_mem_curve_iff, hy]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic TopologicalSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

attribute [local instance] matSelfCharted

omit [T2Space M] in
theorem rowOpens_hol_orig (K : Neighborhood E M) (U : Opens (openDisc true K.radius)) :
    Hol (by letI := (rowDiscAtlas K).charts; exact (inferInstance : ChartedSpace E U))
      (by letI := (openDiscAtlas true K.radius).charts; exact (inferInstance : ChartedSpace (Fin 3 → ℂ) U))
      (id : U → U) := by
  let cO := (openDiscAtlas true K.radius).charts
  have := (openDiscAtlas true K.radius).manifold
  have h1 : Hol (by letI := (rowDiscAtlas K).charts; exact (inferInstance : ChartedSpace E U))
      (openDiscAtlas true K.radius).charts (fun u : U => u.val) :=
    hol_comp _ (rowDiscAtlas K).charts _
      (show Hol (by letI := (rowDiscAtlas K).charts; exact (inferInstance : ChartedSpace E U)) (rowDiscAtlas K).charts
        (fun u : U => u.val) by let := (rowDiscAtlas K).charts; exact contMDiff_subtype_val)
      (rowDisc_hol_orig K)
  let cU : ChartedSpace E U := by letI := (rowDiscAtlas K).charts; exact inferInstance
  exact (ComplexManifold.holomorphic_into_open_iff U (id : U → U)).2 h1

/-- The value of a section along the flop, on the row disc bundle. -/
theorem collapseSectionValue_row (K : Neighborhood E M) (V : Opens (Collapse K)) (s : collapseSectionRing K V)
    (y : openDisc true K.radius) (hy : ((collapseNodeChart K).symm ⟨rowProjection y.val, y.property⟩).val ∈ V) :
    collapseSectionValue K V s ⟨_, hy⟩ = s.val.1 ⟨rowProjection y.val, y.property, hy⟩ :=
  collapseSectionValue_chartSymm K V s ⟨rowProjection y.val, y.property, hy⟩

theorem oppositeCollapse_pullback_hol (K : Neighborhood E M) (V : Opens (Collapse K)) (s : collapseSectionRing K V)
    (W : Opens (Opposite K)) (hW : ∀ z ∈ W, oppositeCollapse K z ∈ V) :
    letI := (oppositeAtlas K).charts
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun z : W => collapseSectionValue K V s ⟨oppositeCollapse K z.val, hW z.val z.property⟩) := by
  classical
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  let := (oppositeAtlas K).charts
  have := K.atlas.manifold
  have hp := opposite_pieces K
  let G : Opposite K → ℂ := fun z => if h : oppositeCollapse K z ∈ V then collapseSectionValue K V s ⟨_, h⟩ else 0
  intro z0
  have hGz : (fun z : W => collapseSectionValue K V s ⟨oppositeCollapse K z.val, hW z.val z.property⟩) =
      fun z : W => G z.val := funext fun z => by
    show _ = (if h : oppositeCollapse K z.val ∈ V then collapseSectionValue K V s ⟨_, h⟩ else 0)
    rw [dif_pos (hW z.val z.property)]
  rw [hGz]
  refine (contMDiffAt_subtype_iff (U := W) (f := G) (x := z0)).2 ?_
  have hz0 := hW z0.val z0.property
  rcases Glue.exists_rep z0.val with ⟨x, hx⟩ | ⟨y, -, hy⟩
  · rw [← hx] at hz0 ⊢
    refine ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hp.1 x) ?_
    let W1 : Opens M := ⟨Subtype.val '' {x' : exterior K | collapse K x'.val ∈ V},
      (exterior K).isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage ((continuous_collapse K).comp continuous_subtype_val))⟩
    have hW1 : ∀ m ∈ W1, collapse K m ∈ V := by rintro _ ⟨x', hx', rfl⟩; exact hx'
    have h1 := collapseSectionValue_hol K V s W1 hW1
    let H : M → ℂ := fun m => if h : collapse K m ∈ V then collapseSectionValue K V s ⟨_, h⟩ else 0
    have hxW1 : x.val ∈ W1 := ⟨x, hz0, rfl⟩
    have hH : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 H x.val := by
      refine (contMDiffAt_subtype_iff (U := W1) (f := H) (x := ⟨x.val, hxW1⟩)).1 ?_
      have : (fun m : W1 => H m.val) = fun m : W1 => collapseSectionValue K V s ⟨collapse K m.val, hW1 m.val m.property⟩ :=
        funext fun m => by
          show (if h : collapse K m.val ∈ V then collapseSectionValue K V s ⟨_, h⟩ else 0) = _
          rw [dif_pos (hW1 m.val m.property)]
      rw [this]; exact h1 _
    exact hH.comp x contMDiff_subtype_val.contMDiffAt
  · rw [← hy] at hz0 ⊢
    refine ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hp.2 y) ?_
    let Y1 : Opens (openDisc true K.radius) :=
      ⟨{y' | ((collapseNodeChart K).symm ⟨rowProjection y'.val, y'.property⟩).val ∈ V},
        V.isOpen.preimage (continuous_subtype_val.comp ((collapseNodeChart K).symm.continuous.comp
          (Continuous.subtype_mk ((continuous_incidenceProjection true).comp continuous_subtype_val) _)))⟩
    let φ : Y1 → ℂ := fun y' => s.val.1 ⟨rowProjection y'.val.val, y'.val.property, y'.property⟩
    have hφ : Hol (by letI := (openDiscAtlas true K.radius).charts; exact (inferInstance : ChartedSpace (Fin 3 → ℂ) Y1))
        complexCharts φ := by
      let := (openDiscAtlas true K.radius).charts
      let := rowAtlas.charts
      have := rowAtlas.manifold
      let g : Y1 → collapseNodeOpen K V := fun y' => ⟨rowProjection y'.val.val, y'.val.property, y'.property⟩
      have hg : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun y' => ((g y').val.val : Mat)) :=
        (incidence_matrix_holomorphic true).comp (contMDiff_subtype_val.comp contMDiff_subtype_val)
      exact locallyExtendible_comp_hol _ _ s.property.1 g hg
    have hφ' : Hol (by letI := (rowDiscAtlas K).charts; exact (inferInstance : ChartedSpace E Y1)) complexCharts φ :=
      hol_comp (f := id) (g := φ) _ _ _ (rowOpens_hol_orig K Y1) hφ
    have hyY1 : y ∈ Y1 := hz0
    refine (contMDiffAt_subtype_iff (U := Y1) (f := G ∘ oppositeInr K) (x := ⟨y, hyY1⟩)).1 ?_
    have : (fun y' : Y1 => (G ∘ oppositeInr K) y'.val) = φ := funext fun y' => by
      show (if h : oppositeCollapse K (oppositeInr K y'.val) ∈ V then collapseSectionValue K V s ⟨_, h⟩ else 0) = _
      rw [dif_pos (show oppositeCollapse K (oppositeInr K y'.val) ∈ V from y'.property)]
      exact collapseSectionValue_row K V s y'.val y'.property
    rw [this]
    exact hφ' _

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The flop over the contracted space is holomorphic. -/
def oppositeCollapseHolomorphic (K : Neighborhood E M) : ReducedAnalytic.EvaluatedMap (ReducedAnalytic.manifoldEvaluated (oppositeAtlas K)) (collapseEvaluated K) :=
  EvaluatedMap.ofModels (manifoldModel (oppositeAtlas K)) (collapseModel K)
    (TopCat.ofHom ⟨oppositeCollapse K, continuous_oppositeCollapse K⟩)
    (fun V s => ⟨⟨fun z => collapseSectionValue K V s ⟨oppositeCollapse K z.val, z.property⟩, by
        let := (oppositeAtlas K).charts
        have := (oppositeAtlas K).manifold
        have := K.finiteDimensional
        exact contMDiff_infty_of_one (oppositeCollapse_pullback_hol K V s _ fun z hz => hz)⟩, rfl⟩)
    (fun y a ha => (collapseEvaluation_isUnit K y a).2 ha)

theorem oppositeCollapse_spec (K : Neighborhood E M) :
    (∀ x, oppositeCollapse K (oppositeInl K x) = collapse K x.val) ∧
    (∀ y, oppositeCollapse K (oppositeInr K y) = ((collapseNodeChart K).symm ⟨rowProjection y.val,y.property⟩).val) ∧
    (∀ x, (oppositeCollapseHolomorphic K).map.base x = oppositeCollapse K x) ∧
    oppositeCollapse K ⁻¹' nodeChartDomain K = range (oppositeInr K) ∧
    oppositeCollapse K ⁻¹' collapseExterior K = range (oppositeInl K) := by
  have hinj := (oppositeAttach_isOpenEmbedding K).injective
  have hinj' := (oppositeInclude_isOpenEmbedding K).injective
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · have hxr : x.val ∈ range K.j := collapse_mem_range_of_nodeChartDomain K hz
        obtain ⟨c, hc⟩ := hxr
        have hc0 : (columnProjection c.val).val ≠ 0 := fun h0 =>
          x.property (hc ▸ (K.j_mem_curve_iff c).2 h0)
        let a0 : RowIncidence := incidenceInverse true (columnProjection c.val) hc0
        have ha0 : a0 ∈ puncturedRowDisc K := by
          have hn : incidenceNorm true a0 = incidenceNorm false c.val := by
            show incidenceNorm true (incidenceInverse true _ _) = _
            rw [incidenceNorm_inverse]; rfl
          refine ⟨?_, ?_⟩
          · rw [hn]; exact lt_of_le_of_ne (norm_nonneg _) (fun h => hc0 (norm_eq_zero.1 h.symm))
          · rw [hn]; exact c.property
        let a : puncturedRowDisc K := ⟨a0, ha0⟩
        have hea : oppositeAttach K a = x := by
          apply Subtype.ext
          show K.j _ = x.val
          rw [← hc]
          congr 1
          apply Subtype.ext
          show incidenceInverse false (rowProjection a0) _ = c.val
          have hp : rowProjection a0 = columnProjection c.val := incidenceInverse_projection true _ _
          have hinv : ∀ (B C : Node) (_ : B = C) (hB : B.val ≠ 0) (hC : C.val ≠ 0),
              incidenceInverse false B hB = incidenceInverse false C hC := by
            intro B C h _ _; subst h; rfl
          exact (hinv _ _ hp _ hc0).trans (incidenceInverse_of_projection false c.val hc0)
        refine ⟨oppositeInclude K a, ?_⟩
        rw [← hea]
        exact (Glue.inl_eq_inr _ _ a).symm
      · exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ((collapseNodeChart K).symm ⟨rowProjection y.val, y.property⟩).property
  · ext z
    constructor
    · intro hz
      rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · exact ⟨x, rfl⟩
      · have hy0 : (rowProjection y.val).val ≠ 0 := fun h0 =>
          hz ((collapseNodeChart_symm_eq_iff K ⟨rowProjection y.val, y.property⟩).2 h0)
        have hy : y.val ∈ puncturedRowDisc K := by
          refine ⟨?_, y.property⟩
          exact lt_of_le_of_ne (norm_nonneg _) (fun h => hy0 (norm_eq_zero.1 h.symm))
        exact ⟨oppositeAttach K ⟨y.val, hy⟩,
          Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K) (⟨y.val, hy⟩ : puncturedRowDisc K)⟩
    · rintro ⟨x, rfl⟩
      exact fun h => x.property ((collapse_eq_collapsedPoint_iff K x.val).1 h)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem collapse_cover (K : Neighborhood E M) :
    TopologicalSpace.IsOpenCover (fun b : Bool => cond b (collapseExterior K) (nodeChartDomain K)) := by
  refine eq_top_iff.2 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ?_
  by_cases hz : z = collapsedPoint K
  · exact ⟨false, hz ▸ collapsedPoint_mem_nodeChartDomain K⟩
  · exact ⟨true, hz⟩

theorem oppositeCollapse_proper (K : Neighborhood E M) : IsProperMap (oppositeCollapse K) := by
  have hspec := oppositeCollapse_spec K
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_oppositeCollapse K, ?_, fun z => ?_⟩
  · rw [(collapse_cover K).isClosedMap_iff_restrictPreimage]
    intro b
    cases b
    · -- the node part: the row resolution
      let q : openDisc true K.radius → nodeBall K.radius := fun y => ⟨rowProjection y.val, y.property⟩
      have hq : IsClosedMap q := (rowProjection_properSurjective.1.restrictPreimage (nodeBall K.radius : Set Node)).isClosedMap
      let ψ : openDisc true K.radius → nodeChartDomain K := fun y => (collapseNodeChart K).symm (q y)
      have hψ : IsClosedMap ψ := (collapseNodeChart K).symm.isClosedMap.comp hq
      intro S hS
      let ι : openDisc true K.radius → (oppositeCollapse K ⁻¹' (nodeChartDomain K : Set (Collapse K))) :=
        fun y => ⟨oppositeInr K y, (ψ y).property⟩
      have hι : Continuous ι :=
        (Glue.continuous_inr (oppositeAttach K) (oppositeInclude K)).subtype_mk _
      have : (nodeChartDomain K : Set (Collapse K)).restrictPreimage (oppositeCollapse K) '' S = ψ '' (ι ⁻¹' S) := by
        ext w
        constructor
        · rintro ⟨s, hs, rfl⟩
          have hsr : s.val ∈ range (oppositeInr K) := by rw [← hspec.2.2.2.1]; exact s.property
          obtain ⟨y, hy⟩ := hsr
          have hsy : s = ι y := Subtype.ext hy.symm
          refine ⟨y, show ι y ∈ S from hsy ▸ hs, ?_⟩
          rw [hsy]; rfl
        · rintro ⟨y, hy, rfl⟩
          exact ⟨ι y, hy, rfl⟩
      show IsClosed ((nodeChartDomain K : Set (Collapse K)).restrictPreimage (oppositeCollapse K) '' S)
      rw [this]
      exact hψ _ (hS.preimage hι)
    · -- the exterior part: the exterior homeomorphism
      intro S hS
      let ι : exterior K → (oppositeCollapse K ⁻¹' (collapseExterior K : Set (Collapse K))) :=
        fun x => ⟨oppositeInl K x, (exteriorHomeomorph K x).property⟩
      have hι : Continuous ι :=
        (Glue.continuous_inl (oppositeAttach K) (oppositeInclude K)).subtype_mk _
      have : (collapseExterior K : Set (Collapse K)).restrictPreimage (oppositeCollapse K) '' S =
          exteriorHomeomorph K '' (ι ⁻¹' S) := by
        ext w
        constructor
        · rintro ⟨s, hs, rfl⟩
          have hsr : s.val ∈ range (oppositeInl K) := by rw [← hspec.2.2.2.2]; exact s.property
          obtain ⟨x, hx⟩ := hsr
          have hsx : s = ι x := Subtype.ext hx.symm
          refine ⟨x, show ι x ∈ S from hsx ▸ hs, ?_⟩
          rw [hsx]; rfl
        · rintro ⟨x, hx, rfl⟩
          exact ⟨ι x, hx, rfl⟩
      show IsClosed ((collapseExterior K : Set (Collapse K)).restrictPreimage (oppositeCollapse K) '' S)
      rw [this]
      exact (exteriorHomeomorph K).isClosedMap _ (hS.preimage hι)
  · by_cases hz : z = collapsedPoint K
    · subst hz
      have := collapse_hausdorff K
      let q : openDisc true K.radius → nodeBall K.radius := fun y => ⟨rowProjection y.val, y.property⟩
      have hq : IsProperMap q := rowProjection_properSurjective.1.restrictPreimage (nodeBall K.radius : Set Node)
      have hF0 : IsCompact (q ⁻¹' {⟨⟨0, by simp⟩, show ‖(0 : Mat)‖ < K.radius by simpa using K.positive⟩}) :=
        hq.isCompact_preimage isCompact_singleton
      refine (hF0.image (Glue.continuous_inr (oppositeAttach K) (oppositeInclude K))).of_isClosed_subset
        (isClosed_singleton.preimage (continuous_oppositeCollapse K)) ?_
      intro z' hz'
      rcases Glue.exists_rep z' with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · exact absurd ((collapse_eq_collapsedPoint_iff K x.val).1 hz') x.property
      · refine ⟨y, ?_, rfl⟩
        have h1 := (collapseNodeChart_symm_eq_iff K ⟨rowProjection y.val, y.property⟩).1 hz'
        exact Subtype.ext (Subtype.ext h1)
    · refine Set.Subsingleton.isCompact fun z1 hz1 z2 hz2 => ?_
      have hz1' : z1 ∈ range (oppositeInl K) := by
        rw [← hspec.2.2.2.2]; show oppositeCollapse K z1 ≠ collapsedPoint K; rw [hz1]; exact hz
      have hz2' : z2 ∈ range (oppositeInl K) := by
        rw [← hspec.2.2.2.2]; show oppositeCollapse K z2 ≠ collapsedPoint K; rw [hz2]; exact hz
      obtain ⟨x1, rfl⟩ := hz1'
      obtain ⟨x2, rfl⟩ := hz2'
      have h12 : collapse K x1.val = collapse K x2.val := (hz1.trans hz2.symm : _)
      rcases (collapse_equations K _ _).1.1 h12 with h | ⟨h, -⟩
      · exact congrArg (oppositeInl K) (Subtype.ext h)
      · exact absurd h x1.property

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem opposite_compact [CompactSpace M] (K : Neighborhood E M) : CompactSpace (Opposite K) := by
  have := collapse_compact K
  exact ⟨by simpa using (oppositeCollapse_proper K).isCompact_preimage isCompact_univ⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem annularExterior_le_exterior (K : Neighborhood E M) (R : Radii K.radius) :
    (annularExterior K R : Set M) ⊆ exterior K := fun _ hx hc => hx (curve_subset_closedImage K R hc)

omit [T2Space M] in
theorem openDisc_b_le_true (K : Neighborhood E M) (R : Radii K.radius) : openDisc true R.b ≤ openDisc true K.radius :=
  fun _ hy => lt_trans hy R.b_ε

omit [T2Space M] in
theorem radialAnnulus_punctured (K : Neighborhood E M) (R : Radii K.radius) (q : radialAnnulus true R.a R.b) :
    q.val ∈ puncturedRowDisc K :=
  ⟨R.positive.trans q.property.1, q.property.2.trans R.b_ε⟩

theorem oppositeReconstruction_compat (K : Neighborhood E M) (R : Radii K.radius) (q : radialAnnulus true R.a R.b) :
    (fun x : annularExterior K R => oppositeInl K ⟨x.val, annularExterior_le_exterior K R x.property⟩) (annularLeft true K R q) =
      (fun y : openDisc true R.b => oppositeInr K ⟨y.val, openDisc_b_le_true K R y.property⟩) (annularRight true K R q) :=
  Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K) (⟨q.val, radialAnnulus_punctured K R q⟩ : puncturedRowDisc K)

theorem attach_norm_mem (K : Neighborhood E M) (R : Radii K.radius) (a : puncturedRowDisc K)
    (h : (oppositeAttach K a).val ∈ annularExterior K R) : R.a < incidenceNorm true a.val := by
  by_contra hle
  apply h
  refine ⟨⟨_, puncturedRow_mem K a⟩, ?_, rfl⟩
  show incidenceNorm false (incidenceInverse false (rowProjection a.val) (puncturedRow_ne K a)) ≤ R.a
  rw [incidenceNorm_inverse]
  exact not_lt.1 hle

/-- The flop is the annular exterior glued to the row disc bundle of radius `b`. -/
def oppositeReconstruction (K : Neighborhood E M) (R : Radii K.radius) : AnnularFilling true K R ≃ₜ Opposite K :=
  glueHomeomorph (fun x : annularExterior K R => oppositeInl K ⟨x.val, annularExterior_le_exterior K R x.property⟩)
    (fun y : openDisc true R.b => oppositeInr K ⟨y.val, openDisc_b_le_true K R y.property⟩)
    (oppositeReconstruction_compat K R)
    ((Glue.isOpenEmbedding_inl (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).comp
      (Topology.IsOpenEmbedding.of_comp _ (exterior K).isOpen.isOpenEmbedding_subtypeVal
        (annularExterior K R).isOpen.isOpenEmbedding_subtypeVal))
    ((Glue.isOpenEmbedding_inr (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).comp
      (Topology.IsOpenEmbedding.of_comp _ (openDisc true K.radius).isOpen.isOpenEmbedding_subtypeVal
        (openDisc true R.b).isOpen.isOpenEmbedding_subtypeVal))
    (Glue.lift_injective _ _ _
      (fun x x' h => Subtype.ext (congrArg (fun q : exterior K => q.val)
        ((Glue.isOpenEmbedding_inl (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).injective h)))
      (fun y y' h => Subtype.ext (congrArg (fun q : openDisc true K.radius => q.val)
        ((Glue.isOpenEmbedding_inr (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).injective h)))
      (fun x y hxy => by
        obtain ⟨a, ha1, ha2⟩ := (ComplexManifold.glue_inl_eq_inr_iff (oppositeAttach_isOpenEmbedding K).injective
          (oppositeInclude_isOpenEmbedding K).injective _ _).1 hxy
        have hay : a.val = y.val := congrArg Subtype.val ha2
        have haR : R.a < incidenceNorm true a.val := attach_norm_mem K R a (by rw [ha1]; exact x.property)
        let q : radialAnnulus true R.a R.b := ⟨a.val, haR, by rw [hay]; exact y.property⟩
        refine ⟨q, Subtype.ext ?_, Subtype.ext hay.symm⟩
        exact (congrArg Subtype.val ha1).symm))
    (Glue.lift_surjective _ _ _ (by
      refine Set.eq_univ_of_forall fun z => ?_
      rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · by_cases hx : x.val ∈ annularExterior K R
        · exact Or.inl ⟨⟨x.val, hx⟩, rfl⟩
        · obtain ⟨c, hc, hcx⟩ : x.val ∈ K.closedImage R.a := not_not.1 hx
          have hc0 : (columnProjection c.val).val ≠ 0 := fun h0 => x.property (hcx ▸ (K.j_mem_curve_iff c).2 h0)
          let a0 : RowIncidence := incidenceInverse true (columnProjection c.val) hc0
          have hn : incidenceNorm true a0 = incidenceNorm false c.val := by
            show incidenceNorm true (incidenceInverse true _ _) = _
            rw [incidenceNorm_inverse]; rfl
          have ha0 : a0 ∈ puncturedRowDisc K := by
            refine ⟨?_, ?_⟩
            · rw [hn]; exact lt_of_le_of_ne (norm_nonneg _) (fun h => hc0 (norm_eq_zero.1 h.symm))
            · rw [hn]; exact c.property
          let a : puncturedRowDisc K := ⟨a0, ha0⟩
          have hea : oppositeAttach K a = x := by
            apply Subtype.ext
            show K.j _ = x.val
            rw [← hcx]
            congr 1
            apply Subtype.ext
            show incidenceInverse false (rowProjection a0) _ = c.val
            have hp : rowProjection a0 = columnProjection c.val := incidenceInverse_projection true _ _
            have hinv : ∀ (B C : Node) (_ : B = C) (hB : B.val ≠ 0) (hC : C.val ≠ 0),
                incidenceInverse false B hB = incidenceInverse false C hC := by
              intro B C h _ _; subst h; rfl
            exact (hinv _ _ hp _ hc0).trans (incidenceInverse_of_projection false c.val hc0)
          refine Or.inr ⟨⟨a0, show incidenceNorm true a0 < R.b by
            rw [hn]; exact lt_of_le_of_lt (show incidenceNorm false c.val ≤ R.a from hc) (R.a_r.trans R.r_b)⟩, ?_⟩
          rw [← hea]
          exact (Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K) a).symm
      · by_cases hy : incidenceNorm true y.val < R.b
        · exact Or.inr ⟨⟨y.val, hy⟩, rfl⟩
        · have hyp : y.val ∈ puncturedRowDisc K :=
            ⟨lt_of_lt_of_le (R.positive.trans (R.a_r.trans R.r_b)) (not_lt.1 hy), y.property⟩
          let a : puncturedRowDisc K := ⟨y.val, hyp⟩
          have hext : (oppositeAttach K a).val ∈ annularExterior K R := by
            rintro ⟨c', hc', he⟩
            have : c' = ⟨_, puncturedRow_mem K a⟩ := K.embedding.injective he
            have h1 : incidenceNorm false c'.val = incidenceNorm true y.val := by
              rw [this]
              show incidenceNorm false (incidenceInverse false _ _) = _
              rw [incidenceNorm_inverse]; rfl
            have h2 := (show incidenceNorm false c'.val ≤ R.a from hc')
            linarith [not_lt.1 hy, R.a_r, R.r_b]
          refine Or.inl ⟨⟨(oppositeAttach K a).val, hext⟩, ?_⟩
          exact Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K) a))

/-- The complex structure of the flopped filling. -/
def oppositeAnnularAtlas (K : Neighborhood E M) (R : Radii K.radius) : Atlas E (AnnularFilling true K R) :=
  CuspFilling.pullbackAtlas (oppositeAtlas K) (oppositeReconstruction K R)

/-- The flopped filling over the contracted space. -/
def annularOppositeCollapse (K : Neighborhood E M) (R : Radii K.radius) : AnnularFilling true K R → Collapse K :=
  oppositeCollapse K ∘ oppositeReconstruction K R

theorem oppositeReconstruction_spec [SecondCountableTopology M] (K : Neighborhood E M) (R : Radii K.radius) :
    Bihol (oppositeAnnularAtlas K R).charts (oppositeAtlas K).charts (oppositeReconstruction K R) ∧
    (∀ x, oppositeReconstruction K R (annularInl true K R x) = oppositeInl K ⟨x.val,annularExterior_le_exterior K R x.property⟩) ∧
    (∀ y, oppositeReconstruction K R (annularInr true K R y) = oppositeInr K ⟨y.val,openDisc_b_le_true K R y.property⟩) ∧
    T2Space (AnnularFilling true K R) ∧ SecondCountableTopology (AnnularFilling true K R) ∧
    IsProperMap (annularOppositeCollapse K R) ∧
    (CompactSpace M → CompactSpace (AnnularFilling true K R)) := by
  let H := oppositeReconstruction K R
  have hB : Bihol (oppositeAnnularAtlas K R).charts (oppositeAtlas K).charts H := by
    let _ := (oppositeAtlas K).charts
    have := (oppositeAtlas K).manifold
    change Bihol (ManifoldAtlasTransport.chartedSpace (H := E) H.symm) (oppositeAtlas K).charts H
    let _ := ManifoldAtlasTransport.chartedSpace (H := E) H.symm
    obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := E) H.symm
    exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm, he, Homeomorph.symm_symm] using e.symm.contMDiff,
      by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph, he] using e.contMDiff⟩
  have := opposite_t2 K
  have := (opposite_structure K).2.1
  refine ⟨hB, fun _ => rfl, fun _ => rfl, H.isEmbedding.t2Space, H.secondCountableTopology,
    (oppositeCollapse_proper K).comp H.isProperMap, fun hM => ?_⟩
  have := hM
  have := opposite_compact K
  exact H.symm.compactSpace

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : Type} [TopologicalSpace B]

/-- A base of the conifold neighbourhood: a holomorphic map to a complex manifold which on the disc
bundle is, in a coordinate of the base, the node height `a₀₀ a₁₁` of the resolution. -/
structure BaseData (K : Neighborhood E M) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (B : Type) [TopologicalSpace B] where
  atlas : Atlas F B
  domain : TopologicalSpace.Opens B
  range : TopologicalSpace.Opens ℂ
  q : domain ≃ₜ range
  biholomorphic : Bihol (restrictComplexAtlas atlas domain).charts (inferInstance : ChartedSpace ℂ range) q
  p : M → B
  holomorphic : Hol K.atlas.charts atlas.charts p
  heightRange : ∀ A : nodeBall K.radius, nodeHeight A.val ∈ range
  localValue : ∀ x : openDisc false K.radius, ∃ hx : p (K.j x) ∈ domain,
    (q ⟨p (K.j x),hx⟩).val = nodeHeight (columnProjection x.val)

omit [T2Space M] in
theorem BaseData.value (K : Neighborhood E M) (P : BaseData K F B) (x : openDisc false K.radius) :
    P.p (K.j x) = (P.q.symm ⟨nodeHeight (columnProjection x.val), P.heightRange ⟨columnProjection x.val, x.property⟩⟩).val := by
  obtain ⟨hx, hv⟩ := P.localValue x
  have : P.q ⟨P.p (K.j x), hx⟩ = ⟨nodeHeight (columnProjection x.val), P.heightRange ⟨columnProjection x.val, x.property⟩⟩ :=
    Subtype.ext hv
  rw [← this, Homeomorph.symm_apply_apply]

omit [T2Space M] in
theorem BaseData.curve (K : Neighborhood E M) (P : BaseData K F B) {x y : M} (h : K.collapseRel.r x y) : P.p x = P.p y := by
  rcases h with rfl | ⟨⟨l, rfl⟩, ⟨l', rfl⟩⟩
  · rfl
  · show P.p (K.j _) = P.p (K.j _)
    rw [P.value K, P.value K]
    rfl

/-- The base map of the contracted space. -/
def collapsedBaseMap (K : Neighborhood E M) (P : BaseData K F B) : Collapse K → B :=
  Quotient.lift P.p (fun _ _ h => P.curve K h)

omit [T2Space M] in
theorem continuous_collapsedBaseMap (K : Neighborhood E M) (P : BaseData K F B) : Continuous (collapsedBaseMap K P) := by
  let := K.atlas.charts
  let := P.atlas.charts
  exact Continuous.quotient_lift (P.holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 P.p).continuous _

theorem collapsedBaseMap_chart (K : Neighborhood E M) (P : BaseData K F B) (A : nodeBall K.radius) :
    collapsedBaseMap K P ((collapseNodeChart K).symm A).val = (P.q.symm ⟨nodeHeight A.val, P.heightRange A⟩).val := by
  obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K A.val A.property
  have e : ((collapseNodeChart K).symm A).val = collapse K (K.j y) := hyc
  rw [e]
  show P.p (K.j y) = _
  rw [P.value K]
  congr 2
  exact Subtype.ext (congrArg nodeHeight hy)

/-- A holomorphic function on an open subset of `ℂ` is the restriction of a function holomorphic on it. -/
theorem holomorphic_opens_extend (U : TopologicalSpace.Opens ℂ) (φ : U → ℂ)
    (hφ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 φ) :
    ∃ φ' : ℂ → ℂ, ContDiffOn ℂ 1 φ' U ∧ ∀ w : U, φ' w = φ w := by
  classical
  refine ⟨fun w => if h : w ∈ U then φ ⟨w, h⟩ else 0, fun w hw => ?_, fun w => dif_pos w.property⟩
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun z : U => (fun w => if h : w ∈ U then φ ⟨w, h⟩ else 0) z.val) ⟨w, hw⟩ := by
    have : (fun z : U => (fun w => if h : w ∈ U then φ ⟨w, h⟩ else 0) z.val) = φ := funext fun z => dif_pos z.property
    rw [this]; exact hφ _
  have h2 := (contMDiffAt_subtype_iff (U := U) (f := fun w => if h : w ∈ U then φ ⟨w, h⟩ else 0)
    (x := ⟨w, hw⟩)).1 h1
  exact (contMDiffAt_iff_contDiffAt.1 h2).contDiffWithinAt

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : Type} [TopologicalSpace B]

theorem collapsedBase_pullback (K : Neighborhood E M) (P : BaseData K F B) (W : TopologicalSpace.Opens B)
    (h : letI := P.atlas.charts; ContMDiffMap 𝓘(ℂ, F) 𝓘(ℂ, ℂ) W ℂ ∞) :
    ∃ t : collapseSectionRing K ⟨collapsedBaseMap K P ⁻¹' W, W.isOpen.preimage (continuous_collapsedBaseMap K P)⟩,
      ∀ z hz, collapseSectionValue K _ t ⟨z, hz⟩ = h ⟨collapsedBaseMap K P z, hz⟩ := by
  classical
  let := K.atlas.charts
  let := P.atlas.charts
  have := K.atlas.manifold
  have := P.atlas.manifold
  let Q : TopologicalSpace.Opens (Collapse K) := ⟨collapsedBaseMap K P ⁻¹' W, W.isOpen.preimage (continuous_collapsedBaseMap K P)⟩
  let U : TopologicalSpace.Opens ℂ := ⟨{w | ∃ hw : w ∈ P.range, (P.q.symm ⟨w, hw⟩).val ∈ W}, by
    have : {w | ∃ hw : w ∈ P.range, (P.q.symm ⟨w, hw⟩).val ∈ W} =
        Subtype.val '' ((fun w : P.range => (P.q.symm w).val) ⁻¹' (W : Set B)) := by
      ext w
      constructor
      · rintro ⟨hw, h'⟩; exact ⟨⟨w, hw⟩, h', rfl⟩
      · rintro ⟨w', hw', rfl⟩; exact ⟨w'.property, hw'⟩
    rw [this]
    exact P.range.isOpen.isOpenMap_subtype_val _ (W.isOpen.preimage
      (continuous_subtype_val.comp P.q.symm.continuous))⟩
  have hUr : U ≤ P.range := fun _ hw => hw.1
  let φ : U → ℂ := fun w => h ⟨(P.q.symm ⟨w.val, w.property.1⟩).val, w.property.2⟩
  have hφ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 φ := by
    have hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) 1 P.q.symm := P.biholomorphic.2
    have hin : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) 1
        (fun w : U => (⟨(P.q.symm ⟨w.val, w.property.1⟩).val, w.property.2⟩ : W)) := by
      refine (ComplexManifold.holomorphic_into_open_iff W _).2 ?_
      have e : (Subtype.val ∘ fun w : U => (⟨(P.q.symm ⟨w.val, w.property.1⟩).val, w.property.2⟩ : W)) =
          Subtype.val ∘ P.q.symm ∘ TopologicalSpace.Opens.inclusion hUr := rfl
      rw [e]
      exact contMDiff_subtype_val.comp (hq.comp (contMDiff_inclusion hUr))
    exact (h.contMDiff.of_le (by exact_mod_cast le_top)).comp hin
  obtain ⟨φ', hφ'c, hφ'v⟩ := holomorphic_opens_extend U φ hφ
  have hfmem : ∀ A : collapseNodeOpen K Q, nodeHeight A.val ∈ U := fun A => by
    have h1 := collapsedBaseMap_chart K P ⟨A.val, A.property.1⟩
    have h2 : collapsedBaseMap K P ((collapseNodeChart K).symm ⟨A.val, A.property.1⟩).val ∈ W := A.property.2
    rw [h1] at h2
    exact ⟨P.heightRange ⟨A.val, A.property.1⟩, h2⟩
  let f : collapseNodeOpen K Q → ℂ := fun A => φ' (nodeHeight A.val)
  have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K Q) := by
    intro A
    have hpoly : Continuous (fun M' : Mat => M' 0 0 * M' 1 1) := by fun_prop
    refine ⟨(fun M' : Mat => M' 0 0 * M' 1 1) ⁻¹' (U : Set ℂ), U.isOpen.preimage hpoly, hfmem A,
      φ' ∘ (fun M' : Mat => M' 0 0 * M' 1 1), ?_, fun y _ => rfl⟩
    have hpd : ContDiff ℂ 1 (fun M' : Mat => M' 0 0 * M' 1 1) :=
      ((contDiff_entry 0 0).mul (contDiff_entry 1 1)).of_le le_top
    exact hφ'c.comp hpd.contDiffOn (fun _ h => h)
  let g : collapseExteriorOpen K Q → ℂ := fun x => h ⟨P.p x.val, x.property.2⟩
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g := by
    have hin : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun x : collapseExteriorOpen K Q => (⟨P.p x.val, x.property.2⟩ : W)) := by
      refine (ComplexManifold.holomorphic_into_open_iff W _).2 ?_
      exact (P.holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 P.p).comp contMDiff_subtype_val
    exact (h.contMDiff.of_le (by exact_mod_cast le_top)).comp hin
  have hcompat : ∀ x : openDisc false K.radius, ∀ hx : K.j x ∈ collapseExteriorOpen K Q,
      f ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩ = g ⟨K.j x, hx⟩ := by
    intro x hx
    refine (hφ'v ⟨_, hfmem ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩⟩).trans ?_
    exact congrArg h (Subtype.ext (P.value K x).symm)
  refine ⟨⟨(f, g), hf, hg, hcompat⟩, fun z hz => ?_⟩
  by_cases hn : z ∈ nodeChartDomain K
  · refine (collapseSectionValue_node K Q _ ⟨z, hz⟩ hn).trans ?_
    refine (hφ'v ⟨_, hfmem ⟨_, chart_mem_collapseNodeOpen K Q ⟨z, hz⟩ hn⟩⟩).trans ?_
    apply congrArg h
    apply Subtype.ext
    show (P.q.symm ⟨nodeHeight (collapseNodeChart K ⟨z, hn⟩).val, _⟩).val = collapsedBaseMap K P z
    have := collapsedBaseMap_chart K P (collapseNodeChart K ⟨z, hn⟩)
    rw [Homeomorph.symm_apply_apply] at this
    exact this.symm
  · have hz' := mem_collapseExterior_of_not_mem K hn
    refine (collapseSectionValue_exterior K Q _ ⟨z, hz⟩ hz').trans ?_
    apply congrArg h
    apply Subtype.ext
    show P.p ((exteriorHomeomorph K).symm ⟨z, hz'⟩).val = collapsedBaseMap K P z
    have hc : collapse K ((exteriorHomeomorph K).symm ⟨z, hz'⟩).val = z := by
      rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]
    conv_rhs => rw [← hc]
    rfl

/-- The base map of the contracted space is holomorphic. -/
def collapsedBase (K : Neighborhood E M) (P : BaseData K F B) :
    ReducedAnalytic.EvaluatedMap (collapseEvaluated K) (ReducedAnalytic.manifoldEvaluated P.atlas) :=
  EvaluatedMap.ofModels (collapseModel K) (manifoldModel P.atlas)
    (TopCat.ofHom ⟨collapsedBaseMap K P, continuous_collapsedBaseMap K P⟩)
    (fun W h => by
      obtain ⟨t, ht⟩ := collapsedBase_pullback K P W h
      exact ⟨t, funext fun z => ht z.val z.property⟩)
    (fun y a ha => by
      let := P.atlas.charts
      exact (smoothSheafCommRing.isUnit_stalk_iff 𝓘(ℂ, F) a).2 fun hk => ha (RingHom.mem_ker.1 hk))

theorem collapsedBase_local (K : Neighborhood E M) (P : BaseData K F B) (A : nodeBall K.radius) :
    (collapsedBase K P).map.base ((collapseNodeChart K).symm A).val = (P.q.symm ⟨nodeHeight A.val,P.heightRange A⟩).val :=
  collapsedBaseMap_chart K P A

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : Type} [TopologicalSpace B]

theorem collapsedBase_square (K : Neighborhood E M) (P : BaseData K F B) :
    (collapsedBase K P).map.base ∘ collapse K = P.p := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem oppositeReconstruction_bihol (K : Neighborhood E M) (R : Radii K.radius) :
    Bihol (oppositeAnnularAtlas K R).charts (oppositeAtlas K).charts (oppositeReconstruction K R) := by
  let H := oppositeReconstruction K R
  let _ := (oppositeAtlas K).charts
  have := (oppositeAtlas K).manifold
  change Bihol (ManifoldAtlasTransport.chartedSpace (H := E) H.symm) (oppositeAtlas K).charts H
  let _ := ManifoldAtlasTransport.chartedSpace (H := E) H.symm
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := E) H.symm
  exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm, he, Homeomorph.symm_symm] using e.symm.contMDiff,
    by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph, he] using e.contMDiff⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : Type} [TopologicalSpace B]

attribute [local instance] matSelfCharted

/-- The base map of the flop. -/
def oppositeBase (K : Neighborhood E M) (P : BaseData K F B) : Opposite K → B := (collapsedBase K P).map.base ∘ oppositeCollapse K

/-- The base map of the flopped filling. -/
def annularOppositeBase (K : Neighborhood E M) (R : Radii K.radius) (P : BaseData K F B) : AnnularFilling true K R → B :=
  oppositeBase K P ∘ oppositeReconstruction K R

theorem oppositeBase_inr (K : Neighborhood E M) (P : BaseData K F B) (y : openDisc true K.radius) :
    oppositeBase K P (oppositeInr K y) =
      (P.q.symm ⟨nodeHeight (rowProjection y.val), P.heightRange ⟨rowProjection y.val, y.property⟩⟩).val :=
  collapsedBaseMap_chart K P ⟨rowProjection y.val, y.property⟩

theorem oppositeBase_hol (K : Neighborhood E M) (P : BaseData K F B) :
    Hol (oppositeAtlas K).charts P.atlas.charts (oppositeBase K P) := by
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  let := P.atlas.charts
  have := K.atlas.manifold
  have := (rowDiscAtlas K).manifold
  have := P.atlas.manifold
  let := (oppositeAtlas K).charts
  show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (oppositeBase K P)
  refine (ComplexManifold.holomorphic_glue_iff (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)
    (opposite_overlap K) (oppositeBase K P)).2 ⟨?_, ?_⟩
  · exact (P.holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 P.p).comp contMDiff_subtype_val
  · have e : oppositeBase K P ∘ Glue.inr (oppositeAttach K) (oppositeInclude K) =
        fun y => (P.q.symm ⟨nodeHeight (rowProjection y.val), P.heightRange ⟨rowProjection y.val, y.property⟩⟩).val :=
      funext fun y => oppositeBase_inr K P y
    rw [e]
    have hO : Hol (openDiscAtlas true K.radius).charts P.atlas.charts
        (fun y : openDisc true K.radius =>
          (P.q.symm ⟨nodeHeight (rowProjection y.val), P.heightRange ⟨rowProjection y.val, y.property⟩⟩).val) := by
      let := (openDiscAtlas true K.radius).charts
      let := rowAtlas.charts
      have := rowAtlas.manifold
      have hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) 1 P.q.symm := P.biholomorphic.2
      have hh : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1
          (fun y : openDisc true K.radius => (⟨nodeHeight (rowProjection y.val),
            P.heightRange ⟨rowProjection y.val, y.property⟩⟩ : P.range)) := by
        refine (ComplexManifold.holomorphic_into_open_iff P.range _).2 ?_
        have hpd : ContDiff ℂ 1 (fun M' : Mat => M' 0 0 * M' 1 1) :=
          ((contDiff_entry 0 0).mul (contDiff_entry 1 1)).of_le le_top
        exact hpd.contMDiff.comp ((incidence_matrix_holomorphic true).comp contMDiff_subtype_val)
      exact contMDiff_subtype_val.comp (hq.comp hh)
    have h2 := hol_comp (f := id) (rowDiscAtlas K).charts (openDiscAtlas true K.radius).charts P.atlas.charts
      (rowDisc_hol_orig K) hO
    exact h2

theorem oppositeBase_spec (K : Neighborhood E M) (R : Radii K.radius) (P : BaseData K F B) :
    Hol (oppositeAtlas K).charts P.atlas.charts (oppositeBase K P) ∧
    Hol (oppositeAnnularAtlas K R).charts P.atlas.charts (annularOppositeBase K R P) ∧
    (∀ x, oppositeBase K P (oppositeInl K x) = P.p x.val) ∧
    (∀ y, oppositeBase K P (oppositeInr K y) =
      (P.q.symm ⟨nodeHeight (rowProjection y.val),P.heightRange ⟨rowProjection y.val, y.property⟩⟩).val) ∧
    (∀ x, annularOppositeBase K R P (annularInl true K R x) = P.p x.val) ∧
    ∀ y, annularOppositeBase K R P (annularInr true K R y) =
      (P.q.symm ⟨nodeHeight (rowProjection y.val),P.heightRange ⟨rowProjection y.val, lt_trans y.property R.b_ε⟩⟩).val :=
  ⟨oppositeBase_hol K P, hol_comp _ _ _ (oppositeReconstruction_bihol K R).1 (oppositeBase_hol K P),
    fun _ => rfl, oppositeBase_inr K P, fun _ => rfl, fun y => oppositeBase_inr K P ⟨y.val, _⟩⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
variable {K₁ : Neighborhood E₁ M₁} {K₂ : Neighborhood E₂ M₂} {R₁ : Radii K₁.radius} {R₂ : Radii K₂.radius}

/-- An identification of two conifold neighbourhoods with radii: a biholomorphism of the spaces,
an automorphism of the node fixing `0` and biholomorphisms of the resolutions over it, compatible
with the radii and with the disc bundles. -/
structure NeighborhoodEquiv (K₁ : Neighborhood E₁ M₁) (K₂ : Neighborhood E₂ M₂)
    (R₁ : Radii K₁.radius) (R₂ : Radii K₂.radius) where
  f : M₁ ≃ₜ M₂
  holomorphic : Bihol K₁.atlas.charts K₂.atlas.charts f
  node : ReducedAnalytic.EvaluatedIso nodeEvaluated nodeEvaluated
  column : ColumnIncidence ≃ₜ ColumnIncidence
  row : RowIncidence ≃ₜ RowIncidence
  column_holomorphic : Bihol columnAtlas.charts columnAtlas.charts column
  row_holomorphic : Bihol rowAtlas.charts rowAtlas.charts row
  node_zero : node.iso.hom.base ⟨0,by simp⟩ = ⟨0,by simp⟩
  column_square : ∀ x, columnProjection (column x) = node.iso.hom.base (columnProjection x)
  row_square : ∀ x, rowProjection (row x) = node.iso.hom.base (rowProjection x)
  balls : ∀ r s : ℝ, (r,s) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)) →
    node.iso.hom.base '' (nodeBall r : Set Node) = (nodeBall s : Set Node) ∧
    node.iso.hom.base '' {A : Node | ‖A.val‖ ≤ r} = {A : Node | ‖A.val‖ ≤ s}
  neighborhood_square : ∀ x : openDisc false K₁.radius, ∃ hx : column x.val ∈ openDisc false K₂.radius,
    f (K₁.j x) = K₂.j ⟨column x.val,hx⟩

namespace NeighborhoodEquiv

set_option linter.unusedSectionVars false

variable (V : NeighborhoodEquiv K₁ K₂ R₁ R₂)

/-- The node automorphism on points. -/
def nodeMap : Node ≃ₜ Node := V.node.homeo

theorem nodeMap_apply (A : Node) : V.nodeMap A = V.node.iso.hom.base A := rfl

theorem nodeMap_ne (A : Node) (hA : A.val ≠ 0) : (V.nodeMap A).val ≠ 0 := by
  intro h
  apply hA
  have : V.nodeMap A = V.nodeMap ⟨0, by simp⟩ := by
    rw [nodeMap_apply, nodeMap_apply, V.node_zero]; exact Subtype.ext h
  exact congrArg Subtype.val (V.nodeMap.injective this)

theorem ball_iff {r s : ℝ} (h : (r,s) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)))
    (A : Node) : ‖A.val‖ < r ↔ ‖(V.nodeMap A).val‖ < s := by
  have he := (V.balls r s h).1
  constructor
  · intro hA
    have : V.node.iso.hom.base A ∈ V.node.iso.hom.base '' (nodeBall r : Set Node) := ⟨A, hA, rfl⟩
    rw [he] at this; exact this
  · intro hA
    have : V.nodeMap A ∈ (nodeBall s : Set Node) := hA
    rw [← he] at this
    obtain ⟨A', hA', hAA'⟩ := this
    rw [← V.nodeMap.injective hAA']; exact hA'

theorem closedBall_iff {r s : ℝ} (h : (r,s) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)))
    (A : Node) : ‖A.val‖ ≤ r ↔ ‖(V.nodeMap A).val‖ ≤ s := by
  have he := (V.balls r s h).2
  constructor
  · intro hA
    have : V.node.iso.hom.base A ∈ V.node.iso.hom.base '' {A : Node | ‖A.val‖ ≤ r} := ⟨A, hA, rfl⟩
    rw [he] at this; exact this
  · intro hA
    have : V.nodeMap A ∈ {A : Node | ‖A.val‖ ≤ s} := hA
    rw [← he] at this
    obtain ⟨A', hA', hAA'⟩ := this
    rw [← V.nodeMap.injective hAA']; exact hA'

theorem mem_radius : (K₁.radius, K₂.radius) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)) :=
  Or.inl rfl

theorem mem_a : (R₁.a, R₂.a) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)) :=
  Or.inr (Or.inl rfl)

theorem mem_r : (R₁.r, R₂.r) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)) :=
  Or.inr (Or.inr (Or.inl rfl))

theorem mem_b : (R₁.b, R₂.b) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)) :=
  Or.inr (Or.inr (Or.inr rfl))

theorem annulus_mem (A : nodeAnnulus R₁.a R₁.b) : V.node.iso.hom.base A.val ∈ nodeAnnulus R₂.a R₂.b :=
  ⟨lt_of_not_ge fun h => absurd A.property.1 (not_lt.2 ((V.closedBall_iff mem_a A.val).2 h)),
    (V.ball_iff mem_b A.val).1 A.property.2⟩

theorem column_lift (A : Node) (hA : A.val ≠ 0) :
    V.column (incidenceInverse false A hA) = incidenceInverse false (V.nodeMap A) (V.nodeMap_ne A hA) := by
  refine incidence_eq_of_projection false ?_ ?_
  · show (columnProjection (V.column _)).val = (incidenceProjection false (incidenceInverse false _ _)).val
    rw [V.column_square, incidenceInverse_projection]
    show (V.node.iso.hom.base (incidenceProjection false (incidenceInverse false A hA))).val = _
    rw [incidenceInverse_projection]; rfl
  · show (columnProjection (V.column _)).val ≠ 0
    rw [V.column_square]
    show (V.node.iso.hom.base (incidenceProjection false (incidenceInverse false A hA))).val ≠ 0
    rw [incidenceInverse_projection]; exact V.nodeMap_ne A hA

end NeighborhoodEquiv

theorem attaching_natural (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) (A : nodeAnnulus R₁.a R₁.b) :
    V.f (attachingMap K₁ R₁ A) = attachingMap K₂ R₂ ⟨V.node.iso.hom.base A.val,V.annulus_mem A⟩ := by
  obtain ⟨hx, hfx⟩ := V.neighborhood_square ⟨incidenceInverse false A.val (nodeAnnulus_ne_zero R₁.positive A),
    attaching_mem_disc K₁ R₁ A⟩
  show V.f (K₁.j _) = K₂.j _
  rw [hfx]
  congr 1
  apply Subtype.ext
  exact V.column_lift A.val _

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
variable {K₁ : Neighborhood E₁ M₁} {K₂ : Neighborhood E₂ M₂} {R₁ : Radii K₁.radius} {R₂ : Radii K₂.radius}

namespace NeighborhoodEquiv

set_option linter.unusedSectionVars false

variable (V : NeighborhoodEquiv K₁ K₂ R₁ R₂)

theorem nodeMap_zero_iff (A : Node) : (V.nodeMap A).val = 0 ↔ A.val = 0 := by
  constructor
  · intro h
    by_contra hA
    exact V.nodeMap_ne A hA h
  · intro h
    have : A = ⟨0, by simp⟩ := Subtype.ext h
    rw [this, nodeMap_apply, V.node_zero]

theorem column_zero_iff (c : ColumnIncidence) :
    (columnProjection (V.column c)).val = 0 ↔ (columnProjection c).val = 0 := by
  rw [V.column_square]; exact V.nodeMap_zero_iff _

theorem column_norm_lt (c : ColumnIncidence) {r s : ℝ}
    (h : (r,s) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ))) :
    incidenceNorm false c < r ↔ incidenceNorm false (V.column c) < s := by
  show ‖(columnProjection c).val‖ < r ↔ ‖(columnProjection (V.column c)).val‖ < s
  rw [V.column_square]; exact V.ball_iff h _

theorem row_norm_lt (c : RowIncidence) {r s : ℝ}
    (h : (r,s) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ))) :
    incidenceNorm true c < r ↔ incidenceNorm true (V.row c) < s := by
  show ‖(rowProjection c).val‖ < r ↔ ‖(rowProjection (V.row c)).val‖ < s
  rw [V.row_square]; exact V.ball_iff h _

theorem symm_square (y : openDisc false K₂.radius) :
    ∃ hy : V.column.symm y.val ∈ openDisc false K₁.radius, V.f.symm (K₂.j y) = K₁.j ⟨V.column.symm y.val, hy⟩ := by
  have hy : V.column.symm y.val ∈ openDisc false K₁.radius := by
    show incidenceNorm false _ < K₁.radius
    rw [V.column_norm_lt _ mem_radius, Homeomorph.apply_symm_apply]; exact y.property
  refine ⟨hy, ?_⟩
  obtain ⟨hx, hfx⟩ := V.neighborhood_square ⟨_, hy⟩
  rw [V.f.symm_apply_eq, hfx]
  congr 1
  exact Subtype.ext (V.column.apply_symm_apply y.val).symm

theorem f_curve (x : M₁) : V.f x ∈ K₂.curve ↔ x ∈ K₁.curve := by
  constructor
  · rintro ⟨l, hl⟩
    have e := V.symm_square ⟨columnZero l, columnZero_mem_openDisc K₂.positive l⟩
    obtain ⟨hy, hfy⟩ := e
    have hx : x = K₁.j ⟨V.column.symm (columnZero l), hy⟩ := by
      rw [← hfy]; exact (V.f.symm_apply_eq.2 hl).symm
    rw [hx]
    refine (K₁.j_mem_curve_iff _).2 ?_
    have h0 : (columnProjection (V.column (V.column.symm (columnZero l)))).val = 0 := by
      rw [Homeomorph.apply_symm_apply]; rfl
    exact (V.column_zero_iff _).1 h0
  · rintro ⟨l, rfl⟩
    obtain ⟨hx, hfx⟩ := V.neighborhood_square ⟨columnZero l, columnZero_mem_openDisc K₁.positive l⟩
    show V.f (K₁.j _) ∈ K₂.curve
    rw [hfx]
    exact (K₂.j_mem_curve_iff _).2 ((V.column_zero_iff _).2 rfl)

/-- The contracted spaces are homeomorphic. -/
def collapseHomeo : Collapse K₁ ≃ₜ Collapse K₂ where
  toFun := Quotient.lift (fun x => collapse K₂ (V.f x)) fun x y h => by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact (collapse_equations K₂ _ _).1.2 (Or.inr ⟨(V.f_curve x).2 hx, (V.f_curve y).2 hy⟩)
  invFun := Quotient.lift (fun y => collapse K₁ (V.f.symm y)) fun x y h => by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · refine (collapse_equations K₁ _ _).1.2 (Or.inr ⟨?_, ?_⟩)
      · rw [← V.f_curve, Homeomorph.apply_symm_apply]; exact hx
      · rw [← V.f_curve, Homeomorph.apply_symm_apply]; exact hy
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => show collapse K₁ (V.f.symm (V.f x)) = collapse K₁ x; rw [Homeomorph.symm_apply_apply]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h y => show collapse K₂ (V.f (V.f.symm y)) = collapse K₂ y; rw [Homeomorph.apply_symm_apply]
  continuous_toFun := Continuous.quotient_lift ((continuous_collapse K₂).comp V.f.continuous) _
  continuous_invFun := Continuous.quotient_lift ((continuous_collapse K₁).comp V.f.symm.continuous) _

theorem collapseHomeo_collapse (x : M₁) : V.collapseHomeo (collapse K₁ x) = collapse K₂ (V.f x) := rfl

theorem collapseHomeo_chart (A : nodeBall K₁.radius) :
    V.collapseHomeo ((collapseNodeChart K₁).symm A).val =
      ((collapseNodeChart K₂).symm ⟨V.node.iso.hom.base A.val, (V.ball_iff mem_radius A.val).1 A.property⟩).val := by
  obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K₁ A.val A.property
  have e : ((collapseNodeChart K₁).symm A).val = collapse K₁ (K₁.j y) := hyc
  rw [e, collapseHomeo_collapse]
  obtain ⟨hx, hfx⟩ := V.neighborhood_square y
  rw [hfx]
  have := collapseNodeChart_symm_projection K₂ ⟨V.column y.val, hx⟩
  refine (congrArg Subtype.val this).symm.trans ?_
  congr 2
  apply Subtype.ext
  show columnProjection (V.column y.val) = V.node.iso.hom.base A.val
  rw [V.column_square, hy]

end NeighborhoodEquiv

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
variable {K₁ : Neighborhood E₁ M₁} {K₂ : Neighborhood E₂ M₂} {R₁ : Radii K₁.radius} {R₂ : Radii K₂.radius}

namespace NeighborhoodEquiv

set_option linter.unusedSectionVars false

variable (V : NeighborhoodEquiv K₁ K₂ R₁ R₂)

/-- The inverse identification. -/
def symm : NeighborhoodEquiv K₂ K₁ R₂ R₁ where
  f := V.f.symm
  holomorphic := Bihol.symm _ _ V.holomorphic
  node := V.node.symm
  column := V.column.symm
  row := V.row.symm
  column_holomorphic := Bihol.symm _ _ V.column_holomorphic
  row_holomorphic := Bihol.symm _ _ V.row_holomorphic
  node_zero := by
    show V.nodeMap.symm ⟨0, by simp⟩ = ⟨0, by simp⟩
    rw [Homeomorph.symm_apply_eq]; exact V.node_zero.symm
  column_square x := by
    show columnProjection (V.column.symm x) = V.nodeMap.symm (columnProjection x)
    rw [Homeomorph.eq_symm_apply, nodeMap_apply, ← V.column_square, Homeomorph.apply_symm_apply]
  row_square x := by
    show rowProjection (V.row.symm x) = V.nodeMap.symm (rowProjection x)
    rw [Homeomorph.eq_symm_apply, nodeMap_apply, ← V.row_square, Homeomorph.apply_symm_apply]
  balls r s h := by
    have h' : (s, r) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_radius
      · exact mem_a
      · exact mem_r
      · exact mem_b
    refine ⟨?_, ?_⟩
    · show V.nodeMap.symm '' _ = _
      ext A
      constructor
      · rintro ⟨B, hB, rfl⟩
        exact (V.ball_iff h' _).2 (by rw [Homeomorph.apply_symm_apply]; exact hB)
      · intro hA
        exact ⟨V.nodeMap A, (V.ball_iff h' A).1 hA, V.nodeMap.symm_apply_apply A⟩
    · show V.nodeMap.symm '' _ = _
      ext A
      constructor
      · rintro ⟨B, hB, rfl⟩
        exact (V.closedBall_iff h' _).2 (by rw [Homeomorph.apply_symm_apply]; exact hB)
      · intro hA
        exact ⟨V.nodeMap A, (V.closedBall_iff h' A).1 hA, V.nodeMap.symm_apply_apply A⟩
  neighborhood_square y := V.symm_square y

theorem symm_collapseHomeo (z : Collapse K₂) : V.symm.collapseHomeo z = V.collapseHomeo.symm z := rfl

theorem collapseHomeo_symm_apply (z : Collapse K₂) : V.collapseHomeo (V.collapseHomeo.symm z) = z :=
  V.collapseHomeo.apply_symm_apply z

/-- Sections of the second contracted space pull back to the first. -/
theorem collapse_pullback (W : TopologicalSpace.Opens (Collapse K₂)) (s : collapseSectionRing K₂ W) :
    ∃ t : collapseSectionRing K₁ ⟨V.collapseHomeo ⁻¹' W, W.isOpen.preimage V.collapseHomeo.continuous⟩,
      ∀ z hz, collapseSectionValue K₁ _ t ⟨z, hz⟩ = collapseSectionValue K₂ W s ⟨V.collapseHomeo z, hz⟩ := by
  let := K₁.atlas.charts
  let := K₂.atlas.charts
  have := K₁.atlas.manifold
  have := K₂.atlas.manifold
  let Q : TopologicalSpace.Opens (Collapse K₁) := ⟨V.collapseHomeo ⁻¹' W, W.isOpen.preimage V.collapseHomeo.continuous⟩
  let Y : Opens nodeEvaluated.Space := collapseNodeOpen K₂ W
  let s₁ : sectionRing {A : Mat | A.det = 0} Y := ⟨s.val.1, s.property.1⟩
  let σ : sectionRing {A : Mat | A.det = 0} ((Opens.map V.node.iso.hom.base).obj Y) := V.node.iso.hom.c.app (op Y) s₁
  have hσ := V.node.model_hom (subsetModel _) (subsetModel _) Y s₁
  have hle : collapseNodeOpen K₁ Q ≤ (Opens.map V.node.iso.hom.base).obj Y := fun A hA => by
    refine ⟨(V.ball_iff mem_radius A).1 hA.1, ?_⟩
    have := hA.2
    show _ ∈ W
    rw [← V.collapseHomeo_chart ⟨A, hA.1⟩]; exact this
  have hmem2 : ∀ A : collapseNodeOpen K₁ Q, V.node.iso.hom.base A.val ∈ collapseNodeOpen K₂ W :=
    fun A => hle A.property
  let f : collapseNodeOpen K₁ Q → ℂ := fun A => σ.val ⟨A.val, hle A.property⟩
  have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K₁ Q) :=
    locallyExtendible_restrict _ hle σ.property
  have hfv : ∀ A : collapseNodeOpen K₁ Q, f A = s.val.1 ⟨V.node.iso.hom.base A.val, hmem2 A⟩ :=
    fun A => congrFun hσ ⟨A.val, hle A.property⟩
  have hext : ∀ x : collapseExteriorOpen K₁ Q, V.f x.val ∈ collapseExteriorOpen K₂ W := fun x =>
    ⟨fun h => x.property.1 ((V.f_curve x.val).1 h), x.property.2⟩
  let g : collapseExteriorOpen K₁ Q → ℂ := fun x => s.val.2 ⟨V.f x.val, hext x⟩
  have hg : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, ℂ) 1 g := by
    have hin : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) 1 (fun x : collapseExteriorOpen K₁ Q => (⟨V.f x.val, hext x⟩ :
        collapseExteriorOpen K₂ W)) := by
      refine (ComplexManifold.holomorphic_into_open_iff _ _).2 ?_
      exact (V.holomorphic.1 : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) 1 V.f).comp contMDiff_subtype_val
    exact (s.property.2.1 : ContMDiff 𝓘(ℂ, E₂) 𝓘(ℂ, ℂ) 1 s.val.2).comp hin
  have hcompat : ∀ x : openDisc false K₁.radius, ∀ hx : K₁.j x ∈ collapseExteriorOpen K₁ Q,
      f ⟨columnProjection x.val, projection_mem_collapseNodeOpen K₁ x hx.2⟩ = g ⟨K₁.j x, hx⟩ := by
    intro x hx
    obtain ⟨hcx, hfx⟩ := V.neighborhood_square x
    have hj2 : K₂.j ⟨V.column x.val, hcx⟩ ∈ collapseExteriorOpen K₂ W := by rw [← hfx]; exact hext ⟨K₁.j x, hx⟩
    refine (hfv _).trans ?_
    have e1 : (⟨V.node.iso.hom.base (columnProjection x.val),
        hmem2 ⟨columnProjection x.val, projection_mem_collapseNodeOpen K₁ x hx.2⟩⟩ :
        collapseNodeOpen K₂ W) = ⟨columnProjection (V.column x.val),
          projection_mem_collapseNodeOpen K₂ ⟨V.column x.val, hcx⟩ hj2.2⟩ :=
      Subtype.ext (V.column_square x.val).symm
    rw [e1, s.property.2.2 ⟨V.column x.val, hcx⟩ hj2]
    exact congrArg s.val.2 (Subtype.ext hfx.symm)
  refine ⟨⟨(f, g), hf, hg, hcompat⟩, fun z hz => ?_⟩
  have hzW : V.collapseHomeo z ∈ W := hz
  by_cases hn : z ∈ nodeChartDomain K₁
  · refine (collapseSectionValue_node K₁ Q _ ⟨z, hz⟩ hn).trans ((hfv _).trans ?_)
    have hHz : V.collapseHomeo z = ((collapseNodeChart K₂).symm ⟨V.node.iso.hom.base (collapseNodeChart K₁ ⟨z, hn⟩).val,
        (V.ball_iff mem_radius _).1 (collapseNodeChart K₁ ⟨z, hn⟩).property⟩).val := by
      rw [← V.collapseHomeo_chart]; rw [Homeomorph.symm_apply_apply]
    rw [collapseSectionValue_congr K₂ W s hHz hzW (hHz ▸ hzW)]
    exact (collapseSectionValue_chartSymm K₂ W s ⟨_, _, hHz ▸ hzW⟩).symm
  · have hz' := mem_collapseExterior_of_not_mem K₁ hn
    refine (collapseSectionValue_exterior K₁ Q _ ⟨z, hz⟩ hz').trans ?_
    let m := ((exteriorHomeomorph K₁).symm ⟨z, hz'⟩).val
    have hm : collapse K₁ m = z := by
      show collapse K₁ ((exteriorHomeomorph K₁).symm ⟨z, hz'⟩).val = z
      rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]
    have hHz : V.collapseHomeo z = collapse K₂ (V.f m) := by rw [← hm]; rfl
    rw [collapseSectionValue_congr K₂ W s hHz hzW (hHz ▸ hzW)]
    exact (collapseSectionValue_off K₂ W s (V.f m) (hext ⟨m, ((exteriorHomeomorph K₁).symm ⟨z, hz'⟩).property,
      by show V.collapseHomeo (collapse K₁ m) ∈ W; rw [hm]; exact hz⟩)).symm

end NeighborhoodEquiv

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
variable {K₁ : Neighborhood E₁ M₁} {K₂ : Neighborhood E₂ M₂} {R₁ : Radii K₁.radius} {R₂ : Radii K₂.radius}

namespace NeighborhoodEquiv

set_option linter.unusedSectionVars false

variable (V : NeighborhoodEquiv K₁ K₂ R₁ R₂)

theorem collapse_hBA (W : Opens (collapseEvaluated K₂).Space) (s : (collapseEvaluated K₂).ringed.presheaf.obj (op W)) :
    ∃ t : (collapseEvaluated K₁).ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo
        (X := (collapseEvaluated K₁).Space) (Y := (collapseEvaluated K₂).Space) V.collapseHomeo).hom).obj W)),
      (collapseModel K₁).val _ t = fun y => (collapseModel K₂).val W s
        ⟨(TopCat.isoOfHomeo (X := (collapseEvaluated K₁).Space) (Y := (collapseEvaluated K₂).Space)
          V.collapseHomeo).hom y.val, y.property⟩ := by
  obtain ⟨t, ht⟩ := V.collapse_pullback W s
  exact ⟨t, funext fun z => ht z.val z.property⟩

theorem collapse_hAB (W : Opens (collapseEvaluated K₂).Space)
    (t : (collapseEvaluated K₁).ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo
        (X := (collapseEvaluated K₁).Space) (Y := (collapseEvaluated K₂).Space) V.collapseHomeo).hom).obj W))) :
    ∃ s : (collapseEvaluated K₂).ringed.presheaf.obj (op W),
      (collapseModel K₁).val _ t = fun y => (collapseModel K₂).val W s
        ⟨(TopCat.isoOfHomeo (X := (collapseEvaluated K₁).Space) (Y := (collapseEvaluated K₂).Space)
          V.collapseHomeo).hom y.val, y.property⟩ := by
  let W' : Opens (Collapse K₂) := W
  let Q : Opens (Collapse K₁) := ⟨V.collapseHomeo ⁻¹' (W' : Set (Collapse K₂)), W'.isOpen.preimage V.collapseHomeo.continuous⟩
  let t' : collapseSectionRing K₁ Q := t
  obtain ⟨s', hs'⟩ := V.symm.collapse_pullback Q t'
  have hle : W' ≤ ⟨V.symm.collapseHomeo ⁻¹' Q, Q.isOpen.preimage V.symm.collapseHomeo.continuous⟩ :=
    fun (z : Collapse K₂) (hz : z ∈ W') =>
      cast (congrArg (· ∈ (W' : Set (Collapse K₂))) (V.collapseHomeo_symm_apply z).symm) hz
  refine ⟨collapseRestriction K₂ hle s', funext fun y => ?_⟩
  have hy : V.collapseHomeo y.val ∈ W' := y.property
  refine Eq.trans ?_ (collapseSectionValue_restrict K₂ hle s' ⟨V.collapseHomeo y.val, hy⟩).symm
  refine Eq.trans ?_ (hs' _ (hle hy)).symm
  exact collapseSectionValue_congr K₁ Q t' (V.collapseHomeo.symm_apply_apply y.val).symm _ _

end NeighborhoodEquiv

/-- The identification of the contracted spaces induced by an identification of neighbourhoods. -/
noncomputable def collapseNaturality (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) : ReducedAnalytic.EvaluatedIso (collapseEvaluated K₁) (collapseEvaluated K₂) :=
  EvaluatedIso.ofModels (collapseModel K₁) (collapseModel K₂) V.collapseHomeo V.collapse_hBA V.collapse_hAB

set_option linter.unusedSectionVars false in
theorem collapseNaturality_spec (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) :
    (∀ x, (collapseNaturality V).iso.hom.base (collapse K₁ x) = collapse K₂ (V.f x)) ∧
    (∀ A : nodeBall K₁.radius,
      (collapseNaturality V).iso.hom.base ((collapseNodeChart K₁).symm A).val =
      ((collapseNodeChart K₂).symm ⟨V.node.iso.hom.base A.val,(V.ball_iff NeighborhoodEquiv.mem_radius A.val).1 A.property⟩).val) ∧
    ∀ η : ReducedAnalytic.EvaluatedIso (collapseEvaluated K₁) (collapseEvaluated K₂),
      (∀ x, η.iso.hom.base (collapse K₁ x) = collapse K₂ (V.f x)) → η.iso = (collapseNaturality V).iso :=
  ⟨fun _ => rfl, V.collapseHomeo_chart, fun η hη => evaluatedIso_ext (collapseModel K₁) (collapseModel K₂) η _ fun z => by
    obtain ⟨x, rfl⟩ := collapse_surjective K₁ z
    exact hη x⟩

end ComplexGeometry.Conifold


namespace ComplexGeometry.Conifold
open CategoryTheory TopologicalSpace ReducedAnalytic
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
variable {K₁ : Neighborhood E₁ M₁} {K₂ : Neighborhood E₂ M₂} {R₁ : Radii K₁.radius} {R₂ : Radii K₂.radius}

namespace NeighborhoodEquiv

set_option linter.unusedSectionVars false

variable (V : NeighborhoodEquiv K₁ K₂ R₁ R₂)

/-- The identification of the exteriors. -/
def exteriorMap : exterior K₁ ≃ₜ exterior K₂ where
  toFun x := ⟨V.f x.val, fun h => x.property ((V.f_curve x.val).1 h)⟩
  invFun y := ⟨V.f.symm y.val, fun h => y.property (by
    have := (V.f_curve (V.f.symm y.val)).2 h
    rwa [Homeomorph.apply_symm_apply] at this)⟩
  left_inv x := Subtype.ext (V.f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (V.f.apply_symm_apply y.val)
  continuous_toFun := (V.f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (V.f.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem symm_exteriorMap (y : exterior K₂) : V.symm.exteriorMap y = V.exteriorMap.symm y := rfl

/-- The identification of the row disc bundles. -/
def rowMap : openDisc true K₁.radius ≃ₜ openDisc true K₂.radius where
  toFun y := ⟨V.row y.val, (V.row_norm_lt y.val mem_radius).1 y.property⟩
  invFun y := ⟨V.row.symm y.val, (V.row_norm_lt _ mem_radius).2 (by
    show incidenceNorm true (V.row (V.row.symm y.val)) < K₂.radius
    rw [Homeomorph.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (V.row.symm_apply_apply x.val)
  right_inv y := Subtype.ext (V.row.apply_symm_apply y.val)
  continuous_toFun := (V.row.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (V.row.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem column_norm_le (c : ColumnIncidence) {r s : ℝ}
    (h : (r,s) ∈ ({(K₁.radius,K₂.radius),(R₁.a,R₂.a),(R₁.r,R₂.r),(R₁.b,R₂.b)} : Set (ℝ × ℝ))) :
    incidenceNorm false c ≤ r ↔ incidenceNorm false (V.column c) ≤ s := by
  show ‖(columnProjection c).val‖ ≤ r ↔ ‖(columnProjection (V.column c)).val‖ ≤ s
  rw [V.column_square]; exact V.closedBall_iff h _

theorem row_punctured (q : puncturedRowDisc K₁) : V.row q.val ∈ puncturedRowDisc K₂ := by
  refine ⟨?_, (V.row_norm_lt q.val mem_radius).1 q.property.2⟩
  show 0 < ‖(rowProjection (V.row q.val)).val‖
  rw [V.row_square]
  exact norm_pos_iff.2 (V.nodeMap_ne _ (puncturedRow_ne K₁ q))

/-- The identification of the punctured row disc bundles. -/
def puncturedMap (q : puncturedRowDisc K₁) : puncturedRowDisc K₂ := ⟨V.row q.val, V.row_punctured q⟩

theorem attach_natural (q : puncturedRowDisc K₁) :
    oppositeAttach K₂ (V.puncturedMap q) = V.exteriorMap (oppositeAttach K₁ q) := by
  apply Subtype.ext
  show K₂.j _ = V.f (K₁.j _)
  obtain ⟨hx, hfx⟩ := V.neighborhood_square ⟨incidenceInverse false (rowProjection q.val) (puncturedRow_ne K₁ q),
    puncturedRow_mem K₁ q⟩
  rw [hfx]
  congr 1
  apply Subtype.ext
  show incidenceInverse false (rowProjection (V.row q.val)) _ = V.column (incidenceInverse false _ _)
  rw [V.column_lift]
  have hinv : ∀ (B C : Node) (_ : B = C) (hB : B.val ≠ 0) (hC : C.val ≠ 0),
      incidenceInverse false B hB = incidenceInverse false C hC := by
    intro B C h _ _; subst h; rfl
  exact hinv _ _ (V.row_square q.val) _ _

theorem include_natural (q : puncturedRowDisc K₁) :
    oppositeInclude K₂ (V.puncturedMap q) = V.rowMap (oppositeInclude K₁ q) := rfl

theorem opposite_compat (q : puncturedRowDisc K₁) :
    oppositeInl K₂ (V.exteriorMap (oppositeAttach K₁ q)) = oppositeInr K₂ (V.rowMap (oppositeInclude K₁ q)) := by
  rw [← V.attach_natural, ← V.include_natural]
  exact Glue.inl_eq_inr _ _ _

/-- The flops are identified, forward direction. -/
def oppositeMap : Opposite K₁ → Opposite K₂ :=
  Glue.lift (fun x => oppositeInl K₂ (V.exteriorMap x)) (fun y => oppositeInr K₂ (V.rowMap y)) V.opposite_compat

theorem oppositeMap_symm_left (z : Opposite K₁) : V.symm.oppositeMap (V.oppositeMap z) = z := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with x | y
    · show oppositeInl K₁ (V.exteriorMap.symm (V.exteriorMap x)) = oppositeInl K₁ x
      rw [Homeomorph.symm_apply_apply]
    · show oppositeInr K₁ (V.symm.rowMap (V.rowMap y)) = oppositeInr K₁ y
      congr 1
      exact Subtype.ext (V.row.symm_apply_apply y.val)

theorem continuous_oppositeMap : Continuous V.oppositeMap :=
  Glue.continuous_lift _ _ _ ((Glue.continuous_inl _ _).comp V.exteriorMap.continuous)
    ((Glue.continuous_inr _ _).comp V.rowMap.continuous)

theorem exteriorMap_hol : Hol (restrictComplexAtlas K₁.atlas (exterior K₁)).charts
    (restrictComplexAtlas K₂.atlas (exterior K₂)).charts V.exteriorMap := by
  let := K₁.atlas.charts
  let := K₂.atlas.charts
  have := K₁.atlas.manifold
  have := K₂.atlas.manifold
  refine (ComplexManifold.holomorphic_into_open_iff _ _).2 ?_
  exact (V.holomorphic.1 : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) 1 V.f).comp contMDiff_subtype_val

theorem rowMap_hol : Hol (rowDiscAtlas K₁).charts (rowDiscAtlas K₂).charts V.rowMap := by
  have h : Hol (openDiscAtlas true K₁.radius).charts (openDiscAtlas true K₂.radius).charts V.rowMap := by
    let := rowAtlas.charts
    have := rowAtlas.manifold
    refine (ComplexManifold.holomorphic_into_open_iff _ _).2 ?_
    exact (V.row_holomorphic.1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 V.row).comp contMDiff_subtype_val
  exact hol_comp _ _ _ (f := id) (g := V.rowMap ∘ id) (rowDisc_hol_orig K₁)
    (hol_comp _ _ _ (f := V.rowMap) (g := id) h (rowDisc_hol_changed K₂))

theorem oppositeMap_hol : Hol (oppositeAtlas K₁).charts (oppositeAtlas K₂).charts V.oppositeMap := by
  let := K₁.atlas.charts
  let := (rowDiscAtlas K₁).charts
  have := K₁.atlas.manifold
  have := (rowDiscAtlas K₁).manifold
  let := (oppositeAtlas K₂).charts
  have := (oppositeAtlas K₂).manifold
  let := K₂.atlas.charts
  let := (rowDiscAtlas K₂).charts
  have hp := opposite_pieces K₂
  exact (ComplexManifold.holomorphic_glue_iff (oppositeAttach_isOpenEmbedding K₁) (oppositeInclude_isOpenEmbedding K₁)
    (opposite_overlap K₁) (Φ := V.oppositeMap)).2 ⟨hol_comp _ _ _ (f := V.exteriorMap) (g := oppositeInl K₂) V.exteriorMap_hol hp.1.contMDiff,
    hol_comp _ _ _ (f := V.rowMap) (g := oppositeInr K₂) V.rowMap_hol hp.2.contMDiff⟩

end NeighborhoodEquiv

/-- The identification of the flops induced by an identification of neighbourhoods. -/
def oppositeNaturality (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) : Opposite K₁ ≃ₜ Opposite K₂ where
  toFun := V.oppositeMap
  invFun := V.symm.oppositeMap
  left_inv := V.oppositeMap_symm_left
  right_inv := V.symm.oppositeMap_symm_left
  continuous_toFun := V.continuous_oppositeMap
  continuous_invFun := V.symm.continuous_oppositeMap

/-- The identification of the flopped fillings. -/
def annularNaturality (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) : AnnularFilling true K₁ R₁ ≃ₜ AnnularFilling true K₂ R₂ :=
  (oppositeReconstruction K₁ R₁).trans ((oppositeNaturality V).trans (oppositeReconstruction K₂ R₂).symm)

namespace NeighborhoodEquiv

set_option linter.unusedSectionVars false

variable (V : NeighborhoodEquiv K₁ K₂ R₁ R₂)

theorem annularExterior_mem (x : annularExterior K₁ R₁) : V.f x.val ∈ annularExterior K₂ R₂ := by
  rintro ⟨c, hc, hcx⟩
  apply x.property
  obtain ⟨hy, hfy⟩ := V.symm_square c
  refine ⟨⟨V.column.symm c.val, hy⟩, ?_, ?_⟩
  · show incidenceNorm false (V.column.symm c.val) ≤ R₁.a
    rw [V.column_norm_le _ mem_a, Homeomorph.apply_symm_apply]; exact hc
  · rw [← hfy, hcx, Homeomorph.symm_apply_apply]

theorem rowDisc_b_mem (y : openDisc true R₁.b) : V.row y.val ∈ openDisc true R₂.b :=
  (V.row_norm_lt y.val mem_b).1 y.property

theorem oppositeCollapse_natural :
    oppositeCollapse K₂ ∘ oppositeNaturality V = V.collapseHomeo ∘ oppositeCollapse K₁ := by
  funext z
  induction z using Quot.ind with
  | mk a =>
    rcases a with x | y
    · rfl
    · show ((collapseNodeChart K₂).symm ⟨rowProjection (V.row y.val), _⟩).val =
        V.collapseHomeo ((collapseNodeChart K₁).symm ⟨rowProjection y.val, y.property⟩).val
      rw [V.collapseHomeo_chart]
      congr 2
      exact Subtype.ext (V.row_square y.val)

end NeighborhoodEquiv

set_option linter.unusedSectionVars false in
theorem oppositeNaturality_spec (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) :
    Bihol (oppositeAtlas K₁).charts (oppositeAtlas K₂).charts (oppositeNaturality V) ∧
    Bihol (oppositeAnnularAtlas K₁ R₁).charts (oppositeAnnularAtlas K₂ R₂).charts (annularNaturality V) ∧
    (∀ x, oppositeNaturality V (oppositeInl K₁ x) = oppositeInl K₂ ⟨V.f x.val,(V.exteriorMap x).property⟩) ∧
    (∀ y, oppositeNaturality V (oppositeInr K₁ y) = oppositeInr K₂ ⟨V.row y.val,(V.rowMap y).property⟩) ∧
    (∀ x, annularNaturality V (annularInl true K₁ R₁ x) = annularInl true K₂ R₂ ⟨V.f x.val,V.annularExterior_mem x⟩) ∧
    (∀ y, annularNaturality V (annularInr true K₁ R₁ y) = annularInr true K₂ R₂ ⟨V.row y.val,V.rowDisc_b_mem y⟩) ∧
    annularOppositeCollapse K₂ R₂ ∘ annularNaturality V = (collapseNaturality V).iso.hom.base ∘ annularOppositeCollapse K₁ R₁ := by
  have hB : Bihol (oppositeAtlas K₁).charts (oppositeAtlas K₂).charts (oppositeNaturality V) :=
    ⟨V.oppositeMap_hol, V.symm.oppositeMap_hol⟩
  refine ⟨hB, Bihol.trans _ _ _ (oppositeReconstruction_bihol K₁ R₁)
      (Bihol.trans _ _ _ hB (Bihol.symm _ _ (oppositeReconstruction_bihol K₂ R₂))),
    fun _ => rfl, fun _ => rfl, fun x => ?_, fun y => ?_, ?_⟩
  · show (oppositeReconstruction K₂ R₂).symm (oppositeInl K₂ _) = _
    rw [Homeomorph.symm_apply_eq]; rfl
  · show (oppositeReconstruction K₂ R₂).symm (oppositeInr K₂ _) = _
    rw [Homeomorph.symm_apply_eq]; rfl
  · funext w
    show oppositeCollapse K₂ ((oppositeReconstruction K₂ R₂) ((oppositeReconstruction K₂ R₂).symm
      (oppositeNaturality V (oppositeReconstruction K₁ R₁ w)))) = V.collapseHomeo (oppositeCollapse K₁ (oppositeReconstruction K₁ R₁ w))
    rw [Homeomorph.apply_symm_apply]
    exact congrFun V.oppositeCollapse_natural _

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem base_naturality {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (P₁ : BaseData K₁ F₁ B₁) (P₂ : BaseData K₂ F₂ B₂)
    (V : NeighborhoodEquiv K₁ K₂ R₁ R₂) (fB : B₁ ≃ₜ B₂)
    (hfB : Bihol P₁.atlas.charts P₂.atlas.charts fB) (hp : P₂.p ∘ V.f = fB ∘ P₁.p) :
    (collapsedBase K₂ P₂).map.base ∘ (collapseNaturality V).iso.hom.base = fB ∘ (collapsedBase K₁ P₁).map.base ∧
    annularOppositeBase K₂ R₂ P₂ ∘ annularNaturality V = fB ∘ annularOppositeBase K₁ R₁ P₁ := by
  have h1 : (collapsedBase K₂ P₂).map.base ∘ (collapseNaturality V).iso.hom.base = fB ∘ (collapsedBase K₁ P₁).map.base := by
    funext z
    obtain ⟨x, rfl⟩ := collapse_surjective K₁ z
    exact congrFun hp x
  refine ⟨h1, ?_⟩
  have h7 := (oppositeNaturality_spec V).2.2.2.2.2.2
  funext w
  show (collapsedBase K₂ P₂).map.base (annularOppositeCollapse K₂ R₂ (annularNaturality V w)) =
    fB ((collapsedBase K₁ P₁).map.base (annularOppositeCollapse K₁ R₁ w))
  rw [show annularOppositeCollapse K₂ R₂ (annularNaturality V w) = _ from congrFun h7 w]
  exact congrFun h1 _

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : Type} [TopologicalSpace B]

/-- Changing the radii of the flopped filling. -/
def changeRadii (K : Neighborhood E M) (R S : Radii K.radius) : AnnularFilling true K R ≃ₜ AnnularFilling true K S :=
  (oppositeReconstruction K R).trans (oppositeReconstruction K S).symm

theorem changeRadii_spec (K : Neighborhood E M) (R S : Radii K.radius) :
    Bihol (oppositeAnnularAtlas K R).charts (oppositeAnnularAtlas K S).charts (changeRadii K R S) ∧
    (changeRadii K R S).symm = changeRadii K S R ∧
    (∀ x : exterior K, changeRadii K R S ((oppositeReconstruction K R).symm (oppositeInl K x)) =
      (oppositeReconstruction K S).symm (oppositeInl K x)) ∧
    (∀ y : openDisc true (min R.b S.b), changeRadii K R S (annularInr true K R ⟨y.val,
        show incidenceNorm true y.val < R.b from lt_of_lt_of_le y.property (min_le_left _ _)⟩) =
      annularInr true K S ⟨y.val,show incidenceNorm true y.val < S.b from lt_of_lt_of_le y.property (min_le_right _ _)⟩) ∧
    annularOppositeCollapse K S ∘ changeRadii K R S = annularOppositeCollapse K R := by
  refine ⟨Bihol.trans _ _ _ (oppositeReconstruction_bihol K R) (Bihol.symm _ _ (oppositeReconstruction_bihol K S)),
    rfl, fun x => ?_, fun y => ?_, ?_⟩
  · show (oppositeReconstruction K S).symm (oppositeReconstruction K R ((oppositeReconstruction K R).symm _)) = _
    rw [Homeomorph.apply_symm_apply]
  · show (oppositeReconstruction K S).symm (oppositeInr K _) = _
    rw [Homeomorph.symm_apply_eq]; rfl
  · funext w
    show oppositeCollapse K (oppositeReconstruction K S ((oppositeReconstruction K S).symm _)) = _
    rw [Homeomorph.apply_symm_apply]; rfl

theorem changeRadii_overBase (K : Neighborhood E M) (R S : Radii K.radius) (P : BaseData K F B) :
    annularOppositeBase K S P ∘ changeRadii K R S = annularOppositeBase K R P := by
  funext w
  show oppositeBase K P (oppositeReconstruction K S ((oppositeReconstruction K S).symm _)) = _
  rw [Homeomorph.apply_symm_apply]; rfl

omit [T2Space M] in
theorem openDisc_inclusion_isOpenEmbedding (row : Bool) {ε r : ℝ} (h : ε ≤ r) :
    IsOpenEmbedding (fun x : openDisc row ε => (⟨x.val, lt_of_lt_of_le x.property h⟩ : openDisc row r)) :=
  Topology.IsOpenEmbedding.of_comp _ (openDisc row r).isOpen.isOpenEmbedding_subtypeVal
    (openDisc row ε).isOpen.isOpenEmbedding_subtypeVal

omit [T2Space M] in
theorem openDisc_inclusion_hol (row : Bool) {ε r : ℝ} (h : ε ≤ r) :
    Hol (openDiscAtlas row ε).charts (openDiscAtlas row r).charts
      (fun x : openDisc row ε => (⟨x.val, lt_of_lt_of_le x.property h⟩ : openDisc row r)) := by
  let := (incidenceAtlas row).charts
  have := incidenceAtlas_manifold row
  exact (ComplexManifold.holomorphic_into_open_iff _ _).2 contMDiff_subtype_val

/-- A conifold neighbourhood restricted to a smaller radius. -/
def restrictNeighborhood (K : Neighborhood E M) (ε : ℝ) (hε : 0 < ε) (hK : ε ≤ K.radius) : Neighborhood E M where
  atlas := K.atlas
  dimension := K.dimension
  radius := ε
  positive := hε
  j := fun x => K.j ⟨x.val,lt_of_lt_of_le x.property hK⟩
  embedding := K.embedding.comp (openDisc_inclusion_isOpenEmbedding false hK)
  holomorphic := hol_comp _ _ _ (openDisc_inclusion_hol false hK) K.holomorphic

set_option linter.unusedSectionVars false

variable (K : Neighborhood E M) (ε : ℝ) (hε : 0 < ε) (hK : ε ≤ K.radius)
local notation "Ksmall" => restrictNeighborhood K ε hε hK

theorem restrictNeighborhood_j (x : openDisc false ε) :
    (Ksmall).j x = K.j ⟨x.val,lt_of_lt_of_le x.property hK⟩ := rfl
theorem restrictNeighborhood_section : (Ksmall).section = K.section := rfl
theorem restrictNeighborhood_curve : (Ksmall).curve = K.curve := rfl
theorem restrictNeighborhood_collapseRel : (Ksmall).collapseRel = K.collapseRel := rfl

omit [T2Space M] in
theorem continuous_quotientMap_id {s t : Setoid M} (h : ∀ a b, s.r a b → t.r a b) :
    Continuous (Quotient.map (sa := s) (sb := t) id h) :=
  Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_id) _

/-- The contraction does not depend on the radius. -/
def shrinkCollapse : Collapse Ksmall ≃ₜ Collapse K where
  toFun := Quotient.map id (fun _ _ h => h)
  invFun := Quotient.map id (fun _ _ h => h)
  left_inv q := by induction q using Quotient.inductionOn with | h x => rfl
  right_inv q := by induction q using Quotient.inductionOn with | h x => rfl
  continuous_toFun := continuous_quotientMap_id _
  continuous_invFun := continuous_quotientMap_id _

theorem shrinkCollapse_value (x : M) : shrinkCollapse K ε hε hK (collapse Ksmall x) = collapse K x := rfl
theorem shrinkCollapse_inverse (x : M) : (shrinkCollapse K ε hε hK).symm (collapse K x) = collapse Ksmall x := rfl
theorem shrinkCollapse_point : shrinkCollapse K ε hε hK (collapsedPoint Ksmall) = collapsedPoint K := rfl

theorem shrinkChart_domain :
    shrinkCollapse K ε hε hK '' (nodeChartDomain Ksmall : Set (Collapse Ksmall)) =
      {z | ∃ hz : z ∈ nodeChartDomain K, (collapseNodeChart K ⟨z,hz⟩).val ∈ nodeBall ε} := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
    let x' : openDisc false K.radius := ⟨x.val, lt_of_lt_of_le x.property hK⟩
    refine ⟨⟨K.j x', ⟨x', rfl⟩, rfl⟩, ?_⟩
    have := collapseNodeChart_value K x'
    show ‖(collapseNodeChart K ⟨collapse K (K.j x'), K.j x', ⟨x', rfl⟩, rfl⟩).val.val‖ < ε
    rw [this]; exact x.property
  · rintro ⟨hz, hzε⟩
    obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K _ (collapseNodeChart K ⟨z, hz⟩).property
    have hz' : z = collapse K (K.j y) := by
      rw [← hyc]; exact (congrArg Subtype.val ((collapseNodeChart K).symm_apply_apply ⟨z, hz⟩)).symm
    have hyε : incidenceNorm false y.val < ε := by
      show ‖(columnProjection y.val).val‖ < ε
      rw [hy]; exact hzε
    refine ⟨collapse Ksmall ((Ksmall).j ⟨y.val, hyε⟩), ⟨_, ⟨⟨y.val, hyε⟩, rfl⟩, rfl⟩, ?_⟩
    rw [hz']; rfl

omit [T2Space M] in
theorem shrinkChart_mem (z : nodeChartDomain Ksmall) : shrinkCollapse K ε hε hK z.val ∈ nodeChartDomain K := by
  obtain ⟨_, ⟨_, ⟨x, rfl⟩, hm⟩⟩ := z
  let x' : openDisc false K.radius := ⟨x.val, lt_of_lt_of_le x.property hK⟩
  refine ⟨K.j x', ⟨x', rfl⟩, ?_⟩
  subst hm
  rfl

/-- The node chart domain of the restricted neighbourhood in that of the neighbourhood. -/
def shrinkChartInclusion : nodeChartDomain Ksmall → nodeChartDomain K :=
  fun z => ⟨shrinkCollapse K ε hε hK z.val,shrinkChart_mem K ε hε hK z⟩

/-- The smaller node ball in the larger. -/
def shrinkNodeBallInclusion : nodeBall ε → nodeBall K.radius :=
  fun A => ⟨A.val,lt_of_lt_of_le A.property hK⟩

theorem shrinkChart_square : collapseNodeChart K ∘ shrinkChartInclusion K ε hε hK =
    shrinkNodeBallInclusion K ε hK ∘ collapseNodeChart Ksmall := by
  funext z
  obtain ⟨_, _, ⟨x, rfl⟩, rfl⟩ := z
  apply Subtype.ext
  let x' : openDisc false K.radius := ⟨x.val, lt_of_lt_of_le x.property hK⟩
  show (collapseNodeChart K ⟨collapse K (K.j x'), K.j x', ⟨x', rfl⟩, rfl⟩).val =
    (collapseNodeChart Ksmall ⟨collapse Ksmall ((Ksmall).j x), (Ksmall).j x, ⟨x, rfl⟩, rfl⟩).val
  rw [collapseNodeChart_value, collapseNodeChart_value]

theorem shrinkAttaching (R : Radii K.radius) (S : Radii ε) (A : Node)
    (hR : A ∈ nodeAnnulus R.a R.b) (hS : A ∈ nodeAnnulus S.a S.b) :
    attachingMap K R ⟨A,hR⟩ = attachingMap Ksmall S ⟨A,hS⟩ := rfl

/-- The exterior does not depend on the radius. -/
def shrinkExterior : exterior Ksmall ≃ₜ exterior K where
  toFun := fun x => ⟨x.val,x.property⟩
  invFun := fun x => ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem shrinkOpposite_compat (q : puncturedRowDisc Ksmall) :
    (fun x : exterior Ksmall => oppositeInl K (shrinkExterior K ε hε hK x)) (oppositeAttach Ksmall q) =
      (fun y : openDisc true ε => oppositeInr K ⟨y.val, lt_of_lt_of_le y.property hK⟩) (oppositeInclude Ksmall q) :=
  Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K)
    (⟨q.val, q.property.1, lt_of_lt_of_le q.property.2 hK⟩ : puncturedRowDisc K)

/-- The flop does not depend on the radius. -/
def shrinkOpposite : Opposite Ksmall ≃ₜ Opposite K :=
  glueHomeomorph (fun x : exterior Ksmall => oppositeInl K (shrinkExterior K ε hε hK x))
    (fun y : openDisc true ε => oppositeInr K ⟨y.val, lt_of_lt_of_le y.property hK⟩)
    (shrinkOpposite_compat K ε hε hK)
    ((Glue.isOpenEmbedding_inl (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).comp
      (shrinkExterior K ε hε hK).isOpenEmbedding)
    ((Glue.isOpenEmbedding_inr (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).comp
      (openDisc_inclusion_isOpenEmbedding true hK))
    (Glue.lift_injective _ _ _
      (fun x x' h => (shrinkExterior K ε hε hK).injective
        ((Glue.isOpenEmbedding_inl (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).injective h))
      (fun y y' h => (openDisc_inclusion_isOpenEmbedding true hK).injective
        ((Glue.isOpenEmbedding_inr (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)).injective h))
      (fun x y hxy => by
        obtain ⟨a, ha1, ha2⟩ := (ComplexManifold.glue_inl_eq_inr_iff (oppositeAttach_isOpenEmbedding K).injective
          (oppositeInclude_isOpenEmbedding K).injective _ _).1 hxy
        have hay : a.val = y.val := congrArg Subtype.val ha2
        let q : puncturedRowDisc Ksmall := ⟨a.val, a.property.1, by
          show incidenceNorm true a.val < ε
          rw [hay]; exact y.property⟩
        exact ⟨q, Subtype.ext (congrArg Subtype.val ha1).symm, Subtype.ext hay.symm⟩))
    (Glue.lift_surjective _ _ _ (by
      refine Set.eq_univ_of_forall fun z => ?_
      rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · by_cases hy : incidenceNorm true y.val < ε
        · exact Or.inr ⟨⟨y.val, hy⟩, rfl⟩
        · let a : puncturedRowDisc K := ⟨y.val, lt_of_lt_of_le hε (not_lt.1 hy), y.property⟩
          exact Or.inl ⟨oppositeAttach K a, Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K) a⟩))

theorem shrinkOpposite_inl (x : exterior Ksmall) :
    shrinkOpposite K ε hε hK (oppositeInl Ksmall x) = oppositeInl K (shrinkExterior K ε hε hK x) := rfl

theorem shrinkOpposite_inr (y : openDisc true ε) :
    shrinkOpposite K ε hε hK (oppositeInr Ksmall y) = oppositeInr K ⟨y.val,lt_of_lt_of_le y.property hK⟩ := rfl

theorem rowDisc_inclusion_hol :
    Hol (rowDiscAtlas Ksmall).charts (rowDiscAtlas K).charts
      (fun x : openDisc true ε => (⟨x.val, lt_of_lt_of_le x.property hK⟩ : openDisc true K.radius)) :=
  hol_comp _ _ _ (f := id) (rowDisc_hol_orig Ksmall)
    (hol_comp _ _ _ (openDisc_inclusion_hol true hK) (rowDisc_hol_changed K))

theorem shrinkOpposite_hol : Hol (oppositeAtlas Ksmall).charts (oppositeAtlas K).charts (shrinkOpposite K ε hε hK) := by
  let := (Ksmall).atlas.charts
  let := (rowDiscAtlas Ksmall).charts
  have := (Ksmall).atlas.manifold
  have := (rowDiscAtlas Ksmall).manifold
  let := (oppositeAtlas K).charts
  have := (oppositeAtlas K).manifold
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  have hp := opposite_pieces K
  exact (ComplexManifold.holomorphic_glue_iff (oppositeAttach_isOpenEmbedding Ksmall) (oppositeInclude_isOpenEmbedding Ksmall)
    (opposite_overlap Ksmall) (Φ := shrinkOpposite K ε hε hK)).2 ⟨hp.1.contMDiff,
    hol_comp _ _ _ (f := fun x : openDisc true ε => (⟨x.val, lt_of_lt_of_le x.property hK⟩ : openDisc true K.radius))
      (g := oppositeInr K) (rowDisc_inclusion_hol K ε hε hK) hp.2.contMDiff⟩

omit [T2Space M] in
theorem rowDisc_val_hol : Hol (rowDiscAtlas K).charts rowAtlas.charts (fun y : openDisc true K.radius => y.val) := by
  have h : Hol (openDiscAtlas true K.radius).charts rowAtlas.charts (fun y : openDisc true K.radius => y.val) := by
    let := rowAtlas.charts
    exact contMDiff_subtype_val
  exact hol_comp _ _ _ (f := id) (rowDisc_hol_orig K) h

theorem shrinkOpposite_symm_hol :
    Hol (oppositeAtlas K).charts (oppositeAtlas Ksmall).charts (shrinkOpposite K ε hε hK).symm := by
  let Φ := shrinkOpposite K ε hε hK
  let := K.atlas.charts
  let := (rowDiscAtlas K).charts
  have := K.atlas.manifold
  have := (rowDiscAtlas K).manifold
  let := (oppositeAtlas Ksmall).charts
  have := (oppositeAtlas Ksmall).manifold
  let _i : ChartedSpace E (openDisc true ε) := (rowDiscAtlas Ksmall).charts
  have : IsManifold 𝓘(ℂ, E) 1 (openDisc true ε) := (rowDiscAtlas Ksmall).manifold
  let := (rowDiscAtlas Ksmall).charts
  have := (rowDiscAtlas Ksmall).manifold
  have hp := opposite_pieces Ksmall
  have hl : Φ.symm ∘ oppositeInl K = oppositeInl Ksmall := funext fun x => Φ.symm_apply_eq.2 rfl
  have hr : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Φ.symm ∘ oppositeInr K) := by
    intro y
    by_cases hy : incidenceNorm true y.val < ε
    · let N : TopologicalSpace.Opens (openDisc true K.radius) := ⟨{y | incidenceNorm true y.val < ε},
        isOpen_lt ((continuous_incidenceNorm true).comp continuous_subtype_val) continuous_const⟩
      let r : N → openDisc true ε := fun p => ⟨p.val.val, p.property⟩
      have h2 : Hol (inferInstance : ChartedSpace E N) (openDiscAtlas true ε).charts r := by
        let := rowAtlas.charts
        have := rowAtlas.manifold
        exact (ComplexManifold.holomorphic_into_open_iff _ _).2
          ((rowDisc_val_hol K : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1 _).comp contMDiff_subtype_val)
      have hrh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 r := hol_comp _ _ _ (g := id) h2 (rowDisc_hol_changed Ksmall)
      have he : (Φ.symm ∘ oppositeInr K) ∘ (Subtype.val : N → openDisc true K.radius) = oppositeInr Ksmall ∘ r :=
        funext fun p => Φ.symm_apply_eq.2 rfl
      have h3 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 ((Φ.symm ∘ oppositeInr K) ∘ (Subtype.val : N → openDisc true K.radius))
          ⟨y, hy⟩ := by
        rw [he]; exact (hp.2.contMDiff.comp hrh) _
      exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (ComplexManifold.open_inclusion N ⟨y, hy⟩) h3
    · let P : TopologicalSpace.Opens (openDisc true K.radius) := ⟨{y | 0 < incidenceNorm true y.val},
        isOpen_lt continuous_const ((continuous_incidenceNorm true).comp continuous_subtype_val)⟩
      have hyP : y ∈ P := lt_of_lt_of_le hε (not_lt.1 hy)
      let qp : P → puncturedRowDisc K := fun p => ⟨p.val.val, p.property, p.val.property⟩
      let a : P → exterior Ksmall := fun p => oppositeAttach K (qp p)
      have hd : Hol (inferInstance : ChartedSpace E P) rowAtlas.charts (fun p : P => p.val.val) := by
        let := rowAtlas.charts
        exact (rowDisc_val_hol K : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1 _).comp contMDiff_subtype_val
      have hc : Hol (inferInstance : ChartedSpace E P) (openDiscAtlas false K.radius).charts
          (fun p : P => (⟨(oppositeColumn K (qp p)).val, puncturedRow_mem K (qp p)⟩ : openDisc false K.radius)) := by
        let := rowAtlas.charts
        have := rowAtlas.manifold
        let := columnAtlas.charts
        have := columnAtlas.manifold
        have hd' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1
            (fun p : P => (⟨p.val.val, puncturedRowDisc_le_puncture K (qp p).property⟩ : rowPuncture)) :=
          (ComplexManifold.holomorphic_into_open_iff _ _).2 hd
        have hf := (puncturedFlop_symm_hol.comp hd')
        have hf2 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun p : P => (oppositeColumn K (qp p)).val) :=
          contMDiff_subtype_val.comp hf
        exact (ComplexManifold.holomorphic_into_open_iff _ _).2 hf2
      have ha : Hol (inferInstance : ChartedSpace E P) (restrictComplexAtlas K.atlas (exterior K)).charts a := by
        let := columnAtlas.charts
        have := columnAtlas.manifold
        exact (ComplexManifold.holomorphic_into_open_iff _ _).2
          ((K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j).comp hc)
      have he : (Φ.symm ∘ oppositeInr K) ∘ (Subtype.val : P → openDisc true K.radius) = oppositeInl Ksmall ∘ a :=
        funext fun p => Φ.symm_apply_eq.2 (Glue.inl_eq_inr (oppositeAttach K) (oppositeInclude K) (qp p)).symm
      have h3 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 ((Φ.symm ∘ oppositeInr K) ∘ (Subtype.val : P → openDisc true K.radius))
          ⟨y, hyP⟩ := by
        rw [he]; exact (hp.1.contMDiff.comp ha) _
      exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (ComplexManifold.open_inclusion P ⟨y, hyP⟩) h3
  refine (ComplexManifold.holomorphic_glue_iff (oppositeAttach_isOpenEmbedding K) (oppositeInclude_isOpenEmbedding K)
    (opposite_overlap K) (Φ := Φ.symm)).2 ⟨?_, hr⟩
  show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Φ.symm ∘ oppositeInl K)
  rw [hl]; exact hp.1.contMDiff

theorem shrink_chart_symm (A : nodeBall ε) :
    ((collapseNodeChart K).symm (shrinkNodeBallInclusion K ε hK A)).val =
      shrinkCollapse K ε hε hK ((collapseNodeChart Ksmall).symm A).val := by
  have h := congrFun (shrinkChart_square K ε hε hK) ((collapseNodeChart Ksmall).symm A)
  have h1 : (collapseNodeChart Ksmall) ((collapseNodeChart Ksmall).symm A) = A :=
    (collapseNodeChart Ksmall).apply_symm_apply A
  have h2 : shrinkChartInclusion K ε hε hK ((collapseNodeChart Ksmall).symm A) =
      (collapseNodeChart K).symm (shrinkNodeBallInclusion K ε hK A) := by
    rw [Homeomorph.eq_symm_apply]
    refine h.trans ?_
    show shrinkNodeBallInclusion K ε hK _ = _
    rw [h1]
  exact (congrArg Subtype.val h2).symm

theorem shrinkOpposite_spec :
    Bihol (oppositeAtlas Ksmall).charts (oppositeAtlas K).charts (shrinkOpposite K ε hε hK) ∧
    (∀ x : exterior Ksmall, shrinkOpposite K ε hε hK (oppositeInl Ksmall x) =
      oppositeInl K (shrinkExterior K ε hε hK x)) ∧
    (∀ y : openDisc true ε, shrinkOpposite K ε hε hK (oppositeInr Ksmall y) =
      oppositeInr K ⟨y.val,lt_of_lt_of_le y.property hK⟩) ∧
    oppositeCollapse K ∘ shrinkOpposite K ε hε hK = shrinkCollapse K ε hε hK ∘ oppositeCollapse Ksmall := by
  refine ⟨⟨shrinkOpposite_hol K ε hε hK, shrinkOpposite_symm_hol K ε hε hK⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  funext z
  induction z using Quot.ind with
  | mk a =>
    rcases a with x | y
    · rfl
    · exact shrink_chart_symm K ε hε hK ⟨rowProjection y.val, y.property⟩

/-- The flop of the restricted neighbourhood reconstructs the flop. -/
def shrinkOppositeReconstruction (S : Radii ε) : AnnularFilling true Ksmall S ≃ₜ Opposite K :=
  (oppositeReconstruction Ksmall S).trans (shrinkOpposite K ε hε hK)

theorem shrinkOppositeReconstruction_pieces (S : Radii ε) :
    (∀ x : annularExterior Ksmall S, shrinkOppositeReconstruction K ε hε hK S (annularInl true Ksmall S x) =
      oppositeInl K ⟨x.val,annularExterior_le_exterior Ksmall S x.property⟩) ∧
    (∀ y : openDisc true S.b, shrinkOppositeReconstruction K ε hε hK S (annularInr true Ksmall S y) =
      oppositeInr K ⟨y.val,show incidenceNorm true y.val < K.radius from
        lt_of_lt_of_le (y.property.trans S.b_ε) hK⟩) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Shrinking the flopped filling. -/
def shrinkRadii (R : Radii K.radius) (S : Radii ε) : AnnularFilling true K R ≃ₜ AnnularFilling true Ksmall S :=
  (oppositeReconstruction K R).trans (shrinkOppositeReconstruction K ε hε hK S).symm

theorem shrinkRadii_formula (R : Radii K.radius) (S : Radii ε) :
    (shrinkRadii K ε hε hK R S : AnnularFilling true K R → AnnularFilling true Ksmall S) =
      (shrinkOppositeReconstruction K ε hε hK S).symm ∘ oppositeReconstruction K R := rfl

theorem shrinkRadii_inverse (R : Radii K.radius) (S : Radii ε) :
    (shrinkRadii K ε hε hK R S).symm =
      (shrinkOppositeReconstruction K ε hε hK S).trans (oppositeReconstruction K R).symm := rfl

theorem shrinkRadii_spec (R : Radii K.radius) (S : Radii ε) :
    Bihol (oppositeAnnularAtlas K R).charts (oppositeAnnularAtlas Ksmall S).charts (shrinkRadii K ε hε hK R S) ∧
    (∀ x : exterior K, shrinkRadii K ε hε hK R S ((oppositeReconstruction K R).symm (oppositeInl K x)) =
      (shrinkOppositeReconstruction K ε hε hK S).symm (oppositeInl K x)) ∧
    (∀ y : openDisc true (min R.b S.b), shrinkRadii K ε hε hK R S (annularInr true K R ⟨y.val,
        show incidenceNorm true y.val < R.b from lt_of_lt_of_le y.property (min_le_left _ _)⟩) =
      annularInr true Ksmall S ⟨y.val,show incidenceNorm true y.val < S.b from lt_of_lt_of_le y.property (min_le_right _ _)⟩) ∧
    shrinkCollapse K ε hε hK ∘ annularOppositeCollapse Ksmall S ∘ shrinkRadii K ε hε hK R S =
      annularOppositeCollapse K R := by
  have hO := shrinkOpposite_spec K ε hε hK
  refine ⟨Bihol.trans _ _ _ (oppositeReconstruction_bihol K R) (Bihol.symm _ _
      (Bihol.trans _ _ _ (oppositeReconstruction_bihol Ksmall S) hO.1)), fun x => ?_, fun y => ?_, ?_⟩
  · show (shrinkOppositeReconstruction K ε hε hK S).symm (oppositeReconstruction K R ((oppositeReconstruction K R).symm _)) = _
    rw [Homeomorph.apply_symm_apply]
  · show (shrinkOppositeReconstruction K ε hε hK S).symm (oppositeInr K _) = _
    rw [Homeomorph.symm_apply_eq]; rfl
  · funext w
    show shrinkCollapse K ε hε hK (oppositeCollapse Ksmall (oppositeReconstruction Ksmall S
      ((oppositeReconstruction Ksmall S).symm ((shrinkOpposite K ε hε hK).symm (oppositeReconstruction K R w))))) =
        oppositeCollapse K (oppositeReconstruction K R w)
    rw [Homeomorph.apply_symm_apply]
    have := congrFun hO.2.2.2 ((shrinkOpposite K ε hε hK).symm (oppositeReconstruction K R w))
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at this
    exact this.symm

/-- A base of the neighbourhood is a base of the restricted neighbourhood. -/
def restrictBaseData (P : BaseData K F B) : BaseData Ksmall F B where
  atlas := P.atlas
  domain := P.domain
  range := P.range
  q := P.q
  biholomorphic := P.biholomorphic
  p := P.p
  holomorphic := P.holomorphic
  heightRange := fun A => P.heightRange (shrinkNodeBallInclusion K ε hK A)
  localValue := fun x => P.localValue ⟨x.val, lt_of_lt_of_le x.property hK⟩

theorem shrinkCollapsedBase (P : BaseData K F B) :
    ((collapsedBase Ksmall (restrictBaseData K ε hε hK P)).map.base : Collapse Ksmall → B) =
      (collapsedBase K P).map.base ∘ shrinkCollapse K ε hε hK := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

theorem shrinkRadii_overBase (R : Radii K.radius) (S : Radii ε) (P : BaseData K F B) :
    annularOppositeBase Ksmall S (restrictBaseData K ε hε hK P) ∘ shrinkRadii K ε hε hK R S =
      annularOppositeBase K R P := by
  funext w
  have h4 := congrFun (shrinkRadii_spec K ε hε hK R S).2.2.2 w
  show (collapsedBase Ksmall (restrictBaseData K ε hε hK P)).map.base
      (annularOppositeCollapse Ksmall S (shrinkRadii K ε hε hK R S w)) =
    (collapsedBase K P).map.base (annularOppositeCollapse K R w)
  rw [shrinkCollapsedBase]
  exact congrArg (collapsedBase K P).map.base h4

/-- Shrinking the original filling. -/
def shrinkOriginal (R : Radii K.radius) (S : Radii ε) : AnnularFilling false K R ≃ₜ AnnularFilling false Ksmall S :=
  (originalReconstruction K R).trans (originalReconstruction Ksmall S).symm

theorem shrinkOriginal_square (R : Radii K.radius) (S : Radii ε) :
    originalReconstruction Ksmall S ∘ shrinkOriginal K ε hε hK R S = originalReconstruction K R :=
  funext fun _ => (originalReconstruction Ksmall S).apply_symm_apply _

theorem shrinkOriginal_pieces (R : Radii K.radius) (S : Radii ε) :
    Bihol (originalAnnularAtlas K R).charts (originalAnnularAtlas Ksmall S).charts (shrinkOriginal K ε hε hK R S) ∧
    (∀ (x : M) (hR : x ∈ annularExterior K R) (hS : x ∈ annularExterior Ksmall S),
      shrinkOriginal K ε hε hK R S (annularInl false K R ⟨x,hR⟩) = annularInl false Ksmall S ⟨x,hS⟩) ∧
    (∀ y : openDisc false (min R.b S.b), shrinkOriginal K ε hε hK R S (annularInr false K R ⟨y.val,
        show incidenceNorm false y.val < R.b from lt_of_lt_of_le y.property (min_le_left _ _)⟩) =
      annularInr false Ksmall S ⟨y.val,show incidenceNorm false y.val < S.b from lt_of_lt_of_le y.property (min_le_right _ _)⟩) :=
  ⟨Bihol.trans _ _ _ (originalReconstruction_bihol K R) (Bihol.symm _ _ (originalReconstruction_bihol Ksmall S)),
    fun _ _ _ => (originalReconstruction Ksmall S).symm_apply_eq.2 rfl,
    fun _ => (originalReconstruction Ksmall S).symm_apply_eq.2 rfl⟩

theorem shrinkOriginal_reconstruction_pieces (R : Radii K.radius) (S : Radii ε) :
    (∀ x : annularExterior K R, originalReconstruction Ksmall S
      (shrinkOriginal K ε hε hK R S (annularInl false K R x)) = x.val) ∧
    (∀ y : openDisc false R.b, originalReconstruction Ksmall S
      (shrinkOriginal K ε hε hK R S (annularInr false K R y)) = K.j ⟨y.val,openDisc_b_le K R y.property⟩) :=
  ⟨fun _ => (originalReconstruction Ksmall S).apply_symm_apply _,
    fun _ => (originalReconstruction Ksmall S).apply_symm_apply _⟩

/-- The node gluing of the restricted neighbourhood reconstructs the contracted space. -/
def shrinkNodeReconstruction (S : Radii ε) : AnnularNode Ksmall S ≃ₜ Collapse K :=
  (nodeReconstruction Ksmall S).trans (shrinkCollapse K ε hε hK)

/-- Shrinking the node gluing. -/
def shrinkNode (R : Radii K.radius) (S : Radii ε) : AnnularNode K R ≃ₜ AnnularNode Ksmall S :=
  (nodeReconstruction K R).trans (shrinkNodeReconstruction K ε hε hK S).symm

theorem shrinkNode_square (R : Radii K.radius) (S : Radii ε) :
    shrinkNodeReconstruction K ε hε hK S ∘ shrinkNode K ε hε hK R S = nodeReconstruction K R :=
  funext fun _ => (shrinkNodeReconstruction K ε hε hK S).apply_symm_apply _

theorem shrinkNode_reconstruction_pieces (R : Radii K.radius) (S : Radii ε) :
    (∀ x : annularExterior K R, shrinkNodeReconstruction K ε hε hK S
      (shrinkNode K ε hε hK R S (annularNodeInl K R x)) = collapse K x.val) ∧
    (∀ A : nodeBall R.b, shrinkNodeReconstruction K ε hε hK S
      (shrinkNode K ε hε hK R S (annularNodeInr K R A)) = ((collapseNodeChart K).symm ⟨A.val,nodeBall_b_le K R A.property⟩).val) :=
  ⟨fun _ => (shrinkNodeReconstruction K ε hε hK S).apply_symm_apply _,
    fun _ => (shrinkNodeReconstruction K ε hε hK S).apply_symm_apply _⟩

theorem shrinkNode_pieces (R : Radii K.radius) (S : Radii ε) :
    (∀ (x : M) (hR : x ∈ annularExterior K R) (hS : x ∈ annularExterior Ksmall S),
      shrinkNode K ε hε hK R S (annularNodeInl K R ⟨x,hR⟩) = annularNodeInl Ksmall S ⟨x,hS⟩) ∧
    (∀ A : nodeBall (min R.b S.b), shrinkNode K ε hε hK R S (annularNodeInr K R ⟨A.val,
        show ‖A.val.val‖ < R.b from lt_of_lt_of_le A.property (min_le_left _ _)⟩) =
      annularNodeInr Ksmall S ⟨A.val,show ‖A.val.val‖ < S.b from lt_of_lt_of_le A.property (min_le_right _ _)⟩) ∧
    shrinkNode K ε hε hK R S ∘ annularCollapse K R =
      annularCollapse Ksmall S ∘ shrinkOriginal K ε hε hK R S := by
  refine ⟨fun x hR hS => (shrinkNodeReconstruction K ε hε hK S).symm_apply_eq.2 rfl, fun A => ?_, ?_⟩
  · refine (shrinkNodeReconstruction K ε hε hK S).symm_apply_eq.2 ?_
    exact shrink_chart_symm K ε hε hK ⟨A.val, lt_of_lt_of_le (lt_of_lt_of_le A.property (min_le_right _ _)) S.b_ε.le⟩
  · funext w
    show (shrinkNodeReconstruction K ε hε hK S).symm (nodeReconstruction K R ((nodeReconstruction K R).symm
        (collapse K (originalReconstruction K R w)))) =
      (nodeReconstruction Ksmall S).symm (collapse Ksmall (originalReconstruction Ksmall S
        ((originalReconstruction Ksmall S).symm (originalReconstruction K R w))))
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

set_option linter.unusedSectionVars false

variable (K : Neighborhood E M) (ε : ℝ) (hε : 0 < ε) (hK : ε ≤ K.radius)
local notation "Ksmall" => restrictNeighborhood K ε hε hK

theorem shrinkCollapse_node (z : Collapse Ksmall) (hz : z ∈ nodeChartDomain Ksmall) :
    shrinkCollapse K ε hε hK z =
      ((collapseNodeChart K).symm (shrinkNodeBallInclusion K ε hK (collapseNodeChart Ksmall ⟨z, hz⟩))).val := by
  exact (congrArg (fun w : nodeChartDomain Ksmall => shrinkCollapse K ε hε hK w.val)
    ((collapseNodeChart Ksmall).symm_apply_apply ⟨z, hz⟩)).symm.trans (shrink_chart_symm K ε hε hK _).symm

theorem shrink_hBA (W : Opens (collapseEvaluated K).Space) (s : (collapseEvaluated K).ringed.presheaf.obj (op W)) :
    ∃ t : (collapseEvaluated Ksmall).ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo
        (X := (collapseEvaluated Ksmall).Space) (Y := (collapseEvaluated K).Space) (shrinkCollapse K ε hε hK)).hom).obj W)),
      (collapseModel Ksmall).val _ t = fun y => (collapseModel K).val W s
        ⟨(TopCat.isoOfHomeo (X := (collapseEvaluated Ksmall).Space) (Y := (collapseEvaluated K).Space)
          (shrinkCollapse K ε hε hK)).hom y.val, y.property⟩ := by
  let H := shrinkCollapse K ε hε hK
  let W₀ : Opens (Collapse K) := W
  let Q : Opens (Collapse Ksmall) := ⟨H ⁻¹' (W₀ : Set (Collapse K)), W₀.isOpen.preimage H.continuous⟩
  let s' : collapseSectionRing K W₀ := s
  have hle : collapseNodeOpen Ksmall Q ≤ collapseNodeOpen K W₀ := fun A hA => by
    refine ⟨lt_of_lt_of_le hA.1 hK, ?_⟩
    have h := hA.2
    show ((collapseNodeChart K).symm (shrinkNodeBallInclusion K ε hK ⟨A, hA.1⟩)).val ∈ W₀
    rw [shrink_chart_symm]; exact h
  let f : collapseNodeOpen Ksmall Q → ℂ := fun A => s'.val.1 ⟨A.val, hle A.property⟩
  have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen Ksmall Q) :=
    locallyExtendible_restrict _ hle s'.property.1
  let g : collapseExteriorOpen Ksmall Q → ℂ := s'.val.2
  have hg := s'.property.2.1
  have hcompat : ∀ x : openDisc false ε, ∀ hx : (Ksmall).j x ∈ collapseExteriorOpen Ksmall Q,
      f ⟨columnProjection x.val, projection_mem_collapseNodeOpen Ksmall x hx.2⟩ = g ⟨(Ksmall).j x, hx⟩ :=
    fun x hx => s'.property.2.2 ⟨x.val, lt_of_lt_of_le x.property hK⟩ hx
  let t : collapseSectionRing Ksmall Q := ⟨(f, g), hf, hg, hcompat⟩
  refine ⟨t, funext fun z => ?_⟩
  show collapseSectionValue Ksmall Q t z = collapseSectionValue K W₀ s' ⟨H z.val, z.property⟩
  have hzW : H z.val ∈ W₀ := z.property
  by_cases hn : z.val ∈ nodeChartDomain Ksmall
  · refine (collapseSectionValue_node Ksmall Q t z hn).trans ?_
    have hHz := shrinkCollapse_node K ε hε hK z.val hn
    rw [collapseSectionValue_congr K W₀ s' hHz hzW (hHz ▸ hzW)]
    exact (collapseSectionValue_chartSymm K W₀ s' ⟨_, _, hHz ▸ hzW⟩).symm
  · have hz' := mem_collapseExterior_of_not_mem Ksmall hn
    refine (collapseSectionValue_exterior Ksmall Q t z hz').trans ?_
    let m := ((exteriorHomeomorph Ksmall).symm ⟨z.val, hz'⟩).val
    have hm : collapse Ksmall m = z.val := by
      show collapse Ksmall ((exteriorHomeomorph Ksmall).symm ⟨z.val, hz'⟩).val = z.val
      rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]
    have hHz : H z.val = collapse K m := by rw [← hm]; rfl
    rw [collapseSectionValue_congr K W₀ s' hHz hzW (hHz ▸ hzW)]
    exact (collapseSectionValue_off K W₀ s' m ⟨((exteriorHomeomorph Ksmall).symm ⟨z.val, hz'⟩).property,
      hHz ▸ hzW⟩).symm

theorem shrink_hAB (W : Opens (collapseEvaluated K).Space)
    (t : (collapseEvaluated Ksmall).ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo
        (X := (collapseEvaluated Ksmall).Space) (Y := (collapseEvaluated K).Space) (shrinkCollapse K ε hε hK)).hom).obj W))) :
    ∃ s : (collapseEvaluated K).ringed.presheaf.obj (op W),
      (collapseModel Ksmall).val _ t = fun y => (collapseModel K).val W s
        ⟨(TopCat.isoOfHomeo (X := (collapseEvaluated Ksmall).Space) (Y := (collapseEvaluated K).Space)
          (shrinkCollapse K ε hε hK)).hom y.val, y.property⟩ := by
  classical
  let := K.atlas.charts
  have := K.atlas.manifold
  let H := shrinkCollapse K ε hε hK
  let W₀ : Opens (Collapse K) := W
  let Q : Opens (Collapse Ksmall) := ⟨H ⁻¹' (W₀ : Set (Collapse K)), W₀.isOpen.preimage H.continuous⟩
  let t' : collapseSectionRing Ksmall Q := t
  have hsmall : ∀ A : collapseNodeOpen K W₀, ‖A.val.val‖ < ε → A.val ∈ collapseNodeOpen Ksmall Q := fun A hA => by
    refine ⟨hA, ?_⟩
    exact cast (congrArg (· ∈ W₀) (shrink_chart_symm K ε hε hK ⟨A.val, hA⟩)) A.property.2
  have hne : ∀ A : collapseNodeOpen K W₀, ¬ ‖A.val.val‖ < ε → A.val.val ≠ 0 := fun A hA h0 => by
    rw [h0, norm_zero] at hA; exact hA hε
  have hlift : ∀ (A : collapseNodeOpen K W₀) (h0 : A.val.val ≠ 0),
      K.j ⟨columnLiftOf A.val h0, A.property.1⟩ ∈ collapseExteriorOpen K W₀ := fun A h0 => by
    refine ⟨(K.j_mem_curve_iff _).not.2 h0, ?_⟩
    have e : collapse K (K.j ⟨columnLiftOf A.val h0, A.property.1⟩) =
        ((collapseNodeChart K).symm ⟨A.val, A.property.1⟩).val :=
      (congrArg Subtype.val (collapseNodeChart_symm_projection K ⟨columnLiftOf A.val h0, A.property.1⟩)).symm
    rw [e]; exact A.property.2
  let g : collapseExteriorOpen K W₀ → ℂ := t'.val.2
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g := t'.property.2.1
  let f : collapseNodeOpen K W₀ → ℂ := fun A =>
    if h : ‖A.val.val‖ < ε then t'.val.1 ⟨A.val, hsmall A h⟩ else g ⟨_, hlift A (hne A h)⟩
  have hfl : ∀ (A : collapseNodeOpen K W₀) (h0 : A.val.val ≠ 0), f A = g ⟨_, hlift A h0⟩ := fun A h0 => by
    by_cases h : ‖A.val.val‖ < ε
    · show (if h : ‖A.val.val‖ < ε then t'.val.1 ⟨A.val, hsmall A h⟩ else g ⟨_, hlift A (hne A h)⟩) = _
      rw [dif_pos h]
      have hx : (Ksmall).j ⟨columnLiftOf A.val h0, h⟩ ∈ collapseExteriorOpen Ksmall Q := hlift A h0
      exact t'.property.2.2 ⟨columnLiftOf A.val h0, h⟩ hx
    · show (if h : ‖A.val.val‖ < ε then t'.val.1 ⟨A.val, hsmall A h⟩ else g ⟨_, hlift A (hne A h)⟩) = _
      rw [dif_neg h]
  have hfs : ∀ (A : collapseNodeOpen K W₀) (h : ‖A.val.val‖ < ε), f A = t'.val.1 ⟨A.val, hsmall A h⟩ :=
    fun A h => by
      show (if h : ‖A.val.val‖ < ε then t'.val.1 ⟨A.val, hsmall A h⟩ else g ⟨_, hlift A (hne A h)⟩) = _
      rw [dif_pos h]
  have hf : f ∈ sectionRing {A : Mat | A.det = 0} (collapseNodeOpen K W₀) := by
    intro A0
    by_cases h : ‖A0.val.val‖ < ε
    · obtain ⟨V, hV, hAV, φ, hφ, hφe⟩ := t'.property.1 ⟨A0.val, hsmall A0 h⟩
      refine ⟨V ∩ {B : Mat | ‖B‖ < ε}, hV.inter (isOpen_lt continuous_norm continuous_const), ⟨hAV, h⟩,
        φ, hφ.mono Set.inter_subset_left, fun B hB => ?_⟩
      refine (hφe ⟨B.val, hsmall B hB.2⟩ hB.1).trans ?_
      show _ = (if h : ‖B.val.val‖ < ε then t'.val.1 ⟨B.val, hsmall B h⟩ else g ⟨_, hlift B (hne B h)⟩)
      rw [dif_pos (show ‖B.val.val‖ < ε from hB.2)]
    · let Uc := discPart K (collapseExteriorOpen K W₀)
      let fc : Uc → ℂ := fun q => g ⟨K.j ⟨q.val, q.property.1⟩, q.property.2⟩
      have hfc : letI := columnAtlas.charts; ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 fc := by
        let := columnAtlas.charts
        have := columnAtlas.manifold
        have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1
            (fun q : Uc => (⟨K.j ⟨q.val, q.property.1⟩, q.property.2⟩ : collapseExteriorOpen K W₀)) :=
          (ComplexManifold.holomorphic_into_open_iff _ _).2
            ((K.holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E) 1 K.j).comp
              (contMDiff_inclusion (discPart_le K (collapseExteriorOpen K W₀))))
        exact hg.comp h1
      have h0 := hne A0 h
      obtain ⟨V, hV, hAV, φ, hφ, hφe⟩ :=
        node_localExtension Uc fc hfc A0.val h0 ⟨A0.property.1, hlift A0 h0⟩
      refine ⟨V ∩ {B : Mat | B ≠ 0}, hV.inter isOpen_ne, ⟨hAV, h0⟩, φ, hφ.mono Set.inter_subset_left,
        fun B hB => ?_⟩
      exact (hφe B.val hB.2 ⟨B.property.1, hlift B hB.2⟩ hB.1).trans (hfl B hB.2).symm
  have hcompat : ∀ x : openDisc false K.radius, ∀ hx : K.j x ∈ collapseExteriorOpen K W₀,
      f ⟨columnProjection x.val, projection_mem_collapseNodeOpen K x hx.2⟩ = g ⟨K.j x, hx⟩ := by
    intro x hx
    have h0 : (columnProjection x.val).val ≠ 0 := fun h0 => hx.1 ((K.j_mem_curve_iff x).2 h0)
    refine (hfl _ h0).trans ?_
    congr 1
    apply Subtype.ext
    show K.j _ = K.j x
    congr 1
    exact Subtype.ext (columnLiftOf_eq _ h0 x.val rfl)
  refine ⟨(⟨(f, g), hf, hg, hcompat⟩ : collapseSectionRing K W₀), funext fun z => ?_⟩
  show collapseSectionValue Ksmall Q t' z = collapseSectionValue K W₀ ⟨(f, g), hf, hg, hcompat⟩ ⟨H z.val, z.property⟩
  have hzW : H z.val ∈ W₀ := z.property
  by_cases hn : z.val ∈ nodeChartDomain Ksmall
  · refine (collapseSectionValue_node Ksmall Q t' z hn).trans ?_
    have hHz := shrinkCollapse_node K ε hε hK z.val hn
    rw [collapseSectionValue_congr K W₀ _ hHz hzW (hHz ▸ hzW)]
    refine Eq.trans ?_ (collapseSectionValue_chartSymm K W₀ ⟨(f, g), hf, hg, hcompat⟩ ⟨_, _, hHz ▸ hzW⟩).symm
    have hlt : ‖(collapseNodeChart Ksmall ⟨z.val, hn⟩).val.val‖ < ε := (collapseNodeChart Ksmall ⟨z.val, hn⟩).property
    exact (hfs ⟨(collapseNodeChart Ksmall ⟨z.val, hn⟩).val, _⟩ hlt).symm
  · have hz' := mem_collapseExterior_of_not_mem Ksmall hn
    refine (collapseSectionValue_exterior Ksmall Q t' z hz').trans ?_
    let m := ((exteriorHomeomorph Ksmall).symm ⟨z.val, hz'⟩).val
    have hm : collapse Ksmall m = z.val := by
      show collapse Ksmall ((exteriorHomeomorph Ksmall).symm ⟨z.val, hz'⟩).val = z.val
      rw [← exteriorHomeomorph_value, Homeomorph.apply_symm_apply]
    have hHz : H z.val = collapse K m := by rw [← hm]; rfl
    rw [collapseSectionValue_congr K W₀ _ hHz hzW (hHz ▸ hzW)]
    exact (collapseSectionValue_off K W₀ ⟨(f, g), hf, hg, hcompat⟩ m
      ⟨((exteriorHomeomorph Ksmall).symm ⟨z.val, hz'⟩).property, hHz ▸ hzW⟩).symm

/-- The contracted spaces of the neighbourhood and of its restriction are isomorphic. -/
def shrinkCollapseIso : ReducedAnalytic.EvaluatedIso (collapseEvaluated Ksmall) (collapseEvaluated K) :=
  EvaluatedIso.ofModels (collapseModel Ksmall) (collapseModel K) (shrinkCollapse K ε hε hK)
    (shrink_hBA K ε hε hK) (shrink_hAB K ε hε hK)

theorem shrinkCollapseIso_base :
    ((shrinkCollapseIso K ε hε hK).iso.hom.base : Collapse Ksmall → Collapse K) = shrinkCollapse K ε hε hK := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold
open CategoryTheory Opposite TopologicalSpace ReducedAnalytic

section OrdinaryNode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M] [T2Space M]

theorem collapseNodeChart_collapsedPoint (K : Neighborhood E M) :
    (collapseNodeChart K ⟨collapsedPoint K, collapsedPoint_mem_nodeChartDomain K⟩).val.val = 0 := by
  let x0 : nodeBall K.radius := ⟨⟨0, by simp⟩, by
    show ‖(0 : Mat)‖ < K.radius
    simpa using K.positive⟩
  have h : (collapseNodeChart K).symm x0 = ⟨collapsedPoint K, collapsedPoint_mem_nodeChartDomain K⟩ := by
    apply Subtype.ext
    obtain ⟨y, hy, hyc⟩ := nodeChart_symm_exists K x0.val x0.property
    exact hyc.trans ((collapse_eq_collapsedPoint_iff K _).2 ((K.j_mem_curve_iff y).2 (by rw [hy])))
  rw [← h, Homeomorph.apply_symm_apply]

/-- At the collapsed point the contracted space is the ordinary double point. -/
theorem collapse_ordinaryNode (K : Neighborhood E M) :
    PointedGermIso (collapseEvaluated K) (evaluatedSubset quadraticHypersurface)
      (collapsedPoint K) ⟨0, quadric_zero_mem⟩ := by
  let q := quadraticReducedIso.val
  let q' := q.restrictModels (subsetModel quadraticHypersurface) (subsetModel {A : Mat | A.det = 0})
    (nodeBall K.radius)
  have h0 : (q.iso.hom.base ⟨0, quadric_zero_mem⟩).val = 0 := by
    refine (quadraticReducedIso.property.1 ⟨0, quadric_zero_mem⟩).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [quadraticSubstitution]
  have hb : (⟨0, quadric_zero_mem⟩ : (evaluatedSubset quadraticHypersurface).Space) ∈
      (Opens.map q.iso.hom.base).obj (nodeBall K.radius) := by
    show ‖(q.iso.hom.base ⟨0, quadric_zero_mem⟩).val‖ < K.radius
    rw [h0]; simpa using K.positive
  refine ⟨nodeChartDomain K, _, collapsedPoint_mem_nodeChartDomain K, hb,
    (collapseNodeIso K).trans q'.symm, ?_⟩
  have hx : collapseNodeChart K ⟨collapsedPoint K, collapsedPoint_mem_nodeChartDomain K⟩ =
      q'.iso.hom.base ⟨_, hb⟩ := by
    apply Subtype.ext; apply Subtype.ext
    exact (collapseNodeChart_collapsedPoint K).trans h0.symm
  show q'.iso.inv.base (collapseNodeChart K ⟨collapsedPoint K, collapsedPoint_mem_nodeChartDomain K⟩) = _
  rw [hx]
  exact q'.hom_inv_base _

end OrdinaryNode

end ComplexGeometry.Conifold
