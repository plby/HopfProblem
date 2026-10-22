# Stage 6, holomorphic torus families (C2): progress

Seat `stage6-complex-C2`, branch `seat/stage6-complex-C2`, base `center/native @ a176d42d` (rebased; the N01 commit on that base is `60a9fc67`).
Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_TORUS_FAMILIES_LEDGER.md`
(SHA-256 `c3d07f34e188868c2c6021ecfe19f7f2875b6814cdcf5d3b855757d78b4f8604`, frozen; read one
`### Nxx` record at a time with `grep -n '^### N'`; the §3 output lists start at line 2956).
Recert of the C1 suppliers: `/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_TORUS_FAMILIES_RECERT.md`.
Boundaries C2-N01 … C2-N30 in order, one commit each; receipt in `COMPLEX-C2-STAGE6.md` next to
this file (written at the end; the per-boundary data below is the receipt's source).

How to resume: read this file, the ledger record of the next boundary, and the C1 receipt
`Lib/reports/complex-C1/COMPLEX-C1-STAGE6.md` for the registration/probe pattern; build only
through `/home/goblin/seats/stage6-complex-C2/lake.sh` with the git env triple exported
(`GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`). Axiom probes
of each boundary run through a scratch file `/home/goblin/.claude/jobs/06995e68/tmp/c2_axioms_Nxx.lean`
with `lake.sh env lean`; every new module is registered in `Lib.lean` (resp. `Center.lean`) and
probed in `Lib/AxiomAudit.lean` (resp. `Center/Proof/AxiomAudit.lean`).

## Done

- C2-N01 — `Lib/Geometry/Complex/PeriodBasics.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), outputs `ComplexGeometry.Atlas` (+ `.mk`, `.charts`, `.manifold`),
  `Hol`, `HolOn`, `Smooth`, `Bihol`, `Submersive`, `complex_differentiable_iff`,
  `holomorphic_real_smooth`; helper `continuous_fderiv_of_differentiable` (the derivative of a
  complex-differentiable map is continuous: circle integral along complex lines, P002).
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodBasics` →
  `Build completed successfully (8707 jobs).` Axioms: all within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N01)`.

- C2-N02 — `Lib/Geometry/Complex/PeriodPlane.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 25 recorded outputs (`RealForm` and its fields, `conjugate`,
  `mem_conjugate`, `ComplexStructure`, `negativePlane`, `mem_negativePlane`,
  `planeComplexStructureEquiv`, `negativePlane_equiv`, `realQuotientEquiv`,
  `realQuotientEquiv_apply`, `quotient_intertwines`, `plane_half_dimension`, `graphPlane`,
  `graphPlane_mem`, `graphPlane_unique`, `period_graph_open`). Helpers: `RealForm.conjMap`
  (conjugation of `W`, with `re_/im_/conjMap_conjMap/conjMap_smul/conjMap_I_smul`),
  `RealForm.extend` (complexification of a real endomorphism), `planeJ` (`-i` on `P`, `i` on
  `conjugate R P`, as `i·id − 2i·projection`), `planeComplexStructure`, `exists_add_of_isCompl`,
  `mem_conjugate_iff`, `conjugate_conjugate`, `mem_conjugate_negativePlane`,
  `isCompl_negativePlane`, `planeJ_negativePlane`. Openness in `period_graph_open` is the
  openness of bijective real-linear maps `D × D → W` (`ContinuousLinearEquiv.isOpen`) pulled back
  along the continuous map `A ↦ (u, u') ↦ s_A u + conj (s_A u')`.
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodPlane` →
  `Build completed successfully (8708 jobs).` Axioms: all 25 within
  [propext, Classical.choice, Quot.sound]. Commit `d9be6461`.

- C2-N03 — `Lib/Geometry/Complex/PeriodFrame.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 25 recorded outputs (`HolomorphicPeriodFamily` and `QuotientFrame`
  with their fields, `quotientFrame_exists`, `frameChange`, `frameChange_apply`,
  `frameChange_holomorphic`, `frameChange_cocycle`, `quotientBundleRel`, `QuotientBundle`,
  `quotientBundleAtlas`, `quotientBundleChart`, `quotientBundleChart_mk`,
  `quotientBundleChart_holomorphic`, `kernel_holomorphic`). Helpers: `ringInverse_comp_apply`,
  `comp_ringInverse_apply`, `holOn_ringInverse` (holomorphy of `Ring.inverse` of a holomorphic
  family of units), `continuousOn_ringInverse`, `HolomorphicPeriodFamily.finrank_eq`
  (`dim W = 2 dim F`), `mem_contDiffGroupoid_iff_contDiffOn`, `mem_maximalAtlas_of_contMDiffOn`,
  `QuotientBundle.base` (+ `base_mk`, `continuous_base`), `QuotientFrame.matrix_eq_of_sub_mem`,
  `QuotientFrame.sub_mem_of_matrix_eq`, `QuotientFrame.mem_domain_of_subset`, `frameAt`,
  `baseChartAt` (+ membership lemmas), `quotientBundleCharts`, `quotientBundleChart_trans`,
  `quotientBundleBundle_isManifold`. Construction notes: `quotientFrame_exists` takes a left
  inverse `π` of the local frame at the centre, normalizes the frame to `N_z = M_z (π M_z)⁻¹` on
  the open set where `π M_z` is a unit, and reads `w ↦ w − N_z (π w)` through a linear
  isomorphism `ker π ≃ F`; `frameChange` is `L'_b ∘ (L_b)^{-1}` through `W ⧸ P_b`; the chart of
  the quotient bundle sends `[b, w] ↦ (ζ b, L_b w)` with inverse through `Function.surjInv`,
  continuity of the inverse by local holomorphic right inverses `ι (L_z ι)⁻¹`. In the file
  `quotientBundleChart` is defined before `quotientBundleAtlas` (the atlas is built from the
  charts); the ledger lists them the other way round; names and signatures as recorded.
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodFrame` →
  `Build completed successfully (8709 jobs).` Axioms: all 25 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N03)`.

- C2-N04 — `Lib/Geometry/Complex/PeriodChart.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 19 recorded outputs (`realProductCharts`, `frameRealEquiv`,
  `frameRealEquiv_apply`, `periodChart`, `periodChart_source_target`, `periodChart_apply`,
  `periodChart_symm_apply`, `periodChart_real_smooth`, `normalized_inverse`,
  `normalized_inverse_left`, `normalized_marking_change`, `normalized_frame_exists`,
  `periodChart_transition`, `normalizedCoordinate`, `normalizedMarkingMatrix`,
  `normalizedPeriodChange`, `normalized_marking_coordinates`, `normalized_marking_frameChange`,
  `normalized_marking_periodChart`). Helpers: `contDiffOn_real_of_contMDiffOn`,
  `contMDiffAt_real_of_chartRep`, `frameRealMap` (`x ↦ L_b (embed x)` as a real CLM, with
  `coe_frameRealEquiv`, `inverse_frameRealMap`), `restrictEmbed` (the continuous linear
  operation `S ↦ S|_V`), `periodChart_symm_trans` (the transition computation without the
  `T2Space`/`SecondCountableTopology` instances of the ledger's section, used by
  `periodChart_transition` and `normalized_marking_periodChart`), `re_mulVec_ofReal`,
  `im_mulVec_ofReal`, `ofReal_mulVec`, `ofReal_vec_add`. Construction notes: the inverse of
  `periodChart` is `(z, w) ↦ (ζ⁻¹ z, (frameRealMap (ζ⁻¹ z)).inverse w)` with
  `ContinuousLinearMap.inverse`, so its real smoothness is `contDiffAt_map_inverse`; real
  smoothness is proved pointwise through the chart representation (`contMDiffAt_iff`), no
  `IsManifold` instance on `B × V` is needed; `normalized_frame_exists` normalizes a quotient
  frame by `G_b = L₀_b ∘ E₀` (`E₀` the complex extension of the `e_i`), takes `f_i = J e_i`,
  and derives `det Im Z ≠ 0` from injectivity of `L_b|_V`.
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodChart` →
  `Build completed successfully (8710 jobs).` Axioms: all 19 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N04)`.

- C2-N05 — `Lib/Geometry/Complex/PeriodFamily.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 10 recorded outputs (`vectorAtlas`, `fibreAtlas`, `fibreJ`,
  `vectorAtlas_chart`, `vectorAtlas_real_compatible`, `vector_projection`,
  `vector_sections_fibres`, `split_derivative`, `vectorAtlas_unique`, `fibreJ_smooth`).
  Helpers: `contMDiffAt_hol_of_chartRep`, `contDiffOn_hol_chartRep`,
  `contDiffAt_chartRep_of_contMDiffAt_hol`, `contDiffAt_chartRep_of_contMDiffAt_real`,
  `differentiableAt_complex_of_I`, `fderiv_split_apply` (partial derivatives: holomorphic in the
  base variable and, through `χ : V ≅ F` sending `J` to `i`, in the fibre variable ⇒ the real
  derivative intertwines `(i, J)` with `i`), `contDiffOn_trans_of_split` (two charts read
  through one real chart, both intertwining the same `S` with `i`, have holomorphic
  transition; complex `C^1` from complex-linear real `C^1` derivative via the
  `restrictScalars` isometry), `periodChart_trans_contDiffOn`, `vectorCharts`,
  `vectorCharts_isManifold`, `fibreChart` (+ `_source/_apply/_symm_apply`),
  `QuotientFrame.matrix_embed_fibreJ`, `periodChart_mem_maximalAtlas`, `baseChartAt_holOn`,
  `atlas_real_isManifold`, `realProductCharts_isManifold`, `real_chartRep_contDiffAt`,
  `chart_split_intertwine`, `hol_id_of_split`. Uniqueness is symmetric: `hol_id_of_split`
  applied to `(c, vectorAtlas P)` and `(vectorAtlas P, c)`; the projection hypothesis `hp` of
  `vectorAtlas_unique` is not needed. The C1 modules `Atlas`/`Real` are not imported (the
  recorded import frontier is `PeriodChart` only); the two chart-representation lemmas needed
  are re-proved locally.
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodFamily` →
  `Build completed successfully (8711 jobs).` Axioms: all 10 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N05)`.

- C2-N06 — `Lib/Geometry/Complex/PeriodFamily.lean` (same file), the 3 recorded outputs
  (`constant_translation`, `constant_translation_coordinates`, `constant_section_coordinates`).
  Helpers: `frameAt_constant_contDiffOn`, `translation_hol` (in a period chart the translation
  is `(z, w) ↦ (z, w + L_{ζ⁻¹ z} x)`; the minus case is translation by `-x`).
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodFamily` →
  `Build completed successfully (8711 jobs).` Axioms: all 3 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N06)`.

- C2-N07 — `Lib/Geometry/Complex/PeriodQuotient.lean` (new; imports `PeriodBasics` and the C1
  module `Lib.Geometry.Complex.Quotient` as recorded; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 6 recorded outputs (`quotientAtlas`, `quotientAtlas_charts` (rfl),
  `quotient_locally_biholomorphic`, `quotient_hol_iff`, `quotientAtlas_unique`,
  `free_quotient_topology`). Suppliers used: `ComplexManifold.quotient_isManifold`,
  `ComplexManifold.holomorphic_quotient_iff`, `CoveringQuotient.contMDiff_project`,
  `CoveringQuotient.localInverse_holomorphic`, `CoveringQuotient.project_localInverse`,
  `isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`,
  `MulAction.isOpenQuotientMap_quotientMk`. Helper: `holAt_of_eventuallyEq_comp` (composition
  and local congruence of holomorphic maps for explicitly named charted spaces — use it when
  two structures with the same model live on one type). `quotientAtlas_unique`: the second
  direction is `quotient_hol_iff` applied to `id`; the first is `id = q ∘ L_x` near `q x`.
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodQuotient` →
  `Build completed successfully (8713 jobs).` Axioms: all 6 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N07)`.

- C2-N08 — `Lib/Geometry/Complex/TorusFamily.lean` (new; imports `PeriodFamily`,
  `PeriodQuotient`; registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`), the 14 recorded
  outputs. Construction: `torusAtlas := quotientAtlas (vectorAtlas P)` for the action
  `fibreTranslation Λ` of `Multiplicative Λ` on `B × V` by `(b, v) ↦ (b, v + ℓ)` (holomorphic by
  `constant_translation`), covering `lattice_isQuotientCoveringMap`; `torusPairAtlas` is the same
  for the doubled family `HolomorphicPeriodFamily.pair` (real form `RealForm.pair`,
  planes `P_b × P_b`) and `Λ × Λ`; `fibreTorusAtlas P Λ b` is the structure of `F ⧸ L_b Λ`
  (`DiscreteQuotient.chartedSpace`) transported along `quotientHomeomorph` of the preferred
  frame `frameAt P b`. Helpers: `fibreTranslation`, `fibre_isQuotientCoveringMap`,
  `prodMap_isAddQuotientCoveringMap`, `mkQ_isAddQuotientCoveringMap`,
  `lattice_isQuotientCoveringMap`, `latticePair_isQuotientCoveringMap`, `map_discreteTopology`,
  `quotientHomeomorph` (+ `_mk/_symm_mk/_add/_neg`), `RealForm.pair`, `conjugate_pair`,
  `holOn_prodMap`, `pair_localFrame`, `HolomorphicPeriodFamily.pair`, `QuotientFrame.pair`,
  `contMDiffAt_hol_of_charts`, `negation_hol`, `sum_hol` (in the diagonal frame `Q.pair` the sum
  reads `(z, (w₁, w₂)) ↦ (z, w₁ + w₂)`), `lattice_compactSpace`. The submersion in
  `torus_projection` is proved with the quotient charts directly (`mk_of_charts`).
  Focused check `lake.sh build Lib.Geometry.Complex.TorusFamily` →
  `Build completed successfully (8718 jobs).` Axioms: all 14 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N08)`.

- C2-N09 — `Lib/Geometry/Complex/Examples/Shear.lean` (new; imports `PeriodFamily` and
  `Lib.Geometry.Manifold.ChartedSpace.Transport` as recorded; registered in `Lib.lean`, probed
  in `Lib/AxiomAudit.lean`), the 4 recorded outputs (`conjugateShear`, `conjugateShear_apply`,
  `shearAtlas` = transport of the standard structure along the shear, `shearAtlas_counterexample`).
  Helpers: `hol_comp_explicit` (composition for explicitly named structures),
  `lift_openEmbedding_homeomorph_apply`, `transport_hol` (local copy of the transport
  biholomorphy, since the C1 `Atlas` module is not in the recorded import frontier),
  `not_differentiableAt_conj`.
  Focused check `lake.sh build Lib.Geometry.Complex.Examples.Shear` →
  `Build completed successfully (8713 jobs).` Axioms: all 4 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N09)`.

- C2-N10 — `Lib/Geometry/Complex/LinearCovariance.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 5 recorded outputs (`complexify`, `complexify_apply`,
  `Covariant`, `linear_covariance`, `covariance_iff_intertwines`). Helpers: `complexify_embed`,
  `re_complexify`, `im_complexify`. Note for consumers: because of the recorded
  `include fdE fdV fdW fdF`, the theorems of this section (`complexify_apply` and the helpers)
  carry the unused types `E`, `F` with their finite-dimensionality instances as implicit
  arguments; use them as `complexify_apply (E := E) (F := F)` (or with all explicit arguments)
  in rewrites, otherwise the instance problem is stuck. `complexify` itself does not carry them.
  `linear_covariance`: `C b = L'_{h b} ∘ complexify A ∘ σ_b` for a chosen right inverse `σ_b` of
  `L_b`; locally `σ_z` may be replaced by `ι (L_z ι)⁻¹`, which is holomorphic.
  Focused check `lake.sh build Lib.Geometry.Complex.LinearCovariance` →
  `Build completed successfully (8713 jobs).` Axioms: all 5 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N10)`.

- C2-N11 — `Lib/Geometry/Complex/AffineSection.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 5 recorded outputs (`HolomorphicAffineSection`,
  `affineSection_constant`, `affineSection_smooth`, `affineSection_iff_differential`,
  `affineSection_frame_independent`). Helpers: `contDiffOn_complex_of_real` (real `C^1` with
  `i`-linear derivative on an open set ⇒ complex `C^1`), `real_chartRep_of_smooth`,
  `mfderiv_eq_chartRep` (the real `mfderiv` of a smooth map into a vector space is the `fderiv`
  of its preferred-chart representation), `fderiv_frame_apply` (derivative of
  `z ↦ M z (embed (T z))`), `frame_comp_contDiffOn`, `chart_preimage_isOpen`,
  `chartRep_split_change` (`J`-linearity of the differential passes between preferred charts
  through the holomorphic transition).
  Focused check `lake.sh build Lib.Geometry.Complex.AffineSection` →
  `Build completed successfully (8713 jobs).` Axioms: all 5 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N11)`.

- C2-N12 — `Lib/Geometry/Complex/AffineMap.lean` (new; imports `TorusFamily`,
  `LinearCovariance`, `AffineSection`; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 4 recorded outputs (`affine_hol_iff`, `affine_biholomorphic`,
  `affine_torus_holomorphic`, `affine_torus_biholomorphic`). Helpers: `covariant_symm`,
  `affineSection_symm` (translation part `-A⁻¹ t h⁻¹` of the inverse), `torusAffine`
  (+ `_mk`, `_hol`: the descended map `(b, ξ) ↦ (h b, Ā ξ + [t b])` with `Ā = Λ.mapQ Λ' A`).
  `affine_hol_iff`: in period charts the map is `(z, w) ↦ (h z, C(z) w + L'(t)(z))` with `C` of
  `linear_covariance`; conversely `b ↦ (h b, t b)` is holomorphic and its period chart
  coordinate in any frame (`periodChart` over a restricted chart, in the maximal atlas) is the
  frame coordinate of `t`. Note for consumers: the recorded `include fdE fdV fdW fdF` makes the
  N11 theorems carry the unused `V W F`; call e.g. `affineSection_smooth (V := V) (W := W)
  (F := F) P' …`.
  Focused check `lake.sh build Lib.Geometry.Complex.AffineMap` →
  `Build completed successfully (8720 jobs).` Axioms: all 4 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N12)`.

- C2-N13 — `Lib/Geometry/Complex/AffineAction.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 22 recorded outputs (`latticeLinearMap` (+ `_mk`, rfl),
  `AffineSectionOn`, `AffineTorusData` with constructor and fields, `affineTorusAction`
  (+ `_apply` rfl, `_holomorphic`), `affine_lift_independent`, `affine_vector_action`,
  `affine_coordinate_cocycle`, `torus_local_lift`). Helpers: `continuousAt_of_frame`,
  `affine_contMDiffAt` (the local form of `affine_hol_iff` ⇐ over an open set `U` on which
  the frame coordinates of `t` are holomorphic). `affineTorusAction_holomorphic` uses
  `ComplexManifold.holomorphic_quotient_on_iff` over `U × (V ⧸ Λ)` with a local lift from
  `local_lifts`; `affine_lift_independent`: the difference of two lifts is locally constant in
  the discrete `Λ`.
  Focused check `lake.sh build Lib.Geometry.Complex.AffineAction` →
  `Build completed successfully (8722 jobs).` Axioms: all 22 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N13)`.

- C2-N14 — `Lib/Geometry/Complex/TorusQuotient.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 2 recorded outputs (`total_projection_descent`,
  `free_base_projection_descent`). Helpers: `affineTorusAction_fst` (rfl), `descent_formula`
  (`f (rep (q y)).1 = f y.1` for invariant `f`). The descended map is
  `p x = f (representative x).1`; holomorphy by `quotient_hol_iff`. The submersion is proved in
  charts: the domain chart is the quotient chart at `x` restricted to the open set where the
  base coordinate lies in the sheet of `r` at `b₁ = (rep (rep x)).1`, the codomain chart is
  `localInverse hr b₁ ≫ chartAt b₁` (in the maximal atlas by holomorphy both ways). The fibre
  homeomorphism `ξ ↦ q (b, ξ)` is bijective by freeness of the base action; its inverse is
  continuous through the local inverse of `q`.
  Focused check `lake.sh build Lib.Geometry.Complex.TorusQuotient` →
  `Build completed successfully (8723 jobs).` Axioms: both within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N14)`.

- C2-N15 — `Lib/Topology/Covering/DiagonalQuotient.lean` (existing legacy file importing
  `Mathlib`; a new section in `namespace ComplexGeometry` appended at the end with
  `universe u v w`; already registered in `Lib.lean`; new probe block in `Lib/AxiomAudit.lean`),
  the 4 recorded outputs (`transporter_preimage`, `properlyDiscontinuous_of_compact_preimage`,
  `finite_stabilizers`, `quotient_separation`).
  Focused check `lake.sh build Lib.Topology.Covering.DiagonalQuotient` →
  `Build completed successfully (8706 jobs).` Axioms: all 4 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N15)`.

- C2-N16 — `Lib/Geometry/Complex/Surface/RotationChart.lean` (new; imports `PeriodBasics`,
  `Lib.Topology.Covering.DiagonalQuotient`, `Lib.Topology.Covering.StabilizerNeighborhood` (the
  GO-frozen cone-points supplier N36a/N36b: `preciselyInvariant_exists`, `symmetrize`);
  registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`), the 26 recorded outputs
  (`localOrbitRel`, `RotationChart` with constructor and 21 fields, `rotationChart_exists`,
  `rotationQuotient`, `rotationQuotient_mk` (rfl)). Construction: the derivative character
  `χ(h) = (u ∘ h ∘ u⁻¹)'(0)` (multiplicative by the chain rule on the precisely invariant stable
  neighbourhood `N`), the average `φ = |H|⁻¹ Σ χ(h)⁻¹ u ∘ h` (equivariant by reindexing,
  derivative 1 at `s`), the inverse function theorem
  (`HasStrictFDerivAt.toOpenPartialHomeomorph`) restricted to where `φ ∘ u⁻¹` has nonzero
  derivative (holomorphic inverse by `OpenPartialHomeomorph.hasDerivAt_symm` and
  `DifferentiableOn.contDiffOn`), then restriction to `W ∩ φ⁻¹(ball ρ)` with
  `W = ⋂_h h⁻¹(source)` stable and `ball ρ ⊆ φ(W)`; the image of `χ` is `rootsOfUnity n` by
  cardinality (`Complex.card_rootsOfUnity`). Helpers: `rotationPower`,
  `rotationPower_respects`; `rotationQuotient` is open by the open mapping theorem for
  `z ↦ z ^ n`.
  Focused check `lake.sh build Lib.Geometry.Complex.Surface.RotationChart` →
  `Build completed successfully.` Axioms: all 26 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N16)`.

- C2-N17 — `Lib/Geometry/Complex/Surface/Quotient.lean` (new; registered in `Lib.lean`, probed
  in `Lib/AxiomAudit.lean`), the 9 recorded outputs. Construction: `localEmbed` (the local orbit
  space of a rotation disc → `S / G`, an open embedding), `surfaceOrbitChart` = inverse of that
  embedding ≫ `rotationQuotient` ≫ inclusion of the disc; charts of `surfaceQuotientAtlas` are
  all orbit charts, the preferred one at `x` is that of `rotationChartAt x` (a rotation chart at
  `x.out` adapted to `centeredChart`, the preferred chart translated to vanish there). Transitions
  (`orbitChart_trans_contDiffOn`): away from the centre through `local_root_branch`, at the centre
  by `powerSeries_descent` (well defined `H w = f(root w)`, holomorphic off `0` through a local
  root branch, continuous at `0`, removable singularity). Helpers: `holomorphic_local_inverse`
  (one-variable inverse function theorem with holomorphic inverse), `local_root_branch`,
  `surface_contMDiffAt_of_chartRep`, `surface_chartRep_of_contMDiffAt` (local copies under new
  names, since `PeriodFamily` is not in the import frontier), `localEmbed`
  (+ `_isOpenEmbedding`, `_range`), `localQuotient_nonempty`, `surfaceOrbitChart_apply`,
  `surfaceOrbitChart_symm_pow`, `surfaceOrbitChart_target_pow`, `mem_saturation_iff`,
  `orbitChart_comp_differentiableAt`, `centeredChart` (+ `_spec`), `rotationChartAt`.
  Focused check `lake.sh build Lib.Geometry.Complex.Surface.Quotient` →
  `Build completed successfully.` Axioms: all 9 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N17)`.

- C2-N18 — `Lib/Geometry/Complex/Surface/PeriodProjection.lean` (new; imports `TorusQuotient`,
  `Surface.Quotient`; registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`), the 7 recorded
  outputs. Helpers: `transition_differentiableAt`, `not_isSubmersionAt_of_hasFDerivAt_zero`
  (a map whose chart representation has vanishing derivative is not a submersion: the
  submersion charts factor the representation as transition ∘ projection ∘ transition, whose
  derivative is surjective — Mathlib's `IsSubmersionAt` has no differential API yet),
  `torusProductAtlas` (`ℂ × (ℂ ⧸ Λ)` with the product structure), `involution_hol`. The
  example: the action of `Multiplicative (ZMod 2)` by `(z, w) ↦ (-z, w + t)`, free since
  `t ∉ Λ`; `X` = orbit space, `c = quotientAtlas`, `p [z, w] = z²`; in the quotient chart at
  `q (0,0)` the representation of `p` is `w ↦ w.1²`.
  `orbit_fibre_homeomorph`: continuous bijection from a compact space to a Hausdorff space.
  Focused check `lake.sh build Lib.Geometry.Complex.Surface.PeriodProjection` →
  `Build completed successfully.` Axioms: all 7 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N18)`.

- C2-N19 — `Lib/Geometry/Complex/AffineTorsor.lean` (new; imports `TorusQuotient`,
  `DiagonalQuotient`; registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`), the 26
  recorded outputs. Construction notes: coverings `base_isQuotientCoveringMap`,
  `total_isQuotientCoveringMap` (free and proper from the base; `V ⧸ Λ` Hausdorff and locally
  compact through `torus_t2_locallyCompact`); `baseQuotientAtlas`/`affineQuotientAtlas` are
  `quotientAtlas`; `proper_affine_descent`: holomorphy and submersion from N14
  `free_base_projection_descent` (its `p` is identified with `affineProjection`), properness by
  `DiagonalQuotient.proper_of_localTrivializations` with the slice trivializations
  (`exists_slice`, `affine_slice_aux`, `slice_isOpenEmbedding`). Fibre products:
  `pairTorusAction D₁ D₂` on `B × (T × T)`, holomorphic for `torusPairAtlas` through the doubled
  family (`pair_covariant`, `pair_affineSectionOn`, `pairTorusAction_holomorphic`),
  `pairOrbit_homeomorph` (orbit space of the doubled family ≅ fibre product; inverse continuous
  through slices), `pairsAtlas` = transport of `pairQuotientAtlas`; `torsorPairsAtlas`,
  `linearPairsAtlas` are `pairsAtlas`; `torsorAction` = `pairSum ∘ Φ⁻¹`. Fibres:
  `fibreHomeo`, `descendedHomeo`, `descendedFibreAtlas` = transport of the fibre torus over
  `y.out`; `descended_fibre` through `fibre_affine_hol` (the linear part read in the preferred
  frames is complex linear, `fibreLinear`). Other helpers: `affineAction_snd_one/_mul`,
  `affineProjection_continuous`, `affine_continuousConstSMul`, `affine_fibre_homeomorph`,
  `affineOrbitMk_inj`, `affineOrbit_rep`, `holComp`, `frameAt_fibreJ`.
  Focused check `lake.sh build Lib.Geometry.Complex.AffineTorsor` →
  `Build completed successfully (8725 jobs).` Axioms: all 26 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N19)`.

- C2-N20 — `Lib/Geometry/Complex/TorsorSection.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 8 recorded outputs. Helpers: `section_local_lift` (a holomorphic
  section of the torus family lifts locally, through a local inverse of the covering, to a
  holomorphic affine section), `section_translation_hol` (translation by a holomorphic section
  is holomorphic: `affine_contMDiffAt` with linear part `id` locally, then quotient descent),
  `neg_section_hol`, `descended_translation_hol`. `section_comparison`: `x ↦ x - σ b` and its
  inverse descend; `equivariantSection_iff_section` (⇐): the fibre coordinate of the section
  over `b`, continuous through a slice, holomorphic through a local inverse
  (`ComplexManifold.lifts_eventuallyEq`). `affineSelfPairsAtlas = pairsAtlas P D D`;
  `section_group_operations` from the descended translations, the fibrewise sum and
  `pairOrbitHomeomorph`.
  Focused check `lake.sh build Lib.Geometry.Complex.TorsorSection` →
  `Build completed successfully.` Axioms: all 8 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N20)`.

- C2-N21 — `Lib/Geometry/Complex/Examples/NontrivialTorsor.lean` (new; registered in `Lib.lean`,
  probed in `Lib/AxiomAudit.lean`), the 14 recorded outputs. Discreteness and fullness via
  `squareLattice = span ℤ (range Complex.basisOneI)` (Mathlib `ZSpan` instances). The quotient
  covering is built directly (`square_isQuotientCoveringMap`, the disjointness neighbourhood is a
  ball of radius 1/4 times the torus). Properness: the quotient is the image of a compact set
  (`exists_square_reduction`), the torus is Hausdorff. Submersion: restricted quotient chart and
  the local inverse of `mkQ` at the base coordinate (`mkQ_localInverse_mem_maximalAtlas`).
  No section: lift `s ∘ mkQ` through the covering (`existsUnique_continuousMap_lifts`), the base
  coordinate differs from `z` by a constant lattice vector (`lattice_valued_const`), the fibre
  coordinate lifts to an entire function (`torus_lift_differentiable`) contradicting
  `no_entire_affine_lift_aux` (Liouville on `f'`, then parity of real parts). Focused check
  `lake.sh build Lib.Geometry.Complex.Examples.NontrivialTorsor` green; axioms of all 14 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N21)`.

- C2-N22 — `Lib/Geometry/Complex/BaseChange.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 11 recorded outputs. `restrictedAtlas` is Mathlib's open-subset
  charted space; `pullbackFamily` composes local frames with `f`; `pullbackTotalAtlas` is
  transported along `pullbackTorusHomeomorph`, so `torus_base_change` is
  `transport_biholomorph`. `vector_base_change` is `affine_contMDiffAt` with linear part `id`
  (covariant by `R.decompose`) and zero translation. `torus_restriction`: forward through
  `quotient_hol_iff` and `hol_restricted_iff` (Mathlib `liftPropWithinAt_subtypeVal_comp_iff`);
  inverse through a local inverse of the lattice cover and `restrict_vector_hol` (period charts
  over a base chart restricted to `U` with the restricted frame `restrictFrame`: the map is the
  identity in charts). Focused check `lake.sh build Lib.Geometry.Complex.BaseChange` green;
  axioms of all 11 within [propext, Classical.choice, Quot.sound]. Commit: see git log
  `(C2-N22)`.

- C2-N23 — `Lib/Geometry/Complex/FlatBundle.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 20 recorded outputs (two structures with constructors and fields,
  `affine_bundle_complex`, `flat_vector_bundle_complex`). Generic layer: submersions under
  partial diffeomorphisms (`isSubmersionAt_comp_partialDiffeomorph`,
  `isSubmersionAt_partialDiffeomorph_comp`), fixed complement in finite dimension
  (`isSubmersionAtOfComplement_of_isSubmersionAt`), `glue_pieces` (C1
  `openEmbeddingCoverAtlas` / `openEmbeddingCover_isManifold`, transitions holomorphic at each
  point), `bundle_projection`, `bundle_isProperMap` (Mathlib `IsOpenCover`
  closed-map locality). Transitions: `torus_transition_hol` / `vector_transition_hol` — over the
  transition set `O` the restricted families (`subOpens`, `nested_*_hol`) are related by
  `affine_contMDiffAt`, frame coordinates bridged by `pullback_frame_coord_hol`, read through
  `torus_restriction` / `vector_restriction`. Focused check `lake.sh build
  Lib.Geometry.Complex.FlatBundle` green; axioms of all 20 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N23)`.

- C2-N24 — `Lib/Geometry/Complex/AffineDifferential.lean` (new; registered in `Lib.lean`, probed
  in `Lib/AxiomAudit.lean`), the 8 recorded outputs. `affineTranslation_differentials` by
  Mathlib `hasMFDerivAt_fst/snd`, `HasMFDerivAt.add/sub/prodMk` in the product model (after
  `modelWithCornersSelf_prod`; the instance mismatch `ModelProd` vs `E × V` is closed by `exact`
  through definitional unfolding, not `rw`). `translatedTensor_split_iff` via
  `translatedTensor_formula` and `affineSection_iff_differential` with `h = id` (named
  `E V W F` arguments because of the recorded `include`). Helper `smooth_continuous`. Focused
  check `lake.sh build Lib.Geometry.Complex.AffineDifferential` green; axioms of all 8 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N24)`.

- C2-N25 — `Lib/Geometry/Complex/PeriodPlane/Alternating.lean` (new; registered in `Lib.lean`,
  probed in `Lib/AxiomAudit.lean`), the 18 recorded outputs. `alternating_compatibility`: the
  bilinear form `Ω ∘ (J × J) - Ω` vanishes on the real form hence everywhere
  (`bilin_eq_zero_of_embed`), and `Ω` commutes with conjugation (`bilin_conjMap`).
  `HasInertia` calculus: `hasInertia_congr/comp/prod` with `finAppendEquiv`.
  `normalizedPlane_transverse` by `Submodule.isCompl_iff_disjoint` (both planes have dimension
  `n`, the conjugate plane is the kernel for `conj Z`); `normalized_J_coordinates` by injectivity
  of normalized coordinates (`normalizedCoordinate_injective`). Focused check `lake.sh build
  Lib.Geometry.Complex.PeriodPlane.Alternating` green; axioms of all 18 within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N25)`.

- C2-N26 (partial; `matrix_input_equivalence` RETURNED to Stage 5, see Blocked) —
  `Lib/Geometry/Complex/MatrixInput.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), 12 of the 13 recorded outputs: the structure with constructor and
  fields, `ofQuotientMatrices` (planes are the kernels; transversality `ker_transverse`, rank
  `ker_finrank`, local frames `kernel_localFrame` = the frame construction of
  `kernel_holomorphic` on an open set), `ofQuotientMatrices_kernel`,
  `period_choice_independent` (`vectorAtlas_unique` with the fibre identity holomorphic,
  `fibreAtlas_id_hol`). Focused check `lake.sh build Lib.Geometry.Complex.MatrixInput` green;
  axioms of the 12 within [propext, Classical.choice, Quot.sound]. Commit: see git log
  `(C2-N26)`.

- C2-N27 — `Center/Native/Complex/PeriodInput.lean` (new, CHARGED; registered in `Center.lean`,
  imported and probed in `Center/Proof/AxiomAudit.lean`), the 12 recorded outputs. `realForm`
  from the coordinate maps `piOfRealCLM/piReCLM/piImCLM` of N25; `monodromy` is
  `Matrix.mulVecLin (paperData.linRepReal g)`; `PeriodInput` is the recorded supplier record (no
  instance asserted). Focused check `lake.sh build Center.Native.Complex.PeriodInput` green;
  axioms of all 12 within [propext, Classical.choice, Quot.sound]. Commit: see git log
  `(C2-N27)`.

- C2-N28 — `Center/Native/Complex/PeriodFamily.lean` (new, CHARGED; registered in
  `Center.lean`, imported and probed in `Center/Proof/AxiomAudit.lean`), the 7 recorded outputs.
  `deck_holomorphic` by `affine_contMDiffAt` (deck elements are affine lifts with constant
  translation; `gamma_holomorphic` via Mathlib `UpperHalfPlane.contMDiff_smul`).
  `periodOpenAtlas` = `quotientAtlas` of the period structure modelled on `ℂ³` through
  `tripleModelEquiv` (C1 `modelChange`, `hol_modelChange`). `open_real_compatible` by
  `CoveringQuotient.contMDiff_of_comp` both ways over the chain
  `ℂ³-model ↔ period ↔ real product ↔ native totalChart` (`vectorAtlas_real_compatible`,
  `realProduct_total_compatible`, `hol_real`). `coarseBaseAtlas` = `surfaceQuotientAtlas`
  (N17). Focused check `lake.sh build Center.Native.Complex.PeriodFamily` green; axioms of all 7
  within [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N28)`.

- C2-N29 — `Center/Native/Complex/AttachingInput.lean` (new, CHARGED; registered in
  `Center.lean`, imported and probed in `Center/Proof/AxiomAudit.lean`), the 7 recorded outputs.
  `closedRealization` is `Glue.chartedSpace` / `Glue.isManifold` of
  `Lib.Geometry.Manifold.Gluing.OpenEmbedding` with the two recorded transition hypotheses
  (nonemptiness of `MappingTorus × Collar` from an explicit point). Focused check `lake.sh
  build Center.Native.Complex.AttachingInput` green; axioms of all 7 within
  [propext, Classical.choice, Quot.sound]. Closure of `closedRealization`: 53580 constants,
  0 from `Shared.Proof.LCP`, 0 from `Hopf`. Commit: see git log `(C2-N29)`.

- C2-N30 — `Lib/Geometry/Complex/DiscreteFamily.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 6 recorded outputs, with the recorded imports only:
  `discreteTranslation` / `discrete_isQuotientCoveringMap` (Mathlib
  `AddSubgroup.isAddQuotientCoveringMap_of_comm`, fibre product as in N08) give
  `discreteAtlas` = `quotientAtlas` of the period structure. Separation from an open ball around
  `0`; finiteness from closed discrete ∩ compact; properness through the compact difference set
  `snd L - snd K`. Focused check `lake.sh build Lib.Geometry.Complex.DiscreteFamily` green;
  axioms of all 6 within [propext, Classical.choice, Quot.sound]. Commit: see git log
  `(C2-N30)`.

## In progress

- none

- Review fixes (2026-10-22), commit `53466a45`: findings 1 (N09 `shearAtlas` chart is the
  conjugate shear), 4 (N24 `omit`s), 5 (fibre translations shared through `PeriodQuotient`),
  7 (six dead helpers), 9 (`git diff --check`), 10 (`hol_modelChange`, `hol_real_at`, `hol_real`
  moved to Lib), 23 (`squareShift_mem` docstring); finding 3 filed as a Stage-5 return. Details,
  the Stage-5 returns and the check lines: receipt section "Review fixes (2026-10-22)".

## Next

- Packet complete (N01–N30; N26 `matrix_input_equivalence` returned to Stage 5), review fixes
  applied. Receipt: `COMPLEX-C2-STAGE6.md`. Coordinator: merge; Stage 5 takes the N26 universe
  and the returns listed in the receipt.

## Blocked

- RETURN Stage 5 — C2-N26 `ComplexGeometry.matrix_input_equivalence`. As recorded,
  `∃ D : QuotientMatrixInput (F := F) a R, …` leaves the universe of `QuotientMatrixInput.Index`
  unconstrained; Lean generalizes it to a fresh universe parameter `u_1`, so the elaborated
  statement asserts matrix input indexed in every universe, including universes below that of
  `B`. The frame construction gives an index in `Type uB` (`ULift B`); a cover of an arbitrary
  base (only `[TopologicalSpace B]` in this section) by frame domains indexed in a smaller
  universe is not available. Proposed fix: write the existential as
  `∃ D : QuotientMatrixInput.{uB} (F := F) a R` (or `.{max u uB}`), after which the proof is
  the quotient frames `frameAt P b` indexed by `ULift B` (domains, matrices, `Q.kernel`,
  `frameRealEquiv` bijectivity). The other 12 outputs of N26 are committed; no recorded
  consumer uses `matrix_input_equivalence`.
