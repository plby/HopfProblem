# K6 holomorphic graph normalization — Stage 6 receipt

Model: Claude Opus 5.5 (effort: high). Seat `seat/stage6-algebra-K6`, worktree
`/home/goblin/hopf-stage6-algebra-K6`.

## Inputs verified before editing

- `sha256sum LIB_HOLOMORPHIC_GRAPH_NORMALIZATION_LEDGER.md` =
  `6128171e7ccd2bd150f434caef57cf1f3a587dac72b0909f19893d5ac1933e77` (equals the reviewed hash).
- Textbook `0072139e3daa00fd7b26d87b52e4f80936f2db8104190665df60566c07c2566a`, decomposition
  `5b7b768e859b73b29f239919cc9603e0d6615644581a1f65e0e6914cff23ccff` (equal to the handoff).
- `git rev-parse HEAD` = `896ca931f4696f62daef2c42acc09c5e60053ec9` (center/native).

## Boundaries

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B01 | c624aebc | `HolomorphicGraph.quotientMap`, `HolomorphicGraph.graphFrame`, `HolomorphicGraph.kernelPlane`, `HolomorphicGraph.rowPlane`, `HolomorphicGraph.quotientMap_apply`, `HolomorphicGraph.graphFrame_apply`, `HolomorphicGraph.kernelPlane_eq_graph`, `HolomorphicGraph.kernelPlane_eq_range`, `HolomorphicGraph.kernelProjection`, `HolomorphicGraph.kernelProjection_apply`, `HolomorphicGraph.rowRestriction`, `HolomorphicGraph.rowRestriction_apply`, `HolomorphicGraph.plane_finranks` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 13 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B02 | a42f9f1a | `HolomorphicGraph.HolVec`, `HolomorphicGraph.HolLinear`, `HolomorphicGraph.HolPlane`, `HolomorphicGraph.column_normalization`, `HolomorphicGraph.column_frame_formula`, `HolomorphicGraph.holomorphic_kernel`, `HolomorphicGraph.holVec_iff_c2HolOn` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 7 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B03 | 4704e795 | `HolomorphicGraph.row_normalization`, `HolomorphicGraph.row_frame_formula`, `HolomorphicGraph.holomorphic_row`, `HolomorphicGraph.kernelPlane_injective`, `HolomorphicGraph.rowPlane_injective` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B04 | 5852e6de | `HolomorphicGraph.quotient_normalization`, `HolomorphicGraph.quotient_restriction_iff`, `HolomorphicGraph.same_kernel_unique_target`, `HolomorphicGraph.quotient_frame_invariance`, `HolomorphicGraph.same_kernel_target_holomorphic` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B05 | 815e3729 | `HolomorphicGraph.HolPlaneOn`, `HolomorphicGraph.graph_domain_open`, `HolomorphicGraph.graph_holomorphic_pullback`, `HolomorphicGraph.relative_normalization`, `HolomorphicGraph.relative_coordinate_change`, `HolomorphicGraph.tautological_misses_fixed_chart` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 6 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B06 | 24deacb7 | `HolomorphicGraph.annihilator_factorization`, `HolomorphicGraph.annihilator_kernel`, `HolomorphicGraph.annihilator_graph` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B07 | 0c834d1e | `HolomorphicGraph.annihilator_finrank`, `HolomorphicGraph.double_annihilator`, `HolomorphicGraph.annihilator_row` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B08 | 18e90101 | `HolomorphicGraph.restrictAnnihilator`, `HolomorphicGraph.restrictAnnihilator_apply`, `HolomorphicGraph.dual_transversality`, `HolomorphicGraph.dual_transversality_of_rank` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B09 | 34d4cb5b | `HolomorphicGraph.holomorphic_annihilator`, `HolomorphicGraph.perfect_pairing_annihilator`, `HolomorphicGraph.perfect_pairing_double`, `HolomorphicGraph.perfect_pairing_complement` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B10 | dc4977be | `HolomorphicGraph.annihilator_map`, `HolomorphicGraph.annihilator_equivariance_iff`, `HolomorphicGraph.dual_action_pairing`, `HolomorphicGraph.pullback_pairing`, `HolomorphicGraph.dual_matrix_dictionary` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B11 | 1b4c060f | `HolomorphicGraph.blockDenominator`, `HolomorphicGraph.blockNumerator`, `HolomorphicGraph.blockTransform`, `HolomorphicGraph.block_factorization`, `HolomorphicGraph.block_domain_iff`, `HolomorphicGraph.block_planes`, `HolomorphicGraph.active_graph`, `HolomorphicGraph.block_transform_holomorphic` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 8 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B12 | 17e70e39 | `HolomorphicGraph.block_comp`, `HolomorphicGraph.block_inverse`, `HolomorphicGraph.swap_boundary`, `HolomorphicGraph.block_identity` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B13 | cd36c140 | `HolomorphicGraph.quotientFactor`, `HolomorphicGraph.graph_equivariance_iff`, `HolomorphicGraph.quotient_cocycle`, `HolomorphicGraph.quotientFactor_holomorphic` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B14 | afd59c4e | `HolomorphicGraph.firstLinearPairing`, `HolomorphicGraph.positiveIndex`, `HolomorphicGraph.negativeIndex`, `HolomorphicGraph.inertia`, `HolomorphicGraph.real_change_conjugation`, `HolomorphicGraph.real_change_transversality`, `HolomorphicGraph.transported_pairing`, `HolomorphicGraph.real_change_inertia`, `HolomorphicGraph.transported_isotropy` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 9 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B15 | 3bd62d0c | `HolomorphicGraph.IsIsotropic`, `HolomorphicGraph.IsLagrangian`, `HolomorphicGraph.isotropic_half_dim`, `HolomorphicGraph.graphMatrix`, `HolomorphicGraph.quotientMatrix`, `HolomorphicGraph.isotropic_block_equations`, `HolomorphicGraph.graph_isotropic_matrix`, `HolomorphicGraph.row_isotropic_matrix` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 8 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B16 | 6393251b | `HolomorphicGraph.musical`, `HolomorphicGraph.musical_apply`, `HolomorphicGraph.musical_lagrangian`, `HolomorphicGraph.scaled_dual_lagrangian`, `HolomorphicGraph.musical_matrix`, `HolomorphicGraph.musical_toMatrix` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 6 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B17 | 15b0996c | `HolomorphicGraph.CVector`, `HolomorphicGraph.RVector`, `HolomorphicGraph.matrixKernel`, `HolomorphicGraph.matrixRow`, `HolomorphicGraph.realQuotient`, `HolomorphicGraph.real_transversality`, `HolomorphicGraph.conjugate_graph_mem` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 7 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B18 | b72f230f | `HolomorphicGraph.realQuotientInverse`, `HolomorphicGraph.realQuotient_inverse`, `HolomorphicGraph.realQuotientInverse_smooth` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B19 | 2e3ec4e1 | `HolomorphicGraph.groupedOrder`, `HolomorphicGraph.interleave`, `HolomorphicGraph.interleave_apply`, `HolomorphicGraph.real_determinant_orders` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B20 | 038edf36 | `HolomorphicGraph.graphComplexStructure`, `HolomorphicGraph.graphComplexStructure_square`, `HolomorphicGraph.graphComplexStructure_eigen`, `HolomorphicGraph.graphComplexStructure_unique`, `HolomorphicGraph.graphComplexStructure_smooth` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B21 | f6dd0130 | `HolomorphicGraph.kernelHermitian`, `HolomorphicGraph.hermitian_radical`, `HolomorphicGraph.realConjugation`, `HolomorphicGraph.intrinsicHermitian`, `HolomorphicGraph.intrinsic_hermitian_radical` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B22 | 6eec1952 | `HolomorphicGraph.rowHermitian`, `HolomorphicGraph.musical_hermitian_scale` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B23 | c2a9f877 | `HolomorphicGraph.hermitian_inertia`, `HolomorphicGraph.inertia_congruence`, `HolomorphicGraph.inertia_scaling`, `HolomorphicGraph.inertia_locally_constant`, `HolomorphicGraph.inertia_connected` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B24 | ec0b84a8 | `HolomorphicGraph.realPositiveIndex`, `HolomorphicGraph.realInertia`, `HolomorphicGraph.graph_metric`, `HolomorphicGraph.graph_metric_pairing` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B25 | 20c42187 | `HolomorphicGraph.split_symplectic_graph` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B26 | adb7faa7 | `HolomorphicGraph.weightedCross`, `HolomorphicGraph.weightedForm`, `HolomorphicGraph.weightedGraph`, `HolomorphicGraph.weighted_locus` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B27 | a59cb8fa | `HolomorphicGraph.weightedSymplecticGraph`, `HolomorphicGraph.weighted_coordinates` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B28 | b42a4184 | `HolomorphicGraph.weighted_determinants`, `HolomorphicGraph.weighted_complete_square`, `HolomorphicGraph.weighted_sign_dictionary`, `HolomorphicGraph.weighted_zero_t` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B29 | 95c41c37 | `RiemannSurface.invariant_neighborhood`, `RiemannSurface.invariant_local_quotient` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B30 | d9a484c2 | `RiemannSurface.effective_rotation` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B31 | 28262fba | `RiemannSurface.quotient_separation` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B32 | 59cbf8dd | `RiemannSurface.quotient_countability`, `RiemannSurface.quotient_open_countability` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B33 | d43125c8 | `RiemannSurface.coarseAtlas`, `RiemannSurface.coarse_chart_holomorphic` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B34 | 5dcacd39 | `RiemannSurface.discrete_complement_connected`, `RiemannSurface.surface_cover_prerequisites` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B37 | 2ba8c577 | `RiemannSurface.covering_hausdorff` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B40 | d5c0b8fc | `RiemannSurface.punctured_domain_not_simplyConnected` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B41 | 0f7243af | `RiemannSurface.plane_pullback`, `RiemannSurface.local_graph_pullback` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B42 | e9737336 | `RiemannSurface.equivariant_plane_descent` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B43 | 99b2c3f5 | `RiemannSurface.essentialGraph`, `RiemannSurface.essential_graph_invariant`, `RiemannSurface.essential_graph_no_extension`, `RiemannSurface.continuous_extension_unique`, `RiemannSurface.extension_equivariant`, `RiemannSurface.lineTopology`, `RiemannSurface.graphLineCompactification`, `RiemannSurface.graphLineCompactification_submodule`, `RiemannSurface.essential_graph_no_projective_extension`, `RiemannSurface.holomorphic_plane_extension_unique`, `RiemannSurface.holomorphic_plane_extension_equivariant` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 11 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B44 | b971d8ef | `RiemannSurface.holomorphic_logarithm`, `RiemannSurface.logarithm_periods`, `RiemannSurface.logarithm_descent_iff`, `RiemannSurface.holomorphic_log_descent` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B47 | 389f0d0b | `Center.Native.Complex.GraphNormalization.nativeHomologyCoordinates`, `Center.Native.Complex.GraphNormalization.nativeCohomologyCoordinates`, `Center.Native.Complex.GraphNormalization.nativeHomologyCoordinates_tmul`, `Center.Native.Complex.GraphNormalization.nativeCohomologyCoordinates_tmul`, `Center.Native.Complex.GraphNormalization.nativeHomologyForm`, `Center.Native.Complex.GraphNormalization.nativeCohomologyForm`, `Center.Native.Complex.GraphNormalization.native_form_dictionary`, `Center.Native.Complex.GraphNormalization.nativeRealCoordinates`, `Center.Native.Complex.GraphNormalization.nativeRealCoordinates_tmul`, `Center.Native.Complex.GraphNormalization.nativeComplexification`, `Center.Native.Complex.GraphNormalization.nativeComplexification_tmul`, `Center.Native.Complex.GraphNormalization.nativeEvaluation`, `Center.Native.Complex.GraphNormalization.nativeEvaluation_coordinates` | `lake.sh build Center.Native.Complex.GraphNormalization` green; ledger signatures identical | 13 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B36 | 13b4caad | `RiemannSurface.PathCover`, `RiemannSurface.pathCoverNeighborhood`, `RiemannSurface.pathCoverTopology`, `RiemannSurface.pathCoverBase`, `RiemannSurface.pathCoverProjection`, `RiemannSurface.pathCoverAtlas`, `RiemannSurface.universal_path_cover`, `RiemannSurface.intermediateMap`, `RiemannSurface.intermediate_cover`, `RiemannSurface.holomorphic_cover_localInverse` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 10 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B38 | 3d643eaa | `RiemannSurface.surface_fundamentalGroup_countable`, `RiemannSurface.path_cover_countability`, `RiemannSurface.overlap_components_countable` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B39 | 5e09d68b | `RiemannSurface.TraversalGroup`, `RiemannSurface.endpointHom`, `RiemannSurface.endpointHom_apply`, `RiemannSurface.prepend`, `RiemannSurface.traversal_mul`, `RiemannSurface.intermediate_equivariance`, `RiemannSurface.endpoint_exact`, `RiemannSurface.intermediateRel`, `RiemannSurface.intermediateQuotientEquiv`, `RiemannSurface.intermediateQuotientEquiv_mk`, `RiemannSurface.intermediateQuotientAtlas`, `RiemannSurface.intermediate_quotient_biholomorphic`, `RiemannSurface.intermediate_quotient_projection_holomorphic` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 13 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B45 | 3f0f6918 | `RiemannSurface.TwicePuncturedPlane`, `RiemannSurface.IsPositiveMeridian`, `RiemannSurface.IsPositiveInfinityMeridian`, `RiemannSurface.pair_of_pants_marking`, `RiemannSurface.traversalMap`, `RiemannSurface.traversalMap_apply` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 6 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B46 | dee480b7 | `RiemannSurface.peripheral_normal_closure` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |

## Returns and supplier waits

- **B35 / N35 — RETURN to Stage 1–3 (false as stated): `RiemannSurface.regular_principal_cover`
  and `RiemannSurface.restrict_free_locus`.** Their context has only `[TopologicalSpace S]` with
  `[ContinuousConstSMul G S] [ProperlyDiscontinuousSMul G S]` (and `[IsCancelSMul G S]` resp. freeness
  on `O`), no `[T2Space S]` and no `[LocallyCompactSpace S]`. Counterexample: `S = ℝ` with the
  cocountable topology and `G = Multiplicative ℚ` acting by translations. Translations are
  homeomorphisms, the action is free, and it is properly discontinuous in Mathlib's sense, since
  compact subsets of an uncountable cocountable space are finite and a free action moves a finite
  `K` onto a finite `L` for at most `|K| |L|` elements. But any two nonempty open sets meet, so no
  neighbourhood `U` of a point satisfies `g • U ∩ U = ∅` for `g ≠ 1`, and the `disjoint` field of
  `IsQuotientCoveringMap` fails; with `O = ⊤` the same space refutes `restrict_free_locus`. Mathlib's
  `isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul` assumes
  `[LocallyCompactSpace E] [T2Space E]`; adding `[T2Space S] [LocallyCompactSpace S]` to both records
  (as N29 and N31 already carry) makes them provable (for `restrict_free_locus`, applied to the open
  subspace `O`). The other two outputs of N35 (`regular_local_inverse`, `power_not_covering`) are
  true, but the boundary is stopped as the brief directs. No later K6 node consumes the two false
  outputs (N36, N39 and N46 take the covering property as a hypothesis; N54 is the existing native
  theorem).

## Actual supplier signatures

Every existing declaration named in the ledger's dependency lists, Stage-4 table and section-4
check list (the 96 existing APIs, the C2 `ComplexGeometry` declarations, the Cone
`StabilizerNeighborhood` contracts and the native outputs) was `#check`ed against HEAD
`896ca931` before the first boundary, importing exactly the section-4 provider modules together
with `Lib.Geometry.Complex.PeriodPlane`, `Lib.Geometry.Complex.Surface.Quotient` and
`Center.Native.Lattice`. All resolve; there is no supplier wait. The verbatim output follows.

```text
Center.Native.V : Type
Center.Native.eu : Center.Native.Λ
Center.Native.ew : Center.Native.Λ
Center.Native.eγ : Center.Native.Λ
Center.Native.eδ : Center.Native.Λ
Center.Native.isPathConnected_regularLocus : IsPathConnected Center.Native.regularLocus
Center.Native.isQuotientCoveringMap_regularMk : IsQuotientCoveringMap Center.Native.regularMk Center.Native.Γ
Center.Native.isQuotientCoveringMap_regularMkOpen : IsQuotientCoveringMap Center.Native.regularMkOpen Center.Native.Γ
Center.Native.regularBaseHomeo : ↑Center.Native.regularBase ≃ₜ ↥Center.Native.regularOpen
Center.Native.regularMk (z : ↑Center.Native.regularLocus) : ↑Center.Native.regularBase
Center.Native.regularMkOpen (z : ↑Center.Native.regularLocus) : ↥Center.Native.regularOpen
Center.Native.regularMkOpen_eq : Center.Native.regularMkOpen = ⇑Center.Native.regularBaseHomeo ∘ Center.Native.regularMk
Center.Native.Λ : Type
Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt.{u} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {c : ℂ} (hd : ∀ᶠ (z : ℂ) in nhdsWithin c {c}ᶜ, DifferentiableAt ℂ f z)
  (hc : ContinuousAt f c) : AnalyticAt ℂ f c
Complex.conjCLE : ℂ ≃L[ℝ] ℂ
Complex.imCLM : ℂ →L[ℝ] ℝ
Complex.isAddQuotientCoveringMap_exp :
  IsAddQuotientCoveringMap (fun z => ⟨Complex.exp z, ⋯⟩) ↥(AddSubgroup.zmultiples (2 * ↑Real.pi * Complex.I))
Complex.reCLM : ℂ →L[ℝ] ℝ
ContMDiff.comp.{u_1, u_2, u_3, u_4, u_5, u_6, u_7, u_8, u_9, u_10} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
  {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [TopologicalSpace M] {E' : Type u_5} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {M' : Type u_7}
  [TopologicalSpace M'] {E'' : Type u_8} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type u_9}
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type u_10} [TopologicalSpace M''] [ChartedSpace H M]
  [ChartedSpace H' M'] [ChartedSpace H'' M''] {f : M → M'} {n : WithTop ℕ∞} {g : M' → M''} (hg : ContMDiff I' I'' n g)
  (hf : ContMDiff I I' n f) : ContMDiff I I'' n (g ∘ f)
ContinuousConstSMul.secondCountableTopology.{u_4, u_5} {Γ : Type u_4} [Group Γ] {T : Type u_5} [TopologicalSpace T]
  [MulAction Γ T] [SecondCountableTopology T] [ContinuousConstSMul Γ T] :
  SecondCountableTopology (Quotient (MulAction.orbitRel Γ T))
ContinuousLinearMap.toLinearMap.{u_1, u_2, u_3, u_4} {R : Type u_1} {S : Type u_2} [Semiring R] [Semiring S]
  {σ : R →+* S} {M : Type u_3} [TopologicalSpace M] [AddCommMonoid M] {M₂ : Type u_4} [TopologicalSpace M₂]
  [AddCommMonoid M₂] [Module R M] [Module S M₂] (self : M →SL[σ] M₂) : M →ₛₗ[σ] M₂
CoveringQuotient.contMDiff_of_comp.{u_1, u_2, u_3, u_4, u_5, u_6, u_7, u_8} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
  {E : Type u_2} {M : Type u_3} {Q : Type u_4} {G : Type u_5} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G] [MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G) {F : Type u_6} {H : Type u_7} {N : Type u_8} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners 𝕜 F H) (n : WithTop ℕ∞)
  [IsManifold (modelWithCornersSelf 𝕜 E) n M] {f : Q → N} (hf : ContMDiff (modelWithCornersSelf 𝕜 E) I n (f ∘ q)) :
  ContMDiff (modelWithCornersSelf 𝕜 E) I n f
CoveringQuotient.localInverse_holomorphic.{u_1, u_2, u_3, u_4} {E : Type u_1} {M : Type u_2} {Q : Type u_3}
  {G : Type u_4} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q]
  [Group G] [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G) (n : WithTop ℕ∞)
  [IsManifold (modelWithCornersSelf ℂ E) n M]
  (hG : ∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) n fun x => g • x) (a : M) :
  ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) n (↑(CoveringQuotient.localInverse hq a))
    (CoveringQuotient.localInverse hq a).source
Equiv.Perm.sign.{u} {α : Type u} [DecidableEq α] [Fintype α] : Equiv.Perm α →* ℤˣ
FreeGroup.of.{u} {α : Type u} (x : α) : FreeGroup α
FundamentalGroup.VanKampen.Cocone.TwoOpenCover.pushoutEquiv.{u_1} {X : Type u_1} [TopologicalSpace X]
  (D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover X) : D.Pushout ≃* FundamentalGroup X D.base
FundamentalGroup.mul_def.{u_1} {X : Type u_1} [TopologicalSpace X] {x : X} {p q : FundamentalGroup X x} :
  p * q = Path.Homotopic.Quotient.trans q p
IsCoveringMap.isSeparatedMap.{u_1, u_2} {E : Type u_1} {X : Type u_2} [TopologicalSpace E] [TopologicalSpace X]
  {f : E → X} (hf : IsCoveringMap f) : IsSeparatedMap f
IsCoveringMap.liftPath.{u_1, u_2} {E : Type u_1} {X : Type u_2} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (cov : IsCoveringMap p) (γ : C(↑unitInterval, X)) (e : E) (γ_0 : γ 0 = p e) : C(↑unitInterval, E)
IsCoveringMap.monodromy.{u_1, u_2} {E : Type u_1} {X : Type u_2} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (cov : IsCoveringMap p) {x y : X} (γ : Path.Homotopic.Quotient x y) : ↑(p ⁻¹' {x}) → ↑(p ⁻¹' {y})
IsQuotientCoveringMap.fundamentalGroupToMulOpposite.{u_1, u_2, u_4} {E : Type u_1} {X : Type u_2} [TopologicalSpace E]
  [TopologicalSpace X] {p : E → X} {G : Type u_4} [Group G] [MulAction G E] (hp : IsQuotientCoveringMap p G) {x : X}
  (e : ↑(p ⁻¹' {x})) : FundamentalGroup X x →* Gᵐᵒᵖ
IsQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective.{u_1, u_2, u_4} {E : Type u_1} {X : Type u_2}
  [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {G : Type u_4} [Group G] [MulAction G E]
  (hp : IsQuotientCoveringMap p G) {x : X} (e : ↑(p ⁻¹' {x})) [PathConnectedSpace E] :
  Function.Surjective ⇑(hp.fundamentalGroupToMulOpposite e)
IsQuotientCoveringMap.homeomorph_comp.{u_1, u_2, u_3, u_4} {E : Type u_1} {X : Type u_2} [TopologicalSpace E]
  [TopologicalSpace X] {f : E → X} {G : Type u_3} [Group G] [MulAction G E] (hf : IsQuotientCoveringMap f G)
  {Y : Type u_4} [TopologicalSpace Y] (φ : X ≃ₜ Y) : IsQuotientCoveringMap (⇑φ ∘ f) G
IsQuotientCoveringMap.ker_fundamentalGroupToMulOpposite.{u_1, u_2, u_4} {E : Type u_1} {X : Type u_2}
  [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {G : Type u_4} [Group G] [MulAction G E]
  (hp : IsQuotientCoveringMap p G) {x : X} (e : ↑(p ⁻¹' {x})) :
  (hp.fundamentalGroupToMulOpposite e).ker = (⋯.monodromyPerm x).ker
LinearEquiv.ofBijective.{u_1, u_3, u_5, u_7} {R : Type u_1} {R₂ : Type u_3} {M : Type u_5} {M₂ : Type u_7} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] {module_M : Module R M} {module_M₂ : Module R₂ M₂} {σ₁₂ : R →+* R₂}
  {σ₂₁ : R₂ →+* R} (f : M →ₛₗ[σ₁₂] M₂) [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] (hf : Function.Bijective ⇑f) :
  M ≃ₛₗ[σ₁₂] M₂
LinearMap.BilinForm.IsAlt.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (B : LinearMap.BilinForm R M) : Prop
LinearMap.BilinForm.Nondegenerate.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M]
  [Module R M] (B : LinearMap.BilinForm R M) : Prop
LinearMap.comp_assoc.{u_2, u_3, u_4, u_9, u_10, u_11, u_14, u_15} {R₁ : Type u_2} {R₂ : Type u_3} {R₃ : Type u_4}
  {M₁ : Type u_9} {M₂ : Type u_10} {M₃ : Type u_11} [Semiring R₁] [Semiring R₂] [Semiring R₃] [AddCommMonoid M₁]
  [AddCommMonoid M₂] [AddCommMonoid M₃] {module_M₁ : Module R₁ M₁} {module_M₂ : Module R₂ M₂} {module_M₃ : Module R₃ M₃}
  {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] {R₄ : Type u_14}
  {M₄ : Type u_15} [Semiring R₄] [AddCommMonoid M₄] [Module R₄ M₄] {σ₃₄ : R₃ →+* R₄} {σ₂₄ : R₂ →+* R₄} {σ₁₄ : R₁ →+* R₄}
  [RingHomCompTriple σ₂₃ σ₃₄ σ₂₄] [RingHomCompTriple σ₁₃ σ₃₄ σ₁₄] [RingHomCompTriple σ₁₂ σ₂₄ σ₁₄] (f : M₁ →ₛₗ[σ₁₂] M₂)
  (g : M₂ →ₛₗ[σ₂₃] M₃) (h : M₃ →ₛₗ[σ₃₄] M₄) : (h ∘ₛₗ g) ∘ₛₗ f = h ∘ₛₗ g ∘ₛₗ f
LinearMap.dualMap.{u_1, u_2, u_3} {R : Type u_1} {M₁ : Type u_2} {M₂ : Type u_3} [CommSemiring R] [AddCommMonoid M₁]
  [Module R M₁] [AddCommMonoid M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂) : Module.Dual R M₂ →ₗ[R] Module.Dual R M₁
LinearMap.dualMap_surjective_of_injective.{u_3, u_4, u_5} {K : Type u_3} {V₁ : Type u_4} {V₂ : Type u_5} [Field K]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] {f : V₁ →ₗ[K] V₂} (hf : Function.Injective ⇑f) :
  Function.Surjective ⇑f.dualMap
LinearMap.graph_eq_ker_coprod.{u, y, z} {R : Type u} {M₃ : Type y} {M₄ : Type z} [Semiring R] [AddCommGroup M₃]
  [AddCommGroup M₄] [Module R M₃] [Module R M₄] (g : M₃ →ₗ[R] M₄) : g.graph = ((-g).coprod LinearMap.id).ker
LinearMap.graph_eq_range_prod.{u, v, w} {R : Type u} {M : Type v} {M₂ : Type w} [Semiring R] [AddCommMonoid M]
  [AddCommMonoid M₂] [Module R M] [Module R M₂] (f : M →ₗ[R] M₂) : f.graph = (LinearMap.id.prod f).range
LinearMap.quotKerEquivRange.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} {M₂ : Type u_3} [Ring R] [AddCommGroup M]
  [AddCommGroup M₂] [Module R M] [Module R M₂] (f : M →ₗ[R] M₂) : (M ⧸ f.ker) ≃ₗ[R] ↥f.range
LinearMap.range_dualMap_eq_dualAnnihilator_ker.{u_3, u_4, u_5} {K : Type u_3} {V₁ : Type u_4} {V₂ : Type u_5} [Field K]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] (f : V₁ →ₗ[K] V₂) :
  f.dualMap.range = f.ker.dualAnnihilator
LinearMap.range_eq_top.{u_1, u_2, u_5, u_6} {R : Type u_1} {R₂ : Type u_2} {M : Type u_5} {M₂ : Type u_6} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {τ₁₂ : R →+* R₂}
  [RingHomSurjective τ₁₂] {f : M →ₛₗ[τ₁₂] M₂} : f.range = ⊤ ↔ Function.Surjective ⇑f
LinearMap.toMatrix_transpose.{u_1, u_2, u_3, u_4, u_5} {K : Type u_1} {V₁ : Type u_2} {V₂ : Type u_3} {ι₁ : Type u_4}
  {ι₂ : Type u_5} [CommSemiring K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {B₁ : Module.Basis ι₁ K V₁} {B₂ : Module.Basis ι₂ K V₂}
  (u : V₁ →ₗ[K] V₂) :
  (LinearMap.toMatrix B₂.dualBasis B₁.dualBasis) (Module.Dual.transpose u) = ((LinearMap.toMatrix B₁ B₂) u).transpose
Matrix.IsHermitian.apply.{u_1, u_4} {α : Type u_1} {n : Type u_4} [Star α] {A : Matrix n n α} (h : A.IsHermitian)
  (i j : n) : star (A j i) = A i j
Matrix.det_fin_two.{v} {R : Type v} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0
Matrix.det_fromBlocks_zero₂₁.{v, u_1, u_2} {m : Type u_1} {n : Type u_2} [DecidableEq n] [Fintype n] [DecidableEq m]
  [Fintype m] {R : Type v} [CommRing R] (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
  (Matrix.fromBlocks A B 0 D).det = A.det * D.det
Matrix.fromBlocks_multiply.{u_1, u_2, u_3, u_4, u_5, u_6, u_12} {l : Type u_1} {m : Type u_2} {n : Type u_3}
  {o : Type u_4} {p : Type u_5} {q : Type u_6} {α : Type u_12} [Fintype l] [Fintype m] [NonUnitalNonAssocSemiring α]
  (A : Matrix n l α) (B : Matrix n m α) (C : Matrix o l α) (D : Matrix o m α) (A' : Matrix l p α) (B' : Matrix l q α)
  (C' : Matrix m p α) (D' : Matrix m q α) :
  Matrix.fromBlocks A B C D * Matrix.fromBlocks A' B' C' D' =
    Matrix.fromBlocks (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D')
Matrix.mulVec_injective_iff_isUnit.{u, u_3} {m : Type u} [DecidableEq m] {K : Type u_3} [Field K] [Fintype m]
  {A : Matrix m m K} : Function.Injective A.mulVec ↔ IsUnit A
Matrix.mul_nonsing_inv.{u', v} {n : Type u'} {α : Type v} [Fintype n] [DecidableEq n] [CommRing α] (A : Matrix n n α)
  (h : IsUnit A.det) : A * A⁻¹ = 1
Matrix.nonsing_inv_mul.{u', v} {n : Type u'} {α : Type v} [Fintype n] [DecidableEq n] [CommRing α] (A : Matrix n n α)
  (h : IsUnit A.det) : A⁻¹ * A = 1
Matrix.transpose_mul.{v, u_1, u_2, u_3} {l : Type u_1} {m : Type u_2} {n : Type u_3} {α : Type v} [AddCommMonoid α]
  [CommMagma α] [Fintype n] (M : Matrix m n α) (N : Matrix n l α) : (M * N).transpose = N.transpose * M.transpose
Module.evalEquiv.{u_3, u_4} (R : Type u_3) (M : Type u_4) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module.IsReflexive R M] : M ≃ₗ[R] Module.Dual R (Module.Dual R M)
Monoid.Coprod.{u_1, u_2} (M : Type u_1) (N : Type u_2) [MulOneClass M] [MulOneClass N] : Type (max u_1 u_2)
MulAction.isOpenQuotientMap_quotientMk.{u_4, u_5} {Γ : Type u_4} [Group Γ] {T : Type u_5} [TopologicalSpace T]
  [MulAction Γ T] [ContinuousConstSMul Γ T] : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Γ T))
OnePoint.equivProjectivization.{u_1} (K : Type u_1) [DivisionRing K] [DecidableEq K] :
  OnePoint K ≃ Projectivization K (Fin 2 → K)
Path.Homotopic.Quotient.trans.{u} {X : Type u} [TopologicalSpace X] {x₀ x₁ x₂ : X} (P₀ : Path.Homotopic.Quotient x₀ x₁)
  (P₁ : Path.Homotopic.Quotient x₁ x₂) : Path.Homotopic.Quotient x₀ x₂
Projectivization.finrank_submodule.{u_1, u_2} {K : Type u_1} {V : Type u_2} [DivisionRing K] [AddCommGroup V]
  [Module K V] (v : Projectivization K V) : Module.finrank K ↥v.submodule = 1
Projectivization.mk.{u_1, u_2} (K : Type u_1) {V : Type u_2} [DivisionRing K] [AddCommGroup V] [Module K V] (v : V)
  (hv : v ≠ 0) : Projectivization K V
Projectivization.mk'.{u_1, u_2} (K : Type u_1) {V : Type u_2} [DivisionRing K] [AddCommGroup V] [Module K V]
  (v : { v // v ≠ 0 }) : Projectivization K V
Projectivization.submodule.{u_1, u_2} {K : Type u_1} {V : Type u_2} [DivisionRing K] [AddCommGroup V] [Module K V]
  (v : Projectivization K V) : Submodule K V
ProperlyDiscontinuousSMul.exists_nhds_disjoint_image.{u_4, u_5} (Γ : Type u_4) {T : Type u_5} [TopologicalSpace T]
  [SMul Γ T] [ProperlyDiscontinuousSMul Γ T] [T2Space T] [LocallyCompactSpace T] [ContinuousConstSMul Γ T] (x : T) :
  ∃ U ∈ nhds x, ∀ (γ : Γ), γ • x ≠ x → Disjoint ((fun x => γ • x) '' U) U
PuncturedPlaneCyclic.puncturedBallFundamentalGroupEquiv (r : ℝ) (hr : 0 < r) :
  FundamentalGroup (↥PuncturedPlaneCyclic.Plane) PuncturedPlaneCyclic.base ≃*
    FundamentalGroup (PuncturedPlaneCyclic.PuncturedBall r)
      ((PuncturedPlaneCyclic.puncturedBallHomeomorph r hr) PuncturedPlaneCyclic.base)
PuncturedPlaneCyclic.puncturedBall_pathConnectedSpace (r : ℝ) (hr : 0 < r) :
  PathConnectedSpace (PuncturedPlaneCyclic.PuncturedBall r)
Set.Countable.isPathConnected_compl_of_one_lt_rank.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (h : 1 < Module.rank ℝ E) {s : Set E} (hs : s.Countable) :
  IsPathConnected sᶜ
StabilizerNeighborhood.Neighborhood.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
  (p : B) : Type v
StabilizerNeighborhood.baseChart.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p) :
  C(MulAction.orbitRel.Quotient ↥(MulAction.stabilizer G p) ↥U.domain, DiagonalQuotient.BaseSpace G B)
StabilizerNeighborhood.baseChart_mk.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p) (x : ↥U.domain) :
  (StabilizerNeighborhood.baseChart G B p U) ⟦x⟧ = DiagonalQuotient.baseQuotient G B ↑x
StabilizerNeighborhood.baseChart_openEmbedding.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B]
  [MulAction G B] [ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p) :
  Topology.IsOpenEmbedding ⇑(StabilizerNeighborhood.baseChart G B p U)
StabilizerNeighborhood.baseImage.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p) :
  TopologicalSpace.Opens (DiagonalQuotient.BaseSpace G B)
StabilizerNeighborhood.neighborhoodAction.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B]
  [MulAction G B] [ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p) :
  MulAction ↥(MulAction.stabilizer G p) ↥U.domain
StabilizerNeighborhood.neighborhoodContinuous.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B]
  [MulAction G B] [ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p) :
  ContinuousConstSMul ↥(MulAction.stabilizer G p) ↥U.domain
StabilizerNeighborhood.preciselyInvariant_exists.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B]
  [MulAction G B] [ContinuousConstSMul G B] (p : B) [T2Space B] [LocallyCompactSpace B] [ProperlyDiscontinuousSMul G B]
  (O : TopologicalSpace.Opens B) (hp : p ∈ O) :
  ∃ U, p ∈ U ∧ U ≤ O ∧ ∀ g ∉ MulAction.stabilizer G p, Disjoint ((fun x => g • x) '' ↑U) ↑U
StabilizerNeighborhood.symmetrize.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] (p : B) [Finite ↥(MulAction.stabilizer G p)] (U : TopologicalSpace.Opens B) (hp : p ∈ U)
  (hU : ∀ g ∉ MulAction.stabilizer G p, Disjoint ((fun x => g • x) '' ↑U) ↑U) :
  StabilizerNeighborhood.Neighborhood G B p
StabilizerNeighborhood.symmetrize_domain.{u, v} (G : Type u) (B : Type v) [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] (p : B) [Finite ↥(MulAction.stabilizer G p)] (U : TopologicalSpace.Opens B) (hp : p ∈ U)
  (hU : ∀ g ∉ MulAction.stabilizer G p, Disjoint ((fun x => g • x) '' ↑U) ↑U) :
  ↑(StabilizerNeighborhood.symmetrize G B p U hp hU).domain = ⋂ h, (fun x => ↑h • x) '' ↑U
Subgroup.normalClosure.{u_1} {G : Type u_1} [Group G] (s : Set G) : Subgroup G
Submodule.comap.{u_1, u_3, u_5, u_7} {R : Type u_1} {R₂ : Type u_3} {M : Type u_5} {M₂ : Type u_7} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂} (f : M →ₛₗ[σ₁₂] M₂)
  (p : Submodule R₂ M₂) : Submodule R M
Submodule.finrank_quotient_add_finrank.{u, u_1} {R : Type u_1} {M : Type u} [Ring R] [AddCommGroup M] [Module R M]
  [HasRankNullity.{u, u_1} R] [StrongRankCondition R] [Module.Finite R M] (N : Submodule R M) :
  Module.finrank R (M ⧸ N) + Module.finrank R ↥N = Module.finrank R M
Submodule.liftQ.{u_1, u_2, u_3, u_4} {R : Type u_1} {M : Type u_2} [Ring R] [AddCommGroup M] [Module R M]
  (p : Submodule R M) {R₂ : Type u_3} {M₂ : Type u_4} [Ring R₂] [AddCommGroup M₂] [Module R₂ M₂] {τ₁₂ : R →+* R₂}
  (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ f.ker) : M ⧸ p →ₛₗ[τ₁₂] M₂
Submodule.map.{u_1, u_3, u_5, u_7} {R : Type u_1} {R₂ : Type u_3} {M : Type u_5} {M₂ : Type u_7} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
  [RingHomSurjective σ₁₂] (f : M →ₛₗ[σ₁₂] M₂) (p : Submodule R M) : Submodule R₂ M₂
Subspace.dualAnnihilator_dualCoannihilator_eq.{u_1, u_2} {K : Type u_1} {V : Type u_2} [Field K] [AddCommGroup V]
  [Module K V] {W : Subspace K V} : (Submodule.dualAnnihilator W).dualCoannihilator = W
Subspace.dual_finrank_eq.{u_1, u_2} {K : Type u_1} {V : Type u_2} [Field K] [AddCommGroup V] [Module K V] :
  Module.finrank K (Module.Dual K V) = Module.finrank K V
Subspace.finrank_add_finrank_dualAnnihilator_eq.{u_1, u_2} {K : Type u_1} {V : Type u_2} [Field K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] (W : Subspace K V) :
  Module.finrank K ↥W + Module.finrank K ↥(Submodule.dualAnnihilator W) = Module.finrank K V
Subspace.isCompl_dualAnnihilator.{u_1, u_2} {K : Type u_1} {V₁ : Type u_2} [Field K] [AddCommGroup V₁] [Module K V₁]
  {W W' : Subspace K V₁} (h : IsCompl W W') : IsCompl (Submodule.dualAnnihilator W) (Submodule.dualAnnihilator W')
TensorProduct.tmul.{u_1, u_7, u_8} (R : Type u_1) [CommSemiring R] {M : Type u_7} {N : Type u_8} [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] (m : M) (n : N) : TensorProduct R M N
TopologicalSpace.secondCountableTopology_of_countable_cover.{u, u_1} {α : Type u} [t : TopologicalSpace α]
  {ι : Sort u_1} [Countable ι] {U : ι → Set α} [∀ (i : ι), SecondCountableTopology ↑(U i)]
  (Uo : ∀ (i : ι), IsOpen (U i)) (hc : ⋃ i, U i = Set.univ) : SecondCountableTopology α
analyticAt_inverse.{u_2, u_7} {𝕜 : Type u_2} [NontriviallyNormedField 𝕜] {A : Type u_7} [NormedRing A]
  [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] (z : Aˣ) : AnalyticAt 𝕜 Ring.inverse ↑z
contDiffAt_map_inverse.{uE, uF, u_1} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} [CompleteSpace E]
  (e : E ≃L[𝕜] F) : ContDiffAt 𝕜 n ContinuousLinearMap.inverse ↑e
finSumFinEquiv {m n : ℕ} : Fin m ⊕ Fin n ≃ Fin (m + n)
isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.{u_1, u_3} {E : Type u_1} [TopologicalSpace E]
  {G : Type u_3} [Group G] [MulAction G E] [ContinuousConstSMul G E] [ProperlyDiscontinuousSMul G E]
  [LocallyCompactSpace E] [T2Space E] [IsCancelSMul G E] :
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G
sigNeg.{u_1, u_2} {R : Type u_1} {M : Type u_2} [AddCommGroup M] [CommRing R] [LinearOrder R] [Module R M]
  (Q : QuadraticForm R M) : ℕ
sigPos.{u_1, u_2} {R : Type u_1} {M : Type u_2} [AddCommGroup M] [CommRing R] [LinearOrder R] [Module R M]
  (Q : QuadraticForm R M) : ℕ
sigPos_isGreatest.{u_1, u_2} {R : Type u_1} {M : Type u_2} [AddCommGroup M] [CommRing R] [LinearOrder R] [Module R M]
  (Q : QuadraticForm R M) [Module.Finite R M] [StrongRankCondition R] :
  IsGreatest {r | ∃ V, Module.finrank R ↥V = r ∧ (QuadraticMap.restrict Q V).PosDef} (sigPos Q)
t2Space_of_properlyDiscontinuousSMul_of_t2Space.{u_4, u_5} {Γ : Type u_4} [Group Γ] {T : Type u_5} [TopologicalSpace T]
  [MulAction Γ T] [T2Space T] [LocallyCompactSpace T] [ContinuousConstSMul Γ T] [ProperlyDiscontinuousSMul Γ T] :
  T2Space (Quotient (MulAction.orbitRel Γ T))
ComplexGeometry.Atlas.{u, uE} (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Type u) [TopologicalSpace X] :
  Type (max u uE)
ComplexGeometry.Bihol.{u, v, uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X ≃ₜ Y) : Prop
ComplexGeometry.ComplexStructure.{uV} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] : Type uV
ComplexGeometry.Hol.{u, v, uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop
ComplexGeometry.HolOn.{u, v, uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) (U : Set X) : Prop
ComplexGeometry.RealForm.{uV, uW} (V : Type uV) [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Type uW)
  [NormedAddCommGroup W] [NormedSpace ℂ W] : Type (max uV uW)
ComplexGeometry.RotationChart.{u, v} {S : Type v} [TopologicalSpace S] {G : Type u} [Group G] [MulAction G S]
  (a : ComplexGeometry.Atlas ℂ S) (s : S) (u : OpenPartialHomeomorph S ℂ) : Type (max u v)
ComplexGeometry.Smooth.{u, v, uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop
ComplexGeometry.Submersive.{u, v, uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop
ComplexGeometry.complex_differentiable_iff.{uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
  DifferentiableAt ℂ f x ↔ ∃ A, ContinuousLinearMap.restrictScalars ℝ A = fderiv ℝ f x
ComplexGeometry.conjugate.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (P : Submodule ℂ W) : Submodule ℂ W
ComplexGeometry.contDiffAt_chartRep_of_contMDiffAt_hol.{u, v, w, uB} {X : Type u} [NormedAddCommGroup X]
  [NormedSpace ℂ X] {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Type w} [TopologicalSpace M]
  [ChartedSpace X M] {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N] {f : M → N} {x : M}
  (hf : ContMDiffAt (modelWithCornersSelf ℂ X) (modelWithCornersSelf ℂ Y) 1 f x) :
  ContDiffAt ℂ 1 (↑(chartAt Y (f x)) ∘ f ∘ ↑(chartAt X x).symm) (↑(chartAt X x) x)
ComplexGeometry.holomorphic_inverse_chart {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : ContDiffOn ℂ 1 f D) {z₀ : ℂ}
  (hz₀ : z₀ ∈ D) (hd : deriv f z₀ ≠ 0) : ∃ ψ, ↑ψ = f ∧ z₀ ∈ ψ.source ∧ ψ.source ⊆ D ∧ ContDiffOn ℂ 1 (↑ψ.symm) ψ.target
ComplexGeometry.holomorphic_real_smooth.{uE, uF} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F}
  (hf : ContDiff ℂ 1 f) : ContDiff ℝ (↑⊤) f
ComplexGeometry.localOrbitRel.{u, v} {S : Type v} (G : Type u) [Group G] [MulAction G S] (U : Set S) : Setoid ↑U
ComplexGeometry.mem_conjugate.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (P : Submodule ℂ W) (w : W) :
  w ∈ ComplexGeometry.conjugate R P ↔ R.embed (R.re w) - Complex.I • R.embed (R.im w) ∈ P
ComplexGeometry.mem_negativePlane.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (J : ComplexGeometry.ComplexStructure)
  (w : W) :
  w ∈ ComplexGeometry.negativePlane R J ↔ R.embed (↑J (R.re w)) + Complex.I • R.embed (↑J (R.im w)) = -Complex.I • w
ComplexGeometry.negativePlane.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (J : ComplexGeometry.ComplexStructure) :
  Submodule ℂ W
ComplexGeometry.negativePlane_equiv.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : { P // IsCompl P (ComplexGeometry.conjugate R P) }) :
  ComplexGeometry.negativePlane R ((ComplexGeometry.planeComplexStructureEquiv R) P) = ↑P
ComplexGeometry.planeComplexStructureEquiv.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [FiniteDimensional ℝ V]
  [FiniteDimensional ℂ W] : { P // IsCompl P (ComplexGeometry.conjugate R P) } ≃ ComplexGeometry.ComplexStructure
ComplexGeometry.plane_half_dimension.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W) (hP : IsCompl P (ComplexGeometry.conjugate R P)) :
  Module.finrank ℝ V = 2 * Module.finrank ℂ ↥P
ComplexGeometry.powerSeries_descent (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ)
  (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hi : ∀ (z : ℂ), z ^ m = 1 → ∀ w ∈ Metric.ball 0 r, f (z * w) = f w) :
  ∃ H, DifferentiableOn ℂ H (Metric.ball 0 (r ^ m)) ∧ ∀ z ∈ Metric.ball 0 r, f z = H (z ^ m)
ComplexGeometry.quotient_intertwines.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W) (hP : IsCompl P (ComplexGeometry.conjugate R P)) (v : V) :
  P.mkQ (R.embed (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) v)) = Complex.I • P.mkQ (R.embed v)
ComplexGeometry.realQuotientEquiv.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (P : Submodule ℂ W)
  (hP : IsCompl P (ComplexGeometry.conjugate R P)) : V ≃ₗ[ℝ] W ⧸ P
ComplexGeometry.realQuotientEquiv_apply.{uV, uW} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type uW}
  [NormedAddCommGroup W] [NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W) (hP : IsCompl P (ComplexGeometry.conjugate R P)) (v : V) :
  (ComplexGeometry.realQuotientEquiv R P hP) v = P.mkQ (R.embed v)
ComplexGeometry.real_bijective_kernel_period.{uV, uW, uF} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (R : ComplexGeometry.RealForm V W) (L : W →L[ℂ] F)
  (hL : Function.Bijective fun v => L (R.embed v)) :
  Function.Surjective ⇑L ∧
    IsCompl (↑L).ker (ComplexGeometry.conjugate R (↑L).ker) ∧ Module.finrank ℂ ↥(↑L).ker = Module.finrank ℂ F
ComplexGeometry.rotationChart_exists.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) (s : S)
  (u : OpenPartialHomeomorph S ℂ) (hs : s ∈ u.source) (hz : ↑u s = 0)
  (hu : ComplexGeometry.HolOn a.charts inferInstance (↑u) u.source)
  (hui : ComplexGeometry.HolOn inferInstance a.charts (↑u.symm) u.target) :
  Nonempty (ComplexGeometry.RotationChart a s u)
ComplexGeometry.rotationQuotient.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S) {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u) :
  Quotient (ComplexGeometry.localOrbitRel G c.coordinate.source) ≃ₜ ↑(Metric.ball 0 (c.radius ^ c.order))
ComplexGeometry.rotationQuotient_mk.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S) {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u)
  (p : ↑c.coordinate.source) : ↑((ComplexGeometry.rotationQuotient a c) ⟦p⟧) = ↑c.coordinate ↑p ^ c.order
ComplexGeometry.saturated_coordinate.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) {s : S}
  {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u) :
  (∀ (g : G),
      ∀ p ∈ (fun x => g • x) '' c.coordinate.source,
        ↑(ComplexGeometry.surfaceOrbitChart a c) ⟦p⟧ = ↑c.coordinate (g⁻¹ • p) ^ c.order) ∧
    ComplexGeometry.HolOn a.charts inferInstance (fun p => ↑(ComplexGeometry.surfaceOrbitChart a c) ⟦p⟧)
      (⋃ g, (fun x => g • x) '' c.coordinate.source)
ComplexGeometry.surfaceOrbitChart.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S) {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u) :
  OpenPartialHomeomorph (MulAction.orbitRel.Quotient G S) ℂ
ComplexGeometry.surfaceOrbitChart_holomorphic.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
  [ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) {s : S} {u : OpenPartialHomeomorph S ℂ}
  (c : ComplexGeometry.RotationChart a s u) :
  ComplexGeometry.HolOn (ComplexGeometry.surfaceQuotientAtlas a hG).charts inferInstance
      (↑(ComplexGeometry.surfaceOrbitChart a c)) (ComplexGeometry.surfaceOrbitChart a c).source ∧
    ComplexGeometry.HolOn inferInstance (ComplexGeometry.surfaceQuotientAtlas a hG).charts
      (↑(ComplexGeometry.surfaceOrbitChart a c).symm) (ComplexGeometry.surfaceOrbitChart a c).target
ComplexGeometry.surfaceOrbitChart_source.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S) {s : S}
  {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u) :
  (ComplexGeometry.surfaceOrbitChart a c).source = Quotient.mk (MulAction.orbitRel G S) '' c.coordinate.source
ComplexGeometry.surfaceQuotientAtlas.{u, v} {S : Type v} [TopologicalSpace S] {G : Type u} [Group G] [MulAction G S]
  [ContinuousConstSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) [T2Space S] [SecondCountableTopology S]
  [ProperlyDiscontinuousSMul G S] : ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S)
ComplexGeometry.surfaceQuotientAtlas_unique.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
  [ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p)
  (c : ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S))
  (hc :
    ∀ (s : S) (u : OpenPartialHomeomorph S ℂ) (r : ComplexGeometry.RotationChart a s u),
      ComplexGeometry.HolOn c.charts inferInstance (↑(ComplexGeometry.surfaceOrbitChart a r))
          (ComplexGeometry.surfaceOrbitChart a r).source ∧
        ComplexGeometry.HolOn inferInstance c.charts (↑(ComplexGeometry.surfaceOrbitChart a r).symm)
          (ComplexGeometry.surfaceOrbitChart a r).target) :
  ComplexGeometry.Hol c.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts id ∧
    ComplexGeometry.Hol (ComplexGeometry.surfaceQuotientAtlas a hG).charts c.charts id
ComplexGeometry.surface_invariant_descent.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) (f : S → ℂ)
  (hf : ComplexGeometry.Hol a.charts inferInstance f) (hi : ∀ (g : G) (p : S), f (g • p) = f p) :
  ∃ F, ComplexGeometry.Hol (ComplexGeometry.surfaceQuotientAtlas a hG).charts inferInstance F ∧ ∀ (p : S), F ⟦p⟧ = f p
ComplexGeometry.surface_quotient_holomorphic.{u, v} {S : Type v} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) :
  ComplexGeometry.Hol a.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts (Quotient.mk (MulAction.orbitRel G S))
```

## Reuse-only records N54–N56 (no commit)

The three records name existing native declarations; they were checked at the final head by
elaborating the recorded types against the landed constants (`example : <recorded type> := <name>`)
and printing their axioms. All resolve with the recorded types; no file changes.

```text
isQuotientCoveringMap_regularMk : IsQuotientCoveringMap regularMk Γ
regularBaseHomeo : ↑regularBase ≃ₜ ↥regularOpen
regularMkOpen_eq : regularMkOpen = ⇑regularBaseHomeo ∘ regularMk
isQuotientCoveringMap_regularMkOpen : IsQuotientCoveringMap regularMkOpen Γ
isPathConnected_regularLocus : IsPathConnected regularLocus
'Center.Native.isQuotientCoveringMap_regularMk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Center.Native.regularMkOpen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Center.Native.isQuotientCoveringMap_regularMkOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Center.Native.isPathConnected_regularLocus' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Final check and closure lines

Head after B46: `dee480b7` (all boundaries B01–B47 except B35 green; B48–B53 handed to K7;
N54–N56 reuse-only).

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10076 jobs).`; audit entries across wrapped lines:
  8042 × `[propext, Classical.choice, Quot.sound]`, 245 × `[propext, Quot.sound]`, 51 × `[propext]`,
  3 × `[Quot.sound]`, 41 × `does not depend on any axioms`; 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9697 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: no `.lean` file of `Lib/` imports Shared/Hopf/Center/W4W1/Unused; `Shared/`
  imports no Hopf/Center; `Center/` imports no Hopf; `Unused` is imported only by `Unused.lean` and
  inside `Unused/`; the two FREE files `Lib/Geometry/Complex/GraphNormalization.lean` and
  `Lib/Geometry/Complex/Surface/Covering.lean` name no project constant (no `Center.`, `Hopf`,
  `Shared.`, `W4W1`, `LCP`); no `sorry`/`axiom`/`opaque`/`native_decide` in the `.lean` files changed
  since `896ca931` (one hit: the word "axiom" in the `Lib/AxiomAudit.lean` header);
  `git diff --check 896ca931 HEAD` → no output.
- closure (`lake.sh env lean --run scripts/closure_count.lean …`):
  `Center.Native.mathoverflow_1973_of_native` (module `W4W1.NativeCircuit`) → `103200 constants`,
  0 from `Shared.Proof.LCP`, 0 from `Hopf` (unchanged: no output of this packet enters it).
  CHARGED outputs (module `Center.Native.Complex.GraphNormalization`):
  `native_form_dictionary` → `11664 constants`, `nativeEvaluation_coordinates` → `7990 constants`,
  each 0 from `Shared.Proof.LCP` and 0 from `Hopf`.
- Every boundary commit ran `lake.sh build <destination module>`, a textual comparison of every
  public declaration with its ledger block (whitespace-normalized; private helpers ignored), and
  `#print axioms` of every §3 output within `[propext, Classical.choice, Quot.sound]`.

## For the ledger

Public names are exactly the §3 outputs; every other new declaration is `private`. Recorded
binders that the proofs do not need are kept as recorded (they appear as linter warnings
`unusedVariables`/`unusedSectionVars`):

- N03: recorded section binders `[FiniteDimensional ℂ U] [FiniteDimensional ℂ W]` are unused in `row_frame_formula` (U), `holomorphic_row` (both; also duplicated by its own explicit binders: linter overlappingInstances), `kernelPlane_injective` (both), `rowPlane_injective` (U); kept as recorded (linter unusedSectionVars).
- N04: recorded section binders unused in `quotient_restriction_iff` (`[FiniteDimensional ℂ U]`), `same_kernel_unique_target` (U, W, F), `quotient_frame_invariance` (section binders); kept as recorded.
- N05: the recorded binder names `j` in `(tu : ∀ j : J, ∀ s : S, BU s ≃ₗ[ℂ] U)` and `(tw : ∀ j : J, …)` of `relative_normalization` are unreferenced (linter unusedVariables); kept as recorded.
- N05 (B05 commit): the frame argument of `column_normalization` (B02) was factored into the private `holLinear_of_frame`, now shared with `relative_normalization`; no statement changed.
- N07/N08: recorded binders unused: `double_annihilator` (`[FiniteDimensional ℂ E]`), `restrictAnnihilator_apply` (section `[FiniteDimensional ℂ U] [FiniteDimensional ℂ W]`).
- B09 commit: the restriction criteria of N08 were generalized to private lemmas for arbitrary subspaces `P Q` (used by N08 and by `perfect_pairing_complement`), and the complement-restriction argument of N04 was factored into `restrict_compl_bijective` (used by N04 and the kernel-bundle lemma); no statement changed.
- N13: the recorded hypotheses `hbase`, `hZhol`, `hAhol` of `graph_equivariance_iff` and `quotient_cocycle` are not used by the proofs (the statements are pointwise algebra); kept as recorded (linter unusedVariables).
- N14: the recorded hypothesis `hH : H.IsHermitian` of `real_change_inertia` is not used (real congruence preserves the indices of any matrix); kept as recorded.
- N16: `musical` carries the recorded explicit `[FiniteDimensional ℂ E]` besides the section one (linter overlappingInstances); the recorded hypotheses `hQ` of `musical_lagrangian` and `hB` of `scaled_dual_lagrangian` are not needed; kept as recorded.
- N17 (B17 commit): `Lib/Geometry/Complex/GraphNormalization.lean` additionally imports the existing `Lib.Geometry.Complex.PeriodPlane.Graph`, to reuse `ComplexGeometry.realGraphPeriod_bijective_iff`, `originalGraphPlane_transverse_iff` and `originalGraphPlane_conjugate` (and in N18 `realGraphInverse_left/right`) instead of re-proving them; `realQuotient` is definitionally `ComplexGeometry.realGraphPeriod`.
- N21: `IntrinsicHermitian` keeps the recorded `[FiniteDimensional ℂ E]` and `[FiniteDimensional ℝ V]` and the hypothesis `hn : Q.Nondegenerate` of `intrinsic_hermitian_radical`, none of which the proof needs (Lagrangian of the conjugate plane follows from the conjugation law alone); kept as recorded.
- N23: `hH` is unused in `inertia_congruence` and `inertia_scaling` (congruence and scaling preserve the indices of any matrix); kept as recorded.
- N24: `graph_metric_pairing` does not use the recorded `hK`, `hKn` (only isotropy and det Im Z ≠ 0 enter); kept as recorded. B24 commit factors `decompose_kernel_conj` (from the N20 uniqueness proof) and `kernelHermitian_pairing` (from N21) into private lemmas; no statement changed.
- B26 commit: the dual-form computation of `split_symplectic_graph` (N25) is factored into the private `splitDual_map`, shared with the row-isotropy lemma of N26; no statement changed.
- N29: recorded section binders `[T2Space S] [LocallyCompactSpace S] [ProperlyDiscontinuousSMul G S]` are unused in `invariant_local_quotient`; kept as recorded.
- N34: recorded `[IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S]` are unused by both theorems (only the charts and connectedness enter); kept as recorded.
- N40: `punctured_domain_not_simplyConnected` does not use `hO`, `hc`, `hreg` (a small circle around one isolated deleted point already has winding number one); kept as recorded.
- N43: `lineTopology` is a `def` of class type (as recorded), so Lean warns that it is semireducible; kept as recorded, used through `attribute [local instance]`. The ledger names `OnePoint.equivProjectivization`, which is the bare equivalence for `Fin 2 → K` (no topology, other coordinates); `graphLineCompactification` is built directly for `ℂ × ℂ` with `z ↦ [1 : -z]`, `∞ ↦ [0 : 1]`.
- N43: `essential_graph_invariant` does not use its recorded `ha : 0 < a` (the invariance holds for every `a`); kept as recorded.
- N44: `holomorphic_log_descent` does not use its recorded `hp : IsCoveringMap p` (surjectivity and the holomorphic local sections suffice); kept as recorded.
- N36: the file gains three FREE `Lib` imports beyond the ledger's N29 list: `Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover` (homotopy of paths inside a simply connected set), `Lib.Geometry.Complex.Surface.BranchedCover` (`ComplexGeometry.liftGerm_localHomeomorph_atlas` for `pathCoverAtlas`, `ComplexGeometry.liftGerm_curve_inverse` for `holomorphic_cover_localInverse`) and `Lib.Topology.Homotopy.QuotientCoveringSpace` (the recognition criterion `simplyConnectedSpace_of_fundamentalGroupToMulOpposite_injective`). `pathCoverTopology` is a `def` of class type as recorded (semireducible warning, used through `attribute [local instance]`). `pathCoverAtlas` is the pulled-back atlas chosen by `Classical.choose`. A private deck action `prependAction` of `(FundamentalGroup B b)ᵐᵒᵖ` (the same formula as N39's `prepend`) is used as a local instance.
- N38: `surface_fundamentalGroup_countable` and `overlap_components_countable` do not use the recorded `[IsManifold]`/`[T2Space]` instances (the latter also not `[ConnectedSpace]`); kept as recorded through the section variables. The countability of the fundamental group is proved directly: loops are subdivided along a countable cover by coordinate discs and rerouted through one chosen point in each of the countably many path components of the pairwise overlaps.
- N39: `intermediateQuotientAtlas` is the atlas pulled back along the homeomorphism `intermediateQuotientEquiv` (chosen by `Classical.choose`), so the biholomorphism is by construction; `intermediate_quotient_projection_holomorphic` obtains the holomorphic local inverses of `p` from `holomorphic_cover_localInverse` and connectedness of `B` from surjectivity of `p`.
- N45: the marking is constructed at the base point 1/4 and transported to an arbitrary base point by conjugation with a path. Generation: the cover by the two vertically slit planes (both simply connected, overlap with three convex components) and `TwoSimplyConnectedCover.subgroup_eq_top_of_switchClass_mem`. Freeness: a left inverse to `FreeGroup (Fin 2)` from the van Kampen lift (`TwoOpenCover.lift`) along the cover by the plane minus `[1,∞)` and minus `(-∞,0]` (simply connected, star-shaped overlap), with winding numbers about 0 and 1 computed from the exponential covering. The infinity relation is the product of the two switch classes. The commit also replaces two private cancellation lemmas of the path-cover section by the existing `FundamentalGroup.VanKampen.Cocone.PathClass` lemmas and deletes two unused private lemmas there.
- N46: `peripheral_normal_closure` does not use the recorded `ha : 2 ≤ a`, `hb : 2 ≤ b` (the orders enter only through `horders`); kept as recorded. Proof (textbook P027): the covering is transported to the twice-punctured plane (`hp.homeomorph_comp reg`); punctured discs there have cyclic fundamental group with winding numbers as exponents; the lift of a small round circle about a cone value stays in one translate of a rotation disc (C2 `RotationChart` via N30 `effective_rotation`), so the endpoint of each marked meridian generates the stabilizer of a cone point and has order `a` resp. `b`. The kernel is the image of `π₁(O)`; a null-homotopy in `S` meets finitely many deleted points, and each is filled back by van Kampen (`TwoOpenCover.lift` into a quotient group for the kernel, `inclusionHomU_surjective_of_overlapHomV_surjective` for surjectivity), so `π₁(O)` is normally generated by loops in punctured rotation discs, each mapping to a conjugate of a power `m^w` with `a ∣ w`. The free product comes from the presentation `F₂/⟨⟨x^a, y^b⟩⟩ ≅ C_a * C_b`. The B46 commit adds the FREE imports `Lib.AlgebraicTopology.FundamentalGroup.MapOfEq` and `Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity`, and shares the private ball lemma with the path-cover section.

## For the owner

All 56 K6 records are settled: N01–N34, N36–N47 are proved (46 commits), N54–N56 are the existing
native theorems (verified, no change), N48–N53 belong to K7, and N35 is returned to Stage 1–3 because
two of its outputs are false without `[T2Space S] [LocallyCompactSpace S]` (counterexample above).
The FREE part is general library mathematics: holomorphic graph normalization and its linear
algebra (N01–N28); quotients and covers of Riemann surfaces, the universal cover by path classes,
countability of the fundamental group, endpoint homomorphisms and intermediate quotients, the free
fundamental group of the twice-punctured plane, and the orbifold fundamental group `C_a * C_b` of a
plane with two cone points (N29–N46). The CHARGED part (N47) is the short native coordinate layer.
Nothing in the packet uses the old analytic construction (closure lines above).

Model and effort: Claude Opus 5.5, effort high.

## Zero-context review 2026-10-28 — notes for the ledger (coordinator)

The review `/home/goblin/s6-notes/review/stage6-algebra-K6-FABLE-REVIEW.md` returned MERGEABLE with six low,
optional items, deferred to the K6 amendment seat: two missing audit lines for the N55 reuse names; the
`Lib.lean` import placement; a possible Mathlib one-liner for `covering_hausdorff`; a local-instance
docstring note for the two class-valued defs; duplicated private lemmas in the GraphNormalization file; its
module docstring covering only N01. Ledger items it confirms: the N35 restatement with
`[T2Space S] [LocallyCompactSpace S]`; the unused recorded binders; the extra `Lib.*` imports; the
`Classical.choose` atlases and private deck action; two weak record shapes (`tautological_misses_fixed_chart`
witnessed by a single point, `block_identity` with an always-true hypothesis). Its §6 rank 1: the native Γ
is by definition `Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))`, so N46's presentation
conclusion is natively tautological — export `cone_order` + N39 surjectivity instead (~900 lines dead).


## Amendment packet 2026-10-28 (ledger aed020d4…)

Model: codex (GPT-6), effort xhigh. Seat `seat/stage6-algebra-K6-amend`, worktree
`/home/goblin/hopf-stage6-algebra-K6-amend`. Working alone. Attribution: Fabian Franz;
`Co-Authored-By: codex (xhigh) <noreply@openai.com>`;
`Codex-Session: 01a1813e-092f-7d40-b5fa-adc10259041f` (the referenced C3 brief specifies no
session trailer; this uses the established Codex trailer and this session's actual ID).

Before editing, verified HEAD `146a7854216a580a771c878ec6fd98807dade72c` and all frozen hashes:

- Ledger: `aed020d477ad853f22057f6f0e2ec8f2191d6969e5a9e13fc111db329d3727d9`.
- Textbook: `297b5d7500f5d3c955c8ae189288e34a875f7f14936b79d0960fea0b23436936`.
- Decomposition: `526814f5f358fd22826f038f9dd14eeafd14c9733933f1bae1d19648989349ec`.

Read the collaboration protocol, C3 ground rules, algebra conventions and synthesis, local
Lean protocol (handoff and Stages 6–7), frozen amendment/review and landed receipt. The later
standing rule selects scratch `/home/goblin/seats/stage6-algebra-K6-amend/scratch/`.
All Lean commands use this seat's guarded `lake.sh`, with the required git environment triple,
one build at a time. No shared package change, push or merge is authorized.

The brief's phrase “two already-landed outputs” does not describe HEAD: neither
`regular_local_inverse` nor `power_not_covering` exists there. The historical N35 return and
independent re-freeze explicitly confirm that all four names were stopped. This packet implements
all four, exactly as the verified list requires; the two unchanged *recorded types* stay unchanged.
No Stage-5 return is needed for that historical correction.

### Item 1 — principal covers and local inverses

Commit: `79138083` — `Principal coverings and holomorphic local inverses`.

Old → new: `regular_principal_cover` and `restrict_free_locus` gain
`[T2Space S] [LocallyCompactSpace S]` immediately after `[TopologicalSpace S]`, before the
G-context. `restrict_free_locus` still omits ambient `[IsCancelSMul G S]`. The complete
`regular_local_inverse` and `power_not_covering` types are unchanged from their old records;
the former's recorded `omit` prevents the new local-compactness argument from leaking into its type.
All four declaration headers and the section/omit scopes match N35 textually.

Proofs: the principal cover is Mathlib's
`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`. On the open locus, local
compactness is inherited through `O.isOpen.locallyCompactSpace`; continuity and compact
transporters restrict using `hact`, and `hfree` supplies cancellation. For the local inverse,
the atlas supplies local compactness; the principal cover supplies a local homeomorphism;
`surface_quotient_holomorphic` and `liftGerm_curve_inverse` give holomorphicity for the exact
coarse atlas. `liftGerm_power_not_inj` excludes a local homeomorphism at zero for powers > 1.
The latter two are existing FREE lemmas in the already-landed `Surface.BranchedCover` import;
no new mathematical premise, chart choice or dependency module is introduced.

Consumer changes: none; no pre-existing production call uses these names. Added all four
`#check @` and `#print axioms` pairs to `Lib/AxiomAudit.lean`.

Focused check: `lake.sh build Lib.Geometry.Complex.Surface.Covering` →
`Build completed successfully (8775 jobs).` Separate importing probe `item1-probe.lean` → exit 0.
The first compile exposed only the direction of the local-homeomorphism equality; reversing that
rewrite and its pointwise use fixed it. No signature changed.

```text
@RiemannSurface.regular_principal_cover : ∀ {S : Type u_2} [inst : TopologicalSpace S] [T2Space S]
  [LocallyCompactSpace S] {G : Type u_1} [inst_3 : Group G] [inst_4 : MulAction G S] [ContinuousConstSMul G S]
  [ProperlyDiscontinuousSMul G S] [IsCancelSMul G S], IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G S)) G
'RiemannSurface.regular_principal_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
@RiemannSurface.regular_local_inverse : ∀ {S : Type u_2} [inst : TopologicalSpace S] {G : Type u_1} [inst_1 : Group G]
  [inst_2 : MulAction G S] [inst_3 : ContinuousConstSMul G S] [inst_4 : ProperlyDiscontinuousSMul G S]
  [IsCancelSMul G S] [inst_6 : T2Space S] [inst_7 : SecondCountableTopology S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) (s : S),
  ∃ e,
    s ∈ e.source ∧
      (∀ x ∈ e.source, ↑e x = ⟦x⟧) ∧
        ComplexGeometry.HolOn a.charts (RiemannSurface.coarseAtlas a hG).charts (↑e) e.source ∧
          ComplexGeometry.HolOn (RiemannSurface.coarseAtlas a hG).charts a.charts (↑e.symm) e.target
'RiemannSurface.regular_local_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
RiemannSurface.power_not_covering : ∀ (a : ℕ), 1 < a → ¬IsLocalHomeomorph fun z => z ^ a
'RiemannSurface.power_not_covering' depends on axioms: [propext, Classical.choice, Quot.sound]
@RiemannSurface.restrict_free_locus : ∀ {S : Type u_2} [inst : TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  {G : Type u_1} [inst_3 : Group G] [inst_4 : MulAction G S] [ContinuousConstSMul G S] [ProperlyDiscontinuousSMul G S]
  (O : TopologicalSpace.Opens S) [inst_7 : MulAction G ↥O],
  (∀ (g : G) (x : ↥O), ↑(g • x) = g • ↑x) →
    (∀ x ∈ O, ∀ (g : G), g • x = x → g = 1) → IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G ↥O)) G
'RiemannSurface.restrict_free_locus' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Item 2 — nine binder drops

Commit: `21f45266` — `Generalize surface countability and descent hypotheses`.

| Record | Old → new |
|---|---|
| N38 `surface_fundamentalGroup_countable` | Omit `[IsManifold 𝓘(ℂ,ℂ) 1 B] [T2Space B]`; keep charted space, second countability and connectedness |
| N38 `overlap_components_countable` | Omit those two instances and `[ConnectedSpace B]`; keep charted space and second countability |
| N43 `essential_graph_invariant` | `(a : ℕ) (ha : 0 < a) (xi z : ℂ)` → `(a : ℕ) (xi z : ℂ)` |
| N44 `holomorphic_log_descent` | `(p : S → T) (hp : IsCoveringMap p) (hs : Function.Surjective p)` → `(p : S → T) (hs : Function.Surjective p)` |
| N46 `peripheral_normal_closure` | `(a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)` → `(a b : ℕ)` |

All five proof bodies are byte-identical. The diff consists of the two recorded `omit` lines
and three binder edits only. Every other argument and both N46 conclusions remain. The unchanged
`path_cover_countability` is included in the importing probe to certify its retained context.
All five headers and the N38 context/omit scopes were compared textually with the frozen records;
all pass, including the ConnectedSpace drop from the overlap theorem.

Consumer sweep of production Lean: the sole ordinary call is
`surface_fundamentalGroup_countable b` in `path_cover_countability`, unchanged and re-elaborated.
The five existing audit pairs retain their names. There are no external positional calls to edit.
New call forms: `overlap_components_countable U V`, `essential_graph_invariant a xi z hxi`,
`holomorphic_log_descent p hs hloc L hL hper`, and
`peripheral_normal_closure hhol O hact hfree hdisc hp full reg hreg a b horders x mark hm0 hm1`.
An explicit `@` call to the N38 outputs now omits the two/three removed instance arguments.

Focused build: `Build completed successfully (8775 jobs).` Separate importing probe:
`item2-probe.lean`, exit 0; all six axiom reports standard. Full source comparison and consumer
occurrences are retained in scratch `signature-comparison.json` and `item2-consumers.txt`.

```text
@RiemannSurface.surface_fundamentalGroup_countable : ∀ {B : Type u_1} [inst : TopologicalSpace B] [ChartedSpace ℂ B]
  [SecondCountableTopology B] [ConnectedSpace B] (b : B), Countable (FundamentalGroup B b)
'RiemannSurface.surface_fundamentalGroup_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
@RiemannSurface.path_cover_countability : ∀ {B : Type u_1} [inst : TopologicalSpace B] [inst_1 : ChartedSpace ℂ B]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 B] [T2Space B] [SecondCountableTopology B] [ConnectedSpace B] (b : B),
  SecondCountableTopology (RiemannSurface.PathCover b) ∧ PathConnectedSpace (RiemannSurface.PathCover b)
'RiemannSurface.path_cover_countability' depends on axioms: [propext, Classical.choice, Quot.sound]
@RiemannSurface.overlap_components_countable : ∀ {B : Type u_1} [inst : TopologicalSpace B] [ChartedSpace ℂ B]
  [SecondCountableTopology B] (U V : TopologicalSpace.Opens B),
  (Set.range fun x => pathComponentIn (↑U ∩ ↑V) ↑x).Countable
'RiemannSurface.overlap_components_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
RiemannSurface.essential_graph_invariant : ∀ (a : ℕ) (xi z : ℂ),
  xi ^ a = 1 → RiemannSurface.essentialGraph a (xi * z) = RiemannSurface.essentialGraph a z
'RiemannSurface.essential_graph_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
@RiemannSurface.holomorphic_log_descent : ∀ {S : Type u_1} [inst : TopologicalSpace S] [inst_1 : ChartedSpace ℂ S]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 S] [SimplyConnectedSpace S] [T2Space S] [SecondCountableTopology S]
  {T : Type u_2} [inst_6 : TopologicalSpace T] [inst_7 : ChartedSpace ℂ T] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 T]
  [T2Space T] [SecondCountableTopology T] [ConnectedSpace T] (p : S → T),
  Function.Surjective p →
    (∀ (t : T),
        ∃ e,
          t ∈ e.target ∧
            (∀ x ∈ e.source, ↑e x = p x) ∧
              ContMDiffOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 (↑e.symm) e.target) →
      ∀ (L : S → ℂ),
        ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 L →
          (∀ (x y : S), p x = p y → L y - L x = 0) →
            ∃! l, ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 l ∧ l ∘ p = L
'RiemannSurface.holomorphic_log_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
@RiemannSurface.peripheral_normal_closure : ∀ {S : Type u_2} [inst : TopologicalSpace S] [inst_1 : ChartedSpace ℂ S]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [SimplyConnectedSpace S]
  {G : Type u_1} [inst_6 : Group G] [inst_7 : MulAction G S] [ContinuousConstSMul G S] [ProperlyDiscontinuousSMul G S]
  [FaithfulSMul G S],
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 fun x => g • x) →
    ∀ (O : TopologicalSpace.Opens S) [inst_11 : MulAction G ↥O],
      (∀ (g : G) (x : ↥O), ↑(g • x) = g • ↑x) →
        (∀ (x : S), x ∈ O ↔ ∀ (g : G), g • x = x → g = 1) →
          DiscreteTopology ↑(↑O)ᶜ →
            ∀ (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G ↥O)) G)
              (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
              (reg : MulAction.orbitRel.Quotient G ↥O ≃ₜ RiemannSurface.TwicePuncturedPlane),
              (∀ (x : ↥O), ↑(reg ⟦x⟧) = full ⟦↑x⟧) →
                ∀ (a b : ℕ),
                  (∀ (x : S),
                      Nat.card ↥(MulAction.stabilizer G x) =
                        if full ⟦x⟧ = 0 then a else if full ⟦x⟧ = 1 then b else 1) →
                    ∀ (x : ↥O) (mark : FreeGroup (Fin 2) ≃* RiemannSurface.TraversalGroup ⟦x⟧),
                      RiemannSurface.IsPositiveMeridian (reg ⟦x⟧) 0
                          ((RiemannSurface.traversalMap { toFun := ⇑reg, continuous_toFun := ⋯ } ⟦x⟧)
                            (mark (FreeGroup.of 0))) →
                        RiemannSurface.IsPositiveMeridian (reg ⟦x⟧) 1
                            ((RiemannSurface.traversalMap { toFun := ⇑reg, continuous_toFun := ⋯ } ⟦x⟧)
                              (mark (FreeGroup.of 1))) →
                          (RiemannSurface.endpointHom (Quotient.mk (MulAction.orbitRel G ↥O)) hp ⟦x⟧ x ⋯).ker =
                              Subgroup.normalClosure {mark (FreeGroup.of 0) ^ a, mark (FreeGroup.of 1) ^ b} ∧
                            Nonempty (G ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)))
'RiemannSurface.peripheral_normal_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Item 3 — six existing imports

Commit: `a4f46f57` — `Holomorphic graph and surface covering import certificates`.
No Lean source or import changed; signatures and consumer calls are unchanged.

| Import | Recorded frontier / checked use |
|---|---|
| `Lib.Geometry.Complex.PeriodPlane.Graph` | N17/N18: `realGraphPeriod_bijective_iff`, `originalGraphPlane_transverse_iff`, `originalGraphPlane_conjugate`, `realGraphInverse_left/right` |
| `Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover` | N29/N36: `homotopic_of_mem`, `quotient_cast_trans`, `trans_mem` |
| `Lib.Geometry.Complex.Surface.BranchedCover` | N29/N36: `liftGerm_localHomeomorph_atlas`, `liftGerm_curve_inverse`; N35 also reuses the landed local-inverse and power-injectivity facts |
| `Lib.Topology.Homotopy.QuotientCoveringSpace` | N29/N36: `simplyConnectedSpace_of_fundamentalGroupToMulOpposite_injective`, `IsLocalHomeomorph.locallyPathConnectedSpace` |
| `Lib.AlgebraicTopology.FundamentalGroup.MapOfEq` | N29/N46: `mapOfEq_comp`, `map_eq_mapOfEq`, `mulEquivOfHomeomorph`, `mulEquivOfHomeomorph_apply`, `mapOfEq_homeomorph_surjective` |
| `Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity` | N29/N46: `inclusionHomU_surjective_of_overlapHomV_surjective`, `map_surjective_at_of_path`, `basepointChange_naturality_apply` |

All six import lines match the record fields and were already present at `146a7854`.
The separate importing supplier probe replays all 50 checked names from the freeze review,
including N43's `double_annihilator`/`holomorphic_annihilator`, N46's
`discrete_complement_connected` and N39's `endpoint_exact`: exit 0, full types in
scratch `item3-probe.log`. The existing proof uses agree with the amended dependency memberships.
No ledger is edited. N05/N12's accepted shapes, the two chosen atlases and the private local deck
action remain unchanged.

Focused command: `lake.sh build Lib.Geometry.Complex.GraphNormalization
Lib.Geometry.Complex.Surface.Covering Center.Native.Complex.GraphNormalization` →
`Build completed successfully (8777 jobs).` The transitive project import closure of the two
FREE destinations comprises 70 Lib modules, with zero forbidden imports. This count includes
the destination modules and their entire Lib frontier, rather than just the six supplier roots.
Scratch evidence: `item3-imports.json`, `item3-isolation.json`, `item3-probe.lean` and `.log`.

### Item 4 — graph identities, topology documentation and audits

Commit: this item's commit, `Share graph matrix identities and preserve their auxiliary forms`.
Old → new signatures: unchanged for all 140 public GraphNormalization declarations, the topology
definitions, `covering_hausdorff` and the N55 reuse names. The 140 headers match the frozen ledger
and `146a7854` textually. All section contexts remain unchanged. Only private proof factoring and
the order of `graph_metric_pairing` relative to its consumer change.

The six hygiene items are accounted for individually:

1. Added `#check @` and `#print axioms` for `Center.Native.regularBaseHomeo` and
   `Center.Native.regularMkOpen_eq` in the Center audit.
2. Moved the two K6 imports into the Complex geometry group of `Lib.lean`, immediately after
   `PeriodPlane` and `Surface.Quotient`, respectively. Imported modules are unchanged.
3. Retained `covering_hausdorff`: the suggested `IsCoveringMap.t2Space` does not exist in the
   pinned Mathlib (also established by the freeze review). No speculative replacement was applied.
4. Added local-instance usage notes to `pathCoverTopology` and `lineTopology`; their definitions,
   reducibility and `attribute [local instance]` uses are unchanged.
5. Consolidated the private graph algebra:
   - Moved the existing general `map_ofReal_mul'` before its first consumer; all former
     `map_ofReal_mul` calls use it.
   - Moved the existing `weightedCross_det` before `weighted_locus` and reused it there,
     removing the duplicate inline proof. It remains a live shared helper, so is not retired.
   - Factored the repeated inverse-square-root rescaling into `inv_sqrt_abs_mul_self`, used
     in both Hermitian diagonalization and real diagonal inertia.
   - Put the original auxiliary pairing proof directly in the public `graph_metric_pairing`,
     before `graph_metric`; the latter now calls the public name.
   - Replaced `realChangeEquiv` and `matrixEquiv` uses by `Matrix.toLinearEquiv'` with
     `Matrix.invertibleOfIsUnitDet`. The conjugation identity uses its defining matrix action.
   The distinct complex/real positivity and holomorphic/smooth determinant proofs are left in
   their recorded settings; no generalized field or calculus interface is introduced.
6. Extended the module docstring through normalization, annihilators, block changes, real and
   Hermitian algebra, complex structures, metrics and the weighted rank-two chart.

Preservation: five retired landed private declarations moved verbatim to
`Unused/Geometry/Complex/GraphNormalization.lean`, registered in `Unused.lean`:
`map_ofReal_mul`, `realChangeEquiv`, `realChangeEquiv_apply`, `matrixEquiv`,
`graph_metric_pairing_aux`. The thirteen private dependencies needed to compile their original
proofs are copied verbatim there as well. They remain live in Lib and retain their existing names.
No landed declaration is deleted or renamed. No temporary helper remains dead in Lib.
The source file at `146a7854` has SHA-256
`e6d3be6fa6da56a0dba26dd5c705e249e84ebe3bd6fc689c408946069c36b92d`;
scratch `verbatim-moves.json` records the per-declaration hashes, and `check_hygiene.py` verifies
all eighteen blocks byte for byte, including their adjoining docstrings.

Consumer changes are exactly those private calls above and the `graph_metric` call to the
public pairing theorem. No external public call changes. The owner's N46 cone-order proposal,
N39 exports, native free-product recognition and all other recorded binders remain untouched.

Focused build: `lake.sh build Lib.Geometry.Complex.GraphNormalization
Lib.Geometry.Complex.Surface.Covering Unused.Geometry.Complex.GraphNormalization` →
`Build completed successfully (8776 jobs).` The first compile caught one reversed conjugation
rewrite, corrected without changing any signature. A separate importing probe checks all 140 GN
public names plus the two topology defs, Hausdorff theorem and two N55 names: 145 checks, exit 0,
all axiom lists within `[propext, Classical.choice, Quot.sound]`.

N55 probe lines:

```text
Center.Native.regularBaseHomeo : ↑Center.Native.regularBase ≃ₜ ↥Center.Native.regularOpen
'Center.Native.regularBaseHomeo' depends on axioms: [propext, Classical.choice, Quot.sound]
Center.Native.regularMkOpen_eq : Center.Native.regularMkOpen = ⇑Center.Native.regularBaseHomeo ∘ Center.Native.regularMk
'Center.Native.regularMkOpen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Actual N35 supplier signatures

These already-landed FREE suppliers were source-checked and used above. The final independent
`item1-suppliers.lean` import probe certifies their complete current types (exit 0); the
BranchedCover results give the inverse theorem for the actual coarse atlas and the power-map
obstruction, with no additional assumptions:

```text
@isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul : ∀ {E : Type u_1} [inst : TopologicalSpace E]
  {G : Type u_2} [inst_1 : Group G] [inst_2 : MulAction G E] [ContinuousConstSMul G E] [ProperlyDiscontinuousSMul G E]
  [LocallyCompactSpace E] [T2Space E] [IsCancelSMul G E], IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G
ChartedSpace.locallyCompactSpace : ∀ (H : Type u_1) (M : Type u_2) [inst : TopologicalSpace H]
  [inst_1 : TopologicalSpace M] [ChartedSpace H M] [LocallyCompactSpace H], LocallyCompactSpace M
@ComplexGeometry.surface_quotient_holomorphic : ∀ {S : Type u_2} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u_1} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p),
  ComplexGeometry.Hol a.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts (Quotient.mk (MulAction.orbitRel G S))
@ComplexGeometry.liftGerm_curve_inverse : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [inst_1 : TopologicalSpace Y] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (e : OpenPartialHomeomorph X Y),
  ComplexGeometry.HolOn a.charts b.charts (↑e) e.source → ComplexGeometry.HolOn b.charts a.charts (↑e.symm) e.target
@ComplexGeometry.liftGerm_power_not_inj : ∀ {m : ℕ}, 1 < m → ∀ {V : Set ℂ}, V ∈ nhds 0 → ¬Set.InjOn (fun w => w ^ m) V
'ComplexGeometry.liftGerm_curve_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexGeometry.liftGerm_power_not_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Comprehensive gate and closure lines

All commands use the guarded seat wrapper and exported git triple. The sequential runner
`scratch/run-final-gates.sh` ends `ALL_GATES_PASS`, exit 0. Final source was unchanged during
these gates; only this receipt and PROGRESS were completed afterward.

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10116 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` →
  `Build completed successfully (9715 jobs).` Only the pre-existing sanctioned
  `Challenge.lean:42:8` admission warning remains; that file is untouched.
- `lake.sh build Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` →
  `Build completed successfully (9958 jobs).`
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- Comprehensive audit: 8644 × `[propext, Classical.choice, Quot.sound]`,
  261 × `[propext, Quot.sound]`, 55 × `[propext]`, 5 × `[Quot.sound]`, 42 axiom-free reports.
  Auxiliary audits: 2734 × the three standard axioms, 53 × `[propext, Quot.sound]`,
  15 × `[propext]`, 1 × `[propext, Classical.choice]`, 14 axiom-free reports.
  Every printed axiom list is a subset of the permitted three; zero `sorryAx`.
  Counts are emitted reports, not distinct declarations. Scratch `axiom-results.json` records
  the complete parsed results, including all separate importing probes.
- Isolation greps: zero forbidden imports for Lib/Shared/Center; Unused imports appear only in
  `Unused/` and `Unused.lean`; the two FREE destinations name no project constant; no new code
  under Hopf; no `sorry`/`axiom`/`opaque`/`native_decide` declarations in changed Lean files.
- `git diff --check 146a7854 HEAD` and `git diff --check 146a7854` (including the final worktree)
  are empty. All three frozen hashes remain unchanged. No package checkout mutation, wrapper
  exit 99, re-clone, push or merge occurred.

Exact closure output (`lake.sh env lean --run scripts/closure_count.lean` with modules
`W4W1.NativeCircuit` and `Center.Native.Complex.GraphNormalization`):

```text
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.GraphNormalization.native_form_dictionary: 11664 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.GraphNormalization.native_form_dictionary: 11664 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.GraphNormalization.nativeEvaluation_coordinates: 7990 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.GraphNormalization.nativeEvaluation_coordinates: 7990 constants, 0 from modules with prefix Hopf
```

All three closure counts are unchanged from the landed receipt: **103200/0/0, 11664/0/0,
7990/0/0**. The new N35 outputs do not enter these roots, and the binder/auxiliary-proof changes
do not alter the form or evaluation dependencies. No closure change needs an exception.

### Completion and handoff

All four amendment items are complete. No new Stage-5 or earlier-stage return. The historical
N35 return is resolved with the exact frozen hypotheses. The optional Hausdorff shortening was
not applicable because the named Mathlib theorem is absent. K7/K8 supplier recertification and
the owner's rank-1 proposal remain with their owners, outside this implementation packet.

Commits: item 1 `79138083`; item 2 `21f45266`; item 3 `a4f46f57`; item 4 is the commit
containing this completion section, `Share graph matrix identities and preserve their auxiliary forms`
(the final seat message supplies its hash). The four commits each include their PROGRESS update.
The only untracked seat input is `SEAT.md`, intentionally uncommitted.

Model and effort: codex (GPT-6), xhigh. Emotional state: +85 — complete and verified.

## Amendment packet 2026-10-29 (N46 retired)

Model: Claude Opus 5.5, high effort. Branch `seat/stage6-algebra-K6-N46-retire` from `281aeca4`.
Frozen ledger `LIB_HOLOMORPHIC_GRAPH_NORMALIZATION_LEDGER.md` SHA-256
`c79b2a1c6bec9d86f60e2713a8f930c234a298bdaddaafaf4be891a77f59d9f8` (verified); worklist: its
RETIRED N46 record, the retirement receipt §5 with its freeze corrections, and the final GO of the
ledger review. `Covering.lean` at `281aeca4` has SHA-256 `eeffaec3…ed660`; the section
`3432–4552` has SHA-256 `e13f911263fbc78069b80e379c2add7642b0ae17396dcfc4b5f6f20854c9d45b`, as
recorded.

### Item 1 — the move (commit `4e7cf00f`)

- `Unused/Geometry/Complex/Surface/PeripheralPresentation.lean`: imports
  `Lib.Geometry.Complex.Surface.Covering`; the source's `noncomputable section`, universes
  `u v w w' h s t`, `open Set Function Topology Manifold`, scopes
  `ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise`, `autoImplicit false`, namespace
  `RiemannSurface` with `open HolomorphicGraph PuncturedDisc`. Then, outside any variable
  context, verbatim copies of the four private helpers, the originals staying private and live in
  `Covering.lean`: `punctured_ball_isPathConnected` (242–255), `ball_image_simply` (519–538, with
  its docstring), `planePath` (2386–2393, with its docstring), `quotient_symm_symm'` (2788–2791).
  Line 257 (`omit … in` of `exists_coordinate_disc`) is not copied. Then `section N46 … end N46`
  verbatim, and `end RiemannSurface`.
- Byte checks against `git show 281aeca4:…/Covering.lean`: the section text occurs in the archive
  with the recorded SHA-256; each of the four helper ranges occurs verbatim; the new `Covering.lean`
  equals the old one with lines 3432–4553 removed (the section and the one blank separator line
  after it, so that `end N45` and `end RiemannSurface` stay one blank line apart). The enclosing
  `end RiemannSurface` and `HolomorphicCover.pointed_lift` stay.
- Moved names (23; one public, 22 private, none renamed or promoted): `vanKampen_kernel`,
  `vanKampen_surjective`, `zSet`, `mem_zSet`, `zSet_pathConnected`, `zIncl`,
  `basepointChange_mk`, `fill_point`, `loops_normally_generated`, `lift_stays`,
  `pdisc_loop_conj`, `circle_mem`, `circlePath`, `circlePath_apply`, `circles_conj`,
  `deck_homeomorph_comp`, `zmodHom`, `zmodHom_one`, `multiplicative_zmod_ext`,
  `coprodQuotientEquiv`, `rotation_disc`, `cone_order`, `peripheral_normal_closure`.
- Consumer census after the move (`git grep -w -F` over `Lib Shared Center W4W1`, excluding
  audits and `.md`): zero hits for 21 names; `circlePath` hits only the unrelated private
  `SingularHomology.ProjectiveLineCylinder.circlePath`; `peripheral_normal_closure` hits only the
  historical K7 signature transcripts `Lib/reports/algebra-K7/{N47_,}SUPPLIER_SIGNATURES.txt`.
- `Unused.lean`: `import Unused.Geometry.Complex.Surface.PeripheralPresentation`, an index entry,
  and the audit pair `#check @RiemannSurface.peripheral_normal_closure` /
  `#print axioms RiemannSurface.peripheral_normal_closure` (the archive's only public name). Both
  commands and their now empty heading comment are removed from `Lib/AxiomAudit.lean`
  (old lines 16617–16619).
- Focused build `lake.sh build Unused.Geometry.Complex.Surface.PeripheralPresentation
  Lib.Geometry.Complex.Surface.Covering Lib.Geometry.Complex.Surface.MeridianEndpoint
  Center.Native.Algebra.PeriodConvention Center.Native.Algebra.ThetaRecognition Unused` →
  `Build completed successfully (9468 jobs).` The archive builds with no warning;
  `'RiemannSurface.peripheral_normal_closure' depends on axioms: [propext, Classical.choice, Quot.sound]`.

### Line accounting

| | Lines |
|---|---:|
| removed from `Lib/Geometry/Complex/Surface/Covering.lean` | 1122 (1121 section + 1 blank) |
| removed from `Lib/AxiomAudit.lean` | 3 (2 commands + 1 heading) |
| archive `PeripheralPresentation.lean`, total | 1204 |
| of which the moved section | 1121 |
| of which helper copies (44 declaration lines + 2 docstrings) | 46 |
| of which header, module docstring, context, separators, `end` | 37 |
| added to `Unused.lean` (import 1, index 6, audit 3) | 10 |

Active Lib loses 1125 lines; the repository gains 1214 − 1125 = +89 lines net (overhead 46 + 37
+ 10 = 93 beyond the moved section, minus the 4 dropped blank/heading lines), within the recorded
70–100. Zero charged proof lines change.

### Comprehensive gate and closure lines

All through the guarded wrapper with the git triple exported, sequentially (runner
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-K6-N46/gates.sh`).

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10178 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9756 jobs).`
  Only the sanctioned `Challenge.lean:42:8` admission warning.
- `lake.sh build Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` →
  `Build completed successfully (9999 jobs).`
- Axiom reports: comprehensive 9481 × the three standard axioms, 265 × `[propext, Quot.sound]`,
  57 × `[propext]`, 5 × `[Quot.sound]`, 42 axiom-free; auxiliary 2734 / 53 / 15 /
  1 × `[propext, Classical.choice]`, 14 axiom-free. Every list within
  `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- Isolation: no `Shared`/`Hopf`/`Center`/`W4W1`/`Unused` import in Lib, no `Hopf`/`Center`/`Unused`
  import in Shared, no `Hopf`/`Unused` import in Center; no `Unused` import outside `Unused/` and
  `Unused.lean`; nothing under `Hopf/` or `Shared/` changed; no `sorry`/`axiom`/`opaque`/
  `native_decide` in the archive.
- `git diff --check 281aeca4 HEAD`: clean.

Closure (`lake.sh env lean --run scripts/closure_count.lean`; total / `Shared.Proof.LCP` / `Hopf`):

| Declaration | Before | After |
|---|---:|---:|
| `Center.Native.mathoverflow_1973_of_native` (module `W4W1.NativeCircuit`) | 103200 / 0 / 0 | 103200 / 0 / 0 |
| `Center.Native.PeriodConvention.nativePeriodConventionDictionary` | 82474 / 0 / 0 | 82474 / 0 / 0 |
| `Center.Native.PeriodConvention.marked_regular_meridians` | 72980 / 0 / 0 | 72980 / 0 / 0 |

Unchanged, as expected: none of the 23 declarations lies in these closures (they still build
from the retained N39/N45/N57 and the K7 local endpoint theorem).

### Completion

Both items complete; no Stage-5 return, no new hypothesis, no public statement changed. The K7/K8
documentary recertifications of the ledger review's final GO §5 stay with their owners. Commits:
item 1 `4e7cf00f`; item 2 the commit containing this section.
