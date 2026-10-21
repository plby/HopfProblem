# C1 — Stage 6 receipt: holomorphic gluing and quotients

Model: Claude Fable 5.1 (seat `stage6-complex-C1`, effort high). Date: 2026-10-21.

Worktree `/home/goblin/hopf-stage6-complex-C1`, branch `seat/stage6-complex-C1`.
Verified before editing: `git rev-parse HEAD` = `e001c3bc3c0f79efe420eb34105b1d1ea4754775`
(the brief's head); `sha256sum` of the ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_GLUING_AND_QUOTIENTS_LEDGER.md` =
`29a4ef999a2f4152e4d1e5486a120680e9ef30ae989135f4d5b7199cdc5f61ce` (the reviewed hash).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-complex-C1/lake.sh` only.

## Boundaries

### C1-N01 — `Lib/Analysis/Calculus/ContDiff/ComplexBasic.lean`

- outputs: `ComplexManifold.holomorphic_id`, `ComplexManifold.holomorphic_comp`,
  `ComplexManifold.holomorphic_local`, `ComplexManifold.contDiffOn_infty_of_one` (signatures as
  recorded; legacy header, `noncomputable section`, namespace `ComplexManifold`).
- focused check: `lake.sh build Lib.Analysis.Calculus.ContDiff.ComplexBasic` →
  `Build completed successfully (8706 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`; the three helper lemmas
  likewise.
- note on the proof of `contDiffOn_infty_of_one` (textbook P004): the recorded dependency
  `DifferentiableOn.analyticOnNhd` is the one-variable Cauchy theorem (`f : ℂ → F`) and does not
  apply to `f : E → F`; the ledger's §1 records the promotion as a new theorem. The formal proof
  uses P004's ingredients in the derivative form: `fderiv_apply_eq_circleIntegral` (the
  one-variable Cauchy formula for the derivative along the complex line `x + t v`, from
  `DifferentiableOn.deriv_eq_smul_circleIntegral`), `contDiffOn_one_fderiv_apply`
  (differentiation under the circle integral, `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  so every directional derivative of a `C^1` map is `C^1`), and `contDiffOn_succ_of_one`
  (induction on the order via `contDiffOn_succ_iff_fderiv_of_isOpen` and `contDiffOn_clm_apply`,
  which needs `FiniteDimensional ℂ E`). No power-series expansion is formalized; the conclusion
  `ContDiffOn ℂ ∞ f s` is exactly the recorded statement. Suggested Stage-1 addendum to P004: the
  sentence "equivalently, the derivative form of the one-variable formula shows that every
  directional derivative of a `C^1` map is again `C^1`, and induction gives all orders".
- commit: `fb5f5453`.

### C1-N02 — `Lib/Geometry/Complex/Atlas.lean` (new module)

- outputs: `ComplexManifold.maxAtlas`, `ComplexManifold.crossCompatible`,
  `ComplexManifold.maxAtlas_eq_iff`, `ComplexManifold.identity_structomorph_iff` (signatures as
  recorded; legacy header). Module registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Geometry.Complex.Atlas` → `Build completed successfully (8708 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `f118ddf1`.

### C1-N03 — `Lib/Geometry/Complex/Atlas.lean`

- outputs implemented: `ComplexManifold.open_inclusion`, `ComplexManifold.holomorphic_into_open_iff`,
  `ComplexManifold.holomorphic_on_open_iff`, `ComplexManifold.open_restriction_trans` (signatures as
  recorded). Output returned: `ComplexManifold.open_restriction_unique` (see Returns). The intended
  content of the returned output is proved as `ComplexManifold.open_restriction_maxAtlas_eq`
  (same hypotheses, right-hand side `maxAtlas … (TopologicalSpace.Opens.instChartedSpace U)`),
  offered for the corrected signature; it is not a ledger output.
- general helpers (Lean details of the textbook's "read in charts" steps, placed before
  `section N03`): `mem_contDiffGroupoid_iff` (membership in `contDiffGroupoid n 𝓘(ℂ, E)`),
  `contDiffOn_chartRep` (the chart representation of a `C^n` map in maximal-atlas charts is
  `C^n`), `contMDiffAt_of_chartRep` (converse in the preferred charts),
  `contMDiffAt_of_isLocalDiffeomorphAt_comp` / `contMDiff_of_isLocalDiffeomorph_comp` (a map
  into the source of a local diffeomorphism is `C^n` when its composite is),
  `maxAtlas_eq_of_contMDiff_id` (equal maximal atlases when the identity is `C^n` both ways).
- focused check: `lake.sh build Lib.Geometry.Complex.Atlas` → `Build completed successfully (8708 jobs).`
- axioms: all implemented outputs and helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `099cf3fc`.

### C1-N04 — `Lib/Geometry/Complex/Atlas.lean`

- outputs: `ComplexManifold.transport_biholomorph`, `transport_comp`, `modelChange`,
  `modelChange_isManifold`, `modelChange_identity`, `modelChange_atlas`, `transport_unique`,
  `transport_refl`, `transport_open`, `modelChange_chartAt` (signatures as recorded; the two
  constructor equations are `rfl`). Helpers: `lift_homeomorph_apply` (value of a chart lifted along
  a homeomorphism), `contMDiff_of_chartRep_eventuallyEq_id` (a map whose chart representation is
  eventually the identity is `C^n`), `contMDiff_id_of_diffeomorphs` (the identity is `C^n` between
  two structures receiving diffeomorphisms from one manifold with the same underlying map).
- focused check: `lake.sh build Lib.Geometry.Complex.Atlas` → `Build completed successfully (8708 jobs).`
- axioms: all ten outputs and the helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `c02a1936`.

### C1-N05 — `Lib/Geometry/Complex/Atlas.lean`

- outputs: `ComplexManifold.coverAtlas`, `coverAtlas_isManifold`, `coverAtlas_unique`,
  `coverAtlas_secondCountable`, `holomorphic_iff_on_openCover`, `glue_maps_openCover`,
  `compare_presentations`, `openEmbeddingCoverAtlas`, `openEmbeddingCover_isManifold`
  (signatures and the two definition bodies as recorded). Helper:
  `contMDiffAt_of_comp_isLocalDiffeomorphAt` (a map out of the target of a local diffeomorphism is
  `C^n` where its composite with the local diffeomorphism is).
- focused check: `lake.sh build Lib.Geometry.Complex.Atlas` → `Build completed successfully (8708 jobs).`
- axioms: all nine outputs and the helper `[propext, Classical.choice, Quot.sound]`.
- commit: `13645ba8`.

### C1-N06 — `Lib/Topology/Covering/Quotient.lean`

- outputs: `ComplexManifold.disjoint_sheets`, `ComplexManifold.free_proper_cover`,
  `ComplexManifold.free_proper_quotient_topology` (signatures as recorded; appended in a
  `namespace ComplexManifold` block at the end of the existing legacy file). Probes added to
  `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Topology.Covering.Quotient` → `Build completed successfully (8706 jobs).`
- axioms: all three outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `6f92d278`.

### C1-N07 — `Lib/Topology/Covering/Quotient.lean`

- outputs: `ComplexManifold.lifts_eventuallyEq`, `ComplexManifold.orbit_lifts_eventually_smul`
  (signatures as recorded). Probes added to `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Topology.Covering.Quotient` → `Build completed successfully (8706 jobs).`
- axioms: both outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `e43478e7`.

### C1-N08 — `Lib/Geometry/Complex/Quotient.lean` (new module)

- outputs: `ComplexManifold.quotient_isManifold`, `ComplexManifold.quotient_atlas_unique`,
  `ComplexManifold.quotientSheet`, `ComplexManifold.quotientSheet_representation` (signatures
  as recorded, including the repeated `[IsManifold 𝓘(ℂ, E) 1 M]` binder of `quotientSheet`, whose
  overlapping-instance lint is silenced locally; the representation equation is `rfl`). Module
  registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Geometry.Complex.Quotient` → `Build completed successfully (8711 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `c71a4aa8`.

### C1-N09 — `Lib/Geometry/Complex/Quotient.lean`

- outputs: `ComplexManifold.holomorphic_quotient_iff`, `holomorphic_quotient_on_iff`,
  `holomorphic_lift`, `holomorphic_descent`, `quotient_restriction`, `quotient_comparison`
  (signatures as recorded). Helper: `ComplexManifold.IsLocalDiffeomorph.restrictOpens` (a
  holomorphic local diffeomorphism restricts between open subsets), used to see that the
  restricted projection is a holomorphic local diffeomorphism for the restricted structure of the
  quotient, after which `quotient_restriction` is `quotient_atlas_unique`.
- focused check: `lake.sh build Lib.Geometry.Complex.Quotient` → `Build completed successfully (8711 jobs).`
- axioms: all six outputs and the helper `[propext, Classical.choice, Quot.sound]`.
- commit: `d0f00609`.

### C1-N10 — `Lib/Geometry/Complex/Quotient.lean`

- outputs: `ComplexManifold.orbitHomeomorph`, `orbitHomeomorph_mk` (`rfl`), `fixedCarrier_cover`,
  `fixedCarrier_holomorphic` (signatures as recorded).
- focused check: `lake.sh build Lib.Geometry.Complex.Quotient` → `Build completed successfully (8711 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `cdf0d9bb`.

### C1-N11 — `Lib/Topology/Gluing/OpenEmbedding.lean`

- outputs: `ComplexManifold.glue_t2_iff_graph_closed`, `glue_separated_iff_graph_closed`,
  `emptyGlueHomeomorph`, `emptyGlueHomeomorph_inl`, `emptyGlueHomeomorph_inr` (signatures as
  recorded; the two value equations are `rfl`). Helpers: `glue_inl_eq_inr_iff`, `glue_graph_eq`
  (the graph is the preimage of the diagonal), `glue_separated_of_graph_closed`,
  `glue_graph_closed_of_separated`.
- focused check: `lake.sh build Lib.Topology.Gluing.OpenEmbedding` → `Build completed successfully (8706 jobs).`
- axioms: all five outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `07bccd5c`.

### C1-N12 — `Lib/Geometry/Complex/Gluing.lean` (new module)

- outputs: `ComplexManifold.glueAtlas`, `ComplexManifold.overlapHolomorphic`,
  `ComplexManifold.holomorphic_gluing`, `ComplexManifold.overlapHolomorphic_iff`,
  `ComplexManifold.glueAtlas_nonempty` (signatures and the two definition bodies as recorded;
  `glueAtlas_nonempty` by the recorded `simp only [glueAtlas, dif_pos …]`). Module registered in
  `Lib.lean`, probes in `Lib/AxiomAudit.lean`. Helpers: `glue_inl_isLocalDiffeomorph`,
  `glue_inr_isLocalDiffeomorph` (for the structure with the charts of both pieces, the inclusion of
  a piece is a holomorphic local diffeomorphism: its chart representation in the piece's chart and
  the glued chart is the identity, P040), `sum_inl_isLocalDiffeomorph`, `sum_inr_isLocalDiffeomorph`
  (the sum injections for the disjoint-union structure). The empty case of `holomorphic_gluing`
  composes these with the transported biholomorphism `transport_biholomorph` along
  `emptyGlueHomeomorph`; `overlapHolomorphic_iff` is `holomorphic_into_open_iff` and
  `holomorphic_on_open_iff` applied to the two coordinate descriptions of the overlap
  homeomorphism (`Glue.transitionLR_apply`, `Glue.transitionRL_apply`).
- focused check: `lake.sh build Lib.Geometry.Complex.Gluing` → `Build completed successfully (8711 jobs).`
- axioms: all five outputs and the four helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `612081d1`.

### C1-N13 — `Lib/Geometry/Complex/Gluing.lean`

- outputs: `ComplexManifold.holomorphic_glue_iff`, `ComplexManifold.holomorphic_glue_lift`,
  `ComplexManifold.glueDiffeomorph`, `ComplexManifold.glueAtlas_unique` (signatures as recorded,
  including the repeated manifold binders of `glueDiffeomorph`, whose overlapping-instance lint is
  silenced locally; the value equation of `glueDiffeomorph` is `rfl`). Helper:
  `isLocalDiffeomorphAt_of_comp` (if `φ ∘ ψ` and `ψ` are local diffeomorphisms at `x`, then `φ`
  is one at `ψ x`: the local inverse of `ψ` composed with the local diffeomorphism of `φ ∘ ψ`),
  by which the glued map of two local-diffeomorphic presentations is a local diffeomorphism on
  each piece (P044); bijectivity by `Glue.lift_injective`, `Glue.lift_surjective`.
  `glueAtlas_unique` is `maxAtlas_eq_of_contMDiff_id` after reading the identity through the
  inclusions on each piece (`Glue.exists_rep`).
- focused check: `lake.sh build Lib.Geometry.Complex.Gluing` → `Build completed successfully (8711 jobs).`
- axioms: all four outputs and the helper `[propext, Classical.choice, Quot.sound]`.
- commit: `f4a518c4`.

### C1-N14 — `Lib/Geometry/Complex/FiniteQuotient.lean` (new module)

- outputs: `ComplexManifold.finite_holomorphic_quotient` (signature as recorded). Module registered
  in `Lib.lean`, probe in `Lib/AxiomAudit.lean`. Proof: `quotient_isManifold` on
  `EquivariantQuotientGeometry.finiteFreeCover`, `finiteQuotient_t2`, second countability by
  `quotient_countable_basis` applied to `TopologicalSpace.exists_countable_basis`, and
  `finiteFreeCover_degree`.
- focused check: `lake.sh build Lib.Geometry.Complex.FiniteQuotient` → `Build completed successfully (8714 jobs).`
- axioms: the output `[propext, Classical.choice, Quot.sound]`.
- commit: `a049d820`.

### C1-N15 — `Lib/Geometry/Complex/FiniteQuotient.lean`

- outputs: `ComplexManifold.cyclicAction`, `cyclicAction_smul` (`@[simp]`), `cyclicAction_free`,
  `cyclic_holomorphic_quotient`, `cyclicAction_holomorphic` (signatures as recorded; the action
  of a residue is the iterate of order its value). Helper: `iterate_mod_apply` (the iterates of a
  map of period `m` depend only on the exponent modulo `m`, by `Nat.mod_add_div`,
  `Function.iterate_add_apply`, `Function.iterate_mul`, `Function.iterate_fixed`), which gives
  the action axioms through `ZMod.val_add` and the value equation through `ZMod.val_natCast`.
  Freeness: a residue with a fixed point has value `0` by the hypothesis on the iterates of
  order `0 < k < m` (`ZMod.val_lt`, `ZMod.val_eq_zero`). The quotient statement is
  `finite_holomorphic_quotient` with `Nat.card_zmod` through `Multiplicative.toAdd`; holomorphy
  of the action is `ContMDiff.iterate`.
- focused check: `lake.sh build Lib.Geometry.Complex.FiniteQuotient` → `Build completed successfully (8714 jobs).`
- axioms: all five outputs `[propext, Classical.choice, Quot.sound]`; the helper
  `[propext, Quot.sound]`.
- commit: `de6ce877`.

### C1-N16 — `Lib/Geometry/Complex/AffineLattice.lean` (new module)

- outputs: `ComplexManifold.lattice_extensions`, `lattice_extension_identities`,
  `affineLatticeHomeomorph`, `affineLatticeHomeomorph_apply`, `affineLatticeHomeomorph_symm_apply`
  (both `@[simp]`, `rfl`), `affineLattice_iterate`, `affineLattice_period`,
  `affine_coprime_free` (signatures as recorded). Module registered in `Lib.lean`, probes in
  `Lib/AxiomAudit.lean`. Helpers: `clequiv_ext_of_basis`, `clm_ext_of_basis` (continuous linear
  maps agreeing on a basis are equal), `constr_lattice_apply` (the real-linear extension
  `Module.Basis.constr` of a lattice map agrees with it on the lattice, by `Module.Basis.ext` on
  the lattice basis), `pow_mem_of_mem`, `symm_mem_of_mem` (powers and the inverse of a
  finite-order automorphism preserving a subgroup preserve it; the inverse is the `(m-1)`-st
  power). The extension of `A` is `LinearEquiv.ofLinear` of the extensions of `A` and `A⁻¹`,
  mutually inverse on the basis, made continuous by `LinearEquiv.toContinuousLinearEquiv`; the
  character extends through `Algebra.linearMap ℤ ℝ`. The affine homeomorphism is `Quotient.lift`
  with well-definedness by `QuotientAddGroup.eq` and `QuotientAddGroup.leftRel_apply`, continuity
  by `QuotientAddGroup.isQuotientMap_mk`; the iterate formula is by induction, the period by
  `QuotientAddGroup.eq` with `-v ∈ Λ`, and the coprimality criterion by applying the character
  (`χ ((A ^ k) x) = χ x` by induction), clearing the denominator, and
  `Int.isCoprime_iff_gcd_eq_one`, `IsCoprime.dvd_of_dvd_mul_right`, `Nat.le_of_dvd`.
- focused check: `lake.sh build Lib.Geometry.Complex.AffineLattice` → `Build completed successfully (8715 jobs).`
- axioms: all eight outputs and the five helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `452e1483`.

### C1-N17 — `Lib/Geometry/Complex/FiniteQuotient.lean`

- outputs: `ComplexManifold.cyclic_base_descent`, `ComplexManifold.base_coordinate_power`
  (signatures as recorded). Probes added to `Lib/AxiomAudit.lean`. The descent is
  `holomorphic_descent` applied to `(π ·) ^ m` (`ContMDiff.pow`): the generator's `k`-th power
  scales `π` by `ζ ^ k` (induction with `mul_smul`), every residue is a power of the generator
  (`ofAdd_nsmul`, `ZMod.natCast_zmod_val`), and `ζ ^ m = 1` (`IsPrimitiveRoot.pow_eq_one`)
  makes the `m`-th power invariant. The coordinate formula is `φ.right_inv`.
- focused check: `lake.sh build Lib.Geometry.Complex.FiniteQuotient` → `Build completed successfully (8714 jobs).`
- axioms: both outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `88a00f20`.

### C1-N18 — `Lib/Geometry/Complex/Real.lean` (new module)

- outputs: `ComplexManifold.induced_real_isManifold`, `real_quotient_comparison`,
  `real_gluing_comparison`, `real_transport_iff` (signatures as recorded). Module registered in
  `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- helpers (the real-field twins of the `Atlas.lean` chart helpers, and the comparison tools):
  `real_mem_contDiffGroupoid_iff`, `real_contDiffOn_chartRep`, `real_contMDiffAt_of_chartRep`,
  `real_contMDiff_of_chartRep_eventuallyEq_id`, `real_transport_diffeomorph` (a homeomorphism
  onto the transported real structure is a real diffeomorphism), `real_contMDiff_comp`,
  `real_contMDiffAt_comp`, `real_contMDiff_change`, `real_contMDiffAt_change` (composition and
  change of structure through `C^n` identities, with the structures named explicitly),
  `real_maxAtlas_eq_of_contMDiff_id`, `real_contDiffAt_chartAt_of_maxAtlas_eq`,
  `real_contMDiffAt_id_of_chartAt`, `real_contMDiff_id_of_maxAtlas_eq` (equal maximal atlases
  ⇔ `C^n` identity both ways), `contMDiffAt_real_of_holomorphic`,
  `contMDiff_real_of_holomorphic` (P004 pointwise: the chart representation of a holomorphic map
  is `C^1` over `ℂ` on a neighbourhood, hence `C^∞` by `contDiffOn_infty_of_one` and real `C^∞`
  by `ContDiffOn.restrict_scalars`), `glue_chartAt_inl`, `glue_chartAt_inr` (the chart of the
  glued structure at a point of a piece is that piece's chart).
- proofs (P051–P052): `induced_real_isManifold` by `isManifold_of_contDiffOn` on the promoted,
  scalar-restricted transitions. `real_quotient_comparison`: the two quotient structures are
  real manifolds (the complex one by promotion, the real one by `CoveringQuotient.isManifold`
  with the action real smooth through the identities), and the identity of the quotient is real
  smooth in both directions because its lift through the projection is
  (`CoveringQuotient.contMDiff_project`, `CoveringQuotient.contMDiff_of_comp`); then
  `real_maxAtlas_eq_of_contMDiff_id`. `real_gluing_comparison`: for a nonempty overlap the
  identity is read in the charts `chartL`/`chartR` at the same point, whose transition is the
  transition of the two structures of that piece (the sheet is the same inclusion); the real
  gluing is a manifold by `Glue.isManifold` with the transitions transferred through the
  identities; for an empty overlap both structures are transports of the disjoint unions along
  the empty gluing, the identity of the disjoint union is `ContMDiff.sumElim` of the two
  identities, and the glued identity is conjugate by the real transport diffeomorphisms.
  `real_transport_iff`: the real transport diffeomorphism composed with the identity between
  the transported and the prescribed structure, and conversely two real diffeomorphisms with
  the same underlying homeomorphism give the identity both ways.
- focused check: `lake.sh build Lib.Geometry.Complex.Real` → `Build completed successfully (8715 jobs).`
- axioms: all four outputs and the helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `fac723ff`.

### C1-N19 — `Center/Native/Complex/OpenCenter.lean` (new module; first CHARGED node)

- resumed by a fresh agent (Claude Fable 5.1, effort high) from the branch at `fac723ff`; the ledger
  hash re-verified `29a4ef999a2f4152e4d1e5486a120680e9ef30ae989135f4d5b7199cdc5f61ce`.
- outputs: `Center.Native.Complex.openAtlas` (body as recorded: the covering-quotient structure
  `CoveringQuotient.chartedSpace` of `isQuotientCoveringMap_openCenterMk` under `cTotal`),
  `Center.Native.Complex.open_isManifold` (signature as recorded; the proof is
  `ComplexManifold.quotient_isManifold` applied to the native quotient covering map and the
  hypothesis `hG` — P053's direct substitution). Imports `Lib.Geometry.Complex.Quotient`,
  `Center.Native.CuspEndFundamentalGroup` (§1 manifest). Module registered in `Center.lean`,
  probes in `Center/Proof/AxiomAudit.lean`. The supplier obligation S19 (the complex atlas on
  `Total 4` with holomorphic deck action) stays the hypotheses `cTotal`, `hTotal`, `hG`.
- focused check: `lake.sh build Center.Native.Complex.OpenCenter` →
  `Build completed successfully (8737 jobs).`
- axioms: both outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `3ff9b792`.

### C1-N20 — `Center/Native/Complex/ToricCap.lean` (new module)

- outputs: `Center.Native.Complex.toricThreefold_isManifold`, `toricDeck_holomorphic`,
  `toricTube_isManifold`, `toricTube_action_holomorphic`, `toricCap_isManifold`, `capAtlas`
  (body as recorded: `modelChange` along `(EuclideanSpace.equiv (Fin 3) ℂ).symm`),
  `cap_isManifold` (signatures as recorded). Imports `Lib.Geometry.Complex.Atlas`,
  `Lib.Geometry.Complex.Quotient`, `Center.Native.Smooth.ToricCap` (§1 manifest). Module
  registered in `Center.lean`, probes in `Center/Proof/AxiomAudit.lean`.
- helpers (the complex twins of the real chart lemmas of `Center/Native/Smooth/ToricCap.lean`):
  `toricChart_holomorphic` (the chart maps `ℂ³ → Y` are holomorphic: inverses of maximal-atlas
  charts), `toricCoordChart_holomorphicOn` (the coordinate charts are holomorphic on their
  sources), `holomorphic_of_chart` (a map out of `Y` is holomorphic when it is in every chart).
- proofs (P054): `toricThreefold_isManifold` by `isManifold_of_contDiffOn` on the monomial
  transitions `contDiffOn_transition` (holomorphic of all orders, lowered to order one) read
  through `transition_source` and `coordChart_chart_of_mem`; `toricDeck_holomorphic` since the
  deck translations are the identity in charts (`deckAct_chart`); `toricTube_isManifold` is the
  open-subset instance; `toricTube_action_holomorphic` by `holomorphic_into_open_iff` (N03);
  `toricCap_isManifold` is `quotient_isManifold` (N08) on `isQuotientCoveringMap_capMk`;
  `cap_isManifold` is `modelChange_isManifold` (N04).
- focused check: `lake.sh build Center.Native.Complex.ToricCap` →
  `Build completed successfully (8748 jobs).`
- axioms: all seven outputs and the three helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `5db5c701`.

### C1-N21 — `Center/Native/Complex/ClosedCenter.lean` (new module)

- outputs: `Center.Native.Complex.closedAtlas` (body as recorded: `glueAtlas` on
  `toricCuspCap.cuspEnd_isOpenEmbedding` and `toricCuspCap.shearedCollar_isOpenEmbedding 0`
  under `cO`, `cN`), `Center.Native.Complex.closed_isManifold` (signature as recorded; the proof
  is the first component of `holomorphic_gluing` (N12), P055–P055a). Imports
  `Lib.Geometry.Complex.Gluing`, `Center.Native.Complex.OpenCenter`,
  `Center.Native.Complex.ToricCap`, `Center.Native.ClosedCenterData` (§1 manifest). Module
  registered in `Center.lean`, probes in `Center/Proof/AxiomAudit.lean`. The supplier
  obligation S21 (complex structures on the two pieces with a biholomorphic overlap
  identification) stays the hypotheses `cO`, `cN`, `hO`, `hN`, `hhol`.
- focused check: `lake.sh build Center.Native.Complex.ClosedCenter` →
  `Build completed successfully (8999 jobs).`
- axioms: both outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `d9a1ab32` (the boundary commit was amended once, before any further commit, to
  correct a typo in its `Claude-Session` trailer; the earlier hash `a94ce544` recorded at
  the next boundary is superseded).

### C1-N22 — `Center/Native/Complex/ClosedCenter.lean`

- outputs: `Center.Native.Complex.analyticRealization` (the structure
  `AnalyticRealization closedCenter` with `chartedSpace := closedAtlas cO cN` and
  `isManifold := closed_isManifold cO cN hO hN hhol`; the carrier `closedCenter.Space 0` is
  `ToricClosed 0` by `closedCenter_Space` definitionally, P055b),
  `Center.Native.Complex.analyticRealization_chartedSpace` (`@[simp]`, `rfl`, as recorded).
  Probes added to `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.Complex.ClosedCenter` →
  `Build completed successfully (8999 jobs).`
- axioms: both outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `0be32369`.

### C1-N23 — `Center/Native/Complex/ClosedCenter.lean`

- output: `Center.Native.Complex.projection_holomorphic` (signature as recorded). Proof
  (P055c–P055d, the recorded representation): `holomorphic_glue_lift` (N13) glues the base
  projection of `X°` and the cap projection along `heq` to a holomorphic map on the zero gluing,
  and this glued map is `toricProjection 0` pointwise by `Glue.exists_rep` with the two
  restriction equations `projection_inclusion`, `projection_capInclusion`. The supplier
  obligations S23B (`cB`, `hB`), S23O (`hpO`), S23N (`hpN`) and the overlap equation `heq` stay
  hypotheses. Probe added to `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.Complex.ClosedCenter` →
  `Build completed successfully (8999 jobs).`
- axioms: the output `[propext, Classical.choice, Quot.sound]`.
- native-only closure (see Standard checks for the final lines): run at this boundary for
  `projection_holomorphic`, `analyticRealization`, `closed_isManifold`.
- commit: `10dbc86e`.

### C1-N24 — `Center/Native/Complex/FinitePointCharts.lean` (new module)

- outputs: `Center.Native.Complex.finitePoint_torus_free`,
  `Center.Native.Complex.finitePoint_family_free` (signatures as recorded). Both are the
  existing green native freeness facts under the actual `MulAction` instances
  (`FinitePoint.cyclicAction_free`, `FinitePoint.Charts.source_free`), as §1 records (N24
  reuses the proved native freeness; P056). Imports `Lib.Geometry.Complex.FiniteQuotient`,
  `Center.Native.FinitePointCharts` (§1 manifest). Module registered in `Center.lean`, probes in
  `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.Complex.FinitePointCharts` →
  `Build completed successfully (9195 jobs).`
- axioms: both outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `72486bf0`.

### C1-N25 — `Center/Native/Complex/FinitePointCharts.lean`

- outputs: `Center.Native.Complex.finiteQuotientAtlas`, `finiteNeighborhoodAtlas` (bodies as
  recorded: `CoveringQuotient.chartedSpace` of `finiteFreeCover` with `Charts.source_free`,
  then `ManifoldAtlasTransport.chartedSpace` along `Charts.chart ℓ i r`),
  `finiteFamily_quotient` (`quotient_isManifold`, N08, on the finite free cover — P048 applied
  to the actual family, P056a), `finiteNeighborhood_isManifold`
  (`ManifoldAtlasTransport.isManifold` and `transport_biholomorph`, N04 — P033/P013 along the
  native chart). Signatures as recorded. Probes added to `Center/Proof/AxiomAudit.lean`. The
  supplier obligation S25 (the complex structure on the actual family with holomorphic cyclic
  action) stays the hypotheses `cFam`, `hFam`, `hG`.
- focused check: `lake.sh build Center.Native.Complex.FinitePointCharts` →
  `Build completed successfully (9195 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`.
- commit: `901d7cd7`.

### C1-N26 — `Center/Native/Complex/FinitePointCharts.lean`

- output: `Center.Native.Complex.finiteNeighborhood_atlas_unique` (signature as recorded).
  Proof (P056b): the comparison map `chart ∘ sourceMk` is a holomorphic local diffeomorphism
  into the transported structure (the quotient map, N25, composed with the biholomorphic
  chart, `IsLocalDiffeomorphAt.comp`) and surjective; with the hypothesis `hlocal` that it is
  one into the prescribed structure, `quotient_atlas_unique` (N08; P028 and P009) gives equality
  of the maximal atlases. The supplier obligation S26 stays the hypothesis `hlocal`. Probe added
  to `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.Complex.FinitePointCharts` →
  `Build completed successfully (9195 jobs).`
- axioms: the output `[propext, Classical.choice, Quot.sound]`.
- commit: see the git log (`… (C1-N26)`), recorded in the final-state line below.

## Returns

- **N03 → Stage 5** (type mismatch), output `ComplexManifold.open_restriction_unique`. In the
  recorded signature the explicit binder `(c : ChartedSpace E U)` is a local instance, so the
  right-hand side `(inferInstance : ChartedSpace E U)` elaborates to `c` itself (checked:
  `example (U) (c : ChartedSpace E U) : (inferInstance : ChartedSpace E U) = c := rfl` succeeds,
  `… = TopologicalSpace.Opens.instChartedSpace U := rfl` fails). The recorded statement is therefore
  `maxAtlas G c = maxAtlas G c`, which does not express P012. Not implemented under the ledger
  name. Suggested correction: replace the right-hand side by
  `ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) (TopologicalSpace.Opens.instChartedSpace U)`;
  the proof is `open_restriction_maxAtlas_eq` in the committed file. The other four N03 outputs
  are implemented and green; no later node can depend mathematically on the tautology, so the
  later boundaries proceed. The same `inferInstance` pattern was checked for the other ledger
  occurrences (N04 `transport_refl`, `transport_open`): there no competing local instance is in
  scope, so they are sound.

## Standard checks (head `e074d71f`, run sequentially through `lake.sh`, 2026-10-21)

- Ledger hash at the end: `29a4ef999a2f4152e4d1e5486a120680e9ef30ae989135f4d5b7199cdc5f61ce` (unchanged).
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (9843 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0,
  `Build completed successfully (9585 jobs).`
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` — exit 0,
  `Build completed successfully (9809 jobs).` No `sorryAx` in the audit logs; every axiom list
  (7859 lines over both logs; 106 lines for the `ComplexManifold.*` /
  `Center.Native.Complex.*` declarations) within [propext, Classical.choice, Quot.sound].
- `python3 scripts/lib_stock_census.py --check` — exit 0, `ratchet PASS: 38 <= baseline 1648`.
- Native-only closure checks (`lake.sh env lean --run scripts/closure_count.lean`):
  - `Center.Native.Complex.ClosedCenter Center.Native.Complex.analyticRealization Shared.Proof.LCP`
    → `closure of Center.Native.Complex.analyticRealization: 53729 constants, 0 from modules
    with prefix Shared.Proof.LCP`;
  - the same with prefix `Hopf` → `0 from modules with prefix Hopf`;
  - `Center.Native.Complex.ClosedCenter Center.Native.Complex.projection_holomorphic Shared.Proof.LCP`
    → `48008 constants, 0 from modules with prefix Shared.Proof.LCP`;
  - `Center.Native.Complex.FinitePointCharts Center.Native.Complex.finiteNeighborhood_atlas_unique Shared.Proof.LCP`
    → `48252 constants, 0 from modules with prefix Shared.Proof.LCP`.
- Isolation greps (`--include='*.lean'`): `Lib/` imports nothing of Shared/Hopf/Center/W4W1;
  `Shared/` imports nothing of Hopf/Center; `Center/` imports nothing of Hopf — all empty.
  The four packet modules under `Center/Native/Complex/` import only
  `Lib.Geometry.Complex.{Atlas,Quotient,Gluing,FiniteQuotient}`,
  `Center.Native.{CuspEndFundamentalGroup,Smooth.ToricCap,ClosedCenterData,FinitePointCharts}`
  and each other (§1 manifest).
- No `sorry` / `axiom` / `opaque` / `native_decide` in any file of the packet.
  `Hopf/Proof` and `Shared/Proof` untouched (`git diff e001c3bc..HEAD -- Hopf/Proof Shared/Proof`
  empty). No registered hypothesis added. The ledger is unchanged.
- `git diff --check` clean before every commit. Nothing pushed. Scratch files only under
  `/home/goblin/.claude/jobs/06995e68/tmp/` (axiom probes `c1_axioms_N19…N26.lean`, the
  check script and its logs).

## Final state

- Branch `seat/stage6-complex-C1`, head `e074d71f` (C1-N26) plus the receipt commit; 26 of 26
  boundaries committed; one return (N03 `open_restriction_unique`, Stage 5, see Returns); the
  seven supplier obligations S19, S21, S23B, S23O, S23N, S25, S26 remain hypotheses of the
  CHARGED nodes exactly as recorded.
- Agents: Claude Fable 5.1, effort high, for all boundaries (N01–N18 by the first agent of the
  seat, N19–N26 and the standard checks by a fresh agent resumed from the branch at `fac723ff`).
