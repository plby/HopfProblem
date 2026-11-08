# Cusp fibre — Stage 6 receipt

Seat `stage6-cusp-fibre`, worktree `/home/goblin/hopf-stage6-cusp-fibre`, branch
`seat/stage6-cusp-fibre` from `center/native`.

## Preconditions

- `git rev-parse HEAD` before editing: `2bef94762fe4a099892dd13b10ea7445f652c537` (equals the
  handoff head).
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_LEDGER.md`:
  `74151c7237587528aa633966adfba9e13713596082b989e8f5e07aa6d833b118` (equals the reviewed hash).
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_TEXTBOOK.md`:
  `c773ab0a748adb29fae4aafab3dfe4ed982fadd89db2130e976626509cbac7fb` (equals the handoff hash).
- Toolchain: Lean v4.33.0 through `/home/goblin/seats/stage6-cusp-fibre/lake.sh`.

## Boundaries

### B01 — N01, the standard marked A₂ model

- File: `Lib/Geometry/Toric/A2/Model.lean` (new, legacy header, namespace `Geometry.Toric.A2`),
  imported from `Lib.lean`.
- Outputs: the 56 public declarations of N01 (`L` … `Hpull`), with the recorded signatures.
  Inhabited: `height`, `deck`, `deck_chart`, `capRel`, `q`, `torusPoint`, `torusPoint_character`,
  `sectorMark`, `sectorMark_lift`, `marking_deck_displacement`. The choice made where the
  ledger leaves a body open: `torusPoint u = chart (0,0,true) ![u 2/(u 0 u 1), u 0, u 1]`;
  `sectorMark` descends the lifted marking `ℝ⁴ → Cap` along the covering `ℝ⁴ → F`
  (`coordinateProjection 4`, a quotient map), the integral shift `β` acting by the deck
  translation `(−β₁, β₀)`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Model` — exit 0, no warnings in the module.
- Axioms: `#print axioms` of all 56 outputs, each within `[propext, Classical.choice, Quot.sound]`
  (consumer probe importing the module, 56 lines, all standard).
- Commit: `1006a6f3`.

### B02 — N02, identify the native cap with the model

- File: `Center/Native/CuspFibre/Geometry.lean` (new, legacy header, namespace
  `Center.Native.CuspFibre`), imported from `Center.lean`.
- Outputs: the 13 public declarations of N02. The native threefold is literally the same
  quotient of chart points (`Quotient.map' id`); the cap identification is the induced map of
  tubes; the model hypotheses come from `ToricCap`'s `T2Space`, `chart_isOpenEmbedding`,
  `deckAct_eq_self_imp`, `ProperlyDiscontinuousSMul Deck Tube`, `isCompact_innerCap` and
  `innerCap_eq_innerCore`.
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9004 jobs, no
  warnings in the module.
- Axioms: all 13 outputs within `[propext, Classical.choice, Quot.sound]`.
- Commit: `4779ffe8`.

### B03 — N03, sector trivialization and monodromy

- File: `Lib/Geometry/Toric/A2/Marking.lean` (new, legacy header), imported from `Lib.lean`.
  One import beyond the ledger's minimal list: `Lib.AlgebraicTopology.SingularHomology.TorusExterior`
  for `torusMatrixMap_coordinateProjection` (proof only; no signature depends on it).
- Outputs: the 15 public declarations of N03. The trivialization's inverse is built from the
  torus coordinates `χ^{e_k}` (continuous where the height is nonzero, via the open chart
  embeddings of `ModelHypotheses`), the real logarithms of their moduli and their arguments as
  angles (`Complex.continuousAt_arg_coe_angle`), descended along the restricted quotient map
  `q⁻¹(O) ∩ Tube → q⁻¹(O)`; its invariance under the deck twist is `inverseTorus_twist`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Marking` — exit 0, 8751 jobs, no
  warnings in the module.
- Axioms: all 15 outputs within `[propext, Classical.choice, Quot.sound]`
  (`monodromy_inverse_transpose`: `[propext, Quot.sound]`).

### B04 — N04, identify the native marking

- File: `Center/Native/CuspFibre/Geometry.lean` (extended; imports `Center.Native.ToricCap.Collar`
  and `Lib.Geometry.Toric.A2.Marking` added at this boundary).
- Outputs: `native_log_exponent`, `native_marking`. The model torus point is the native `torusMk`
  of the same coordinates (`toNative_torusPoint`), and the model sector coordinates are the
  native `param` (`sectorCoordinates_eq_param`).
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9010 jobs, no
  warnings in the module.
- Axioms: both outputs within `[propext, Classical.choice, Quot.sound]`.

### B05 — N05, normal crossings, countability and metrizability

- File: `Lib/Geometry/Toric/A2/LocalTopology.lean` (new, legacy header), imported from `Lib.lean`.
- Outputs: the 12 public declarations of N05. The deck action is a Mathlib `MulAction` of
  `Multiplicative L` on the tube (continuous, cancellative by `free`, properly discontinuous by
  `proper`); `capMk` is a quotient covering map (`IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul`),
  hence a local homeomorphism; charts of the cap are the composites with the open chart embeddings
  of `ModelHypotheses`; `cap_t2` by `capRel = MulAction.orbitRel`; second countability and local
  compactness of `Y` from the open quotient map of the charts; local contractibility through a
  general lemma (`exists_contractible_open_nhd`) for subspaces modelled by star-convex sets in a
  chart.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.LocalTopology` — exit 0, 8746 jobs, no
  warnings in the module.
- Axioms: all 12 outputs within `[propext, Classical.choice, Quot.sound]`.

### B06 — N06, transport the local properties to the native cap

- Files: `Center/Native/CuspFibre/Geometry.lean` (extended; imports `Lib.Geometry.Toric.A2.LocalTopology`),
  and one FREE helper added to `Lib/Geometry/Toric/A2/LocalTopology.lean`:
  `locallyContractibleSpace_of_homeomorph` (local contractibility transports along homeomorphisms;
  general topology, kept in the `Geometry.Toric.A2` namespace of the destination file).
- Output: `native_local_topology`, by transport along `nativeFibreEquiv` and the tube
  homeomorphisms `nativeCapEquiv.subtype`.
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9011 jobs, no
  warnings in the modules.
- Axioms: within `[propext, Classical.choice, Quot.sound]`.

### Order of work after B06

B07 (N07, 41 outputs: the blowup atlas of the divisor, analytic manifold structures on `S`,
`CP 1` and `Cap`, holomorphic embeddings with injective `mfderiv`) is the largest boundary of
the packet and is deferred, not returned: no mathematical or interface obstacle was found; it
is a matter of size.  The boundaries independent of N07–N21 — the Clemens retraction and the
cofinal-neighbourhood chain leading to CF1 (N23, N22, N24, N25, N41, N43, N40, N42, N44, N45,
N46) and the stalk evaluation (N32, N47, N48) — are taken first, in dependency order; the
homology half (N07–N21, N26–N31, N33–N39) afterwards as far as the session allows.

### B23 — N23, finite composition and compatible small-sublevel retractions

- File: `Lib/Topology/Homotopy/LocalCollapse/Retraction.lean` (new, legacy header), imported
  from `Lib.lean`.
- Outputs: the 20 public declarations of N23 (structure `CompatibleRetraction` with its fields and
  `mk`, `retraction`, `homotopyEquiv`, `inverse_is_inclusion`, `compatibleRetraction_of_local`,
  `homotopyEquiv_map`, structure `StrongRetraction` with fields). The existence theorem is
  `LocalCollapse.exists_small_sublevel_localCollapse` with bound `η/2`.
- Focused check: `lake.sh build Lib.Topology.Homotopy.LocalCollapse.Retraction` — exit 0, 8707
  jobs, no warnings in the module.
- Axioms: all 20 outputs within `[propext, Classical.choice, Quot.sound]`.

### B22 — N22, supported normal-crossing coordinate collapse

- File: `Lib/Topology/Homotopy/NormalCrossingCollapse.lean` (new, legacy header), imported from
  `Lib.lean`.
- Outputs: `coordinateShrink`, `coordinateShrink_continuous`, `coordinateProduct_localCollapse`.
  The polydisc is chosen inside the chart target with radius at most the modulus of every
  nonvanishing coordinate; the cutoff is radial in the sup norm (`radialCutoff`); the global
  homotopy is the chart conjugate of the shrink on the chart set and the identity off the
  compact image of the three-quarter polydisc (`continuous_of_cover_nhds`). One technical note:
  `coordinateShrink` is made locally irreducible for the composition lemma
  `coordinateShrink_continuousOn`, otherwise the unifier unfolds the `Finset` decision inside
  it and times out.
- Focused check: `lake.sh build Lib.Topology.Homotopy.NormalCrossingCollapse` — exit 0, 8747
  jobs, no warnings in the module.
- Axioms: all 3 outputs within `[propext, Classical.choice, Quot.sound]`.

### B24 — N24, Clemens retractions of the standard model

- File: `Lib/Geometry/Toric/A2/Retraction.lean` (new, legacy header), imported from `Lib.lean`;
  one FREE helper added to `Lib/Topology/Homotopy/LocalCollapse/Retraction.lean`
  (`CompatibleRetraction.transport`, transport of a compatible retraction along a homeomorphism,
  with `transport_homotopy`).
- Outputs: `clemensRetraction`, `clemensRetraction_small`, by `compatibleRetraction_of_local`
  with `a = 1/2` (`ModelHypotheses.compact_inner`) and the local collapses of B22 in the charts
  of B05.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Retraction` — exit 0, 8750 jobs, no
  warnings in the module.
- Axioms: both within `[propext, Classical.choice, Quot.sound]`.

### B25 — N25, native Clemens retractions

- File: `Center/Native/CuspFibre/Geometry.lean` (extended).
- Outputs: `nativeRetraction`, `nativeRetraction_transport`, by transport along `nativeCapEquiv`.
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9015 jobs, no
  warnings in the module.
- Axioms: both within `[propext, Classical.choice, Quot.sound]`.

### B41 — N41, cofinality in a one-point compactification

- File: `Lib/Topology/Compactification/OnePoint/EndBasis.lean` (new, legacy header; imports the
  ledger's three modules plus `Mathlib`, which the recorded `open` scope needs), imported from
  `Lib.lean`.
- Outputs: `endNeighbourhood`, `endNeighbourhood_cofinal`, `radialDiscHomeo`,
  `radialDiscHomeo_infty`, `radialDiscHomeo_end`. Cofinality by a finite subcover of the compact
  complement by the complements of the closed tails; the radial map through
  `AddCircle.toCircle` and the argument class `argCircle` (continuous off zero by
  `Complex.continuousAt_arg_coe_angle`), continuous at `∞` and at `0` by the cofinal
  neighbourhoods.
- Focused check: `lake.sh build Lib.Topology.Compactification.OnePoint.EndBasis` — exit 0, 8706
  jobs, no warnings in the module.
- Axioms: all 5 outputs within `[propext, Classical.choice, Quot.sound]`.

### B43 — N43, complete-preimage comparison for open gluing

- File: `Lib/Topology/Gluing/CompletePreimage.lean` (new, legacy header; imports the ledger's
  module plus `Mathlib` for the recorded `open` scope), imported from `Lib.lean`.
- Outputs: `completePreimageHomeo`, `completePreimageHomeo_val`, via
  `IsEmbedding.toHomeomorph` of the cap embedding.
- Focused check: `lake.sh build Lib.Topology.Gluing.CompletePreimage` — exit 0, 8706 jobs, no
  warnings in the module.
- Axioms: both within `[propext, Classical.choice, Quot.sound]`.

### B40 — N40, established native compactified-base hypotheses

- File: `Center/Native/CuspFibre/Geometry.lean` (extended; imports `BaseCuspEnd`, `BaseSphere`,
  `CompactCore`, `CuspEndProper`, `CuspStabilizer` added).
- Outputs: `nativeEnd`, `nativeClosedEnd`, `native_base_inputs`. The end of depth `< ε` is the
  image of the horoball `{im > 1/(2ε)}`, its closure the image of the closed horoball; the
  closed tails are closed since the `Γ`-saturation of a closed horoball is closed
  (`isClosed_iUnion_preimage_closedHoroball` under precise invariance, `ε ≤ 1/2`); the
  complement of a tail lies in the image of the compact core of the quadrilateral
  (`mem_horoball_of_im_lt`); local compactness and Hausdorffness from
  `baseOrbifoldHomeomorphPlane`; the empty intersection by injectivity of the end.
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9015 jobs, no
  warnings in the module.
- Axioms: all 3 outputs within `[propext, Classical.choice, Quot.sound]`.

### B42 — N42, established native open-gluing hypotheses

- File: `Center/Native/CuspFibre/Geometry.lean` (extended; imports `ToricClosed`,
  `ToricCap.Projection` added).
- Outputs: `nativeCuspSet`, `native_gluing_inputs`. The cap inclusion is `Glue.inr`
  (`Glue.isOpenEmbedding_inr`); an open-centre point over the deep end lies in the deep
  horoball image (`exists_deck_lift`, `cuspEnd_image_inner`) hence in the overlap
  (`inclusion_cuspEnd`); the cap projection formula is `capProjection_of_ne`/`_of_eq` with
  injectivity of the base end.
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9015 jobs, no
  warnings in the module.
- Axioms: both within `[propext, Classical.choice, Quot.sound]`.

### B44 — N44, literal native preimages for every framing

- File: `Center/Native/CuspFibre/Geometry.lean` (extended; imports `CuspFibre.Topology`,
  `LerayPage`, `Lib.Topology.Compactification.OnePoint.EndBasis`,
  `Lib.Topology.Gluing.CompletePreimage` added).
- Outputs: `nativeCuspOpen`, `nativeTubeHomeo`, `nativeTubeHomeo_val`,
  `nativeTubeHomeo_local_topology`, `nativeTubeHomeo_fibre_square`, by `completePreimageHomeo`
  (N43) on the gluing inputs (N42); the value lemmas are `rfl`.
- Focused check: `lake.sh build Center.Native.CuspFibre.Geometry` — exit 0, 9017 jobs, no
  warnings in the module.
- Axioms: all 5 within `[propext, Classical.choice, Quot.sound]`.

### B45 — N45, transport of cofinal retractions with prescribed inverse

- File: `Lib/Topology/Homotopy/CofinalRetraction.lean` (new, legacy header), imported from
  `Lib.lean`.
- Outputs: the 20 public declarations of N45 (`CofinalRetractions` with fields,
  `CompatibleFibreRetractions` with fields, `cofinalRetractions_of_tubes`,
  `cofinalRetractions_of_tubes_value`, `CompatibleFibreRetractions.metricComparison`). The tube
  data is bundled in a helper structure `TubeData`; the transported retraction is
  `e0 ∘ R.retraction ∘ (e ε)⁻¹`, the homotopy the transport of `CompatibleRetraction.tubeHomotopy`
  (B23); the inverse homeomorphisms are determined by the underlying points (`symm_e_eq`).
- Focused check: `lake.sh build Lib.Topology.Homotopy.CofinalRetraction` — exit 0, 8729 jobs, no
  warnings in the module.
- Axioms: all 20 within `[propext, Classical.choice, Quot.sound]`.

### B46 — N46, native cofinal literal-inclusion conclusion (CF1)

- File: `Center/Native/CuspFibre/Retraction.lean` (new, legacy header), imported from
  `Center.lean`. Two FREE helpers added at this boundary: `tube_contractible_basis`
  (`Lib/Geometry/Toric/A2/LocalTopology.lean`) and `contractible_basis_of_homeomorph`
  (`Lib/Topology/Homotopy/CofinalRetraction.lean`).
- Outputs: `nativeCompatibleFibreRetractions`, `nativeCofinalRetractions`,
  `clemensNeighbourhoods`, `clemensNeighbourhoods_fibre`. The base end is restricted to depth
  below `1/2` so that N41's hypotheses are the N40 facts; the cusp open sets of clamped depth
  give the family `V`; `cofinalRetractions_of_tubes` with `nativeRetraction`, `nativeTubeHomeo`
  and `projectionFibreHomeo`; `metricComparison` with N06, N44 and the contractible bases of
  `W` and the tubes transported from the model.
- Focused check: `lake.sh build Center.Native.CuspFibre.Retraction` — exit 0, 9038 jobs, no
  warnings in the module.
- Axioms: all 4 within `[propext, Classical.choice, Quot.sound]`.
- CF1 recorded as discharged in `Center/Native/CuspFibre/PLACEHOLDERS.md` and in the register
  `Center/Native/PLACEHOLDERS.md`.

### B37 — N37, the full integral fixed lattices

- File: `Lib/LinearAlgebra/ExteriorPower/RankFourShear.lean` (new, legacy header), imported from
  `Lib.lean`.
- Outputs: the 8 public declarations of N37. `T₀`, `∧²T₀`, `∧³T₀` and `det T₀` are computed
  explicitly (`T0_eq`, `exteriorSquare_T0`, `exteriorCube_T0`, `det_T0`); the fixed vectors are
  characterised by `omega` after expanding the matrix action.
- Focused check: `lake.sh build Lib.LinearAlgebra.ExteriorPower.RankFourShear` — exit 0, 8752
  jobs, no warnings in the module.
- Axioms: all 8 within `[propext, Classical.choice, Quot.sound]`.

## Standard checks (head after B37, audits extended with the new outputs)

All Lake commands through `/home/goblin/seats/stage6-cusp-fibre/lake.sh` with the git
environment triple; the package-checkout guard reported no change.

- `build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9773 jobs)`.
- `build Center.Proof.AxiomAudit` (after appending the 32 Center probes of N02, N04, N06, N25,
  N40, N42, N44, N46): `Build completed successfully (9406 jobs)`; 443 probes, all within
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
- `build Lib.AxiomAudit Shared.Proof.AxiomAudit` (after appending the 143 Lib probes of N01,
  N03, N05, N23, N22, N24, N41, N43, N45, N37): `Build completed successfully (9494 jobs)`;
  4432 probes, all standard; no `sorryAx`.
- `build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9528 jobs)`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (Lean files) for `Lib/` (no `Hopf`/`Shared`/`Center`/`W4W1`), `Shared/` (no
  `Hopf`/`Center`), `Center/` (no `Hopf`): empty. Forbidden-declaration grep (`sorry`, `axiom`,
  `native_decide`, `opaque`) over the eleven new or extended modules: empty. `git diff --check`:
  empty.
- `env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native: 108600 constants, 0 from modules with prefix Hopf`.

## Summary

- Boundaries done (19): B01, B02, B03, B04, B05, B06, B22, B23, B24, B25, B37, B40, B41, B42,
  B43, B44, B45, B46, B51. CF1 (N46) discharged: `clemensNeighbourhoods ℓ` for every `ℓ`.
- Partial: B32 (13/16), B47 (4/10, return proposed), B07 (14/41).
- Returns to Stage 5: proposed for N47 (missing `[T2Space X] [T1Space Y]`, see the B47 entry).
  Returns to Stage 1–3: none.
- Open for size, no obstacle found: the rest of B07 (and everything depending on N07: B08–B21,
  B26–B31, B33–B36, B38, B39/CF2, B49–B52), the rest of B32 and B47, and B48.

### B32 — N32, product comparison gives the punctured local system (PARTIAL, boundary open)

- File: `Lib/Geometry/Toric/A2/LocalSystem.lean` (new, legacy header), imported from `Lib.lean`;
  green, no `sorry`. Commits 4c5b773d, d2bd600c, feba71bd, 72c4e498.
- Outputs proved (13 of 16): `resolutionHomologyExtIsoAll`, `allDegreeNormalization`,
  `allDegreeComparison` (degree zero through the new degree-zero comparison
  `constantSheafCohomologyIsoSingularZero`, degrees `n+1` through
  `constantSheafCohomologyIsoSingular`), `allDegreeComparison_succ` (`rfl`),
  `allDegreeNormalization_succ` (through `extHomologyIso_symm_eq_positive`: the all-degree
  Ext/Hom-complex identification agrees with `positiveHomologyExtIso` on explicit cocycle
  classes), `zeroCohomologyValue`, `modelDirectImage`, `sectorFibreHomeo`, `sectorFibreHomeo_val`,
  `sectorFibre_metric`, `sectorFibre_lc`, `sectorStalkEvaluation` (verbatim), `circuitMatrix`;
  all within `[propext, Classical.choice, Quot.sound]` (focused `#print axioms`, scratch logs
  `b32.log`, `b32b.log`, `b32c.log`).
- FREE helpers added elsewhere, all green and standard:
  `CategoryTheory.InjectiveResolution.extHomologyIso_hom_naturality_left`
  (`Lib/CategoryTheory/Abelian/Injective/Ext.lean`); `chartSubsetHomeomorph`,
  `locallyContractibleSpace_of_charts` (`Lib/Geometry/Toric/A2/LocalTopology.lean`);
  the degree-zero comparison chain: `extIsoHomologyZero`, `ker_postcomp_d_zero`,
  `sc_zero_g_eq_zero_iff`, `kerDZeroEquivCycles`, `extZeroAddEquivHomologyZero`
  (`Lib/Algebra/Homology/DerivedCategory/Ext/AcyclicResolution.lean`, new import of
  `ShortExactDegreeOne`), `extIsoGlobalHomologyZero`
  (`Lib/Topology/Sheaves/Cohomology/AcyclicResolution.lean`), `homotopy_on_cocycle_zero`
  (`Lib/Algebra/Homology/Homotopy/CocycleEvaluation.lean`),
  `isIso_homologyMap_zero_of_cycle_lifts` (`Lib/Algebra/Homology/HomologicalComplex/CycleLift.lean`),
  `smallCochain_cocycle_lift_exact_zero`, `smallCochain_eq_zero_of_restriction_zero`
  (`Lib/AlgebraicTopology/SingularSmallChains/CochainHomotopy.lean`),
  `globalCochainComparison_cycle_lift_zero`, `globalCochainComparison_injective_zero`,
  `globalCochainComparison_homology_isIso_zero_of_small_chains`,
  `globalCochainComparison_homology_isIso_zero`
  (`Lib/Topology/Sheaves/SingularCochainSheaf/GlobalUnitPositive.lean`),
  `constantSheafGlobalIsoZero`, `globalCochainComparison_homology_isIso_zero_of_metrizable`,
  `constantSheafCohomologyIsoSingularZero`
  (`Lib/Topology/Sheaves/SingularCochainSheaf/ComparisonPositive.lean`).
- Outputs NOT yet proved (3): `sectorLocalSystemIso`, `sectorLocalSystemIso_stalk`,
  `sectorStalkEvaluation_overlap`. They need the stalk evaluation to be an isomorphism at the
  points of a sector (the content of N47 specialized to `q`), the local constancy of the
  evaluations along sections, and the circuit monodromy; see `PROGRESS.md`.
- Focused check of the partial module: `lake.sh build Lib.Geometry.Toric.A2.LocalSystem` —
  exit 0, 8851 jobs, no warnings in the module.

### B47 — N47, the canonical stalk evaluation (PARTIAL, boundary open; return proposed)

- File: `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalSingular.lean` (new, legacy
  header, the ledger's imports plus `FibreStalkEvaluation.ConstantEvaluationBijective`),
  imported from `Lib.lean`; green. Commit 9fc22fe3.
- Outputs proved (4 of 10): `constantSheafZeroValue` (verbatim), `singularOpenComparison`
  (`cohomologyEquiv`, the inverse of `openConstantRestrictionHom` on `H`, then
  `allDegreeComparison`), `singularOpenComparison_value` (`rfl`), `cofinalSingularGerm`
  (verbatim). FREE helper `locallyConnectedSpace_of_locallyContractible` (the track of a
  null-homotopy of a small inclusion is a preconnected neighbourhood), used to supply the
  `LocallyConnectedSpace` instance of the ledger's `singularOpenComparison_value`. All standard
  (`b47a.log`).
- Outputs NOT yet proved (6): `allDegreeComparison_zero_value`, `cofinalEvaluation_existsUnique`,
  `canonicalFibreEvaluation`, `canonicalFibreEvaluation_isIso`,
  `canonicalFibreEvaluation_singular_germ`, `canonicalFibreEvaluation_closed`.
- Return proposed to Stage 5 (hypothesis conservation, node N47): `cofinalEvaluation_existsUnique`,
  `canonicalFibreEvaluation`, `canonicalFibreEvaluation_isIso` and
  `canonicalFibreEvaluation_singular_germ` carry no `[T2Space X] [T1Space Y]`, while
  `canonicalFibreEvaluation_closed` of the same record does. Every stalk-to-fibre tool of `Lib`
  needs them: `stalkToFibre`, `stalkToFibre_neighborhoodGerm`, the finite-closed pullback
  naturality `constantSheafCohomologyIsoSingular_naturality` (the fibre inclusion is a closed
  map only for `T1Space Y`). Without them the existence half of `∃!` needs the naturality of the
  sheaf/singular comparison under *open* restriction in every degree, which `Lib` does not have
  (only the finite-closed form, `Pullback/FiniteClosedPositive.lean`, and only in degrees `n+1`).
  Recommendation: add `[T2Space X] [T1Space Y]` to the four signatures; both consumers (N48 on
  the native cap, B32 on `Cap → ℂ`) have these instances. Not blocking: the degree-zero value
  statement `allDegreeComparison_zero_value` and the degree-zero naturality are needed in every
  variant and are being pursued independently (see `PROGRESS.md`).

### B51 — N51, the local sheaf isomorphism for a singleton complement

- File: `Lib/Topology/Sheaves/OpenRestriction/SingletonComplement.lean` (new, legacy header; the
  ledger's imports plus `OpenRestriction.StalkCriterion`), imported from `Lib.lean`.
- Outputs (2 of 2): `nearbyRestrictionIsoOfSingletonComplement` (`asIso` of the unit, which is
  an isomorphism by `nearbyRestrictionUnit_app_isIso_of_isIso_outside`: on stalks at points of
  `U` by `nearbyStalkUnit_isIso_of_mem`, at the only point outside by the hypothesis),
  `nearbyRestrictionIsoOfSingletonComplement_hom` (`rfl`). Helper
  `nearbyStalkUnit_isIso_outside_of_singleton_complement`.
- Focused check: `lake.sh build Lib.Topology.Sheaves.OpenRestriction.SingletonComplement` —
  exit 0, 2031 jobs; `#print axioms` of all three: `[propext, Classical.choice, Quot.sound]`
  (`scratch/b51.log`).

### B07 — N07, the marked divisor and its fan (PARTIAL, boundary open)

- File: `Lib/Geometry/Toric/A2/Surface.lean` (new, legacy header, the ledger's imports),
  imported from `Lib.lean`; green.
- Outputs proved (14 of 41): `CP`, `topologyCP`, `BlowupThree`, `blowupTransition`,
  `blowupTransitionInv`, `blowupTransition_inverse`, `boundaryRay`, `boundaryCurve`,
  `surfaceCharacter`, `boundaryCharacter`, `C2`, `projectiveNorth`, `projectiveSouth`,
  `projectiveNorthSouth`; all standard (`scratch/b07a.log`). The remaining 27 are listed in
  `PROGRESS.md`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Surface` — exit 0, 8748 jobs.

## Standard checks (head b3af228b, the final state of this seat)

All Lake commands through `/home/goblin/seats/stage6-cusp-fibre/lake.sh` with the git
environment triple; the package-checkout guard reported no change.

- `build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9777 jobs)`
  (`scratch/full3.log` at 40b7fc2d plus the focused build of `Surface.lean`, then re-run at
  b3af228b: 9777 jobs, nothing to rebuild). Center audit: 443 probes, all within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
- `build Lib.AxiomAudit`: `Build completed successfully (9475 jobs)`; 4329 probes (4310 with
  axioms, 19 axiom-free), all standard (`scratch/audit_lib3.log`). `build Shared.Proof.AxiomAudit`:
  `Build completed successfully (9120 jobs)`; 125 probes, all standard (`scratch/audit_shared3.log`).
- `build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9532 jobs)`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps for `Lib/` (no `Hopf`/`Shared`/`Center`/`W4W1`), `Shared/` (no `Hopf`/`Center`),
  `Center/` (no `Hopf`): empty. Forbidden-declaration grep (`sorry`, `axiom`, `native_decide`,
  `opaque`) over the new modules: empty. `git diff --check`: empty.
- `env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native: 108600 constants, 0 from modules with prefix Hopf`.

## Second seat (`stage6-cusp-fibre-2`)

Seat `stage6-cusp-fibre-2`, model Claude Opus 5.5 (effort: high), worktree
`/home/goblin/hopf-stage6-cusp-fibre-2`, branch `seat/stage6-cusp-fibre-2` from `center/native`.

### Preconditions

- `git rev-parse HEAD` before editing: `75930f3bca77786819d804379750543b72308c51` (equals the
  handoff head).
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_LEDGER.md`:
  `0cfc9b0061c5b2df6fe747b0d9b0b53a2bd65a9b7eff3c471a53857beea07201`. The manifest names the
  first frozen hash `74151c7237587528aa633966adfba9e13713596082b989e8f5e07aa6d833b118`; node N47
  was amended at Stage 5 (its four signatures gained `[T2Space X] [T1Space Y]`, the return
  proposed by the first seat), everything outside N47 byte-identical. The coordinator reported
  the independent re-freeze of the amended ledger as GO (hash `0cfc9b00…`, at HEAD 75930f3b,
  review appended to `CENTER_NATIVE_CUSP_FIBRE_LEDGER_REVIEW.md`); N47, N48 and the remainder
  of N32 are therefore unfenced and taken in ledger order.
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_TEXTBOOK.md`:
  `c773ab0a748adb29fae4aafab3dfe4ed982fadd89db2130e976626509cbac7fb` (equals the handoff hash).
- Toolchain: Lean v4.33.0 through `/home/goblin/seats/stage6-cusp-fibre-2/lake.sh`.

### B07 — N07, six-ray surface and blowup atlas (COMPLETE)

- File: `Lib/Geometry/Toric/A2/Surface.lean` (legacy header; imports beyond the ledger's:
  `Lib.Geometry.Toric.A2.ChartTransition`, `Lib.Geometry.Toric.A2.LocalTopology`,
  `Mathlib.Geometry.Manifold.{IsManifold.Basic, ContMDiff.Atlas, MFDeriv.SpecificFunctions}`).
  New FREE helper module `Lib/Geometry/Toric/A2/ChartTransition.lean` (imported from `Lib.lean`;
  no project constants): dual bases of the cones (`dualChar`), the chart transition theorem
  `chart_eq_chart_dual` (a chart point whose vanishing rays are rays of `τ` lies in `chart τ`,
  with the dual characters of `τ` as coordinates), analyticity of characters, multiplicativity
  `charValue_add`, and the normalized character vectors `projChar`.
- Outputs: all 41 public declarations of N07, the remaining 27 added at this boundary
  (`surfaceBlowupHomeo`, `boundaryParam`, `surfaceBlowupHomeo_torus`, `squareProjectiveLine`,
  `projectiveLineClass`, `genericLinePoint`, `genericLineBlowup`, `lineParam`, `lineClass`,
  `boundaryFundamentalClass`, `surfaceGenerator`, `boundaryParam_character`, the six chart and
  manifold instances, `surfaceMonomialChart` (+ `_value`, `_atlas`), `projectiveLineCharts_standard`,
  `boundaryCurveMap`, `HolomorphicEmbedding`, `boundaryCurve_holomorphic`, `lineParam_holomorphic`,
  `capCharts_monomial`). Choices where the ledger leaves a body open:
  - `surfaceBlowupHomeo`: the projective character maps `[χ^{(1,1,0)} : χ^{(1,0,0)} : 1]` and
    `ℓᵢ = [χ^{a_{i+1}} : χ^{a_{i+2}}]`, normalized in each chart at a character minimal on its rays;
    inverse on the six affine regions `{ℓ_a, ℓ_b in fixed affine charts}` of `Bl₃ℙ²` by the face
    charts; that a point whose image lies in the `c`-th region lies in the `c`-th face chart is a
    finite check on rays (`ray_mem_chartCone`, by `decide`).
  - `surfaceMonomialChart σ i hi`: the inverse of the open embedding
    `y ↦ chart σ (Fin.insertNth i 0 y)`; the atlas of `S` is the set of these, `chartAt` a chosen one.
  - `projectiveLineComplexCharts`: the inverses of `projectiveNorth` and `projectiveSouth`.
  - `capComplexCharts`: the atlas of all open partial homeomorphisms whose inverse is the monomial
    chart map `capMk ∘ chart σ` on a target inside the tube; transitions are chart transitions
    after a translation (`analyticAt_capChart_capChartMap`).
  - `boundaryParam k`: `[z : 1]` and `[1 : w]` go to the two face charts of the cones containing
    the `k`-th ray; it is a homeomorphism onto the curve (closed embedding of the compact `ℙ¹`).
  - `squareProjectiveLine` maps the boundary of the square to `[1 : 0]`; the cycle condition is
    `squareChain_boundary` for the corresponding based square.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Surface` — `Build completed successfully
  (8750 jobs)`, no warnings in the two modules.
- Consumer probe `scratch/probe_N07.lean`: every theorem and definition statement of the ledger
  block re-elaborated verbatim against the declarations (38 statements, the three `abbrev`s are
  verbatim in the file); `#print axioms` of all 41 outputs within
  `[propext, Classical.choice, Quot.sound]` (`boundaryRay`, `boundaryCharacter`: `[propext]`)
  (`scratch/b07.log`).
- Commits: 90a3a1c5, 80781700.

### B08 — N08, exceptional normal lines, boundary classes and degree (PARTIAL; return recorded)

- File: `Lib/Geometry/Toric/A2/Divisors.lean` (new, legacy header; imports the ledger's module,
  `Model`, `Surface`, `Mathlib.Geometry.Manifold.VectorBundle.Tangent`,
  `Mathlib.Analysis.SpecialFunctions.Complex.Circle`), imported from `Lib.lean`.
- Outputs proved (33 of 55): `boundaryClass`, `intersectionMatrix`, `canonicalClass`,
  `canonicalClass_square`, `exceptional_normal_transition`, `boundary_intersections`,
  `normalClutching`, `normalClutching_degree` (by `coordinateH1_matrix_natural`),
  `canonicalDivisorCycle`, `blowupJacobian`, `infinityJacobian`, `blowup_canonical_transition`,
  `infinity_canonical_transition`, `NormalFibre`, `normalTangentTopology`, `normalBundleTopology`,
  the structure `CPLineClutching` with its constructor and five fields, `CPLineClutching.transition`,
  `unitCircleCoordinates` (`Fin 1 → AddCircle 1 ≃ AddCircle 1 ≃ Circle`), `unitCircleCoordinates_value`,
  `CPLineClutching.loop` (the normalized inverse transition on the unit circle), `loop_value`,
  `CPLineClutching.degree`, `CurvesTransverse`, `CanonicalFibre`, `surfaceCharacterDifferential`,
  `HasCanonicalDivisor`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Divisors` — `Build completed successfully
  (8756 jobs)`; probe `scratch/probe_N08.lean` re-elaborates the statements of the 33 outputs,
  `#print axioms` all within `[propext, Classical.choice, Quot.sound]` (`scratch/b08.log`).
- RETURN to Stage 1–3, node N08, `geometricIntersection_existsUnique` (and with it its
  consumers in the node: `intersectionForm`, `intersectionForm_geometric`,
  `intersectionForm_generators`, `intersectionForm_boundary`, `canonicalDivisor_geometric`).
  The statement is true but not provable from the node's recorded predecessors (N01, N07) and Lib:
  (1) uniqueness of a bilinear form on `H₂(S;ℤ)` with the geometric properties needs that the four
  classes `surfaceGenerator` span `H₂(S;ℤ)`, which is the homology computation of N20, a
  successor of N08; (2) existence needs, for *every* holomorphic embedding `c : ℙ¹ → S`, that the
  form evaluates `[c]·[c]` to the clutching degree of the normal bundle and counts transverse
  intersection points — the topological intersection theory of a closed oriented 4-manifold
  (integral Poincaré duality, Lib's registered placeholder P-1, and the Thom isomorphism of the
  normal bundle of an embedded surface, i.e. a tubular neighbourhood theorem), none of which is a
  node of the decomposition or a sentence of the textbook (P010 uses the intersection form as
  known). Proposed repair (for Stage 1–3): either a node establishing the intersection pairing of
  `S` with these properties (with N20's spanning statement moved before it), or replacing
  `GeometricIntersection` by the explicit form `diag(1,-1,-1,-1)` in the coordinates of N20.
- Deferred, not returned (no obstacle in the statement; size): `normalBundleClutching` (a chart
  independent choice of normal coordinate along a holomorphic embedding),
  `normalBundleClutching_independent`, `exceptional_normal_bundle_transition`,
  `exceptional_normal_bundle_clutching`, `exceptional_normal_bundle_degree`,
  `line_normal_bundle_degree`, `GeometricIntersection` (its signature names
  `normalBundleClutching`), `boundary_classes` and `canonicalDivisorCycle_formula` (the relations
  `C₂ = H − E₁ − E₂`, … in `H₂(S)` need either N20's coordinates or explicit bounding chains),
  `logarithmicCanonicalForm` (+ `_value`, `_divisor`), `pullbackAffineCanonicalForm` (+ `_value`,
  `_divisor`, `_class`). None of the N08 outputs is used by name outside N08 except by N20/N21
  (`canonicalClass`, `canonicalDivisorCycle`, `intersectionForm`, `intersectionMatrix`), so the
  path to CF2 (N09–N17, N26–N39) is independent of the deferred and returned items.

### B09 — N09, normalization and exact branch identifications (PARTIAL)

- File: `Lib/Geometry/Toric/A2/Normalization.lean` (new, legacy header; the ledger's imports plus
  `LocalTopology`, `Model`, `Surface`), imported from `Lib.lean`.
- Outputs proved (27 of 30): `normalization` (`s ↦ capMk s`), `normalization_quotient`,
  `normalization_fibre` (a preimage of `capMk y` is the translate `deck (-(v₀,v₁)) y` for its
  vanishing ray `v`, unique by freeness), `normalization_surjective`, `doubleLocus`, `D`,
  `doubleSphere` (`ν ∘ boundaryParam k`, `k = 0,1,2`), `tripleP`, `tripleQ` (images of the vertices
  of `up(0,0)` and `down(0,-1)`), `doubleSphere_intersections`, `analyticGerms`, `coordinateGerm`,
  `crossingIdeal`, `CrossingRing`, `BranchRing`, `branchRingMap`, `branchRingMap_mk`,
  `normalization_opposite` (the translation by `-n_k` maps the face points of the `k`-th curve
  literally onto those of the `(k+3)`-th), `normalization_local_branches` (a cap chart shrunk so that
  the coordinates outside the vanishing set `I` do not vanish; the index of a preimage is locally
  constant), `doubleSphere_normalization`, `doubleSphere_endpoints`, `surfaceHolomorphicGerms`,
  `fibreHolomorphicGerms`, `NormalizationGerms`, `normalizationGermMap` (pullback of germs along
  `ν`, holomorphic by `capCharts_monomial` on the face charts), `normalizationGermMap_value`, the
  structure `AnalyticNormalizationChart`. The finite statements about the six cones
  (`cone_not_opposite`, `cone_shift_trivial`, `cone_shift_vertex`, `cone_ray_boundary`) are decided.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Normalization` — `Build completed successfully
  (8751 jobs)`; probe `scratch/probe_N09.lean` (all 27 statements re-elaborated, `#print axioms`
  all within `[propext, Classical.choice, Quot.sound]`, `scratch/b09.log`).
- Deferred, not returned (true statements; they need the algebra of convergent power series, which
  neither Mathlib nor Lib provides): `branchRing_normalization` (that `ℂ{x}/(xᵢ)` is a normal
  domain finite over `ℂ{x}/(∏_{i∈I} xᵢ)` and is its normalization), `normalizationAnalyticChart`
  (the ring isomorphism of holomorphic germs of `W` with `ℂ{x}/(∏ xᵢ)` needs that an analytic germ
  vanishing on `{∏ xᵢ = 0}` is divisible by `∏ xᵢ`), `normalization_actual_integralClosure`.
  None of the three is used by name outside N09.

### B10 — N10, positive hexagon and polar surface quotient (COMPLETE)

- File: `Lib/Geometry/Toric/A2/PolarSurface.lean` (new, legacy header; imports the ledger's module,
  `Divisors`, `Model`, `Surface`, `Normalization`), imported from `Lib.lean`. Helpers added to
  `Surface.lean`: `isOpenMap_projMk'`, `isOpenQuotientMap_projMk'`, `compactSpace_CP`,
  `isClosed_blowupThree`, `compactSpace_blowupThree`, `compactSpace_S`.
- Outputs: all 11. The torus `T_f` acts by `x_k ↦ x_k e(⟨m_k, y⟩)` on the chart of each cone
  (`torusAct`, well defined since `χ^m ↦ χ^m e(m₀y₀ + m₁y₁)`); `polarSurface (h,y) = y·h`.
  `polarSurface_surjective` by moduli and arguments in a chart; `polarSurface_eq_iff` by equality of
  the nonnegative character values and the dual-basis decomposition of a lift of `y - y'`.
  `hexagon_disc`, `hexagon_boundary_disc`: the planar coordinates
  `(λ₀ - λ₁, λ₂ - λ₁)`, `λᵢ = |aᵢ|²/(|aᵢ|²+|bᵢ|²)` of the exceptional coordinates `ℓᵢ = [aᵢ : bᵢ]`,
  are injective on the (compact, closed) positive part by monotonicity against
  `a₀a₁a₂ = b₀b₁b₂`, onto the planar hexagon `|X|,|Y|,|Y-X| ≤ 1` by an intermediate value argument,
  and the radial map of the hexagon gauge identifies it with the unit ball of `ℝ × ℝ`; the boundary
  curves are where two ratios are `0` and `1` (`cone_boundary_iff_lines`, decided).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.PolarSurface` — `Build completed
  successfully (8758 jobs)`; probe `scratch/probe_N10.lean` re-elaborates all statements, 11
  `#print axioms` lines within `[propext, Classical.choice, Quot.sound]` (`scratch/b10.log`).

### B11 — N11, the standard collapse and theta graph (COMPLETE)

- File: `Lib/Geometry/Toric/A2/Collapse.lean` (new, legacy header; imports the ledger's module,
  `Model`, `Normalization`, `PolarSurface`, `Surface`), imported from `Lib.lean`.
- Outputs: all 12. The planar hexagon tiles the plane under `Λ = G(ℤ²)`,
  `G(z) = (2z₁ - z₀, z₁ - 2z₀)` (`exists_hexagon_translate`, a floor/triangle argument); two
  hexagon points differing by a nonzero lattice vector lie on opposite sides paired by one of the six
  gauge-two vectors (`hexagon_translate_cases`), and the corresponding positive points differ by the
  translation by the boundary ray (`hexagon_pair`). `collapse(z, y) = ν(y · h)` with `h` the
  positive point over `G(z̃ - n)` (independent of `n`, continuous by the locally finite closed cover
  by the cells, descended along `ℝ² × T_f → T_B × T_f`); with `G = T⁻¹ ∘ (-B₀)`, `T` the linear map
  sending the hexagon sides to the dual-cell sides facing the boundary rays, so that the base point
  of `collapse(z, y)` is `-B₀ z` as for the marking. `baseProjection` descends
  `(h, y) ↦ G⁻¹(hexagon coordinates of h)` along the closed quotient map `H × T_f → W`
  (`polar_fibre`); `baseSection = collapse ∘ baseIncl`; the homeomorphism off the double locus by
  injectivity (trivial stabilizers off the boundary) and the closed-map criterion.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Collapse` — `Build completed successfully
  (8759 jobs)`; probe `scratch/probe_N11.lean`, 12 `#print axioms` lines within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b11.log`).

### B12 — N12, good pairs and the relative quotient comparison (PARTIAL, 36 of 39)

- File: `Lib/Geometry/Toric/A2/RelativePairs.lean` (new, legacy header; imports the ledger's
  modules), imported from `Lib.lean`. `PolarSurface.lean`: `mem_boundaryHex_iff_hexGauge`
  extracted from the proof of `hexagon_boundary_disc` (statement unchanged).
- Outputs (36): the relative complex as `coker(C(A) → C(X))`, compared with Lib's
  `relativeComplex` (`relativeComplexIso`, natural); short exactness; the reduced complex as
  `ker(C(X) → C(pt))`; collapses `X/A`, `quotientPairMap`, the comparison
  `c ↦ q_* c - (const)_* c`. `goodPairReducedEquiv` (Hatcher 2.22): the comparison factors as
  `C(X,A) ≅ C(X,A)_Lib → C(X/A,pt)_Lib ≅ C̃(X/A)` (pointed complex = reduced complex), and the middle
  map is bijective by the five lemma for `(X,A) → (X,U)`, `(X/A,pt) → (X/A,U/A)` (homotopy
  equivalences `A ≃ U`, `pt ≃ U/A` from the collar, the latter descended along the quotient),
  excision to `Aᶜ`, `{pt}ᶜ` and the homeomorphism `Aᶜ ≅ {pt}ᶜ`; naturality on chains.
  `collapse_goodPairs`: the radial collar `{gauge > 1/2}` of the planar hexagon, `G(t,p) =
  ((1-t)/g(p) + t) p`, transported to the polygon, times `T_f`, and descended along the polar
  quotient `H × T_f → W` and along `H × T_f → T_B × T_f ≅ F` (`collar_descend`; the only
  identifications lie over the boundary, `polarQ_fibre`). `collapse_quotientHomeo`,
  `polygon_quotientHomeo`: surjections of compact Hausdorff spaces injective off the collapsed
  closed subset (`quotientPairHomeo`, `t2Space_quotientPair` by normality);
  `collapseRelativeEquiv` from the two good-pair equivalences and the homeomorphism.
- Deferred (not returned): `polygonChain`, `polygonChain_boundary`, `polygonChain_baseClass`;
  the hexagon edges are not affine in any chart, so the chain is the singular cone from the
  centre, and its class in `H₂(T_B)` has to be compared with `productTorusTopClass 2`.
  Consumer: N16.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.RelativePairs` — `Build completed
  successfully (8765 jobs)`; probe `scratch/probe_N12.lean` re-elaborates the 36 statements,
  36 `#print axioms` lines within `[propext, Classical.choice, Quot.sound]` (`scratch/b12.log`).

### B13 — N13, the relative suspension of a compact space (COMPLETE)

- File: `Lib/AlgebraicTopology/SingularHomology/RelativeSuspension.lean` (new, legacy header;
  imports the ledger's modules and `SingularHomology.Sum`), imported from `Lib.lean`.
- Outputs: all 17. `intervalRelativeEquiv`: the connecting map of `(I × T, ∂I × T)` followed by
  the component at `1` of `H_n(∂I × T) ≅ H_n(T) × H_n(T)` (`∂I × T ≅ T ⊔ T`, compact to
  Hausdorff); bijective since the two ends `T → I × T` are homotopic homotopy equivalences (kernel
  of `H_n(∂I × T) → H_n(I × T)` the antidiagonal, `H_{n+1}(∂I × T) → H_{n+1}(I × T)` onto).
  Generator from `∂(I × a) = {1} × a - {0} × a` (`crossProductEdge_boundary`,
  `crossProductZeroLeft_pointChain`) and `connectingMap_cycleClass`; naturality on generators
  (every relative class is `[I × a]` by injectivity). The collar `[0,1/3) ∪ (2/3,1]` with the
  clamped squeeze `t ↦ clamp((3 - 2s)(t - 1/2) + 1/2)` gives the good pair; it descends to a
  collar of the basepoint of the collapse, which is a contractible neighbourhood. The reduced
  statements follow from `goodPairReducedEquiv` and its naturality.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularHomology.RelativeSuspension` —
  `Build completed successfully (8766 jobs)`; probe `scratch/probe_N13.lean`, 17 `#print axioms`
  lines within `[propext, Classical.choice, Quot.sound]` (`scratch/b13.log`).

### B14 — N14, the square times a compact space (PARTIAL, 12 of 15)

- File: `Lib/AlgebraicTopology/SingularHomology/DiscProduct.lean` (new, legacy header; imports the
  ledger's modules and `CirclePaths`), imported from `Lib.lean`.
- Outputs (12): `squareRelativeEquiv` is the connecting map of `(I² × T, ∂I² × T)` followed by the
  perimeter homeomorphism `∂I² ≅ ℝ/ℤ` (perimeter coordinate `(s+t)/4` resp. `1 - (s+t)/4`, an
  explicit inverse on `[0,1)`) and the second coordinate of Lib's Künneth splitting
  `circleProductHomologyEquiv`; bijective because the corner `T → I² × T` is a homotopy
  equivalence through the boundary and the first coordinate is the projection. The generator:
  `∂(I × (I × a))` is the counterclockwise boundary loop crossed with `a`
  (`squareProductChain_boundary`), and the loop's perimeter image is homologous to the positive
  loop (quarter arcs, `pathClass_trans`, simple connectivity of `ℝ`), so `positiveCircleCross` and
  `circleProductHomologyEquiv_positiveCircleCross` give `a`. `squareRelative_low` and naturality as
  for N13. `squareBoundary_goodPair` by the radial sup-gauge collar of the square times `T`;
  `squareSuspensionHomeo` by `quotientPairHomeo` for `((s,t),x) ↦ (s,[(t,x)])`;
  `squareSuspension_comparison` composes the inverses of the good-pair and homeomorphism maps.
- Deferred (not returned): `reducedSuspensionEquiv`, `reducedSuspension_natural`,
  `squareSuspension_reduced_composite`. The first is the reduced suspension isomorphism for an
  arbitrary compact Hausdorff space with a collared basepoint; the reduced suspension's basepoint
  neighbourhoods contain neighbourhoods of both ends, so the two-cone Mayer–Vietoris needs the
  enlarged cones (or the product theorem for the pairs `(I,∂I) × (X,x₀)`). The square route above
  does not need it; no consumer in the ledger uses the three names (`grep` of the signatures).
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularHomology.DiscProduct` —
  `Build completed successfully (8767 jobs)`; probe `scratch/probe_N14.lean`, 12 `#print axioms`
  lines within `[propext, Classical.choice, Quot.sound]` (`scratch/b14.log`).

### B15 — N15, homology of the double curves (PARTIAL, 3 of 4)

- Files: `Lib/Geometry/Toric/A2/DoubleHomology.lean` (new, legacy header; the ledger's imports plus
  `Coproduct`, `Suspension`, `SphereHomology`, `PathComponents`, `CircleProduct`) and the FREE
  helper `Lib/Geometry/Toric/A2/ProjectiveLineHomology.lean`; both imported from `Lib.lean`.
  `RelativePairs.lean` gained `collar_descend_mem` (fibre condition only on the collar) and
  `contractibleSpace_of_collar`.
- Helper: `ℙⁿ` is Hausdorff (`projector`, the injective continuous map `[v] ↦ v v*/|v|²`);
  `lineDegree : H₂(ℙ¹) ≃ ℤ` with `lineDegree projectiveLineClass = 1` — the square map collapses
  `∂I²` to `[1 : 0]` and is bijective elsewhere (inverse `w ↦ w/(1 + max(|Re w|, |Im w|))`), the square
  collar descends to a collar of `[1 : 0]`, so `H₂(ℙ¹) ≅ H₂(ℙ¹, [1:0]) ≅ H₂(I², ∂I²) ≅ H₀(pt)` and
  `squareRelative_generator` evaluates the class.
- Outputs (3): `D ≅` the bouquet `(Fin 3 × ℙ¹)/(poles)`; Mayer–Vietoris for the complements of the
  two poles (contractible by the affine scalings; their overlap is `Fin 3 × (ℙ¹ ∖ poles) ≃ₕ` three
  circles) gives `H₀ = ℤ`, `H₁ ≅ ker(ℤ³ → ℤ) ≅ ℤ²`, `H₂ ≅ ℤ³`, zero above. The degree-two coordinates
  are the degrees of the retractions `D → ℙ¹` (identity on one sphere, the fold
  `[z₀ : z₁] ↦ [|z₀| : |z₁|]` on the others), surjective by the sphere classes and hence bijective
  (surjective endomorphisms of `ℤ³` are injective); `doubleHomologyCoordinates_generators` follows.
- Deferred (not returned): `thetaHomologyCoordinates`. It needs the identification of `theta =
  baseProjection '' D` with the theta graph (base points of the boundary curves through the moment
  coordinate, the side pairings of the hexagon); the consumer N33 uses its edge coordinates, so it
  must be the Mayer–Vietoris coordinate of the three edges.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.DoubleHomology` — `Build completed successfully
  (8807 jobs)`; probe `scratch/probe_N15.lean`, 3 `#print axioms` lines within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b15.log`).

### B12 (continued) — `polygonChain`, `polygonChain_boundary` (now 38 of 39)

- `polygonChain` is `-∑ₖ (-1)^(k+1) [cone from the centre over the k-th edge]`, the cone being the
  radial contraction of the polygon (in hexagon coordinates) applied to `I × edgeₖ`
  (`crossProductEdge`). Its boundary: each cone contributes the constant edge at the centre (the
  signs sum to zero), minus the edge, and the radial segments at the end points; the end points of the
  edges are the cone vertices `vertexPt (curveSouth k)`, `vertexPt (curveNorth k)`
  (`curveNorth = ![5,1,1,3,3,5]`, `curveSouth = ![0,0,2,2,4,4]`), so the segments telescope.
- Still deferred: `polygonChain_baseClass`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.DoubleHomology` (all dependants) — `Build
  completed successfully (8807 jobs)`; probe of the two outputs within the standard axioms
  (`scratch/b12b.log`).

### B16 — N16, vanishing of the relative connecting maps (COMPLETE)

- File: `Lib/Geometry/Toric/A2/RelativeBoundary.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs: all 6. `fibreRelativeCoordinates`: `H_{n+2}(W, D) ≅ H_{n+2}(H × T_f, ∂H × T_f)` (polar
  quotient; good pairs and `polygon_quotientHomeo`) `≅ H_{n+2}(I² × T_f, ∂I² × T_f)` (the radial
  homeomorphism of the polygon with the square; `relativeMap_bijective_of_homeomorph`) `≅ H_n(T_f)`
  (`squareRelativeEquiv`); `fibreRelative_low` likewise. `paired_boundary_cancellation`:
  `polarQ ∘ (edge_{k+3} × id) = polarQ ∘ (edge_k × id)` (deck pairing, `normalization_polar_deck`)
  and the signs `(-1)^{k+1}` are opposite. Generator: `squareRelative_of_loop` evaluates the square
  equivalence on any relative cycle whose boundary is a loop of perimeter class one times `a`; the
  polygon loop has class one — the six edges lie on the sides `X = -1, Y - X = 1, Y = 1, X = 1,
  Y - X = -1, Y = -1` (fixed exceptional coordinates), each lifts continuously along one branch of the
  perimeter coordinate, and the vertex values `1, 7/8, 5/8, 1/2, 3/8, 1/8, 0` telescope to the
  positive loop. `relativeBoundary_zero`: every class is a generator, whose boundary chain is zero.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.RelativeBoundary` — `Build completed
  successfully (8808 jobs)`; probe `scratch/probe_N16.lean`, 6 `#print axioms` lines within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b16.log`).

### B17 — N17, homology of the central fibre (PARTIAL, 3 of 6)

- File: `Lib/Geometry/Toric/A2/CentralHomology.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (3): `fibreRank`; `fibreHomologyCoordinates` — with `relativeBoundary_zero` the pair
  sequence of `(W, D)` is short exact in every degree; degrees 0, 1 come from `D`, degrees 3, 4 from
  `H_{n-2}(T_f)` (`productTorusHomologyEquiv`), higher degrees vanish; in degree two the class of
  the polygon times a point (a cycle by `paired_boundary_cancellation`) has base coordinate one and
  splits the sequence, `H₂(W) ≅ ℤ ⊕ ℤ³` with the base coordinate first;
  `fibreHomologyCoordinates_double`.
- Deferred (not returned): `baseClass_coordinates` needs the base-section class
  `c_*[T_B × 0] = [polygon × pt]`, i.e. `polygonChain_baseClass` (N12); the two cohomology outputs
  need the degree-zero cohomology of a path-connected space (not in Lib) and the transfer of the
  degree-two coordinates through the Lib UCT.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.CentralHomology` — `Build completed
  successfully (8809 jobs)`; probe `scratch/probe_N17.lean`, 3 `#print axioms` lines within the
  standard axioms (`scratch/b17.log`).

### B17 (continued) — cohomology coordinates (now 5 of 6)

- `fibreCohomologyCoordinates`: in positive degrees the Lib UCT
  `singularUliftIntCohomologyEvaluation_isIso_of_projective` (the preceding homology is free by
  `fibreHomologyCoordinates`); in degree zero `ULift ℤ`-cochains are identified with `ℤ`-cochains
  (`uliftDualIso`, a natural isomorphism of additive duals) and `uct_zero` applies; the dual
  coordinates of a functional are its values on the coordinate basis (`dualCoords`).
  `fibreCohomologyCoordinates_evaluation` is `dualCoords_spec`. CentralHomology now imports
  `CoverTransfer` and `CoefficientNormalization`.
- Still deferred: `baseClass_coordinates`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.CentralHomology` — `Build completed
  successfully (8858 jobs)`; probe of the five outputs within the standard axioms (`scratch/b17.log`).

### B18 — N18, homology of the projective plane (DONE, 14 of 14)

- File: `Lib/AlgebraicTopology/SingularHomology/ComplexProjectivePlane.lean` (new, legacy header;
  imports the ledger's `CubeChain` and predecessors plus `HopfDegree`, `SphereHomology`,
  `DoubleHomology`, `ProjectiveLineHomology`), imported from `Lib.lean`.
- Outputs: all 14, signatures verbatim (the `by sorry` holes of the four data definitions filled).
  The cube map `cubeProjectivePlane` sends `∂I⁴` onto the line `z₂ = 0` and is injective elsewhere
  (proportional vectors with positive last coordinate have equal real parts), and is onto (the cube
  point `(aᵢ/(s + max|aᵢ|) + 1)/2` of `[a : s]`). The radial cube collar `{max|2xᵢ - 1| > 1/2}`
  descends to collars of the line in `ℙ²` and of the basepoint of `S⁴` (`collar_descend`).
  Two collapses of the cube boundary have homeomorphic targets (`cubeCollapseHomeo`), which gives
  `ℙ¹/pt ≅ S²`, `ℙ²/ℙ¹ ≅ S⁴` and `ℙ²/ℙ¹ ≅ OnePoint ℂ²` (through the explicit homeomorphism of the
  open cube with `ℂ²`; the chart equation holds on the cube point of `(z, 1)`). The collapse
  `ℙ² → S⁴` induces `H_n(ℙ², ℙ¹) ≅ H_n(S⁴, pt)` (good pairs on both sides); with `ℙ¹ ≅ S²` the
  pair sequence gives `H_*(ℙ²)` (degree zero: `ℙ²` is path connected). The top class is the
  preimage of the relative class of the pushed fundamental cube; its image in `H₄(S⁴)` is the cube
  class of the sphere, which generates (every class is `f_*` of it by the Hurewicz isomorphism and
  `factor_cubeHomologyClass_cycle`, and `f_*` is a scalar on `ℤ`), so its top-equivalence value is
  `±1`; the degree-four coordinate is normalized by that unit. Degree two is `lineDegree` through
  `H₂(ℙ¹) ≅ H₂(ℙ²)`.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularHomology.ComplexProjectivePlane` —
  `Build completed successfully (8848 jobs)`; probe `scratch/probe_N18.lean`, 14 `#print axioms`
  lines within `[propext, Classical.choice, Quot.sound]` (`scratch/b18.log`).

### B19 — N19, the projective plane minus three coordinate balls (DONE, 10 of 10)

- File: `Lib/AlgebraicTopology/SingularHomology/PuncturedProjectivePlane.lean` (new, legacy header;
  the ledger's imports plus `ComplexProjectivePlane`), imported from `Lib.lean`.
- Outputs: all 10, signatures verbatim (`by sorry` holes in `projectiveAffine` filled; `exteriorRadius`
  is `1/2`). Balls are the polydiscs `‖v_{i+1}‖, ‖v_{i+2}‖ < ‖v_i‖/2`; radius `1/2` makes them
  disjoint and keeps the generic line `x + y + z = 0` outside. Each closed ball is the image of the
  four-cube through the radial square-to-disc map `w ↦ (max(|Re w|,|Im w|)/|w|) w` in each complex
  coordinate. Generic tools: `collar_sum`, `goodPair_of_cell` (a collared compact space mapping
  homeomorphically onto the complement of a closed set gives a good pair, via `collar_descend` on
  `Z ⊕ A`), `relativeMap_bijective_of_cell` (relative homeomorphisms between good pairs), and the
  homology of `Y × Fin 3`. Hence `H_n(ℙ², A) ≅ H_n(three cubes, boundaries)`, computed by the pair
  sequences (`H₃(∂I⁴) ≅ H₄(I⁴, ∂I⁴) ≅ H₄(S⁴, pt)`): `ℤ³` in degree four, zero otherwise. The
  coordinates are the restrictions to `(ℙ², ℙ² - Bᵢ)`, normalized by `H₄(ℙ²) ≅ H₄(ℙ², ℙ² - Bᵢ)`
  (scaling the `i`-th coordinate deforms `ℙ² - Bᵢ` onto the opposite line `≅ ℙ¹`), so the top class
  maps to `(1,1,1)`; the three cells give a surjection onto `ℤ³`, bijective by the Orzech property.
  `H₃(A) ≅ ℤ³/ℤ(1,1,1)` by the first isomorphism theorem on the connecting map; the exterior homology
  is `ℤ, 0, ℤ, ℤ², 0, …` (`ℤ³/ℤ(1,1,1) ≅ ℤ²` by `(a,b,c) ↦ (a-c, b-c)`).
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularHomology.PuncturedProjectivePlane` —
  `Build completed successfully (8849 jobs)`; probe `scratch/probe_N19.lean`, 10 `#print axioms`
  lines within `[propext, Classical.choice, Quot.sound]` (`scratch/b19.log`).

### B20 — N20, homology of the blown-up plane (PARTIAL, 7 of 11; 4 blocked by the B08 return)

- File: `Lib/Geometry/Toric/A2/SurfaceHomology.lean` (new, legacy header; the ledger's imports plus
  `CentralHomology` for the dual coordinates), imported from `Lib.lean`.
- Outputs (7, signatures verbatim; `blowdown` keeps its `by fun_prop`, with `continuous_blowupMap`
  and `continuous_projCharMap` registered locally as `fun_prop` lemmas): `surfaceHomologyCoordinates`,
  `surfaceCohomologyCoordinates`, `surfaceHomologyCoordinates_generators`, `surfaceDivisorCohomology`,
  `surfaceDivisorCohomology_intersection`, `blowdown`, `surfaceHomologyCoordinates_top`.
  The coordinate points have a global collar in `ℙ²`: scale coordinate `k` by
  `t + (1-t)·clamp(4‖v_k‖/max‖v‖ - 2)` (one on the dominant coordinate, `t` on the others inside the
  balls of N19); it lifts to the blowup by scaling the exceptional coordinates with matching factors,
  so `E = blowdown⁻¹(pts)` (the curves `C₂, C₄, C₀` over `e₀, e₁, e₂`, parametrized by `curveMap`
  and identified by `curveMap_freeLine`) is a good pair and `H_*(S, E) ≅ H_*(ℙ², pts)`. With
  `E ≅ ℙ¹ × Fin 3` the pair sequence gives `H₄(S) ≅ H₄(ℙ²)` through the blowdown, `H₃ = H₁ = 0`
  (connecting-map naturality), `H₀(S) ≅ H₀(ℙ²)`, and in degree two the generic line (homotopic to
  `z₂ = 0` in `ℙ²`, so its blowdown coordinate is one) and the three exceptional classes form a basis
  in the order of `surfaceGenerator`. Cohomology: UCT (`H₁(S) = 0` is projective), dual coordinates,
  then the involution `intersectionMatrix`.
- Blocked, not deferred: `geometricDivisorClass_existsUnique`, `geometricDivisorClass`,
  `surfaceDivisorCohomology_geometric`, `canonicalDivisorCohomology_geometric` — their statements name
  `intersectionForm` (N08), which is part of the B08 RETURN to Stage 1–3. Note for that return: with
  N20 now proved, `surfaceGenerator` is a basis of `H₂(S)`, which settles the spanning half of the
  B08 obstruction; the explicit-form repair (`diag(1,-1,-1,-1)` in these coordinates) is available.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.SurfaceHomology` — `Build completed
  successfully (8899 jobs)`; probe `scratch/probe_N20.lean` (7 outputs), `#print axioms` within the
  standard axioms (`scratch/b20.log`).

### B21 — N21, branch rows (PARTIAL, 23 of 36)

- File: `Lib/Geometry/Toric/A2/BranchRows.lean` (new, legacy header; the ledger's imports plus Lib's
  `MayerVietoris.FormalChains`), imported from `Lib.lean`.
- Outputs (23, signatures verbatim with the `by sorry` proof holes filled): `branchZero`, `branchTwo`,
  `branch_images_primitive` (the quotients embed in `ℤ` by `y₀ - y₁`, resp. in `ℤ²` by
  `(y₀ + y₁, y₁ + y₂)`), `BranchSimplex`, `BranchCochains`, `branchFace`, `branchDifferential`,
  `branchAugmentedObject`, `branchAugmentedDifferential`, `branchSimplexComplex` (`d ∘ d = 0`: the
  coboundary is the alternating face sum on Lib's formal chains, `formalBoundary_boundary`),
  `branchSimplex_exact` (cone on the first vertex, `formalBoundary_cone`; a tuple starting with the
  first vertex twice has cancelling boundary), `FibreSheaf`, `doubleToW`, `tripleToW`,
  `normalizationSheaf`, `doubleSheaf`, `tripleSheaf`, `fibreSheafStalk`, `fibreSheafStalk_additive`,
  `boundaryCohomologyRestriction`, `constantSectionValue`, `doubleSectionComponent`,
  `tripleSectionComponent`.
- Deferred (size, no obstacle found in the statements): `branchSheafDifference`, `branchSheafTriangle`
  (via `doubleToW k = normalization ∘ C_k = normalization ∘ C_{k+3}` (`doubleSphere`,
  `normalization_opposite`) and `TopCat.ConstantSheaf.pushforwardHom` under `normalization_*`),
  `branchSheafObject`, `branchSheafDifferential`, `branchSheafComplex`, `branchSheafComplex_stalk`,
  `branchSheafComplex_exact`, `doubleGlobalCoordinates`, `tripleGlobalCoordinates`, `branchZero_actual`,
  `branchSheafDifference_value`, `branchSheafTriangle_value`; and `branchTwo_actual`, which needs the
  classes of `C₁, C₃, C₅` in N20's basis (`H - E - E`; the B08-deferred `boundary_classes`).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.BranchRows` — `Build completed successfully
  (8901 jobs)`; probe `scratch/probe_N21.lean` (23 outputs; the pattern-matching `branchAugmentedObject`
  is checked by its two defining equations), `#print axioms` within the standard axioms
  (`scratch/b21.log`).

### Continuation of the second seat (Claude Fable 5.1, effort: high)

The seat was resumed by a fresh agent (model Claude Fable 5.1, effort high) from the branch at
85e9d38a (B21 partial). The ledger hash re-verified: `0cfc9b00…` (the re-frozen N47 amendment,
GO). Three untracked files were in flight at the cut-off: the N33, N34 and N35 modules below; they
were finished to the state recorded here and committed with their boundaries. Trailer from here on:
`Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>`.

### B33 — N33, oriented edge displacements and graph winding (PARTIAL, 4 of 5)

- File: `Lib/Geometry/Toric/A2/GraphWinding.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (4, signatures verbatim): `edgeDisplacement`, `thetaCharacter`, `graph_period`,
  `graph_marking_coefficients` (both by `Fin.sum_univ_three` and `linarith`/`ring`).
- Deferred (not returned): `theta_inclusion_period`; its statement names `thetaHomologyCoordinates`,
  the deferred output of N15 (B15).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.GraphWinding` — `Build completed successfully
  (8861 jobs)`, no warnings in the module; probe `scratch/probe_N33.lean` (4 statements
  re-elaborated), `#print axioms` within `[propext, Classical.choice, Quot.sound]` (`thetaCharacter`:
  `[propext]`) (`scratch/b33.log`).
- Commit: 2266d5fd.

### B34 — N34, the mixed-cycle formula (PARTIAL, 3 of 4)

- File: `Lib/Geometry/Toric/A2/MixedCycles.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (3, signatures verbatim): `mixedCycle`, `doubleClass`, `angular_two_killed`. The last:
  `collapse ∘ angularIncl` is homotopic to the constant map at `normalization (vertexPt 5)` by the
  homotopy `(t, y) ↦ collapse (productF (π(t · baseCoord v), y))`, `v` the vertex of the fifth cone
  as a positive point (`vertexPt_mem_positiveSurface`); at `t = 1` it is `polarQ (v, y) = ν(y·v) = ν(v)`
  since the vertex is torus-fixed (`torusAct_vertexPt`). Then `singularHomologyMap_comp`,
  `homotopic_homologyMap` and `singularHomologyMap_const_eq_zero` (degree `2 ≠ 0`).
- Deferred (not returned; size, no obstacle found in the statement): `mixedCycle_collapse`, the
  formula `c_*(β ⊗ v) = ∑ θ_k(B₀β) θ_k(v) [D_k]` (P035: replace the base loop by its graph cycle,
  degree `θ_k(v)` of the angular quotient over the `k`-th edge, computed in `H₂(D, {P,Q})`).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.MixedCycles` — `Build completed successfully
  (8860 jobs)`, no warnings in the module; probe `scratch/probe_N34.lean` (3 statements),
  `#print axioms` within `[propext, Classical.choice, Quot.sound]` (`scratch/b34.log`).
- Commit: d62fe5ee.

### B35 — N35, the six-column matrix and integral section (PARTIAL, 4 of 5)

- File: `Lib/Geometry/Toric/A2/CollapseMatrix.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (4, signatures verbatim with the `by sorry` proof holes filled): `collapseMatrix`,
  `collapseSection`, `collapseMatrix_section`, `mixed_minor`.
- Deferred (not returned): `collapseMatrix_formula` — needs `mixedCycle_collapse` (N34, deferred),
  `angular_two_killed` and the base class `baseClass_coordinates` (N17, deferred; equivalent to
  N12's `polygonChain_baseClass`).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.CollapseMatrix` — `Build completed successfully
  (8861 jobs)`, no warnings in the module; probe `scratch/probe_N35.lean` (4 statements),
  `#print axioms` within `[propext, Classical.choice, Quot.sound]` (`scratch/b35.log`).
- Commit: 772f2fd7.

### B36 — N36, surjectivity in degrees zero, one, three and four (PARTIAL, 7 of 9)

- File: `Lib/Geometry/Toric/A2/HomologySurjectivity.lean` (new, legacy header; the ledger's imports
  plus `Mathlib.Analysis.Convex.PathConnected`), imported from `Lib.lean`.
- Outputs (7, signatures verbatim): `collapse_degree_zero` (`W` is path connected as the image of
  `Hexagon × T_f`, the hexagon being a closed disc; the collapse preserves the augmentation
  `connectedHomologyZeroEquiv` on point classes), `collapse_degree_one` (`v = B·(v₀,v₁) + A·(v₂,v₃)`
  with the inclusion matrices, `coordinateH1_matrix_natural`, `torusMatrixMap B = baseIncl`,
  `torusMatrixMap A = angularIncl`, and the angular part dies by `collapse_angularIncl_homotopic`
  (N34) in degree `1`), `baseCrossAssembly`, `baseCrossProduct` (verbatim bodies),
  `collapseHomologySection` (by degree: the inverse of the degree-zero bijection; `baseIncl_* ∘
  coordinateH1 ∘ fibreHomologyCoordinates 1`; the explicit section `(y₀,0,-y₁,y₃,y₂-y₁-y₃,0)` in the
  exterior coordinates (`degreeTwoSectionMatrix`); the base cross products of the relative fibre
  coordinates in degrees three and four), `collapseHomologySection_three`,
  `collapseHomologySection_four` (both `rfl`).
- Deferred (not returned): `collapseHomologySection_rightInverse` (degree one needs the base
  section to invert `fibreHomologyCoordinates 1`, i.e. the theta-graph coordinates of N15/N33; degree
  two is N35's `collapseMatrix_formula`; degrees three and four need `baseCrossProduct_relative`) and
  `baseCrossProduct_relative` (the relative image of `[T_B] × a` under the collapse is the generator
  `[H, ∂H] × a` of `squareRelativeEquiv`; needs the chain-level comparison of the collapse on the
  base torus with the polygon cone of N12).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.HomologySurjectivity` — `Build completed
  successfully (8861 jobs)`, no warnings in the module; probe `scratch/probe_N36.lean` (7
  statements re-elaborated, the two verbatim bodies by `rfl`), `#print axioms` within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b36.log`).
- Commit: ebf909c3.

### B26 — N26, positive total space and increasing inward field (PARTIAL, 18 of 21)

- File: `Lib/Geometry/Toric/A2/PositivePart.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (18, signatures verbatim): `positiveCap`, `Positive`, `positiveDepth`, `positive_compact`,
  `QuadrantModel`, the structure `InwardCornerField` with its constructor and thirteen fields.
  `positive_compact`: a positive point of depth at most `1/2` has, by `compact_representatives`
  (`ModelHypotheses`), a representative in the unit polydisc of a triangle at the origin; the
  coordinates of that representative are the dual character monomials of the positive point
  (`charValue_dualChar`, `chart_eq_chart_iff`), hence real and nonnegative (`charValue_positive`), so
  the sublevel is a closed subset of the union of the images of the two compact boxes
  `positiveBox` under `positiveBoxMap (0,0,b)`.
- Deferred (not returned; size, no obstacle found in the statements): `positiveCharts` (the real
  octant charts of the six cones as a `ChartedSpace (EuclideanQuadrant 3)` structure), `positive_smooth`
  (the monomial transitions are smooth on the octants with the vanishing coordinates as unit
  factors), `positiveInwardField` (the patched field `∑ ∂/∂xᵢ` of P028). They need the real-analytic
  version of N07's chart transition theorem `chart_eq_chart_dual` on the real octants, Mathlib's
  `IsManifold` for `modelWithCornersEuclideanQuadrant 3`, and a smooth partition of unity on the
  boundary neighbourhood; none is used by name before N27's `positive_levelCollar` (which uses
  `Positive`, `positiveDepth`) and `firstHitCollar_of_inward` (which uses `InwardCornerField`).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.PositivePart` — `Build completed successfully
  (8760 jobs)`, no warnings in the module; probe `scratch/probe_N26.lean` (the statements re-elaborated,
  the verbatim bodies by `rfl`, the structure fields by projection), `#print axioms` within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b26.log`).
- Commit: d2bf3adb.

### B27 — N27, the level-preserving corner collar (PARTIAL, 17 of 19)

- File: `Lib/Geometry/Manifold/Collar/CornerLevel.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (17, signatures verbatim): `LevelCollar`, the structure `FirstHitCollar` with its
  constructor and fourteen fields (`set_option linter.unusedVariables false in` on the structure
  keeps the ledger's binder `hJ` in `curves` verbatim without a warning).
- Deferred (not returned; size, no obstacle found in the statements): `positive_levelCollar` (the
  collar (9) of P029 for the positive part; it needs `positiveInwardField` of N26 and
  `firstHitCollar_of_inward`) and `firstHitCollar_of_inward` (the boundary-hitting argument of P029:
  Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt` gives integral curves only at interior
  points of the model with corners, so the field has to be extended past the coordinate hyperplanes
  chart by chart as P029 says, with uniqueness on overlaps).
- Focused check: `lake.sh build Lib.Geometry.Manifold.Collar.CornerLevel` — `Build completed
  successfully (8761 jobs)`, no warnings in the module; probe `scratch/probe_N27.lean` (the
  definition by `rfl`, the structure fields by projection), `#print axioms` within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b27.log`).
- Commit: 7a0f02a9.

### B28 — N28, polar family over the positive ray (PARTIAL, 9 of 10)

- File: `Lib/Geometry/Toric/A2/PolarFamily.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (9, signatures verbatim): the structure `PolarFamily` with its constructor and seven fields.
- Deferred (not returned): `polarFamily` — the family `(b, y, r) ↦ h(b,r)·y` of P030 needs the level
  collar `positive_levelCollar` (N27, deferred) and the stabilizer identification at `r = 0`
  (`polarSurface_eq_iff`, N10) for the compact-to-Hausdorff bijection argument.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.PolarFamily` — `Build completed successfully
  (8762 jobs)`, no warnings in the module; probe `scratch/probe_N28.lean` (the fields by projection),
  `#print axioms` within `[propext, Classical.choice, Quot.sound]` (`scratch/b28.log`).
- Commit: f48d0eff.

### B29 — N29, agreement with the specified model marking (PARTIAL, 1 of 2)

- File: `Lib/Geometry/Toric/A2/MarkedHomotopy.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (1, signature and body verbatim): `fibreIntoTube`.
- Deferred (not returned): `collapse_marking_homotopic` — its statement names `polarFamily.bound`
  (N28, deferred); the homotopy is `r ↦ polarFamily.map (x, r)` composed with the translation
  homotopy of the marking (P030, P031).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.MarkedHomotopy` — `Build completed successfully
  (8768 jobs)`, no warnings in the module; probe `scratch/probe_N29.lean`, `#print axioms` within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b29.log`).
- Commit: ec67b254.

### B30 — N30, agreement with the native marking (PARTIAL, 4 of 6)

- File: `Center/Native/CuspFibre/Collapse.lean` (new, legacy header; the ledger's imports),
  imported from `Center.lean`.
- Outputs (4, signatures verbatim): `nativeCollapse` (`nativeFibreEquiv ∘ collapse` under
  `nativeModelHypotheses`), `nativeCollapse_transport` (`rfl`), `nativeMarkingInto` (the native collar
  `collarTorus x 0 r`, continuous through `ToricCap.collar` on the mapping torus, of height norm `r`
  by `norm_capHeight_collar`), `nativeMarkingInto_val` (`rfl`).
- Deferred (not returned): `native_marked_homotopy`, `native_marked_tube_homotopy` — both are the
  transport of N29's `collapse_marking_homotopic` (deferred) along `nativeCapEquiv` and
  `native_marking`.
- Focused check: `lake.sh build Center.Native.CuspFibre.Collapse` — `Build completed successfully
  (9031 jobs)`, no warnings in the module; probe `scratch/probe_N30.lean`, `#print axioms` within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b30.log`).
- Commit: 595c0976.

### B31 — N31, actual specialization equals invariant collapse pullback (PARTIAL, 2 of 4)

- File: `Lib/Geometry/Toric/A2/Specialization.lean` (new, legacy header; the ledger's imports),
  imported from `Lib.lean`.
- Outputs (2, signatures verbatim): `clemensToW` (the endpoint `R(1, ·)` of `clemensRetraction`,
  landing in `W` by `endpoint` and `norm_eq_zero`), `clemensToW_endpoint` (`rfl`).
- Deferred (not returned): `specialization_eq_collapse` (its statement names `polarFamily.bound`,
  N28 deferred; the proof is (8) of P031 through N29's `collapse_marking_homotopic` and the
  retraction homotopy) and `collapse_monodromy_fixed` (P032: the circuit homotopy
  `marking_circuit_homotopic` (N03) transported through `specialization_eq_collapse`; the collapse
  alone does not admit a direct monodromy homotopy since the shear `(z,y) ↦ (z, y + (-z₁, z₀))` has
  no continuous scaling on the torus).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Specialization` — `Build completed successfully
  (8769 jobs)`, no warnings in the module; probe `scratch/probe_N31.lean`, `#print axioms` within
  `[propext, Classical.choice, Quot.sound]` (`scratch/b31.log`).
- Commit: bbcf4950.

### B38 — N38, unimodular specialization for the standard model (PARTIAL, 7 of 12)

- File: `Lib/Geometry/Toric/A2/IntegralSpecialization.lean` (new, legacy header; the ledger's
  imports), imported from `Lib.lean`.
- Outputs (7, signatures verbatim): `torusHomologyExteriorCoordinates` (degree `0`: the augmentation
  `connectedHomologyZeroEquiv`; `1`: `(coordinateH1Equiv 4).symm`; `2`, `3`: the exterior
  coordinates; `4`: `productTorusHomologyEquiv 4 4`), `torusHomologyExteriorCoordinates_one`,
  `_two`, `_three` (`rfl`), `_four` (`productTorusHomologyEquiv_topClass`), `torusExteriorCoordinates`
  (the dual coordinates `dualCoords` of the homology coordinates through the UCT evaluation
  `torusEvaluationEquiv`, `torusEvaluationZero`, as for `fibreCohomologyCoordinates` in N17),
  `torusExteriorCoordinates_evaluation` (`dualCoords_spec` in each degree).
- Deferred (not returned): `torusExteriorCoordinates_zero` (the degree-zero coordinate is the
  evaluation on the point class; relating it to `zeroCohomologyValue` needs the comparison of
  `uct_zero`'s evaluation with `zeroCochainEvaluate`), `torusExteriorCoordinates_monodromy` (degrees
  `1`–`3` follow from `coordinateH1_matrix_natural`, `coordinateTorusH2Coordinates_matrix`,
  `coordinateTorusH3Coordinates_matrix` and `uliftIntCohomologyEvaluation_natural` with
  `monodromy b = (∧ᵇ M₀⁻¹)ᵀ`; degree `4` needs the determinant action on the top class, degree `0`
  the naturality of the point value), `specializationIso`, `specializationIso_eq_pullback`,
  `specialization_dual_matrix` (P039: injectivity with primitive image from the split surjectivity
  of N36's `collapseHomologySection_rightInverse`, the image in the fixed lattice from N31's
  `collapse_monodromy_fixed`, equality of ranks from N37; all three predecessors deferred).
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.IntegralSpecialization` — `Build completed
  successfully (8946 jobs)`, no warnings in the module; probe `scratch/probe_N38.lean` (7 statements),
  `#print axioms` within `[propext, Classical.choice, Quot.sound]` (`scratch/b38.log`).
- Commit: 69ea9191.

### Repair — duplicate helper name between N20 and N22

- The full `Lib` build (`build Lib Shared Center Center.Proof.AxiomAudit W4W1`) failed at
  `Lib.lean`: `import Lib.Geometry.Toric.A2.SurfaceHomology failed, environment already contains
  'Geometry.Toric.A2.shrinkFactor.eq_1' from Lib.Topology.Homotopy.NormalCrossingCollapse`. The
  B20 module (second seat) had a private-use helper `shrinkFactor` (the collar scaling factor of
  the coordinate points) with the same name as N22's `shrinkFactor`; the focused checks of B20
  never imported both. The helper is renamed `collarShrinkFactor` in `SurfaceHomology.lean` (ten
  occurrences; not a ledger output; no statement changed). A scan of all modules in the namespace
  `Geometry.Toric.A2` found no other duplicate top-level name.

## Standard checks (continuation of the second seat, head 908c7b0b plus this docs commit)

All Lake commands through `/home/goblin/seats/stage6-cusp-fibre-2/lake.sh` with the git
environment triple; the package-checkout guard reported no change.

- `build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9806 jobs)`
  (`scratch/std2.log`, after the `collarShrinkFactor` repair; the first run `scratch/std1.log`
  failed on the duplicate name recorded above). Center audit: 443 probes, all within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
- `build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9560 jobs)`
  (`scratch/std3.log`).
- `build Lib.AxiomAudit Shared.Proof.AxiomAudit`: `Build completed successfully (9526 jobs)`;
  4438 probes, all within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`
  (`scratch/std3.log`). The audit files were not extended by the second seat (its B07–B21 and
  the continuation's B26–B31, B33–B36, B38 outputs are probed by the per-boundary
  `scratch/probe_Nxx.lean` files, logs `scratch/bxx.log`).
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps for `Lib/` (no `Hopf`/`Shared`/`Center`/`W4W1`), `Shared/` (no `Hopf`/`Center`),
  `Center/` (no `Hopf`): empty. Forbidden-declaration grep (`sorry`, `axiom`, `native_decide`,
  `opaque`) over `Lib/Geometry/Toric/A2/`, `Lib/Geometry/Manifold/Collar/CornerLevel.lean` and
  `Center/Native/CuspFibre/`: empty. `git diff --check`: empty.
- `env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native: 108600 constants, 0 from modules with prefix Hopf`.

## Summary (continuation of the second seat)

- Model: Claude Fable 5.1 (effort high), resumed from 85e9d38a.
- Boundaries with new green commits (all PARTIAL): B33 (4/5, 2266d5fd), B34 (3/4, d62fe5ee),
  B35 (4/5, 772f2fd7), B36 (7/9, ebf909c3), B26 (18/21, d2bf3adb), B27 (17/19, 7a0f02a9),
  B28 (9/10, f48d0eff), B29 (1/2, ec67b254), B30 (4/6, 595c0976), B31 (2/4, bbcf4950),
  B38 (7/12, 69ea9191); repair 908c7b0b (`collarShrinkFactor`).
- Returns: none new (the B08 return of the second seat stands; N47's amendment is re-frozen, GO).
- Not started: B39 (CF2; every output needs a deferred predecessor: `collapseMatrix_formula` of
  N35 and `specializationIso` of N38), B48, B49, B50, B52; the rest of B32 and B47.
- CF2 remains registered in `Center/Native/CuspFibre/PLACEHOLDERS.md` (N39 not proved).

## Continuation: seat `stage6-cusp-stalk` (2026-11-08)

Model: Claude Opus 5.5 (effort high). Worktree `/home/goblin/hopf-stage6-cusp-stalk`, branch
`seat/stage6-cusp-stalk` from `seat/stage6-cone-sheaf-naturality @ c0242c33`.

Verified before editing:

- `git rev-parse HEAD` = `c0242c330e83b349d3fa6f9fb2059726329dfea4` (the recorded branch head).
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_LEDGER.md` =
  `e09db2a4ca5ff523de782137cc1469cd1e04534922cbafa27a229231f126a385` (the re-frozen GO hash).

Builds through `/home/goblin/seats/stage6-cusp-stalk/lake.sh` with the git environment triple.
Per boundary: `lake.sh build <destination module>`, a signature probe generated from the census
record extracts (`example : ∀ <binders>, <type> := @name` for every output and `rfl` checks of
every verbatim definition body, in the recorded `open`/namespace context; generator and logs in
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-cusp-stalk/probe/`), and `#print axioms` of every
new public declaration (also appended to `Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean`).

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B32 (N32, rest) | `3ac7cb91` | `sectorLocalSystemIso`, `sectorLocalSystemIso_stalk`, `sectorStalkEvaluation_overlap` (N32 now 16/16) | build ✔, probe ✔ | within bounds (50 probes) |
| B47 (N47, rest) | `e6355a56` | `allDegreeComparison_zero_value`, `cofinalEvaluation_existsUnique`, `canonicalFibreEvaluation`, `canonicalFibreEvaluation_isIso`, `canonicalFibreEvaluation_singular_germ`, `canonicalFibreEvaluation_closed` (N47 now 10/10) | build ✔, probe ✔ | within bounds |
| B48 (N48) | `224d11c0` | `nativeDirectImage`, `nativeStalkEvaluation`, `nativeStalkEquivAll`, `nativeStalkEquivAll_evaluation`, `nativeStalkEquivAll_succ` (5/5) | build ✔, probe ✔ | within bounds |
| placement repair | `0ff8f78e` | N38's `torusExteriorCoordinates_zero`, `torusExteriorCoordinates_monodromy` moved to their recorded file | build ✔ (Lib and centre consumer) | within bounds |
| B49 (N49) | `ee1c577d` | all 13 outputs | build ✔, probe ✔ | within bounds (84 probes) |
| B50 (N50, partial) | `c4c40dd0` | 8 of 9: all except `nearbyUnit_eq_specialization` (returned) | build ✔, probe ✔ (8 outputs) | within bounds |

### Implementation notes

- Degree zero (N47 keystone): `Lib/CategoryTheory/Abelian/Injective/ExtZeroHom.lean` proves that the
  Ext class of the augmentation of an injective resolution is `Ext.mk₀ 𝟙` (a computation in the
  derived category) and hence that `extFunctorObjZeroIsoCoyoneda` inverts `Ext.mk₀`;
  `Lib/Topology/Sheaves/SingularCochainSheaf/ZeroComparison.lean` shows that on a global section
  of `A_X` the augmentation `A_X ⟶ 𝒮⁰` is the sheafified value cochain, that
  `constantSheafCohomologyIsoSingularZero = ConstantCohomologyNaturality.zeroComparison`, and that
  the two degree-zero normalizations of the library agree.  Hence
  `allDegreeComparison = ConstantCohomologyNaturality.comparison` in every degree
  (`allDegreeComparison_eq_comparison`) and the cone-sheaf naturality seat's `comparison_naturality`
  applies in degree zero too.
- `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalComparison.lean` (FREE): the
  stalk-to-fibre map of any normalization on a germ, followed by the comparison of the fibre, is the
  singular restriction to the fibre of the comparison of the intrinsic open class
  (`comparison_stalkToFibre_germ`, via `pullback_finiteClosed` and `comparison_naturality`);
  bijectivity under cofinal singular data and under cofinal retractions; every germ is the germ of
  an actual section (`derivedNeighborhoodSection`).
- N32: the cap over a disc in a sector deformation retracts onto the central fibre over its centre
  (`sectorBallEquiv`), giving `sectorCofinalRetractions`; classes of the torus pulled back along the
  projection of the trivialization give sections whose germs evaluate to the class
  (`sectorLocalSystemMap_stalk_evaluation`); the adjoint morphism out of the constant sheaf is an
  isomorphism on stalks.  The binder `hO : ContractibleSpace O.domain` of the record is not needed
  (kept, linter off for the two declarations).  The overlap formula is `sectorMark_add_int`
  (iterating `sectorMark_circuit`).
- `locallyConnectedSpace_of_locallyContractible` moved verbatim from `CofinalSingular.lean` to
  `Lib/Topology/Homotopy/LocallyContractibleConnected.lean` (same name), because `LocalSystem`
  needs it before `CofinalSingular`.
- The earlier proposed T2/T1 return of N47 is moot: the re-frozen record carries the instances.
- N49: the punctured disc is covered by the two slit discs as sectors; the values of a section on
  a connected sector are constant (germ comparison with the sector section of its value); the
  arguments agree on the upper half disc (k = 0) and differ by one turn on the lower half disc
  (k = 1), so values are circuit invariant and invariant classes glue (`existsUnique_gluing'`).
  The nearby stalk is computed by a compatible neighbourhood evaluation through punctured discs
  of chosen radius (`nearbyEvaluation`, cofinally bijective).
- Placement repair (needed by N49): N38's FREE outputs `torusExteriorCoordinates_zero` and
  `torusExteriorCoordinates_monodromy` had landed in `Center/Native/CuspFibre/IntegralSpecialization.lean`;
  they and their helpers now live in the recorded N38 file `Lib/Geometry/Toric/A2/IntegralSpecialization.lean`.
  Edits: `value_pullback` and `evaluation_pointClass` are public (used by the remaining centre
  proofs); the two uses of `Center.Native.exteriorSquare_transpose`/`exteriorCube_transpose` cite the
  new FREE copies `LocalSystemMatrices.exteriorSquare_transpose`/`exteriorCube_transpose` (identical
  statements and proofs).

### Returns

- **N50 `nearbyUnit_eq_specialization` → Stage 5 (dependency placement).** Its statement names
  N38's `specializationIso`, which landed in `Center/Native/CuspFibre/IntegralSpecialization.lean`
  (its proof uses the CF2 collapse formula and `collapse_monodromy_fixed`, whose import closure
  reaches `Center.Native.CuspFibre.Geometry`, `PolygonClass`, `InwardPush`).  The recorded FREE
  destination `Lib/Geometry/Toric/A2/NearbyUnit.lean` cannot import it.  Options for Stage 5: place
  this one output CHARGED in a centre file, or move the CF2 chain to `Lib`.  The other 8 outputs
  of N50 are in place.

### Not done (deferred for size, no obstacle found)

- **B52 (N52, 0/12).** No mathematical or interface obstacle; not started for lack of session
  room.  Plan: the native family over the cusp neighbourhood is the model over the disc, uniformly
  in the framing: `projection_capInclusion` gives `f_ℓ ∘ capInclusion ℓ = capProjection`, and
  `capProjection = Φ ∘ capHeight` for `Φ(0) = cusp`, `Φ(t) = baseCuspEnd(1/2)(angle t, |t|)`, an open
  embedding of the disc of radius `1/2` onto `nativeCuspOpen (1/2)`; with `nativeCapEquiv`
  (`capHeight ∘ nativeCapEquiv = q`) the native tube is the model tube over `Φ`.  Either (a) state
  the sector machinery of `LocalSystem.lean`/`NearbySections.lean` (`sectorSection`,
  `sectorValue_isLocallyConstant`, overlap, gluing over the two slit discs, nearby evaluation)
  for a family modelled on the cap through `(Φ, κ)` and instantiate it natively, using the generic
  `comparison_stalkToFibre_germ`, `stalkToFibre_isIso_of_cofinalRetractions`,
  `derivedNeighborhoodSection_germ`; or (b) prove that higher direct images commute with restriction
  to opens of the base and transport along `(Φ, κ)`.  `nativeNearbyFibreHomeo` is the transported
  `nearbyFibreHomeo` up to the translation `isotopy 0` of `native_marking` (homotopic to the
  identity); `nativeNearbyUnitIso` follows from `nearbyRestrictionIsoOfSingletonComplement` (N51)
  once the stalk unit at the cusp is an isomorphism, which is `nativeNearbyUnit_eq_specialization`
  with `nativeSpecialization` and `nativeStalkEquivAll` isomorphisms.  The model statement of the
  returned N50 output is provable in a centre file from `specialization_eq_collapse`
  (`Center/Native/CuspFibre/InwardSpecialization.lean`), `fibreClassGerm_evaluation`,
  `puncturedSectionsCoordinates_evaluation` and `nearbyTargetCoordinates_germ`.

### Final check lines (seat `stage6-cusp-stalk`, head before this receipt commit `2e6e12d9` + EOF fix)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (10228 jobs).`; 10447 `#print axioms` lines, all within
  `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0, `Build completed successfully (9771 jobs).`
- Isolation greps (`--include='*.lean'`): `Lib/` imports nothing of Shared/Hopf/Center/W4W1/Unused;
  `Shared/` nothing of Hopf/Center; `Center/` nothing of Hopf — all empty.  Forbidden-declaration
  grep (`sorry`, `axiom`, `native_decide`, `maxHeartbeats`, `opaque`) over the changed `.lean` files:
  empty.
- `git diff --check c0242c33 HEAD` — clean (after removing two blank lines at end of file).
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`
  — `closure of Center.Native.mathoverflow_1973_of_native_realization: 118940 constants, 0 from modules with prefix Hopf`.

### Simpler mathematics

The degree-zero comparison would be simpler if `allDegreeComparison` were defined as
`ConstantCohomologyNaturality.comparison` (now proved equal): naturality in every degree is then
available without the separate finite-closed degree-zero and positive-degree routes.  The local
constancy of a section over a sector needs no constant-sheaf isomorphism: the sector section of
its value has the same germ at one point, hence near it (`sectorValue_isLocallyConstant`); the
N32 isomorphism `sectorLocalSystemIso` is a consequence, not an input, of the N49 computation.

Summary: B32, B47, B48, B49 complete; B50 8/9 (one output returned to Stage 5); B52 not started.
Model: Claude Opus 5.5, effort high.

## Continuation: seat `stage6-cusp-stalk-2` (2026-11-09)

Model: Claude Opus 5.5 (effort high). Worktree `/home/goblin/hopf-stage6-cusp-stalk-2`, branch
`seat/stage6-cusp-stalk-2` from `seat/stage6-cusp-stalk @ 15ae98ff` (verified).  Ledger verified at
`e09db2a4ca5ff523de782137cc1469cd1e04534922cbafa27a229231f126a385` on start; during the seat the
Stage-5 placement amendment of N50 was frozen GO: ledger
`a342ef0d4f3191ee3755bebb8157b001fc3e9032b17dfab234f44ba0fa80e2ba` (review section "Final GO
2026-11-09 - N50 placement after C1-C5"), which places `nearbyUnit_eq_specialization` in the new
centre file `Center/Native/CuspFibre/ModelNearbyUnit.lean`.  Builds through
`/home/goblin/seats/stage6-cusp-stalk-2/lake.sh`; signature probe generated with the previous
seat's generator from the N52 record extract, probes and logs in
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-cusp-stalk-2/probe/` (`P52.lean`: 16 examples
— 12 signatures and the verbatim bodies of `nativePuncturedBase`, `nativeNearbyPoint`,
`nativeNearbyFibreEvaluation`, `nativePuncturedSectionGerm` by `rfl` — green; the only `sorry`s are
the record's placeholder membership proofs inside the probed types; `P50m.lean` for the N50
output).

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B52 helpers (chart, sectors) | `17199018` | FREE `BaseChart.lean` (`singularSection`, `BaseChart`); `NearbyChart.lean`; first half of `NearbySections.lean` | build ✔ | within bounds |
| B52 helpers (punctured disc) | `23423504` | `nativePuncturedCoordinates` and its evaluation/restriction | build ✔ | within bounds |
| B52 (N52, 9 of 12) | `9d730829` | `nativePuncturedBase`, `nativeNearbyPoint`, `nativeNearbyFibreHomeo`, `_val`, `nativeNearbyCofinalRetractions`, `nativeNearbyFibreEvaluation`, `nativePuncturedSectionGerm`, `nativeNearbyCoordinates`, `nativeNearbyCoordinates_evaluation` | build ✔ | within bounds |
| B52 (N52 complete, 12/12) | `0e0b03ba` | `nativeNearbyUnit_eq_specialization`, `nativeNearbyUnitIso`, `nativeNearbyUnitIso_hom` | build ✔, probe ✔ (16 examples) | all 12 `[propext, Classical.choice, Quot.sound]` |
| B50 (N50 complete, 9/9; amended placement) | `47e06836` | `nearbyUnit_eq_specialization` in `Center/Native/CuspFibre/ModelNearbyUnit.lean` | build ✔, probe ✔ | `[propext, Classical.choice, Quot.sound]` |

### Implementation notes

- The base map.  `discBase t` is the cusp point at `t = 0` and the point of angle `arg t/2π` and depth
  `|t|` of the cusp end `baseCuspEnd (1/2)` otherwise; the native cap projection is
  `discBase ∘ capHeight` (`capProjection_eq_discBase`).  On the punctured unit disc the image of a
  set `W` is the image under the cusp end of `{(θ, r) : r e^{2πiθ} ∈ W}`
  (`discBase_image`), which gives openness from `polarPoint` alone, without polar charts.
- The chart.  `BaseChart f f'` (FREE) is an identification of `f⁻¹(D)` with `f'⁻¹(φ D)` over an
  open embedding `φ`; it yields the preimage homeomorphisms over opens `V ⊆ D`, the fibre
  homeomorphisms compatible with the fibre inclusions, metrizability of every image preimage and
  transported `CofinalRetractions`.  `cuspChart ℓ` instantiates it for the height of the model cap
  over the punctured disc of radius `1/2` and the native projection, through `nativeCapEquiv` and
  the complete-preimage homeomorphism of the gluing.  This is option (a) of the previous plan: no
  base change of higher direct images was needed.
- Sections from singular classes.  `singularSection` (FREE) represents a singular class on `f⁻¹V`
  by a section over `V`; its germs are the singular germs, so the canonical evaluation of a germ is
  the restriction of the class to the fibre (`canonicalFibreEvaluation_singularSection`).  The
  native sector section is the pullback of a torus class along the sector projection composed with
  the inverse chart homeomorphism.  The remaining sector/punctured-disc argument of
  `Lib/Geometry/Toric/A2/NearbySections.lean` is replayed natively (local constancy, overlap by the
  circuit matrix, gluing over the two slit discs).
- The nearby fibre.  `nativeNearbyFibreHomeo` is the model marking at angle zero read through the
  chart, transported from `discBase r` to the literal `nativeNearbyPoint r` (`discBase_real`);
  `nativeNearbyFibreHomeo_val` is `nativeCapEquiv_marking` (the isotopy at angle zero vanishes), so
  no homotopy correction was needed.  `canonicalFibreEvaluation_point_congr` (FREE) moves marked
  evaluations along an equality of base points.
- The unit.  A class `α` of the central fibre is the germ of `R_ε^*α` (`cuspClassGerm`, `R_ε` the
  model Clemens retraction read natively) and `nativeStalkEquivAll` of it is `α`; its image under the
  unit is the germ of the restriction to the punctured cusp set, whose coordinates are those of
  `j_r^*R_ε^*α = c^*α` by `specialization_eq_collapse`.  This proves
  `nativeNearbyUnit_eq_specialization`; the stalk unit at the cusp is then a composite of three
  additive equivalences, and N51 (`nearbyRestrictionIsoOfSingletonComplement`) gives
  `nativeNearbyUnitIso`.  The model statement N50 is the same argument without the chart.
- Visibility edits, no statement changed: `monodromy_eq`, `invariantsTransfer`
  (`IntegralSpecialization.lean`) and `nativeCapEquiv_marking` (`Collapse.lean`) are no longer
  `private` (used by the new files).

### Final check lines (head `c0cc4ddd`, before this receipt commit)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (10233 jobs).`; 10490 `#print axioms` lines, every axiom among
  `propext`, `Classical.choice`, `Quot.sound`, 0 `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0, `Build completed successfully (9772 jobs).`
- Isolation greps (`--include='*.lean'`): `Lib/` imports nothing of Shared/Hopf/Center/W4W1/Unused;
  `Shared/` nothing of Hopf/Center; `Center/` nothing of Hopf — all empty.  Forbidden-declaration
  grep (`sorry`, `axiom`, `native_decide`, `maxHeartbeats`, `opaque`) over the changed `.lean`
  files: empty.
- `git diff --check c0242c33 HEAD` — clean.
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`
  — `closure of Center.Native.mathoverflow_1973_of_native_realization: 118940 constants, 0 from modules with prefix Hopf`.

### Simpler mathematics

The native computation needed no restatement of the model sector machinery for a family "modelled
on the cap": a single chart structure plus sections represented by singular classes suffices, and
the same two lemmas would let the model file `NearbySections.lean` drop its sector-specific
`sectorClass`/`openIntrinsicEquiv` route.  The degree-zero/positive-degree split never appears.

Summary: B52 complete (12/12); B50 complete (9/9) by the amended placement; nothing returned.
Model: Claude Opus 5.5, effort high.
