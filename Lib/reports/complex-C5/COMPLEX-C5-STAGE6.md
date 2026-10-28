# Holomorphic cusp filling (C5): Stage 6 receipt

Model: Claude Opus 5.5; effort: high. Author: Fabian Franz.
Worktree: `/home/goblin/hopf-stage6-complex-C5`; branch: `seat/stage6-complex-C5`.

## Frozen inputs

Verified before editing:

- `git rev-parse HEAD`: `729e943e2b6df91c4a8a717a8259185ee04adf42`, matching the handoff.
- Ledger SHA-256: `e2d5b6667cdbdf61d8b8316a2291efccb79538160c89c4370951879becb9aede`, matching the freeze.
- Textbook SHA-256: `ff32fc1c438cbd60353079fd0c02ed1e52b805ee91de5471df22b068927d8b91`.
- Decomposition SHA-256: `6045d25ebe24586943a44cdc75ff566533d8fe6e8fde1f3b01393147ceb197c0`.
- Initial status: only untracked `SEAT.md` (never committed).
- Lake only through `/home/goblin/seats/stage6-complex-C5/lake.sh` with the Git environment triple.
- Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/complex-C5/`.

## Actual supplier signatures

See `SUPPLIER-SIGNATURES.md` beside this file. Every earlier interface name named by the C5
records (117), every declaration of the frozen supplier blocks (912) and every HEAD dependency
(839) resolves at `729e943e`. No supplier wait arises from a missing declaration.

Already landed at the head (222 of the 446 C5 public names): all outputs of C5-N09, C5-N12,
C5-N14, C5-N34, C5-N35, C5-N36, C5-N37 and 22 of the 32 outputs of C5-N23 (C3 landed these as its
own nodes). These boundaries are adoption boundaries; their status is recorded below.

## Boundaries

### C5-N01 — Holomorphic atlas and free quotient

- Destination: new `Lib/Geometry/Complex/Cusp/Characters.lean`; legacy header, recorded opens,
  namespace `ComplexGeometry.CuspFilling`, `universe u v w t`.
- Outputs (5): `regularCharacter`, `regularCharacter_chart`, `regularCharacter_holomorphic`,
  `quotient_character`, `atlas_real_smooth`; signatures verbatim from the record.
- Proof: the character value is constant on gluing classes by `faceEmbedding_character`;
  holomorphy through `toricChartMap_localDiffeomorph` and `characterEvaluation_holomorphic`; the
  quotient by `free_quotient_topology`, `quotient_isManifold`, `holomorphic_descent`; real
  smoothness by `contDiffOn_infty_of_one` and restriction of scalars.
- Imports differ from the record's production list: the record names
  `Lib.Geometry.Complex.Toric.CountableFan`, `Lib.Geometry.Complex.PeriodBasics`,
  `Lib.Geometry.Manifold.Complex.Biholomorph`; `complexCharts` (in the signature) lives in
  `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient`, which none of them imports, and the
  free-quotient topology lives in `Lib.Geometry.Complex.PeriodQuotient`. The file imports
  `CountableFan`, `PeriodQuotient`, `TriangleQuotient` (no dead import). Import-only; no type change.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.Characters` —
  `Build completed successfully (8734 jobs).`
- Axioms: separate importing probe, all 5 within `[propext, Classical.choice, Quot.sound]`.
- Registered in `Lib.lean`; probed in `Lib/AxiomAudit.lean`.
- Commit: `8106c520`.

### C5-N02 — Native topological toric suppliers

- Destination: new `Center/Native/Complex/CuspTopology.lean`; legacy; recorded `open Topology`,
  namespace `Center.Native.Complex.CuspFilling`; import `Center.Native.ClosedCenterData`.
- Output: `native_topological_inputs`, verbatim signature; proof assembles the landed instances and
  `ToricCap.chart_isOpenEmbedding`, `ToricCap.isQuotientCoveringMap_capMk`.
- Focused check: `lake.sh build Center.Native.Complex.CuspTopology` — `Build completed successfully (9006 jobs).`
- Axioms: within `[propext, Classical.choice, Quot.sound]`. Registered in `Center.lean`, probed
  in `Center/Proof/AxiomAudit.lean`.
- Commit: `dff60f35`.

### C5-N03 — The natural native cap

- Destination: new `Center/Native/Complex/NaturalCusp.lean`; legacy; recorded context
  (`noncomputable section`, `open Manifold`, `open scoped ContDiff`, namespace
  `Center.Native.Complex.CuspFilling`, `open ComplexGeometry`); imports exactly the record's three.
- Outputs (9), verbatim signatures and the recorded `nativeConeIndex` body; `naturalCapAtlas`
  keeps `charts := inferInstance`.
- Proof (P003–P004): every native fan cone is a ray cone of each triangle whose cone contains it
  (an integral height-one vector of a unimodular triangle cone is a ray); characters are those
  nonnegative on the rays, and a character point is the monomial in the dual-basis values
  (`char_expansion`). The comparison sends a character point to the chart of a chosen triangle
  with dual-basis coordinates; independence of the triangle is the native transition lemma
  `chartInv_eq_iff`. The inverse sends chart coordinates to the monomial character point;
  invariance uses the intersection face of `nativeSmoothFan`. Holomorphy uses the toric chart
  local diffeomorphisms, `characterEvaluation_holomorphic` and the coordinate biholomorphism of a
  cone; the native complex structures use `contDiffOn_transition` and the covering quotient.
- Private helpers only (cone combinatorics in dual coordinates, the two comparison maps,
  chart-wise holomorphy on the native threefold); none is consumed elsewhere.
- Focused check: `lake.sh build Center.Native.Complex.NaturalCusp` — `Build completed successfully (9093 jobs).`
- Axioms: all 9 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `9765f174`.

### C5-N04 — Full-period correction on a periodic toric space

- Destination: new `Lib/Geometry/Complex/Cusp/PeriodicFan.lean`; legacy; recorded context; imports
  the record's two.
- Outputs (26 incl. structure constructors/fields), verbatim; the membership proof inside the
  statement of `correctedAction_dense_formula` (a `by sorry` in the probe) is supplied.
- Proof (P005–P006): the dense-torus point is the character point `m ↦ u^m q^{m_g}` of any cone;
  all these chart points agree through intersection faces, so the formula holds in every chart.
  The cocycle is `exp(2πi C(q) m)`; the action and its laws are `correctedToricAction` and
  `correctedToricAction_laws`; the dense formula is `correctedToricAction_chart` with
  `correctedChartAction_character` and the shear character.
- Warning kept: `correctedAction` is a `def` of class type (semireducible), as recorded.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.PeriodicFan` — `Build completed successfully (8765 jobs).`
- Axioms: all 26 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `8cad9a1a`.

### C5-N05 — Uniform radius on an extended parameter interval

- Destination: new `Lib/Geometry/Complex/Cusp/SmallDrift.lean`; legacy; recorded context.
- Outputs (4), verbatim.
- Proof (P008–P008a): `‖v‖ ≤ ‖B⁻¹‖‖Bv‖` gives `‖Bv‖ ≥ 2c‖v‖`; the imaginary correction is bounded
  on the closed half-radius disc (compactness, `realMatrixOperatorMap`), so the radius
  `min(r₀/2, e^{-T}, 1/2)` with `T = 2πK(1+ε)/c` gives `(1+ε)‖D/ℓ‖ ≤ c`; then the reverse and direct
  triangle inequalities; the imaginary-part identity from `log|e^{2πiζ}| = -2π Im ζ`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.SmallDrift` — `Build completed successfully (8766 jobs).`
- Axioms: all 4 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `84d50c8c`.

### C5-N06 — Real periods form a full lattice

- Destination: new `Lib/Geometry/Complex/Cusp/PeriodLattice.lean`; legacy; imports as recorded.
- Outputs (4), verbatim; `realPeriodEquiv_formula` holds by `rfl`.
- Proof (P008): explicit real inverse; the lattice is the integral span of the basis
  `(standard basis of ℝ^{2g}).map realPeriodEquiv` (`Module.Basis.mem_span_iff_repr_mem`), so
  Mathlib's `ZSpan` instances give discreteness and `IsZLattice`; fractional parts give the
  unit-cube representatives and hence compactness of the quotient.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.PeriodLattice` — `Build completed successfully`.
- Axioms: all 4 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `347f7b5c`.

### C5-N07 — The filled quotient is separated and proper

- Destination: new `Lib/Geometry/Complex/Cusp/Filling.lean`; legacy; recorded context; imports the
  record's two.
- Outputs (36 incl. `FillingData` constructor and fields), verbatim.
- Proof (P009–P011, P027 joint quotient): dense-torus position `log|u|/log|q|` bounded on maximal
  chart balls and shifted by `L_a(q) m` under the action; with N05's margin this bounds returns
  (`return_bound`), giving proper discontinuity of the joint action on tube × `[-ε, 1+ε]` and, by
  torsion-freeness, freeness; Hausdorff second-countable complex quotients and holomorphic heights
  by the Lib covering-quotient theorems; normal crossings by an explicit monomial coordinate change
  in a maximal chart; properness from translates into finitely many unit polydiscs (locally finite
  periodic triangulation) plus density of positive-height points near the central fibre; the
  smooth joint quotient over `(-ε, 1+ε)` from joint holomorphy of the action in a complex scalar,
  restricted to real scalars, as a covering quotient of tube × open interval.
- Unrecorded helpers consumed from N04's file, made public there (for the ledger):
  `ComplexGeometry.CuspFilling.torusCharacter`, `torusCharacter_apply`,
  `denseTorusPoint_of_characters` (probed in `Lib/AxiomAudit.lean`).
- Warning kept: `jointAction` is a recorded `def` of class type.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.Filling` — `Build completed successfully (8768 jobs).`
- Axioms: all 36 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `26f73815`.
- Hygiene follow-up: `atlas_real_smooth` (C5-N01) re-proved `ComplexManifold.induced_real_isManifold`;
  it now applies that lemma (separate commit "Use the existing real structure of a complex atlas").

### C5-N08 — Exact exponential uniformization

- Destination: new `Lib/Geometry/Complex/Cusp/Uniformization.lean`; legacy; recorded context;
  imports the record's two.
- Outputs (3), verbatim; the `by sorry` obligations inside `restrictedPeriods` and
  `puncturedOpen` are supplied (unimodularity of `-B`, holomorphy, nondegeneracy from
  `FillingData.nondegenerate`, openness).
- Proof (P012–P013): the dense-torus map is a biholomorphism of the toric domain onto the
  positive-height part of the tube (holomorphic in a maximal chart; inverse by the torus
  coordinates of the chart); it intertwines the cusp toric action with label `ℓ` and the corrected
  action with label `-ℓ`, so it induces a homeomorphism of orbit spaces (`orbitHomeomorph`), which
  is biholomorphic (covering-quotient holomorphy and the restricted local diffeomorphism of the
  filled projection); composed with C3's `cuspExponentiation`.
- Unrecorded helpers of `Filling.lean` consumed here and made public there (for the ledger):
  `IsMaximalCone`, `mem_smoothChartOpen_of_maximal`, `maximalChartPoint`,
  `coordinates_maximalChartPoint`, `maximalChartPoint_coordinates`,
  `maximal_basis_last`, `toricHeight_maximalChartPoint`, `exists_maximalChartPoint`,
  `maximalTorusCoordinates`, `maximalChartPoint_characters`, `torusCharacters_unique`
  (all in `ComplexGeometry.CuspFilling`; probed in `Lib/AxiomAudit.lean`). Correction 2026-10-28:
  `maximalChartPoint_apply` was listed here but is used only inside `Filling.lean`; it is now private
  (see "Integration and review fixes 2026-10-28").
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.Uniformization` — `Build completed successfully (8769 jobs).`
- Axioms: all 3 outputs and 12 helpers within `[propext, Classical.choice, Quot.sound]`.
- Commit: `4fdd7f41`.

### Adoption boundaries C5-N09, C5-N12, C5-N14, C5-N34, C5-N35, C5-N36, C5-N37

All public outputs of these records are declarations landed at `729e943e` by C3 (as its nodes
N32/N42–N47 and their predecessors) in the recorded destination files and namespaces. Per the
records ("Use the frozen supplier home unchanged" / "consumed verbatim") they are adopted, not
re-proved: every output name resolves (`#check`), and every declaration quoted in the records'
signature blocks occurs verbatim (modulo whitespace) in the destination files — scratch
`sigcheck.py`: N09 21/21, N12 15/15, N14 12/12, N34 28/28, N35 25/25, N36 7/7, N37 15/15 quoted
declarations matched. No source change; no commit of their own (recorded here and in PROGRESS).
- Commit (receipt only): `7279b3a9`.

### C5-N10 — Graph form and removability

- Destination: new `Lib/Geometry/Complex/Cusp/ExtendedPlane.lean`; legacy; recorded context.
  Imports: the record's two plus `Mathlib.Analysis.Complex.Periodic` (the cusp function
  `Function.Periodic.cuspFunction` used for P017's descent).
- Outputs (5), verbatim.
- Proof (P016–P017): transversality at `0` makes the first block of a local frame invertible; its
  determinant stays nonzero nearby and `C = -M₂ M₁⁻¹` is holomorphic (adjugate formula), giving the
  graph. Removability: extend `Q - ζB` by zero below the strip to a globally `1`-periodic function and
  apply Mathlib's cusp-function theorems (differentiability at nonzero `q` and, by boundedness, at
  `0`). The equivariant statement combines the graph with C3's `blockPeriod_exp_kernel`,
  `originalGraphPlane_transverse_iff`, `graphQuotient_real` and `realGraphPeriod_bijective_iff`.
- The recorded hypotheses `hA`, `hdisc`, `hP`, `hcov` of `equivariant_plane_normalized_frame` are
  not needed by the proof (unused-variable warnings; signature kept as recorded).
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.ExtendedPlane` — `Build completed successfully (8763 jobs).`
- Axioms: all 5 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `635cf238`.

### C5-N11 — Integral, real and complex nilpotent subspaces

- Destination: new `Center/Native/Complex/CuspIntegralPlane.lean`; legacy; recorded context; import
  `Center.Native.Complex.CuspGauge`.
- Output: `nilpotent_integral_and_scalar_kernels`, verbatim.
- Proof (P018): integral kernel and image from C3's `nativeNilpotent_exact`; `ℤ⁴/L ≅ ℤ²` by the
  first two coordinates (`quotKerEquivOfSurjective`); over a field `N x = (0, 0, x₁, -x₀)`.
- Focused check: `lake.sh build Center.Native.Complex.CuspIntegralPlane` — `Build completed successfully (9084 jobs).`
- Axioms: within `[propext, Classical.choice, Quot.sound]`.
- Commit: `a3b80e5c`.

### C5-N13 — The compact base and its cusp chart

- Destination: new `Center/Native/Complex/CuspBase.lean`; namespace `Center.Native.Complex.CuspFilling`;
  imports `Center.Native.Complex.PeriodOpenCenter`, `Lib.Geometry.Manifold.Instances.RiemannSphere`.
- Outputs: `compactBaseAtlas`, `compactBaseSphere`, `compactBase_compatibility`, verbatim.
- Proof: the sphere coordinate is biholomorphic by `triangleSphereCoordinate_biholomorphic`; on
  `ℍ / Γ` it is the plane coordinate, holomorphic by `surface_invariant_descent`, followed by the
  affine chart of the sphere. The cusp chart is the chart at `∞` of the sphere composed with the local
  inverse (`holomorphic_inverse_chart`) of `t ↦ t·u(t)` from `triangleCoordinate_primitive_pole`.
- Focused check: `lake.sh build Center.Native.Complex.CuspBase` — `Build completed successfully (9083 jobs).`
- Axioms: all 3 within `[propext, Classical.choice, Quot.sound]`.
- Commit: `3df07a36` (a file-wide `set_option autoImplicit false` was removed in the C5-N15 commit).

### C5-N15 — Holomorphic attachment over a curve

- Destination: new `Lib/Geometry/Complex/Cusp/Attachment.lean`; namespace `ComplexGeometry.CuspFilling`;
  recorded imports plus `Lib.Geometry.Complex.Gluing` (the C1 gluing the record says to reuse) and
  `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient` (home of the frozen `complexCharts` used in the
  recorded signature; the three recorded imports do not provide it).
- Outputs: `productFinModel`, `productFinModel_apply`, `changeModelAtlas`, `changeModelAtlas_identity`,
  `holomorphic_attachment`, verbatim.
- Proof: model change by `ComplexManifold.modelChange`; gluing by `ComplexManifold.holomorphic_gluing`
  and `holomorphic_glue_lift` (the overlap transitions are `G` and `G⁻¹`); Hausdorffness by
  `Glue.t2Space`, separating a point of `X` from a central-fibre point of `N` by the projections;
  properness by splitting a compact `K ⊆ S` along a compact neighbourhood of `p` in `e.source`.
- The recorded hypotheses `hezero`, `hehol`, `heinv` are not needed by the proof (unused-variable
  warnings; signature kept as recorded).
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.Attachment` — `Build completed successfully (8732 jobs).`
- Axioms: all 5 within `[propext, Classical.choice, Quot.sound]`.

### C5-N19 — Partitions, flow, and compact continuation

- Destination: new module `Lib/Geometry/Manifold/Flow/SmoothDependence.lean` (`module`, public imports,
  `public noncomputable section`); namespace `ComplexGeometry.CuspFilling`; recorded import plus
  `Lib.Geometry.Manifold.Flow.Continuation`, the landed home of the smooth local flow.
- Outputs: `smooth_local_flow`, `compact_continuation`, verbatim.
- Proof: `smooth_local_flow` is `FlowConstruction.exists_smooth_local_flow` (smooth in the initial point
  and time by the Picard construction of `Lib.Analysis.ODE.SmoothFlow`), dropping its uniqueness clause;
  `compact_continuation` applies `FlowConstruction.compact_trajectory_continuation` on `[(a+b)/2, b)` and
  glues the extension to the given curve below `(a+b)/2`.
- Focused check: `lake.sh build Lib.Geometry.Manifold.Flow.SmoothDependence` — `Build completed successfully (8726 jobs).`
- Axioms: both within `[propext, Classical.choice, Quot.sound]`.

### C5-N23 — Real residual with exact covariance

- Destinations: `Lib/Geometry/Complex/Cusp/RealGauge.lean` (first block: its 13 signature blocks, i.e. all
  22 `ComplexGeometry` outputs including the structure fields, landed by C3 at `729e943e`; signatures match
  verbatim — adopted, not re-proved) and new
  `Lib/Geometry/Complex/Cusp/GaugeIsotopy.lean` (second block, namespace `ComplexGeometry.CuspFilling`,
  recorded context including its `set_option autoImplicit false`; imports `RealGauge`, `TranslationDefect`).
- Outputs: `gaugeMonodromy`, `gaugeMonodromy_apply`, `gaugeMonodromy_symm_apply`,
  `negativeBoundaryPolynomial`, `realGaugeDefect`, `realGaugeDefect_formula`, `gaugeTranslationFamily`,
  `gaugeTranslationFamily_covariant`, `gaugeTranslation_isotopy_specialization`,
  `real_gauge_end_isotopy`, verbatim.
- Proof: `I ± N` are inverse because `N² = 0`; the defect formula is `realGaugeDelta_formula` with
  `-P(z) + P(θ) = -(P(z) - P(θ))`; covariance is `realGaugeDelta_exact_covariance`; the end isotopy is the
  C3-N42 `translation_family_isotopy` (via the recorded specialization) with `x + uδ = x - uE`, and angle
  and radius preservation read off on representatives (`MappingTorus.mk_surjective`, `base_mk`).
- Warnings (recorded context): two unused-section-instance warnings on `gaugeMonodromy_apply`/`_symm_apply`,
  and the `defProp` lint on the recorded `def gaugeTranslation_isotopy_specialization`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.RealGauge Lib.Geometry.Complex.Cusp.GaugeIsotopy` —
  `Build completed successfully (8756 jobs).`
- Axioms: all 10 within `[propext, Classical.choice, Quot.sound]`.

### C5-N27 — The closed native cusp end

- Destination: new `Center/Native/Complex/ClosedCuspEnd.lean`; namespace `Center.Native.Complex.CuspFilling`;
  recorded context (no `noncomputable section`); import `Center.Native.ClosedCenterData`.
- Output: `compact_closed_native_end`, verbatim.
- Proof: the mapping torus is the image of the compact `T⁴ × [0, 1]` (`glueHomeo_zpow_snd` moves every
  orbit there); the open embedding and the base equation are fields of `toricCuspCap`; the truncation
  `t ≤ d` is the closed half-end `t ≤ 1/2` (`isClosed_inner`) cut by the radius, continuous on it.
- Focused check: `lake.sh build Center.Native.Complex.ClosedCuspEnd` — `Build completed successfully (9006 jobs).`
- Axioms: within `[propext, Classical.choice, Quot.sound]`.

### C5-N30 — Pulling a complex structure back along a homeomorphism

- Destination: new `Lib/Geometry/Complex/Transport.lean`; namespace `ComplexGeometry.CuspFilling`; recorded
  imports.
- Outputs: `pullbackAtlas`, `pullback_projection`, `pullback_transition` (recorded proof), verbatim.
- Proof: `ManifoldAtlasTransport.isManifold`; biholomorphy from `ComplexManifold.transport_biholomorph`;
  separation and countability through the embedding `H`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Transport` — `Build completed successfully (8717 jobs).`
- Axioms: all 3 within `[propext, Classical.choice, Quot.sound]`.

### C5-N25 — Extending an end isotopy to the exterior

- Destination: new `Lib/Topology/Gluing/EndIsotopy.lean`; namespace `ComplexGeometry.CuspFilling`; recorded
  import plus the Mathlib topology the signature needs and the recorded import lacks
  (`Mathlib.Topology.Instances.AddCircle.Real`, `Mathlib.Topology.Order.ProjIcc`,
  `Mathlib.Topology.Algebra.Order.Field`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FunProp`).
- Outputs: `Radius`, `IsotopyOver`, `extend_end_isotopy`, verbatim (recorded `by sorry` membership proofs
  of `0, 1 ∈ [0, 1]` filled by `constructor <;> norm_num`).
- Proof: with `m = min b d₀`, the radial family is `Ψ_r` for `r ≤ m/2`, `Ψ_{σ(r)}` running up to `Ψ_b` on
  `[m/2, 3m/4]`, the isotopy back to the identity on `[3m/4, m]`, and the identity beyond `m`
  (`Continuous.if_le` at the three seams, for the maps and their inverses); conjugated by `e` it extends
  by the identity across the closed truncation `e(A × (0, m])`. Then `b' = m/2`, `d = (m+a)/2`.
- The recorded hypotheses `ha`, `hθ` (and `CompactSpace A`) are not needed (unused-variable warnings;
  signature kept as recorded).
- Focused check: `lake.sh build Lib.Topology.Gluing.EndIsotopy` — `Build completed successfully (1577 jobs).`
- Axioms: all 3 within `[propext, Classical.choice, Quot.sound]`.

### C5-N26 — Comparing two completions of an exterior

- Destination: new `Lib/Topology/Gluing/EndComparison.lean`; namespace `ComplexGeometry.CuspFilling`; import
  `Lib.Topology.Gluing.EndIsotopy`.
- Output: `compare_completions`, verbatim.
- Proof: `extend_end_isotopy` gives `K` on the exterior, equal to `e(x, r) ↦ e(Ψ_r x, r)` for `r ≤ b'`;
  the comparison is `K` on the exterior and, on the cap, `H` below radius `b'` and `K` read through the
  end at radii `≥ b'` (those points already lie in the exterior); the same construction with `K⁻¹`,
  `H⁻¹` is the inverse; both commute with the projections by `hK`, `hH` and `hglue`.
- The recorded hypotheses `hr`, `hr'`, `hzero`, `hzero'` are not needed (unused-variable warnings;
  signature kept as recorded).
- Focused check: `lake.sh build Lib.Topology.Gluing.EndComparison` — `Build completed successfully (1578 jobs).`
- Axioms: within `[propext, Classical.choice, Quot.sound]`.

### C5-N29 — Topological invariants of a homeomorphism over a base

- Destination: new module `Lib/CategoryTheory/Sites/Leray/Homeomorph.lean` (`module`, public imports,
  `public noncomputable section`); namespace `ComplexGeometry.CuspFilling`; recorded imports.
- Outputs: `transportedResolution`, `pushedResolutionIso`, `leraySpectralSequenceIso`,
  `leraySpectralObjectIso`, `topological_invariants`, verbatim.
- Proof: the transported resolution is the image complex under the sheaf equivalence
  (`Equivalence.map_injective_iff`, `singleMapHomologicalComplex`, quasi-isomorphisms preserved by the
  exact equivalence). After `subst hover`, `(H ≫ q)_*` and `q_* ∘ H_*` agree definitionally on
  complexes (sheaf pushforward is precomposition with `Opens.map`, and `Opens.map (H ≫ q)` is
  `Opens.map q ⋙ Opens.map H` on the nose), so the pushed resolutions, the derived objects, the
  spectral sequences and spectral objects agree and all three isomorphisms are `Iso.refl` — the
  differentials are identified literally. The invariants are `mulEquivOfHomotopyEquiv`,
  `homeomorphHomologyEquiv` and `homotopyEquivCohomologyIso` of `H.toHomotopyEquiv`.
- Focused check: `lake.sh build Lib.CategoryTheory.Sites.Leray.Homeomorph` — `Build completed successfully (8778 jobs).`
- Axioms: all 5 within `[propext, Classical.choice, Quot.sound]`.

### C5-N33 — Meromorphic functions and algebraic dimension

- Destination: new `Lib/Geometry/Complex/Meromorphic/AlgebraicDimension.lean`; namespace
  `ComplexGeometry.Meromorphic`; recorded context (with its `set_option autoImplicit false`); recorded
  imports plus `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient`, home of the frozen `complexCharts`
  used in the recorded `HolomorphicOnOpen`.
- Outputs: all 33 recorded names, verbatim.
- Proof: agreement on common domains is transitive by density and continuity; sums, products and
  negatives of representatives on the intersected domains, with local fractions `(a₁b₂ + a₂b₁)/(b₁b₂)`,
  `a₁a₂/(b₁b₂)`, `-a/b` (a product of nowhere locally zero continuous functions is nowhere locally
  zero). The identity theorem: on a convex open subset of `E` by restriction to complex lines and the
  one-variable theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`), then on the
  manifold in charts. On a connected manifold the set where a representative is locally zero is clopen,
  so a nonzero class is nowhere locally zero and has an inverse on `{v ≠ 0}` with local fraction `b/a`.
  The field axioms hold pointwise on common domains; `ℂ` acts by constants. For a nonconstant
  holomorphic `f : X → ℙ¹`, `f = ∞` on no open set (identity theorem in the chart at `∞`), `f` is a
  meromorphic function locally `1/(1/f)`; a polynomial relation would put `f` in a finite set on a
  dense set, hence everywhere, so `f` would be constant; `ℂ(t) → ℳ(X)` is `RatFunc.liftAlgHom` of `aeval f`.
- Warnings (recorded context): the recorded duplicate instance binders of `functionField` and
  `sphereCoordinateRepresentative` (overlapping-instance lint) and an unused section instance on
  `classOf_eq_iff`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Meromorphic.AlgebraicDimension` — `Build completed successfully (8732 jobs).`
- Axioms: all 33 within `[propext, Classical.choice, Quot.sound]`.

### C5-N17 — Pure periods and the obstruction to discarding C

- Destination: new `Lib/Geometry/Complex/Cusp/MarkedRigidity.lean`; namespace `ComplexGeometry.CuspFilling`;
  recorded imports plus Mathlib `Topology.Homotopy.Lifting`, `Analysis.Complex.Liouville`,
  `Analysis.Complex.CoveringMap`, `Analysis.Convex.Contractible` (covering lifts, Liouville, contractibility).
- Outputs: `latticeAtlas`, `torus_affine_lift`, `torus_affine_descend`, `pure_period_lattice`,
  `logQuotientHeight`, `logQuotientHeight_mk`, `family_integral_period_equation`,
  `marked_period_rigidity`, `same_limit_counterexample`, verbatim.
- Proof: tori carry the covering-quotient structure of the translation action
  (`AddSubgroup.isAddQuotientCoveringMap_of_comm`). A holomorphic map of tori lifts through the covering
  (`IsCoveringMap.existsUnique_continuousMap_lifts`; holomorphic as a continuous lift through a local
  biholomorphism); its lattice differences are constant lattice vectors, so it is a real-linear map
  plus a bounded periodic map (`ZSpan` fundamental domain), hence of linear growth on every complex
  line, hence complex-affine on lines (Cauchy estimate and Liouville), hence affine. For a biholomorphism
  of logarithmic quotients over the disc the lift to the strips is built in two covering stages
  (`cuspToricMk`, then `exp (2πi·)` coordinatewise); its fibre maps are the affine maps above, their
  linear parts `L(ζ)` are holomorphic in `ζ`, and the integral coordinates `S(ζ)` of `L(ζ) [1, Q(ζ)]` in
  `[1, Q'(ζ)]` are continuous (`realPeriodEquiv` formula, `continuousAt_matrix_inv`) and integral, hence
  constant; the inverse family gives `L'L = 1` and `S'S = 1`. For `[1, ζ]` and `[1, ζ + diag(q, 0)]`
  (radius `1/100`) the block equation at `ζ, ζ+1, ζ+2` forces `S₂₁ = 0`, `S₁₁ = S₂₂` and a zero row
  of `S₂₂`, so `det S = 0`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.MarkedRigidity` — `Build completed successfully (8748 jobs).`
- Axioms: all 9 within `[propext, Classical.choice, Quot.sound]`.

### C5-N18 — The two native obstructions

- Destinations: new module `Lib/Geometry/Complex/Cusp/RadialObstruction.lean` (FREE helper; `module`,
  `public import Mathlib`, `public noncomputable section`) and new
  `Center/Native/Complex/CuspObstruction.lean` (legacy). The recorded import
  `Center.Native.Complex.CuspAttachment` (C5-N16, returned) does not exist; the declarations use none
  of its names, and the file imports what it would have provided (`Center.Native.Complex.CuspBase`,
  `Center.Native.Complex.RelativeAttachment`) besides `NaturalCusp`, `MarkedRigidity`, `RadialObstruction`.
- Outputs: `radial_exponential_not_holomorphic`, `naturalPuncturedCap`, `natural_cap_base_obstruction`,
  `native_correction_nonzero`, `native_marked_period_obstruction`, verbatim.
- Proof: the quotient `e^{-a/|t|}/|t|` would be a real-valued holomorphic function; its derivative at a
  radius `ρ ≠ a` vanishes in the imaginary direction (evenness) but not in the real direction. Over the
  section `h ↦ [chart (h, 1, 1)]` of the cap height, the cusp coordinate of the base
  (`compactBase_compatibility`) of `capProjection` is exactly `e^{-2π/|h|} h/|h|` (`capProjection_of_ne`,
  `angle_exp_logHeight`, `cuspCoord_horoPoint`), so a lift over the base would make it holomorphic. If
  the correction vanished near `0`, the entry `μ` of C3 would vanish deep in the cusp, hence on `ℍ`
  (identity theorem), contradicting `μ(a₂ z) = 1 + μ(z)/τ(z)` (`firstAffineFunction_spec`); a frame change
  keeping the marking forces `L = 1` and the correction to vanish (`marked_period_rigidity`).
- Public helper made public for this boundary: `Center.Native.Complex.CuspFilling.nativeChart_holomorphic`
  (in `NaturalCusp.lean`, formerly the private `chart_holomorphic`; probed in the Center audit).
- The recorded hypothesis `ha` of `radial_exponential_not_holomorphic` and `hc` of
  `native_correction_nonzero` are not needed (unused-variable warnings; signatures kept as recorded).
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.RadialObstruction Center.Native.Complex.CuspObstruction` —
  `Build completed successfully (9113 jobs).`
- Axioms: all 5 outputs and the helper within `[propext, Classical.choice, Quot.sound]`.

## Returns and supplier waits

### RETURN C5-N16 (Stage 1–3): the field `NativeAttachment.exponential` is false as stated

Node `N16` (`Center/Native/Complex/CuspAttachment.lean`), field
`Center.Native.Complex.CuspFilling.NativeAttachment.exponential`. Its hypothesis `hx` only asks that
the *orbit* `openCenterMk (z,x)` lie in `nativeEndOpen radius`; the representative `(z,x)` is arbitrary
in its deck orbit. The open center is `(ℍ × ℝ⁴)/DeckGroup` with `DeckGroup = ⟨Λ, ã₁, ã₂⟩` covering all
of `Γ`, so with `(z',x')` in the deep horoball and `(z,x) := ã₁ • (z',x')` both representatives satisfy
`hx`, while `z = a₁ z'` lies in the horoball at `a₁ (1+√2) ≠ 1+√2` (`a₁` is elliptic). Precise invariance
of the horoball `B_{1/2}` (`Center.Native.horoballPreciselyInvariant`) gives `Im (cuspCoord z) ≤ 1/2`,
hence `Im (cuspParameter z) ≤ 1` and `‖cuspExponential z‖ ≥ exp (-2π)`.

- The anonymous membership proof required inside the field's type (`by sorry` in the record:
  `‖cuspExponential z‖ < (nativeCuspPeriodData c hc).radius`) is therefore not provable for all
  representatives (the norm tends to `1` on small horoballs), so the structure cannot be declared.
- Even granting membership, the equation is false: `punctured_over_disc` forces the height of the
  left side to be `(filling.height (map _)).val`, of norm `< filling.radius = exp (-2π/radius) < exp (-2π)`
  (`radius < 1`), while the right side has height `cuspExponential z`, of norm `≥ exp (-2π)`.

Obstacle: the formula holds only for representatives in the cusp horoball. A statement that would be
provable restricts `z`, e.g. replaces `hx` by `hz : 1/radius < (cuspParameter z).im` (from which the
membership in `nativeEndOpen radius` and in the toric open set follow). This changes the mathematical
statement, so it is returned to Stage 1–3 (then Stage 2).

Blocked with it (all depend on `N16`): `N22` (its structure `NativeFilledComparison` has the field
`attachment : NativeAttachment c hc`), `N24`, `N28`, `N31`, `N32`, `N38`, `N39` and the native
application after `N32`/`N33`. Work continues with the other boundaries.

## Not implemented in this seat

- `C5-N20` (`Lib/Geometry/Complex/Cusp/RelativeDeformation.lean`, `relative_filled_deformation`) and
  `C5-N21` (`Lib/Geometry/Complex/Cusp/RadialLift.lean`, `normal_crossing_radial_lift`,
  `normal_crossing_radial_lift_prescribed`): FREE, independent of the return, not started (no partial
  code committed). Their only consumer `N22` is blocked by the `N16` return. Notes for the next seat:
  - `N20` takes an arbitrary `FillingData`, whose `joint_charts` are not tied to `atlas a` or to the tube;
    the deformation therefore has to be built on a joint quotient constructed from the tube × interval
    (the construction of `filling_exists` in `Filling.lean`, now private, is the natural source), then run
    through `NormalCrossingDeformation.relative_field` / `endpoint_transport` (`Lib/Geometry/Manifold/Flow`),
    with the real-period field `∂ₐ` of `realPeriodPoint` on the annulus as `W`; the fibre structures agree
    with `A.atlas a` because the filled projection is a local biholomorphism for both, and `CrossingAt`
    is the vanishing order of the height, preserved by height-preserving diffeomorphisms.
  - `N21` needs a radial lift `dh(V) = h/|h|` of the height off the central fibre, assembled by a partition
    of unity from normal-crossing local fields `Σ wᵢ zᵢ ∂ᵢ /(|h| Σ wᵢ)` whose weights move only the
    coordinates with `|zᵢ| ≲ |h|^{1/k}`; the flow for time `F(|h|) - |h|` (compact continuation, N19) gives `J`,
    and `∫ s^{1/k-1} ds ≲ k r^{1/k}` gives the displacement bound in a metric adapted to finitely many
    normal-crossing charts near the central fibre (properness).
- Blocked by the `N16` return: `N22`, `N24`, `N28`, `N31`, `N32`, `N38`, `N39` and the native application
  after `N32`/`N33`.

## Final check

At the head after the C5-N18 commit (`f500a73f`; receipt-only commits follow):

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` —
  `Build completed successfully (10135 jobs).` No `sorry` warning.
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge` — `Build completed successfully (9730 jobs).`
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Isolation: no new or changed `Lib` file imports `Shared`, `Hopf`, `Center` or `W4W1`; the import closure of
  every new or changed module contains 0 `Shared.Proof` and 0 `Hopf` modules.
- `git diff --check 729e943e HEAD` — clean. No `axiom`, `sorry`, `opaque`, `native_decide` in the diff.

Closure lines (`scripts/closure_count.lean`, prefixes `Hopf` / `Shared.Proof.LCP`):

- `Center.Native.mathoverflow_1973_of_native`: 103200 constants, 0 / 0 (unchanged).
- N31 and N39 outputs: not available (blocked by the `N16` return).
- `Center.Native.Complex.CuspFilling.natural_cap_base_obstruction`: 80763, 0 / 0.
- `Center.Native.Complex.CuspFilling.native_marked_period_obstruction`: 77679, 0 / 0.
- `Center.Native.Complex.CuspFilling.compactBase_compatibility`: 71026, 0 / 0.

## For the ledger

- Unrecorded public helpers consumed in another file (made public, probed in the audits):
  in `PeriodicFan.lean` `torusCharacter`, `torusCharacter_apply`, `denseTorusPoint_of_characters`; in
  `Filling.lean` `IsMaximalCone`, `mem_smoothChartOpen_of_maximal`, `maximalChartPoint`,
  `coordinates_maximalChartPoint`, `maximalChartPoint_coordinates`,
  `maximal_basis_last`, `toricHeight_maximalChartPoint`, `exists_maximalChartPoint`,
  `maximalTorusCoordinates`, `maximalChartPoint_characters`, `torusCharacters_unique` (all
  `ComplexGeometry.CuspFilling`); in `NaturalCusp.lean` `Center.Native.Complex.CuspFilling.nativeChart_holomorphic`.
  (Updated list after the 2026-10-28 fixes: see that section's "For the ledger".)
- Imports added to recorded import lists because the recorded signatures need them: `complexCharts` lives in
  `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient` (N15, N33); N25 needs Mathlib topology on `ℝ`,
  `AddCircle` and `Icc`; N10, N17, N19 add the Mathlib/Lib files of the results they reuse (periodic cusp
  functions, covering lifts and Liouville, the landed smooth local flow); N18 replaces the import of the
  returned `CuspAttachment` by the two modules it would have provided.
- Recorded hypotheses not needed by the proofs (signatures kept): N10 `hA`, `hdisc`, `hP`, `hcov`; N15
  `hezero`, `hehol`, `heinv`; N18 `ha`, `hc`; N25 `ha`, `hθ`, `CompactSpace A`; N26 `hr`, `hr'`, `hzero`,
  `hzero'`. Recorded duplicate instance binders (N33 `functionField`, `sphereCoordinateRepresentative`)
  trigger the overlapping-instance lint.
- `N16`: see the return above; the formula of `NativeAttachment.exponential` should be stated for
  representatives in the cusp horoball.

## For the owner

The holomorphic cusp-filling lane is complete except for the attachment node `N16`, whose `exponential`
field is false for representatives of a point of the cusp end that lie outside the cusp horoball (the open
center is the quotient by all of `Γ̃`); everything downstream of the attachment waits on its restatement.
The two large FREE flow constructions `N20` (relative deformation of the filled caps) and `N21` (radial
lift near a normal-crossing fibre) remain to be done; both are independent of the return.

Model: Claude Opus 5.5; effort: high.

## Integration and review fixes 2026-10-28

Fix seat: Claude Opus 5.5, effort high (fresh agent; brief `fix-stage6-complex-C5.md`). Start: merge head
`3e233aeb` (center/native `bfe3ccb8` merged into this branch; `git merge-base --is-ancestor bfe3ccb8 HEAD` holds).

### Integration of the landed C3/K6 amendment forms

The merged head built unchanged: `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`
— `Build completed successfully (10146 jobs).` Reason: no C5 source calls any declaration whose form changed
(recert §4 table, column "new"). Checked by grep over every `.lean` file this branch adds or changes:

- C3 N11 `sphere_torsor_translate`, N19 `differentialRatio*` / `sphereMap_meromorphic_coordinate` /
  `squareRoot_character_from_order`, N21 ratio constructor, N22 `firstAffineFunction_root_sign_independent`,
  N27 `finite_quotient_characters`, N33 `nativeAffineGauge_peripheral`, N41
  `nativeRadialBaseChange_not_holomorphic` and the retired `real_valued_holomorphic_constant` (now
  `Unused/Geometry/Complex/Surface/RealValued.lean`), K6 N35/N38/N43/N44/N46: 0 call sites in C5 code (the
  only hits are the merged audit probes of the suppliers themselves). C5-N18 (`CuspObstruction.lean:202–255`)
  uses `firstAffineFunction` / `firstAffineFunction_spec` (unchanged) and Mathlib's
  `convex_halfSpace_im_gt`, not the N41 helper.
- C3 N28 `nativeOpenFibre_complex` (`Center/Native/Complex/PeriodOpenCenter.lean:99`) now concludes the final
  `Bihol … (nativeOpenFibreHomeomorph z) ∧ Hol (fibreTorusAtlas …).charts b.charts (Quotient.mk _)`. C5-N14 adopts
  it (no own declaration); no C5 declaration consumes it, so no `.1` projection is needed. The adoption claim
  "N14 12/12 quoted declarations matched" above refers to the ledger quotation at `e2d5b666…`; at the merged
  head this one declaration carries the strengthened conclusion of the recert's new column.

Source changes: none (0 call-site edits). Commit: receipt only.

### Review fixes (review `stage6-complex-C5-FABLE-REVIEW.md` §5, F1–F8): all done, none skipped

- F1 `37cc2f09`: deleted `private theorem tubeChart_apply` (`Filling.lean`, dead, branch-only).
- F2 `37cc2f09`: `maximalChartPoint_apply` is `private` (used only in `Filling.lean`); its `Lib/AxiomAudit.lean`
  probe removed; the receipt's helper lists corrected (C5-N08 section and "For the ledger" above).
- F3 `37cc2f09`: deleted `Filling.lean`'s `private zpow_sum_ne`; `PeriodicFan.lean`'s `zpow_sum_of_ne`
  (same statement and proof) is public and used by `Filling.lean` (Mathlib has no `zpow` finite-sum
  identity for groups with zero; the `Units.mk0` route would be longer than the lemma).
- F4 `37cc2f09`: deleted `Uniformization.lean`'s `private continuous_tubeHeightC`; `Filling.lean`'s
  `continuous_tubeHeight` (into the disc) is public and `torusPart` uses `continuous_subtype_val.comp
  (continuous_tubeHeight P ρ)`.
- F5 `f8f3960e`: `tubeChart`, `tubeChart_source`, `tubeChart_holomorphic` (private) moved into a section
  `TubeCharts` before `Crossings`; `slice_normal_crossings` uses them instead of its inlined restriction of
  the toric chart and the two inlined holomorphy proofs (−27 lines net in that proof).
- F6 `f8f3960e`: the general-model `contMDiffAt_of_localDiffeo_comp` (arbitrary `ModelWithCorners`) moved
  from `Filling.lean` (private) to `Lib/Geometry/Complex/Atlas.lean` (public, `ComplexManifold`, section
  `LocalDiffeoComp`); `ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp` keeps its statement and is
  now proved by it; `Filling.lean`'s real-smooth consumer calls `ComplexManifold.contMDiffAt_of_localDiffeo_comp`.
- F7 `17dd96e0`: deleted `MarkedRigidity.lean`'s `private logStrip_convex`; `logStrip_contractible` uses
  Mathlib's `convex_halfSpace_im_gt Y` (import already present transitively).
- F8 `17dd96e0`: `RadialObstruction.lean`'s `public import Mathlib` replaced by
  `public import Mathlib.Analysis.SpecialFunctions.ExpDeriv` and `public import Mathlib.Analysis.Calculus.Deriv.Inv`
  (each necessary: removing either gives errors; `Complex.RealDeriv`, `FieldSimp`, `LinearCombination`
  arrive transitively). Its importer `CuspObstruction.lean` builds unchanged.

No public statement changed; no recorded output touched; N16, N20, N21, `RadialLift.lean`,
`RelativeDeformation.lean` untouched.

### PROGRESS wording

"C5-N23: … (13 adopted from C3)" meant 13 adopted signature blocks; they carry 22 adopted outputs (incl.
structure fields). `PROGRESS.md` now says "13 adopted signature blocks = 22 outputs".

### Final check 2026-10-28 (head after `17dd96e0`; the commit recording this is receipt-only)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` —
  `Build completed successfully (10146 jobs).` Every `#print axioms` line within
  `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`).
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge` — `Build completed successfully (9736 jobs).`
  (only the sanctioned `Challenge.lean:42` `sorry` warning).
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (Lib ↛ Shared/Hopf/Center/W4W1, Shared ↛ Hopf/Center, Center ↛ Hopf): empty. No
  `sorry`/`axiom`/`opaque`/`native_decide` added. `git diff --check bfe3ccb8 HEAD`: clean.
- Closure lines (`scripts/closure_count.lean`, each 0 `Hopf` / 0 `Shared.Proof.LCP`):
  - `Center.Native.mathoverflow_1973_of_native` (W4W1.NativeCircuit): 103200 (unchanged).
  - `Center.Native.Complex.CuspFilling.natural_cap_base_obstruction`: 80663 (was 80763). Decomposition:
    −112 from the merged C3 amendment proofs, +12 from F6 (the complex criterion now goes through Mathlib's
    `IsLocalDiffeomorphAt.localInverse` API). The +12 is measured: the closure with the old proof of
    `contMDiffAt_of_isLocalDiffeomorphAt_comp` substituted (scratch re-elaboration) is 80651.
  - `Center.Native.Complex.CuspFilling.native_marked_period_obstruction`: 77675 (was 77679): −4, all from the
    merge (its closure contains no declaration this fix seat changed; the only `MarkedRigidity` constant in it
    is not `logStrip_*`).
  - `Center.Native.Complex.CuspFilling.compactBase_compatibility`: 71026 (unchanged).

### For the ledger (2026-10-28)

Unrecorded public helpers, with consumers (all probed in `Lib/AxiomAudit.lean` resp. `Center/Proof/AxiomAudit.lean`):

| Helper (`ComplexGeometry.CuspFilling` unless noted) | File | Consumers |
|---|---|---|
| `torusCharacter`, `torusCharacter_apply`, `denseTorusPoint_of_characters` | `PeriodicFan.lean` | `Filling.lean`, `Uniformization.lean` |
| `zpow_sum_of_ne` (new public, F3) | `PeriodicFan.lean` | `Filling.lean` |
| `IsMaximalCone`, `mem_smoothChartOpen_of_maximal`, `maximalChartPoint`, `coordinates_maximalChartPoint`, `maximalChartPoint_coordinates`, `maximal_basis_last`, `toricHeight_maximalChartPoint`, `exists_maximalChartPoint`, `maximalTorusCoordinates`, `maximalChartPoint_characters`, `torusCharacters_unique` | `Filling.lean` | `Uniformization.lean` (C5-N08) |
| `continuous_tubeHeight` (new public, F4) | `Filling.lean` | `Uniformization.lean` |
| `Center.Native.Complex.CuspFilling.nativeChart_holomorphic` | `NaturalCusp.lean` | `CuspObstruction.lean` (C5-N18) |

That is the review's 16 minus `maximalChartPoint_apply` (now private) plus `zpow_sum_of_ne` and
`continuous_tubeHeight`: 17. Promoted Lib lemma (F6): `ComplexManifold.contMDiffAt_of_localDiffeo_comp`
in `Lib/Geometry/Complex/Atlas.lean` (general models with corners); consumers: `Atlas.lean`
(`contMDiffAt_of_isLocalDiffeomorphAt_comp`, statement unchanged) and `Filling.lean` (real-smooth joint
quotient charts).

### For the owner (2026-10-28; review §6 ranks, no decision taken)

1. Drop N21 and N31's fixed-projection clause: compare the two completions at common height after a collar
   reparametrisation; ≈ −2500 lines; only if no C6/K-lane consumer uses N31's second conjunct.
2. N20 as a thin wrapper of K5's `endpoint_transport` (≈500–900 lines instead of a new construction).
3. N16 in end coordinates (`1/radius < Im (cuspParameter z)`), the textbook's own quantifier.
4. Retire N19 (pure restatement of the landed flow theorems).
5. Record the stronger forms of N10/N15/N25/N26 (unused hypotheses) to shorten N16/N22/N28.
