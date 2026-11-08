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
## Resumed 2026-10-28 (second seat: N20/N21)
Model: codex (xhigh). Author: Fabian Franz.
Worktree: `/home/goblin/hopf-stage6-complex-C5-2`; branch: `seat/stage6-complex-C5-2`.
Scratch: `/home/goblin/seats/stage6-complex-C5-2/scratch/` (the standing seat rule overrides
both earlier scratch paths). No merge or rebase.
Verified before proof construction:
- Starting HEAD: `47912cd646836e54a604dcb7a704991d2f7ca8d6`.
- The ancestor `729e943e2b6df91c4a8a717a8259185ee04adf42` and the first seat's receipt/progress
  account for 30 completed/adopted C5 records. N20/N21 remain absent.
- Contract copy SHA-256:
  `e2d5b6667cdbdf61d8b8316a2291efccb79538160c89c4370951879becb9aede`.
- Current ledger SHA-256 at verification:
  `afef126d4621dbc8f712014019a8a711d3fc85c2b924246801be9bf60954a3f0`.
- N20: byte-identical in the two files, 9715 bytes, record SHA-256
  `dcf92cae97467b9f1dc0d56090bf7a178327f06c7a36af81fcdac3f6d6376554`.
- N21: byte-identical in the two files, 10829 bytes, record SHA-256
  `dfa757505b12b53beb23fb55436084f5022f321dadeb695483e66d0fc45fd54a`.
- Initial status: only untracked `SEAT.md`; it will not be committed.
- All Lean invocations use `/home/goblin/seats/stage6-complex-C5-2/lake.sh` with
  `GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`.
### Actual supplier signatures (second seat)
Before proof construction, `SupplierCheck.lean` imported the supplier modules and checked
271 names: every earlier-interface, source-order, and existing-HEAD dependency named by N20/N21,
K5's normal-crossing family/relative-field/endpoint-transport API, the local-flow/continuation
API, and seven C3 native annular comparison outputs. Exit 0, no missing supplier.
The C3 native declarations are certified for comparison only; FREE proofs do not import them.
Command: `lake.sh env lean /home/goblin/seats/stage6-complex-C5-2/scratch/SupplierCheck.lean`.
The following is the verbatim output (`pp.universes true`, `pp.proofs false`).
```text
ComplexGeometry.Atlas.{u_1,
  u_2} : (E : Type u_2) →
  [inst : NormedAddCommGroup.{u_2} E] →
    [NormedSpace.{0, u_2} ℂ E] → (X : Type u_1) → [TopologicalSpace.{u_1} X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, u_2} E X → ChartedSpace.{u_2, u_1} E X
ComplexGeometry.CuspFilling.Correction : ℕ → Type
@ComplexGeometry.CuspFilling.Correction.radius : {g : ℕ} → ComplexGeometry.CuspFilling.Correction g → ℝ
@ComplexGeometry.CuspFilling.Filled.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → Type u_1
@ComplexGeometry.CuspFilling.FillingData.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.FillingData.atlas.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    {P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι} →
      {C : ComplexGeometry.CuspFilling.Correction g} →
        {ρ : ℝ} →
          {hρ : LE.le.{0} ρ C.radius} →
            {ε : ℝ} →
              ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε →
                (a : ℝ) →
                  Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                    ComplexGeometry.Atlas.{u_1, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ)
                      (ComplexGeometry.CuspFilling.Filled.{u_1} P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ
                        hρ)
ComplexGeometry.CuspFilling.PeriodicFan.{u_1} : ℕ → Type u_1 → Type u_1
@ComplexGeometry.CuspFilling.PeriodicFan.block.{u_1} : {g : ℕ} →
  {ι : Type u_1} → ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι → Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ
@ComplexGeometry.CuspFilling.denseTorusPoint.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (ρ : ℝ) →
        ↥(ComplexGeometry.ToricOpen g ρ) →
          ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ
@ComplexGeometry.CuspFilling.filledHeight.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) → ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ → ↑(Metric.ball.{0} 0 ρ)
@ComplexGeometry.CuspFilling.filledMk.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ →
              ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ
@ComplexGeometry.CuspFilling.periodMatrix : {g : ℕ} →
  Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ →
    ComplexGeometry.CuspFilling.Correction g → ℝ → ℂ → Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ
@ComplexGeometry.CuspFilling.scaledCorrection : {g : ℕ} →
  ComplexGeometry.CuspFilling.Correction g → ℝ → ComplexGeometry.CuspFilling.Correction g
@ComplexGeometry.CuspFilling.scaledFilledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (a : ℝ) →
              TopologicalSpace.{u_1}
                (ComplexGeometry.CuspFilling.Filled.{u_1} P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ)
@ComplexGeometry.HolOn.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Set.{u_1} X → Prop
@ComplexGeometry.Smooth.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℝ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℝ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Prop
ComplexGeometry.ToricOpen : (r : ℕ) → ℝ → TopologicalSpace.Opens.{0} (Prod.{0, 0} (Fin r → ℂ) ℂ)
@ComplexGeometry.CuspFilling.perturbation : {g : ℕ} →
  ComplexGeometry.CuspFilling.Correction g → ℂ → Matrix.{0, 0, 0} (Fin g) (Fin g) ℝ
@ComplexGeometry.CuspFilling.margin : {g : ℕ} → Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ → ℝ
@ComplexGeometry.CuspFilling.uniform_radius : ∀ {g : ℕ},
  LT.lt.{0} 0 g →
    ∀ (B : Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ),
      IsUnit.{0} (Matrix.det.{0, 0} B) →
        ∀ (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
          LT.lt.{0} 0 ε →
            LT.lt.{0} 0 (ComplexGeometry.CuspFilling.margin B) ∧
              ∃ ρ,
                LT.lt.{0} 0 ρ ∧
                  LT.lt.{0} ρ C.radius ∧
                    (∀ (q : ℂ),
                        LT.lt.{0} 0 (norm.{0} q) →
                          LT.lt.{0} (norm.{0} q) ρ →
                            LE.le.{0}
                              (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 ε)
                                (norm.{0}
                                  (ComplexGeometry.realMatrixOperator (ComplexGeometry.CuspFilling.perturbation C q))))
                              (ComplexGeometry.CuspFilling.margin B)) ∧
                      ∀ (a : ℝ),
                        Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                          ∀ (q : ℂ),
                            LT.lt.{0} 0 (norm.{0} q) →
                              LT.lt.{0} (norm.{0} q) ρ →
                                (∀ (v : Fin g → ℝ),
                                    LE.le.{0} (HMul.hMul.{0, 0, 0} (ComplexGeometry.CuspFilling.margin B) (norm.{0} v))
                                      (norm.{0}
                                        (Matrix.mulVec.{0, 0, 0}
                                          (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                            (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q)))
                                          v))) ∧
                                  LE.le.{0}
                                      (norm.{0}
                                        (ComplexGeometry.realMatrixOperator
                                          (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                            (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q)))))
                                      (HAdd.hAdd.{0, 0, 0}
                                        (norm.{0}
                                          (ComplexGeometry.realMatrixOperator (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})))
                                        (ComplexGeometry.CuspFilling.margin B)) ∧
                                    ∀ (ζ : ℂ),
                                      Eq.{1}
                                          (Complex.exp
                                            (HMul.hMul.{0, 0, 0}
                                              (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I) ζ))
                                          q →
                                        Eq.{1}
                                          (Matrix.map.{0, 0, 0, 0} (ComplexGeometry.CuspFilling.periodMatrix B C a ζ)
                                            Complex.im)
                                          (HSMul.hSMul.{0, 0, 0}
                                            (HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} (Real.log (norm.{0} q)))
                                              (HMul.hMul.{0, 0, 0} 2 Real.pi))
                                            (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                              (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q))))
@ComplexGeometry.CuspFilling.realPeriodEquiv : {g : ℕ} →
  (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ) →
    IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) →
      ContinuousLinearEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Prod.{0, 0} (Fin g → ℝ) (Fin g → ℝ)) (Fin g → ℂ)
@ComplexGeometry.CuspFilling.realPeriodEquiv_formula : ∀ {g : ℕ} (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ)
  (hQ : IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im))) (n m : Fin g → ℝ) (v : Fin g → ℂ),
  Eq.{1} ((ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ) (Prod.mk.{0, 0} n m))
      (HAdd.hAdd.{0, 0, 0} (fun i => ↑(n i)) (Matrix.mulVec.{0, 0, 0} Q fun i => ↑(m i))) ∧
    Eq.{1} ((ContinuousLinearEquiv.symm.{0, 0, 0, 0} (ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ)) v)
      (Prod.mk.{0, 0}
        (HSub.hSub.{0, 0, 0} (fun i => (v i).re)
          (Matrix.mulVec.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.re)
            (Matrix.mulVec.{0, 0, 0} (Inv.inv.{0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) fun i => (v i).im)))
        (Matrix.mulVec.{0, 0, 0} (Inv.inv.{0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) fun i => (v i).im))
@ComplexGeometry.CuspFilling.periodLattice : {g : ℕ} →
  Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ → Submodule.{0, 0} ℤ (Fin g → ℂ)
@ComplexGeometry.CuspFilling.periodLattice_full : ∀ {g : ℕ} (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ)
  (hQ : IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im))),
  ∃ (hd : DiscreteTopology.{0} ↥(ComplexGeometry.CuspFilling.periodLattice Q)),
    IsZLattice.{0, 0} ℝ (ComplexGeometry.CuspFilling.periodLattice Q) ∧
      CompactSpace.{0} (HasQuotient.Quotient.{0, 0} (Fin g → ℂ) (ComplexGeometry.CuspFilling.periodLattice Q)) ∧
        ∀ (v : Fin g → ℂ),
          ∃ n m,
            (∀ (i : Fin g),
                Membership.mem.{0, 0} (Set.Icc.{0} 0 1) (n i) ∧ Membership.mem.{0, 0} (Set.Icc.{0} 0 1) (m i)) ∧
              Eq.{1}
                ((Submodule.mkQ.{0, 0} (ComplexGeometry.CuspFilling.periodLattice Q))
                  ((ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ) (Prod.mk.{0, 0} n m)))
                ((Submodule.mkQ.{0, 0} (ComplexGeometry.CuspFilling.periodLattice Q)) v)
@ComplexGeometry.CuspFilling.filledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ)
@ComplexGeometry.CuspFilling.filledHeight_mk.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius)
  (x : ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ),
  Eq.{1}
    (↑(ComplexGeometry.CuspFilling.filledHeight.{u_1} P C ρ hρ (ComplexGeometry.CuspFilling.filledMk.{u_1} P C ρ hρ x)))
    (ComplexGeometry.toricHeight.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ↑x)
@ComplexGeometry.CuspFilling.NormalCrossings.{u_1} : {d : ℕ} →
  {X : Type u_1} → [inst : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, 0} (Fin d → ℂ) X → (X → ℂ) → Prop
@ComplexGeometry.CuspFilling.jointAction.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          LE.le.{0} ρ C.radius →
            (ε : ℝ) →
              MulAction.{0, u_1} (Multiplicative.{0} (Fin g → ℤ))
                (Prod.{u_1, 0}
                  (ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ)
                  ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)))
@ComplexGeometry.CuspFilling.JointFilled.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.jointFilledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.JointFilled.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) →
              ComplexGeometry.CuspFilling.JointFilled.{u_1} P C ρ hρ ε →
                Prod.{0, 0} ↑(Metric.ball.{0} 0 ρ) ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε))
@ComplexGeometry.CuspFilling.jointHeightParameter_mk.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius) (ε : ℝ)
  (x :
    Prod.{u_1, 0} (ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ)
      ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε))),
  Eq.{1}
    (Prod.mk.{0, 0} (↑(ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} P C ρ hρ ε ⟦x⟧).1)
      (ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} P C ρ hρ ε ⟦x⟧).2)
    (Prod.mk.{0, 0} (ComplexGeometry.toricHeight.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ↑x.1)
      x.2)
@ComplexGeometry.CuspFilling.JointOpen.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.jointOpenTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.JointOpen.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.filling_exists.{u_1} : ∀ {g : ℕ} {ι : Type u_1} [Countable.{u_1 + 1} ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
  LT.lt.{0} 0 ε →
    ∃ ρ,
      ∃ (hρ : LE.le.{0} ρ C.radius),
        LT.lt.{0} 0 ρ ∧
          LT.lt.{0} ρ C.radius ∧ Nonempty.{u_1 + 1} (ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.smooth_local_flow.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M] [T2Space.{u_2} M]
  [SecondCountableTopology.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [inst_7 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (p : M),
      ∃ U,
        IsOpen.{u_2} U ∧
          Membership.mem.{u_2, u_2} U p ∧
            ∃ ε,
              LT.lt.{0} 0 ε ∧
                ∃ Φ,
                  ContMDiffOn.{0, u_1, u_1, u_2, u_1, u_1, u_2}
                      (ModelWithCorners.prod.{0, u_1, u_1, 0, 0} (modelWithCornersSelf.{0, u_1} ℝ E)
                        (modelWithCornersSelf.{0, 0} ℝ ℝ))
                      (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) Φ
                      (SProd.sprod.{u_2, 0, u_2} U (Set.Ioo.{0} (Neg.neg.{0} ε) ε)) ∧
                    (∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          Eq.{u_2 + 1} (Φ (Prod.mk.{u_2, 0} x 0)) x ∧
                            IsMIntegralCurveOn.{u_1, u_1, u_2} (fun t => Φ (Prod.mk.{u_2, 0} x t)) V
                              (Set.Ioo.{0} (Neg.neg.{0} ε) ε)) ∧
                      ∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          ∀ (t : ℝ),
                            Membership.mem.{0, 0} (Set.Ioo.{0} (Neg.neg.{0} ε) ε) t →
                              Membership.mem.{u_2, u_2} U (Φ (Prod.mk.{u_2, 0} x t)) →
                                Eq.{u_2 + 1} (Φ (Prod.mk.{u_2, 0} (Φ (Prod.mk.{u_2, 0} x t)) (Neg.neg.{0} t))) x
@ComplexGeometry.CuspFilling.compact_continuation.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M] [T2Space.{u_2} M]
  [SecondCountableTopology.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [inst_7 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (a b : ℝ),
      LT.lt.{0} a b →
        ∀ (γ : ℝ → M),
          IsMIntegralCurveOn.{u_1, u_1, u_2} γ V (Set.Ioo.{0} a b) →
            ∀ (K : Set.{u_2} M),
              IsCompact.{u_2} K →
                Set.MapsTo.{0, u_2} γ (Set.Ioo.{0} a b) K →
                  ∃ ε,
                    LT.lt.{0} 0 ε ∧
                      ∃ γ',
                        IsMIntegralCurveOn.{u_1, u_1, u_2} γ' V (Set.Ioo.{0} a (HAdd.hAdd.{0, 0, 0} b ε)) ∧
                          Set.EqOn.{0, u_2} γ γ' (Set.Ioo.{0} a b)
@ComplexGeometry.CuspFilling.atlas_real_smooth.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℂ E]
  [FiniteDimensional.{0, u_1} ℂ E] {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  (A : ComplexGeometry.Atlas.{u_2, u_1} E X),
  IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) X
@ComplexGeometry.Hol.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Prop
ComplexGeometry.complexCharts : ChartedSpace.{0, 0} ℂ ℂ
NormalCrossingDeformation.Family.{u_1} : (n : ℕ) →
  (M : Type u_1) →
    [inst : TopologicalSpace.{u_1} M] → [ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] → Type u_1
@NormalCrossingDeformation.TangentToBranches.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        NormalCrossingDeformation.Family.{u_1} n M →
          ((x : M) →
              TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x) →
            Prop
@NormalCrossingDeformation.relative_field.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [inst_2 :
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (r₀ r₁ : ℝ),
  LT.lt.{0} 0 r₀ →
    LT.lt.{0} r₀ r₁ →
      ∀ (Omega : Set.{0} ℂ),
        IsOpen.{0} Omega →
          0 ∉ Omega →
            (Set.ofPred.{0} fun q => LE.le.{0} r₀ (norm.{0} q) ∧ LE.le.{0} (norm.{0} q) r₁) ⊆ Omega →
              ∀
                (W :
                  (x : M) →
                    TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x),
                ContMDiffOn.{0, 0, 0, u_1, 0, 0, u_1}
                    (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                    (ModelWithCorners.tangent.{0, 0, 0}
                      (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                    (↑Top.top.{0}) (fun x => ⟨x, W x⟩)
                    (Set.preimage.{u_1, 0} (NormalCrossingDeformation.Family.height.{u_1} D) Omega) →
                  (∀ (x : M),
                      Membership.mem.{0, 0} Omega (NormalCrossingDeformation.Family.height.{u_1} D x) →
                        Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (W x)) 1) →
                    (∀ (x : M),
                        Membership.mem.{0, 0} Omega (NormalCrossingDeformation.Family.height.{u_1} D x) →
                          Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (W x)) 0) →
                      ∃ V,
                        (ContMDiff.{0, 0, 0, u_1, 0, 0, u_1}
                            (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                            (ModelWithCorners.tangent.{0, 0, 0}
                              (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                            ↑Top.top.{0} fun x => ⟨x, V x⟩) ∧
                          (∀ (x : M),
                              Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (V x)) 1) ∧
                            (∀ (x : M),
                                Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (V x)) 0) ∧
                              NormalCrossingDeformation.TangentToBranches.{u_1} D V ∧
                                ∃ U,
                                  IsOpen.{0} U ∧
                                    (Set.ofPred.{0} fun q => LE.le.{0} r₀ (norm.{0} q) ∧ LE.le.{0} (norm.{0} q) r₁) ⊆
                                        U ∧
                                      U ⊆ Omega ∧
                                        ∀ (x : M),
                                          Membership.mem.{0, 0} U (NormalCrossingDeformation.Family.height.{u_1} D x) →
                                            Eq.{1} (V x) (W x)
@NormalCrossingDeformation.Fibre.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        NormalCrossingDeformation.Family.{u_1} n M → ℝ → Type u_1
@NormalCrossingDeformation.fibreChart.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        (D : NormalCrossingDeformation.Family.{u_1} n M) →
          (a : ℝ) →
            NormalCrossingDeformation.Fibre.{u_1} D a →
              OpenPartialHomeomorph.{u_1, 0} (NormalCrossingDeformation.Fibre.{u_1} D a) (Fin n → ℂ)
@NormalCrossingDeformation.fibreChartedSpace.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        (D : NormalCrossingDeformation.Family.{u_1} n M) →
          (a : ℝ) → ChartedSpace.{0, u_1} (Fin n → ℂ) (NormalCrossingDeformation.Fibre.{u_1} D a)
@NormalCrossingDeformation.fibre_manifold.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ),
  IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (Fin n → ℂ)) (↑Top.top.{0})
    (NormalCrossingDeformation.Fibre.{u_1} D a)
@NormalCrossingDeformation.endpoint_transport.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [inst_2 :
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (J : Set.{0} ℝ),
  IsOpen.{0} J →
    Set.Icc.{0} 0 1 ⊆ J →
      Set.range.{0, u_1 + 1} (NormalCrossingDeformation.Family.parameter.{u_1} D) ⊆ J →
        ∀ (rho : ℝ),
          LT.lt.{0} 0 rho →
            (∀ (x : M), LT.lt.{0} (norm.{0} (NormalCrossingDeformation.Family.height.{u_1} D x)) rho) →
              (∀ (K : Set.{0} ℂ),
                  IsCompact.{0} K →
                    K ⊆ Metric.ball.{0} 0 rho →
                      IsCompact.{u_1}
                        (Set.ofPred.{u_1} fun x =>
                          Membership.mem.{0, 0} (Set.Icc.{0} 0 1)
                              (NormalCrossingDeformation.Family.parameter.{u_1} D x) ∧
                            Membership.mem.{0, 0} K (NormalCrossingDeformation.Family.height.{u_1} D x))) →
                ∀
                  (V :
                    (x : M) →
                      TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                        x),
                  (ContMDiff.{0, 0, 0, u_1, 0, 0, u_1}
                      (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                      (ModelWithCorners.tangent.{0, 0, 0}
                        (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                      ↑Top.top.{0} fun x => ⟨x, V x⟩) →
                    (∀ (x : M), Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (V x)) 1) →
                      (∀ (x : M), Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (V x)) 0) →
                        NormalCrossingDeformation.TangentToBranches.{u_1} D V →
                          ∀
                            (W :
                              (x : M) →
                                TangentSpace.{0, 0, 0, u_1}
                                  (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x)
                            (A : Set.{0} ℂ),
                            (∀ (x : M),
                                Membership.mem.{0, 0} A (NormalCrossingDeformation.Family.height.{u_1} D x) →
                                  Eq.{1} (V x) (W x)) →
                              ∃ F,
                                (∀ (x : NormalCrossingDeformation.Fibre.{u_1} D 0),
                                    Eq.{1} (NormalCrossingDeformation.Family.height.{u_1} D ↑(F x))
                                      (NormalCrossingDeformation.Family.height.{u_1} D ↑x)) ∧
                                  ∀ (x : NormalCrossingDeformation.Fibre.{u_1} D 0),
                                    ∃ g,
                                      Eq.{u_1 + 1} (g 0) ↑x ∧
                                        Eq.{u_1 + 1} (g 1) ↑(F x) ∧
                                          IsMIntegralCurveOn.{0, 0, u_1} g V (Set.Icc.{0} 0 1) ∧
                                            (∀ (t : ℝ),
                                                Membership.mem.{0, 0} (Set.Icc.{0} 0 1) t →
                                                  Eq.{1} (NormalCrossingDeformation.Family.parameter.{u_1} D (g t)) t ∧
                                                    Eq.{1} (NormalCrossingDeformation.Family.height.{u_1} D (g t))
                                                      (NormalCrossingDeformation.Family.height.{u_1} D ↑x)) ∧
                                              (Membership.mem.{0, 0} A
                                                    (NormalCrossingDeformation.Family.height.{u_1} D ↑x) →
                                                  IsMIntegralCurveOn.{0, 0, u_1} g W (Set.Icc.{0} 0 1)) ∧
                                                ∀ (y : M) (i : Fin n),
                                                  Membership.mem.{0, 0}
                                                      (NormalCrossingDeformation.Family.coordinates.{u_1} D y) i →
                                                    ∀ (a : ℝ),
                                                      Membership.mem.{0, 0} (Set.Icc.{0} 0 1) a →
                                                        ∀ (b : ℝ),
                                                          Membership.mem.{0, 0} (Set.Icc.{0} 0 1) b →
                                                            Set.MapsTo.{0, u_1} g (Set.uIcc.{0} a b)
                                                                (PartialEquiv.source.{u_1, 0}
                                                                  (PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                      u_1, 0}
                                                                    (NormalCrossingDeformation.Family.charts.{u_1} D
                                                                      y))) →
                                                              (Eq.{1}
                                                                  ((↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                              u_1, 0}
                                                                            (NormalCrossingDeformation.Family.charts.{u_1}
                                                                              D y))
                                                                        (g a)).1
                                                                    i)
                                                                  0 ↔
                                                                Eq.{1}
                                                                  ((↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                              u_1, 0}
                                                                            (NormalCrossingDeformation.Family.charts.{u_1}
                                                                              D y))
                                                                        (g b)).1
                                                                    i)
                                                                  0)
@FlowConstruction.exists_smooth_local_flow.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M]
  [inst_4 : ChartedSpace.{u_1, u_2} E M]
  [inst_5 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M] [T2Space.{u_2} M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (p : M),
      ∃ U,
        IsOpen.{u_2} U ∧
          Membership.mem.{u_2, u_2} U p ∧
            ∃ e,
              LT.lt.{0} 0 e ∧
                ∃ F,
                  ContMDiffOn.{0, u_1, u_1, u_2, u_1, u_1, u_2}
                      (ModelWithCorners.prod.{0, u_1, u_1, 0, 0} (modelWithCornersSelf.{0, u_1} ℝ E)
                        (modelWithCornersSelf.{0, 0} ℝ ℝ))
                      (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) F
                      (SProd.sprod.{u_2, 0, u_2} U (Set.Ioo.{0} (Neg.neg.{0} e) e)) ∧
                    (∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          Eq.{u_2 + 1} (F (Prod.mk.{u_2, 0} x 0)) x ∧
                            IsMIntegralCurveOn.{u_1, u_1, u_2} (fun t => F (Prod.mk.{u_2, 0} x t)) V
                              (Set.Ioo.{0} (Neg.neg.{0} e) e)) ∧
                      (∀ (x : M),
                          Membership.mem.{u_2, u_2} U x →
                            ∀ (g : ℝ → M),
                              Eq.{u_2 + 1} (g 0) x →
                                IsMIntegralCurveOn.{u_1, u_1, u_2} g V (Set.Ioo.{0} (Neg.neg.{0} e) e) →
                                  Set.EqOn.{0, u_2} g (fun t => F (Prod.mk.{u_2, 0} x t))
                                    (Set.Ioo.{0} (Neg.neg.{0} e) e)) ∧
                        ∀ (x : M),
                          Membership.mem.{u_2, u_2} U x →
                            ∀ (t : ℝ),
                              Membership.mem.{0, 0} (Set.Ioo.{0} (Neg.neg.{0} e) e) t →
                                Membership.mem.{u_2, u_2} U (F (Prod.mk.{u_2, 0} x t)) →
                                  Eq.{u_2 + 1} (F (Prod.mk.{u_2, 0} (F (Prod.mk.{u_2, 0} x t)) (Neg.neg.{0} t))) x
@FlowConstruction.compact_trajectory_continuation.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M]
  [inst_4 : ChartedSpace.{u_1, u_2} E M]
  [inst_5 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M] [T2Space.{u_2} M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (a b : ℝ),
      LT.lt.{0} a b →
        ∀ (g : ℝ → M),
          IsMIntegralCurveOn.{u_1, u_1, u_2} g V (Set.Ico.{0} a b) →
            ∀ (K : Set.{u_2} M),
              IsCompact.{u_2} K →
                Set.MapsTo.{0, u_2} g (Set.Ico.{0} a b) K →
                  ∃ e,
                    LT.lt.{0} 0 e ∧
                      ∃ g',
                        IsMIntegralCurveOn.{u_1, u_1, u_2} g' V (Set.Ico.{0} a (HAdd.hAdd.{0, 0, 0} b e)) ∧
                          Set.EqOn.{0, u_2} g' g (Set.Ico.{0} a b)
@Center.Native.Complex.nativeAnnular_coordinates : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (θ : ℝ) (r : ↑(Set.Ioo.{0} P.inner P.outer)),
  Eq.{1} (Center.Native.Complex.cuspParameter (Center.Native.horoPoint P.R ⋯ θ (Subtype.mk.{1} ↑r ⋯)))
      (Center.Native.Complex.nativeS P.R θ ↑r) ∧
    Eq.{1}
        (Complex.exp
          (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I)
            (Center.Native.Complex.nativeSigma θ ↑r)))
        (Center.Native.Complex.nativeVarpi θ ↑r) ∧
      Eq.{1} (Center.Native.Complex.nativeQ P.R θ ↑r)
        (HMul.hMul.{0, 0, 0}
          (↑(Real.exp (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (-4) Real.pi) P.R) ↑r)))
          (Complex.exp (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I) ↑θ)))
@Center.Native.Complex.nativeAnnularComparison : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    (hc : Center.Native.Complex.AdmissibleConstant c) →
      Homeomorph.{0, 0} (Center.Native.Complex.NativeCapAnnulus P) (Center.Native.Complex.CorrectedAnnulus P hc)
@Center.Native.Complex.nativeAnnularComparison_real_period : ∀ {c : ℂ}
  (P : Center.Native.Complex.NativeAnnularParameters c) (hc : Center.Native.Complex.AdmissibleConstant c) (θ : ℝ)
  (r : ↑(Set.Ioo.{0} P.inner P.outer)) (v : Center.Native.E 4),
  Eq.{1} ((Center.Native.Complex.nativeAnnularComparison P hc) (Center.Native.Complex.nativeRealPeriodPoint P θ r v))
      (Center.Native.Complex.correctedRealPeriodPoint P hc θ r v) ∧
    Eq.{1}
      ((Homeomorph.symm.{0, 0} (Center.Native.Complex.nativeAnnularComparison P hc))
        (Center.Native.Complex.correctedRealPeriodPoint P hc θ r v))
      (Center.Native.Complex.nativeRealPeriodPoint P θ r v)
@Center.Native.Complex.nativeAnnularComparison_smooth : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (hc : Center.Native.Complex.AdmissibleConstant c),
  ComplexGeometry.Smooth.{0, 0, 0, 0} (Center.Native.Complex.nativeCapAnnulusCharts P)
      (ComplexGeometry.Atlas.charts.{0, 0} (Center.Native.Complex.correctedAnnulusAtlas P hc))
      ⇑(Center.Native.Complex.nativeAnnularComparison P hc) ∧
    ComplexGeometry.Smooth.{0, 0, 0, 0}
      (ComplexGeometry.Atlas.charts.{0, 0} (Center.Native.Complex.correctedAnnulusAtlas P hc))
      (Center.Native.Complex.nativeCapAnnulusCharts P)
      ⇑(Homeomorph.symm.{0, 0} (Center.Native.Complex.nativeAnnularComparison P hc))
@Center.Native.Complex.nativeHolomorphicCuspIdentification : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    (hc : Center.Native.Complex.AdmissibleConstant c) →
      Homeomorph.{0, 0} (Center.Native.Complex.NativeCuspAnnulus P) (Center.Native.Complex.CorrectedAnnulus P hc)
@Center.Native.Complex.nativeHolomorphicCuspIdentification_formula : ∀ {c : ℂ}
  (P : Center.Native.Complex.NativeAnnularParameters c) (hc : Center.Native.Complex.AdmissibleConstant c) (θ : ℝ)
  (r : ↑(Set.Ioo.{0} P.inner P.outer)) (x : Center.Native.E 4),
  Eq.{1}
    (↑((Center.Native.Complex.nativeHolomorphicCuspIdentification P hc)
        ((Center.Native.Complex.nativeCuspAnnulusHomeomorph P)
          (Prod.mk.{0, 0} (Center.Native.Complex.nativeBoundaryMk θ x) r))))
    (ComplexGeometry.cuspToricMk (Center.Native.Complex.nativeCuspPeriodData c hc)
      (Subtype.mk.{1}
        (Prod.mk.{0, 0}
          (fun j =>
            Complex.exp
              (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I)
                (HSub.hSub.{0, 0, 0}
                  ((Center.Native.Complex.nativeLogPeriodMap c (Center.Native.Complex.nativeS P.R θ ↑r))
                    ((ComplexGeometry.RealForm.embed.{0, 0} Center.Native.Complex.realForm) x) j)
                  (Center.Native.Complex.nativeAffineGauge c (Center.Native.Complex.nativeS P.R θ ↑r) j))))
          (Center.Native.Complex.nativeQ P.R θ ↑r))
        ⋯))
@Center.Native.Complex.nativeHolomorphicCuspIdentification_biholomorphic : ∀ {c : ℂ}
  (P : Center.Native.Complex.NativeAnnularParameters c) (hc : Center.Native.Complex.AdmissibleConstant c),
  ComplexGeometry.Bihol.{0, 0, 0, 0}
    (ComplexGeometry.Atlas.charts.{0, 0} (Center.Native.Complex.nativeCuspAnnulusAtlas P hc))
    (ComplexGeometry.Atlas.charts.{0, 0} (Center.Native.Complex.correctedAnnulusAtlas P hc))
    (Center.Native.Complex.nativeHolomorphicCuspIdentification P hc)
And : Prop → Prop → Prop
false : Bool
ChartedSpace.{u_1,
  u_2} : (H : Type u_1) → [TopologicalSpace.{u_1} H] → (M : Type u_2) → [TopologicalSpace.{u_2} M] → Type (max u_1 u_2)
CommCStarAlgebra.toNonUnitalCommCStarAlgebra.{u_1} : (A : Type u_1) →
  [CommCStarAlgebra.{u_1} A] → NonUnitalCommCStarAlgebra.{u_1} A
@CommCStarAlgebra.toNormedCommRing.{u_1} : {A : Type u_1} → [self : CommCStarAlgebra.{u_1} A] → NormedCommRing.{u_1} A
@CommRing.toCommMonoid.{u_1} : {α : Type u_1} → [self : CommRing.{u_1} α] → CommMonoid.{u_1} α
ℂ : Type
Complex.I : ℂ
Complex.commRing : CommRing.{0} ℂ
Complex.exp : ℂ → ℂ
Complex.instAdd : Add.{0} ℂ
Complex.instMul : Mul.{0} ℂ
Complex.instNatCast : NatCast.{0} ℂ
Complex.instNonUnitalCommRing : NonUnitalCommRing.{0} ℂ
Complex.instNorm : Norm.{0} ℂ
Complex.instNormedAddCommGroup : NormedAddCommGroup.{0} ℂ
Complex.instZero : Zero.{0} ℂ
Complex.ofReal : ℝ → ℂ
Countable.{u_1} : Sort u_1 → Prop
@DFunLike.coe.{u_1, u_2,
    u_3} : {F : Sort u_1} →
  {α : outParam.{u_2 + 1} (Sort u_2)} →
    {β : outParam.{max u_2 (u_3 + 1)} (α → Sort u_3)} → [self : DFunLike.{u_1, u_2, u_3} F α β] → F → (a : α) → β a
@Eq.{u_1} : {α : Sort u_1} → α → α → Prop
@EquivLike.toFunLike.{u_1, u_2,
    u_3} : {E : Sort u_1} →
  {α : Sort u_2} → {β : Sort u_3} → [EquivLike.{u_1, u_2, u_3} E α β] → FunLike.{u_1, u_2, u_3} E α β
@Exists.{u_1} : {α : Sort u_1} → (α → Prop) → Prop
Fin : ℕ → Type
Fin.fintype : (n : ℕ) → Fintype.{0} (Fin n)
@Fin.val : {n : ℕ} → Fin n → ℕ
@Finset.filter.{u_1} : {α : Type u_1} → (p : α → Prop) → [DecidablePred.{u_1 + 1} p] → Finset.{u_1} α → Finset.{u_1} α
@Finset.prod.{u_1, u_2} : {ι : Type u_1} → {M : Type u_2} → [CommMonoid.{u_2} M] → Finset.{u_1} ι → (ι → M) → M
@Finset.univ.{u_1} : {α : Type u_1} → [Fintype.{u_1} α] → Finset.{u_1} α
@HAdd.hAdd.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HAdd.{u_1, u_2, u_3} α β γ] → α → β → γ
@HMul.hMul.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HMul.{u_1, u_2, u_3} α β γ] → α → β → γ
Homeomorph.{u_1,
  u_2} : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace.{u_1} X] → [TopologicalSpace.{u_2} Y] → Type (max u_1 u_2)
@Homeomorph.instEquivLike.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] →
        EquivLike.{max (u_2 + 1) (u_1 + 1), u_1 + 1, u_2 + 1} (Homeomorph.{u_1, u_2} X Y) X Y
@Homeomorph.symm.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → Homeomorph.{u_1, u_2} X Y → Homeomorph.{u_2, u_1} Y X
Iff : Prop → Prop → Prop
@InnerProductSpace.toNormedSpace.{u_1,
    u_2} : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {inst : RCLike.{u_1} 𝕜} →
      {inst_1 : SeminormedAddCommGroup.{u_2} E} → [self : InnerProductSpace.{u_1, u_2} 𝕜 E] → NormedSpace.{u_1, u_2} 𝕜 E
@LE.le.{u_1} : {α : Type u_1} → [self : LE.{u_1} α] → α → α → Prop
@LT.lt.{u_1} : {α : Type u_1} → [self : LT.{u_1} α] → α → α → Prop
Lean.Name : Type
Lean.Name.anonymous : Lean.Name
Lean.Name.num : Lean.Name → ℕ → Lean.Name
Lean.Name.str : Lean.Name → String → Lean.Name
@Matrix.mulVec.{u_1, u_2,
    u_3} : {m : Type u_2} →
  {n : Type u_3} →
    {α : Type u_1} →
      [NonUnitalNonAssocSemiring.{u_1} α] → [Fintype.{u_3} n] → Matrix.{u_2, u_3, u_1} m n α → (n → α) → m → α
@Membership.mem.{u_1,
    u_2} : {α : outParam.{u_1 + 2} (Type u_1)} → {γ : Type u_2} → [self : Membership.{u_1, u_2} α γ] → γ → α → Prop
@Metric.ball.{u_1} : {α : Type u_1} → [PseudoMetricSpace.{u_1} α] → α → ℝ → Set.{u_1} α
ℕ : Type
Nat.decLt : (n m : ℕ) → Decidable (LT.lt.{0} n m)
Nat.instAtLeastTwoHAddOfNat : ∀ (n : ℕ) [NeZero.{0} n], (HAdd.hAdd.{0, 0, 0} n 1).AtLeastTwo
@Nat.instNeZeroSucc : ∀ {n : ℕ}, NeZero.{0} (HAdd.hAdd.{0, 0, 0} n 1)
@Neg.neg.{u_1} : {α : Type u_1} → [self : Neg.{u_1} α] → α → α
@NonUnitalCStarAlgebra.toNormedSpace.{u_1} : {A : Type u_1} →
  [self : NonUnitalCStarAlgebra.{u_1} A] → NormedSpace.{0, u_1} ℂ A
@NonUnitalCommCStarAlgebra.toNonUnitalCStarAlgebra.{u_1} : {A : Type u_1} →
  [self : NonUnitalCommCStarAlgebra.{u_1} A] → NonUnitalCStarAlgebra.{u_1} A
@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_1} : {α : Type u_1} →
  [self : NonUnitalCommRing.{u_1} α] → NonUnitalNonAssocCommRing.{u_1} α
@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_1} : {α : Type u_1} →
  [self : NonUnitalNonAssocCommRing.{u_1} α] → NonUnitalNonAssocRing.{u_1} α
@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_1} : {α : Type u_1} →
  [self : NonUnitalNonAssocRing.{u_1} α] → NonUnitalNonAssocSemiring.{u_1} α
@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} : {α : Type u_1} →
  [self : NonUnitalSeminormedCommRing.{u_1} α] → NonUnitalSeminormedRing.{u_1} α
@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} : {α : Type u_1} →
  [NonUnitalSeminormedRing.{u_1} α] → SeminormedAddCommGroup.{u_1} α
@norm.{u_1} : {E : Type u_1} → [self : Norm.{u_1} E] → E → ℝ
@NormedCommRing.toSeminormedCommRing.{u_1} : {α : Type u_1} → [β : NormedCommRing.{u_1} α] → SeminormedCommRing.{u_1} α
@OfNat.ofNat.{u_1} : {α : Type u_1} → (x : ℕ) → [self : OfNat.{u_1} α x] → α
@One.toOfNat1.{u_1} : {α : Type u_1} → [One.{u_1} α] → OfNat.{u_1} α 1
OpenPartialHomeomorph.{u_1,
  u_2} : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace.{u_1} X] → [TopologicalSpace.{u_2} Y] → Type (max u_1 u_2)
@OpenPartialHomeomorph.symm.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → OpenPartialHomeomorph.{u_1, u_2} X Y → OpenPartialHomeomorph.{u_2, u_1} Y X
@OpenPartialHomeomorph.toFun'.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → OpenPartialHomeomorph.{u_1, u_2} X Y → X → Y
@OpenPartialHomeomorph.toPartialHomeomorph.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → OpenPartialHomeomorph.{u_1, u_2} X Y → PartialHomeomorph.{u_1, u_2} X Y
@PartialEquiv.source.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → PartialEquiv.{u_1, u_2} α β → Set.{u_1} α
@PartialEquiv.target.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → PartialEquiv.{u_1, u_2} α β → Set.{u_2} β
@PartialHomeomorph.toPartialEquiv.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → PartialHomeomorph.{u_1, u_2} X Y → PartialEquiv.{u_1, u_2} X Y
@Pi.normedAddCommGroup.{u_1,
    u_2} : {ι : Type u_1} →
  {G : ι → Type u_2} →
    [Fintype.{u_1} ι] → [(i : ι) → NormedAddCommGroup.{u_2} (G i)] → NormedAddCommGroup.{max u_1 u_2} ((i : ι) → G i)
@Pi.normedSpace.{u_1, u_2,
    u_3} : {𝕜 : Type u_1} →
  [inst : NormedField.{u_1} 𝕜] →
    {ι : Type u_2} →
      {E : ι → Type u_3} →
        [inst_1 : Fintype.{u_2} ι] →
          [inst_2 : (i : ι) → SeminormedAddCommGroup.{u_3} (E i)] →
            [(i : ι) → NormedSpace.{u_1, u_3} 𝕜 (E i)] → NormedSpace.{u_1, max u_2 u_3} 𝕜 ((i : ι) → E i)
@Pi.topologicalSpace.{u_1,
    u_2} : {ι : Type u_2} →
  {Y : ι → Type u_1} → [t₂ : (i : ι) → TopologicalSpace.{u_1} (Y i)] → TopologicalSpace.{max u_2 u_1} ((i : ι) → Y i)
Prod.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
@Prod.mk.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → α → β → Prod.{u_1, u_2} α β
@PseudoMetricSpace.toUniformSpace.{u_1} : {α : Type u_1} → [self : PseudoMetricSpace.{u_1} α] → UniformSpace.{u_1} α
ℝ : Type
Real.instAdd : Add.{0} ℝ
Real.instLE : LE.{0} ℝ
Real.instLT : LT.{0} ℝ
Real.instNeg : Neg.{0} ℝ
Real.instOne : One.{0} ℝ
Real.instPreorder : Preorder.{0} ℝ
Real.instRCLike : RCLike.{0} ℝ
Real.instZero : Zero.{0} ℝ
Real.normedField : NormedField.{0} ℝ
Real.pi : ℝ
@SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} : {α : Type u_1} →
  [β : SeminormedCommRing.{u_1} α] → NonUnitalSeminormedCommRing.{u_1} α
@SeminormedCommRing.toSeminormedRing.{u_1} : {α : Type u_1} →
  [self : SeminormedCommRing.{u_1} α] → SeminormedRing.{u_1} α
@SeminormedRing.toPseudoMetricSpace.{u_1} : {α : Type u_1} → [self : SeminormedRing.{u_1} α] → PseudoMetricSpace.{u_1} α
Set.{u_1} : Type u_1 → Type u_1
@Set.Icc.{u_1} : {α : Type u_1} → [Preorder.{u_1} α] → α → α → Set.{u_1} α
@Set.instMembership.{u_1} : {α : Type u_1} → Membership.{u_1, u_1} α (Set.{u_1} α)
@SetLike.instMembership.{u_1,
    u_2} : {A : Type u_1} → {B : Type u_2} → [i : SetLike.{u_1, u_2} A B] → Membership.{u_2, u_1} B A
@Subtype.mk.{u_1} : {α : Sort u_1} → {p : α → Prop} → (val : α) → p val → Subtype.{u_1} p
@Subtype.val.{u_1} : {α : Sort u_1} → {p : α → Prop} → Subtype.{u_1} p → α
TopologicalSpace.{u_1} : Type u_1 → Type u_1
TopologicalSpace.Opens.{u_1} : (α : Type u_1) → [TopologicalSpace.{u_1} α] → Type u_1
@TopologicalSpace.Opens.instSetLike.{u_1} : {α : Type u_1} →
  [inst : TopologicalSpace.{u_1} α] → SetLike.{u_1, u_1} (TopologicalSpace.Opens.{u_1} α) α
@UniformSpace.toTopologicalSpace.{u_1} : {α : Type u_1} → [self : UniformSpace.{u_1} α] → TopologicalSpace.{u_1} α
@Zero.toOfNat0.{u_1} : {α : Type u_1} → [Zero.{u_1} α] → OfNat.{u_1} α 0
chartedSpaceSelf.{u_1} : (H : Type u_1) → [inst : TopologicalSpace.{u_1} H] → ChartedSpace.{u_1, u_1} H H
@inferInstance.{u_1} : {α : Sort u_1} → [i : α] → α
instAddNat : Add.{0} ℕ
instCommCStarAlgebraComplex : CommCStarAlgebra.{0} ℂ
@instHAdd.{u_1} : {α : Type u_1} → [Add.{u_1} α] → HAdd.{u_1, u_1, u_1} α α α
@instHMul.{u_1} : {α : Type u_1} → [Mul.{u_1} α] → HMul.{u_1, u_1, u_1} α α α
instInnerProductSpaceRealComplex : InnerProductSpace.{0, 0} ℝ ℂ
instLENat : LE.{0} ℕ
instLTNat : LT.{0} ℕ
@instNonUnitalCStarAlgebraForall.{u_1,
    u_2} : {ι : Type u_1} →
  {A : ι → Type u_2} →
    [Fintype.{u_1} ι] →
      [(i : ι) → NonUnitalCStarAlgebra.{u_2} (A i)] → NonUnitalCStarAlgebra.{max u_1 u_2} ((i : ι) → A i)
@instOfNatAtLeastTwo.{u_1} : {R : Type u_1} → {n : ℕ} → [NatCast.{u_1} R] → [n.AtLeastTwo] → OfNat.{u_1} R n
instOfNatNat : (n : ℕ) → OfNat.{0} ℕ n
@instTopologicalSpaceProd.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [t₁ : TopologicalSpace.{u_1} X] →
      [t₂ : TopologicalSpace.{u_2} Y] → TopologicalSpace.{max u_2 u_1} (Prod.{u_1, u_2} X Y)
@AddCommGroup.toAddCommMonoid.{u_1} : {G : Type u_1} → [self : AddCommGroup.{u_1} G] → AddCommMonoid.{u_1} G
@Bundle.TotalSpace.{u_1, u_2, u_3} : {B : Type u_1} → Type u_2 → (B → Type u_3) → Type (max u_1 u_3)
@Bundle.TotalSpace.mk.{u_1, u_2,
    u_3} : {B : Type u_1} →
  {F : Type u_2} → {E : B → Type u_3} → (proj : B) → E proj → Bundle.TotalSpace.{u_1, u_2, u_3} F E
Complex.addCommGroup : AddCommGroup.{0} ℂ
Complex.instAddCommMonoid : AddCommMonoid.{0} ℂ
Complex.instCommSemiring : CommSemiring.{0} ℂ
Complex.instDecidableEq : DecidableEq.{1} ℂ
Complex.instDenselyNormedField : DenselyNormedField.{0} ℂ
Complex.instDivInvMonoid : DivInvMonoid.{0} ℂ
Complex.instField : Field.{0} ℂ
Complex.instNormedField : NormedField.{0} ℂ
Complex.instSemiring : Semiring.{0} ℂ
ContDiffOn.{u_1, u_2,
  u_3} : (𝕜 : Type u_1) →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [NormedSpace.{u_1, u_2} 𝕜 E] →
          {F : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} F] →
              [NormedSpace.{u_1, u_3} 𝕜 F] → WithTop.{0} ℕ∞ → (E → F) → Set.{u_2} E → Prop
@ContMDiffOn.{u_1, u_2, u_3, u_4, u_5, u_6,
    u_7} : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [ChartedSpace.{u_3, u_4} H M] →
                      {E' : Type u_5} →
                        [inst_6 : NormedAddCommGroup.{u_5} E'] →
                          [inst_7 : NormedSpace.{u_1, u_5} 𝕜 E'] →
                            {H' : Type u_6} →
                              [inst_8 : TopologicalSpace.{u_6} H'] →
                                ModelWithCorners.{u_1, u_5, u_6} 𝕜 E' H' →
                                  {M' : Type u_7} →
                                    [inst : TopologicalSpace.{u_7} M'] →
                                      [ChartedSpace.{u_6, u_7} H' M'] → WithTop.{0} ℕ∞ → (M → M') → Set.{u_4} M → Prop
@ContinuousLinearMap.{u_1, u_2, u_3,
    u_4} : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring.{u_1} R] →
      [inst_1 : Semiring.{u_2} S] →
        RingHom.{u_1, u_2} R S →
          (M : Type u_3) →
            [TopologicalSpace.{u_3} M] →
              [inst_3 : AddCommMonoid.{u_3} M] →
                (M₂ : Type u_4) →
                  [TopologicalSpace.{u_4} M₂] →
                    [inst_5 : AddCommMonoid.{u_4} M₂] →
                      [Module.{u_1, u_3} R M] → [Module.{u_2, u_4} S M₂] → Type (max u_3 u_4)
@ContinuousLinearMap.funLike.{u_1, u_2, u_3,
    u_4} : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring.{u_1} R₁] →
      [inst_1 : Semiring.{u_2} R₂] →
        {σ₁₂ : RingHom.{u_1, u_2} R₁ R₂} →
          {M₁ : Type u_3} →
            [inst_2 : TopologicalSpace.{u_3} M₁] →
              [inst_3 : AddCommMonoid.{u_3} M₁] →
                {M₂ : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M₂] →
                    [inst_5 : AddCommMonoid.{u_4} M₂] →
                      [inst_6 : Module.{u_1, u_3} R₁ M₁] →
                        [inst_7 : Module.{u_2, u_4} R₂ M₂] →
                          FunLike.{max (u_4 + 1) (u_3 + 1), u_3 + 1, u_4 + 1}
                            (ContinuousLinearMap.{u_1, u_2, u_3, u_4} σ₁₂ M₁ M₂) M₁ M₂
@DenselyNormedField.toNontriviallyNormedField.{u_1} : {α : Type u_1} →
  [DenselyNormedField.{u_1} α] → NontriviallyNormedField.{u_1} α
@dist.{u_1} : {α : Type u_1} → [self : Dist.{u_1} α] → α → α → ℝ
@DivInvMonoid.toDiv.{u_1} : {G : Type u_1} → [self : DivInvMonoid.{u_1} G] → Div.{u_1} G
@DivisionSemiring.toSemiring.{u_1} : {K : Type u_1} → [self : DivisionSemiring.{u_1} K] → Semiring.{u_1} K
ℕ∞ : Type
ENat.instNatCast : NatCast.{0} ℕ∞
@FiberBundle.chartedSpace.{u_1, u_2, u_3,
    u_4} : {B : Type u_1} →
  {F : Type u_2} →
    {E : B → Type u_3} →
      [inst : TopologicalSpace.{u_2} F] →
        [inst_1 : TopologicalSpace.{max u_3 u_1} (Bundle.TotalSpace.{u_1, u_2, u_3} F E)] →
          [inst_2 : (x : B) → TopologicalSpace.{u_3} (E x)] →
            {HB : Type u_4} →
              [inst_3 : TopologicalSpace.{u_4} HB] →
                [inst_4 : TopologicalSpace.{u_1} B] →
                  [ChartedSpace.{u_4, u_1} HB B] →
                    [FiberBundle.{u_1, u_2, u_3} F E] →
                      ChartedSpace.{max u_2 u_4, max u_3 u_1} (ModelProd.{u_4, u_2} HB F)
                        (Bundle.TotalSpace.{u_1, u_2, u_3} F E)
@Field.toDivisionRing.{u_1} : {K : Type u_1} → [self : Field.{u_1} K] → DivisionRing.{u_1} K
@Field.toSemifield.{u_1} : {K : Type u_1} → [Field.{u_1} K] → Semifield.{u_1} K
@Filter.Tendsto.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → (α → β) → Filter.{u_1} α → Filter.{u_2} β → Prop
Finite.of_fintype.{u_1} : ∀ (α : Type u_1) [Fintype.{u_1} α], Finite.{u_1 + 1} α
FiniteDimensional.finiteDimensional_pi'.{u_1, u_2,
  u_3} : ∀ (K : Type u_1) [inst : DivisionRing.{u_1} K] {ι : Type u_2} [Finite.{u_2 + 1} ι] (M : ι → Type u_3)
  [inst_2 : (i : ι) → AddCommGroup.{u_3} (M i)] [inst_3 : (i : ι) → Module.{u_1, u_3} K (M i)]
  [∀ (i : ι), FiniteDimensional.{u_1, u_3} K (M i)], FiniteDimensional.{u_1, max u_2 u_3} K ((i : ι) → M i)
@Function.Surjective.{u_1, u_2} : {α : Sort u_1} → {β : Sort u_2} → (α → β) → Prop
@HDiv.hDiv.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HDiv.{u_1, u_2, u_3} α β γ] → α → β → γ
@HPow.hPow.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HPow.{u_1, u_2, u_3} α β γ] → α → β → γ
@HSub.hSub.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HSub.{u_1, u_2, u_3} α β γ] → α → β → γ
@Inv.inv.{u_1} : {α : Type u_1} → [self : Inv.{u_1} α] → α → α
@IsMIntegralCurveOn.{u_1, u_2,
    u_3} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 : NormedSpace.{0, u_1} ℝ E] →
      {H : Type u_2} →
        [inst_2 : TopologicalSpace.{u_2} H] →
          {I : ModelWithCorners.{0, u_1, u_2} ℝ E H} →
            {M : Type u_3} →
              [inst_3 : TopologicalSpace.{u_3} M] →
                [inst_4 : ChartedSpace.{u_2, u_3} H M] →
                  (ℝ → M) → ((x : M) → TangentSpace.{u_1, 0, u_2, u_3} I x) → Set.{0} ℝ → Prop
IsManifold.instLEInftyOfNatWithTopENat : ∀ (n : ℕ) [inst : n.AtLeastTwo], ENat.LEInfty (OfNat.ofNat.{0} n)
@IsManifold.instOfNatWithTopENat_1.{u_1, u_2, u_3,
    u_4} : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField.{u_1} 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup.{u_2} E] [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] {H : Type u_3}
  [inst_3 : TopologicalSpace.{u_3} H] {I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H} {M : Type u_4}
  [inst_4 : TopologicalSpace.{u_4} M] [inst_5 : ChartedSpace.{u_3, u_4} H M] [IsManifold.{u_1, u_2, u_3, u_4} I 2 M],
  IsManifold.{u_1, u_2, u_3, u_4} I 1 M
@IsManifold.instOfNatWithTopENat_2.{u_1, u_2, u_3,
    u_4} : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField.{u_1} 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup.{u_2} E] [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] {H : Type u_3}
  [inst_3 : TopologicalSpace.{u_3} H] {I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H} {M : Type u_4}
  [inst_4 : TopologicalSpace.{u_4} M] [inst_5 : ChartedSpace.{u_3, u_4} H M] [IsManifold.{u_1, u_2, u_3, u_4} I 3 M],
  IsManifold.{u_1, u_2, u_3, u_4} I 2 M
@IsManifold.instOfSomeENatTopOfLEInfty.{u_1, u_2, u_3,
    u_4} : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField.{u_1} 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup.{u_2} E] [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] {H : Type u_3}
  [inst_3 : TopologicalSpace.{u_3} H] {I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H} {M : Type u_4}
  [inst_4 : TopologicalSpace.{u_4} M] [inst_5 : ChartedSpace.{u_3, u_4} H M] {a : WithTop.{0} ℕ∞}
  [IsManifold.{u_1, u_2, u_3, u_4} I (↑Top.top.{0}) M] [h : ENat.LEInfty a], IsManifold.{u_1, u_2, u_3, u_4} I a M
@IsProperMap.{u_1,
    u_2} : {X : Type u_1} → {Y : Type u_2} → [TopologicalSpace.{u_1} X] → [TopologicalSpace.{u_2} Y] → (X → Y) → Prop
ModelProd.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
@ModelWithCorners.tangent.{u_1, u_2,
    u_3} : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H →
                ModelWithCorners.{u_1, u_2, max u_2 u_3} 𝕜 (Prod.{u_2, u_2} E E) (ModelProd.{u_3, u_2} H E)
@Module.Invertible.inst.{u_1} : ∀ {R : Type u_1} [inst : CommSemiring.{u_1} R], Module.Invertible.{u_1, u_1} R R
Module.Invertible.instFinite.{u_1,
  u_2} : ∀ (R : Type u_1) (M : Type u_2) [inst : CommSemiring.{u_1} R] [inst_1 : AddCommMonoid.{u_2} M]
  [inst_2 : Module.{u_1, u_2} R M] [Module.Invertible.{u_1, u_2} R M], Module.Finite.{u_1, u_2} R M
@Nat.cast.{u_1} : {R : Type u_1} → [NatCast.{u_1} R] → ℕ → R
@Ne.{u_1} : {α : Sort u_1} → α → α → Prop
@NonUnitalCStarAlgebra.toNonUnitalNormedRing.{u_1} : {A : Type u_1} →
  [self : NonUnitalCStarAlgebra.{u_1} A] → NonUnitalNormedRing.{u_1} A
@NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} : {α : Type u_1} →
  [β : NonUnitalNormedRing.{u_1} α] → NonUnitalSeminormedRing.{u_1} α
@NontriviallyNormedField.toNormedField.{u_1} : {α : Type u_1} →
  [self : NontriviallyNormedField.{u_1} α] → NormedField.{u_1} α
@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} : {E : Type u_1} →
  [NormedAddCommGroup.{u_1} E] → SeminormedAddCommGroup.{u_1} E
@NormedField.toField.{u_1} : {α : Type u_1} → [self : NormedField.{u_1} α] → Field.{u_1} α
@NormedSpace.toModule.{u_1,
    u_2} : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {inst : NormedField.{u_1} 𝕜} →
      {inst_1 : SeminormedAddCommGroup.{u_2} E} → [self : NormedSpace.{u_1, u_2} 𝕜 E] → Module.{u_1, u_2} 𝕜 E
@Prod.normedAddCommGroup.{u_1,
    u_2} : {E : Type u_1} →
  {F : Type u_2} →
    [NormedAddCommGroup.{u_1} E] → [NormedAddCommGroup.{u_2} F] → NormedAddCommGroup.{max u_2 u_1} (Prod.{u_1, u_2} E F)
@Prod.normedSpace.{u_1, u_2,
    u_3} : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {F : Type u_3} →
      [inst : NormedField.{u_1} 𝕜] →
        [inst_1 : SeminormedAddCommGroup.{u_2} E] →
          [inst_2 : SeminormedAddCommGroup.{u_3} F] →
            [NormedSpace.{u_1, u_2} 𝕜 E] →
              [NormedSpace.{u_1, u_3} 𝕜 F] → NormedSpace.{u_1, max u_3 u_2} 𝕜 (Prod.{u_2, u_3} E F)
PseudoMetricSpace.{u_1} : Type u_1 → Type u_1
@PseudoMetricSpace.toDist.{u_1} : {α : Type u_1} → [self : PseudoMetricSpace.{u_1} α] → Dist.{u_1} α
@RCLike.toInnerProductSpaceReal.{u_1} : {𝕜 : Type u_1} → [inst : RCLike.{u_1} 𝕜] → InnerProductSpace.{0, u_1} ℝ 𝕜
Real.denselyNormedField : DenselyNormedField.{0} ℝ
Real.instDivInvMonoid : DivInvMonoid.{0} ℝ
Real.instInv : Inv.{0} ℝ
Real.instMul : Mul.{0} ℝ
Real.instNatCast : NatCast.{0} ℝ
Real.instPow : Pow.{0, 0} ℝ ℝ
Real.instSub : Sub.{0} ℝ
Real.normedAddCommGroup : NormedAddCommGroup.{0} ℝ
Real.pseudoMetricSpace : PseudoMetricSpace.{0} ℝ
RingHom.id.{u_1} : (α : Type u_1) → [inst : NonAssocSemiring.{u_1} α] → RingHom.{u_1, u_1} α α
SecondCountableTopology.{u_1} : (α : Type u_1) → [t : TopologicalSpace.{u_1} α] → Prop
@Semifield.toDivisionSemiring.{u_1} : {K : Type u_1} → [self : Semifield.{u_1} K] → DivisionSemiring.{u_1} K
@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} : {E : Type u_1} →
  [self : SeminormedAddCommGroup.{u_1} E] → PseudoMetricSpace.{u_1} E
@Semiring.toModule.{u_1} : {R : Type u_1} → [inst : Semiring.{u_1} R] → Module.{u_1, u_1} R R
@Semiring.toNonAssocSemiring.{u_1} : {α : Type u_1} → [self : Semiring.{u_1} α] → NonAssocSemiring.{u_1} α
@Set.Ioi.{u_1} : {α : Type u_1} → [Preorder.{u_1} α] → α → Set.{u_1} α
@Set.Ioo.{u_1} : {α : Type u_1} → [Preorder.{u_1} α] → α → α → Set.{u_1} α
@Set.LeftInvOn.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → (β → α) → (α → β) → Set.{u_1} α → Prop
@Set.MapsTo.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → (α → β) → Set.{u_1} α → Set.{u_2} β → Prop
@Set.RightInvOn.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → (β → α) → (α → β) → Set.{u_2} β → Prop
@Set.ofPred.{u_1} : {α : Type u_1} → (α → Prop) → Set.{u_1} α
@StrictMonoOn.{u_1,
    u_2} : {α : Type u_1} → {β : Type u_2} → [Preorder.{u_1} α] → [Preorder.{u_2} β] → (α → β) → Set.{u_1} α → Prop
@Subtype.{u_1} : {α : Sort u_1} → (α → Prop) → Sort (max 1 u_1)
T2Space.{u_1} : (X : Type u_1) → [TopologicalSpace.{u_1} X] → Prop
@TangentSpace.{u_1, u_2, u_3,
    u_4} : {𝕜 : Type u_2} →
  [inst : NontriviallyNormedField.{u_2} 𝕜] →
    {E : Type u_1} →
      [inst_1 : NormedAddCommGroup.{u_1} E] →
        [inst_2 : NormedSpace.{u_2, u_1} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              ModelWithCorners.{u_2, u_1, u_3} 𝕜 E H →
                {M : Type u_4} → [inst : TopologicalSpace.{u_4} M] → [ChartedSpace.{u_3, u_4} H M] → M → Type u_1
@TangentSpace.fiberBundle.{u_1, u_2, u_3,
    u_4} : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              {I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H} →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [inst_5 : ChartedSpace.{u_3, u_4} H M] →
                      [inst_6 : IsManifold.{u_1, u_2, u_3, u_4} I 1 M] →
                        FiberBundle.{u_4, u_2, u_2} E (TangentSpace.{u_2, u_1, u_3, u_4} I)
@Top.top.{u_1} : {α : Type u_1} → [self : Top.{u_1} α] → α
WithTop.{u_1} : Type u_1 → Type u_1
@WithTop.natCast.{u_1} : {α : Type u_1} → [NatCast.{u_1} α] → NatCast.{u_1} (WithTop.{u_1} α)
@WithTop.some.{u_1} : {α : Type u_1} → α → WithTop.{u_1} α
@instAddCommGroupTangentSpace.{u_1, u_2, u_3,
    u_4} : {𝕜 : Type u_2} →
  [inst : NontriviallyNormedField.{u_2} 𝕜] →
    {E : Type u_1} →
      [inst_1 : NormedAddCommGroup.{u_1} E] →
        [inst_2 : NormedSpace.{u_2, u_1} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              (I : ModelWithCorners.{u_2, u_1, u_3} 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [inst_5 : ChartedSpace.{u_3, u_4} H M] →
                      (_x : M) → AddCommGroup.{u_1} (TangentSpace.{u_1, u_2, u_3, u_4} I _x)
@instHDiv.{u_1} : {α : Type u_1} → [Div.{u_1} α] → HDiv.{u_1, u_1, u_1} α α α
@instHPow.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → [Pow.{u_1, u_2} α β] → HPow.{u_1, u_2, u_1} α β α
@instHSub.{u_1} : {α : Type u_1} → [Sub.{u_1} α] → HSub.{u_1, u_1, u_1} α α α
@instModuleTangentSpace.{u_1, u_2, u_3,
    u_4} : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              (I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [inst_5 : ChartedSpace.{u_3, u_4} H M] →
                      (_x : M) → Module.{u_1, u_2} 𝕜 (TangentSpace.{u_2, u_1, u_3, u_4} I _x)
instTopENat : Top.{0} ℕ∞
instTopologicalSpaceModelProd.{u_1,
  u_2} : (H : Type u_1) →
  [TopologicalSpace.{u_1} H] →
    (H' : Type u_2) → [TopologicalSpace.{u_2} H'] → TopologicalSpace.{max u_2 u_1} (ModelProd.{u_1, u_2} H H')
@instTopologicalSpaceSubtype.{u_1} : {X : Type u_1} →
  {p : X → Prop} → [t : TopologicalSpace.{u_1} X] → TopologicalSpace.{u_1} (Subtype.{u_1 + 1} p)
@instTopologicalSpaceTangentBundle.{u_1, u_2, u_3,
    u_4} : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              {I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H} →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [inst_5 : ChartedSpace.{u_3, u_4} H M] →
                      [IsManifold.{u_1, u_2, u_3, u_4} I 1 M] →
                        TopologicalSpace.{max u_4 u_2} (TangentBundle.{u_1, u_2, u_3, u_4} I M)
@instTopologicalSpaceTangentSpace.{u_1, u_2, u_3,
    u_4} : {𝕜 : Type u_2} →
  [inst : NontriviallyNormedField.{u_2} 𝕜] →
    {E : Type u_1} →
      [inst_1 : NormedAddCommGroup.{u_1} E] →
        [inst_2 : NormedSpace.{u_2, u_1} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              (I : ModelWithCorners.{u_2, u_1, u_3} 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [inst_5 : ChartedSpace.{u_3, u_4} H M] →
                      (_x : M) → TopologicalSpace.{u_1} (TangentSpace.{u_1, u_2, u_3, u_4} I _x)
@ite.{u_1} : {α : Sort u_1} → (c : Prop) → [h : Decidable c] → α → α → α
@mfderiv.{u_1, u_2, u_3, u_4, u_5, u_6,
    u_7} : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace.{u_3} H] →
              (I : ModelWithCorners.{u_1, u_2, u_3} 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace.{u_4} M] →
                    [inst_5 : ChartedSpace.{u_3, u_4} H M] →
                      {E' : Type u_5} →
                        [inst_6 : NormedAddCommGroup.{u_5} E'] →
                          [inst_7 : NormedSpace.{u_1, u_5} 𝕜 E'] →
                            {H' : Type u_6} →
                              [inst_8 : TopologicalSpace.{u_6} H'] →
                                (I' : ModelWithCorners.{u_1, u_5, u_6} 𝕜 E' H') →
                                  {M' : Type u_7} →
                                    [inst_9 : TopologicalSpace.{u_7} M'] →
                                      [inst_10 : ChartedSpace.{u_6, u_7} H' M'] →
                                        (f : M → M') →
                                          (x : M) →
                                            ContinuousLinearMap.{u_1, u_1, u_2, u_5} (RingHom.id.{u_1} 𝕜)
                                              (TangentSpace.{u_2, u_1, u_3, u_4} I x)
                                              (TangentSpace.{u_5, u_1, u_6, u_7} I' (f x))
modelWithCornersSelf.{u_1,
  u_2} : (𝕜 : Type u_1) →
  [inst : NontriviallyNormedField.{u_1} 𝕜] →
    (E : Type u_2) →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{u_1, u_2} 𝕜 E] → ModelWithCorners.{u_1, u_2, u_2} 𝕜 E E
@nhds.{u_1} : {X : Type u_1} → [TopologicalSpace.{u_1} X] → X → Filter.{u_1} X
@nhdsWithin.{u_1} : {X : Type u_1} → [TopologicalSpace.{u_1} X] → X → Set.{u_1} X → Filter.{u_1} X
```
### Checked proof material (second seat)
Neither N21 nor N20 has a completed production boundary. No production Lean file was changed.
The work below is checked scratch material, not inhabitants of the two frozen records.
All scratch is in `/home/goblin/seats/stage6-complex-C5-2/scratch/`.
- `GlobalRadial.lean` (exit 0, no warnings): constructs a smooth radial field on a punctured
  sublevel, with `dh(V) = h/|h|` and `|V| ≤ C |h|^(1/d-1)` in any supplied smooth positive
  tangent metric. The proof uses normal-coordinate fields, a finite cover of the compact zero
  fibre, properness, and convex gluing on the open submanifold. It includes radial-change algebra,
  the integral bound, and a continuity-at-zero criterion from a displacement estimate.
- `MetricPrefix.lean` (exit 0, no warnings): constructs the smooth positive tangent metric by
  gluing positive bilinear forms and applying `Bundle.smoothMetricOfPositive`.
- `TruncatedMetric.lean` (exit 0, no warnings): constructs a finite compatible pseudo metric
  dominated by a given pseudo extended metric.
- `TransportCore.lean` (exit 0, no warnings): adapts the landed K5 private uniform-step endpoint
  proof to an arbitrary finite-dimensional real model. Its congruence, concatenation, uniqueness,
  and linear-growth helpers come from that same K5 file. No K5 production declaration was changed.
`GlobalRadial.lean` is generated by `compose.py` from `RadialPrefix.lean`, `OpenGluing.lean`,
and `GlobalRadialSuffix.txt`; edit those inputs and regenerate. The detailed continuation notes
are `HANDOFF.md` in the scratch directory. The scratch files are outside the Git commit, so a
fresh worktree must copy them into its own permitted scratch directory.
Verbatim scratch axiom lines:
```text
'_private._stdin.0.ComplexGeometry.CuspFilling.uniform_local_radial_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ComplexGeometry.CuspFilling.smooth_convex_section_on_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ComplexGeometry.CuspFilling.uniform_radial_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.RadialTransportScratch.transport_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RadialTransportScratch.curve_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RadialTransportScratch.sub_smul_along' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Scratch SHA-256 manifest:
```text
a0eec91abc95fe59fef7efd4ac070d0b248311b4f65d253b9549053cfc39b743  GlobalRadial.lean
9a99da49d97975bf5d2c416543058ee088bd6ec8764c82c4ce2adf0a8ca9e926  MetricPrefix.lean
033e4d3e09a3ac0024ad635f3ced0e0a38e55bc46e45a8e04c807893a04a0166  TruncatedMetric.lean
5e487d9ceea1201a38614d52ce6c629bd4cfa5b39c22b5aef01fb4f2e0696c52  TransportCore.lean
b162af6b860ef4fbf656dc969e2e5f51a4365ba2afb8c89fb40f2d1db0238671  HANDOFF.md
ccbd479a00410fbb77c5e8500c839331b5de3da7e2866773fc9e9bc36cad38d0  SupplierCheck.lean
eb857af51fdad18bfb91815e6f47b6acc783ab85fa691136311221521db5c446  SupplierCheck.out
```
### Remaining proof obligations (second seat)
- **N21 remains incomplete.** Restrict the checked field to the punctured submanifold, establish
  the height and argument identities along its flow, construct mutually inverse endpoint maps
  for the variable times determined by F and G, obtain the Riemannian displacement bound, and
  extend both maps by identity over the zero fibre. The fixed-time transport helper can supply
  continuous variable-time endpoints by composing its endpoint with a small local flow.
- The prescribed variant still needs a smooth right inverse of `dh` and a cutoff construction.
  Correct the prescribed V away from the closed annulus before blending it with the bounded
  field; its recorded derivative equality is only on the closed interval `[F r,s]`. Agreement
  with all the recorded integral curves then follows from uniqueness. These steps are plans,
  not checked proofs.
- **N20 is unstarted.** Reconstruct the tube × interval quotient and its smooth family, compare
  its fibre atlases through the quotient local biholomorphisms, and apply K5 `relative_field` and
  `endpoint_transport`. Prove the `CrossingAt` and annular real-period clauses. Arbitrary
  `FillingData.joint_charts` cannot be identified directly with the fibre atlases.
- Public signatures have not been compared against completed declarations because the
  declarations do not exist. No focused boundary check or boundary closure is claimed.
### Returns and supplier waits (second seat)
None added. All named supplier checks passed. No counterexample or statement/type mismatch was
established for N20 or N21. The unfinished construction is not classified as an unprovability
return. The first seat's N16 return remains outside this seat's scope.
### For the ledger (second seat)
No new production helper or public output was introduced. If the generic transport helper is
extracted for use across files during completion, its final public name and type must be added
here; the present scratch declarations are private.
### For the owner (second seat)
This is a receipt checkpoint, not a green N21 or N20 boundary. No implementation commit for either
record exists. Resume with the checked radial field and generic transport material above, finish
N21 including the prescribed variant, and only then construct N20. Do not treat the baseline gate
below as evidence that the missing outputs have been implemented.
### Baseline comprehensive gate (second seat)
The mathematical sources are unchanged from `47912cd646836e54a604dcb7a704991d2f7ca8d6`.
The following checks pass for that code and the receipt checkpoint:
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10135 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`:
  `Build completed successfully (9730 jobs).`
- Axiom output scan: 8933 lines in the comprehensive log, 1 in the chain log;
  all are within `[propext, Classical.choice, Quot.sound]`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation matches: Lib 0, Shared 0, Center 0. Hopf is unchanged.
- `git diff --check 47912cd6 HEAD` and `git diff --check`: clean.
Native closure, using `W4W1.NativeCircuit`:
```text
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
```
The N21 and N20 output closures are **not available**: their declarations are absent.
No closure count was run on an absent name. The successful baseline gate is not a completed
boundary gate. All wrapper calls used the required GIT_CONFIG environment; no package update,
merge, rebase, push, or parallel build was performed.
Model and effort: codex (xhigh). Emotional state: +40 — careful, with substantial proof work remaining.
## Resumed 2026-10-29 (third seat: N20; N21 retired by C08)
Model and effort: codex (xhigh). Worktree `/home/goblin/hopf-stage6-complex-C5-3`,
branch `seat/stage6-complex-C5-3`. Starting HEAD
`08ebbd57c28d2b066133972572b6c00aaa2ee8b3` is the direct child of
`47912cd646836e54a604dcb7a704991d2f7ca8d6`; its entire diff is the second seat's
receipt and progress checkpoint (two Markdown files). No merge or rebase was performed.
The C08 scope instruction supersedes all earlier requests to continue N21. Its scratch
remains read-only in the second seat. N20's endpoint, smoothness, height, strata, and
annular real-period clauses remain the implementation contract.
### Contract comparison (third seat)
The requested **whole-record byte identity is false**, solely because the current
record updates the textbook line references in two places. Both occurrences of
`P027, lines 292–297, T P008a, lines 111–122` become
`P027, lines 300–305, T P008a, lines 115–126` (the prose occurrence omits `T`).
Removing only the numeric source-line references makes the records byte-identical.
All Lean blocks, binders, imports, dependency lists, output names and consumer text
are unchanged. This is a provenance correction, not a mathematical/API return.
| Object | SHA-256 |
|---|---|
| Full `.before` ledger | `e2d5b6667cdbdf61d8b8316a2291efccb79538160c89c4370951879becb9aede` |
| Full current ledger at initial read | `d13bf2910d9c722a316334baf2e0b637044a4c32faac66f4ab2643d0ff7c49ce` |
| N20 `.before` record (9715 bytes) | `dcf92cae97467b9f1dc0d56090bf7a178327f06c7a36af81fcdac3f6d6376554` |
| N20 current record (9715 bytes) | `dcb9ca5404e7cc201c244178d9b1c689bcf3ab8d517d19b4cc36c419fbef97fe` |
Snapshots and the generated supplier probe are under
`/home/goblin/seats/stage6-complex-C5-3/scratch/`. The initial Lean invocation found
no local `Uniformization.olean`; the imported supplier modules were built
through this seat's guarded wrapper before any proof writing.
### Actual supplier signatures (third seat)
The three imported modules built successfully (8792 jobs). `SupplierCheck.lean`
checks all 150 distinct names in N20's three dependency lists and 11 additional
K5/continuation names: 161 checks, exit 0, no errors or warnings.
The output below is verbatim at starting HEAD (`#check @name`, universes shown).
No proof code was written before the first successful check completed.
```text
And : Prop → Prop → Prop
false : Bool
ChartedSpace.{u_1,
  u_2} : (H : Type u_1) → [TopologicalSpace.{u_1} H] → (M : Type u_2) → [TopologicalSpace.{u_2} M] → Type (max u_1 u_2)
CommCStarAlgebra.toNonUnitalCommCStarAlgebra.{u_1} : (A : Type u_1) →
  [CommCStarAlgebra.{u_1} A] → NonUnitalCommCStarAlgebra.{u_1} A
@CommCStarAlgebra.toNormedCommRing.{u_1} : {A : Type u_1} → [self : CommCStarAlgebra.{u_1} A] → NormedCommRing.{u_1} A
@CommRing.toCommMonoid.{u_1} : {α : Type u_1} → [self : CommRing.{u_1} α] → CommMonoid.{u_1} α
ℂ : Type
Complex.I : ℂ
Complex.commRing : CommRing.{0} ℂ
Complex.exp : ℂ → ℂ
Complex.instAdd : Add.{0} ℂ
Complex.instMul : Mul.{0} ℂ
Complex.instNatCast : NatCast.{0} ℂ
Complex.instNonUnitalCommRing : NonUnitalCommRing.{0} ℂ
Complex.instNorm : Norm.{0} ℂ
Complex.instNormedAddCommGroup : NormedAddCommGroup.{0} ℂ
Complex.instZero : Zero.{0} ℂ
Complex.ofReal : ℝ → ℂ
Countable.{u_1} : Sort u_1 → Prop
@DFunLike.coe.{u_1, u_2,
    u_3} : {F : Sort u_1} →
  {α : outParam.{u_2 + 1} (Sort u_2)} →
    {β : outParam.{max u_2 (u_3 + 1)} (α → Sort u_3)} → [self : DFunLike.{u_1, u_2, u_3} F α β] → F → (a : α) → β a
@Eq.{u_1} : {α : Sort u_1} → α → α → Prop
@EquivLike.toFunLike.{u_1, u_2,
    u_3} : {E : Sort u_1} →
  {α : Sort u_2} → {β : Sort u_3} → [EquivLike.{u_1, u_2, u_3} E α β] → FunLike.{u_1, u_2, u_3} E α β
@Exists.{u_1} : {α : Sort u_1} → (α → Prop) → Prop
Fin : ℕ → Type
Fin.fintype : (n : ℕ) → Fintype.{0} (Fin n)
@Fin.val : {n : ℕ} → Fin n → ℕ
@Finset.filter.{u_1} : {α : Type u_1} → (p : α → Prop) → [DecidablePred.{u_1 + 1} p] → Finset.{u_1} α → Finset.{u_1} α
@Finset.prod.{u_1, u_2} : {ι : Type u_1} → {M : Type u_2} → [CommMonoid.{u_2} M] → Finset.{u_1} ι → (ι → M) → M
@Finset.univ.{u_1} : {α : Type u_1} → [Fintype.{u_1} α] → Finset.{u_1} α
@HAdd.hAdd.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HAdd.{u_1, u_2, u_3} α β γ] → α → β → γ
@HMul.hMul.{u_1, u_2,
    u_3} : {α : Type u_1} →
  {β : Type u_2} → {γ : outParam.{u_3 + 2} (Type u_3)} → [self : HMul.{u_1, u_2, u_3} α β γ] → α → β → γ
Homeomorph.{u_1,
  u_2} : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace.{u_1} X] → [TopologicalSpace.{u_2} Y] → Type (max u_1 u_2)
@Homeomorph.instEquivLike.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] →
        EquivLike.{max (u_2 + 1) (u_1 + 1), u_1 + 1, u_2 + 1} (Homeomorph.{u_1, u_2} X Y) X Y
@Homeomorph.symm.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → Homeomorph.{u_1, u_2} X Y → Homeomorph.{u_2, u_1} Y X
Iff : Prop → Prop → Prop
@InnerProductSpace.toNormedSpace.{u_1,
    u_2} : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {inst : RCLike.{u_1} 𝕜} →
      {inst_1 : SeminormedAddCommGroup.{u_2} E} → [self : InnerProductSpace.{u_1, u_2} 𝕜 E] → NormedSpace.{u_1, u_2} 𝕜 E
@LE.le.{u_1} : {α : Type u_1} → [self : LE.{u_1} α] → α → α → Prop
@LT.lt.{u_1} : {α : Type u_1} → [self : LT.{u_1} α] → α → α → Prop
Lean.Name : Type
Lean.Name.anonymous : Lean.Name
Lean.Name.num : Lean.Name → ℕ → Lean.Name
Lean.Name.str : Lean.Name → String → Lean.Name
@Matrix.mulVec.{u_1, u_2,
    u_3} : {m : Type u_2} →
  {n : Type u_3} →
    {α : Type u_1} →
      [NonUnitalNonAssocSemiring.{u_1} α] → [Fintype.{u_3} n] → Matrix.{u_2, u_3, u_1} m n α → (n → α) → m → α
@Membership.mem.{u_1,
    u_2} : {α : outParam.{u_1 + 2} (Type u_1)} → {γ : Type u_2} → [self : Membership.{u_1, u_2} α γ] → γ → α → Prop
@Metric.ball.{u_1} : {α : Type u_1} → [PseudoMetricSpace.{u_1} α] → α → ℝ → Set.{u_1} α
ℕ : Type
Nat.decLt : (n m : ℕ) → Decidable (LT.lt.{0} n m)
Nat.instAtLeastTwoHAddOfNat : ∀ (n : ℕ) [NeZero.{0} n], (HAdd.hAdd.{0, 0, 0} n 1).AtLeastTwo
@Nat.instNeZeroSucc : ∀ {n : ℕ}, NeZero.{0} (HAdd.hAdd.{0, 0, 0} n 1)
@Neg.neg.{u_1} : {α : Type u_1} → [self : Neg.{u_1} α] → α → α
@NonUnitalCStarAlgebra.toNormedSpace.{u_1} : {A : Type u_1} →
  [self : NonUnitalCStarAlgebra.{u_1} A] → NormedSpace.{0, u_1} ℂ A
@NonUnitalCommCStarAlgebra.toNonUnitalCStarAlgebra.{u_1} : {A : Type u_1} →
  [self : NonUnitalCommCStarAlgebra.{u_1} A] → NonUnitalCStarAlgebra.{u_1} A
@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_1} : {α : Type u_1} →
  [self : NonUnitalCommRing.{u_1} α] → NonUnitalNonAssocCommRing.{u_1} α
@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_1} : {α : Type u_1} →
  [self : NonUnitalNonAssocCommRing.{u_1} α] → NonUnitalNonAssocRing.{u_1} α
@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_1} : {α : Type u_1} →
  [self : NonUnitalNonAssocRing.{u_1} α] → NonUnitalNonAssocSemiring.{u_1} α
@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} : {α : Type u_1} →
  [self : NonUnitalSeminormedCommRing.{u_1} α] → NonUnitalSeminormedRing.{u_1} α
@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} : {α : Type u_1} →
  [NonUnitalSeminormedRing.{u_1} α] → SeminormedAddCommGroup.{u_1} α
@norm.{u_1} : {E : Type u_1} → [self : Norm.{u_1} E] → E → ℝ
@NormedCommRing.toSeminormedCommRing.{u_1} : {α : Type u_1} → [β : NormedCommRing.{u_1} α] → SeminormedCommRing.{u_1} α
@OfNat.ofNat.{u_1} : {α : Type u_1} → (x : ℕ) → [self : OfNat.{u_1} α x] → α
@One.toOfNat1.{u_1} : {α : Type u_1} → [One.{u_1} α] → OfNat.{u_1} α 1
OpenPartialHomeomorph.{u_1,
  u_2} : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace.{u_1} X] → [TopologicalSpace.{u_2} Y] → Type (max u_1 u_2)
@OpenPartialHomeomorph.symm.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → OpenPartialHomeomorph.{u_1, u_2} X Y → OpenPartialHomeomorph.{u_2, u_1} Y X
@OpenPartialHomeomorph.toFun'.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → OpenPartialHomeomorph.{u_1, u_2} X Y → X → Y
@OpenPartialHomeomorph.toPartialHomeomorph.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → OpenPartialHomeomorph.{u_1, u_2} X Y → PartialHomeomorph.{u_1, u_2} X Y
@PartialEquiv.source.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → PartialEquiv.{u_1, u_2} α β → Set.{u_1} α
@PartialEquiv.target.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → PartialEquiv.{u_1, u_2} α β → Set.{u_2} β
@PartialHomeomorph.toPartialEquiv.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} Y] → PartialHomeomorph.{u_1, u_2} X Y → PartialEquiv.{u_1, u_2} X Y
@Pi.normedAddCommGroup.{u_1,
    u_2} : {ι : Type u_1} →
  {G : ι → Type u_2} →
    [Fintype.{u_1} ι] → [(i : ι) → NormedAddCommGroup.{u_2} (G i)] → NormedAddCommGroup.{max u_1 u_2} ((i : ι) → G i)
@Pi.normedSpace.{u_1, u_2,
    u_3} : {𝕜 : Type u_1} →
  [inst : NormedField.{u_1} 𝕜] →
    {ι : Type u_2} →
      {E : ι → Type u_3} →
        [inst_1 : Fintype.{u_2} ι] →
          [inst_2 : (i : ι) → SeminormedAddCommGroup.{u_3} (E i)] →
            [(i : ι) → NormedSpace.{u_1, u_3} 𝕜 (E i)] → NormedSpace.{u_1, max u_2 u_3} 𝕜 ((i : ι) → E i)
@Pi.topologicalSpace.{u_1,
    u_2} : {ι : Type u_2} →
  {Y : ι → Type u_1} → [t₂ : (i : ι) → TopologicalSpace.{u_1} (Y i)] → TopologicalSpace.{max u_2 u_1} ((i : ι) → Y i)
Prod.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
@Prod.mk.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → α → β → Prod.{u_1, u_2} α β
@PseudoMetricSpace.toUniformSpace.{u_1} : {α : Type u_1} → [self : PseudoMetricSpace.{u_1} α] → UniformSpace.{u_1} α
ℝ : Type
Real.instAdd : Add.{0} ℝ
Real.instLE : LE.{0} ℝ
Real.instLT : LT.{0} ℝ
Real.instNeg : Neg.{0} ℝ
Real.instOne : One.{0} ℝ
Real.instPreorder : Preorder.{0} ℝ
Real.instRCLike : RCLike.{0} ℝ
Real.instZero : Zero.{0} ℝ
Real.normedField : NormedField.{0} ℝ
Real.pi : ℝ
@SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} : {α : Type u_1} →
  [β : SeminormedCommRing.{u_1} α] → NonUnitalSeminormedCommRing.{u_1} α
@SeminormedCommRing.toSeminormedRing.{u_1} : {α : Type u_1} →
  [self : SeminormedCommRing.{u_1} α] → SeminormedRing.{u_1} α
@SeminormedRing.toPseudoMetricSpace.{u_1} : {α : Type u_1} → [self : SeminormedRing.{u_1} α] → PseudoMetricSpace.{u_1} α
Set.{u_1} : Type u_1 → Type u_1
@Set.Icc.{u_1} : {α : Type u_1} → [Preorder.{u_1} α] → α → α → Set.{u_1} α
@Set.instMembership.{u_1} : {α : Type u_1} → Membership.{u_1, u_1} α (Set.{u_1} α)
@SetLike.instMembership.{u_1,
    u_2} : {A : Type u_1} → {B : Type u_2} → [i : SetLike.{u_1, u_2} A B] → Membership.{u_2, u_1} B A
@Subtype.mk.{u_1} : {α : Sort u_1} → {p : α → Prop} → (val : α) → p val → Subtype.{u_1} p
@Subtype.val.{u_1} : {α : Sort u_1} → {p : α → Prop} → Subtype.{u_1} p → α
TopologicalSpace.{u_1} : Type u_1 → Type u_1
TopologicalSpace.Opens.{u_1} : (α : Type u_1) → [TopologicalSpace.{u_1} α] → Type u_1
@TopologicalSpace.Opens.instSetLike.{u_1} : {α : Type u_1} →
  [inst : TopologicalSpace.{u_1} α] → SetLike.{u_1, u_1} (TopologicalSpace.Opens.{u_1} α) α
@UniformSpace.toTopologicalSpace.{u_1} : {α : Type u_1} → [self : UniformSpace.{u_1} α] → TopologicalSpace.{u_1} α
@Zero.toOfNat0.{u_1} : {α : Type u_1} → [Zero.{u_1} α] → OfNat.{u_1} α 0
chartedSpaceSelf.{u_1} : (H : Type u_1) → [inst : TopologicalSpace.{u_1} H] → ChartedSpace.{u_1, u_1} H H
@inferInstance.{u_1} : {α : Sort u_1} → [i : α] → α
instAddNat : Add.{0} ℕ
instCommCStarAlgebraComplex : CommCStarAlgebra.{0} ℂ
@instHAdd.{u_1} : {α : Type u_1} → [Add.{u_1} α] → HAdd.{u_1, u_1, u_1} α α α
@instHMul.{u_1} : {α : Type u_1} → [Mul.{u_1} α] → HMul.{u_1, u_1, u_1} α α α
instInnerProductSpaceRealComplex : InnerProductSpace.{0, 0} ℝ ℂ
instLENat : LE.{0} ℕ
instLTNat : LT.{0} ℕ
@instNonUnitalCStarAlgebraForall.{u_1,
    u_2} : {ι : Type u_1} →
  {A : ι → Type u_2} →
    [Fintype.{u_1} ι] →
      [(i : ι) → NonUnitalCStarAlgebra.{u_2} (A i)] → NonUnitalCStarAlgebra.{max u_1 u_2} ((i : ι) → A i)
@instOfNatAtLeastTwo.{u_1} : {R : Type u_1} → {n : ℕ} → [NatCast.{u_1} R] → [n.AtLeastTwo] → OfNat.{u_1} R n
instOfNatNat : (n : ℕ) → OfNat.{0} ℕ n
@instTopologicalSpaceProd.{u_1,
    u_2} : {X : Type u_1} →
  {Y : Type u_2} →
    [t₁ : TopologicalSpace.{u_1} X] →
      [t₂ : TopologicalSpace.{u_2} Y] → TopologicalSpace.{max u_2 u_1} (Prod.{u_1, u_2} X Y)
ComplexGeometry.Atlas.{u_1,
  u_2} : (E : Type u_2) →
  [inst : NormedAddCommGroup.{u_2} E] →
    [NormedSpace.{0, u_2} ℂ E] → (X : Type u_1) → [TopologicalSpace.{u_1} X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, u_2} E X → ChartedSpace.{u_2, u_1} E X
ComplexGeometry.CuspFilling.Correction : ℕ → Type
@ComplexGeometry.CuspFilling.Correction.radius : {g : ℕ} → ComplexGeometry.CuspFilling.Correction g → ℝ
@ComplexGeometry.CuspFilling.Filled.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → Type u_1
@ComplexGeometry.CuspFilling.FillingData.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.FillingData.atlas.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    {P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι} →
      {C : ComplexGeometry.CuspFilling.Correction g} →
        {ρ : ℝ} →
          {hρ : LE.le.{0} ρ C.radius} →
            {ε : ℝ} →
              ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε →
                (a : ℝ) →
                  Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                    ComplexGeometry.Atlas.{u_1, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ)
                      (ComplexGeometry.CuspFilling.Filled.{u_1} P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ
                        hρ)
ComplexGeometry.CuspFilling.PeriodicFan.{u_1} : ℕ → Type u_1 → Type u_1
@ComplexGeometry.CuspFilling.PeriodicFan.block.{u_1} : {g : ℕ} →
  {ι : Type u_1} → ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι → Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ
@ComplexGeometry.CuspFilling.denseTorusPoint.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (ρ : ℝ) →
        ↥(ComplexGeometry.ToricOpen g ρ) →
          ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ
@ComplexGeometry.CuspFilling.filledHeight.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) → ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ → ↑(Metric.ball.{0} 0 ρ)
@ComplexGeometry.CuspFilling.filledMk.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ →
              ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ
@ComplexGeometry.CuspFilling.periodMatrix : {g : ℕ} →
  Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ →
    ComplexGeometry.CuspFilling.Correction g → ℝ → ℂ → Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ
@ComplexGeometry.CuspFilling.scaledCorrection : {g : ℕ} →
  ComplexGeometry.CuspFilling.Correction g → ℝ → ComplexGeometry.CuspFilling.Correction g
@ComplexGeometry.CuspFilling.scaledFilledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (a : ℝ) →
              TopologicalSpace.{u_1}
                (ComplexGeometry.CuspFilling.Filled.{u_1} P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ)
@ComplexGeometry.HolOn.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Set.{u_1} X → Prop
@ComplexGeometry.Smooth.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℝ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℝ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Prop
ComplexGeometry.ToricOpen : (r : ℕ) → ℝ → TopologicalSpace.Opens.{0} (Prod.{0, 0} (Fin r → ℂ) ℂ)
@ComplexGeometry.CuspFilling.perturbation : {g : ℕ} →
  ComplexGeometry.CuspFilling.Correction g → ℂ → Matrix.{0, 0, 0} (Fin g) (Fin g) ℝ
@ComplexGeometry.CuspFilling.margin : {g : ℕ} → Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ → ℝ
@ComplexGeometry.CuspFilling.uniform_radius : ∀ {g : ℕ},
  LT.lt.{0} 0 g →
    ∀ (B : Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ),
      IsUnit.{0} (Matrix.det.{0, 0} B) →
        ∀ (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
          LT.lt.{0} 0 ε →
            LT.lt.{0} 0 (ComplexGeometry.CuspFilling.margin B) ∧
              ∃ ρ,
                LT.lt.{0} 0 ρ ∧
                  LT.lt.{0} ρ C.radius ∧
                    (∀ (q : ℂ),
                        LT.lt.{0} 0 (norm.{0} q) →
                          LT.lt.{0} (norm.{0} q) ρ →
                            LE.le.{0}
                              (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 ε)
                                (norm.{0}
                                  (ComplexGeometry.realMatrixOperator (ComplexGeometry.CuspFilling.perturbation C q))))
                              (ComplexGeometry.CuspFilling.margin B)) ∧
                      ∀ (a : ℝ),
                        Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                          ∀ (q : ℂ),
                            LT.lt.{0} 0 (norm.{0} q) →
                              LT.lt.{0} (norm.{0} q) ρ →
                                (∀ (v : Fin g → ℝ),
                                    LE.le.{0} (HMul.hMul.{0, 0, 0} (ComplexGeometry.CuspFilling.margin B) (norm.{0} v))
                                      (norm.{0}
                                        (Matrix.mulVec.{0, 0, 0}
                                          (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                            (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q)))
                                          v))) ∧
                                  LE.le.{0}
                                      (norm.{0}
                                        (ComplexGeometry.realMatrixOperator
                                          (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                            (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q)))))
                                      (HAdd.hAdd.{0, 0, 0}
                                        (norm.{0}
                                          (ComplexGeometry.realMatrixOperator (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})))
                                        (ComplexGeometry.CuspFilling.margin B)) ∧
                                    ∀ (ζ : ℂ),
                                      Eq.{1}
                                          (Complex.exp
                                            (HMul.hMul.{0, 0, 0}
                                              (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I) ζ))
                                          q →
                                        Eq.{1}
                                          (Matrix.map.{0, 0, 0, 0} (ComplexGeometry.CuspFilling.periodMatrix B C a ζ)
                                            Complex.im)
                                          (HSMul.hSMul.{0, 0, 0}
                                            (HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} (Real.log (norm.{0} q)))
                                              (HMul.hMul.{0, 0, 0} 2 Real.pi))
                                            (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                              (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q))))
@ComplexGeometry.CuspFilling.realPeriodEquiv : {g : ℕ} →
  (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ) →
    IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) →
      ContinuousLinearEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Prod.{0, 0} (Fin g → ℝ) (Fin g → ℝ)) (Fin g → ℂ)
@ComplexGeometry.CuspFilling.realPeriodEquiv_formula : ∀ {g : ℕ} (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ)
  (hQ : IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im))) (n m : Fin g → ℝ) (v : Fin g → ℂ),
  Eq.{1} ((ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ) (Prod.mk.{0, 0} n m))
      (HAdd.hAdd.{0, 0, 0} (fun i => ↑(n i)) (Matrix.mulVec.{0, 0, 0} Q fun i => ↑(m i))) ∧
    Eq.{1} ((ContinuousLinearEquiv.symm.{0, 0, 0, 0} (ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ)) v)
      (Prod.mk.{0, 0}
        (HSub.hSub.{0, 0, 0} (fun i => (v i).re)
          (Matrix.mulVec.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.re)
            (Matrix.mulVec.{0, 0, 0} (Inv.inv.{0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) fun i => (v i).im)))
        (Matrix.mulVec.{0, 0, 0} (Inv.inv.{0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) fun i => (v i).im))
@ComplexGeometry.CuspFilling.periodLattice : {g : ℕ} →
  Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ → Submodule.{0, 0} ℤ (Fin g → ℂ)
@ComplexGeometry.CuspFilling.periodLattice_full : ∀ {g : ℕ} (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ)
  (hQ : IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im))),
  ∃ (hd : DiscreteTopology.{0} ↥(ComplexGeometry.CuspFilling.periodLattice Q)),
    IsZLattice.{0, 0} ℝ (ComplexGeometry.CuspFilling.periodLattice Q) ∧
      CompactSpace.{0} (HasQuotient.Quotient.{0, 0} (Fin g → ℂ) (ComplexGeometry.CuspFilling.periodLattice Q)) ∧
        ∀ (v : Fin g → ℂ),
          ∃ n m,
            (∀ (i : Fin g),
                Membership.mem.{0, 0} (Set.Icc.{0} 0 1) (n i) ∧ Membership.mem.{0, 0} (Set.Icc.{0} 0 1) (m i)) ∧
              Eq.{1}
                ((Submodule.mkQ.{0, 0} (ComplexGeometry.CuspFilling.periodLattice Q))
                  ((ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ) (Prod.mk.{0, 0} n m)))
                ((Submodule.mkQ.{0, 0} (ComplexGeometry.CuspFilling.periodLattice Q)) v)
@ComplexGeometry.CuspFilling.filledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ)
@ComplexGeometry.CuspFilling.filledHeight_mk.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius)
  (x : ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ),
  Eq.{1}
    (↑(ComplexGeometry.CuspFilling.filledHeight.{u_1} P C ρ hρ (ComplexGeometry.CuspFilling.filledMk.{u_1} P C ρ hρ x)))
    (ComplexGeometry.toricHeight.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ↑x)
@ComplexGeometry.CuspFilling.NormalCrossings.{u_1} : {d : ℕ} →
  {X : Type u_1} → [inst : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, 0} (Fin d → ℂ) X → (X → ℂ) → Prop
@ComplexGeometry.CuspFilling.jointAction.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          LE.le.{0} ρ C.radius →
            (ε : ℝ) →
              MulAction.{0, u_1} (Multiplicative.{0} (Fin g → ℤ))
                (Prod.{u_1, 0}
                  (ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ)
                  ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)))
@ComplexGeometry.CuspFilling.JointFilled.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.jointFilledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.JointFilled.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) →
              ComplexGeometry.CuspFilling.JointFilled.{u_1} P C ρ hρ ε →
                Prod.{0, 0} ↑(Metric.ball.{0} 0 ρ) ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε))
@ComplexGeometry.CuspFilling.jointHeightParameter_mk.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius) (ε : ℝ)
  (x :
    Prod.{u_1, 0} (ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ)
      ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε))),
  Eq.{1}
    (Prod.mk.{0, 0} (↑(ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} P C ρ hρ ε ⟦x⟧).1)
      (ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} P C ρ hρ ε ⟦x⟧).2)
    (Prod.mk.{0, 0} (ComplexGeometry.toricHeight.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ↑x.1)
      x.2)
@ComplexGeometry.CuspFilling.JointOpen.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.jointOpenTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.JointOpen.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.filling_exists.{u_1} : ∀ {g : ℕ} {ι : Type u_1} [Countable.{u_1 + 1} ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
  LT.lt.{0} 0 ε →
    ∃ ρ,
      ∃ (hρ : LE.le.{0} ρ C.radius),
        LT.lt.{0} 0 ρ ∧
          LT.lt.{0} ρ C.radius ∧ Nonempty.{u_1 + 1} (ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.smooth_local_flow.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M] [T2Space.{u_2} M]
  [SecondCountableTopology.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [inst_7 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (p : M),
      ∃ U,
        IsOpen.{u_2} U ∧
          Membership.mem.{u_2, u_2} U p ∧
            ∃ ε,
              LT.lt.{0} 0 ε ∧
                ∃ Φ,
                  ContMDiffOn.{0, u_1, u_1, u_2, u_1, u_1, u_2}
                      (ModelWithCorners.prod.{0, u_1, u_1, 0, 0} (modelWithCornersSelf.{0, u_1} ℝ E)
                        (modelWithCornersSelf.{0, 0} ℝ ℝ))
                      (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) Φ
                      (SProd.sprod.{u_2, 0, u_2} U (Set.Ioo.{0} (Neg.neg.{0} ε) ε)) ∧
                    (∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          Eq.{u_2 + 1} (Φ (Prod.mk.{u_2, 0} x 0)) x ∧
                            IsMIntegralCurveOn.{u_1, u_1, u_2} (fun t => Φ (Prod.mk.{u_2, 0} x t)) V
                              (Set.Ioo.{0} (Neg.neg.{0} ε) ε)) ∧
                      ∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          ∀ (t : ℝ),
                            Membership.mem.{0, 0} (Set.Ioo.{0} (Neg.neg.{0} ε) ε) t →
                              Membership.mem.{u_2, u_2} U (Φ (Prod.mk.{u_2, 0} x t)) →
                                Eq.{u_2 + 1} (Φ (Prod.mk.{u_2, 0} (Φ (Prod.mk.{u_2, 0} x t)) (Neg.neg.{0} t))) x
@ComplexGeometry.CuspFilling.compact_continuation.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M] [T2Space.{u_2} M]
  [SecondCountableTopology.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [inst_7 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (a b : ℝ),
      LT.lt.{0} a b →
        ∀ (γ : ℝ → M),
          IsMIntegralCurveOn.{u_1, u_1, u_2} γ V (Set.Ioo.{0} a b) →
            ∀ (K : Set.{u_2} M),
              IsCompact.{u_2} K →
                Set.MapsTo.{0, u_2} γ (Set.Ioo.{0} a b) K →
                  ∃ ε,
                    LT.lt.{0} 0 ε ∧
                      ∃ γ',
                        IsMIntegralCurveOn.{u_1, u_1, u_2} γ' V (Set.Ioo.{0} a (HAdd.hAdd.{0, 0, 0} b ε)) ∧
                          Set.EqOn.{0, u_2} γ γ' (Set.Ioo.{0} a b)
NormalCrossingDeformation.Model : ℕ → Type
NormalCrossingDeformation.Family.{u_1} : (n : ℕ) →
  (M : Type u_1) →
    [inst : TopologicalSpace.{u_1} M] → [ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] → Type u_1
@NormalCrossingDeformation.TangentToBranches.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        NormalCrossingDeformation.Family.{u_1} n M →
          ((x : M) →
              TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x) →
            Prop
@NormalCrossingDeformation.relative_field.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [inst_2 :
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (r₀ r₁ : ℝ),
  LT.lt.{0} 0 r₀ →
    LT.lt.{0} r₀ r₁ →
      ∀ (Omega : Set.{0} ℂ),
        IsOpen.{0} Omega →
          0 ∉ Omega →
            (Set.ofPred.{0} fun q => LE.le.{0} r₀ (norm.{0} q) ∧ LE.le.{0} (norm.{0} q) r₁) ⊆ Omega →
              ∀
                (W :
                  (x : M) →
                    TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x),
                ContMDiffOn.{0, 0, 0, u_1, 0, 0, u_1}
                    (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                    (ModelWithCorners.tangent.{0, 0, 0}
                      (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                    (↑Top.top.{0}) (fun x => ⟨x, W x⟩)
                    (Set.preimage.{u_1, 0} (NormalCrossingDeformation.Family.height.{u_1} D) Omega) →
                  (∀ (x : M),
                      Membership.mem.{0, 0} Omega (NormalCrossingDeformation.Family.height.{u_1} D x) →
                        Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (W x)) 1) →
                    (∀ (x : M),
                        Membership.mem.{0, 0} Omega (NormalCrossingDeformation.Family.height.{u_1} D x) →
                          Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (W x)) 0) →
                      ∃ V,
                        (ContMDiff.{0, 0, 0, u_1, 0, 0, u_1}
                            (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                            (ModelWithCorners.tangent.{0, 0, 0}
                              (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                            ↑Top.top.{0} fun x => ⟨x, V x⟩) ∧
                          (∀ (x : M),
                              Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (V x)) 1) ∧
                            (∀ (x : M),
                                Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (V x)) 0) ∧
                              NormalCrossingDeformation.TangentToBranches.{u_1} D V ∧
                                ∃ U,
                                  IsOpen.{0} U ∧
                                    (Set.ofPred.{0} fun q => LE.le.{0} r₀ (norm.{0} q) ∧ LE.le.{0} (norm.{0} q) r₁) ⊆
                                        U ∧
                                      U ⊆ Omega ∧
                                        ∀ (x : M),
                                          Membership.mem.{0, 0} U (NormalCrossingDeformation.Family.height.{u_1} D x) →
                                            Eq.{1} (V x) (W x)
@NormalCrossingDeformation.Fibre.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        NormalCrossingDeformation.Family.{u_1} n M → ℝ → Type u_1
@NormalCrossingDeformation.fibreChart.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        (D : NormalCrossingDeformation.Family.{u_1} n M) →
          (a : ℝ) →
            NormalCrossingDeformation.Fibre.{u_1} D a →
              OpenPartialHomeomorph.{u_1, 0} (NormalCrossingDeformation.Fibre.{u_1} D a) (Fin n → ℂ)
@NormalCrossingDeformation.fibreChartedSpace.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        (D : NormalCrossingDeformation.Family.{u_1} n M) →
          (a : ℝ) → ChartedSpace.{0, u_1} (Fin n → ℂ) (NormalCrossingDeformation.Fibre.{u_1} D a)
@NormalCrossingDeformation.fibre_manifold.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ),
  IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (Fin n → ℂ)) (↑Top.top.{0})
    (NormalCrossingDeformation.Fibre.{u_1} D a)
@NormalCrossingDeformation.endpoint_transport.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [inst_2 :
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (J : Set.{0} ℝ),
  IsOpen.{0} J →
    Set.Icc.{0} 0 1 ⊆ J →
      Set.range.{0, u_1 + 1} (NormalCrossingDeformation.Family.parameter.{u_1} D) ⊆ J →
        ∀ (rho : ℝ),
          LT.lt.{0} 0 rho →
            (∀ (x : M), LT.lt.{0} (norm.{0} (NormalCrossingDeformation.Family.height.{u_1} D x)) rho) →
              (∀ (K : Set.{0} ℂ),
                  IsCompact.{0} K →
                    K ⊆ Metric.ball.{0} 0 rho →
                      IsCompact.{u_1}
                        (Set.ofPred.{u_1} fun x =>
                          Membership.mem.{0, 0} (Set.Icc.{0} 0 1)
                              (NormalCrossingDeformation.Family.parameter.{u_1} D x) ∧
                            Membership.mem.{0, 0} K (NormalCrossingDeformation.Family.height.{u_1} D x))) →
                ∀
                  (V :
                    (x : M) →
                      TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                        x),
                  (ContMDiff.{0, 0, 0, u_1, 0, 0, u_1}
                      (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                      (ModelWithCorners.tangent.{0, 0, 0}
                        (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                      ↑Top.top.{0} fun x => ⟨x, V x⟩) →
                    (∀ (x : M), Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (V x)) 1) →
                      (∀ (x : M), Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (V x)) 0) →
                        NormalCrossingDeformation.TangentToBranches.{u_1} D V →
                          ∀
                            (W :
                              (x : M) →
                                TangentSpace.{0, 0, 0, u_1}
                                  (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x)
                            (A : Set.{0} ℂ),
                            (∀ (x : M),
                                Membership.mem.{0, 0} A (NormalCrossingDeformation.Family.height.{u_1} D x) →
                                  Eq.{1} (V x) (W x)) →
                              ∃ F,
                                (∀ (x : NormalCrossingDeformation.Fibre.{u_1} D 0),
                                    Eq.{1} (NormalCrossingDeformation.Family.height.{u_1} D ↑(F x))
                                      (NormalCrossingDeformation.Family.height.{u_1} D ↑x)) ∧
                                  ∀ (x : NormalCrossingDeformation.Fibre.{u_1} D 0),
                                    ∃ g,
                                      Eq.{u_1 + 1} (g 0) ↑x ∧
                                        Eq.{u_1 + 1} (g 1) ↑(F x) ∧
                                          IsMIntegralCurveOn.{0, 0, u_1} g V (Set.Icc.{0} 0 1) ∧
                                            (∀ (t : ℝ),
                                                Membership.mem.{0, 0} (Set.Icc.{0} 0 1) t →
                                                  Eq.{1} (NormalCrossingDeformation.Family.parameter.{u_1} D (g t)) t ∧
                                                    Eq.{1} (NormalCrossingDeformation.Family.height.{u_1} D (g t))
                                                      (NormalCrossingDeformation.Family.height.{u_1} D ↑x)) ∧
                                              (Membership.mem.{0, 0} A
                                                    (NormalCrossingDeformation.Family.height.{u_1} D ↑x) →
                                                  IsMIntegralCurveOn.{0, 0, u_1} g W (Set.Icc.{0} 0 1)) ∧
                                                ∀ (y : M) (i : Fin n),
                                                  Membership.mem.{0, 0}
                                                      (NormalCrossingDeformation.Family.coordinates.{u_1} D y) i →
                                                    ∀ (a : ℝ),
                                                      Membership.mem.{0, 0} (Set.Icc.{0} 0 1) a →
                                                        ∀ (b : ℝ),
                                                          Membership.mem.{0, 0} (Set.Icc.{0} 0 1) b →
                                                            Set.MapsTo.{0, u_1} g (Set.uIcc.{0} a b)
                                                                (PartialEquiv.source.{u_1, 0}
                                                                  (PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                      u_1, 0}
                                                                    (NormalCrossingDeformation.Family.charts.{u_1} D
                                                                      y))) →
                                                              (Eq.{1}
                                                                  ((↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                              u_1, 0}
                                                                            (NormalCrossingDeformation.Family.charts.{u_1}
                                                                              D y))
                                                                        (g a)).1
                                                                    i)
                                                                  0 ↔
                                                                Eq.{1}
                                                                  ((↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                              u_1, 0}
                                                                            (NormalCrossingDeformation.Family.charts.{u_1}
                                                                              D y))
                                                                        (g b)).1
                                                                    i)
                                                                  0)
@FlowConstruction.exists_smooth_local_flow.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M]
  [inst_4 : ChartedSpace.{u_1, u_2} E M]
  [inst_5 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M] [T2Space.{u_2} M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (p : M),
      ∃ U,
        IsOpen.{u_2} U ∧
          Membership.mem.{u_2, u_2} U p ∧
            ∃ e,
              LT.lt.{0} 0 e ∧
                ∃ F,
                  ContMDiffOn.{0, u_1, u_1, u_2, u_1, u_1, u_2}
                      (ModelWithCorners.prod.{0, u_1, u_1, 0, 0} (modelWithCornersSelf.{0, u_1} ℝ E)
                        (modelWithCornersSelf.{0, 0} ℝ ℝ))
                      (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) F
                      (SProd.sprod.{u_2, 0, u_2} U (Set.Ioo.{0} (Neg.neg.{0} e) e)) ∧
                    (∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          Eq.{u_2 + 1} (F (Prod.mk.{u_2, 0} x 0)) x ∧
                            IsMIntegralCurveOn.{u_1, u_1, u_2} (fun t => F (Prod.mk.{u_2, 0} x t)) V
                              (Set.Ioo.{0} (Neg.neg.{0} e) e)) ∧
                      (∀ (x : M),
                          Membership.mem.{u_2, u_2} U x →
                            ∀ (g : ℝ → M),
                              Eq.{u_2 + 1} (g 0) x →
                                IsMIntegralCurveOn.{u_1, u_1, u_2} g V (Set.Ioo.{0} (Neg.neg.{0} e) e) →
                                  Set.EqOn.{0, u_2} g (fun t => F (Prod.mk.{u_2, 0} x t))
                                    (Set.Ioo.{0} (Neg.neg.{0} e) e)) ∧
                        ∀ (x : M),
                          Membership.mem.{u_2, u_2} U x →
                            ∀ (t : ℝ),
                              Membership.mem.{0, 0} (Set.Ioo.{0} (Neg.neg.{0} e) e) t →
                                Membership.mem.{u_2, u_2} U (F (Prod.mk.{u_2, 0} x t)) →
                                  Eq.{u_2 + 1} (F (Prod.mk.{u_2, 0} (F (Prod.mk.{u_2, 0} x t)) (Neg.neg.{0} t))) x
@FlowConstruction.compact_trajectory_continuation.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M]
  [inst_4 : ChartedSpace.{u_1, u_2} E M]
  [inst_5 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M] [T2Space.{u_2} M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (a b : ℝ),
      LT.lt.{0} a b →
        ∀ (g : ℝ → M),
          IsMIntegralCurveOn.{u_1, u_1, u_2} g V (Set.Ico.{0} a b) →
            ∀ (K : Set.{u_2} M),
              IsCompact.{u_2} K →
                Set.MapsTo.{0, u_2} g (Set.Ico.{0} a b) K →
                  ∃ e,
                    LT.lt.{0} 0 e ∧
                      ∃ g',
                        IsMIntegralCurveOn.{u_1, u_1, u_2} g' V (Set.Ico.{0} a (HAdd.hAdd.{0, 0, 0} b e)) ∧
                          Set.EqOn.{0, u_2} g' g (Set.Ico.{0} a b)
```
### Checked constructions and incomplete boundary (third seat)
**N20 is not implemented in the library.** This is a receipt checkpoint, not the
C5-N20 green boundary. No new theorem `relative_filled_deformation` is exported,
and there is no N20 closure line. No new mathematical return or supplier wait was
established; the unfinished steps below are proof obligations, not evidence that
the frozen statement is false. N21 was neither continued nor copied.
The complete checked material is preserved in `N20-PREFIX.md`, including a patch
against `08ebbd57`, the two scratch modules, their hashes, and their final stdout.
It can be reconstructed from this branch alone. Applying the archived patch to
fresh copies of the two baseline source files reproduced both checked files
byte-for-byte. Exact copies and additional logs
remain in `/home/goblin/seats/stage6-complex-C5-3/scratch/checked/`; the manifest is
`SHA256SUMS`. Other files outside `checked/` are experiments or intermediate
versions, and should not replace these authoritative copies.
The mathematical sources in the final tree equal `08ebbd57`. Before restoring
those sources, the following constructions were checked:
- The supplier patch factors the existing open-covering and product-chart proofs
  in `Filling.lean`. For arbitrary `A : FillingData`, `A.free` and
  `A.proper_action` supply a canonical smooth quotient structure and a local
  diffeomorphic projection from the tube times the open parameter interval.
  It uses no compatibility assertion about `A.joint_charts`. Focused check:
  `Build completed successfully (8768 jobs).`
- The patch to `Uniformization.lean` derives local biholomorphicity of
  `denseTorusPoint` from its existing inverse and holomorphicity proofs.
  Focused check: `Build completed successfully (8769 jobs).`
- `RelativeWorking.lean` (636 lines) proves a smooth vanishing-order comparison,
  and hence preservation of the exact integer in `CrossingAt`; constructs the
  canonical K5 family; identifies its fibres with the actual filled quotients;
  proves both directions smooth for the exact `A.atlas a`; transfers properness
  on height-compact sets; and applies K5 `endpoint_transport` conditionally on
  the required field. Its `descend_field` proves smooth descent of an invariant
  tangent field through a surjective local diffeomorphism. Final scratch check:
  exit 0, no errors or warnings, nine axiom lines in the allowed set. An earlier
  shorter prefix also passed its focused module build (8792 jobs); that shorter
  file is not the authoritative continuation source.
- `AnnularField.lean` (271 lines) proves smoothness of the inverse logarithmic
  displacement matrix and the explicit torus velocity; verifies its value along
  real period points; proves the derivative of those points with respect to the
  parameter; and proves covariance of the finite torus transport under the
  parameter-dependent lattice action. Final scratch check: exit 0, no errors or
  warnings, four axiom lines in the allowed set.
The frozen `CrossingAt` and `realPeriodPoint` declaration binders in the checked
prefix were compared textually with the N20 ledger, modulo whitespace, and match.
There is no completed main theorem to compare. All thirteen scratch axiom probes
use only `propext`, `Classical.choice`, and `Quot.sound` (including universe
instances). The supplier patch and scratch modules contain no proof stand-ins.
The conditional hypotheses of `endpoint_comparison` are explicitly still to be
proved; they are not a replacement N20 contract or a new placeholder register.
### Continuation for a fresh N20 agent
Extract the named blocks in `N20-PREFIX.md` to the new seat's permitted scratch.
Apply the supplier patch with `git apply --unidiff-zero`, then build
`Lib.Geometry.Complex.Cusp.Uniformization` through that seat's wrapper and check
both scratch modules sequentially. The patch preserves all original public
supplier declarations. Combine the checked modules only after reconciling their
local namespaces, imports and scoped matrix norm instance.
The explicit torus construction is as follows. Write `q` for the nonzero height,
`u` for the torus coordinates, and `a` for the parameter. The checked
`varyingDrift` is
```text
M_a(q) = -log |q| B + 2π a Im C(q),
c_a(u,q) = M_a(q)⁻¹ log |u|,
du/da = -2π i u · C(q)c_a(u,q),   dq/da = 0.
```
At the ledger's real period point, `annularCoordinate_realCover` gives `c_a = -m`,
and `realCover_derivative` gives exactly the prescribed parameter derivative.
`toricTransport` is the finite formula
```text
u_b = u_a · exp(-2π i (b-a) C(q)c_a(u_a,q)).
```
`toricTransport_covariant` proves compatibility with the toric lattice actions
at `a` and `b`. The sign agrees with the existing `cusp_smul_eq`: the cusp toric
action has the opposite label from the corrected tube action. Do not change that
sign. The matrix is invertible by `cuspDrift_unit` applied to `restrictedPeriods`,
so no additional uniform-radius assumption was introduced.
The remaining steps are:
1. Transfer the torus velocity to the open torus cover times the open parameter
   interval, then descend it to the punctured canonical joint manifold. The
   checked generic `descend_field` and finite transport covariance are available;
   the application proving equality of tangent-map images has not been written.
   Equivalently, descend the finite transport and differentiate it. Its local
   smoothness must be proved, not inferred from topological descent alone.
2. Prove `dp(W)=1`, `dh(W)=0`, and the explicit real-period curve equation on the
   punctured joint manifold. Extend the field arbitrarily away from that open
   subset and apply K5 `relative_field` with `Omega = {0}ᶜ` and the prescribed
   annulus. Only the punctured restriction is required to be smooth at this step.
3. Feed the resulting global field into checked `endpoint_comparison` and prove
   the last real-period clause using integral-curve uniqueness. K5 returns
   integral curves on **`Icc 0 1`**; the public manifold uniqueness lemma found at
   this head is for **open** intervals. A closed-interval/local uniqueness argument
   is still needed. Do not apply the open-interval lemma at the endpoint without
   supplying this argument.
4. Finish the exact frozen theorem, remove unused helpers/imports, compare all
   binders textually, register the module and axiom probes, run focused and full
   checks plus the N20 closure, update progress, and commit the complete boundary.
The existing private `toricHeight_dense`, `exists_dense`, `dense_injective`, and
`cusp_smul_eq` in `Uniformization.lean` may need narrow public wrappers for the
first step. Reuse their proofs rather than reproducing them. No such additional
wrappers have been implemented here. In the fibre comparison, qualify
`NormalCrossingDeformation.fibreChart` to avoid the unrelated complex-geometric
name, and retain the explicit choices of charted-space instances.
### For the ledger (third seat)
No ledger change is requested by this receipt. If the checked supplier patch is
adopted as part of the completed N20 proof, the new public helpers another file
uses are:
- `ComplexGeometry.CuspFilling.jointProjection`
- `ComplexGeometry.CuspFilling.FillingData.coherent_joint`
- `ComplexGeometry.CuspFilling.denseTorusPoint_localBiholomorphic`
Their verbatim types are printed in `N20-PREFIX.md`. All other non-frozen helpers
in the two scratch modules are private. These three names are proposed exports
in the archived patch only; they are absent from the final production tree.
### For the owner (third seat)
The arbitrary-joint-atlas issue is resolved in checked material. The remaining
annular descent and endpoint argument prevent completion of N20 in this seat.
No Stage 1–5 return is asserted, and no owning-stage decision or missing supplier
has been identified. This receipt does not adjudicate the earlier N16 return or
any later coordinated amendments outside N20. N21 stays retired under the scope
instruction.
### Baseline comprehensive gate (third seat)
The mathematical sources equal `08ebbd57c28d2b066133972572b6c00aaa2ee8b3`.
These are baseline and receipt checks, not a completed N20 boundary gate.
All commands used the third seat's guarded wrapper and required GIT_CONFIG
triple, one Lean/Lake process at a time. No shared package change, merge, rebase,
or push occurred.
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10135 jobs).` Exit 0.
- `lake.sh build Solution S6Shortcuts S6 Challenge`:
  `Build completed successfully (9730 jobs).` Exit 0.
- Axiom scan: 8933 dependency-on-axioms lines in the comprehensive log and one in
  the chain log, all within `[propext, Classical.choice, Quot.sound]`.
  The comprehensive log also contains 42 probes with no axioms. The thirteen
  archived scratch probes were checked separately and use the same allowed set.
- `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Import-isolation matches: Lib 0, Shared 0, Center 0. Hopf changes: 0.
- Tracked Lean-source diff from `08ebbd57`: empty. The new archived material has
  no proof stand-ins; its frozen definition binders match textually.
- Archive round-trip, source reconstruction, patch applicability and whitespace
  checks pass. `git diff --check 08ebbd57 HEAD` is the final commit-range check.
Both native closure invocations exited 0, importing `W4W1.NativeCircuit`:
```text
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
```
`relative_filled_deformation`: **absent; no closure line available**. No closure
count was run on an absent name. Its exact boundary remains open, with no new
return or supplier wait. The next mathematical work is smooth annular descent
and the prescribed endpoint equality, as detailed above. N21 remains retired.
Logs: `/home/goblin/seats/stage6-complex-C5-3/scratch/gate-comprehensive.log`,
`gate-chain.log`, `closure-hopf.log`, `closure-lcp.log`.
Model and effort: codex (xhigh). Emotional state: +60 — steady, with the unfinished
proof obligations explicitly separated from the checked constructions.
## Resumed 2026-10-29 (fourth seat: N20)
Model: Claude Opus 5.5, effort high. Branch `seat/stage6-complex-C5-4` from `f627782d`
(= `47912cd6` plus the two receipt/progress checkpoints `08ebbd57`, `f627782d`; `git diff
47912cd6 f627782d` touches only `Lib/reports/complex-C5/*`). Scope: C5-N20 only; N21 stays
retired (C08 §3), N16 and the blocked nodes untouched.
### Contract check
- `.before` ledger (`/home/goblin/seats/recert-downstream-C3-K6-amend/…LEDGER.md.before`):
  SHA-256 `e2d5b6667cdbdf61d8b8316a2291efccb79538160c89c4370951879becb9aede` (the reviewed hash).
- Current ledger (`/home/goblin/s6-notes/S6-W1-W4/…LEDGER.md`): SHA-256
  `d13bf2910d9c722a316334baf2e0b637044a4c32faac66f4ab2643d0ff7c49ce`.
- N20 record (`### N20` to `### N21`): `.before` `dcf92cae97467b9f1dc0d56090bf7a178327f06c7a36af81fcdac3f6d6376554`,
  current `dcb9ca5404e7cc201c244178d9b1c689bcf3ab8d517d19b4cc36c419fbef97fe`. **Not byte-identical**:
  the only differences are the two textbook line references (`T P027, lines 292–297` → `300–305`,
  `T P008a, lines 111–122` → `115–126`), in the `source:` line and in the "full decomposition
  coordinate" paragraph (the textbook was renumbered: P027 now starts at line 300). Signature,
  representation, dependencies, outputs and focused check are byte-identical; the §4 `## N20` block
  is byte-identical. This is the difference the third seat recorded; I treated it as non-contract
  and proceeded (flagged for the coordinator).
- Frozen signatures compared textually (whitespace-normalized; `by sorry` placeholders replaced by
  their proofs `by constructor <;> linarith` resp. the `ToricOpen` membership): `CrossingAt`,
  `realPeriodPoint`, `relative_filled_deformation` all equal. No binder is forced by a body.
### C5-N20 — Relative filled deformation at common height
Commit `e4d5133b` (one boundary commit). Outputs (`Lib/Geometry/Complex/Cusp/RelativeDeformation.lean`,
namespace `ComplexGeometry.CuspFilling`): `CrossingAt`, `realPeriodPoint`,
`relative_filled_deformation`. Registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`.
Proof. The canonical smooth joint quotient of the tube × open parameter interval is built from the
given filling (`FillingData.coherent_joint`; third-seat material, adopted), its fibres are the
filled quotients with the given atlases (`filledFibreHomeomorph_smooth`), `endpoint_comparison`
wraps K5 `endpoint_transport`. New in this seat:
- the annular velocity `annularVelocity` (third seat) on the open set of dense-torus coordinates ×
  parameter in `((Fin g → ℂ) × ℂ) × ℝ`, mapped to the joint quotient by `torusProjection`, which is
  smooth there (`torusProjection_smooth`) and has smooth local sections (`torusProjection_section`,
  from the local inverses of `jointProjection` and of the dense-torus local biholomorphism);
- invariance: two coordinate points with the same image differ by the corrected action
  `torusDeck` (`torusProjection_eq`, via `correctedAction_dense_formula` and `dense_injective`);
  the velocity is `torusDeck`-equivariant (`torusDeck_velocity`: differentiate the covariance of the
  finite transport, third seat's `toricTransport_covariant`, at `b = a`);
- `descend_on`: an invariant field on an open subset of a vector space descends through a map with
  smooth local sections to a smooth field on the image; `annular_field`: on `{h ≠ 0}` the descended
  field `W` is smooth with `dp(W) = 1`, `dh(W) = 0`;
- K5 `relative_field` with `Omega = {q ≠ 0}` extends `W` from a neighbourhood `U` of the annulus;
- `curve_eq_one`: an integral curve on `[0,1]` (what K5 returns) and one on an open interval around
  `[0,1]`, agreeing at `0`, agree at `1` (two-sided derivative at `0` by gluing, open-interval
  uniqueness on `(-η,1)`, continuity at `1`);
- the explicit curve `a ↦ torusProjection (realCoverPoint a ζ n m)` is an integral curve of `W`, hence
  of `V`, on `(-ε, 1+ε)`; so `D (realPeriodPoint 0 ζ n m) = realPeriodPoint 1 ζ n m`.
Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.RelativeDeformation` —
`Build completed successfully (8793 jobs).`, no warning in the new module. Axioms:
```text
'ComplexGeometry.CuspFilling.CrossingAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexGeometry.CuspFilling.realPeriodPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexGeometry.CuspFilling.relative_filled_deformation' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The six new public helpers below have the same axiom line.
### Actual supplier signatures (fourth seat)
57 `#check @` lines (the 38 interface/prerequisite names of the N20 record and 19 K5/C5 suppliers
the proof uses), all resolve: `SUPPLIER-SIGNATURES.md`, section "Resumed 2026-10-29 (fourth seat:
N20)". No supplier/API mismatch.
### Returns and supplier waits (fourth seat)
None.
### Final check (fourth seat)
At `e4d5133b`, wrapper `/home/goblin/seats/stage6-complex-C5-4/lake.sh`, one build at a time, no
package change:
  `Build completed successfully (10136 jobs).` (baseline 10135 + the new module). 8942
  dependency-on-axioms lines, all within `[propext, Classical.choice, Quot.sound]` (baseline 8933 +
  9 new probes); 42 probes without axioms; no `sorry` warning.
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge` — `Build completed successfully (9731 jobs).`
- Isolation: files in `Lib` importing `Shared|Hopf|Center|W4W1`: 0; `Shared` importing
  `Hopf|Center`: 0; `Center` importing `Hopf`: 0; `Hopf/` changes: 0.
- `git diff --check f627782d HEAD` — clean. No `sorry`/`axiom`/`opaque`/`native_decide`/
  `maxHeartbeats` in the changed Lean files.
Closure lines (`scripts/closure_count.lean`):
```text
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
closure of ComplexGeometry.CuspFilling.relative_filled_deformation: 68283 constants, 0 from modules with prefix Hopf
closure of ComplexGeometry.CuspFilling.relative_filled_deformation: 68283 constants, 0 from modules with prefix Shared.Proof.LCP
```
The native closure is unchanged (N20 has no consumer at this head: N22 waits on the N16 return).
### For the ledger (fourth seat)
- New public helpers consumed by `RelativeDeformation.lean` (probed in the audit):
  `ComplexGeometry.CuspFilling.jointProjection`, `FillingData.coherent_joint` (`Filling.lean`, new;
  the private joint-chart constructions are factored through `openMk_covering_of_action`,
  `jointChartsOfCovering`, `joint_product_charts_of_covering`, original private names kept);
  `denseTorusPoint_localBiholomorphic` (`Uniformization.lean`, new), `toricHeight_dense`,
  `exists_dense`, `dense_injective` (`Uniformization.lean`, previously private, now public). All other
  helpers of the new file are private.
- Import added to the recorded list: `Lib.Geometry.Manifold.Flow.NormalCrossingDeformation` (K5
  `relative_field`, `endpoint_transport`, `Family`, `Fibre`). The recorded imports
  `Lib.Geometry.Manifold.Flow.SmoothDependence` and `Mathlib.Geometry.Manifold.PartitionOfUnity`
  are kept as recorded; they are implied by the others (the file compiles without them).
- Recorded hypothesis not needed by the proof (signature kept): `hs : s < ρ`.
- The N20 record's textbook line references differ between the `.before` and current ledgers (see
  "Contract check").
### For the owner (fourth seat)
N20 is proved as recorded. Nothing to decide.
Emotional state: +85 — the descent went through cleanly once the field lived on a vector space.

## Resumed 2026-10-29 (fifth seat: the common-height tail)

Model: Claude Opus 5.5, effort high. Branch `seat/stage6-complex-C5-5` from `75971594`
(`git rev-parse HEAD` at start: `75971594d0c71d9e7ab147e9003997bebbdb5311`).
Contract: the amended frozen ledger, SHA-256
`ff88318c0bac4f27bab41acfcceed66787c8d26ef539419e9d45af4ddb1db0ca` (verified by `sha256sum`
before editing); textbook `06eff901a09acee9cb9380d87cc6efef4842d6cb32d16392e9431150f51302e1`,
decomposition `b0740c7fe8e6847454310ccadd5852556a597f51c811bf04b60b8d4196e89978` (both verified).
Scope: N16a → N16 → N21a → N21b → N21c → N21d → N22 → N24 → N28 → N31 → N32 → N33-application →
N38 → N39.

### Retired old N21 moved to `Unused/`

The branch `seat/stage6-complex-C5-2` (head `08ebbd57`) carries no Lean source: its two commits
over `47912cd6` change only `COMPLEX-C5-STAGE6.md` and `PROGRESS.md`. Its proved material lives in
the second seat's checked scratch `/home/goblin/seats/stage6-complex-C5-2/scratch/` (hashes in its
`SHA256SUMS`, axiom outputs in the `.out` files). Moved verbatim (declarations, proofs, docstrings,
options unchanged; a license header, a module docstring and, where the scratch file had none,
in-file `#print axioms` probes added):

| scratch file (SHA-256) | module |
|---|---|
| `GlobalRadial.lean` (`a0eec91a…`) | `Unused.Geometry.Complex.Cusp.RadialField` |
| `MetricPrefix.lean` (`9a99da49…`) | `Unused.Geometry.Manifold.VectorBundle.PositiveMetric` |
| `TruncatedMetric.lean` (`033e4d3e…`) | `Unused.Topology.MetricSpace.TruncatedMetric` |
| `TransportCore.lean` (`5e487d9c…`) | `Unused.Geometry.Manifold.Flow.RadialTransport` |

(`RadialPrefix.lean`, `OpenGluing.lean` and `GlobalRadialSuffix.txt` are the inputs `compose.py`
concatenates into `GlobalRadial.lean`, so they are contained in the first module;
`SupplierCheck.lean` is a `#check` list, not a proof.) Of the three retired names:
`radialChange` existed (public, in `GlobalRadial.lean`) and moved; `normal_crossing_radial_lift`
and `normal_crossing_radial_lift_prescribed` did not exist anywhere (never stated in Lean). Nothing
of old N21 had landed. All four modules are registered in `Unused.lean` (probe
`#print axioms ComplexGeometry.CuspFilling.radialChange`); every in-file probe is within
`[propext, Classical.choice, Quot.sound]`. `lake build Unused`: 9443 jobs, success, no warning in
the four modules.

(Added 2026-10-30.) `Unused/Geometry/Manifold/VectorBundle/PositiveMetric.lean:23–24` carries
`set_option synthInstance.maxHeartbeats 100000 in` / `set_option maxHeartbeats 600000 in`, verbatim
from `MetricPrefix.lean` (options are part of the verbatim move under the Unused rule); the final
check's "no `maxHeartbeats`" reading refers to the production files only.

### Actual supplier signatures (fifth seat)

318 declaration names (all `dependencies` fields of the fourteen nodes in scope, minus their own
outputs, plus K5 `relative_field`/`endpoint_transport` and the N20 outputs and helpers
`jointProjection`, `FillingData.coherent_joint`, `denseTorusPoint_localBiholomorphic`) resolve at
`75971594`; the 26 node identifiers `N03` … `N38` listed in the records' source-edge fields are not
declarations and were wrongly included in the probe, where they fail (corrected 2026-10-30; the
probe's 344 `#check` lines were 318 declarations + 26 node identifiers); their
verbatim types are in `SUPPLIER-SIGNATURES.md`, section "Fifth seat (2026-10-29)". No missing
supplier. Finding: `Center.lean` listed six landed modules (`CuspTopology`, `NaturalCusp`,
`CuspIntegralPlane`, `CuspBase`, `ClosedCuspEnd`, `CuspObstruction`) inside its module docstring, so
`lake build Center` did not build them (the audit imports them directly). Fixed with the N16a commit:
the six lines moved into the import block, unchanged.

### C5-N16a — Horoball representatives of the native end

- Destination: new `Center/Native/Complex/CuspAttachment.lean` (legacy; imports as recorded:
  `Center.Native.ClosedCenterData`, `Center.Native.Complex.Marking`).
- Outputs (verbatim signatures and recorded proof bodies): `nativeEndOpen`, `nativeEndOpen_exists_rep`,
  `nativeEndOpen_mk_mem`, `cuspExponential_norm_lt`.
- Focused check: `lake.sh build Center.Native.Complex.CuspAttachment` — `Build completed successfully
  (9064 jobs).` No warning in the module. `lake.sh build Center Center.Proof.AxiomAudit` — 9753 jobs.
- Axioms: all 4 within `[propext, Classical.choice, Quot.sound]`.

### C5-N16 — The native corrected analytic attachment

- Destination: `Center/Native/Complex/CuspAttachment.lean` (appended after N16a; imports exactly the
  recorded production imports). All recorded signatures verbatim (`NativeAttachment` with its 13
  fields, `NativeCompletion`, `nativeCompletionTopology`, `completionProjection` verbatim bodies;
  `completionAtlas`, `completionAtlas_spec`, `native_attachment_exists` proved).
- Construction:
  - `nativePeriodicFan`: the native fan as a `PeriodicFan 2` with block `B₀` and shears
    `nativeFanShears` (definitional fields); cover, local finiteness (unit boxes of the
    triangles), purity (each cone is a face of its full triangle cone, which has dimension 3 by
    linear independence of the rays) and finiteness modulo translations (faces of the two
    triangles at the origin).
  - `nativeCorrection`: the correction `-C(q)` (`nativeToricCorrection`) on a disc `r ≤` the cusp
    radius; its units `exp(2πi·1·(-C)m)` are the native units `cuspUnit` (`units_eq`), so the
    native filled action is the corrected action at parameter one (`action_eq`).
  - `nativeFilling`: from a `FillingData` (N07 `filling_exists`), the quotient at parameter one
    is a `C5CorrectedFilling` (`Space := Filled …`, atlas `A.atlas 1`, height `filledHeight`);
    every point has a chart in which the height is the product of all coordinates (maximal
    toric chart through a local inverse of the quotient map); the action is properly
    discontinuous (slice of the joint action); the punctured part is the part `‖q‖ < ρ` of the
    corrected cusp quotient: N08 `punctured_uniformization`, `cuspExponentiation`, and the
    restriction of the cusp toric quotient of radius `ρ` (monodromy `-B₀`, correction `-(-C)`)
    into that of the cusp radius (relabelling `ℓ ↦ -ℓ`), with the dense-torus formula
    `nativeFilling_punctured`.
  - The end: `nativeEnd_identification` patches the landed annular identifications
    `nativeHolomorphicCuspIdentification` (horocyclic radius `1/2`, annuli `(r/2, (r+δ)/2)`)
    to a biholomorphism of `nativeEndOpen δ` onto `‖q‖ < exp (-2π/δ)`, with the recorded
    exponential formula on horoball representatives.
  - Base: the cusp chart of `compactBase_compatibility`; `projection := chart⁻¹ ∘ height`; the
    radius is chosen below `exp (-2π T)` for a height `T ≥ 1` beyond which the chart is the cusp
    exponential, so `δ = -2π / log ρ < 1` and `ρ = exp (-2π/δ)` (`common_radius`).
  - Completion: for an arbitrary `A`, the gluing `ComplexManifold.glueAtlas` of the open-center
    atlas and the filling atlas in the model `ℓ²(3)` (`changeModelAtlas`), the overlap condition
    from `A.holomorphic`; Hausdorff by separating with the two projections (`A.projection_zero`,
    `A.over_base`), the projection holomorphic by `holomorphic_glue_lift`. N15
    `holomorphic_attachment` is not used: its chart hypothesis `U = pX⁻¹(e.source)` is not
    available for an arbitrary `A.radius`; its gluing part is reproduced directly from the Lib
    gluing API.
- Unrecorded public helpers (consumed by N22 and later): `nativePeriodicFan` (+`_fan`,
  `_heightOne`, `_block`, `_shears`), `nativeCorrection`, `nativeFilling`,
  `nativeFilling_punctured`, `cuspChart`, `cuspChart_spec`, `cuspChartHeight`,
  `cuspChartHeight_spec`, `one_le_cuspChartHeight`, `attachmentRadius`, `attachmentRadius_spec`,
  `attachmentFilling`, `nativeAttachmentOf` (namespace `Center.Native.Complex.CuspFilling`).
  Made public in landed files to avoid duplicates (statements unchanged, docstrings added):
  `Center.Native.Complex.{nativeRealRay, nativeRayCone, nativeRayCone_faceCone, nativeRayPair,
  nativeRayDual_pair, nativeRayCone_isFace, nativeRayCone_shear}` (`Fan.lean`) and
  `ComplexGeometry.CuspFilling.{tubeChart, tubeChart_source, tubeChart_holomorphic}`
  (`Filling.lean`). All probed in the audits.
- Focused check: `lake.sh build Center.Native.Complex.CuspAttachment` — `Build completed
  successfully (9115 jobs).` No warning in the module. Comprehensive build
  `Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` — 10181 jobs; all 9867
  axiom lines within `[propext, Classical.choice, Quot.sound]`.

### C5-N21a — Supported scalar interval homeomorphism

- Destination: new `Lib/Topology/Collar/Scalar.lean` (legacy; recorded Mathlib imports only).
- Output: `Collar.supported_scalar_homeomorph`, verbatim. Witness: the piecewise extension `φ` on
  `(0, a]`, affine from `(a, φ a)` to `(b, b)`, identity beyond `b`; strictly increasing and onto
  `(0, 1)` (intermediate values of `φ` on `[ε, a]` with `φ ε` below the target, by the limit at
  zero), hence an order isomorphism, hence a homeomorphism.
- Focused check: `lake.sh build Lib.Topology.Collar.Scalar` — `Build completed successfully (1559 jobs).`
  `lake.sh build Lib Lib.AxiomAudit` — 9703 jobs. Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N21b — Supported regluing

- Destination: appended to `Lib/Topology/Gluing/DiagramComparison.lean` (namespace `Collar`, a new
  `noncomputable section`), which now imports `Lib.Topology.Collar.Extension` (recorded import;
  no cycle: that file imports Mathlib only).
- Output: `Collar.supported_regluing`, verbatim with the recorded proof body (landed
  `Collar.extendHomeomorph`/`Glue.diagramHomeomorph`, no duplicate).
- Focused check: `lake.sh build Lib.Topology.Gluing.DiagramComparison` — `Build completed
  successfully (1403 jobs).` Comprehensive build — 10182 jobs, all axiom lines within the allowed
  set. Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N21c — Native exponential collar and restricted atlas

- Destination: new `Center/Native/Complex/CommonHeightCollar.lean` (legacy; the recorded imports).
- Outputs (13, verbatim): `commonHeightRadius`, `commonHeightRadius_pos`, `commonHeightRadius_lt_one`,
  `commonHeightRadius_strictMono`, `commonHeightRadius_inv_limit`, `commonHeightCollarRadius`,
  `commonHeightScalar_exists`, `commonHeightAnnularCollar`, `commonHeightAnnularCollar_norm`,
  `commonHeightAnnularCollar_mem`, `commonHeightAnnularCollar_height`,
  `commonHeightAnnularComparison_mem`, `naturalFilledAtlas`.
- Proofs: `commonHeightScalar_exists` applies N21a to `F(r) = exp (-2π/r)` with `F(a) < a < b`
  (private `commonHeightRadius_lt_self`, from `exp x ≥ 1 + x`); the height identity is
  `capHeight_collar_mk` with `log F(r) = -2π/r`; `commonHeightAnnularComparison_mem` reads off the
  corrected radius `-2π/log‖q‖ ∈ (inner, outer)` of a point of `CorrectedAnnulus` (`R = 1/2`).
- Focused check: `lake.sh build Center.Native.Complex.CommonHeightCollar` — `Build completed
  successfully (9111 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9760 jobs. No warning
  in the module. Axioms: all 13 within `[propext, Classical.choice, Quot.sound]`.

### C5-N21d — Native supported regluing and exact height

- Destination: new `Center/Native/Complex/CommonHeightRegluing.lean` (legacy; the recorded imports).
- Outputs (verbatim, with the recorded proof bodies): `native_regluing`, `parameter_identity`,
  `collar_common_height`.
- Focused check: `lake.sh build Center.Native.Complex.CommonHeightRegluing` — `Build completed
  successfully (9099 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9761 jobs. No warning
  in the module. Axioms: all 3 within `[propext, Classical.choice, Quot.sound]`.

### C5-N22 — Native common-height cap comparison

- Destination: new `Center/Native/Complex/FilledCuspComparison.lean` (legacy). Imports: the recorded
  `CuspAttachment`, `CommonHeightCollar`, `Lib.Geometry.Complex.Cusp.RelativeDeformation`, plus
  `Center.Native.Complex.CommonHeightRegluing` (for N21d `parameter_identity`; not in the recorded
  list — listed under "For the ledger").
- Outputs (verbatim): `NativeFilledComparison` with its 10 fields, `native_filled_comparison_at_radius`,
  `native_filled_comparison_exists`.
- Construction: the attachment is `nativeAttachmentOf` for a filling family `A` over `[-1, 2]`
  (N07); the annulus `(r_b/2, (r_b + δ)/2)` with `R = 1/2`, `δ = attachmentRadius ρ`, `ε := δ`.
  `comparison := Z⁻¹ ≫ D` with `Z` the zero-correction identification (private
  `nativeZeroFilled`: the zero-correction action is the pure shear, carried by `nativeFanHomeomorph`
  to the deck translation by `(ℓ₁, -ℓ₀)`; biholomorphic for `A.atlas 0` and `naturalFilledAtlas`)
  and `D` N20 `relative_filled_deformation` on the height annulus `[F(inner), F(outer)]`.
  Strata: crossings are local (restriction to `‖t‖ < ρ`) and invariant under the biholomorphism
  `Z⁻¹`, then N20. Annular formula: with `v = x - k(θ)` and real period coordinates
  `(n, m) = ((v₂, v₃), -(v₀, v₁))`, `Z` of the zero real period point is the collar point at height
  radius `F(r)` (`nativeCollar_original_logarithms`, `parameter_identity`, the dense torus point is
  `torusMk (u₀, u₁, q)`), `D` maps it to the real period point at correction one, and the filling's
  punctured identification maps that to `correctedRealPeriodPoint θ r v`, the landed
  `nativeAnnularComparison` of the collar point at radius `r` (`nativeAnnularComparison_real_period`).
- Focused check: `lake.sh build Center.Native.Complex.FilledCuspComparison` — `Build completed
  successfully (9146 jobs).` No warning in the module. `lake.sh build Center Center.Proof.AxiomAudit` —
  9767 jobs; all axiom lines within `[propext, Classical.choice, Quot.sound]`.

### C5-N24 — Native common-height zero framing

- Destination: new `Center/Native/Complex/CuspFraming.lean` (legacy; recorded import
  `FilledCuspComparison`).
- Output: `native_zero_framing`, verbatim; the recorded anonymous membership proof (`by sorry` in
  the record) is the private `annularEmbedding_mem_end` (horocyclic radius `1/2`, outer radius below
  the attachment radius).
- Proof: unrecorded public helper `attachment_annular_formula` (for an arbitrary attachment and an
  annulus with `R = 1/2` inside its radius, `punctured ∘ map` is the landed
  `nativeHolomorphicCuspIdentification`: `A.exponential` at the horocyclic representative versus
  `nativeHolomorphicCuspIdentification_formula`, with `nativeAffineGauge = L(nativeCuspPolynomial)`);
  then `annular_formula` and the definition of `nativeBoundaryComparison`. The private
  `annularEmbedding_mk` re-proves the private landed `nativeAnnularEmbedding_mk` of
  `AnnularComparison.lean` from public lemmas (for the ledger: that lemma could be made public).
- Focused check: `lake.sh build Center.Native.Complex.CuspFraming` — `Build completed successfully
  (9147 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9768 jobs. No warning in the
  module. Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N38 — Common-height boundary defect

- Destination: new `Center/Native/Complex/FilledCuspBoundary.lean` (legacy; recorded imports
  `CuspFraming`, `BoundaryClass`).
- Output: `native_filled_boundary_defect`, verbatim; the recorded anonymous proofs (`by sorry` in the
  record) are `by constructor <;> norm_num` for the interval endpoints and the private
  `annularEmbedding_mem_end'` for the end membership (a private copy of the private lemma of
  `CuspFraming.lean`; to be shared when that file is next touched).
- Proof: landed `nativeBoundaryDelta_defect`, `nativeBoundaryTranslation_zero`,
  `nativeBoundaryComparison_isotopy` (ends at `nativeBoundaryComparison`), and N24.
- Focused check: `lake.sh build Center.Native.Complex.FilledCuspBoundary` — `Build completed
  successfully (9148 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9769 jobs. No warning
  in the module. Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N22 follow-up — comparisons of small height radius

- `Center/Native/Complex/FilledCuspComparison.lean`: the construction of
  `native_filled_comparison_at_radius` is now the private `native_filled_comparison_core` with an
  extra bound `s` on the height radius (the filling radius `r₀` also below `s`); the recorded
  theorems follow from it unchanged in statement. New unrecorded public helper
  `native_filled_comparison_small` (∃ comparison of height radius `< s`), consumed by N39 (the
  marked receipt's disc condition needs the height radius below the radius of the marked input).

### Hygiene (fifth seat)

- Docstrings for the public declarations of `CuspAttachment.lean`, `CommonHeightCollar.lean`,
  `CuspFraming.lean`, `FilledCuspBoundary.lean`, `Lib/Topology/Collar/Scalar.lean` (statements
  unchanged).
- `CuspFraming.lean`: `annularEmbedding_mem_end` public (probed); `FilledCuspBoundary.lean` uses it and
  its private copy is deleted.

### C5-N28 — Supported completed comparison

- Destination: new `Center/Native/Complex/CompletedCuspComparison.lean` (legacy; recorded imports
  `CuspFraming`, `ClosedCuspEnd`, `CommonHeightRegluing`, `Lib.Topology.Gluing.EndComparison`).
- Output: `native_completed_comparison`, verbatim.
- New FREE helper (unrecorded, public, for the ledger), appended to
  `Lib/Topology/Gluing/EndComparison.lean`: `ComplexGeometry.CuspFilling.compare_capped_completions`
  (two completions by different caps are homeomorphic by `K` on the exteriors and a homeomorphism
  `C` of open subcaps covering with the collars, `K` and `C` agreeing on collar points; explicit
  values on both pieces), with private `capCompare*` helpers. N26 `compare_completions` is not used:
  its conclusion records no values on the pieces and requires a homeomorphism of whole caps over the
  base.
- Proof: the actual discrepancy `Ψ_r = cuspEnd⁻¹ ∘ map⁻¹ ∘ comparison ∘ collar(·, exp(-2π/r))` on
  the end of the attachment radius `a` (equal heights: `A.exponential`, `punctured_over_disc`;
  it preserves radius and angle; jointly continuous with its inverse); on the annulus of `D` it is
  `nativeBoundaryComparison` (N24), isotopic to the identity over the angle
  (`nativeBoundaryComparison_isotopy`); N25 `extend_end_isotopy` gives the exterior map `Kx`; the
  exterior map `Kr` of N21d `native_regluing` with the N21c scalar `F` (identity beyond
  `m₀ < min(a, 1/2)`) composed with `Kx` is supported in `nativeEndOpen a`; the caps are compared
  below the height `δ = exp(-2π/(m₀/2)) < ρ` by `compare_capped_completions`.
- Focused check: `lake.sh build Center.Native.Complex.CompletedCuspComparison` — `Build completed
  successfully (9151 jobs).` `lake.sh build Lib Center Lib.AxiomAudit Center.Proof.AxiomAudit` —
  9940 jobs. No warning in the new module (the four unused-variable warnings of `EndComparison.lean`
  are the recorded hypotheses of N26). Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N31 — Native realization and transported projection

- Destination: new `Center/Native/Complex/CuspAnalyticRealization.lean` (legacy; recorded imports
  `CompletedCuspComparison`, `Lib.Geometry.Complex.Transport`).
- Outputs (verbatim): `native_analytic_realization`, `native_transported_projection_holomorphic`.
- Proof: N30 `pullbackAtlas`/`pullback_projection` of `completionAtlas D.attachment` along `H`
  (`completionAtlas_spec` gives separation, countability and the holomorphic projection); the
  realization takes an admissible constant `c = i(|m| + 1)`, `D` from `native_filled_comparison_exists`
  and `H` from N28. The transported projection is the new object `completionProjection ∘ H`; it is
  not identified with any earlier projection.
- Focused check: `lake.sh build Center.Native.Complex.CuspAnalyticRealization` — `Build completed
  successfully (9153 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9774 jobs. No warning in
  the module. Axioms: `[propext, Classical.choice, Quot.sound]`.
- **Closure (`scripts/closure_count.lean`): `native_analytic_realization` — 85103 constants,
  0 `Hopf`, 0 `Shared.Proof.LCP`.** The native inhabitant of `AnalyticRealization closedCenter`
  uses no part of the old atlas.

### C5-N32 — Compact connected completion and nonconstant projection

- Destination: new `Center/Native/Complex/CuspCompactness.lean` (legacy; recorded import
  `CuspAnalyticRealization`).
- Output: `native_completion_compact_connected`, verbatim.
- Proof: the homeomorphism of N28 from the native closed center, compact (`Glued.compactSpace`) and
  simply connected (`toric_simplyConnectedSpace_zero`), hence connected; the projection is a base
  point `[i]` on the open center and the cusp on the nonempty central divisor
  (`nonempty_divisor`, `projection_zero`).
- Focused check: `lake.sh build Center.Native.Complex.CuspCompactness` — `Build completed
  successfully (9154 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9775 jobs. No warning
  in the module. Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N33-application — Native application after N32 and N33

- Destination: new `Center/Native/Complex/CuspAlgebraicDimension.lean` (legacy; recorded imports
  `CuspCompactness`, `Lib.Geometry.Complex.Meromorphic.AlgebraicDimension`).
- Outputs (verbatim): `nativeSphereMap`, `nativeSphereMap_holomorphic_nonconstant`,
  `native_meromorphic_algebraic_dimension`.
- Proof: `compactBaseSphere` is biholomorphic (`compactBase_compatibility`) and the projection is
  holomorphic (`completionAtlas_spec`); nonconstancy from N32 and injectivity of the sphere
  coordinate; the conclusion is the FREE N33 `sphere_map_meromorphic_consequence` with separation and
  countability (`completionAtlas_spec`) and compactness (N32).
- Focused check: `lake.sh build Center.Native.Complex.CuspAlgebraicDimension` — `Build completed
  successfully (9156 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9777 jobs. No warning
  in the module. Axioms: `[propext, Classical.choice, Quot.sound]`.

### C5-N39 — Marked cusp receipt and homeomorphism

- Destination: new `Center/Native/Complex/MarkedCuspReceipt.lean` (legacy; recorded imports
  `FilledCuspBoundary`, `CompletedCuspComparison`, `CuspReceipt`).
- Output: `native_marked_cusp_receipt`, verbatim.
- Proof: `D` from `native_filled_comparison_small` with height radius below the radius of the input
  of the landed receipt `nativeMarkedCuspReceipt c hc`; the receipt with the annulus of `D` is that
  receipt with `annulus`, `native_radius`, `common_disc` (from `exp(-2π/t) < exp(-2π/a) = ρ`) and
  `boundary` (the landed proof pattern of `nativeMarkedCuspReceipt_exists`, for `D.annulus`)
  replaced; `H` from N28; the zero class from N38.
- The recorded signature binds `H` without using it in the body: one unused-variable linter
  warning (signature kept as recorded).
- Focused check: `lake.sh build Center.Native.Complex.MarkedCuspReceipt` — `Build completed
  successfully (9153 jobs).` `lake.sh build Center Center.Proof.AxiomAudit` — 9778 jobs. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
- **Closure: `native_marked_cusp_receipt` — 85282 constants, 0 `Hopf`, 0 `Shared.Proof.LCP`.**

### Hygiene before the gate

- `f829fa6d`: deleted the unused rfl lemmas `nativePeriodicFan_{fan,heightOne,block,shears}` and the
  unused private `annulusEmbedding_eq` (all new in this seat, never landed); `cuspChart`,
  `cuspChart_spec`, `cuspChartHeight_spec`, `one_le_cuspChartHeight`, `attachmentFilling` private (no
  consumer outside `CuspAttachment.lean`); their audit probes removed; trailing blank lines removed.

### Final check (fifth seat; head `f829fa6d`, receipt-only commit follows)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` —
  `Build completed successfully (10192 jobs).` All 9904 `#print axioms` lines within
  `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`). After the trailing-blank-line fix,
  `lake.sh build Center Center.Proof.AxiomAudit W4W1` — 10053 jobs.
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge` — `Build completed successfully (9758 jobs).`
  (only the sanctioned `Challenge.lean:42` `sorry` warning).
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Isolation: `Lib` importing `Shared`/`Hopf`/`Center`/`W4W1`: 0 files; `Shared` importing
  `Hopf`/`Center`: 0; `Center` importing `Hopf`: 0; `git diff --stat 75971594 HEAD -- Hopf`: empty.
- `git diff --check 75971594 HEAD` — clean. No `sorry`, `axiom`, `opaque`, `native_decide` added.
- Warnings in the new modules: one, the unused binder `H` of the recorded N39 signature.

Closure lines (`scripts/closure_count.lean`, prefixes `Hopf` / `Shared.Proof.LCP`):

- `Center.Native.mathoverflow_1973_of_native` (`W4W1.NativeCircuit`): **103200 constants, 0 / 0**
  (unchanged; it does not consume the new realization).
- `Center.Native.Complex.CuspFilling.native_analytic_realization` (N31): **85103 constants, 0 / 0**.
- `Center.Native.Complex.CuspFilling.native_marked_cusp_receipt` (N39): **85282 constants, 0 / 0**.

### Returns and supplier waits (fifth seat)

None. No Stage-5 return, no Stage 1–3 return, no supplier wait. All 318 named supplier declarations resolved (the 26 node identifiers `N03` … `N38` in the probe are not declarations).

### Order note

The fourteen boundaries are committed in the verified order except that N38 (`a5c49053`) was
committed before N28 (`66ab6d19`): N38 does not depend on N28 (its predecessors are N16a, N16, N21c,
N22, N23, N24, N34–N37), and N31, N32, the N33 application and N39 follow N28.

### For the ledger (fifth seat)

- Unrecorded public helpers with consumers: `nativePeriodicFan`, `nativeCorrection`, `nativeFilling`,
  `nativeFilling_punctured`, `cuspChartHeight`, `attachmentRadius`, `attachmentRadius_spec`,
  `nativeAttachmentOf` (`CuspAttachment.lean`; consumed by N22); `native_filled_comparison_small`
  (`FilledCuspComparison.lean`; consumed by N39); `attachment_annular_formula`,
  `annularEmbedding_mem_end` (`CuspFraming.lean`; consumed by N24, N38); FREE
  `ComplexGeometry.CuspFilling.compare_capped_completions` (`Lib/Topology/Gluing/EndComparison.lean`;
  consumed by N28). Made public in landed files (statement unchanged): `nativeRealRay`,
  `nativeRayCone`, `nativeRayCone_faceCone`, `nativeRayPair`, `nativeRayDual_pair`,
  `nativeRayCone_isFace`, `nativeRayCone_shear` (`Fan.lean`), `tubeChart`, `tubeChart_source`,
  `tubeChart_holomorphic` (`Filling.lean`). All probed.
- Imports beyond the recorded lists: N22 imports `Center.Native.Complex.CommonHeightRegluing` (N21d
  `parameter_identity`).
- N15 `holomorphic_attachment` is not consumed: its chart hypothesis `U = pX⁻¹(e.source)` cannot be
  met for an arbitrary `NativeAttachment` (the cusp chart is the cusp exponential only above some
  height); `completionAtlas` is the Lib holomorphic gluing directly. N26 `compare_completions` is not
  consumed by N28 (no piecewise values in its conclusion); `compare_capped_completions` records them.
- The recorded `by sorry` membership proofs of N24/N38 are discharged by `annularEmbedding_mem_end`
  and `by constructor <;> norm_num`.
- `nativeAnnularEmbedding_mk` (private in `AnnularComparison.lean`) is re-proved privately in
  `CuspFraming.lean`; making the landed lemma public would remove the copy.

### For the owner (fifth seat)

The native closed center now has an analytic realization built from the native cusp filling alone:
`native_analytic_realization : Nonempty (AnalyticRealization closedCenter)` has a closure of 85103
constants with none from `Hopf` or `Shared.Proof.LCP`. The new transported projection
`completionProjection ∘ H` is a separate object (N31 second theorem); nothing identifies it with
the original topological projection. The completion is compact, connected, with a nonconstant
projection, and has algebraic dimension at least one. The marked cusp receipt holds for the annulus
of a comparison with zero boundary class. The endpoint closure `mathoverflow_1973_of_native` is
unchanged (103200 / 0 / 0) since it does not consume the new realization.

Model: Claude Opus 5.5; effort: high. Several sub-proofs were written by Claude Opus subagents in
scratch (the native periodic fan, the end identification, the cusp toric restriction, the
zero-correction identification, the completed comparison) and integrated and checked here.

## Review fixes 2026-10-30 (C5 tail) and the endpoint application

Fix seat on `seat/stage6-complex-C5-5` from `74fdc51f`, after the zero-context review
`/home/goblin/s6-notes/review/stage6-complex-C5-5-FABLE-REVIEW.md` (MERGEABLE WITH FIXES: F1 medium,
F2–F5 low). Contract: the recertified ledger `8e430113…`; no recorded statement changed.

### For the ledger (review fixes; no decision taken)

- **N15 `holomorphic_attachment` is unconsumed.** Its chart hypotheses (`hU : U = pX⁻¹ e.source`,
  `hehol`, `heinv` for a base chart `e` whose source is exactly the horoball region over
  `U = nativeEndOpen A.radius`) cannot be met for an arbitrary `A : NativeAttachment c hc`: the landed
  `compactBase_compatibility` gives the cusp exponential as a chart only above some height, while
  N16's `completionAtlas` is recorded for arbitrary `A`. The theorem is true and landed, only
  unconsumed; its "consumer: N16" line is stale. Proposal (review §6 rank 2): a chart-free N15 keeping
  `hX`, `hV`, `hover` and concluding `T2 ∧ SecondCountable ∧ ∃ A, Hol inl ∧ Hol inr ∧ Hol (lift)`,
  proved by the body of `completionAtlas`/`completionAtlas_spec` moved to Lib (FREE); N16 then a
  one-line application.
- **Two native periodic fans after the merge.** C5's `nativePeriodicFan` (`CuspAttachment.lean`,
  `block := B₀`, forced by its `shears` field being the landed `nativeFanShears : ShearInvariantFan
  nativeSmoothFan B₀`; its corrected action at parameter one is proved equal to the landed
  `nativeFilledToricAction`) and C6's `signedNativePeriodicFan` (`Center/Native/Complex/PeriodicFan.lean`
  on `center/native`, `block := −B₀`, private `signedShears`) are both legitimate and will coexist.
  Which one survives, and the re-pointing of the other lane's consumers, is a C5/C6 ledger decision,
  not a sign question (review §6 rank 3: the `B₀` choice is the smaller total, since with `−B₀` the
  relabelling `ℓ ↦ −ℓ` is still needed for the correction).
- **`realPeriod_field`** (K5's public addition to `Lib/Geometry/Complex/Cusp/RelativeDeformation.lean`
  on `center/native`, line 1337; not on this branch): to be recorded as a public N20 helper in the C5
  ledger's N20 record. This branch does not touch that file, so it merges cleanly.
- **Review §6 ranks** (one line each):
  1. The bare endpoint from N31 directly: `mathoverflow_1973_of_native P` applied to
     `Classical.choice native_analytic_realization` — done below as item 6.
  2. N15 without the chart (above).
  3. One periodic fan (above).
  4. Drop N39's `∃ H` conjunct (N28 restated; the only Lean warning of the tail) — statement only.
  5. State `nativeAttachmentOf`'s radius bound existentially and make `cuspChartHeight` private —
     statement only.
- **Made public for the K5 block-sign re-indexing amendment** (`FilledCuspComparison.lean`, same
  proofs, no statement change, both probed): `zeroHomeomorph : Filled nativePeriodicFan
  (scaledCorrection C 0) ρ hρ ≃ₜ NativeFilledNeighborhood ρ` and `nativeZeroFilled` (the
  zero-correction filled quotient is the natural cap over `‖t‖ < ρ`, height-preserving,
  biholomorphic, by the fan homeomorphism on the dense torus) — to be recorded as C5 outputs; the
  amendment's N31 composes K5's re-indexing with C5's zero-correction comparison through these two.
- **Made public by F2/F3** (to be recorded): `Center.Native.Complex.nativeBoundaryMk_surjective`
  (`BoundaryClass.lean`), `Center.Native.Complex.nativeAnnularEmbedding_mk` (`AnnularComparison.lean`;
  its statement now names the horocyclic base point `horoPoint P.R _ θ ⟨r, _⟩` instead of the private
  abbreviation `nativeAnnularBase`, definitionally the same); FREE `ComplexGeometry.hol_comp`,
  `ComplexGeometry.Bihol.symm`, `ComplexGeometry.Bihol.trans` (`Lib/Geometry/Complex/PeriodBasics.lean`).

### Items

1. F1 — `1f98242c`: the supplier census is 318 declarations resolved; the 26 node identifiers
   `N03` … `N38` are not declarations (receipt lines of the fifth seat and `SUPPLIER-SIGNATURES.md`
   corrected; the 26 lines deleted from the scratch probe `complex-C5-5/Suppliers.lean`, now 318
   `#check` lines).
2. F2 — `9e3775f4`: `nativeBoundaryMk_surjective` and `nativeAnnularEmbedding_mk` public (same
   proofs); the branch-private `boundary_rep`, `exists_boundaryMk`, `annularEmbedding_mk` and the
   inline re-proof in `attachment_annular_formula` deleted (never landed).
3. F3 — `a36d8ec8`: `hol_comp`, `Bihol.symm`, `Bihol.trans` in `Lib/Geometry/Complex/PeriodBasics.lean`
   (FREE, probed); the four private copies deleted. Deviation: the composition lemma is named
   `hol_comp`, not `Hol.comp` — a `ComplexGeometry.Hol.comp` would capture the dot notation `h.comp`
   on `Hol` terms (28 sites, e.g. `Geometry.lean:972`, `CountableFan.lean:630`) with incompatible
   arguments.
4. F4/F5 — `a48ded46`: blank-line runs collapsed in `CuspAttachment.lean` and `FilledCuspComparison.lean`
   (the two new files that had them); the Unused `maxHeartbeats` note added to the Unused-move section.
5. Ledger notes — `3b1c6e4d` (section above).
6. Endpoint application — `938371aa`: `Center.Native.mathoverflow_1973_of_native_realization
   (P : Placeholders)` in `W4W1/NativeCircuit.lean` (imports `Center.Native.Complex.CuspAnalyticRealization`),
   `:= mathoverflow_1973_of_native P (Classical.choice native_analytic_realization)`; `P.closed` and
   `closedCenter` are definitionally equal (accepted by the kernel, no bridge). Probed in
   `W4W1/AxiomAudit.lean`: `[propext, Classical.choice, Quot.sound]`. `Challenge.lean`,
   `W4W1/LegacyAnalyticRealization.lean`, `Center/Native/PLACEHOLDERS.md` untouched.
6b. `518f1e5a`: `zeroHomeomorph` and `nativeZeroFilled` public (coordinator decision; section above).
7. This receipt; `PROGRESS.md` complete.

### Final check (review fixes)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` —
  `Build completed successfully (10192 jobs).` 9911 `#print axioms` lines, all within
  `[propext, Classical.choice, Quot.sound]` (42 without axioms; 0 `sorryAx`).
  `lake.sh build W4W1.AxiomAudit` — 9831 jobs, 2646 axiom lines, all within the three.
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge` — `Build completed successfully (9758 jobs).`
  (only the sanctioned `Challenge.lean:42` `sorry` warning).
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Isolation: `Lib` importing `Shared`/`Hopf`/`Center`/`W4W1`: 0; `Shared` importing `Hopf`/`Center`: 0;
  `Center` importing `Hopf`: 0; nothing imports `Unused`; `git diff --stat 75971594 HEAD -- Hopf`: empty.
- `git diff --check 75971594 HEAD` — clean. No `sorry`/`axiom`/`opaque`/`native_decide` added;
  `maxHeartbeats` only in the verbatim Unused module.

Closure lines (`scripts/closure_count.lean`, prefixes `Hopf` / `Shared.Proof.LCP`):

- **`Center.Native.mathoverflow_1973_of_native_realization` (`W4W1.NativeCircuit`): 118869 constants,
  0 / 0** — the statement of `Challenge.lean` from the native circuit and the native realization,
  under the topological placeholders only. (The review's probe counted 118874 with a separate
  `nativeRealization` def and before F2/F3: −1 for the def, −4 for the deduplicated lemmas.)
- `Center.Native.Complex.CuspFilling.native_analytic_realization` (N31): 85099 constants, 0 / 0
  (85103 before; −4 from F2/F3: seven private copies replaced by five shared lemmas, two of which
  were already in the closure).
- `Center.Native.Complex.CuspFilling.native_marked_cusp_receipt` (N39): 85278 constants, 0 / 0 (85282
  before, same −4).
- `Center.Native.mathoverflow_1973_of_native`: 103200 constants, 0 / 0 (unchanged).

Model: Claude Opus 5.5; effort: high.

- 2026-11-01 (simplification packet 2, C): N31 `native_analytic_realization` is retired; the
  module moved verbatim to `Unused/Geometry/Complex/Surface/CuspAnalyticRealization.lean` and the
  endpoint applies N19. See `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Simplification packet 2 —
  2026-11-01 (C, F)".
## Simplification packet 1 — 2026-11-01 (cross-reference)
Items A and E of the 2026-11-01 C5/C6 simplification amendment (frozen C5 ledger `393075f3…`) were
applied by seat `seat/stage6-complex-simplification-1` (Claude Opus 5.5, effort high); full receipt in
`Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, section "Simplification packet 1 — 2026-11-01 (A, D, E)".
C5 changes: the twelve N28 helpers of `CompletedCuspComparison.lean` and the N16 pair `fillingModel`,
`attachmentFillingAtlas` of `CuspAttachment.lean` are public (statements unchanged, audit probes added);
N22 `nativeFanHomeomorph_dense` is public and fan-generic (`P.fan = nativeSmoothFan`); N22's private
crossing lemmas are replaced by `BlockSignReindex.crossingAt_bihol_iff`/`crossingAt_restricted_iff`
(the three private copies deleted). C6 N15/N16 now use these. No C5 public statement changed.

## Retirement packet — 2026-11-02 (cross-reference)

C5 N28 `endR`, `endR_isOpenEmbedding`, `capPoint`, `capPoint_ne` of `CompletedCuspComparison.lean` are
public (statements and proofs unchanged; docstrings on the two theorems; audit probes added); C6 N16/N21
consume them, `psi` and its lemmas directly (frozen C5 ledger `0d76f218…`). Seat
`seat/stage6-complex-retirement` (Claude Opus 5.5, effort high); full receipt in
`Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, section "Retirement packet — 2026-11-02 (N22, N15 layer,
N28 visibility)".

## Dead-annulus archive packet — 2026-11-02 (cross-reference)

No C5 file changed. C6 N12/N13/N15 (the positive-generator presentation, the covariant translations
and the signed annular comparison) moved verbatim to `Unused`; the C6 restricted comparison keeps
consuming C5 N28 (`psi`, `psi_isotopy`, `endR`, `capPoint`, …) as frozen in the C5 ledger
`ccd4510e…274a`. Seat `seat/stage6-complex-dead-annulus` (Claude Opus 5.5, effort high); full receipt
in `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, section "Dead-annulus archive packet — 2026-11-02".

## Puncture-compatibility packet — 2026-11-09

Seat `seat/stage6-complex-C5-C6-puncture` (Claude Opus 5.5, effort high) from `a3544ccf`. Contracts
verified before editing (SHA-256): C5 ledger
`fc226c86b6dabb074216e3573645f6bfe739a4119f55c379230edfa74909365f` (record N22), C6 ledger
`3e818bed34ce97db60c3f5b716f5f800c33036c98b0903e58cad971cdb5a0bdf` (record N11); `git rev-parse HEAD`
= `a3544ccf49db65ce1bef3a8e7f45737d5840d259`. Worklist: §5 of
`~/s6-notes/S6-W1-W4/COMPLEX_C5_C6_PUNCTURE_AMENDMENT_RECEIPT.md`. The C6 half and the shared final
checks are in `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, section of the same name.

### Boundary 1 — C5 N22 (`3582aadb`)

- `Center/Native/Complex/CuspAttachment.lean`: new section after `nativeFilling`/`nativeFilling_punctured`
  (end of `FillingDef`) with the ledger's exact context (`open Set Function _root_.Topology Manifold`,
  `open scoped ContDiff Matrix`, namespace `Center.Native.Complex`, `open ComplexGeometry
  ComplexGeometry.CuspFilling`, local `C5CorrectedFilling.topology`) and the predicate
  `C5CorrectedFilling.PunctureCompatible`, body verbatim from the record. `C5CorrectedFilling` and
  `NativeFilledComparison` unchanged.
- `Center/Native/Complex/FilledCuspComparison.lean`: the private `native_filled_comparison_core` has the
  record's private signature (final conjunct `D.attachment.filling.PunctureCompatible`). Its witness is
  unchanged; the conjunct is the one-line
  `hPC := fun t ht => nativeFilling_punctured c hc r₀ hr₀ hr₀D ρ hρ hρ0 hρlt 1 A (by norm_num) t ht`
  for the same `nativeAttachmentOf … A` — the two checked reductions (quotient is identity on
  representatives; `(nativeAttachmentOf …).filling = nativeFilling … 1 A _`) and proof irrelevance
  of the radius bounds hold definitionally. The annular radius choice `ε / 2` is kept.
  `native_filled_comparison_small` forgets the new conjunct (`⟨D, -, hD, -⟩`);
  `native_filled_comparison_at_radius` (`hD.1`) and `native_filled_comparison_exists` are untouched;
  all three statements unchanged. New `native_filled_comparison_puncture_exists` (after
  `native_filled_comparison_exists`), statement verbatim.
- Audit: `Center/Proof/AxiomAudit.lean`, two `#check`/`#print axioms` pairs after
  `native_filled_comparison_small`.
- Focused check: `lake.sh build Center.Native.Complex.CuspAttachment
  Center.Native.Complex.FilledCuspComparison` — `Build completed successfully (9147 jobs).`, no
  warning in either file.
- `#check` (separate importer) agrees with the record's certificates:
  `PunctureCompatible : {c : ℂ} → {hc : AdmissibleConstant c} → C5CorrectedFilling c hc → Prop`;
  `native_filled_comparison_puncture_exists : ∀ (c : ℂ) (hc : AdmissibleConstant c),
  Nonempty { D // D.attachment.filling.PunctureCompatible }`.
- Axioms: both new outputs and the three retained corollaries `[propext, Classical.choice, Quot.sound]`.

N22 now has 20 public outputs (18 retained, 2 added). No return.
