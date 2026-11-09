# K10 Stage 6 receipt — the native center as a functor of the marked integral assembly datum

Model: Claude Opus 5.5 (Anthropic), seat `stage6-algebra-K10`. Effort: high.
Started 2026-11-09T00:10:37+01:00 (`date -Is`).

## Inputs verified before editing

- Branch `seat/stage6-algebra-K10`, start HEAD `a66e91818e774e0afe6a5d7efaf982806a403020` (= `center/native`).
- Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_REALIZATION_FUNCTOR_LEDGER.md`, SHA-256
  `67ad7772d79630e090765b4eea8cf7713b4dcfd2ffac1f60cf72f5502e45bacf` (matches the frozen GO).
- Textbook `CENTER_NATIVE_REALIZATION_FUNCTOR_TEXTBOOK.md` (SHA-256 recorded in the ledger).

## Method

Each production file starts from the ledger's destination interface source (§3 "Exact tested
sources"); every signature, namespace, visibility and binder list is kept verbatim and only the
`sorry` bodies are replaced. A script (`sigcheck.py`, scratch) confirms for each destination that
every declaration header of the ledger source occurs verbatim (whitespace-normalised) in the
production file. Proof-only helpers are `private`. Reused suppliers are `#check`ed per boundary in
`SUPPLIER-CHECKS.md`.

## Boundaries

### B01 — N01–N05 (affine quotient, two-stage quotient, smooth naturality)

Files: `Lib/Topology/Covering/AffineRealization.lean` (new), `Lib/Topology/Covering/AffineSmoothNaturality.lean`
(new), `Lib/Topology/Covering/OrbitComparison.lean` (existing; all earlier declarations kept, two
declarations appended). Registered in `Lib.lean`; 40 public outputs probed in `Lib/AxiomAudit.lean`.

- Signatures: 18 + 15 + 2 ledger declaration headers occur verbatim (0 mismatches).
- Focused check: `lake.sh build Lib.Topology.Covering.AffineRealization Lib.Topology.Covering.AffineSmoothNaturality Lib.Topology.Covering.OrbitComparison` — `Build completed successfully`.
- Axioms: all 40 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 34/34 resolve.
- Import note: the ledger's production header of `AffineRealization.lean` lists
  `Classification` and `StabilizerNeighborhood`; the proofs additionally import the FREE supplier
  roots the N02 record names for its proof (`Lib.Topology.Covering.FreeProductDiagonal`, for
  `FreeProductDiagonal.quotient_cover`) and two Lib manifold helpers
  (`Lib.Geometry.Manifold.LocalDiffeomorph`, `Lib.Geometry.Manifold.ContMDiff.Descent`). All are
  FREE Lib modules; no project constant enters, and no signature changes. The existing
  `OrbitComparison.lean` gains `import Mathlib.Analysis.Complex.Basic` exactly as its ledger
  header lists.
- Mathematics: P004 (N01) is the character argument; P005–P006 (N02) uses the landed free-product
  torsion theorem through `FreeProductDiagonal.quotient_cover` and separates orbits by excluding the
  finitely many group elements moving a compact neighbourhood of one base image to meet one of the
  other (the manifold `X` itself need not be locally compact); P007 (N03) is the two-stage
  comparison by equality of fibres of two quotient maps; P009 (N05) via equivariant homeomorphisms;
  the smooth part (N05 smooth) uses basis coordinates on `ℝ ⊗ K`, discreteness of the lattice
  (finitely many lattice points in a compact set), freeness and proper discontinuity of the deck
  group on `S × (ℝ ⊗ K)` (P007), and quotient charts.

### B02 — N06–N08 (marked cusp datum, logarithmic estimate, pure collar)

Files: `Lib/Geometry/Complex/Cusp/LogarithmicEstimate.lean` (new), `Lib/Geometry/Manifold/Toric/MarkedRealization.lean`
(new). Registered in `Lib.lean`; 66 public outputs probed in `Lib/AxiomAudit.lean`.

- Signatures: 19 + 42 ledger declaration headers occur verbatim (0 mismatches).
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.LogarithmicEstimate Lib.Geometry.Manifold.Toric.MarkedRealization` — `Build completed successfully`.
- Axioms: all 66 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 21/21 resolve (the four `MappingTorus.LatticeModel.Data.polynomial*` names live in
  `Lib.Topology.MappingTorus.AffineUntwisting`; the proofs here compute the polynomial recurrences
  directly from `N_Λ² = 0` and do not need them).
- Import note: `MarkedRealization.lean` additionally imports the FREE supplier
  `Lib.Geometry.Complex.Cusp.Uniformization` (dense-torus injectivity and local biholomorphy).
- Order note: within `LogarithmicEstimate.lean` the general estimate precedes the pure-cap
  declarations (the pure atlas is the estimate's quotient atlas); within `MarkedRealization.lean`
  the declarations follow their dependencies. Order inside a file is not part of any signature.
- Mathematics: P011a is formalized for an abstract `LogarithmicToric.Action` (position shift
  `L(q) m` on the dense torus), adapting the C5 chart-ball argument: barycentric bounds of positions
  in bounded maximal charts at heights `≤ η < 1` (η from compactness, so `R = 1` is allowed), the
  finite-return bound `s‖m‖ ≤ C_σ + C_τ`, freeness from torsion-freeness, and properness by
  translating into finitely many unit polydisc pieces (`L(q)` invertible from the lower bound) plus
  the central-limit closure argument; jointly over compact parameter spaces and smoothly over open
  intervals with product charts. P027: the corrected action with `L = B - 2π Im(aC)/log|q|` and the
  uniform radius of `uniform_radius`. P012: the pure action with `L = B` on the whole tube.
  P010/P013–P015: the cusp datum, the positive and shear polynomials (recurrences from
  `N_Λ² = 0`), the boundary as the lattice-model mapping torus, the pure collar (5) as the
  homeomorphism induced by two open quotient maps with equal fibres — the fibre comparison is the
  lattice/peripheral invariance and the same-level converse, openness and surjectivity use the
  explicit logarithm-branch sections — and its smoothness both ways through those sections; the
  shear classes in `Λ/(I - M)Λ ≅ ℤ²`; P019's groupoid and collar square.

### B03 — N09 (comparison of gluings: topological over a base, smooth, holomorphic)

Files: `Lib/Topology/Gluing/DiagramComparison.lean` and `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean`
(existing; every earlier declaration kept, one declaration appended to each),
`Lib/Geometry/Complex/Gluing/DiagramComparison.lean` (new, registered in `Lib.lean`). 3 public outputs probed.

- Signatures: 1 + 1 + 1 verbatim (0 mismatches). Focused build green. Axioms within the three.
- Suppliers: 9/9 resolve.
- Import note: `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean` gains
  `import Lib.Topology.Gluing.DiagramComparison` exactly as its ledger header lists.
- Mathematics: P017. The smooth comparison is checked on each piece: on the first piece through
  the inclusion (a local diffeomorphism for the gluing charts), and at points of the second piece
  outside the overlap directly in the chart of that piece (which is the chart there); the inverse
  is the comparison of the inverse diagram. The holomorphic comparison uses the holomorphic
  gluing criterion on the two pieces.

### B04 — N10–N13 (integral assembly, functor, native evaluation, splitting evaluation)

Files: `Lib/Topology/Gluing/CompactCompletion.lean` (new, FREE, registered in `Lib.lean`),
`Center/Native/Realization/Integral.lean` (new, CHARGED, registered in `Center.lean` and probed in
`Center/Proof/AxiomAudit.lean`). The `MarkedFunctor` part of N10 was landed in B02
(`MarkedRealization.lean`); it is probed again in the B04 section of `Lib/AxiomAudit.lean`.

- Signatures: 4 + 41 ledger declaration headers occur verbatim (0 mismatches); the 11
  `MarkedFunctor` headers were checked with B02.
- Focused check: `lake.sh build Lib.Topology.Gluing.CompactCompletion Center.Native.Realization.Integral Lib.AxiomAudit Center.Proof.AxiomAudit` — `Build completed successfully (9970 jobs)`.
- Axioms: all 85 public outputs of the boundary `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 22/22 resolve (`geometric_charge`, `signed_unit_framing` through
  `Center.Native.Algebra.NoetherComplement.SignedCharge` in the supplier context).
- Import note: `Integral.lean` additionally imports `Center.Native.Complex.FilledCuspComparison`
  (for the supplier `nativeFanHomeomorph_dense` and the native fan homeomorphism), a CHARGED
  Center module; nothing of `Hopf`, `Shared.Proof.LCP`, `W4W1` or `Unused` enters.
- Mathematics. P018 (completion): Hausdorffness by separating an open-piece point from a
  zero-height cap point through the base, compactness from one compact cap sublevel and one compact
  truncation. P016/P018 for the open piece: the free product acts on `ℍ` through the native
  triangle group; the deck group of the cusp datum acts on `ℍ × ℝ⁴` in the cusp coordinates freely
  (factor-freeness, finite base stabilizers, torsion conjugate into a factor) and properly
  discontinuously (finitely many lattice points in a compact set), so the open piece carries the
  quotient charts of `ℍ × ℝ⁴` (`integralOpenCharts_quotient`). The end
  `([x, s], r) ↦ [z(s, r), [x]]` is well defined because the peripheral element acts on the base by
  `s ↦ s + 1`, injective by precise invariance of the horoball of radius `1/2`, open and a local
  diffeomorphism (through the horocyclic parameters). Truncations are compact by the covering of
  `ℍ` by translates of the closed quadrilateral, as for the native core. The attachment is the
  pure collar after the attachment shear; both are local diffeomorphisms for the boundary charts,
  so the transitions are smooth and the glued charts make a manifold with both inclusions local
  diffeomorphisms. The cap projection is the angle and modulus of the height; it is continuous at
  height zero because compact sets of the base miss deep horoball ends. P019 (functor): the open
  map of an isomorphism is the identity in the coordinates `ℍ × ℝ⁴`, the cap map is the transport
  along the equality of fans. P020–P021 (native evaluation): the native datum
  (`nativeDatum_spec`), the open piece is the open center (the deck quotient through the two-stage
  comparison), the boundary is the cusp mapping torus (the torus comparison conjugates the
  peripheral transformation `[x] ↦ [N x + c₀]` to `x ↦ M₀ x + c₀`, with `ν(c₀)` the cusp shift),
  the pure cap of the negated native block is the toric cap (its pure action by `m` is the deck
  translation by `(-m₁, m₀)` in the native charts), and both collar squares commute: in the
  coordinates `(z, y) = ν(x)` the pure collar is
  `(exp(-L y₁ + 2πi y₂), exp(L y₀ + 2πi y₃), e^L)` with `ν` of the positive polynomial equal to the
  cusp polynomial and `ν` of the attachment shear polynomial equal to `-a_ℓ(s)`, which is the toric
  collar after `s_ℓ⁻¹`. P022: at framing zero the evaluation is a diffeomorphism (open piece through
  the two coverings of `ℍ × ℝ⁴`; cap through holomorphy of the native fan homeomorphism on the
  tubes), and the splitting evaluations are the Noether reconstructions followed by its inverse.

### B05 — N14–N17 (period germs and extensions, the analytic input, the open piece, rotation coordinates)

Files: `Lib/Geometry/Complex/PeriodFamily.lean` and `Lib/Geometry/Complex/FiniteQuotient.lean`
(existing; every earlier declaration kept, one declaration appended to each, imports unchanged),
`Lib/Geometry/Complex/Cusp/MarkedGerm.lean`, `Lib/Geometry/Complex/Cusp/MarkedInput.lean`,
`Lib/Geometry/Complex/Affine/Realization.lean`, `Lib/Geometry/Complex/Cusp/MarkedOpen.lean` (new,
registered in `Lib.lean`). 61 public outputs probed in `Lib/AxiomAudit.lean`.

- Signatures: 1 + 6 + 7 + 1 + 7 + 1 ledger declaration headers occur verbatim (0 mismatches).
- Focused check: `lake.sh build Lib.AxiomAudit Center.Native.Complex.PeriodFamily Center.Native.Complex.FiniteFillings` — `Build completed successfully (9823 jobs)`.
- Axioms: all 61 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 20/20 resolve (native ones through `Center.Native.Complex.PeriodFamily` and
  `Center.Native.Complex.FiniteFillings` in the supplier context).
- Import notes: `MarkedInput.lean` additionally imports the FREE `Lib.Geometry.Complex.LinearCovariance`
  (`complexify`), `MarkedOpen.lean` the FREE `Lib.Geometry.Complex.AffineMap` (`affine_hol_iff`,
  `affineSection_constant`); the two appended files keep their original imports.
- Mathematics. N14: analytic continuation of holomorphic maps between complex manifolds (the
  agreement set is open, and closed because in a chart ball the difference of the chart
  representations vanishes near a point, hence along every complex line through that point, by
  the one-variable identity theorem); the germ relation and its values (identity theorem on the
  smaller disc); uniqueness of global extensions: two holomorphic plane families agreeing deep in
  the cusp agree everywhere on the connected base, the agreement near a point being the vanishing
  of the holomorphic family `Q'_z (1 - s (Q_z s)⁻¹ Q_z)` built from quotient frames; transport of
  an extension to a correction with the same germ on the deeper cusp `Im ζ > -log r / 2π`. The
  input's linear action is the complexification of the real action in the cusp coordinates. N16:
  the complex quotient criterion (orbit map a quotient covering by the free-product diagonal
  theorem, quotient charts holomorphic, separation over the properly discontinuous base); the open
  piece by the covering of `S × ℝ² × ℝ²` by the deck group (free and properly discontinuous as for
  B04, holomorphic by covariance of the extension through `affine_hol_iff`), in the model `ℂ³`
  through `modelChange`; truncations compact by a finite cover of the compact set by images of
  compact neighbourhoods and the unit cube of the fibre. N17: the rotation coordinate through
  the local inverse of the local diffeomorphism.

### B06 — N18–N22 (the quotient complex structure, the native canonical cap, the analytic assembly, finite jets)

Files (all new): `Lib/Geometry/Complex/Toric/Quotient.lean`, `Lib/Geometry/Complex/Cusp/WholeAttachment.lean`,
`Lib/Geometry/Complex/Cusp/MarkedCap.lean`, `Lib/Geometry/Complex/PeriodFiniteJet.lean`,
`Lib/Geometry/Complex/Cusp/Assembly.lean`, `Lib/Geometry/Complex/Cusp/MarkedAttachment.lean`,
`Lib/Geometry/Complex/Cusp/MarkedAssembly.lean` (registered in `Lib.lean`);
`Center/Native/Realization/PeriodConvention.lean`, `Center/Native/Realization/CanonicalCap.lean`,
`Center/Native/Realization/Analytic.lean` (its first 35 ledger declarations, `CanonicalRadius` …
`intrinsicRadiusComparison_values`; registered in `Center.lean`). 105 FREE public outputs probed
in `Lib/AxiomAudit.lean`, 52 CHARGED ones in `Center/Proof/AxiomAudit.lean`.

- Signatures: 10 + 1 + 6 + 5 + 14 + 12 + 37 + 1 + 8 + 35 ledger declaration headers occur
  verbatim (0 mismatches; the remaining 52 declarations of the `Analytic.lean` interface belong to
  later boundaries).
- Focused check: `lake.sh build Lib.AxiomAudit Center.Proof.AxiomAudit` — `Build completed
  successfully (9984 jobs)`; `lake.sh build Center Lib` — `Build completed successfully (9986 jobs)`.
- Axioms: 156 of the 157 public outputs `[propext, Classical.choice, Quot.sound]`, one without
  axioms.
- Suppliers: 22/22 resolve.
- Import notes: `Toric/Quotient.lean` additionally imports the FREE `Lib.Geometry.Complex.Quotient`,
  `Cusp/Assembly.lean` the FREE `Lib.Geometry.Complex.Gluing` and `Lib.Geometry.Complex.Quotient`,
  `Cusp/MarkedAttachment.lean` the FREE `Lib.Geometry.Complex.Surface.BranchedCover`,
  `Cusp/MarkedAssembly.lean` the FREE `Lib.Geometry.Complex.Toric.Quotient` and
  `Lib.Geometry.Complex.Cusp.BlockSignReindex`; `Analytic.lean` additionally imports
  `Center.Native.Realization.PeriodConvention` (the label inversion of the native action). The
  declarations of `Analytic.lean` are ordered so that every proof follows what it uses; the
  compactness clause of `intrinsicAssembly_properties` is proved last, through the general
  evaluation.
- Mathematics. N18: the orbit space of a free, properly discontinuous holomorphic action carries
  the covering-quotient complex structure, unique among those making the orbit map a local
  biholomorphism; invariant functions descend, and the nonvanishing locus of the descended height
  is the orbit space of the nonvanishing locus. N19: the native cap of radius `r` is that orbit
  space of the toric tube; its punctured part is the part `‖h‖ < r` of the corrected cusp
  quotient through dense-torus coordinates (the native action is the cusp toric action there).
  N20–N21: radii of a marked input exist (a filling family on a disc below the cusp height); the
  end of the open piece is the preimage of the punctured disc; the logarithmic identification of
  the end with the logarithmic quotient followed by punctured uniformization is the attachment,
  `[ζ, v] ↦ [exp (2πi (ζ, Z(ζ)(v - k(ζ))))]`; the completion datum (compact sublevels of the cap
  by properness of the filled height, compact truncations, separation by the two projections),
  its complex atlas, maps of isomorphic inputs (open map, transported cap map, both squares),
  shrinkings by restricting the cap (biholomorphic onto the low part, the end of the smaller
  radius being the deep part of the larger end), coherence, and comparison of germ-equivalent
  inputs on a common smaller radius through corrected cap maps. The native specialization: the
  native end of collar radius `δ = -2π/log r` is the part `‖h‖ < r` of the corrected cusp quotient
  (patched annular identifications) and hence the punctured native cap, biholomorphically (both
  identifications are compared through dense-torus coordinates and the cusp orbit map); the
  glued complex structure with the cusp disc `q = e^{2πiζ} ↦ [ζ]` of the compact base as cap
  projection (holomorphic and an open embedding on `‖q‖ < e^{-2π}`: near `0` it is the inverse
  cusp chart, elsewhere the orbit map through a local logarithm; injective by precise invariance
  of the horoball `Im ζ > 1`); shrinkings by cap restriction and radius comparisons through the
  smaller radius. The native base (triangle group acting through the free product, cusp strip
  `Im ζ > 1`, precise peripheral stabilizer) and the native input (correction germ of the native
  cusp data on half the cusp disc, period planes transported by the marking
  `z ↦ ((z₀, z₁), (z₂, z₃))`, which intertwines the conjugations, equivariant because the marked
  linear coordinates are the complexified monodromy). The evaluation of a general radius: the
  open pieces agree (the native open evaluation, biholomorphic through the covers `ℍ × ℝ⁴`, the
  coordinate change being covariant for the two period families); the corrected action of the
  sign-reversed fan with label `m` is the native action with label `-m`, so the caps agree on
  representatives and freeness and proper discontinuity transfer; the untwisting polynomial of
  the native datum is the native cusp polynomial (`ν` of the peripheral shift is the cusp shift,
  the nilpotent part `(0, 0, 1/12, 1/12)`), so the attachments agree. N22: a finite jet does not
  determine the marked period family; the marked quotient lifts.

### B07 — N23–N24 (the canonical filling, attachment and relative comparison)

File: `Center/Native/Realization/Analytic.lean` (9 ledger declarations appended after the B06
part; 19 public outputs probed in `Center/Proof/AxiomAudit.lean`).

- Signatures: 9 ledger declaration headers occur verbatim, and every record field written in the
  ledger bodies (`quotient := Homeomorph.refl _`, `atlas := intrinsicCapAtlas R`,
  `punctured := intrinsicPuncture R`, `map := intrinsicAttachment R`, …) is kept literally.
- Focused check: `lake.sh build Center.Proof.AxiomAudit Center` — `Build completed successfully
  (9818 jobs)`.
- Axioms: all 19 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 7/7 resolve.
- Mathematics. N23: the cap of a canonical radius is a corrected filling — Hausdorff and second
  countable as an open subspace of the compact assembly; the orbit map is holomorphic; the height
  is holomorphic and proper, because a sublevel `‖h‖ ≤ ρ < r` is the preimage under the
  inclusion of the closed set of the assembly lying over the compact disc `|q| ≤ ρ` of the base (a
  point of the open center over that punctured disc lies in the end, by lifting through the open
  evaluation and moving the base point into the cusp strip); the height is a product of
  coordinates in toric charts through local sheets of the orbit map; the puncture is the
  biholomorphic dense-torus identification and preserves the height. With the native end it is a
  native attachment (divisor nonempty from a maximal chart point, projection through the cusp
  disc). The relative choice: at a small filling radius `ρ` of the native correction family, the
  zero-correction quotient is the natural cap, the relative filled deformation carries it to the
  correction-one quotient, which is the canonical cap of radius `ρ` by the identity on
  representatives (equal actions), and on the prescribed annulus the composite is the inverse
  canonical puncture of the native annular comparison (both are the identity in real period
  coordinates). N24: the canonical filling is puncture compatible by the dense-torus formula of
  the puncture.

### B08 — N25 (continuous removability across a normal-crossing divisor)

File: `Lib/Geometry/Complex/NormalCrossingRemovability.lean` (new, registered in `Lib.lean`;
additionally imports the FREE `Lib.Analysis.Calculus.ContDiff.ComplexBasic`). 1 public output
probed in `Lib/AxiomAudit.lean`.

- Signatures: 1 ledger declaration header occurs verbatim (0 mismatches).
- Focused check: `lake.sh build Lib.AxiomAudit` — `Build completed successfully (9730 jobs)`.
- Axioms: `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 1/1 resolves.
- Mathematics. Osgood's lemma on `ℂ × E` (`E` finite-dimensional): near a point the function is
  the Cauchy integral in the first variable; the integrand is differentiable in both variables,
  the partial derivative in `E` being a circle integral of the function along complex lines,
  hence jointly continuous and bounded by the Cauchy estimate, so differentiation under the
  integral sign gives a continuous derivative. By induction over the splitting `ℂᵈ⁺¹ ≅ ℂ × ℂᵈ`,
  a continuous function on an open subset of `ℂᵈ` holomorphic in each coordinate is complex
  `C¹`. Off-divisor holomorphy gives holomorphy in each coordinate: the coordinate slice through a
  point is the uniform limit of the slices through the points whose vanishing designated
  coordinates are moved to a small `s ≠ 0`; those meet the divisor at most where the slice
  coordinate vanishes, a removable singularity. In a normal-crossing chart the coordinate
  expression of the map is then `C¹`, which is holomorphy.

### B09 — N26–N28 (canonical quotient presentation, restricted embedding, restricted comparison)

File: `Center/Native/Realization/Analytic.lean` (26 ledger declarations appended; import of
`Lib.Geometry.Complex.NormalCrossingRemovability` added; 26 public outputs probed in
`Center/Proof/AxiomAudit.lean`).

- Signatures: 26 ledger declaration headers occur verbatim (sigcheck: all B09 names OK; the 17
  remaining mismatches are the B10/B11 declarations not yet present). The ledger bodies of
  `restrictedEmbedding` and `restrictedSublevel` are kept literally. Order inside the file: the
  inclusion `restrictedCanonicalInclusion`(`_mk`) precedes the comparison, and
  `restrictedCanonicalComparison_definition` follows the comparison directly, since later proofs
  use them; `canonicalPresentation_bihol` follows the inverse-puncture formula.
- Focused check: `lake.sh build Center.Proof.AxiomAudit Center` — `Build completed successfully
  (9819 jobs)`.
- Axioms: all 26 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 3/3 resolve.
- Mathematics. N26 (P033c): the quotient presentation of a puncture-compatible filling is
  holomorphic through the local sheets of the orbit map; on the puncture its inverse is the
  inverse canonical puncture after the filling puncture (PC); the height charts make the central
  divisor normal crossing, so N25 makes the continuous inverse holomorphic. N27 (P033d): for local
  data satisfying the restriction specification, the embedding `j` onto the sublevel
  `{|q| < δ}` is a homeomorphism; `V = {q(j x) ≠ 0}` and `j⁻¹ = G ∘ A⁻¹` there, from the
  native-cap and overlap equations; the normal-crossing charts restrict to the open sublevel and
  N25 makes `j⁻¹` holomorphic (charts of the target cap changed to the model `ℂ³`). N28 (P033e):
  the radius `δ` is canonical (the corrected action on the smaller tube is free and properly
  discontinuous by restriction from the filling radius, and `-2π/log δ < b' < 1`); the
  comparison is the restriction of the cap of the filling radius to height `< δ`, followed by
  the restricted quotient presentation and `j⁻¹`; the attachment square follows from injectivity
  of `j` and of the filling puncture, (PC) and the exponential formula of the attachment; the
  projection square from the zero-height value and the attachment over the base; the puncture
  formula from (PC).

### B10 — N29–N31 (positive discrepancy, actual discrepancy, supported square)

Files: `Center/Native/Realization/BoundaryComparison.lean` (new, registered in `Center.lean`;
header exactly the two ledger imports; 3 ledger declarations) and
`Center/Native/Realization/Analytic.lean` (1 ledger declaration appended). 4 public outputs
probed in `Center/Proof/AxiomAudit.lean` (which now also imports the new module).

- Signatures: 4 ledger declaration headers occur verbatim; the ledger body of
  `positiveDiscrepancy` is kept literally (sigcheck BoundaryComparison: 3 decls, 0 mismatches).
- Focused check: `lake.sh build Center.Proof.AxiomAudit Center` — `Build completed successfully
  (9820 jobs)`.
- Axioms: all 4 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 10/10 resolve.
- Mathematics. N29 is the supplied relative filled deformation, reused through the restriction
  specification. N30: at `R = 1/2` the discrepancy is the inverse of the real graph period map at
  `S = s + i/r` applied to the period of `P(S) - P(s)`; the graph matrix is nondegenerate because
  `S` lies in the logarithmic strip of the cusp data (from the disc condition of the annulus),
  so the right-inverse property gives the period formula; covariance is the supplied exact
  defect identity. For a comparison, the discrepancy on the annulus is the boundary comparison,
  which is translation by the discrepancy, and its coinvariant class is zero (supplied). N31: the
  supported exterior correction is read off the restriction specification, and the gluing square
  is the attachment equation of B09.

### B11 — N32–N35 (intrinsic evaluation, selected evaluation, literal projection, choice independence)

File: `Center/Native/Realization/Analytic.lean` (16 ledger declarations appended; 16 public
outputs probed in `Center/Proof/AxiomAudit.lean`).

- Signatures: 16 ledger declaration headers occur verbatim; the ledger bodies of
  `selectedPunctureCompatible`, `selectedEvaluation`, `generalSelectedEvaluation`,
  `evaluationFromCommonRadius` and `compatibleComparison` are kept literally (sigcheck Analytic:
  87 decls, 0 mismatches).
- Focused check: `lake.sh build Center.Proof.AxiomAudit Center` — `Build completed successfully
  (9820 jobs)`.
- Axioms: all 16 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 10/10 resolve (the three smooth-obstruction names through
  `Center.Native.Complex.SmoothObstruction`, which the destination does not import).
- Mathematics. N32 (P037): the open-center parameterization `α` and the cap parameterization
  `β` after the restricted canonical comparison are holomorphic local diffeomorphisms for the
  carried atlas, injective, covering, and meet exactly along the canonical attachment (the
  restriction specification identifies `U` with the end and B09 gives the square), so the glued
  map is a biholomorphism of the intrinsic assembly onto the fixed carrier, with formulas `α`,
  `β ∘ b` and projection equation `p_D E = p_Y` (P038). N33: for the selected constant this is
  the native realization; composing with the general assembly evaluation and the radius
  comparison gives the general selected evaluation. N34: `p_D` sends a small-cap point of height
  `t ≠ 0` to the cusp-disc point `t`, the literal projection to the cusp-disc point of norm
  `exp(-2π/|t|)`; the cusp disc is injective below `e^{-2π}` and `r ≠ exp(-2π/r)`, so the two
  projections differ at every such point. N35 / P039: the compatible comparison through a common
  radius is biholomorphic over the projections, obeys the composition law by cancellation, and is
  independent of the common radius by coherence of the shrinking isomorphisms
  (`min(R,S)/2` as a common refinement).

## Returns

None. All eleven boundaries B01–B11 (N01–N35) were proved as frozen; no mismatch and no
false node was found.

## Retired-citation checks

No changed `.lean` file (audit files excepted) imports or names `Shared.Proof`, `Hopf`, `LCP` or
`Unused`; no FREE Lib file imports `Shared`/`Hopf`/`Center`/`W4W1`/`Unused`; nothing in
`Center/` imports `W4W1`.

## Final checks (2026-11-09T08:12:49+01:00)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` —
  `Build completed successfully (10249 jobs)`.
- `lake.sh build Solution S6Shortcuts S6 Challenge` — `Build completed successfully (9786 jobs)`.
- `git diff --check a66e9181 HEAD` — clean. No `sorry`/`axiom`/`opaque`/`native_decide`/
  `maxHeartbeats` in committed files.
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Closure lines:
  - `Center.Native.mathoverflow_1973_of_native_realization`: 118944 constants, 0 from `Hopf`
    (unchanged).
  - `RealizationFunctor.Native.selectedEvaluation_native`: 86194 constants; 0 from `Hopf`, 0 from
    `Shared.Proof.LCP`, 0 from `Unused`.
  - `RealizationFunctor.Native.generalSelectedEvaluation_native`: 87391 constants; 0 from
    `Hopf`, 0 from `Shared.Proof.LCP`, 0 from `Unused`.
