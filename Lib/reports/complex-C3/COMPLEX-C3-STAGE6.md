# Native period plane: Stage 6 receipt

Model: GPT-6 (Codex); effort: xhigh. Author: Fabian Franz.
Worktree: `/home/goblin/hopf-stage6-complex-C3`; branch: `seat/stage6-complex-C3`.

## Frozen inputs

Verified before editing:

- `git rev-parse HEAD`: `62194e219deeffad10e0cfeda9fb4e58e48cec73`, matching the handoff.
- Ledger SHA-256: `9c525831eb46b2112bc805db9b862bed9d35732076fdf5469c821e925a2d4097`, matching the freeze.
- Textbook SHA-256: `dec79b6cafc76bf8cf7028dda07d2cac679c028ce14e81894f00633470bc0472`, matching the handoff.
- Initial status: only untracked `SEAT.md`; this file will not be committed.
- Read `~/collaboration-protocol.md`, `lean-protocol.md` exact-handoff, Stage 6 and Stage 7 sections, and `SEAT.md`.
- The later standing seat rule selects `/home/goblin/seats/stage6-complex-C3/scratch/` for scratch.
- All Lake commands use the guarded seat wrapper, the required Git environment triple, and `taskset -c 16-19`.

## Supplier frontier

The required C2 declarations are absent at the starting HEAD. In particular, `PeriodBasics.lean`,
`MatrixInput.lean`, and the native `PeriodInput.lean` are absent. No supplier is redeclared.
The independent boundaries are N10, N24, N25 and N42. The five root boundaries N01, N02,
N07, N32 and N36 wait on C2; all remaining boundaries have blocked C3 predecessors.
No completed boundary consumes C1 or C2. The five quoted C1 signatures were checked against
the actual declarations before any future consumption; all five are identical (details below).

## Boundary status

| Boundary | Status |
|---|---|
| C3-N01 | waiting on supplier Stage 6 (C2 N01, N02, N03, N04, N05, N25, N26). |
| C3-N02 | waiting on supplier Stage 6 (C2 N01). |
| C3-N03 | waiting on supplier Stage 6 (C2 N01, N07). Blocked C3 predecessors: N02. |
| C3-N04 | waiting on supplier Stage 6 (C2 N01, N02, N03, N05, N10, N11). Blocked C3 predecessors: N01, N02. |
| C3-N05 | waiting on supplier Stage 6 (C2 N01, N02, N03, N04, N05, N07, N10). Blocked C3 predecessors: N01, N02, N04. |
| C3-N06 | waiting on supplier Stage 6 (C2 N01, N02, N03, N08, N10). Blocked C3 predecessors: N05, N02. |
| C3-N07 | waiting on supplier Stage 6 (C2 N01). |
| C3-N08 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N07. |
| C3-N09 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N08, N07. |
| C3-N10 | Complete; commit `41b9cdea`. |
| C3-N11 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N07. |
| C3-N12 | waiting on supplier Stage 6 (C2 N02, N25). Blocked C3 predecessors: N01. |
| C3-N13 | waiting on supplier Stage 6 (C2 N02, N27). Blocked C3 predecessors: N12, N01. |
| C3-N14 | waiting on supplier Stage 6 (C2 N27). Blocked C3 predecessors: N13, N02, N05, N06, N07. |
| C3-N15 | waiting on supplier Stage 6 (C2 N01, N27). Blocked C3 predecessors: N14, N07. |
| C3-N16 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N07, N08. |
| C3-N17 | waiting on supplier Stage 6 (C2 N01, N27). Blocked C3 predecessors: N07, N08, N13, N15, N16, N14. |
| C3-N18 | waiting on supplier Stage 6 (C2 N01, N27). Blocked C3 predecessors: N13, N17, N07, N11, N14, N15. |
| C3-N19 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N09, N07, N11. |
| C3-N20 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N07, N11. |
| C3-N21 | waiting on supplier Stage 6 (C2 N01, N27). Blocked C3 predecessors: N09, N17, N18, N19, N20, N07, N11, N15. |
| C3-N22 | waiting on supplier Stage 6 (C2 N01, N27). Blocked C3 predecessors: N11, N18, N21, N07. |
| C3-N23 | waiting on supplier Stage 6 (C2 N01, N27). Blocked C3 predecessors: N11, N13, N17, N22, N07, N15, N18. |
| C3-N24 | Complete; commit `b6f35046`. |
| C3-N25 | Complete; commit `4b4117e0`. |
| C3-N26 | Blocked C3 predecessors: N13, N17, N22, N23, N07, N15. |
| C3-N27 | waiting on supplier Stage 6 (C2 N01, N02, N03, N10, N26, N27). Blocked C3 predecessors: N01, N13, N17, N22, N23, N26, N12, N14, N16. |
| C3-N28 | waiting on supplier Stage 6 (C2 N01, N05, N27, N28). Blocked C3 predecessors: N04, N05, N06, N14, N15, N27, N07, N17, N26. |
| C3-N29 | Blocked C3 predecessors: N17, N22, N23, N26, N13, N18. |
| C3-N30 | Blocked C3 predecessors: N13, N17, N22, N23, N26, N27, N15. |
| C3-N31 | waiting on supplier Stage 6 (C2 N01, N25). Blocked C3 predecessors: N01, N03, N07. |
| C3-N32 | waiting on supplier Stage 6 (C2 N01). |
| C3-N33 | waiting on supplier Stage 6 (C2 N02, N27). Blocked C3 predecessors: N13, N30, N32, N15. |
| C3-N34 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N01, N32. |
| C3-N35 | waiting on supplier Stage 6 (C2 N01, N02, N03, N27). Blocked C3 predecessors: N15, N30, N31, N33, N34, N13, N26, N27. |
| C3-N36 | waiting on supplier Stage 6 (C2 N01). |
| C3-N37 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N34, N36, N07. |
| C3-N38 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N35, N36, N37, N26, N34. |
| C3-N39 | waiting on supplier Stage 6 (C2 N01, N02, N03, N10, N25). Blocked C3 predecessors: N01, N02, N31, N07, N34. |
| C3-N40 | waiting on supplier Stage 6 (C2 N01, N03, N27, N28). Blocked C3 predecessors: N27, N28, N35, N38, N39, N01, N12, N13, N14, N15, N26, N30. |
| C3-N41 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N13, N30, N35, N38, N07, N15, N17, N22, N26, N33. |
| C3-N42 | Complete; commit `ddc83f30`. |
| C3-N43 | waiting on supplier Stage 6 (C2 N02, N10). Blocked C3 predecessors: N01, N32. |
| C3-N44 | waiting on supplier Stage 6 (C2 N02, N27). Blocked C3 predecessors: N13, N30, N32, N33. |
| C3-N45 | waiting on supplier Stage 6 (C2 N01, N02, N27). Blocked C3 predecessors: N01, N15, N30, N33, N34, N38, N43, N44, N26, N28, N35. |
| C3-N46 | Blocked C3 predecessors: N13, N43, N44, N45, N14, N26, N30, N33. |
| C3-N47 | waiting on supplier Stage 6 (C2 N02, N03, N27). Blocked C3 predecessors: N35, N38, N40, N44, N45, N46, N13, N14, N15, N26, N27, N30, N33, N34, N39. |
| C3-N48 | waiting on supplier Stage 6 (C2 N01). Blocked C3 predecessors: N45, N46, N47, N07, N14, N26, N34, N35, N36, N37, N38. |

## Verification

All four independent boundaries are complete: 41 public outputs, four green boundary commits,
all focused checks and importing axiom probes passed. All 41 public types match the frozen
consumer types. The comprehensive build, chain and audits passed; exact lines appear below.
No Stage-5 or Stage-1–3 returns were necessary. The other 44 boundaries are blocked by C2,
directly or through C3 predecessors, as recorded above. The charged closure gate remains blocked.

## C3-N10 — Cyclic descent

- Destination: `Lib/Geometry/Complex/Surface/CyclicDescent.lean`; legacy header, exact recorded opens and namespace.
- Outputs: `ComplexGeometry.cyclic_character_descent`, `cyclicLineNorm`,
  `cyclic_line_eigenframe`, `cyclicAffineMap`, `cyclic_affine_invariant_section`.
- Proof: P012's character equation forces Taylor coefficients outside the residue class to vanish;
  the residue subseries converges on the power disc. Finite affine averaging supplies the invariant
  section and the normalized eigenframe, which is nonzero after shrinking. Division by that frame
  gives character descent; cancellation off zero and analytic uniqueness give uniqueness downstairs.
- Helpers expose the coefficient, convergence and iteration calculations in P012; no new hypothesis.
- Registered in `Lib.lean`; every output probed in `Lib/AxiomAudit.lean`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Surface.CyclicDescent` — exit 0,
  `Build completed successfully (8706 jobs).`
- The recorded `hR` argument in `cyclic_affine_invariant_section` is redundant for this proof;
  its public signature is retained, producing an unused-variable warning.
- Axiom check: separate importing `N10Axioms.lean`, exit 0; all five outputs depend only on
  `[propext, Classical.choice, Quot.sound]`.
- Commit: `41b9cdea`.

## C3-N24 — Imaginary identity

- Destination: existing `Lib/Analysis/Complex/Mobius.lean`; exact narrow legacy declaration context.
- Output: `ComplexGeometry.imaginary_square_div`, with the recorded signature.
- Proof: P029's expansion after clearing the nonzero imaginary-part and norm-square denominators.
- Existing module registration retained; public output added to `Lib/AxiomAudit.lean`.
- Focused check: `lake.sh build Lib.Analysis.Complex.Mobius` — exit 0,
  `Build completed successfully (8707 jobs).` Existing file warnings are unchanged.
- Separate importing axiom probe: exit 0;
  `'ComplexGeometry.imaginary_square_div' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Commit: `b6f35046`.

## C3-N25 — Compact minimum and constant shift

- Destination: `Lib/Geometry/Complex/Cusp/Minimum.lean`; exact recorded import and narrow legacy context.
- Output: `ComplexGeometry.minimum_of_divergence`, with the recorded signature.
- Proof: choose a point outside D and use its value as the divergence threshold. The resulting
  neighborhood already excludes that point by strict inequality. Its compact complement has a
  minimum by the extreme-value theorem, and every point in the neighborhood has a larger value.
  Evaluating a constant shift at the minimum gives the exact positivity criterion in P030a.
- `hD` and `hDn` are redundant for this proof; their recorded binders remain unchanged.
- Registered in `Lib.lean`; public output probed in `Lib/AxiomAudit.lean`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.Minimum` — exit 0,
  `Build completed successfully (1865 jobs).`
- Separate importing axiom probe: exit 0;
  `'ComplexGeometry.minimum_of_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Commit: `4b4117e0`.

## C3-N42 — Integral translation defect

- Destination: `Lib/Topology/MappingTorus/TranslationDefect.lean`; exact recorded legacy header,
  namespace, scoped opens and `Lib.Topology.MappingTorus.Basic` import.
- Outputs: the following 34 names, all in namespace `ComplexGeometry`, exactly as ledger §3:

  ```text
  latticeLinearHomeomorph
  latticeLinearHomeomorph_mk
  affineLatticeHomeomorph
  AffineMappingTorus
  affineMappingTorusTopology
  affineMappingTorusMk
  affineMappingTorusMk_shift
  TranslationSection
  TranslationLift
  translationLift_exists
  latticeDifference
  TranslationCoinvariants
  translationDefect
  translationDefect_constant
  translationDefect_change_lift
  translationClass
  translationClass_of_lift
  translationHomeomorph
  translationHomeomorph_mk
  TranslationIsotopy
  zeroTranslation
  translationClass_isotopy_iff
  translationClass_zero_iff
  translationClass_surjective
  translation_isotopy_explicit
  translation_family_lift
  translation_family_zero_iff
  translation_family_isotopy
  TranslationSection.mk
  TranslationSection.value
  TranslationSection.covariance
  TranslationLift.mk
  TranslationLift.value
  TranslationLift.projects
  ```

- Proof: P056's discrete-lattice covering lifts the real line and the two parameter strips.
  Connectedness makes the lattice defect and the difference of lifts constant. Passing to
  coinvariants makes the class independent of the lift. Linear interpolation classifies translation
  isotopies; extending the straight segment by affine monodromy realizes every class. Scaling an
  exactly covariant lift gives the explicit homeomorphisms and subtraction inverses. The open
  mapping-torus quotient proves their joint continuity, including the radius parameter.
- Helpers expose these covering, interpolation, quotient and continuity calculations; no new
  mathematical premise or registered hypothesis.
- Registered in `Lib.lean`; all 34 public outputs probed in `Lib/AxiomAudit.lean`.
- Focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` — exit 0,
  `Build completed successfully (8733 jobs).`
- Separate importing axiom probe: exit 0; 34/34 axiom lines within
  `[propext, Classical.choice, Quot.sound]`.
- Exact consumer comparison: 34/34 pretty-printed types match the frozen Stage-5 all-boundaries
  consumer log after whitespace normalization. In particular the finite-dimensionality and lattice
  instances on theorems are preserved, while the general definitions retain their recorded types.
  The probe is `scratch/N42Axioms.lean` under the seat directory. Unused-instance warnings retain the
  frozen theorem context; the explicit-family theorem also retains its unused `hab` argument.
- Commit: `ddc83f30`.

## Actual C1 supplier signatures

The separate probe `scratch/C1Types.lean` imports the landed `Lib.Geometry.Complex.Quotient`.
It copies the five frozen signature contexts as expected-type wrappers, whose bodies call the actual
C1 declarations. It checks the actual names with `#check @`, checks their axioms, and compares
fully elaborated types after universe alpha-renaming plus the ordered binder-kind lists.
No supplier stand-in is declared or used. Exit 0; all five comparisons report `IDENTICAL`:

- `ComplexManifold.contDiffOn_infty_of_one` (C1 N01).
- `ComplexManifold.maxAtlas` (C1 N02); its quoted representation is retained in the comparison.
- `ComplexManifold.quotient_isManifold` (C1 N08).
- `ComplexManifold.quotient_atlas_unique` (C1 N08).
- `ComplexManifold.holomorphic_descent` (C1 N09).

All five actual axiom lists are subsets of `[propext, Classical.choice, Quot.sound]`.
No renaming or signature repair is required; the C2 recertification's mapping is the identity for
these five quotations. The completed four C3 boundaries use Mathlib and existing generic Lib APIs.

## Complete public-type comparison

All 41 public outputs of N10/N24/N25/N42 match their frozen Stage-5 importing-consumer types after
whitespace normalization: 34/34 in `N42Axioms.log` and 7/7 in `OtherTypes.log`. Expected types come
from `/home/goblin/seats/align-complex-C3/scratch/complete-interfaces/final-Center_Native_C3_AllBoundaries_InterfaceConsumerCheck.log`.
Each current probe imports the actual destination modules, with no interface provider.

## Charged closure gate: supplier-blocked

Both requested commands were run through the required wrapper and CPU affinity:

```text
lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.PeriodPlane Center.Native.Complex.constructedPeriodInput Shared.Proof.LCP
lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.PeriodPlane Center.Native.Complex.constructedPeriodInput Hopf
```

Both exit 1 with the same line:

```text
uncaught exception: object file '/home/goblin/hopf-stage6-complex-C3/.lake/build/lib/lean/Center/Native/Complex/PeriodPlane.olean' of module Center.Native.Complex.PeriodPlane does not exist
```

No charged C3 output exists: N27 and its prerequisite boundaries wait on C2. No zero native closure
count is claimed. The exact required closure gate remains for the resumed native construction.
This is a supplier wait, not an implemented-boundary failure or a return to Stage 5.

## Final standard checks

All commands used `taskset -c 16-19`, `/home/goblin/seats/stage6-complex-C3/lake.sh`, and
`GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`.

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (9852 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0,
  `Build completed successfully (9591 jobs).`
  The existing sanctioned warning at `Challenge.lean:42:8` remains; that file is unchanged.
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` — exit 0,
  `Build completed successfully (9835 jobs).`
- The standard and audit logs contain 7,968 axiom lists and 33 axiom-free lines. Every list is
  within `[propext, Classical.choice, Quot.sound]`; neither log contains `sorryAx`. The chain's
  one axiom list is also within the permitted three and its log contains no `sorryAx`.
- `python3 scripts/lib_stock_census.py --check` — exit 0,
  `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps: no forbidden imports from `Lib/`, `Shared/`, or `Center/`.
- `git diff --check`: clean. No changes under `Shared/Proof` or `Hopf/Proof`; `Challenge.lean`
  is unchanged. No new `sorry`, `axiom`, `opaque`, `native_decide`, or registered hypothesis.
- Ledger and textbook hashes rechecked after implementation: unchanged from the frozen hashes above.
- No shared-package guard failure, push, or merge. `SEAT.md` remains untracked and uncommitted.
- Native-only closure: both exact required commands exited 1 because the C2-dependent destination
  module is absent; the full error is recorded in the charged-closure section. No zero count claimed.

Logs and status files are in `/home/goblin/seats/stage6-complex-C3/scratch/`:
`standard.{log,status}`, `chain.{log,status}`, `audits.{log,status}`,
`closure-LCP.{log,status}`, and `closure-Hopf.{log,status}`. Per-boundary probes are
`N10Axioms`, `N24Axioms`, `N25Axioms`, and `N42Axioms` in the same directory.

## Resume point

Stop at the supplier boundary. The coordinator must integrate C2; this seat has not merged it.
A fresh implementation seat should begin at C3-N01, checking its landed C2 supplier signatures,
and proceed in ledger order while continuing independent available boundaries. N02, N07, N32 and
N36 are the other root waits. Preserve the four completed boundaries and their exact public types.
After constructing the charged outputs, rerun the two native-only closure commands above and the
standard gates. The 48-node packet is not complete: 4 FREE boundaries are complete, and the
remaining 21 FREE and 23 CHARGED boundaries wait on suppliers. Model: GPT-6 (Codex), effort xhigh.

## Resumed 2026-10-23

Model: GPT-6 (Codex); effort: xhigh. Author: Fabian Franz.
Worktree `/home/goblin/hopf-stage6-complex-C3-2`, branch `seat/stage6-complex-C3-2`.

Verified before editing:

- Starting HEAD: `8dbf00f97fb613faf3acdc4f0b6e4803f994a62a`, matching `8dbf00f9`.
- Amended ledger SHA-256: `54388c318711a2c0fccf001b5cb37e18fafd0369616fd243699654d639603267`, matching the independent re-freeze.
- Initial status: only untracked `SEAT.md`, which is excluded from every commit.
- Read the collaboration protocol, exact handoff, Stage 6, Stage 7, SEAT.md and coordinator rulings (a)/(f).
- The standing seat rule selects `/home/goblin/seats/stage6-complex-C3-2/scratch/` for scratch.
- The four earlier boundary sections and commits above are retained. Their supplier-wait status is historical; C2 is now landed.
- Every Lake invocation uses the guarded wrapper, required Git environment triple and `taskset -c 16-19`.

### Actual supplier signatures

N01: all 22 quoted supplier names resolve at HEAD. The amended contracts agree with the landed C2 exchange; its exact 279-output comparison is recorded in the C2 receipt, section “Exchange 2026-10-23”. The actual importing probe is `scratch/N01Suppliers.lean` (exit 0). It also certifies the additional landed helpers used for coordinate calculations, quotient-frame charts, and real smoothness under ruling (f). The following is its verbatim current-HEAD type transcript. No supplier is redeclared.

<details><summary>N01 actual supplier signatures</summary>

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
@ComplexGeometry.Bihol.{u_1, u_2, u_3,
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
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → Homeomorph.{u_1, u_2} X Y → Prop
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
@ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      (F : Type u_5) →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [NormedSpace.{0, u_5} ℂ F] →
                            ComplexGeometry.Atlas.{u_1, u_2} E B →
                              ComplexGeometry.RealForm.{u_3, u_4} V W → Type (max u_1 u_4)
@ComplexGeometry.HolomorphicPeriodFamily.plane.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R →
                                  B → Submodule.{0, u_4} ℂ W
@ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R →
                                  Type (max (max u_1 u_5) u_4)
@ComplexGeometry.QuotientFrame.mk.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R} →
                                  (domain : TopologicalSpace.Opens.{u_1} B) →
                                    (matrix : B → ContinuousLinearMap.{0, 0, u_4, u_5} (RingHom.id.{0} ℂ) W F) →
                                      ComplexGeometry.HolOn.{u_1, max u_5 u_4, u_2, max u_5 u_4}
                                          (ComplexGeometry.Atlas.charts.{u_1, u_2} a)
                                          inferInstance.{max (u_5 + 1) (u_4 + 1)} matrix ↑domain →
                                        (∀ (b : B),
                                            Membership.mem.{u_1, u_1} domain b →
                                              Function.Surjective.{u_4 + 1, u_5 + 1} ⇑(matrix b)) →
                                          (∀ (b : B),
                                              Membership.mem.{u_1, u_1} domain b →
                                                Eq.{u_4 + 1} (LinearMap.ker.{0, 0, u_4, u_5} ↑(matrix b))
                                                  (ComplexGeometry.HolomorphicPeriodFamily.plane.{u_1, u_2, u_3, u_4,
                                                      u_5}
                                                    P b)) →
                                            ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P
@ComplexGeometry.QuotientMatrixInput.{u_1, u_2, u_3, u_4, u_5,
    u_6} : {B : Type u_2} →
  [inst : TopologicalSpace.{u_2} B] →
    {E : Type u_3} →
      [inst_1 : NormedAddCommGroup.{u_3} E] →
        [inst_2 : NormedSpace.{0, u_3} ℂ E] →
          {V : Type u_4} →
            [inst_3 : NormedAddCommGroup.{u_4} V] →
              [inst_4 : NormedSpace.{0, u_4} ℝ V] →
                {W : Type u_5} →
                  [inst_5 : NormedAddCommGroup.{u_5} W] →
                    [inst_6 : NormedSpace.{0, u_5} ℂ W] →
                      {F : Type u_6} →
                        [inst_7 : NormedAddCommGroup.{u_6} F] →
                          [NormedSpace.{0, u_6} ℂ F] →
                            ComplexGeometry.Atlas.{u_2, u_3} E B →
                              ComplexGeometry.RealForm.{u_4, u_5} V W → Type (max (max (max (u_1 + 1) u_2) u_6) u_5)
@ComplexGeometry.QuotientMatrixInput.mk.{u_1, u_2, u_3, u_4, u_5,
    u_6} : {B : Type u_2} →
  [inst : TopologicalSpace.{u_2} B] →
    {E : Type u_3} →
      [inst_1 : NormedAddCommGroup.{u_3} E] →
        [inst_2 : NormedSpace.{0, u_3} ℂ E] →
          {V : Type u_4} →
            [inst_3 : NormedAddCommGroup.{u_4} V] →
              [inst_4 : NormedSpace.{0, u_4} ℝ V] →
                {W : Type u_5} →
                  [inst_5 : NormedAddCommGroup.{u_5} W] →
                    [inst_6 : NormedSpace.{0, u_5} ℂ W] →
                      {F : Type u_6} →
                        [inst_7 : NormedAddCommGroup.{u_6} F] →
                          [inst_8 : NormedSpace.{0, u_6} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_2, u_3} E B} →
                              {R : ComplexGeometry.RealForm.{u_4, u_5} V W} →
                                (Index : Type u_1) →
                                  (domain : Index → TopologicalSpace.Opens.{u_2} B) →
                                    (∀ (b : B), ∃ i, Membership.mem.{u_2, u_2} (domain i) b) →
                                      (matrix :
                                          Index → B → ContinuousLinearMap.{0, 0, u_5, u_6} (RingHom.id.{0} ℂ) W F) →
                                        (∀ (i : Index),
                                            ComplexGeometry.HolOn.{u_2, max u_6 u_5, u_3, max u_6 u_5}
                                              (ComplexGeometry.Atlas.charts.{u_2, u_3} a)
                                              inferInstance.{max (u_6 + 1) (u_5 + 1)} (matrix i) ↑(domain i)) →
                                          (∀ (i : Index) (b : B),
                                              Membership.mem.{u_2, u_2} (domain i) b →
                                                Function.Bijective.{u_4 + 1, u_6 + 1} fun v =>
                                                  (matrix i b) ((ComplexGeometry.RealForm.embed.{u_4, u_5} R) v)) →
                                            (∀ (i j : Index) (b : B),
                                                Membership.mem.{u_2, u_2} (domain i) b →
                                                  Membership.mem.{u_2, u_2} (domain j) b →
                                                    Eq.{u_5 + 1} (LinearMap.ker.{0, 0, u_5, u_6} ↑(matrix i b))
                                                      (LinearMap.ker.{0, 0, u_5, u_6} ↑(matrix j b))) →
                                              ComplexGeometry.QuotientMatrixInput.{u_1, u_2, u_3, u_4, u_5, u_6} a R
@ComplexGeometry.RealForm.embed.{u_1,
    u_2} : {V : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} V] →
    [inst_1 : NormedSpace.{0, u_1} ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup.{u_2} W] →
          [inst_3 : NormedSpace.{0, u_2} ℂ W] →
            ComplexGeometry.RealForm.{u_1, u_2} V W → ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} ℝ) V W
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
@ComplexGeometry.conjugate.{u_1,
    u_2} : {V : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} V] →
    [inst_1 : NormedSpace.{0, u_1} ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup.{u_2} W] →
          [inst_3 : NormedSpace.{0, u_2} ℂ W] →
            ComplexGeometry.RealForm.{u_1, u_2} V W → Submodule.{0, u_2} ℂ W → Submodule.{0, u_2} ℂ W
ComplexGeometry.normalizedCoordinate : (n : ℕ) →
  Matrix.{0, 0, 0} (Fin n) (Fin n) ℂ → Prod.{0, 0} (Fin n → ℝ) (Fin n → ℝ) → Fin n → ℂ
ComplexGeometry.normalizedPlane : (n : ℕ) →
  Matrix.{0, 0, 0} (Fin n) (Fin n) ℂ → Submodule.{0, 0} ℂ (Prod.{0, 0} (Fin n → ℂ) (Fin n → ℂ))
ComplexGeometry.normalizedQuotient : (n : ℕ) →
  Matrix.{0, 0, 0} (Fin n) (Fin n) ℂ →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℂ) (Prod.{0, 0} (Fin n → ℂ) (Fin n → ℂ)) (Fin n → ℂ)
ComplexGeometry.normalizedRealForm : (n : ℕ) →
  ComplexGeometry.RealForm.{0, 0} (Prod.{0, 0} (Fin n → ℝ) (Fin n → ℝ)) (Prod.{0, 0} (Fin n → ℂ) (Fin n → ℂ))
@ComplexGeometry.ofQuotientMatrices.{u_1, u_2, u_3, u_4, u_5,
    u_6} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            (a : ComplexGeometry.Atlas.{u_1, u_2} E B) →
                              (R : ComplexGeometry.RealForm.{u_3, u_4} V W) →
                                ComplexGeometry.QuotientMatrixInput.{u_6, u_1, u_2, u_3, u_4, u_5} a R →
                                  [FiniteDimensional.{0, u_2} ℂ E] →
                                    [FiniteDimensional.{0, u_3} ℝ V] →
                                      [FiniteDimensional.{0, u_4} ℂ W] →
                                        [FiniteDimensional.{0, u_5} ℂ F] →
                                          ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R
@ComplexGeometry.realProductCharts.{u_1, u_2,
    u_3} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              ComplexGeometry.Atlas.{u_1, u_2} E B →
                ChartedSpace.{max u_3 u_2, max u_3 u_1} (Prod.{u_2, u_3} E V) (Prod.{u_1, u_3} B V)
@ComplexGeometry.vectorAtlas.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R →
                                  [FiniteDimensional.{0, u_2} ℂ E] →
                                    [FiniteDimensional.{0, u_3} ℝ V] →
                                      [FiniteDimensional.{0, u_4} ℂ W] →
                                        [FiniteDimensional.{0, u_5} ℂ F] →
                                          ComplexGeometry.Atlas.{max u_3 u_1, max u_5 u_2} (Prod.{u_2, u_5} E F)
                                            (Prod.{u_1, u_3} B V)
ComplexGeometry.normalizedCoordinate_re_im : ∀ (n : ℕ) (Z : Matrix.{0, 0, 0} (Fin n) (Fin n) ℂ)
  (u : Prod.{0, 0} (Fin n → ℝ) (Fin n → ℝ)) (i : Fin n),
  Eq.{1} (ComplexGeometry.normalizedCoordinate n Z u i).re
      (HAdd.hAdd.{0, 0, 0} u.1 (Matrix.mulVec.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} Z Complex.re) u.2) i) ∧
    Eq.{1} (ComplexGeometry.normalizedCoordinate n Z u i).im
      (Matrix.mulVec.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} Z Complex.im) u.2 i)
ComplexGeometry.normalizedCoordinate_injective : ∀ (n : ℕ) (Z : Matrix.{0, 0, 0} (Fin n) (Fin n) ℂ),
  IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Z Complex.im)) →
    Function.Injective.{1, 1} (ComplexGeometry.normalizedCoordinate n Z)
ComplexGeometry.normalizedQuotient_apply : ∀ (n : ℕ) (Z : Matrix.{0, 0, 0} (Fin n) (Fin n) ℂ)
  (w : Prod.{0, 0} (Fin n → ℂ) (Fin n → ℂ)),
  Eq.{1} ((ComplexGeometry.normalizedQuotient n Z) w) (HAdd.hAdd.{0, 0, 0} w.1 (Matrix.mulVec.{0, 0, 0} Z w.2))
ComplexGeometry.normalizedRealForm_coordinates : ∀ (n : ℕ) (u : Prod.{0, 0} (Fin n → ℝ) (Fin n → ℝ))
  (w : Prod.{0, 0} (Fin n → ℂ) (Fin n → ℂ)),
  Eq.{1} ((ComplexGeometry.RealForm.embed.{0, 0} (ComplexGeometry.normalizedRealForm n)) u)
      (Prod.mk.{0, 0} (fun i => ↑(u.1 i)) fun i => ↑(u.2 i)) ∧
    Eq.{1} ((ComplexGeometry.RealForm.re.{0, 0} (ComplexGeometry.normalizedRealForm n)) w)
        (Prod.mk.{0, 0} (fun i => (w.1 i).re) fun i => (w.2 i).re) ∧
      Eq.{1} ((ComplexGeometry.RealForm.im.{0, 0} (ComplexGeometry.normalizedRealForm n)) w)
        (Prod.mk.{0, 0} (fun i => (w.1 i).im) fun i => (w.2 i).im)
ComplexGeometry.normalizedRealForm_conjMap : ∀ (n : ℕ) (w : Prod.{0, 0} (Fin n → ℂ) (Fin n → ℂ)),
  Eq.{1} ((ComplexGeometry.RealForm.conjMap.{0, 0} (ComplexGeometry.normalizedRealForm n)) w)
    (Prod.mk.{0, 0} (fun i => (starRingEnd.{0} ℂ) (w.1 i)) fun i => (starRingEnd.{0} ℂ) (w.2 i))
@ComplexGeometry.ofQuotientMatrices_kernel.{u_1, u_2, u_3, u_4, u_5,
    u_6} : ∀ {B : Type u_1} [inst : TopologicalSpace.{u_1} B] {E : Type u_2} [inst_1 : NormedAddCommGroup.{u_2} E]
  [inst_2 : NormedSpace.{0, u_2} ℂ E] [fdE : FiniteDimensional.{0, u_2} ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup.{u_3} V] [inst_4 : NormedSpace.{0, u_3} ℝ V] [fdV : FiniteDimensional.{0, u_3} ℝ V]
  {W : Type u_4} [inst_5 : NormedAddCommGroup.{u_4} W] [inst_6 : NormedSpace.{0, u_4} ℂ W]
  [fdW : FiniteDimensional.{0, u_4} ℂ W] {F : Type u_5} [inst_7 : NormedAddCommGroup.{u_5} F]
  [inst_8 : NormedSpace.{0, u_5} ℂ F] [fdF : FiniteDimensional.{0, u_5} ℂ F] (a : ComplexGeometry.Atlas.{u_1, u_2} E B)
  (R : ComplexGeometry.RealForm.{u_3, u_4} V W)
  (D : ComplexGeometry.QuotientMatrixInput.{u_6, u_1, u_2, u_3, u_4, u_5} a R)
  (i : ComplexGeometry.QuotientMatrixInput.Index.{u_6, u_1, u_2, u_3, u_4, u_5} D) (b : B),
  Membership.mem.{u_1, u_1} (ComplexGeometry.QuotientMatrixInput.domain.{u_6, u_1, u_2, u_3, u_4, u_5} D i) b →
    Eq.{u_4 + 1}
      (ComplexGeometry.HolomorphicPeriodFamily.plane.{u_1, u_2, u_3, u_4, u_5}
        (ComplexGeometry.ofQuotientMatrices.{u_1, u_2, u_3, u_4, u_5, u_6} a R D) b)
      (LinearMap.ker.{0, 0, u_4, u_5}
        ↑(ComplexGeometry.QuotientMatrixInput.matrix.{u_6, u_1, u_2, u_3, u_4, u_5} D i b))
@ComplexGeometry.real_bijective_kernel_period.{u_1, u_2,
    u_3} : ∀ {V : Type u_1} [inst : NormedAddCommGroup.{u_1} V] [inst_1 : NormedSpace.{0, u_1} ℝ V]
  [FiniteDimensional.{0, u_1} ℝ V] {W : Type u_2} [inst_3 : NormedAddCommGroup.{u_2} W]
  [inst_4 : NormedSpace.{0, u_2} ℂ W] [FiniteDimensional.{0, u_2} ℂ W] {F : Type u_3}
  [inst_6 : NormedAddCommGroup.{u_3} F] [inst_7 : NormedSpace.{0, u_3} ℂ F] [FiniteDimensional.{0, u_3} ℂ F]
  (R : ComplexGeometry.RealForm.{u_1, u_2} V W) (L : ContinuousLinearMap.{0, 0, u_2, u_3} (RingHom.id.{0} ℂ) W F),
  (Function.Bijective.{u_1 + 1, u_3 + 1} fun v => L ((ComplexGeometry.RealForm.embed.{u_1, u_2} R) v)) →
    Function.Surjective.{u_2 + 1, u_3 + 1} ⇑L ∧
      IsCompl.{u_2} (LinearMap.ker.{0, 0, u_2, u_3} ↑L)
          (ComplexGeometry.conjugate.{u_1, u_2} R (LinearMap.ker.{0, 0, u_2, u_3} ↑L)) ∧
        Eq.{1} (Module.finrank.{0, u_2} ℂ ↥(LinearMap.ker.{0, 0, u_2, u_3} ↑L)) (Module.finrank.{0, u_3} ℂ F)
@ComplexGeometry.vectorAtlas_real_compatible.{u_1, u_2, u_3, u_4,
    u_5} : ∀ {B : Type u_1} [inst : TopologicalSpace.{u_1} B] {E : Type u_2} [inst_1 : NormedAddCommGroup.{u_2} E]
  [inst_2 : NormedSpace.{0, u_2} ℂ E] [fdE : FiniteDimensional.{0, u_2} ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup.{u_3} V] [inst_4 : NormedSpace.{0, u_3} ℝ V] [fdV : FiniteDimensional.{0, u_3} ℝ V]
  {W : Type u_4} [inst_5 : NormedAddCommGroup.{u_4} W] [inst_6 : NormedSpace.{0, u_4} ℂ W]
  [fdW : FiniteDimensional.{0, u_4} ℂ W] {F : Type u_5} [inst_7 : NormedAddCommGroup.{u_5} F]
  [inst_8 : NormedSpace.{0, u_5} ℂ F] [fdF : FiniteDimensional.{0, u_5} ℂ F] {a : ComplexGeometry.Atlas.{u_1, u_2} E B}
  {R : ComplexGeometry.RealForm.{u_3, u_4} V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R),
  ComplexGeometry.Smooth.{max u_1 u_3, max u_1 u_3, max u_2 u_5, max u_2 u_3}
      (ComplexGeometry.Atlas.charts.{max u_1 u_3, max u_2 u_5}
        (ComplexGeometry.vectorAtlas.{u_1, u_2, u_3, u_4, u_5} P))
      (ComplexGeometry.realProductCharts.{u_1, u_2, u_3} a) id.{max (u_1 + 1) (u_3 + 1)} ∧
    ComplexGeometry.Smooth.{max u_1 u_3, max u_1 u_3, max u_2 u_3, max u_2 u_5}
      (ComplexGeometry.realProductCharts.{u_1, u_2, u_3} a)
      (ComplexGeometry.Atlas.charts.{max u_1 u_3, max u_2 u_5}
        (ComplexGeometry.vectorAtlas.{u_1, u_2, u_3, u_4, u_5} P))
      id.{max (u_1 + 1) (u_3 + 1)}
@ComplexGeometry.vector_sections_fibres.{u_1, u_2, u_3, u_4,
    u_5} : ∀ {B : Type u_1} [inst : TopologicalSpace.{u_1} B] {E : Type u_2} [inst_1 : NormedAddCommGroup.{u_2} E]
  [inst_2 : NormedSpace.{0, u_2} ℂ E] [fdE : FiniteDimensional.{0, u_2} ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup.{u_3} V] [inst_4 : NormedSpace.{0, u_3} ℝ V] [fdV : FiniteDimensional.{0, u_3} ℝ V]
  {W : Type u_4} [inst_5 : NormedAddCommGroup.{u_4} W] [inst_6 : NormedSpace.{0, u_4} ℂ W]
  [fdW : FiniteDimensional.{0, u_4} ℂ W] {F : Type u_5} [inst_7 : NormedAddCommGroup.{u_5} F]
  [inst_8 : NormedSpace.{0, u_5} ℂ F] [fdF : FiniteDimensional.{0, u_5} ℂ F] {a : ComplexGeometry.Atlas.{u_1, u_2} E B}
  {R : ComplexGeometry.RealForm.{u_3, u_4} V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R),
  (∀ (x : V),
      ComplexGeometry.Hol.{u_1, max u_1 u_3, u_2, max u_2 u_5} (ComplexGeometry.Atlas.charts.{u_1, u_2} a)
        (ComplexGeometry.Atlas.charts.{max u_1 u_3, max u_2 u_5}
          (ComplexGeometry.vectorAtlas.{u_1, u_2, u_3, u_4, u_5} P))
        fun b => Prod.mk.{u_1, u_3} b x) ∧
    ∀ (b : B),
      ComplexGeometry.Hol.{u_3, max u_1 u_3, u_5, max u_2 u_5}
        (ComplexGeometry.Atlas.charts.{u_3, u_5} (ComplexGeometry.fibreAtlas.{u_1, u_2, u_3, u_4, u_5} P b))
        (ComplexGeometry.Atlas.charts.{max u_1 u_3, max u_2 u_5}
          (ComplexGeometry.vectorAtlas.{u_1, u_2, u_3, u_4, u_5} P))
        fun x => Prod.mk.{u_1, u_3} b x
@ComplexGeometry.mem_conjugate_iff.{u_1,
    u_2} : ∀ {V : Type u_1} [inst : NormedAddCommGroup.{u_1} V] [inst_1 : NormedSpace.{0, u_1} ℝ V] {W : Type u_2}
  [inst_2 : NormedAddCommGroup.{u_2} W] [inst_3 : NormedSpace.{0, u_2} ℂ W]
  (R : ComplexGeometry.RealForm.{u_1, u_2} V W) (P : Submodule.{0, u_2} ℂ W) (w : W),
  Membership.mem.{u_2, u_2} (ComplexGeometry.conjugate.{u_1, u_2} R P) w ↔
    Membership.mem.{u_2, u_2} P ((ComplexGeometry.RealForm.conjMap.{u_1, u_2} R) w)
@ComplexGeometry.RealForm.conjMap_embed.{u_1,
    u_2} : ∀ {V : Type u_1} [inst : NormedAddCommGroup.{u_1} V] [inst_1 : NormedSpace.{0, u_1} ℝ V] {W : Type u_2}
  [inst_2 : NormedAddCommGroup.{u_2} W] [inst_3 : NormedSpace.{0, u_2} ℂ W]
  (R : ComplexGeometry.RealForm.{u_1, u_2} V W) (v : V),
  Eq.{u_2 + 1} ((ComplexGeometry.RealForm.conjMap.{u_1, u_2} R) ((ComplexGeometry.RealForm.embed.{u_1, u_2} R) v))
    ((ComplexGeometry.RealForm.embed.{u_1, u_2} R) v)
@ComplexGeometry.RealForm.re_embed.{u_1,
    u_2} : ∀ {V : Type u_1} [inst : NormedAddCommGroup.{u_1} V] [inst_1 : NormedSpace.{0, u_1} ℝ V] {W : Type u_2}
  [inst_2 : NormedAddCommGroup.{u_2} W] [inst_3 : NormedSpace.{0, u_2} ℂ W]
  (self : ComplexGeometry.RealForm.{u_1, u_2} V W) (v : V),
  Eq.{u_1 + 1} ((ComplexGeometry.RealForm.re.{u_1, u_2} self) ((ComplexGeometry.RealForm.embed.{u_1, u_2} self) v)) v
@ComplexGeometry.frameRealEquiv.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R) →
                                  (Q : ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P) →
                                    (b : B) →
                                      Membership.mem.{u_1, u_1}
                                          (ComplexGeometry.QuotientFrame.domain.{u_1, u_2, u_3, u_4, u_5} Q) b →
                                        [FiniteDimensional.{0, u_2} ℂ E] →
                                          [FiniteDimensional.{0, u_3} ℝ V] →
                                            [FiniteDimensional.{0, u_4} ℂ W] →
                                              [FiniteDimensional.{0, u_5} ℂ F] →
                                                ContinuousLinearEquiv.{0, 0, u_3, u_5} (RingHom.id.{0} ℝ) V F
@ComplexGeometry.frameRealEquiv_apply.{u_1, u_2, u_3, u_4,
    u_5} : ∀ {B : Type u_1} [inst : TopologicalSpace.{u_1} B] {E : Type u_2} [inst_1 : NormedAddCommGroup.{u_2} E]
  [inst_2 : NormedSpace.{0, u_2} ℂ E] [fdE : FiniteDimensional.{0, u_2} ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup.{u_3} V] [inst_4 : NormedSpace.{0, u_3} ℝ V] [fdV : FiniteDimensional.{0, u_3} ℝ V]
  {W : Type u_4} [inst_5 : NormedAddCommGroup.{u_4} W] [inst_6 : NormedSpace.{0, u_4} ℂ W]
  [fdW : FiniteDimensional.{0, u_4} ℂ W] {F : Type u_5} [inst_7 : NormedAddCommGroup.{u_5} F]
  [inst_8 : NormedSpace.{0, u_5} ℂ F] [fdF : FiniteDimensional.{0, u_5} ℂ F] {a : ComplexGeometry.Atlas.{u_1, u_2} E B}
  {R : ComplexGeometry.RealForm.{u_3, u_4} V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R)
  (Q : ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P) (b : B)
  (hb : Membership.mem.{u_1, u_1} (ComplexGeometry.QuotientFrame.domain.{u_1, u_2, u_3, u_4, u_5} Q) b) (x : V),
  Eq.{u_5 + 1} ((ComplexGeometry.frameRealEquiv.{u_1, u_2, u_3, u_4, u_5} P Q b hb) x)
    ((ComplexGeometry.QuotientFrame.matrix.{u_1, u_2, u_3, u_4, u_5} Q b)
      ((ComplexGeometry.RealForm.embed.{u_3, u_4} R) x))
@ComplexGeometry.restrictEmbed.{u_1, u_2,
    u_3} : {V : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} V] →
    [inst_1 : NormedSpace.{0, u_1} ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup.{u_2} W] →
          [inst_3 : NormedSpace.{0, u_2} ℂ W] →
            {F : Type u_3} →
              [inst_4 : NormedAddCommGroup.{u_3} F] →
                [inst_5 : NormedSpace.{0, u_3} ℂ F] →
                  ComplexGeometry.RealForm.{u_1, u_2} V W →
                    ContinuousLinearMap.{0, 0, max u_3 u_2, max u_3 u_1} (RingHom.id.{0} ℝ)
                      (ContinuousLinearMap.{0, 0, u_2, u_3} (RingHom.id.{0} ℂ) W F)
                      (ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} ℝ) V F)
@ComplexGeometry.periodChart.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R) →
                                  (Q : ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P) →
                                    (e : OpenPartialHomeomorph.{u_1, u_2} B E) →
                                      PartialEquiv.source.{u_1, u_2}
                                            (PartialHomeomorph.toPartialEquiv.{u_1, u_2}
                                              (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, u_2} e)) ⊆
                                          ↑(ComplexGeometry.QuotientFrame.domain.{u_1, u_2, u_3, u_4, u_5} Q) →
                                        [FiniteDimensional.{0, u_2} ℂ E] →
                                          [FiniteDimensional.{0, u_3} ℝ V] →
                                            [FiniteDimensional.{0, u_4} ℂ W] →
                                              [FiniteDimensional.{0, u_5} ℂ F] →
                                                OpenPartialHomeomorph.{max u_3 u_1, max u_5 u_2} (Prod.{u_1, u_3} B V)
                                                  (Prod.{u_2, u_5} E F)
@ComplexGeometry.frameRealMap.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R) →
                                  ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P →
                                    B → ContinuousLinearMap.{0, 0, u_3, u_5} (RingHom.id.{0} ℝ) V F
@ComplexGeometry.inverse_frameRealMap.{u_1, u_2, u_3, u_4,
    u_5} : ∀ {B : Type u_1} [inst : TopologicalSpace.{u_1} B] {E : Type u_2} [inst_1 : NormedAddCommGroup.{u_2} E]
  [inst_2 : NormedSpace.{0, u_2} ℂ E] [fdE : FiniteDimensional.{0, u_2} ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup.{u_3} V] [inst_4 : NormedSpace.{0, u_3} ℝ V] [fdV : FiniteDimensional.{0, u_3} ℝ V]
  {W : Type u_4} [inst_5 : NormedAddCommGroup.{u_4} W] [inst_6 : NormedSpace.{0, u_4} ℂ W]
  [fdW : FiniteDimensional.{0, u_4} ℂ W] {F : Type u_5} [inst_7 : NormedAddCommGroup.{u_5} F]
  [inst_8 : NormedSpace.{0, u_5} ℂ F] [fdF : FiniteDimensional.{0, u_5} ℂ F] {a : ComplexGeometry.Atlas.{u_1, u_2} E B}
  {R : ComplexGeometry.RealForm.{u_3, u_4} V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R)
  (Q : ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P) (b : B)
  (hb : Membership.mem.{u_1, u_1} (ComplexGeometry.QuotientFrame.domain.{u_1, u_2, u_3, u_4, u_5} Q) b),
  Eq.{max (u_5 + 1) (u_3 + 1)}
    (ContinuousLinearMap.inverse.{0, u_3, u_5} (ComplexGeometry.frameRealMap.{u_1, u_2, u_3, u_4, u_5} P Q b))
    ↑(ContinuousLinearEquiv.symm.{0, 0, u_3, u_5} (ComplexGeometry.frameRealEquiv.{u_1, u_2, u_3, u_4, u_5} P Q b hb))
@ComplexGeometry.periodChart_mem_maximalAtlas.{u_1, u_2, u_3, u_4,
    u_5} : ∀ {B : Type u_1} [inst : TopologicalSpace.{u_1} B] {E : Type u_2} [inst_1 : NormedAddCommGroup.{u_2} E]
  [inst_2 : NormedSpace.{0, u_2} ℂ E] [fdE : FiniteDimensional.{0, u_2} ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup.{u_3} V] [inst_4 : NormedSpace.{0, u_3} ℝ V] [fdV : FiniteDimensional.{0, u_3} ℝ V]
  {W : Type u_4} [inst_5 : NormedAddCommGroup.{u_4} W] [inst_6 : NormedSpace.{0, u_4} ℂ W]
  [fdW : FiniteDimensional.{0, u_4} ℂ W] {F : Type u_5} [inst_7 : NormedAddCommGroup.{u_5} F]
  [inst_8 : NormedSpace.{0, u_5} ℂ F] [fdF : FiniteDimensional.{0, u_5} ℂ F] {a : ComplexGeometry.Atlas.{u_1, u_2} E B}
  {R : ComplexGeometry.RealForm.{u_3, u_4} V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R)
  (Q : ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P) (e : OpenPartialHomeomorph.{u_1, u_2} B E)
  (he :
    PartialEquiv.source.{u_1, u_2}
        (PartialHomeomorph.toPartialEquiv.{u_1, u_2} (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, u_2} e)) ⊆
      ↑(ComplexGeometry.QuotientFrame.domain.{u_1, u_2, u_3, u_4, u_5} Q)),
  Membership.mem.{max u_1 u_2, max u_1 u_2}
      (IsManifold.maximalAtlas.{0, u_2, u_2, u_1} (modelWithCornersSelf.{0, u_2} ℂ E) 1 B) e →
    Membership.mem.{max (max (max u_5 u_3) u_2) u_1, max (max (max u_1 u_2) u_5) u_3}
      (IsManifold.maximalAtlas.{0, max u_2 u_5, max u_2 u_5, max u_3 u_1}
        (modelWithCornersSelf.{0, max u_5 u_2} ℂ (Prod.{u_2, u_5} E F)) 1 (Prod.{u_1, u_3} B V))
      (ComplexGeometry.periodChart.{u_1, u_2, u_3, u_4, u_5} P Q e he)
@ComplexGeometry.hol_real.{u_1, u_2, u_3,
    u_4} : ∀ {X : Type u_3} [inst : NormedAddCommGroup.{u_3} X] [inst_1 : NormedSpace.{0, u_3} ℂ X]
  [FiniteDimensional.{0, u_3} ℂ X] {Y : Type u_4} [inst_3 : NormedAddCommGroup.{u_4} Y]
  [inst_4 : NormedSpace.{0, u_4} ℂ Y] [FiniteDimensional.{0, u_4} ℂ Y] {M : Type u_1}
  [inst_6 : TopologicalSpace.{u_1} M] {N : Type u_2} [inst_7 : TopologicalSpace.{u_2} N]
  (cM : ChartedSpace.{u_3, u_1} X M) (cN : ChartedSpace.{u_4, u_2} Y N) {f : M → N},
  ComplexGeometry.Hol.{u_1, u_2, u_3, u_4} cM cN f → ComplexGeometry.Smooth.{u_1, u_2, u_3, u_4} cM cN f
```

</details>

## C3-N01 — Real period graphs

- Commit: `cd3cdeaf`.
- Destination: `Lib/Geometry/Complex/PeriodPlane/Graph.lean`, with the recorded ordinary import, namespace, scoped opens and noncomputable context.
- All 30 ledger outputs are implemented:

```text
ComplexGeometry.realGraphPeriod
ComplexGeometry.realGraphInverse
ComplexGeometry.realGraphPeriod_bijective_iff
ComplexGeometry.realGraphInverse_left
ComplexGeometry.realGraphInverse_right
ComplexGeometry.GraphReal
ComplexGeometry.GraphComplex
ComplexGeometry.graphBlockExchange
ComplexGeometry.graphQuotient
ComplexGeometry.originalGraphPlane
ComplexGeometry.graphQuotient_apply
ComplexGeometry.originalGraphPlane_exchange
ComplexGeometry.originalGraphPlane_mem
ComplexGeometry.originalGraphPlane_conjugate
ComplexGeometry.originalGraphPlane_transverse_iff
ComplexGeometry.graphQuotient_real
ComplexGeometry.originalGraphFrame
ComplexGeometry.originalGraphFrame_apply
ComplexGeometry.originalGraphMatrixInput
ComplexGeometry.originalGraphFamily
ComplexGeometry.originalGraphFamily_plane
ComplexGeometry.originalGraphQuotientFrame
ComplexGeometry.originalGraphFamily_frame
ComplexGeometry.originalGraphAtlas
ComplexGeometry.originalGraphAtlas_compatible
ComplexGeometry.originalGraphAtlas_sections
ComplexGeometry.originalGraphCoordinate
ComplexGeometry.originalGraphProductCharts
ComplexGeometry.originalGraphCoordinate_biholomorphic
ComplexGeometry.originalGraphCoordinate_smooth
```

- P003–P004: the real/imaginary coordinate equations give the inverse and determinant criterion. The block exchange identifies the graph kernel; conjugation and real transversality give the complement criterion. Holomorphic quotient matrices construct the family, and their graph frames identify its planes. Period charts give the global biholomorphism and real smooth compatibility.
- The coordinate homeomorphism and matrix-input definition retain exactly the recorded binders, without an extra finite-dimensionality assumption on the base model. The linear-map and continuity helpers expose these coordinate calculations.
- Registered append-only in `Lib.lean`; all 30 public outputs probed in `Lib/AxiomAudit.lean`.
- Focused check: `lake.sh build Lib.Geometry.Complex.PeriodPlane.Graph` — exit 0, `Build completed successfully (8744 jobs).`
- Importing probe `N01Axioms.lean` — exit 0; all 30 axiom reports are within `[propext, Classical.choice, Quot.sound]`.
- Exact public types: 30/30 match the amended `C3_Recert.log` importing-consumer transcript after namespace-prefix removal and whitespace normalization; 0 mismatches.
- The recorded class-valued `originalGraphProductCharts` definition produces the expected semireducibility warning; no visibility or reducibility annotation was changed.
- No return, new premise, or supplier edit.

## C3-N02 — Holomorphic action hypotheses

- Commit: `76f1c5f9`.
- Destination: `Lib/Geometry/Complex/Affine/ConstantAction.lean`, with the recorded import and declaration context.
- All 14 public outputs:

```text
ComplexGeometry.ConstantAffineAction
ComplexGeometry.ConstantAffineAction.action
ComplexGeometry.ConstantAffineAction.shift_one
ComplexGeometry.ConstantAffineAction.shift_inv
ComplexGeometry.ConstantAffineAction.baseHomeomorph
ComplexGeometry.ConstantAffineAction.base_biholomorphic
ComplexGeometry.ConstantAffineAction.action_apply
ComplexGeometry.CompactTransporterFinite
ComplexGeometry.compactTransporterFinite_iff
ComplexGeometry.ConstantAffineAction.mk
ComplexGeometry.ConstantAffineAction.linear
ComplexGeometry.ConstantAffineAction.shift
ComplexGeometry.ConstantAffineAction.shift_mul
ComplexGeometry.ConstantAffineAction.base_holomorphic
```

- P004a: the affine cocycle yields the identity and composition laws and the inverse shift formula. The base maps and their inverses are holomorphic. The compact-transporter condition is exactly Mathlib's properly discontinuous action predicate.
- All four quoted C2 supplier signatures were certified in N01; no additional project helper is used.
- Registered in `Lib.lean`; every public output is probed in `Lib/AxiomAudit.lean`.
- Focused check: `lake.sh build Lib.Geometry.Complex.Affine.ConstantAction` — exit 0, `Build completed successfully (8717 jobs).`
- Importing probe `N02Axioms.lean` — exit 0; all 14 axiom reports are within `[propext, Classical.choice, Quot.sound]`.
- Exact public types: 14/14 match the amended importing-consumer transcript; 0 mismatches.
- The recorded class-valued action definition retains its semireducibility warning. No return or new hypothesis.

## C3-N03 — RETURN: separation assumptions of the associated atlas

**Stage 5 return, C3-N03**, at `ComplexGeometry.flatAssociatedAtlas`; no boundary commit or public output is claimed. The frozen definition's elaborated type omits `[T2Space B]`, `[LocallyCompactSpace B]`, `[SecondCountableTopology B]`, `[ContinuousConstSMul G B]` and the finite-dimensionality instances that surround it in the section. Only its two explicit action hypotheses survive. This is visible in the amended importing-consumer transcript (`C3_Recert.log`, lines 1285–1289):

```lean
ComplexGeometry.flatAssociatedAtlas.{uB, uE, uW, uG}
    {B : Type uB} [TopologicalSpace B] {E : Type uE}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {a : ComplexGeometry.Atlas E B} {G : Type uG} [Group G] [MulAction G B]
    (D : ComplexGeometry.FlatLinearData a W G)
    [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] :
    ComplexGeometry.Atlas (E × W) (ComplexGeometry.FlatAssociated D)
```

The recorded supplier `free_quotient_topology` requires the separation and local-compactness assumptions. An implementation using it captures additional binders and does not inhabit the frozen public type. `flatLocalChart` has the same binder omission (consumer lines 1326–1330). The earlier N01 coordinate construction could be made independent of its omitted finite-dimensionality premise; the separation issue here cannot be resolved by that coordinate argument.

**Mathematical escalation to Stage 1–3 if the unrestricted atlas type is intended:** a non-Hausdorff complex surface obtained by doubling the origin of ℂ² admits the free holomorphic involution that interchanges the two origins and sends each nonzero vector to its negative. The finite group satisfies the compact-transporter condition. With zero fibre, its associated quotient is ℂ²/{±1}, whose cone point is not a real four-manifold (its link is ℝP³, with nonzero torsion local homology). Hence a general atlas of the displayed model cannot be inferred without a separation condition. This is a mathematical obstruction, not a Lean proof of the counterexample. P004a/P005 expressly work with Hausdorff manifolds. Stage 5 must preserve those assumptions in the actual constructor type before Stage 6 resumes this boundary.

No replacement signature, assumption, or partial public module is committed. The attempted elementary action/quotient prefix is preserved only as `scratch/N03-partial.lean`; it is not registered or a completed boundary. The frozen ledger and all suppliers are unchanged.

N03 supplier probe: `scratch/N03Suppliers.lean` — exit 0. All quoted names resolve, including the unchanged C2 N07 quotient contract. The current-HEAD signatures are:

<details><summary>N03 actual supplier signatures</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@ComplexGeometry.quotientAtlas : {E : Type u_4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u_1} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type u_2} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type u_3} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q
@ComplexGeometry.free_quotient_topology : ∀ {G : Type u_1} [inst : Group G] {M : Type u_2} [inst_1 : TopologicalSpace M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [inst_5 : MulAction G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [ProperlyDiscontinuousSMul G M],
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G M)
@ComplexGeometry.quotient_hol_iff : ∀ {E : Type u_5} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q] {G : Type u_3}
  [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) {F : Type u_6}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F] {Y : Type u_4} [inst_8 : TopologicalSpace Y]
  (b : ComplexGeometry.Atlas F Y) (f : Q → Y),
  ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts f ↔
    ComplexGeometry.Hol a.charts b.charts (f ∘ q)
@ComplexGeometry.quotient_locally_biholomorphic : ∀ {E : Type u_4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q]
  {G : Type u_3} [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  ComplexGeometry.Hol a.charts (ComplexGeometry.quotientAtlas a hq hG).charts q ∧
    ∀ (x : M),
      ComplexGeometry.HolOn (ComplexGeometry.quotientAtlas a hq hG).charts a.charts
        (↑(CoveringQuotient.localInverse hq x)) (CoveringQuotient.localInverse hq x).source
@ComplexGeometry.quotientAtlas_charts : ∀ {E : Type u_4} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q] {G : Type u_3}
  [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  (ComplexGeometry.quotientAtlas a hq hG).charts = CoveringQuotient.chartedSpace hq
@ComplexManifold.holomorphic_lift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type u_4} [inst_7 : TopologicalSpace Q]
  {G : Type u_5} [inst_8 : Group G] [inst_9 : MulAction G M] {Z : Type u_6} [inst_10 : TopologicalSpace Z]
  [inst_11 : ChartedSpace F Z] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : Z → M),
      Continuous f →
        ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 (q ∘ f) →
          ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 f
@ComplexManifold.holomorphic_descent : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type u_4} [inst_7 : TopologicalSpace Q]
  {G : Type u_5} [inst_8 : Group G] [inst_9 : MulAction G M] {Z : Type u_6} [inst_10 : TopologicalSpace Z]
  [inst_11 : ChartedSpace F Z] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : M → Z),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f →
        (∀ (g : G) (x : M), f (g • x) = f x) →
          ∃! Φ, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 Φ ∧ ∀ (x : M), Φ (q x) = f x
@eventuallyEq_of_localHomeomorph_comp_eq : ∀ {X : Type u_1} {Y : Type u_2} {Z : Type u_3} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] [inst_2 : TopologicalSpace Z] {q : X → Y},
  IsLocalHomeomorph q →
    ∀ {f g : Z → X} {z : Z},
      ContinuousAt f z → ContinuousAt g z → f z = g z → (∀ᶠ (w : Z) in nhds z, q (f w) = q (g w)) → f =ᶠ[nhds z] g
@CoveringQuotient.project_localInverse : ∀ {M : Type u_1} {Q : Type u_2} {G : Type u_3} [inst : TopologicalSpace M]
  [inst_1 : TopologicalSpace Q] [inst_2 : Group G] [inst_3 : MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (x : M) {y : Q}, y ∈ (CoveringQuotient.localInverse hq x).source → q (↑(CoveringQuotient.localInverse hq x) y) = y
@CoveringQuotient.localInverse_symm : ∀ {M : Type u_1} {Q : Type u_2} {G : Type u_3} [inst : TopologicalSpace M]
  [inst_1 : TopologicalSpace Q] [inst_2 : Group G] [inst_3 : MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (x : M), ↑(CoveringQuotient.localInverse hq x).symm = q
```

</details>

Dependent boundaries stopped by this return: C3-N31, C3-N35, C3-N38, C3-N39, C3-N40, C3-N41, C3-N45, C3-N46, C3-N47, C3-N48. Continue at independent C3-N04.

## C3-N04 — Affine holomorphy

- Commit: `d1c12ef1`.
- Destination: `Lib/Geometry/Complex/Affine/PeriodMap.lean`, exact ordinary imports and declaration context.
- All five public outputs:

```text
ComplexGeometry.constantAffineHomeomorph
ComplexGeometry.constantAffine_constant_section
ComplexGeometry.constantAffine_biholomorphic
ComplexGeometry.constantAffine_holomorphic
ComplexGeometry.constantAffine_frame_equation
```

- P006: the affine homeomorphism has the specified inverse. Constant real shifts give holomorphic affine sections. C2's affine biholomorphism theorem supplies holomorphy, and its covariance equation gives the frame matrices. Their conjugation by the real period isomorphisms proves bijectivity; linearity supplies the translation term.
- Focused check: `lake.sh build Lib.Geometry.Complex.Affine.PeriodMap` — exit 0, `Build completed successfully (8746 jobs).`
- Separate importing probe `N04Axioms.lean` — exit 0; 5/5 public types match the amended consumer and every axiom report is within `[propext, Classical.choice, Quot.sound]`.
- Registered append-only in `Lib.lean` and `Lib/AxiomAudit.lean`. No new hypothesis or return.
- Actual supplier probe `N04Suppliers.lean` — exit 0; the quoted covariance and affine-section contracts and the landed affine-biholomorphism/frame helpers resolve with these current-HEAD types:

<details><summary>N04 actual supplier signatures</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.Covariant : {B : Type u_4} →
  [inst : TopologicalSpace B] →
    {E : Type u_5} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_6} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_7} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_8} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {B' : Type u_1} →
                              [inst_9 : TopologicalSpace B'] →
                                {E' : Type u_2} →
                                  [inst_10 : NormedAddCommGroup E'] →
                                    [inst_11 : NormedSpace ℂ E'] →
                                      {V' : Type u_3} →
                                        [inst_12 : NormedAddCommGroup V'] →
                                          [inst_13 : NormedSpace ℝ V'] →
                                            {W' : Type u_7} →
                                              [inst_14 : NormedAddCommGroup W'] →
                                                [inst_15 : NormedSpace ℂ W'] →
                                                  {F' : Type u_8} →
                                                    [inst_16 : NormedAddCommGroup F'] →
                                                      [inst_17 : NormedSpace ℂ F'] →
                                                        {a : ComplexGeometry.Atlas E B} →
                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                            {R : ComplexGeometry.RealForm V W} →
                                                              {R' : ComplexGeometry.RealForm V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                    (B → B') → (V →L[ℝ] V') → Prop
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@ComplexGeometry.HolomorphicAffineSection : {B : Type u_4} →
  [inst : TopologicalSpace B] →
    {E : Type u_5} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {B' : Type u_1} →
            [inst_3 : TopologicalSpace B'] →
              {E' : Type u_2} →
                [inst_4 : NormedAddCommGroup E'] →
                  [inst_5 : NormedSpace ℂ E'] →
                    {V' : Type u_3} →
                      [inst_6 : NormedAddCommGroup V'] →
                        [inst_7 : NormedSpace ℝ V'] →
                          {W' : Type u_6} →
                            [inst_8 : NormedAddCommGroup W'] →
                              [inst_9 : NormedSpace ℂ W'] →
                                {F' : Type u_7} →
                                  [inst_10 : NormedAddCommGroup F'] →
                                    [inst_11 : NormedSpace ℂ F'] →
                                      {a : ComplexGeometry.Atlas E B} →
                                        {a' : ComplexGeometry.Atlas E' B'} →
                                          {R' : ComplexGeometry.RealForm V' W'} →
                                            ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                              (B → B') → (B → V') → Prop
@ComplexGeometry.HolomorphicPeriodFamily : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      (F : Type u_5) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max u_1 u_4)
@ComplexGeometry.QuotientFrame : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Type (max (max u_1 u_5) u_4)
@ComplexGeometry.QuotientFrame.domain : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → TopologicalSpace.Opens B
@ComplexGeometry.QuotientFrame.matrix : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → B → W →L[ℂ] F
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.complexify : {V : Type u_2} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_3} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type u_1} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type u_3} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'
@ComplexGeometry.vectorAtlas : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V)
@ComplexGeometry.affineSection_constant : ∀ {B : Type u_4} [inst : TopologicalSpace B] {E : Type u_5}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_6}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_7}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_8}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u_1}
  [inst_9 : TopologicalSpace B'] {E' : Type u_2} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type u_3} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_7} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {F' : Type u_8} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R' : ComplexGeometry.RealForm V' W'} (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (t : V'), ComplexGeometry.HolomorphicAffineSection P' h fun x => t
@ComplexGeometry.affine_biholomorphic : ∀ {B : Type u_4} [inst : TopologicalSpace B] {E : Type u_5}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_6}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_7}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_8}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u_1}
  [inst_9 : TopologicalSpace B'] {E' : Type u_2} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type u_3} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type u_7} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type u_8} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B ≃ₜ B'),
  ComplexGeometry.Bihol a.charts a'.charts h →
    ∀ (A : V ≃L[ℝ] V'),
      ComplexGeometry.Covariant P P' ⇑h ↑A →
        ∀ (t : B → V'), ComplexGeometry.HolomorphicAffineSection P' (⇑h) t → ∃ f, ComplexGeometry.Bihol ⋯ ⋯ f ∧ ⋯ ∧ ⋯
@ComplexGeometry.linear_covariance : ∀ {B : Type u_4} [inst : TopologicalSpace B] {E : Type u_5}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_6}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_7}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_8}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u_1}
  [inst_9 : TopologicalSpace B'] {E' : Type u_2} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type u_3} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_7} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {F' : Type u_8} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (Q : ComplexGeometry.QuotientFrame P) (Q' : ComplexGeometry.QuotientFrame P'),
          ∃ C, ComplexGeometry.HolOn a.charts ⋯ C ⋯ ∧ ∀ (b : B), ⋯
@ComplexGeometry.complexify_embed : ∀ {V : Type u_2} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type u_3} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type u_1} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_3} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (v : V), (ComplexGeometry.complexify R R' A) (R.embed v) = R'.embed (A v)
@ComplexGeometry.frameRealEquiv : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → V ≃L[ℝ] F
@ComplexGeometry.frameRealEquiv_apply : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain) (x : V),
  (ComplexGeometry.frameRealEquiv P Q b hb) x = (Q.matrix b) (R.embed x)
@ComplexGeometry.affine_hol_iff : ∀ {B : Type u_4} [inst : TopologicalSpace B] {E : Type u_5}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_6}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_7}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_8}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u_1}
  [inst_9 : TopologicalSpace B'] {E' : Type u_2} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type u_3} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type u_7} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type u_8} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (t : B → V'),
          (ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P').charts fun p =>
              (h p.1, ⋯)) ↔
            ComplexGeometry.HolomorphicAffineSection P' h t
```

</details>

## C3-N05 — Quotient atlas

- Commit: `6a8c79a3`.
- Destination: `Lib/Geometry/Complex/Affine/Quotient.lean`, exact import and declaration context.
- All eight public outputs:

```text
ComplexGeometry.ConstantAffineQuotient
ComplexGeometry.constantAffineQuotientTopology
ComplexGeometry.constantAffineMk
ComplexGeometry.constantAffineQuotient_topology
ComplexGeometry.constantAffineQuotientAtlas
ComplexGeometry.constantAffineQuotientAtlas_projection
ComplexGeometry.constantAffineQuotientAtlas_smooth
ComplexGeometry.constantAffineQuotientAtlas_descent
```

- P007: the affine homeomorphisms supply continuity of the total action. The free, properly discontinuous quotient is Hausdorff and second countable, and C2 constructs its complex atlas. Real smooth compatibility descends from the vector atlas and the prescribed local diffeomorphism. Invariant holomorphic maps descend uniquely.
- Focused check: `lake.sh build Lib.Geometry.Complex.Affine.Quotient` — exit 0, `Build completed successfully (8747 jobs).`
- Importing probe `N05Axioms.lean` — exit 0; 8/8 public types match the amended consumer and every axiom report is within `[propext, Classical.choice, Quot.sound]`.
- Registered append-only in `Lib.lean` and `Lib/AxiomAudit.lean`. The topology theorem retains the recorded, unused finite-dimensionality instance on E.
- Actual supplier probe `N05Suppliers.lean` — exit 0. Quoted suppliers and landed smooth-composition/descent helpers have these verbatim current-HEAD types:

<details><summary>N05 actual supplier signatures</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Covariant : {B : Type u_4} →
  [inst : TopologicalSpace B] →
    {E : Type u_5} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_6} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_7} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_8} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {B' : Type u_1} →
                              [inst_9 : TopologicalSpace B'] →
                                {E' : Type u_2} →
                                  [inst_10 : NormedAddCommGroup E'] →
                                    [inst_11 : NormedSpace ℂ E'] →
                                      {V' : Type u_3} →
                                        [inst_12 : NormedAddCommGroup V'] →
                                          [inst_13 : NormedSpace ℝ V'] →
                                            {W' : Type u_7} →
                                              [inst_14 : NormedAddCommGroup W'] →
                                                [inst_15 : NormedSpace ℂ W'] →
                                                  {F' : Type u_8} →
                                                    [inst_16 : NormedAddCommGroup F'] →
                                                      [inst_17 : NormedSpace ℂ F'] →
                                                        {a : ComplexGeometry.Atlas E B} →
                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                            {R : ComplexGeometry.RealForm V W} →
                                                              {R' : ComplexGeometry.RealForm V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                    (B → B') → (V →L[ℝ] V') → Prop
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolomorphicPeriodFamily : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      (F : Type u_5) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max u_1 u_4)
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.Smooth : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℝ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.quotientAtlas : {E : Type u_4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u_1} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type u_2} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type u_3} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q
@ComplexGeometry.realProductCharts : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} → [inst_3 : NormedAddCommGroup V] → ComplexGeometry.Atlas E B → ChartedSpace (E × V) (B × V)
@ComplexGeometry.vectorAtlas : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V)
@ComplexGeometry.vector_projection : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst ∧
    ComplexGeometry.Submersive (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst
@ComplexGeometry.free_quotient_topology : ∀ {G : Type u_1} [inst : Group G] {M : Type u_2} [inst_1 : TopologicalSpace M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [inst_5 : MulAction G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [ProperlyDiscontinuousSMul G M],
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G M)
@ComplexGeometry.quotient_locally_biholomorphic : ∀ {E : Type u_4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q]
  {G : Type u_3} [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  ComplexGeometry.Hol a.charts (ComplexGeometry.quotientAtlas a hq hG).charts q ∧
    ∀ (x : M),
      ComplexGeometry.HolOn (ComplexGeometry.quotientAtlas a hq hG).charts a.charts
        (↑(CoveringQuotient.localInverse hq x)) (CoveringQuotient.localInverse hq x).source
@ComplexGeometry.vectorAtlas_real_compatible : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Smooth (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.realProductCharts a) id ∧
    ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.vectorAtlas P).charts id
@ComplexGeometry.hol_real : ∀ {X : Type u_3} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X]
  [FiniteDimensional ℂ X] {Y : Type u_4} [inst_3 : NormedAddCommGroup Y] [inst_4 : NormedSpace ℂ Y]
  [FiniteDimensional ℂ Y] {M : Type u_1} [inst_6 : TopologicalSpace M] {N : Type u_2} [inst_7 : TopologicalSpace N]
  (cM : ChartedSpace X M) (cN : ChartedSpace Y N) {f : M → N},
  ComplexGeometry.Hol cM cN f → ComplexGeometry.Smooth cM cN f
@ComplexManifold.real_contMDiff_comp : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] {D : Type u_3}
  [inst_4 : NormedAddCommGroup D] [inst_5 : NormedSpace ℝ D] {M : Type u_4} [inst_6 : TopologicalSpace M] {N : Type u_5}
  [inst_7 : TopologicalSpace N] {P : Type u_6} [inst_8 : TopologicalSpace P] {n : WithTop ℕ∞} (cM : ChartedSpace E M)
  (cN : ChartedSpace F N) (cP : ChartedSpace D P) {g : N → P} {f : M → N},
  ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ D) n g →
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) n f →
      ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ D) n (g ∘ f)
@ComplexManifold.real_contMDiffAt_comp : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] {D : Type u_3}
  [inst_4 : NormedAddCommGroup D] [inst_5 : NormedSpace ℝ D] {M : Type u_4} [inst_6 : TopologicalSpace M] {N : Type u_5}
  [inst_7 : TopologicalSpace N] {P : Type u_6} [inst_8 : TopologicalSpace P] {n : WithTop ℕ∞} (cM : ChartedSpace E M)
  (cN : ChartedSpace F N) (cP : ChartedSpace D P) {g : N → P} {f : M → N} {x : M},
  ContMDiffAt (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ D) n g (f x) →
    ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) n f x →
      ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ D) n (g ∘ f) x
@ComplexManifold.induced_real_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  [inst_2 : NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] {M : Type u_2} [inst_5 : TopologicalSpace M]
  [inst_6 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M], IsManifold (modelWithCornersSelf ℝ E) (↑⊤) M
@CoveringQuotient.contMDiff_of_comp : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} {M : Type u_3}
  {Q : Type u_4} {G : Type u_5} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] [inst_3 : TopologicalSpace M]
  [inst_4 : ChartedSpace E M] [inst_5 : TopologicalSpace Q] [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G) {F : Type u_6} {H : Type u_7} {N : Type u_8} [inst_8 : NormedAddCommGroup F]
  [inst_9 : NormedSpace 𝕜 F] [inst_10 : TopologicalSpace H] [inst_11 : TopologicalSpace N] [inst_12 : ChartedSpace H N]
  (I : ModelWithCorners 𝕜 F H) (n : WithTop ℕ∞) [IsManifold (modelWithCornersSelf 𝕜 E) n M] {f : Q → N},
  ContMDiff (modelWithCornersSelf 𝕜 E) I n (f ∘ q) → ContMDiff (modelWithCornersSelf 𝕜 E) I n f
@ComplexManifold.holomorphic_descent : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type u_4} [inst_7 : TopologicalSpace Q]
  {G : Type u_5} [inst_8 : Group G] [inst_9 : MulAction G M] {Z : Type u_6} [inst_10 : TopologicalSpace Z]
  [inst_11 : ChartedSpace F Z] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : M → Z),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f →
        (∀ (g : G) (x : M), f (g • x) = f x) →
          ∃! Φ, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 Φ ∧ ∀ (x : M), Φ (q x) = f x
```

</details>

## C3-N06 — RETURN: full lattice in the fibre homeomorphism

**Stage 5 return, C3-N06**, at `ComplexGeometry.extensionFibreHomeomorph`. The frozen importing-consumer type (`C3_Recert.log`, lines 1645–1651) is:

```lean
ComplexGeometry.extensionFibreHomeomorph.{uB, uE, uV, uG, uT}
    {B : Type uB} [TopologicalSpace B] {E : Type uE}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ComplexGeometry.Atlas E B} {G : Type uG} [Group G] [MulAction G B]
    {T : Type uT} [Group T] [MulAction T B]
    (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
    (K : ComplexGeometry.ExactLatticeExtension D Λ)
    (totalFree : letI := D.action; IsCancelSMul T (B × V))
    (totalProper : letI := D.action; ProperlyDiscontinuousSMul T (B × V)) (b : B) :
    ComplexGeometry.ResidualLatticeFibre D Λ K b ≃ₜ ComplexGeometry.ExtensionFibre D Λ K b
```

In particular `[DiscreteTopology Λ]` and `[IsZLattice ℝ Λ]` disappear from the constructor, as do the base separation and local-compactness assumptions. The following `_mk` theorem retains them. P007a explicitly assumes a full lattice; a proof using its compact quotient cannot inhabit this more general constructor type.

**Stage 1–3 obstruction if the unrestricted constructor is intended:** take T=G=ℤ, B=ℂ, V=ℝ and Λ=0, with project the identity and the trivial translation subgroup. Fix irrational α; let n act by `(z,x) ↦ (exp(2πiαn) z, x+n)`. This is a constant affine action, free and properly discontinuous on the total space, and its action on B is faithful, so the exact-kernel conditions hold. At b=1 the residual stabilizer is trivial, hence the residual fibre is ℝ. The actual fibre in the total quotient is an irrational winding subgroup of a two-torus with its subspace topology: it is dense, proper, and not locally compact. It therefore is not homeomorphic to ℝ. This mathematical counterexample is recorded as an obstruction, not as a Lean-certified countermodel. Restoring the full-lattice assumptions belongs to Stage 5 (and the general statement to Stage 1–3 if retained).

No production file or partial public declaration is written for N06. No supplier is changed or consumed by a proof at this boundary. Continue at N07 and every other boundary independent of the returns.


## C3-N07 — RETURN: primitive corner sectors in the source correspondence

**Stages 1–3 source-decomposition return, C3-N07**, before `triangleCompactAtlas` and `triangleSphereCoordinate`. This is not a claim that the frozen theorem is false. P010 begins with a geodesic triangle of angles π/m, π/n, 0, and invokes the m-th and n-th power coordinates to straighten its corners. The actual input `ReflectedTriangle` instead supplies anti-Möbius involutions, their product orders, a topological closed-disc chamber, and orbit tiling conditions. There is no corner-angle or local-sector field.

The missing bridge is: from these exact fields, prove that near `p₁` the chamber is a *primitive* sector of angle π/m in a Möbius coordinate centered at `p₁`, and similarly near `p₂` with π/n, with the adjoining reflection loci mapping to the bounding rays. This is needed before applying P009 to the power coordinate. Product order alone is insufficient: reflections bounding angle 2π/5 have product of order 5, but taking the fifth power does not straighten that sector to a half-disc. The orbit non-overlap conditions should rule out nonprimitive sectors; that implication and the selection of the chamber side need a mathematical proof from the recorded fields. P010 assumes the resulting angle data at its start and does not supply this bridge.

The binding Stage-6 rule in `lean-protocol.md` says: “When Lean reveals a genuinely missing mathematical step, stop. Add that step first to the textbook proof, place it in the correspondence table, and only then formalize it.” The frozen textbook/ledger cannot be edited by this seat. Return this specific bridge to Stages 1–3, followed by Stage-5 correspondence review; no extra geometric hypothesis or alternate triangle representation has been introduced here. The existing conformal-extension suppliers remain available and are not claimed missing.

The two preliminary local-curve lemmas were proved separately: `centeredCurveChart_exists` by translating and restricting a preferred chart, and `curveMeromorphicOrder_chart` by a holomorphic transition with nonzero derivative. The scratch prefix compiles with exit 0; both axiom probes are exactly `[propext, Classical.choice, Quot.sound]`. These are **not a completed N07 boundary** and have not been registered as production declarations. The green prefix is retained below for recovery from this branch alone; scratch originals are `N07Prefix.lean` and `N07Prefix.log` in the seat scratch directory.

<details>
<summary>Checked local-curve prefix; not a production boundary</summary>

```lean
import Lib.Geometry.Complex.PeriodBasics
import Lib.Analysis.Complex.RiemannMapping.Existence
import Lib.Analysis.Complex.RiemannMapping.ConformalExtension

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX uY
abbrev complexCharts : ChartedSpace ℂ ℂ := inferInstance
section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)
structure CenteredCurveChart (x : X) where
  chart : OpenPartialHomeomorph X ℂ
  mem_source : x ∈ chart.source
  center : chart x = 0
  radius : ℝ
  positive : 0 < radius
  target : chart.target = Metric.ball 0 radius
  holomorphic : HolOn a.charts complexCharts chart chart.source
  inverse_holomorphic : HolOn complexCharts a.charts chart.symm chart.target
def curveLocalFunction (f : X → ℂ) (x : X) : ℂ → ℂ :=
  let := a.charts
  f ∘ (chartAt ℂ x).symm
def curveMeromorphicOrder (f : X → ℂ) (x : X) : WithTop ℤ :=
  let := a.charts
  meromorphicOrderAt (curveLocalFunction a f x) (chartAt ℂ x x)
def CurveMeromorphic (f : X → ℂ) : Prop :=
  let := a.charts
  ∀ x, MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x)
def curveMultiplicity {Y : Type uY} [TopologicalSpace Y] (b : Atlas ℂ Y)
    (f : X → Y) (x : X) : ℕ∞ :=
  let := a.charts
  letI := b.charts
  analyticOrderAt (fun z => chartAt ℂ (f x) (f ((chartAt ℂ x).symm z)) -
    chartAt ℂ (f x) (f x)) (chartAt ℂ x x)
theorem centeredCurveChart_exists (x : X) : Nonempty (CenteredCurveChart a x) := by
  let := a.charts
  let := a.manifold
  let e := chartAt ℂ x
  let c := e.trans (Homeomorph.addRight (-(e x))).toOpenPartialHomeomorph
  have hx : x ∈ c.source := ⟨mem_chart_source ℂ x, trivial⟩
  have hc : c x = 0 := add_neg_cancel _
  have h0 : (0 : ℂ) ∈ c.target := hc ▸ c.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target 0 h0
  let d := (c.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  refine ⟨{ chart := d
            mem_source := ?_
            center := hc
            radius := r
            positive := hr
            target := ?_
            holomorphic := ?_
            inverse_holomorphic := ?_ }⟩
  · exact ⟨hx, hc ▸ Metric.mem_ball_self hr⟩
  · exact Set.inter_eq_right.mpr hball
  · change ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun p => e p + -(e x)) _
    exact (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hm).mono fun p hp => hp.1.1)
  · change ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun z => e.symm (z + -(-(e x)))) _
    exact (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => hz.1.2

theorem curveMeromorphicOrder_chart (f : X → ℂ) (hf : CurveMeromorphic a f)
    (x : X) (c : CenteredCurveChart a x) :
    curveMeromorphicOrder a f x = meromorphicOrderAt (f ∘ c.chart.symm) 0 := by
  let := a.charts
  let := a.manifold
  let e := chartAt ℂ x
  let t := c.chart.symm.trans e
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h0 : (0 : ℂ) ∈ c.chart.target := c.center ▸ c.chart.map_source c.mem_source
  have hs : c.chart.symm 0 = x := by
    rw [← c.center, c.chart.left_inv c.mem_source]
  have ht : (0 : ℂ) ∈ t.source := ⟨h0, by
    change c.chart.symm 0 ∈ e.source
    rw [hs]
    exact hx⟩
  have ht0 : t 0 = e x := congrArg e hs
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hhol : ContDiffOn ℂ 1 t t.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hm).comp
      ((c.inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).mono
        fun z hz => hz.1) fun z hz => hz.2
  have hinv : ContDiffOn ℂ 1 t.symm t.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (c.holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hm).mono fun z hz => hz.1)
      fun z hz => hz.2
  have hta : AnalyticAt ℂ t 0 :=
    (hhol.differentiableOn one_ne_zero).analyticAt (t.open_source.mem_nhds ht)
  have hts : DifferentiableAt ℂ t.symm (t 0) :=
    ((hinv.differentiableOn one_ne_zero) _ (t.map_source ht)).differentiableAt
      (t.open_target.mem_nhds (t.map_source ht))
  have hprod : deriv t.symm (t 0) * deriv t 0 = 1 := by
    have hid := hts.hasDerivAt.comp 0 hta.differentiableAt.hasDerivAt
    have heq : t.symm ∘ t =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [t.open_source.mem_nhds ht] with z hz
      exact t.left_inv hz
    exact (hid.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id 0)
  have hd : deriv t 0 ≠ 0 := by
    intro h
    simpa [h] using hprod
  have hcomp : (curveLocalFunction a f x) ∘ t =ᶠ[𝓝 (0 : ℂ)] f ∘ c.chart.symm := by
    filter_upwards [t.open_source.mem_nhds ht] with z hz
    exact congrArg f (e.left_inv hz.2)
  have hord := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := curveLocalFunction a f x) hta hd
  rw [ht0] at hord
  exact hord.symm.trans (meromorphicOrderAt_congr (hcomp.filter_mono nhdsWithin_le_nhds))
end
end ComplexGeometry
end
#print axioms ComplexGeometry.centeredCurveChart_exists
#print axioms ComplexGeometry.curveMeromorphicOrder_chart
```

</details>


## C3-N12 — Symplectic graph and Hermitian signature

Commit: `e4a31758`.

Implemented `Lib/Geometry/Complex/PeriodPlane/SymplecticGraph.lean`: graph pairings and Lagrangianity, transport through a real-compatible symplectic basis, conjugate transversality, the Hermitian matrix, and its inertia. The inertia proof complexifies the real diagonalizing coordinate isomorphism; the diagonal value is the sum of its real and imaginary quadratic values. All statements translate P016a.

Public outputs (21, including record projections):

- `ComplexGeometry.standardSymplectic`
- `ComplexGeometry.symplecticGraphColumn`
- `ComplexGeometry.symplecticGraph_pairing`
- `ComplexGeometry.symplecticGraph_isotropic_iff`
- `ComplexGeometry.symplecticGraph_hermitian`
- `ComplexGeometry.HasHermitianInertia`
- `ComplexGeometry.SymplecticBasisData`
- `ComplexGeometry.symplecticBasisGraph`
- `ComplexGeometry.symplecticBasisGraphFrame`
- `ComplexGeometry.symplecticBasisGraphFrame_apply`
- `ComplexGeometry.symplecticBasisGraph_lagrangian_iff`
- `ComplexGeometry.symplecticBasisGraph_transverse_iff`
- `ComplexGeometry.symplecticBasisHermitian`
- `ComplexGeometry.symplecticBasisHermitian_matrix`
- `ComplexGeometry.symplecticBasisHermitian_inertia`
- `ComplexGeometry.SymplecticBasisData.mk`
- `ComplexGeometry.SymplecticBasisData.realBasis`
- `ComplexGeometry.SymplecticBasisData.complexBasis`
- `ComplexGeometry.SymplecticBasisData.real_compatible`
- `ComplexGeometry.SymplecticBasisData.form`
- `ComplexGeometry.SymplecticBasisData.form_coordinates`

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Lib.Geometry.Complex.PeriodPlane.SymplecticGraph` — `Build completed successfully (8745 jobs).`

Separate importing probe: `N12Axioms.lean`, exit 0. `N12 type comparison: 21 match; 0 mismatches`. Every public output's axiom list is a subset of `[propext, Classical.choice, Quot.sound]`; no additional axioms. Some recorded finite-dimensional theorem binders are unused; retained to preserve the frozen types. Module registration and all 21 output probes were appended to `Lib.lean` / `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N12 extension

Checked against landed HEAD, exit 0. `finAppendEquiv` and the real-form conjugation helpers are legitimate current-HEAD inputs under ruling (f); their full types are certified here. No supplier file changed.

<details>
<summary>Verbatim current-HEAD type transcript</summary>

```text
@ComplexGeometry.HasInertia : {V : Type u_1} → [inst : AddCommGroup V] → [Module ℝ V] → (V → ℝ) → ℕ → ℕ → Prop
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.RealForm.re : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V
@ComplexGeometry.RealForm.im : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V
@ComplexGeometry.RealForm.decompose : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (w : W), self.embed (self.re w) + Complex.I • self.embed (self.im w) = w
@ComplexGeometry.RealForm.conjMap : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] W
@ComplexGeometry.RealForm.conjMap_apply : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (w : W),
  R.conjMap w = R.embed (R.re w) - Complex.I • R.embed (R.im w)
@ComplexGeometry.RealForm.conjMap_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (v : V),
  R.conjMap (R.embed v) = R.embed v
@ComplexGeometry.RealForm.conjMap_I_smul : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (w : W),
  R.conjMap (Complex.I • w) = -Complex.I • R.conjMap w
@ComplexGeometry.conjugate : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → Submodule ℂ W → Submodule ℂ W
@ComplexGeometry.mem_conjugate_iff : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  (P : Submodule ℂ W) (w : W), w ∈ ComplexGeometry.conjugate R P ↔ R.conjMap w ∈ P
ComplexGeometry.normalizedRealForm : (n : ℕ) →
  ComplexGeometry.RealForm ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℂ) × (Fin n → ℂ))
ComplexGeometry.normalizedRealForm_conjMap : ∀ (n : ℕ) (w : (Fin n → ℂ) × (Fin n → ℂ)),
  (ComplexGeometry.normalizedRealForm n).conjMap w =
    (fun i => (starRingEnd ℂ) (w.1 i), fun i => (starRingEnd ℂ) (w.2 i))
@ComplexGeometry.originalGraphPlane : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → Submodule ℂ (ComplexGeometry.GraphComplex r)
@ComplexGeometry.originalGraphPlane_mem : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  v ∈ ComplexGeometry.originalGraphPlane Z ↔ v.2 = -Z.mulVec v.1
@ComplexGeometry.originalGraphFrame : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) →L[ℂ] ComplexGeometry.GraphComplex r
@ComplexGeometry.originalGraphFrame_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
  (ComplexGeometry.originalGraphFrame Z) v = (v, -Z.mulVec v)
@ComplexGeometry.originalGraphPlane_transverse_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsCompl (ComplexGeometry.originalGraphPlane Z)
      (ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm r) (ComplexGeometry.originalGraphPlane Z)) ↔
    IsUnit (Z.map Complex.im).det
@Submodule.orderIsoMapComap : {R : Type u_1} →
  {R₂ : Type u_2} →
    {M : Type u_3} →
      {M₂ : Type u_4} →
        [inst : Semiring R] →
          [inst_1 : Semiring R₂] →
            [inst_2 : AddCommMonoid M] →
              [inst_3 : AddCommMonoid M₂] →
                [inst_4 : Module R M] →
                  [inst_5 : Module R₂ M₂] →
                    {σ₁₂ : R →+* R₂} →
                      [RingHomSurjective σ₁₂] →
                        {σ₂₁ : R₂ →+* R} →
                          [inst_7 : RingHomInvPair σ₁₂ σ₂₁] →
                            [inst_8 : RingHomInvPair σ₂₁ σ₁₂] → (M ≃ₛₗ[σ₁₂] M₂) → Submodule R M ≃o Submodule R₂ M₂
@OrderIso.isCompl_iff : ∀ {α : Type u_1} {β : Type u_2} [inst : Lattice α] [inst_1 : Lattice β]
  [inst_2 : BoundedOrder α] [inst_3 : BoundedOrder β] (f : α ≃o β) {x y : α}, IsCompl x y ↔ IsCompl (f x) (f y)
@LinearEquiv.submoduleMap : {R : Type u_1} →
  {R₂ : Type u_2} →
    {M : Type u_3} →
      {M₂ : Type u_4} →
        [inst : Semiring R] →
          [inst_1 : Semiring R₂] →
            [inst_2 : AddCommMonoid M] →
              [inst_3 : AddCommMonoid M₂] →
                {module_M : Module R M} →
                  {module_M₂ : Module R₂ M₂} →
                    {σ₁₂ : R →+* R₂} →
                      {σ₂₁ : R₂ →+* R} →
                        {re₁₂ : RingHomInvPair σ₁₂ σ₂₁} →
                          {re₂₁ : RingHomInvPair σ₂₁ σ₁₂} →
                            (e : M ≃ₛₗ[σ₁₂] M₂) → (p : Submodule R M) → ↥p ≃ₛₗ[σ₁₂] ↥(Submodule.map (↑e) p)
@LinearEquiv.finrank_eq : ∀ {R : Type u_1} {M : Type u_2} {N : Type u_3} [inst : Semiring R] [inst_1 : AddCommMonoid M]
  [inst_2 : Module R M] [inst_3 : AddCommMonoid N] [inst_4 : Module R N] (f : M ≃ₗ[R] N),
  Module.finrank R M = Module.finrank R N
ComplexGeometry.finAppendEquiv : (a b : ℕ) → ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] Fin (a + b) → ℝ
```

</details>


## C3-N13 — Native graph algebra

Commit: `359b53f3`.

Implemented `Center/Native/Complex/GraphAlgebra.lean`: native period matrices and covariance, the primitive integral nilpotent image/kernel, literal affine shifts, the graph frame, native symplectic basis, ordered real determinant, Hermitian signature `(1,1)`, and the transformation product/orders. The real signature is proved by completing the square, then applying N12's complexification of inertia. No old analytic declaration is used.

Public outputs (30):

- `Center.Native.Complex.periodMatrix`
- `Center.Native.Complex.graphMatrix`
- `Center.Native.Complex.discriminant`
- `Center.Native.Complex.firstTransform`
- `Center.Native.Complex.secondTransform`
- `Center.Native.Complex.nativeForm`
- `Center.Native.Complex.nativeForm_invariant`
- `Center.Native.Complex.graph_determinant`
- `Center.Native.Complex.graph_nondegenerate`
- `Center.Native.Complex.first_covariance`
- `Center.Native.Complex.second_covariance`
- `Center.Native.Complex.nativeNilpotent`
- `Center.Native.Complex.nativeLastPlane`
- `Center.Native.Complex.nativeNilpotent_exact`
- `Center.Native.Complex.nativeLastPlane_primitive`
- `Center.Native.Complex.native_affine_shifts`
- `Center.Native.Complex.nativePeriodMap`
- `Center.Native.Complex.nativePeriodMap_apply`
- `Center.Native.Complex.nativeGraphPlane`
- `Center.Native.Complex.nativeGraphFrame`
- `Center.Native.Complex.nativeGraphFrame_apply`
- `Center.Native.Complex.nativeSymplecticBasis`
- `Center.Native.Complex.nativeSymplecticBasis_coordinates`
- `Center.Native.Complex.nativeSymmetricPeriod`
- `Center.Native.Complex.nativeSymplectic_graph`
- `Center.Native.Complex.nativeOrderedRealPeriodMatrix`
- `Center.Native.Complex.native_real_determinant`
- `Center.Native.Complex.native_hermitian_signature`
- `Center.Native.Complex.native_transform_product`
- `Center.Native.Complex.native_transform_orders`

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Center.Native.Complex.GraphAlgebra` — `Build completed successfully (9041 jobs).`

Separate importing probe: `N13Axioms.lean`, exit 0. `N13 type comparison: 30 match; 0 mismatches` (the recertification namespace `C3Recert.Native` is normalized to `Center.Native.Complex`). All 30 public output axiom lists are subsets of `[propext, Classical.choice, Quot.sound]`. The module and all probes were appended to `Center.lean` / `Center/Proof/AxiomAudit.lean`.

### Actual supplier signatures — N13 extension

The quoted real form and the native lattice/current-HEAD helpers are checked verbatim below, exit 0, under ruling (f). No supplier file changed.

<details>
<summary>Verbatim current-HEAD type transcript</summary>

```text
Center.Native.Complex.realForm : ComplexGeometry.RealForm (Center.Native.E 4) (Fin 4 → ℂ)
Center.Native.Complex.realForm_coordinates : ∀ (x : Center.Native.E 4) (w : Fin 4 → ℂ) (i : Fin 4),
  Center.Native.Complex.realForm.embed x i = ↑(x i) ∧
    Center.Native.Complex.realForm.re w i = (w i).re ∧ Center.Native.Complex.realForm.im w i = (w i).im
@ComplexGeometry.conjugate : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → Submodule ℂ W → Submodule ℂ W
ComplexGeometry.normalizedRealForm_coordinates : ∀ (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ))
  (w : (Fin n → ℂ) × (Fin n → ℂ)),
  (ComplexGeometry.normalizedRealForm n).embed u = (fun i => ↑(u.1 i), fun i => ↑(u.2 i)) ∧
    (ComplexGeometry.normalizedRealForm n).re w = (fun i => (w.1 i).re, fun i => (w.2 i).re) ∧
      (ComplexGeometry.normalizedRealForm n).im w = (fun i => (w.1 i).im, fun i => (w.2 i).im)
Center.Native.A₁ : Center.Native.M4
Center.Native.A₂ : Center.Native.M4
Center.Native.M₀ : Center.Native.M4
Center.Native.M₀_sub_one_mulVec : ∀ (x : Center.Native.Λ), Matrix.mulVec (Center.Native.M₀ - 1) x = ![0, 0, x 1, -x 0]
Center.Native.paperData : Center.Native.LatticeData 4
@Center.Native.realMat : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℝ
@Center.Native.LatticeData.shift₁ : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
@Center.Native.LatticeData.shift₂ : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
@Center.Native.LatticeData.cuspShift : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
@Center.Native.LatticeData.productShift : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
Center.Native.paperData_linRepReal_a₀ : Center.Native.paperData.linRepReal Center.Native.a₀ = Center.Native.M₀ℝ
Center.Native.M₀ℝ : Matrix (Fin 4) (Fin 4) ℝ
@Center.Native.realVec : {n : ℕ} → (Fin n → ℤ) → Center.Native.E n
Center.Native.v₁ : Center.Native.Λ
Center.Native.v₂ : Center.Native.Λ
Center.Native.paperData_A₁ : Center.Native.paperData.A₁ = Center.Native.A₁
Center.Native.paperData_v₁ : Center.Native.paperData.v₁ = Center.Native.v₁
Center.Native.paperData_v₂ : Center.Native.paperData.v₂ = Center.Native.v₂
Center.Native.ε : Center.Native.Λ
Center.Native.ε' : Center.Native.Λ
ComplexGeometry.piOfRealCLM : (n : ℕ) → (Fin n → ℝ) →L[ℝ] Fin n → ℂ
ComplexGeometry.piReCLM : (n : ℕ) → (Fin n → ℂ) →L[ℝ] Fin n → ℝ
ComplexGeometry.piImCLM : (n : ℕ) → (Fin n → ℂ) →L[ℝ] Fin n → ℝ
```

</details>

## C3-N32 — affine cusp gauge

Commit: `738041c1`.

All 21 frozen outputs are implemented:

- `ComplexGeometry.affineCuspPolynomial`
- `ComplexGeometry.affineCuspPolynomial_shift`
- `ComplexGeometry.affineCuspPolynomial_holomorphic`
- `ComplexGeometry.affineCuspGauge_holomorphic`
- `ComplexGeometry.affineCuspGauge_shift`
- `ComplexGeometry.logStripOpen`
- `ComplexGeometry.LogStrip`
- `ComplexGeometry.logarithmicTranslation`
- `ComplexGeometry.logProductAtlas`
- `ComplexGeometry.logarithmicTranslation_biholomorphic`
- `ComplexGeometry.gaugeOrbitRel`
- `ComplexGeometry.GaugeOrbit`
- `ComplexGeometry.gaugeOrbitTopology`
- `ComplexGeometry.gaugeOrbitMk`
- `ComplexGeometry.gaugeOrbitAtlas`
- `ComplexGeometry.gaugeOrbitMk_localBiholomorphic`
- `ComplexGeometry.logarithmicTranslationQuotient`
- `ComplexGeometry.logarithmicTranslationQuotient_mk`
- `ComplexGeometry.logarithmicTranslationQuotient_biholomorphic`
- `ComplexGeometry.logarithmicTranslation_lattice_unchanged`
- `ComplexGeometry.affineCuspGauge_peripheral`

The polynomial identity, strip translation and integer cocycle quotient are constructed with their frozen representatives. A real-width neighbourhood proves the integer action is a covering. The descended translation is biholomorphic for its induced quotient atlases, and the peripheral affine term cancels exactly. Complex differentiability on the strip gives continuous first derivatives even for an incomplete normed fibre, by embedding it into its completion. No completeness hypothesis was added.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Lib.Geometry.Complex.Cusp.AffineGauge` — `Build completed successfully (8718 jobs).`

Separate importing probe: `N32Axioms.lean`, exit 0. `N32 type comparison: 21 match; 0 mismatches`. All 21 public output axiom lists are subsets of `[propext, Classical.choice, Quot.sound]`. Registered in `Lib.lean` and `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N32 extension

The quoted suppliers and the current-HEAD quotient helpers are checked verbatim below, exit 0. The additional `PeriodQuotient` import uses landed inputs under ruling (f); no supplier file changed.

<details>
<summary>Verbatim current-HEAD type transcript</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Atlas.mk : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.quotientAtlas : {E : Type u_4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u_1} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type u_2} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type u_3} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q
@ComplexGeometry.quotient_locally_biholomorphic : ∀ {E : Type u_4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q]
  {G : Type u_3} [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  ComplexGeometry.Hol a.charts (ComplexGeometry.quotientAtlas a hq hG).charts q ∧
    ∀ (x : M),
      ComplexGeometry.HolOn (ComplexGeometry.quotientAtlas a hq hG).charts a.charts
        (↑(CoveringQuotient.localInverse hq x)) (CoveringQuotient.localInverse hq x).source
@ComplexGeometry.quotient_hol_iff : ∀ {E : Type u_5} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q] {G : Type u_3}
  [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) {F : Type u_6}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F] {Y : Type u_4} [inst_8 : TopologicalSpace Y]
  (b : ComplexGeometry.Atlas F Y) (f : Q → Y),
  ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts f ↔
    ComplexGeometry.Hol a.charts b.charts (f ∘ q)
@ComplexManifold.quotient_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  {Q : Type u_3} [inst_5 : TopologicalSpace Q] {G : Type u_4} [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    IsManifold (modelWithCornersSelf ℂ E) 1 Q ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q
@UniformSpace.Completion.toComplL : {𝕜 : Type u_1} →
  {E : Type u_2} →
    [inst : Semiring 𝕜] →
      [inst_1 : SeminormedAddCommGroup E] →
        [inst_2 : Module 𝕜 E] → [inst_3 : UniformContinuousConstSMul 𝕜 E] → E →L[𝕜] UniformSpace.Completion E
UniformSpace.Completion.isUniformInducing_coe : ∀ (α : Type u_1) [inst : UniformSpace α],
  IsUniformInducing UniformSpace.Completion.coe'
@Topology.IsInducing.continuousOn_iff : ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : TopologicalSpace α]
  [inst_1 : TopologicalSpace β] [inst_2 : TopologicalSpace γ] {f : α → β} {g : β → γ},
  Topology.IsInducing g → ∀ {s : Set α}, ContinuousOn f s ↔ ContinuousOn (g ∘ f) s
@HasFDerivAt.comp_hasDerivWithinAt : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {F : Type u_2}
  [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace 𝕜 F] {E : Type u_3} [inst_3 : NormedAddCommGroup E]
  [inst_4 : NormedSpace 𝕜 E] {f : 𝕜 → F} {f' : F} (x : 𝕜) {s : Set 𝕜} {l : F → E} {l' : F →L[𝕜] E},
  HasFDerivAt l l' (f x) → HasDerivWithinAt f f' s x → HasDerivWithinAt (l ∘ f) (l' f') s x
@ComplexManifold.holomorphic_into_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : N → ↥U),
  ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 f ↔
    ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 (Subtype.val ∘ f)
@ContMDiffOn.comp_contMDiff : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] {H : Type u_3} [inst_3 : TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [inst_4 : TopologicalSpace M] {E' : Type u_5}
  [inst_5 : NormedAddCommGroup E'] [inst_6 : NormedSpace 𝕜 E'] {H' : Type u_6} [inst_7 : TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type u_7} [inst_8 : TopologicalSpace M'] {E'' : Type u_8}
  [inst_9 : NormedAddCommGroup E''] [inst_10 : NormedSpace 𝕜 E''] {H'' : Type u_9} [inst_11 : TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type u_10} [inst_12 : TopologicalSpace M''] [inst_13 : ChartedSpace H M]
  [inst_14 : ChartedSpace H' M'] [inst_15 : ChartedSpace H'' M''] {f : M → M'} {n : WithTop ℕ∞} {t : Set M'}
  {g : M' → M''}, ContMDiffOn I' I'' n g t → ContMDiff I I' n f → (∀ (x : M), f x ∈ t) → ContMDiff I I'' n (g ∘ f)
```

</details>

## C3-N34 — multiplicative period quotient

Commit: `23ccb1b9`.

All 39 frozen outputs are implemented:

- `ComplexGeometry.CuspPeriodData`
- `ComplexGeometry.cuspHeight`
- `ComplexGeometry.cuspGraphMatrix`
- `ComplexGeometry.cuspUnit`
- `ComplexGeometry.toricOpenSet`
- `ComplexGeometry.ToricOpen`
- `ComplexGeometry.cuspToricAction`
- `ComplexGeometry.CuspToricQuotient`
- `ComplexGeometry.cuspToricQuotientTopology`
- `ComplexGeometry.cuspToricMk`
- `ComplexGeometry.cuspLogRelation`
- `ComplexGeometry.CuspLogQuotient`
- `ComplexGeometry.cuspLogQuotientTopology`
- `ComplexGeometry.cuspLogMk`
- `ComplexGeometry.cuspLogAtlas`
- `ComplexGeometry.cuspToricAtlas`
- `ComplexGeometry.cuspLogMk_localBiholomorphic`
- `ComplexGeometry.cuspToricMk_localBiholomorphic`
- `ComplexGeometry.cuspExponentiation`
- `ComplexGeometry.cuspExpPoint`
- `ComplexGeometry.cuspExponentiation_mk`
- `ComplexGeometry.cuspExponentiation_biholomorphic`
- `ComplexGeometry.cuspExponentiation_log_inverse`
- `ComplexGeometry.cusp_lattice_relabelling`
- `ComplexGeometry.cuspUnit_holomorphic_cocycle`
- `ComplexGeometry.realMatrixOperator`
- `ComplexGeometry.realMatrixOperator_apply`
- `ComplexGeometry.cusp_correction_small`
- `ComplexGeometry.cusp_logarithmic_displacement`
- `ComplexGeometry.cusp_logarithmic_lower_bound`
- `ComplexGeometry.CuspPeriodData.mk`
- `ComplexGeometry.CuspPeriodData.radius`
- `ComplexGeometry.CuspPeriodData.positive`
- `ComplexGeometry.CuspPeriodData.less_one`
- `ComplexGeometry.CuspPeriodData.monodromy`
- `ComplexGeometry.CuspPeriodData.unimodular`
- `ComplexGeometry.CuspPeriodData.correction`
- `ComplexGeometry.CuspPeriodData.holomorphic`
- `ComplexGeometry.CuspPeriodData.nondegenerate`

Exponentiation identifies the literal logarithmic equivalence relation with the toric orbit relation; openness and surjectivity give the recorded quotient homeomorphism. Inverse displacement matrices conjugate the toric action in real logarithmic coordinates to integer translations, proving the covering property throughout the recorded punctured disc. The toric quotient atlas and the transported logarithmic atlas have both required local-biholomorphism links. The logarithmic link uses the explicit invertible derivative of the product exponential, with its factor order retained. The exact cocycle, relabelling, displacement, correction smallness and operator-norm lower bound are proved.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Lib.Geometry.Complex.Cusp.ExponentialQuotient` — `Build completed successfully (8746 jobs).`

Separate importing probe: `N34Axioms.lean`, exit 0. `N34 type comparison: 39 match; 0 mismatches`. All 39 public output axiom lists are subsets of `[propext, Classical.choice, Quot.sound]`. Registered in `Lib.lean` and `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N34 extension

The quoted suppliers and additional landed chart/quotient helpers are certified at current HEAD below, exit 0, under ruling (f). All are available through the recorded imports. No supplier was changed.

<details>
<summary>Verbatim current-HEAD type transcript</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.quotientAtlas : {E : Type u_4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u_1} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type u_2} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type u_3} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q
@ComplexManifold.quotient_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  {Q : Type u_3} [inst_5 : TopologicalSpace Q] {G : Type u_4} [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    IsManifold (modelWithCornersSelf ℂ E) 1 Q ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q
@ComplexManifold.holomorphic_into_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : N → ↥U),
  ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 f ↔
    ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 (Subtype.val ∘ f)
@ComplexManifold.holomorphic_on_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : M → N),
  ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f ↑U ↔
    ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 fun x => f ↑x
@ComplexManifold.open_inclusion : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  (U : TopologicalSpace.Opens M), IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 Subtype.val
@ComplexManifold.transport_biholomorph : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] {N : Type u_3} [inst_4 : TopologicalSpace N]
  [IsManifold (modelWithCornersSelf ℂ E) 1 M] (h : M ≃ₜ N), ∃ e, e.toHomeomorph = h
@ManifoldAtlasTransport.chartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    {N : Type u_3} →
      [inst : TopologicalSpace H] →
        [Nonempty H] →
          [inst_2 : TopologicalSpace M] → [inst_3 : TopologicalSpace N] → [ChartedSpace H M] → M ≃ₜ N → ChartedSpace H N
@ManifoldAtlasTransport.isManifold : ∀ {H : Type u_1} {M : Type u_2} {N : Type u_3} [inst : TopologicalSpace H]
  [inst_1 : Nonempty H] [inst_2 : TopologicalSpace M] [inst_3 : TopologicalSpace N] [inst_4 : ChartedSpace H M]
  {𝕜 : Type u_4} {E : Type u_5} [inst_5 : NontriviallyNormedField 𝕜] [inst_6 : NormedAddCommGroup E]
  [inst_7 : NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) (h : M ≃ₜ N) [IsManifold I n M],
  IsManifold I n N
@ComplexManifold.modelChange : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {F : Type u_2} →
        [inst_2 : NormedAddCommGroup F] →
          [inst_3 : NormedSpace ℂ F] →
            {M : Type u_3} → [inst_4 : TopologicalSpace M] → [ChartedSpace E M] → (E ≃L[ℂ] F) → ChartedSpace F M
@ComplexManifold.modelChange_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] (L : E ≃L[ℂ] F),
  IsManifold (modelWithCornersSelf ℂ F) 1 M
@ComplexGeometry.hol_modelChange : ∀ {X : Type u_2} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X]
  {Y : Type u_3} [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℂ Y] {M : Type u_1} [inst_4 : TopologicalSpace M]
  (c : ComplexGeometry.Atlas X M) (L : X ≃L[ℂ] Y),
  ComplexGeometry.Hol c.charts (ComplexManifold.modelChange L) id ∧
    ComplexGeometry.Hol (ComplexManifold.modelChange L) c.charts id
@ComplexGeometry.holAt_of_eventuallyEq_comp : ∀ {E₁ : Type u_4} [inst : NormedAddCommGroup E₁]
  [inst_1 : NormedSpace ℂ E₁] {E₂ : Type u_5} [inst_2 : NormedAddCommGroup E₂] [inst_3 : NormedSpace ℂ E₂]
  {E₃ : Type u_6} [inst_4 : NormedAddCommGroup E₃] [inst_5 : NormedSpace ℂ E₃] {X : Type u_1}
  [inst_6 : TopologicalSpace X] {Y : Type u_2} [inst_7 : TopologicalSpace Y] {Z : Type u_3}
  [inst_8 : TopologicalSpace Z] (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) (cZ : ChartedSpace E₃ Z) {g : Y → Z}
  {f : X → Y} {h : X → Z} {x : X},
  ContMDiffAt (modelWithCornersSelf ℂ E₂) (modelWithCornersSelf ℂ E₃) 1 g (f x) →
    ContMDiffAt (modelWithCornersSelf ℂ E₁) (modelWithCornersSelf ℂ E₂) 1 f x →
      h =ᶠ[nhds x] g ∘ f → ContMDiffAt (modelWithCornersSelf ℂ E₁) (modelWithCornersSelf ℂ E₃) 1 h x
```

</details>

## C3-N36 — countable smooth fans

Commit: `f97ff1cb`.

All 46 frozen outputs are implemented:

- `ComplexGeometry.SmoothCone`
- `ComplexGeometry.SmoothCone.realCone`
- `ComplexGeometry.SmoothCone.characterMonoid`
- `ComplexGeometry.SmoothCone.characterPoint`
- `ComplexGeometry.SmoothCone.characterPointTopology`
- `ComplexGeometry.SmoothCone.smoothChartOpen`
- `ComplexGeometry.SmoothCone.characterCoordinate`
- `ComplexGeometry.SmoothCone.coordinateHomeomorph`
- `ComplexGeometry.SmoothCone.coordinateHomeomorph_apply`
- `ComplexGeometry.SmoothCone.coordinateHomeomorph_inverse`
- `ComplexGeometry.SmoothCone.atlas`
- `ComplexGeometry.SmoothCone.coordinateHomeomorph_biholomorphic`
- `ComplexGeometry.SmoothCone.IsFace`
- `ComplexGeometry.SmoothCone.faceEmbedding`
- `ComplexGeometry.SmoothCone.faceEmbedding_character`
- `ComplexGeometry.SmoothCone.faceEmbedding_holomorphic`
- `ComplexGeometry.SmoothFan`
- `ComplexGeometry.fanGluingRelation`
- `ComplexGeometry.ToricFanSpace`
- `ComplexGeometry.toricFanTopology`
- `ComplexGeometry.toricChartMap`
- `ComplexGeometry.toricFanAtlas`
- `ComplexGeometry.toricChartMap_open`
- `ComplexGeometry.toricChartMap_covered`
- `ComplexGeometry.toricChartMap_overlap`
- `ComplexGeometry.IsSubfan`
- `ComplexGeometry.restrictFan`
- `ComplexGeometry.restrictFan_cone`
- `ComplexGeometry.subfanEmbedding`
- `ComplexGeometry.subfanEmbedding_chart`
- `ComplexGeometry.subfanEmbedding_open`
- `ComplexGeometry.finiteFan_hausdorff`
- `ComplexGeometry.toricFan_finite_pair`
- `ComplexGeometry.toricFan_hausdorff_secondCountable`
- `ComplexGeometry.SmoothCone.faceEmbedding_comp`
- `ComplexGeometry.toricChartPartialHomeomorph`
- `ComplexGeometry.toricChartPartialHomeomorph_spec`
- `ComplexGeometry.SmoothCone.mk`
- `ComplexGeometry.SmoothCone.basis`
- `ComplexGeometry.SmoothCone.dimension`
- `ComplexGeometry.SmoothCone.dimension_le`
- `ComplexGeometry.SmoothFan.mk`
- `ComplexGeometry.SmoothFan.cone`
- `ComplexGeometry.SmoothFan.injective`
- `ComplexGeometry.SmoothFan.faces`
- `ComplexGeometry.SmoothFan.intersections`

The affine character spaces are identified with their literal smooth coordinate domains. Restriction along a face is proved to be localization at a complementary character, giving a holomorphic open embedding and a holomorphic inverse on the principal open set. The recorded relation is an equivalence relation, its quotient charts are open, and their common-face transitions define the complex atlas. Subfan maps use the same character representatives. A face is determined by its generating rays, so each pair of points lies in the required finite subfan.

For finite-fan separation, the proof implements the integral separating character used in Fulton's §1.4 closed-diagonal argument (the separation lemma and character-monoid sum from §1.2): exterior rays modulo the common-face span are strictly separated, rational approximation and a common denominator give an integral character, and the common-face character monoid is the sum of the two chart monoids. Character evaluation then proves that the joint restriction has closed image. Finite-subfan openness supplies Hausdorffness in the countable case; the countable chart cover supplies second countability. No extra hypothesis or supplier change is used.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Lib.Geometry.Complex.Toric.CountableFan` — `Build completed successfully (8717 jobs).`

Separate importing probe: `N36Axioms.lean`, exit 0. `N36 type comparison: 46 match; 0 mismatches`. All 46 public output axiom lists are subsets of `[propext, Classical.choice, Quot.sound]`. Registered in `Lib.lean` and `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N36 extension

The quoted suppliers and additional landed chart helpers are certified below at current HEAD, exit 0, under ruling (f). They are available through the recorded import.

<details>
<summary>Verbatim current-HEAD supplier types</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@ComplexManifold.transport_biholomorph : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] {N : Type u_3} [inst_4 : TopologicalSpace N]
  [IsManifold (modelWithCornersSelf ℂ E) 1 M] (h : M ≃ₜ N), ∃ e, e.toHomeomorph = h
@ManifoldAtlasTransport.chartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    {N : Type u_3} →
      [inst : TopologicalSpace H] →
        [Nonempty H] →
          [inst_2 : TopologicalSpace M] → [inst_3 : TopologicalSpace N] → [ChartedSpace H M] → M ≃ₜ N → ChartedSpace H N
@ManifoldAtlasTransport.isManifold : ∀ {H : Type u_1} {M : Type u_2} {N : Type u_3} [inst : TopologicalSpace H]
  [inst_1 : Nonempty H] [inst_2 : TopologicalSpace M] [inst_3 : TopologicalSpace N] [inst_4 : ChartedSpace H M]
  {𝕜 : Type u_4} {E : Type u_5} [inst_5 : NontriviallyNormedField 𝕜] [inst_6 : NormedAddCommGroup E]
  [inst_7 : NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) (h : M ≃ₜ N) [IsManifold I n M],
  IsManifold I n N
@ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace E M] {N : Type u_4} [inst_6 : TopologicalSpace N]
  [inst_7 : ChartedSpace F N] {n : WithTop ℕ∞} {D : Type u_5} [inst_8 : NormedAddCommGroup D] [inst_9 : NormedSpace ℂ D]
  {X : Type u_6} [inst_10 : TopologicalSpace X] [inst_11 : ChartedSpace D X] {φ : M → N} {g : N → X} {x : M},
  IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) n φ x →
    ContMDiffAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ D) n (g ∘ φ) x →
      ContMDiffAt (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ D) n g (φ x)
@ComplexManifold.coverAtlas : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] →
        {ι : Type u_3} → (c : ι → OpenPartialHomeomorph X E) → (∀ (x : X), ∃ i, x ∈ (c i).source) → ChartedSpace E X
@ComplexManifold.coverAtlas_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {X : Type u_2} [inst_2 : TopologicalSpace X] {ι : Type u_3} (c : ι → OpenPartialHomeomorph X E)
  (hcov : ∀ (x : X), ∃ i, x ∈ (c i).source),
  (∀ (i j : ι), ContDiffOn ℂ 1 (↑((c i).symm.trans (c j))) ((c i).symm.trans (c j)).source) →
    IsManifold (modelWithCornersSelf ℂ E) 1 X
@ComplexManifold.coverAtlas_secondCountable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type u_2} [inst_2 : TopologicalSpace X] {ι : Type u_3} [Countable ι] [SecondCountableTopology E]
  (c : ι → OpenPartialHomeomorph X E), (∀ (x : X), ∃ i, x ∈ (c i).source) → SecondCountableTopology X
@ComplexManifold.holomorphic_into_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : N → ↥U),
  ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 f ↔
    ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 (Subtype.val ∘ f)
@ComplexManifold.holomorphic_on_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : M → N),
  ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f ↑U ↔
    ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 fun x => f ↑x
@ComplexManifold.open_inclusion : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  (U : TopologicalSpace.Opens M), IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 Subtype.val
```

</details>

## C3-N43 — real-period inverse scope return

Return receipt commit: `a273fe0a`.

**Stage 5 RETURN: C3-N43**, at `ComplexGeometry.realPeriodEquiv`, before the dependent real-section definitions. The frozen definition elaborates without any finite-dimensionality binder, while `realPeriodEquiv_apply` has all three finite-dimensionality binders. The finite-dimensional inverse construction checks, but its public type necessarily includes `[FiniteDimensional ℝ V]`; that is a material change to the frozen definition and propagates to `holomorphicRealSection` and `realGaugeDelta`. The statement has not been strengthened locally.

Verbatim certified frozen types (the recertification namespace prefix removed):

```text
ComplexGeometry.realPeriodEquiv.{uV, uW, uF} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (R : ComplexGeometry.RealForm V W) (L : W →L[ℂ] F) (hL : Function.Bijective (⇑L ∘ ⇑R.embed)) : V ≃L[ℝ] F
ComplexGeometry.realPeriodEquiv_apply.{uV, uW, uF} {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (R : ComplexGeometry.RealForm V W)
  (L : W →L[ℂ] F) (hL : Function.Bijective (⇑L ∘ ⇑R.embed)) (v : V) :
  (ComplexGeometry.realPeriodEquiv R L hL) v = L (R.embed v)
```

The checked candidate construction and its actual type make the extra binder explicit; this candidate was not registered or landed:

```lean
def realPeriodEquiv (R : ComplexGeometry.RealForm V W) (L : W →L[ℂ] F)
    (hL : Function.Bijective (L ∘ R.embed)) : V ≃L[ℝ] F :=
  (LinearEquiv.ofBijective ((L.restrictScalars ℝ).comp R.embed).toLinearMap hL).toContinuousLinearEquiv
```

```text
@N43Candidate.realPeriodEquiv : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      [FiniteDimensional ℝ V] →
        {W : Type u_2} →
          [inst_3 : NormedAddCommGroup W] →
            [inst_4 : NormedSpace ℂ W] →
              {F : Type u_3} →
                [inst_5 : NormedAddCommGroup F] →
                  [inst_6 : NormedSpace ℂ F] →
                    (R : ComplexGeometry.RealForm V W) →
                      (L : W →L[ℂ] F) → Function.Bijective (⇑L ∘ ⇑R.embed) → V ≃L[ℝ] F
'N43Candidate.realPeriodEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

If the unrestricted frozen definition is intended, return the mathematical statement to **Stages 1–3** as well. A continuous real-linear bijection need not have continuous inverse. Concretely, take an infinite-dimensional complex Banach space `F` and a discontinuous complex-linear functional `φ`. Give its underlying vector space the stronger norm `‖x‖ + |φ x|`, obtaining a normed complex space `V₀`, and take `V` to be its underlying real normed space. The identity `V → F` is continuous and bijective, but `V` is incomplete: choose `xₙ → 0` in `F` with `φ(xₙ)=1`; this sequence is Cauchy in the stronger norm and cannot converge there. There is therefore no continuous real-linear equivalence of `V` with the complete space `F`, even one unrelated to this identity. Let `W = V₀ × conjugate(V₀)` with the standard real form `v ↦ (v, conjugate v)` and let `L` project to the first coordinate followed by the bounded identity into `F`. This supplies exactly the unrestricted `RealForm` and bijectivity inputs of the frozen definition while its conclusion remains impossible.

Stage 5 must bind the intended finite-dimensional context explicitly in the definition and dependent definitions, and re-certify the consumers. C3-N45 and C3-N46 additionally depend on this return; both were already blocked by earlier returns. No further independent boundary remains. No production `RealGauge.lean` is retained and no N43 module or audit registration is added.

The independent first theorem `real_affine_gauge_sections` was checked with the exact frozen type, exit 0, and axioms `[propext, Classical.choice, Quot.sound]`. It is preserved below for recovery after the boundary is repaired, without splitting the frozen commit boundary.

<details>
<summary>Checked independent affine-section proof</summary>

```lean
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.Graph
import Lib.Geometry.Complex.Cusp.AffineGauge
import Lib.Topology.MappingTorus.TranslationDefect

/-! # Real sections of an affine period gauge -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe u v w
section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {J : Type w} [TopologicalSpace J]
theorem real_affine_gauge_sections (M : E ≃L[ℝ] E) (d : E)
    (P : ℝ → J → E ≃L[ℝ] F) (k : ℝ → E) (A : ℝ → J → F)
    (hP : ∀ θ r x, P (θ+1) r (M x) = P θ r x)
    (hk : ∀ θ, k (θ+1) = M (k θ) + d)
    (hA : ∀ θ r, A (θ+1) r = A θ r + P (θ+1) r d)
    (hPc : Continuous (fun p : ℝ × J => (P p.1 p.2).toContinuousLinearMap))
    (hAc : Continuous (fun p : ℝ × J => A p.1 p.2)) (hkc : Continuous k) :
    (∀ θ r, (P (θ+1) r).symm (A (θ+1) r) = M ((P θ r).symm (A θ r)) + d) ∧
    (∀ θ r, ((P (θ+1) r).symm (A (θ+1) r) - k (θ+1)) -
      M ((P θ r).symm (A θ r) - k θ) = 0) ∧
    Continuous (fun p : ℝ × J => (P p.1 p.2).symm (A p.1 p.2) - k p.1) := by
  have hsection (θ : ℝ) (r : J) :
      (P (θ+1) r).symm (A (θ+1) r) = M ((P θ r).symm (A θ r)) + d := by
    apply (P (θ+1) r).injective
    rw [map_add,ContinuousLinearEquiv.apply_symm_apply,hP,ContinuousLinearEquiv.apply_symm_apply,hA]
  refine ⟨hsection,?_,?_⟩
  · intro θ r
    rw [hsection,hk,map_sub]
    abel
  · letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hi : Continuous (fun p : ℝ × J => (P p.1 p.2).symm.toContinuousLinearMap) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have hinv : ContinuousAt
          (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
          (P p.1 p.2).toContinuousLinearMap :=
        (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (P p.1 p.2)).continuousAt
      have hh : ContinuousAt (fun q : ℝ × J =>
          ContinuousLinearMap.inverse (P q.1 q.2).toContinuousLinearMap) p :=
        hinv.comp (f := fun q : ℝ × J => (P q.1 q.2).toContinuousLinearMap) hPc.continuousAt
      simpa only [ContinuousLinearMap.inverse_equiv] using hh
    exact (hi.clm_apply hAc).sub (hkc.comp continuous_fst)
end
end ComplexGeometry

end
```

</details>

### Actual supplier signatures — N43 extension

The actual suppliers, including `RealForm`, `RealForm.embed`, and `complexify`, resolve at HEAD through the frozen imports. The mismatch is in N43's own definition scope, not its supplier. This probe exited 0.

<details>
<summary>Verbatim current-HEAD supplier types</summary>

```text
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.complexify : {V : Type u_2} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_3} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type u_1} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type u_3} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'
@ComplexGeometry.complexify_embed : ∀ {V : Type u_2} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type u_3} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type u_1} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_3} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (v : V), (ComplexGeometry.complexify R R' A) (R.embed v) = R'.embed (A v)
@ComplexGeometry.complexify_apply : ∀ {V : Type u_2} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type u_3} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type u_1} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_3} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (w : W), (ComplexGeometry.complexify R R' A) w = R'.embed (A (R.re w)) + Complex.I • R'.embed (A (R.im w))
@ComplexGeometry.RealForm.decompose : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (w : W), self.embed (self.re w) + Complex.I • self.embed (self.im w) = w
@ComplexGeometry.RealForm.re_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.re (self.embed v) = v
@ComplexGeometry.RealForm.im_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.im (self.embed v) = 0
@ComplexGeometry.affineCuspPolynomial : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℂ E] → (E →L[ℂ] E) → E → ℂ → E
@ComplexGeometry.affineCuspPolynomial_shift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (s : ℂ),
      ComplexGeometry.affineCuspPolynomial N d (s + 1) =
        ComplexGeometry.affineCuspPolynomial N d s + N (ComplexGeometry.affineCuspPolynomial N d s) + d
@ComplexGeometry.affineCuspPolynomial_holomorphic : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] (N : E →L[ℂ] E) (d : E), Differentiable ℂ (ComplexGeometry.affineCuspPolynomial N d)
@ComplexGeometry.affineCuspGauge_shift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (P : ℂ → E →L[ℂ] F),
      (∀ (s : ℂ) (x : E), (P (s + 1)) (x + N x) = (P s) x) →
        ∀ (s : ℂ) (x : E),
          (P (s + 1)) (x + N x + d) - (P (s + 1)) (ComplexGeometry.affineCuspPolynomial N d (s + 1)) =
            (P s) x - (P s) (ComplexGeometry.affineCuspPolynomial N d s)
```

</details>

## Final resumed checks — 2026-10-23

Model: GPT-6 (Codex), effort **xhigh**. All 48 nodes are accounted for: 13 complete (four preserved and nine resumed), four direct returns, and 31 dependent blocked nodes. No independent unfinished boundary remains.

| Completed node | Commit | Public outputs |
| --- | --- | ---: |
| C3-N01 | `cd3cdeaf` | 30 |
| C3-N02 | `76f1c5f9` | 14 |
| C3-N04 | `d1c12ef1` | 5 |
| C3-N05 | `6a8c79a3` | 8 |
| C3-N10 (preserved) | `41b9cdea` | 5 |
| C3-N12 | `e4a31758` | 21 |
| C3-N13 | `359b53f3` | 30 |
| C3-N24 (preserved) | `b6f35046` | 1 |
| C3-N25 (preserved) | `4b4117e0` | 1 |
| C3-N32 | `738041c1` | 21 |
| C3-N34 | `23ccb1b9` | 39 |
| C3-N36 | `f97ff1cb` | 46 |
| C3-N42 (preserved) | `ddc83f30` | 34 |

Direct return receipts: C3-N03 `11e9e78d` (Stage 5), C3-N06 `6900128d` (Stage 5), C3-N07 `1333535a` (Stages 1–3 source decomposition), C3-N43 `a273fe0a` (Stage 5). The type returns also describe mathematical obstructions if their unrestricted definitions were intended. The exact blocked-node list is in `PROGRESS.md`.

The first comprehensive build exposed a missing direct `Center.Native.Complex.GraphAlgebra` import in `Center/Proof/AxiomAudit.lean`. That audit imports its modules individually, so the root `Center.lean` registration alone did not expose N13 there. The import was added without changing any proof or public type, and the complete main gate was rerun successfully.

All Lake commands below used the guarded seat wrapper and the required environment:

```text
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'
taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9913 jobs).

taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Solution S6Shortcuts S6 Challenge
Build completed successfully (9635 jobs).

taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9879 jobs).

python3 scripts/lib_stock_census.py --check
stock declarations under Hopf/: 38
ratchet PASS: 38 <= baseline 1648

Lib import isolation: PASS (0 matches)
Shared import isolation: PASS (0 matches)
Center import isolation: PASS (0 matches)
```

The isolation checks range over `*.lean` source files. The audit logs contain 8,128 permitted axiom lists for the library/shared/S6/W4W1 gate and 786 permitted lists for the final Center audit run; zero lists contain an axiom outside `[propext, Classical.choice, Quot.sound]`. All 214 resumed public outputs separately matched the amended importing consumer. The chain reports only the sanctioned pre-existing `Challenge.lean` placeholder warning; that file is unchanged.

### Native-only closure

The completed CHARGED output is `Center.Native.Complex.native_hermitian_signature` in `Center.Native.Complex.GraphAlgebra`. Its actual dependency closure was checked twice:

```text
taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.GraphAlgebra Center.Native.Complex.native_hermitian_signature Shared.Proof.LCP
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Shared.Proof.LCP

taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-2/lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.GraphAlgebra Center.Native.Complex.native_hermitian_signature Hopf
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Hopf
```

The requested full `Center.Native.Complex.PeriodPlane` / `constructedPeriodInput` closure cannot be run: that module and output are absent because the construction is blocked by the recorded returns (in particular N06 through N14/N17/N26/N27). No unknown constant was supplied to the closure script, and no zero count is claimed for the unimplemented period plane.

The coordinator must repair and re-freeze the returned interfaces/source decomposition before a fresh implementation seat resumes them. The checked prefixes in this receipt survive independently of scratch files. The ledger, supplier files, registered hypotheses, frozen proof trees and other lanes are unchanged. No push or merge was performed.

## Resumed 2026-10-23 (amended ledger 72b99b0e…)

Model: GPT-6 (Codex), effort xhigh. Author: Fabian Franz.
Worktree `/home/goblin/hopf-stage6-complex-C3-3`, branch `seat/stage6-complex-C3-3`.
Before editing, verified `git rev-parse HEAD` = `7a1d5d40be3dcb19c80f2b152141664259145f90`
and ledger SHA-256 = `72b99b0e3feeef89aeeb582ff215ba65c8159d152c2ef7d263812aefb569cdcf`,
both exactly matching the second-resumption handoff. Initial status: untracked `SEAT.md` only.
Read the collaboration protocol, exact handoff, Stage 6, Stage 7, standing seat rules and
coordinator rulings (a) and (f). The standing rule selects
`/home/goblin/seats/stage6-complex-C3-3/scratch/` for all scratch files.
The thirteen completed boundaries and all historical receipt sections are preserved.
The amendment supersedes the earlier N03/N06/N07/N43 returns; implementation resumes at N03.

### Actual supplier signatures — amended N03 resumption

The separate supplier probe `scratch/N03Suppliers.lean` exited 0 against the resumed HEAD.
All quoted N03 supplier names agree with the frozen records. The following current-HEAD
transcript also certifies the landed quotient helpers used under ruling (f).

<details><summary>N03 supplier transcript, rechecked 2026-10-23</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@ComplexGeometry.quotientAtlas : {E : Type u_4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u_1} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type u_2} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type u_3} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q
@ComplexGeometry.free_quotient_topology : ∀ {G : Type u_1} [inst : Group G] {M : Type u_2} [inst_1 : TopologicalSpace M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [inst_5 : MulAction G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [ProperlyDiscontinuousSMul G M],
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G M)
@ComplexGeometry.quotient_hol_iff : ∀ {E : Type u_5} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q] {G : Type u_3}
  [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) {F : Type u_6}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F] {Y : Type u_4} [inst_8 : TopologicalSpace Y]
  (b : ComplexGeometry.Atlas F Y) (f : Q → Y),
  ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts f ↔
    ComplexGeometry.Hol a.charts b.charts (f ∘ q)
@ComplexGeometry.quotient_locally_biholomorphic : ∀ {E : Type u_4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q]
  {G : Type u_3} [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  ComplexGeometry.Hol a.charts (ComplexGeometry.quotientAtlas a hq hG).charts q ∧
    ∀ (x : M),
      ComplexGeometry.HolOn (ComplexGeometry.quotientAtlas a hq hG).charts a.charts
        (↑(CoveringQuotient.localInverse hq x)) (CoveringQuotient.localInverse hq x).source
@ComplexGeometry.quotientAtlas_charts : ∀ {E : Type u_4} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_1} [inst_2 : TopologicalSpace M] {Q : Type u_2} [inst_3 : TopologicalSpace Q] {G : Type u_3}
  [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  (ComplexGeometry.quotientAtlas a hq hG).charts = CoveringQuotient.chartedSpace hq
@ComplexManifold.holomorphic_lift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type u_4} [inst_7 : TopologicalSpace Q]
  {G : Type u_5} [inst_8 : Group G] [inst_9 : MulAction G M] {Z : Type u_6} [inst_10 : TopologicalSpace Z]
  [inst_11 : ChartedSpace F Z] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : Z → M),
      Continuous f →
        ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 (q ∘ f) →
          ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 f
@ComplexManifold.holomorphic_descent : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type u_4} [inst_7 : TopologicalSpace Q]
  {G : Type u_5} [inst_8 : Group G] [inst_9 : MulAction G M] {Z : Type u_6} [inst_10 : TopologicalSpace Z]
  [inst_11 : ChartedSpace F Z] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : M → Z),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f →
        (∀ (g : G) (x : M), f (g • x) = f x) →
          ∃! Φ, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 Φ ∧ ∀ (x : M), Φ (q x) = f x
@eventuallyEq_of_localHomeomorph_comp_eq : ∀ {X : Type u_1} {Y : Type u_2} {Z : Type u_3} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] [inst_2 : TopologicalSpace Z] {q : X → Y},
  IsLocalHomeomorph q →
    ∀ {f g : Z → X} {z : Z},
      ContinuousAt f z → ContinuousAt g z → f z = g z → (∀ᶠ (w : Z) in nhds z, q (f w) = q (g w)) → f =ᶠ[nhds z] g
@CoveringQuotient.project_localInverse : ∀ {M : Type u_1} {Q : Type u_2} {G : Type u_3} [inst : TopologicalSpace M]
  [inst_1 : TopologicalSpace Q] [inst_2 : Group G] [inst_3 : MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (x : M) {y : Q}, y ∈ (CoveringQuotient.localInverse hq x).source → q (↑(CoveringQuotient.localInverse hq x) y) = y
@CoveringQuotient.localInverse_symm : ∀ {M : Type u_1} {Q : Type u_2} {G : Type u_3} [inst : TopologicalSpace M]
  [inst_1 : TopologicalSpace Q] [inst_2 : Group G] [inst_3 : MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (x : M), ↑(CoveringQuotient.localInverse hq x).symm = q
```

</details>

## C3-N03 — Flat-bundle sections, amended implementation

- Commit: 42e91a02.
- Destination: `Lib/Geometry/Complex/FlatSections.lean`; exact legacy imports and visibility.
- The earlier N03 return is resolved by the frozen amendment. The associated atlas and local
  charts use the restored topology and finite-dimension instances. The vector and Grassmann
  section equivalences are constructed from orbit representatives and local holomorphic frames.
- All 38 public outputs:

```text
ComplexGeometry.FlatLinearData
ComplexGeometry.FlatLinearData.action
ComplexGeometry.EquivariantVectorMap
ComplexGeometry.equivariantVectorMap_fixed
ComplexGeometry.RankPlane
ComplexGeometry.HolomorphicPlaneMap
ComplexGeometry.FlatLinearData.planeAction
ComplexGeometry.EquivariantPlaneMap
ComplexGeometry.equivariantPlaneMap_fixed
ComplexGeometry.FlatAssociated
ComplexGeometry.flatAssociatedTopology
ComplexGeometry.flatAssociatedMk
ComplexGeometry.flatAssociatedProjection
ComplexGeometry.flatAssociatedProjection_mk
ComplexGeometry.flatBaseAtlas
ComplexGeometry.flatAssociatedAtlas
ComplexGeometry.flatAssociated_topology
ComplexGeometry.flatAssociated_cover
ComplexGeometry.flatAssociatedAtlas_charts
ComplexGeometry.flatProductQuotientCharts
ComplexGeometry.flatLocalLift
ComplexGeometry.flatLocalChart
ComplexGeometry.flatLocalChart_holomorphic
ComplexGeometry.flatLocalChart_source_target
ComplexGeometry.flatLocalChart_apply
ComplexGeometry.flatLocalChart_transition
ComplexGeometry.FlatHolomorphicSection
ComplexGeometry.flatSectionEquiv
ComplexGeometry.flatSectionEquiv_apply
ComplexGeometry.FlatGrassmannAssociated
ComplexGeometry.flatPlaneMk
ComplexGeometry.flatPlaneProjection
ComplexGeometry.FlatHolomorphicPlaneSection
ComplexGeometry.flatPlaneSectionEquiv
ComplexGeometry.flatPlaneSectionEquiv_apply
ComplexGeometry.FlatLinearData.mk
ComplexGeometry.FlatLinearData.linear
ComplexGeometry.FlatLinearData.base_holomorphic
```

- Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-3/lake.sh build Lib.Geometry.Complex.FlatSections` — exit 0, `Build completed successfully (8719 jobs).`
- Separate importing consumer `scratch/N03Axioms.lean` — exit 0.
- Public-type comparison against `C3_Review_Free_Consumer.log`: `N03 type comparison: 38 match; 0 mismatches`. The explicit definition binders were also compared textually with the frozen record.
- Axiom check: all 38 outputs have axiom sets contained in `[propext, Classical.choice, Quot.sound]`; no additional axiom.
- Registered in `Lib.lean`; all 38 outputs appended to `Lib/AxiomAudit.lean`.
- `git diff --check`: exit 0. No forbidden stand-ins or new hypotheses.

### Actual supplier signatures — amended N06 resumption

Both separate importing probes `scratch/N06Suppliers.lean` and `scratch/N06SuppliersMore.lean`
exited 0 against the landed suppliers. All quoted N06 declarations match; the additional
current-HEAD quotient, frame, compactness and atlas-transport helpers are certified under ruling (f).

<details><summary>N06 actual supplier signatures</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.Covariant : {B : Type u_4} →
  [inst : TopologicalSpace B] →
    {E : Type u_5} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_6} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_7} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_8} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {B' : Type u_1} →
                              [inst_9 : TopologicalSpace B'] →
                                {E' : Type u_2} →
                                  [inst_10 : NormedAddCommGroup E'] →
                                    [inst_11 : NormedSpace ℂ E'] →
                                      {V' : Type u_3} →
                                        [inst_12 : NormedAddCommGroup V'] →
                                          [inst_13 : NormedSpace ℝ V'] →
                                            {W' : Type u_7} →
                                              [inst_14 : NormedAddCommGroup W'] →
                                                [inst_15 : NormedSpace ℂ W'] →
                                                  {F' : Type u_8} →
                                                    [inst_16 : NormedAddCommGroup F'] →
                                                      [inst_17 : NormedSpace ℂ F'] →
                                                        {a : ComplexGeometry.Atlas E B} →
                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                            {R : ComplexGeometry.RealForm V W} →
                                                              {R' : ComplexGeometry.RealForm V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                    (B → B') → (V →L[ℝ] V') → Prop
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolomorphicPeriodFamily : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      (F : Type u_5) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max u_1 u_4)
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.fibreTorusAtlas : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      B →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] → ComplexGeometry.Atlas F (V ⧸ Λ)
@ComplexGeometry.lattice_compactSpace : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ], CompactSpace (V ⧸ Λ)
@ComplexGeometry.linear_covariance : ∀ {B : Type u_4} [inst : TopologicalSpace B] {E : Type u_5}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_6}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_7}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_8}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u_1}
  [inst_9 : TopologicalSpace B'] {E' : Type u_2} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type u_3} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_7} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {F' : Type u_8} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (Q : ComplexGeometry.QuotientFrame P) (Q' : ComplexGeometry.QuotientFrame P'),
          ∃ C, ComplexGeometry.HolOn a.charts ⋯ C ⋯ ∧ ∀ (b : B), ⋯
@ComplexGeometry.frameAt : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type u_3} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {W : Type u_4} →
                      [inst_7 : NormedAddCommGroup W] →
                        [inst_8 : NormedSpace ℂ W] →
                          [FiniteDimensional ℂ W] →
                            {F : Type u_5} →
                              [inst_10 : NormedAddCommGroup F] →
                                [inst_11 : NormedSpace ℂ F] →
                                  [FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                          B → ComplexGeometry.QuotientFrame P
@ComplexGeometry.mem_frameAt_domain : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (b : B), b ∈ (ComplexGeometry.frameAt P b).domain
@ComplexGeometry.frameRealEquiv : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → V ≃L[ℝ] F
@ComplexGeometry.complexify_embed : ∀ {V : Type u_2} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type u_3} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type u_1} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_3} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (v : V), (ComplexGeometry.complexify R R' A) (R.embed v) = R'.embed (A v)
@ComplexGeometry.fibreAtlas : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  B →
                                    [FiniteDimensional ℂ E] →
                                      [FiniteDimensional ℝ V] →
                                        [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → ComplexGeometry.Atlas F V
@ComplexGeometry.mkQ_isAddQuotientCoveringMap : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [NormedSpace ℝ V]
  (Λ : Submodule ℤ V) [DiscreteTopology ↥Λ], IsAddQuotientCoveringMap ⇑Λ.mkQ ↥Λ.toAddSubgroup
@ComplexGeometry.fibre_translation_holomorphic : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (b : B) (t : V),
  ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreAtlas P b).charts fun x => t + x
@ComplexGeometry.fibreTorus_cover_holomorphic : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ] (b : B),
  ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreTorusAtlas P Λ b).charts ⇑Λ.mkQ
@ComplexGeometry.vector_sections_fibres : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (x : V), ComplexGeometry.Hol a.charts (ComplexGeometry.vectorAtlas P).charts fun b => (b, x)) ∧
    ∀ (b : B),
      ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.vectorAtlas P).charts fun x => (b, x)
@ComplexManifold.transport_biholomorph : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] {N : Type u_3} [inst_4 : TopologicalSpace N]
  [IsManifold (modelWithCornersSelf ℂ E) 1 M] (h : M ≃ₜ N), ∃ e, e.toHomeomorph = h
@ManifoldAtlasTransport.isManifold : ∀ {H : Type u_1} {M : Type u_2} {N : Type u_3} [inst : TopologicalSpace H]
  [inst_1 : Nonempty H] [inst_2 : TopologicalSpace M] [inst_3 : TopologicalSpace N] [inst_4 : ChartedSpace H M]
  {𝕜 : Type u_4} {E : Type u_5} [inst_5 : NontriviallyNormedField 𝕜] [inst_6 : NormedAddCommGroup E]
  [inst_7 : NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) (h : M ≃ₜ N) [IsManifold I n M],
  IsManifold I n N
@ManifoldAtlasTransport.chartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    {N : Type u_3} →
      [inst : TopologicalSpace H] →
        [Nonempty H] →
          [inst_2 : TopologicalSpace M] → [inst_3 : TopologicalSpace N] → [ChartedSpace H M] → M ≃ₜ N → ChartedSpace H N
```

</details>

## C3-N06 — Exact-kernel fibre description, amended implementation

- Commit: ebf09986.
- Destination: `Lib/Geometry/Complex/FibreQuotient.lean`; exact legacy import and visibility.
- The earlier N06 return is resolved by the amendment. Conjugating translations proves lattice
  invariance; equality of lifts modulo the exact kernel defines the residual action. The actual
  fibre is identified with its residual quotient by a continuous bijection from a compact source
  into a Hausdorff target. Quotient frames prove residual holomorphy, and the finite free quotient
  provides the fibre atlas. The trivial-stabilizer conclusion retains the literal lattice quotient.
- All 27 public outputs:

```text
ComplexGeometry.ExactLatticeExtension
ComplexGeometry.extension_lattice_invariant
ComplexGeometry.extensionProjection
ComplexGeometry.extensionProjection_mk
ComplexGeometry.residualLatticeAction
ComplexGeometry.residualLatticeAction_apply
ComplexGeometry.ResidualLatticeFibre
ComplexGeometry.residualLatticeFibreTopology
ComplexGeometry.residualLatticeMk
ComplexGeometry.ExtensionFibre
ComplexGeometry.extensionFibreTopology
ComplexGeometry.residualLatticeAction_free
ComplexGeometry.extensionFibreHomeomorph
ComplexGeometry.extensionFibreHomeomorph_mk
ComplexGeometry.residualLatticeAction_holomorphic
ComplexGeometry.extensionFibre_complex
ComplexGeometry.extensionFibre_no_stabilizer
ComplexGeometry.ExactLatticeExtension.mk
ComplexGeometry.ExactLatticeExtension.project
ComplexGeometry.ExactLatticeExtension.surjective
ComplexGeometry.ExactLatticeExtension.translations
ComplexGeometry.ExactLatticeExtension.injective
ComplexGeometry.ExactLatticeExtension.kernel
ComplexGeometry.ExactLatticeExtension.base
ComplexGeometry.ExactLatticeExtension.base_kernel
ComplexGeometry.ExactLatticeExtension.translation_linear
ComplexGeometry.ExactLatticeExtension.translation_shift
```

- Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-3/lake.sh build Lib.Geometry.Complex.FibreQuotient` — exit 0, `Build completed successfully (8748 jobs).`
- Separate importing consumer `scratch/N06Axioms.lean` — exit 0.
- Public-type comparison against `C3_Review_Free_Consumer.log`: `N06 type comparison: 27 match; 0 mismatches`. Explicit definition binders also compared textually with the frozen record.
- Axiom check: all 27 outputs have axiom sets contained in `[propext, Classical.choice, Quot.sound]`; no additional axiom.
- Registered in `Lib.lean`; all 27 outputs appended to `Lib/AxiomAudit.lean`.
- `git diff --check`: exit 0. No forbidden stand-ins or new hypotheses.


## Standard-gate checkpoint after N03 and N06, 2026-10-23

The first comprehensive build detected that this seat's two `Lib.lean` imports
had been appended after its module documentation. They are now in the existing
import block. No pre-existing import or supplier declaration changed. All gates
below were rerun after this correction through the guarded wrapper, with the
required Git environment and `taskset -c 16-19`.

```text
build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9928 jobs).  [exit 0]
build Solution S6Shortcuts S6 Challenge
Build completed successfully (9644 jobs).  [exit 0]
build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9888 jobs).  [exit 0]
python3 scripts/lib_stock_census.py --check
stock declarations under Hopf/: 38
ratchet PASS: 38 <= baseline 1648
```

The comprehensive audit logs contain no axiom outside
`[propext, Classical.choice, Quot.sound]` (8,298 axiom lists in the audit
build; 837 in the standard build). Import-isolation checks: zero prohibited
imports under Lib, Shared, and Center. `git diff --check`: exit 0.

The completed charged target available at this point is the existing
`Center.Native.Complex.native_hermitian_signature` in
`Center.Native.Complex.GraphAlgebra`. Its closure checks are:

```text
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Hopf
```

Both commands exited 0. These certify that completed target only. The
requested final PeriodPlane target has not been constructed yet; its closure
checks remain due when its boundary is implemented. Logs are in this seat's
`scratch/Final-*.log`; `scratch/Final-status.txt` records five exit-zero statuses.

C3-N49 is in progress. No new Stage-5 or Stage-1–3 return is established.


## C3-N49 — local wedge prefix checkpoint

N49 remains in progress, with no new return. The checked prefix is preserved
verbatim in `N49-PREFIX.md` beside this receipt, so it is recoverable from the
branch alone. It proves the centered disc homeomorphism, reflection normal
forms, chamber connectedness, preservation of exact order, wall separation,
and the local open-wedge equality. The 83 declarations in the prefix axiom
probe have only permitted axioms; source and probe exited 0. This does not
claim the absent `triangle_primitive_sectors` output or a completed boundary.
The next proof steps are the closed wedge, polar form, and dihedral angle bound.


## Actual supplier signatures — N49, resumed seat

`scratch/N49Suppliers.lean` imports the two exact production dependencies and
checks the four quoted supplier names. It exited 0 against this seat's HEAD
before the boundary used them. Verbatim current-HEAD types:

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
```

## C3-N49 — Primitive sectors of a reflected triangle

- Commit: 8655965f.
- Destination: `Lib/Analysis/Complex/RiemannMapping/TriangleGeometry.lean`;
  exact legacy imports, namespaces, and public signatures.
- P009a is implemented completely. The explicit centered coordinate is a disc
  homeomorphism; real negative-determinant anti-Möbius formulas fixing the
  center become unit conjugate-linear maps. The compact-disc interior makes
  the chamber connected, and the cross-chamber condition excludes all walls.
  The two incident reflection lines bound a convex local wedge; its relative
  boundary is empty away from the walls, so it is filled by the chamber.
  Shrinking excludes the nonincident wall. Limits give the closed wedge,
  and polar coordinates give its open and closed angular descriptions.
  Faithfulness transfers exact group order to coordinate rotations.
  All `2*k` rotational and reflected arcs are disjoint by the recorded
  same-chamber and cross-chamber conditions; their Haar lengths sum to at
  most `2*pi`. The product-order lower bound then forces `alpha = pi/k`.
  Both finite-corner conclusions are proved without any new hypothesis.
- All 48 public outputs:

```text
ComplexGeometry.upperAtlas
ComplexGeometry.triangleOrbit
ComplexGeometry.CompactifiedTriangleQuotient
ComplexGeometry.ReflectedTriangle
ComplexGeometry.ReflectedTriangle.mk
ComplexGeometry.ReflectedTriangle.orders
ComplexGeometry.ReflectedTriangle.chamber
ComplexGeometry.ReflectedTriangle.nonempty
ComplexGeometry.ReflectedTriangle.reflection
ComplexGeometry.ReflectedTriangle.involution
ComplexGeometry.ReflectedTriangle.antiMobius
ComplexGeometry.ReflectedTriangle.compactTriangle
ComplexGeometry.ReflectedTriangle.interior
ComplexGeometry.ReflectedTriangle.edge_boundary
ComplexGeometry.ReflectedTriangle.p₁
ComplexGeometry.ReflectedTriangle.p₂
ComplexGeometry.ReflectedTriangle.distinct
ComplexGeometry.ReflectedTriangle.first_vertex
ComplexGeometry.ReflectedTriangle.second_vertex
ComplexGeometry.ReflectedTriangle.no_third_finite_vertex
ComplexGeometry.ReflectedTriangle.g₁
ComplexGeometry.ReflectedTriangle.g₂
ComplexGeometry.ReflectedTriangle.generators
ComplexGeometry.ReflectedTriangle.first_product
ComplexGeometry.ReflectedTriangle.second_product
ComplexGeometry.ReflectedTriangle.first_order
ComplexGeometry.ReflectedTriangle.second_order
ComplexGeometry.ReflectedTriangle.faithful
ComplexGeometry.ReflectedTriangle.proper
ComplexGeometry.ReflectedTriangle.holomorphic
ComplexGeometry.ReflectedTriangle.cover
ComplexGeometry.ReflectedTriangle.same_triangle
ComplexGeometry.ReflectedTriangle.across_triangles
ComplexGeometry.ReflectedTriangle.first_stabilizer
ComplexGeometry.ReflectedTriangle.second_stabilizer
ComplexGeometry.ReflectedTriangle.other_stabilizers
ComplexGeometry.ReflectedTriangle.cusp
ComplexGeometry.ReflectedTriangle.cusp_holomorphic
ComplexGeometry.ReflectedTriangle.cusp_shift
ComplexGeometry.ReflectedTriangle.height
ComplexGeometry.ReflectedTriangle.height_positive
ComplexGeometry.ReflectedTriangle.precisely_invariant
ComplexGeometry.ReflectedTriangle.strip_left
ComplexGeometry.ReflectedTriangle.strip
ComplexGeometry.triangleCornerCoordinate
ComplexGeometry.TriangleCornerSector
ComplexGeometry.triangle_chamber_avoids_reflections
ComplexGeometry.triangle_primitive_sectors
```

- Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-3/lake.sh build Lib.Analysis.Complex.RiemannMapping.TriangleGeometry` — exit 0, `Build completed successfully (8718 jobs).`
- Separate importing consumer `scratch/N49Axioms.lean` — exit 0.
- Public-type comparison against the frozen amended consumer:
  `N49 type comparison: 48 match; 0 mismatches`.
- Definition binders and the reflected-triangle prelude compared textually
  with the frozen N49 record. No change to its fields or visibility.
- Axiom check: all 48 outputs have axiom sets contained in
  `[propext, Classical.choice, Quot.sound]`; no additional axiom.
- Registered in `Lib.lean`; all 48 public outputs appended to `Lib/AxiomAudit.lean`.
- `git diff --check`: exit 0. No forbidden stand-in or new registered hypothesis.
- The earlier prefix checkpoint `33775508` and `N49-PREFIX.md` are historical;
  the complete proof now lives in the production destination.
- No new return. Next boundary: C3-N07, consuming the two primitive sectors.


## Actual supplier signatures — N07, resumed seat

The N07 supplier probes import exactly the record's four production modules.
`scratch/N07Suppliers.lean` and `scratch/N07SuppliersMore.lean` both exited 0
before the corresponding supplier declarations were consumed. The latter
also certifies the current-HEAD N49 helper types used for the explicit corner
coordinates, under the landed-HEAD-input ruling. Verbatim current-HEAD types:

<details>
<summary>N07 supplier signature probes</summary>

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Atlas.mk : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@RiemannMapping.exists_bijOn_unitBall_deriv_ne_zero_map_eq_zero : ∀ {U : Set ℂ},
  IsOpen U →
    IsSimplyConnected U →
      U ≠ Set.univ →
        ∀ {x₀ : ℂ},
          x₀ ∈ U → ∃ f, DifferentiableOn ℂ f U ∧ Set.BijOn f U (Metric.ball 0 1) ∧ (∀ z ∈ U, deriv f z ≠ 0) ∧ f x₀ = 0
RiemannMapping.riemannMap : (U : TopologicalSpace.Opens ℂ) → IsSimplyConnected ↑U → ↑U ≠ Set.univ → ↥U → ℂ → ℂ
RiemannMapping.riemannMap_spec : ∀ (U : TopologicalSpace.Opens ℂ) (hUc : IsSimplyConnected ↑U) (hU : ↑U ≠ Set.univ)
  (x₀ : ↥U),
  DifferentiableOn ℂ (RiemannMapping.riemannMap U hUc hU x₀) ↑U ∧
    Set.BijOn (RiemannMapping.riemannMap U hUc hU x₀) ↑U ↑RiemannMapping.unitDisc ∧
      (∀ z ∈ U, deriv (RiemannMapping.riemannMap U hUc hU x₀) z ≠ 0) ∧ RiemannMapping.riemannMap U hUc hU x₀ ↑x₀ = 0
@RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart : ∀ {D U : Set ℂ}
  (e : ↑D ≃ₜ ↑(Metric.ball 0 1)) {f φ : ℂ → ℂ},
  (∀ (z : ↑D), f ↑z = ↑(e z)) →
    IsOpen U →
      DifferentiableOn ℂ f D →
        DifferentiableOn ℂ φ (U ∩ {z | 0 < z.im}) →
          ContinuousOn φ (U ∩ {z | 0 ≤ z.im}) →
            Set.MapsTo φ (U ∩ {z | 0 < z.im}) D →
              (∀ (t : ℝ), ↑t ∈ U → φ ↑t ∉ D) →
                ∀ {x : ℝ},
                  ↑x ∈ U →
                    ∃ r > 0,
                      ∃ H,
                        AnalyticOnNhd ℂ H (Metric.ball (↑x) r) ∧
                          Set.EqOn H (f ∘ φ) (Metric.ball (↑x) r ∩ {z | 0 < z.im}) ∧
                            Set.EqOn H (fun z => ((starRingEnd ℂ) (f (φ ((starRingEnd ℂ) z))))⁻¹)
                                (Metric.ball (↑x) r ∩ {z | z.im < 0}) ∧
                              (∀ (t : ℝ), ↑t ∈ Metric.ball (↑x) r → ‖H ↑t‖ = 1) ∧
                                HasStrictDerivAt H (deriv H ↑x) ↑x ∧
                                  deriv H ↑x ≠ 0 ∧ ∀ᶠ (z : ℂ) in nhds ↑x, ‖H z‖ < 1 ↔ 0 < z.im
@RiemannBoundary.exists_conformal_extension_discHomeomorph_at_ideal_vertex : ∀ {D : Set ℂ}
  (e : ↑D ≃ₜ ↑(Metric.ball 0 1)) {f : ℂ → ℂ},
  (∀ (z : ↑D), f ↑z = ↑(e z)) →
    DifferentiableOn ℂ f D →
      ∀ (a B : ℝ) {c : ℝ},
        0 < c →
          (∀ (z : ℂ), a < z.re → z.re < a + c * Real.pi → B < z.im → z ∈ D) →
            (∀ (z : ℂ), B < z.im → z.re = a ∨ z.re = a + c * Real.pi → z ∉ D) →
              ∃ r > 0,
                ∃ H,
                  AnalyticOnNhd ℂ H (Metric.ball 0 r) ∧
                    Set.EqOn H (f ∘ RiemannBoundary.logHalfStrip a c) (Metric.ball 0 r ∩ {z | 0 < z.im}) ∧
                      Set.EqOn H
                          (fun z => ((starRingEnd ℂ) (f (RiemannBoundary.logHalfStrip a c ((starRingEnd ℂ) z))))⁻¹)
                          (Metric.ball 0 r ∩ {z | z.im < 0}) ∧
                        (∀ (t : ℝ), ↑t ∈ Metric.ball 0 r → ‖H ↑t‖ = 1) ∧
                          HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧ ∀ᶠ (z : ℂ) in nhds 0, ‖H z‖ < 1 ↔ 0 < z.im
@RiemannBoundary.continuousWithinAt_log_closedUpper : ∀ {q : ℂ}, q ≠ 0 → ContinuousWithinAt Complex.log {z | 0 ≤ z.im} q
ComplexGeometry.triangleDiscInverse : UpperHalfPlane → ℂ → ℂ
ComplexGeometry.triangleDiscInverse_im_pos : ∀ (p : UpperHalfPlane) {w : ℂ},
  ‖w‖ < 1 → 0 < (ComplexGeometry.triangleDiscInverse p w).im
ComplexGeometry.triangleCoordinate_discInverse : ∀ (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1),
  ComplexGeometry.triangleCornerCoordinate p 1 { coe := ComplexGeometry.triangleDiscInverse p w, coe_im_pos := ⋯ } = w
@ComplexGeometry.triangle_unit_mul_conj : ∀ {u : ℂ}, ‖u‖ = 1 → u * (starRingEnd ℂ) u = 1
@ComplexGeometry.triangle_polar_norm : ∀ {t : ℝ}, 0 ≤ t → ∀ (θ : ℝ), ‖↑t * Complex.exp (Complex.I * ↑θ)‖ = t
ComplexGeometry.triangle_polar_im : ∀ (t θ : ℝ), (↑t * Complex.exp (Complex.I * ↑θ)).im = t * Real.sin θ
@ComplexGeometry.triangle_primitive_sectors : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.TriangleCornerSector T.chamber T.reflection T.p₁ m 0 1 ∧
    ComplexGeometry.TriangleCornerSector T.chamber T.reflection T.p₂ n 1 2
```

</details>

## C3-N07 — Riemann-map prefix checkpoint

N07 is in progress with no new return. `N07-PREFIX.md` preserves the checked
source in the branch: the two preliminary local-curve lemmas, the chamber disc
homeomorphism, simple connectivity and properness of the planar chamber, the
chosen Riemann map with its nonzero derivative, and its disc homeomorphism.
Source and the 28-declaration axiom probe exited 0, with only permitted axioms.
These are the beginning of P010, not a completed public N07 boundary. The
compact boundary extension, doubling, normalization, local orders and primitive
cusp pole remain. No partial production module is registered or committed.

## Standard-gate checkpoint after N49, 2026-10-23

All five wrapper commands exited 0 after N49 was registered:

```text
build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9929 jobs).
build Solution S6Shortcuts S6 Challenge
Build completed successfully (9645 jobs).
build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9889 jobs).
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Hopf
```

The closure commands still target `Center.Native.Complex.GraphAlgebra` and
`Center.Native.Complex.native_hermitian_signature`, the completed charged target
available at this point. The final PeriodPlane target remains unconstructed
and its specific closure checks remain due. This is not a claim that the
entire packet is complete.

Audit log analysis: 8,346 axiom lists in the audit build, 837 in the standard
build; zero outside `[propext, Classical.choice, Quot.sound]`. Census:
`stock declarations under Hopf/: 38`; `ratchet PASS: 38 <= baseline 1648`.
Import-isolation scans under Lib, Shared and Center: zero prohibited imports.
`git diff --check`: exit 0. No package changes, push or merge.

## C3-N07 — finite-boundary extension checkpoint

The durable `N07-PREFIX.md` now contains the root-chart and boundary work
following the earlier Riemann-map prefix. All finite boundary points have
primitive power half-charts (degrees m, n, or 1), the C1 conformal-extension
theorem applies, and the resulting limits give a continuous map of the finite
closed chamber to the closed disc. The logarithmic cusp extension is also
proved. This translates P009–P010; it introduces no new hypothesis.

Source check and the 75-declaration axiom probe: exit 0. All 75 axiom sets lie
in `[propext, Classical.choice, Quot.sound]`. No completed N07 boundary is
claimed. The cusp limit in the given compactification, inverse boundary limits,
doubling, normalization, orders, and primitive pole remain. No new return.

### Additional actual supplier signatures for N07

`N07SuppliersExtra.lean`: exit 0, checked against landed HEAD. The additional
C1 compactification helpers are certified inputs under coordinator ruling (f).
No C1/C2 source was changed.

<details>
<summary>Verbatim current-HEAD type certificate</summary>

```text
ComplexGeometry.triangleCornerCoordinate_factor : ∀ (p z : UpperHalfPlane) (u : ℂ),
  ComplexGeometry.triangleCornerCoordinate p u z = u * ComplexGeometry.triangleCornerCoordinate p 1 z
ComplexGeometry.triangleDiscInverse_coordinate : ∀ (p z : UpperHalfPlane),
  ComplexGeometry.triangleDiscInverse p (ComplexGeometry.triangleCornerCoordinate p 1 z) = ↑z
ComplexGeometry.triangleCornerCoordinate_continuous : ∀ (p : UpperHalfPlane) (u : ℂ),
  Continuous (ComplexGeometry.triangleCornerCoordinate p u)
@ComplexGeometry.triangle_reflection_positive_coordinate : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3)
  (p : UpperHalfPlane),
  (T.reflection i) p = p →
    ∃ u,
      ‖u‖ = 1 ∧
        (∀ (z : UpperHalfPlane),
            ComplexGeometry.triangleCornerCoordinate p u ((T.reflection i) z) =
              (starRingEnd ℂ) (ComplexGeometry.triangleCornerCoordinate p u z)) ∧
          ∀ z ∈ T.chamber, 0 < (ComplexGeometry.triangleCornerCoordinate p u z).im
@ComplexGeometry.triangle_reflection_avoiding_disc : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3)
  (p : UpperHalfPlane),
  (T.reflection i) p ≠ p →
    ∀ {u : ℂ},
      ‖u‖ = 1 →
        ∃ ε,
          0 < ε ∧
            ε < 1 ∧
              ∀ (z : UpperHalfPlane), ‖ComplexGeometry.triangleCornerCoordinate p u z‖ < ε → (T.reflection i) z ≠ z
@ComplexGeometry.triangle_reflection_fixed_iff_real : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3)
  (p : UpperHalfPlane) {u : ℂ},
  ‖u‖ = 1 →
    (∀ (z : UpperHalfPlane),
        ComplexGeometry.triangleCornerCoordinate p u ((T.reflection i) z) =
          (starRingEnd ℂ) (ComplexGeometry.triangleCornerCoordinate p u z)) →
      ∀ (z : UpperHalfPlane), (T.reflection i) z = z ↔ (ComplexGeometry.triangleCornerCoordinate p u z).im = 0
ComplexGeometry.triangle_wedge_preconnected : ∀ (p : UpperHalfPlane) {u : ℂ},
  ‖u‖ = 1 →
    ∀ (v : ℂ) {ε : ℝ},
      ε < 1 →
        IsPreconnected
          {z |
            ‖ComplexGeometry.triangleCornerCoordinate p u z‖ < ε ∧
              0 < (ComplexGeometry.triangleCornerCoordinate p u z).im ∧
                ((starRingEnd ℂ) v * ComplexGeometry.triangleCornerCoordinate p u z).im < 0}
@ComplexGeometry.triangle_chamber_contains_connected : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n)
  (S : Set UpperHalfPlane),
  IsPreconnected S → (S ∩ ↑T.chamber).Nonempty → (∀ z ∈ S, ∀ (i : Fin 3), (T.reflection i) z ≠ z) → S ⊆ ↑T.chamber
@RiemannBoundary.discHomeomorphInverse : {X : Type u_1} →
  [inst : TopologicalSpace X] → {D : Set X} → ↑D ≃ₜ ↑(Metric.ball 0 1) → ℂ → X
@RiemannBoundary.discHomeomorphInverse_of_mem : ∀ {X : Type u_1} [inst : TopologicalSpace X] {D : Set X}
  (e : ↑D ≃ₜ ↑(Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball 0 1),
  RiemannBoundary.discHomeomorphInverse e z = ↑(e.symm ⟨z, hz⟩)
@RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  {D : Set X} (e : ↑D ≃ₜ ↑(Metric.ball 0 1)) {f : X → ℂ},
  (∀ (z : ↑D), f ↑z = ↑(e z)) →
    ∀ {φ : ℂ → X} {H : ℂ → ℂ} {d : ℂ},
      ContinuousAt φ 0 →
        HasStrictDerivAt H d 0 →
          d ≠ 0 →
            (∀ᶠ (z : ℂ) in nhds 0, ‖H z‖ < 1 → φ z ∈ D ∧ f (φ z) = H z) →
              Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e) (nhdsWithin (H 0) (Metric.ball 0 1)) (nhds (φ 0))
@RiemannBoundary.unitCircle_mem_closure_unitBall : ∀ {w : ℂ}, ‖w‖ = 1 → w ∈ closure (Metric.ball 0 1)
@RiemannBoundary.boundary_points_eq_of_equal_disc_values : ∀ {X : Type u_1} [inst : TopologicalSpace X] {D : Set X}
  [T2Space X] (e : ↑D ≃ₜ ↑(Metric.ball 0 1)) {f : X → ℂ},
  (∀ (z : ↑D), f ↑z = ↑(e z)) →
    ∀ {φ ψ : ℂ → X} {F G : ℂ → ℂ} {dF dG : ℂ},
      ContinuousAt φ 0 →
        ContinuousAt ψ 0 →
          HasStrictDerivAt F dF 0 →
            dF ≠ 0 →
              HasStrictDerivAt G dG 0 →
                dG ≠ 0 →
                  (∀ᶠ (z : ℂ) in nhds 0, ‖F z‖ < 1 → φ z ∈ D ∧ f (φ z) = F z) →
                    (∀ᶠ (z : ℂ) in nhds 0, ‖G z‖ < 1 → ψ z ∈ D ∧ f (ψ z) = G z) → ‖F 0‖ = 1 → F 0 = G 0 → φ 0 = ψ 0
@RiemannBoundary.DiscBoundaryLimits : {X : Type u_1} →
  [inst : TopologicalSpace X] → {D : Set X} → ↑D ≃ₜ ↑(Metric.ball 0 1) → Prop
@RiemannBoundary.closedDiscHomeomorph : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {D : Set X} →
      [T2Space X] →
        [CompactSpace X] →
          Dense D →
            (e : ↑D ≃ₜ ↑(Metric.ball 0 1)) → RiemannBoundary.DiscBoundaryLimits e → X ≃ₜ ↑(Metric.closedBall 0 1)
@RiemannBoundary.closedDiscHomeomorph_coe : ∀ {X : Type u_1} [inst : TopologicalSpace X] {D : Set X}
  [inst_1 : T2Space X] [inst_2 : CompactSpace X] (hD : Dense D) (e : ↑D ≃ₜ ↑(Metric.ball 0 1))
  (hb : RiemannBoundary.DiscBoundaryLimits e) (z : ↑D), ↑((RiemannBoundary.closedDiscHomeomorph hD e hb) ↑z) = ↑(e z)
RiemannBoundary.halfStripExp : ℝ → ℝ → ℂ → ℂ
RiemannBoundary.logHalfStrip_halfStripExp : ∀ (a : ℝ) {c : ℝ},
  0 < c →
    ∀ {z : ℂ},
      z.re ∈ Set.Ioo a (a + c * Real.pi) → RiemannBoundary.logHalfStrip a c (RiemannBoundary.halfStripExp a c z) = z
RiemannBoundary.norm_halfStripExp : ∀ (a c : ℝ) (z : ℂ), ‖RiemannBoundary.halfStripExp a c z‖ = Real.exp (-z.im / c)
RiemannBoundary.halfStripExp_im_pos : ∀ (a : ℝ) {c : ℝ},
  0 < c → ∀ {z : ℂ}, z.re ∈ Set.Ioo a (a + c * Real.pi) → 0 < (RiemannBoundary.halfStripExp a c z).im
RiemannBoundary.onePointLogHalfStrip : ℝ → ℝ → ℂ → OnePoint ℂ
RiemannBoundary.continuousAt_onePointLogHalfStrip_zero : ∀ (a : ℝ) {c : ℝ},
  0 < c → ContinuousAt (RiemannBoundary.onePointLogHalfStrip a c) 0
```

</details>

## C3-N07 — closed-chamber disc homeomorphism checkpoint

The source archived in `N07-PREFIX.md` is now checked through
`triangleClosedDiscHomeomorph_apply` (120 declarations). The finite inverse
boundary limits give finite injectivity. Compact horizontal levels, connected
punctured disc neighborhoods, and the vertical cusp ray prove that cusp height
tends to infinity in the specified compactification. The logarithmic extension
therefore supplies the cusp limit. The ray and finite inverse limits separate
the cusp value from every finite value. Continuity, compactness, and interior
surjectivity then give the closed-disc homeomorphism described in P010.

Source check and axiom probe: exit 0; 120 axiom sets, zero outside
`[propext, Classical.choice, Quot.sound]`. The extra import of the landed
`DiscCompactification` module supplies the previously certified C1 inverse-limit
helper under ruling (f). No supplier source or public signature was changed.
No new return. Normalization, doubling, orbit-quotient identification, local
orders, uniqueness, and primitive cusp pole remain; N07 is not complete.

### Actual supplier signatures for the three-point normalization

`N07SuppliersMobius.lean`: exit 0; verbatim current-HEAD types follow.

<details>
<summary>Three-point normalization inputs</summary>

```text
@ComplexGeometry.triangle_vertex_properties : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  (T.p₁ ∈ closure ↑T.chamber ∧ (T.reflection 0) T.p₁ = T.p₁ ∧ (T.reflection 1) T.p₁ = T.p₁) ∧
    T.p₂ ∈ closure ↑T.chamber ∧ (T.reflection 1) T.p₂ = T.p₂ ∧ (T.reflection 2) T.p₂ = T.p₂
RiemannSphere.closedDiscWithoutPole : ℂ → Set ℂ
RiemannSphere.closedOrientedHalfPlane : ℝ → Set ℂ
RiemannSphere.MobiusCircle.crossRatio : ℂ → ℂ → ℂ → ℂ → ℂ
RiemannSphere.MobiusCircle.orientation : ℂ → ℂ → ℂ → ℝ
@RiemannSphere.MobiusCircle.orientation_ne_zero : ∀ {a b c : ℂ},
  ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → b ≠ a → b ≠ c → a ≠ c → RiemannSphere.MobiusCircle.orientation a b c ≠ 0
RiemannSphere.MobiusCircle.crossRatio_at_zero : ∀ (a b c : ℂ), RiemannSphere.MobiusCircle.crossRatio a b c a = 0
@RiemannSphere.MobiusCircle.crossRatio_at_one : ∀ {a b c : ℂ},
  b ≠ a → b ≠ c → RiemannSphere.MobiusCircle.crossRatio a b c b = 1
@RiemannSphere.closedDiscHalfPlaneHomeomorph : {a b c : ℂ} →
  a ≠ b →
    a ≠ c →
      b ≠ c →
        ‖a‖ = 1 →
          ‖b‖ = 1 →
            ‖c‖ = 1 →
              ↑(RiemannSphere.closedDiscWithoutPole c) ≃ₜ
                ↑(RiemannSphere.closedOrientedHalfPlane (RiemannSphere.MobiusCircle.orientation a b c))
@RiemannSphere.closedDiscHalfPlaneHomeomorph_apply : ∀ {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (z : ↑(RiemannSphere.closedDiscWithoutPole c)),
  ↑((RiemannSphere.closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc) z) =
    RiemannSphere.MobiusCircle.crossRatio a b c ↑z
@RiemannSphere.closedDiscHalfPlaneHomeomorph_strict_iff : ∀ {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (z : ↑(RiemannSphere.closedDiscWithoutPole c)),
  0 <
      RiemannSphere.MobiusCircle.orientation a b c *
        (↑((RiemannSphere.closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc) z)).im ↔
    ‖↑z‖ < 1
RiemannSphere.threePointBiholomorph : (a b c : ℂ) → a ≠ b → a ≠ c → b ≠ c → RiemannSphere.Biholomorph
RiemannSphere.threePointBiholomorph_coe : ∀ (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : ℂ),
  z ≠ c → (RiemannSphere.threePointBiholomorph a b c hab hac hbc) ↑z = ↑((z - a) * (b - c) / ((z - c) * (b - a)))
RiemannSphere.threePointBiholomorph_third : ∀ (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
  (RiemannSphere.threePointBiholomorph a b c hab hac hbc) ↑c = OnePoint.infty
@RiemannSphere.crossRatio_holomorphicOn_disc : ∀ {a b c : ℂ},
  a ≠ b → ‖c‖ = 1 → ContDiffOn ℂ ⊤ (RiemannSphere.MobiusCircle.crossRatio a b c) {z | ‖z‖ < 1}
```

</details>

## C3-N07 — normalized doubled orbit map checkpoint

The current archive in `N07-PREFIX.md` is checked through
`trianglePlaneOrbit_equiv` (150 declarations). The three marked disc values
are distinct. Their cross ratio identifies the finite closed chamber with a
closed oriented half-plane, sends the vertices to 0 and 1, and sends its
finite boundary to the real axis. The middle reflection normalizes the acting
group. Gluing the two half-planes therefore gives a continuous bijection from
ℂ to the finite orbit quotient, with the set equivalence recorded explicitly.

Source and axiom probe: exit 0; 150 axiom sets, zero outside
`[propext, Classical.choice, Quot.sound]`. This is still a proof prefix:
continuity and holomorphicity of the inverse coordinate, the final atlas and
sphere coordinate, local orders, uniqueness, and primitive cusp pole remain.
No new return or registered hypothesis. The closed-disc checkpoint is
`f51ec671`; this archive supersedes it.

## Actual supplier signatures — finite power charts

The additional N49 helper inputs below were checked against landed HEAD before
use (`N07SuppliersLocal.log`, exit 0). They implement the frozen primitive-sector
construction; no supplier declaration or frozen signature was changed.

<details><summary>Verbatim current-HEAD types</summary>

```text
ComplexGeometry.triangleCornerCoordinate_injective : ∀ (p : UpperHalfPlane) {u : ℂ},
  u ≠ 0 → Function.Injective (ComplexGeometry.triangleCornerCoordinate p u)
ComplexGeometry.triangleCornerCoordinate_norm_lt : ∀ (p z : UpperHalfPlane) {u : ℂ},
  ‖u‖ = 1 → ‖ComplexGeometry.triangleCornerCoordinate p u z‖ < 1
ComplexGeometry.triangleCornerCoordinate_center : ∀ (p : UpperHalfPlane) (u : ℂ),
  ComplexGeometry.triangleCornerCoordinate p u p = 0
@ComplexGeometry.triangle_rotation_powers : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  (p : UpperHalfPlane) (u q : ℂ) (g : G),
  (∀ (z : UpperHalfPlane),
      ComplexGeometry.triangleCornerCoordinate p u (g • z) = q * ComplexGeometry.triangleCornerCoordinate p u z) →
    ∀ (l : ℕ) (z : UpperHalfPlane),
      ComplexGeometry.triangleCornerCoordinate p u (g ^ l • z) = q ^ l * ComplexGeometry.triangleCornerCoordinate p u z
@ComplexGeometry.triangle_rotation_order : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (p : UpperHalfPlane) {u q : ℂ},
  ‖u‖ = 1 →
    ∀ (g : G),
      (∀ (z : UpperHalfPlane),
          ComplexGeometry.triangleCornerCoordinate p u (g • z) = q * ComplexGeometry.triangleCornerCoordinate p u z) →
        orderOf q = orderOf g
@ComplexGeometry.triangle_reflection_rotated_coordinate : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3)
  (p : UpperHalfPlane),
  (T.reflection i) p = p →
    ∀ {u : ℂ},
      ‖u‖ = 1 →
        ∃ v,
          ‖v‖ = 1 ∧
            ∀ (z : UpperHalfPlane),
              ComplexGeometry.triangleCornerCoordinate p u ((T.reflection i) z) =
                v * (starRingEnd ℂ) (ComplexGeometry.triangleCornerCoordinate p u z)
ComplexGeometry.triangleCornerCoordinate_mul : ∀ (p z : UpperHalfPlane) (u v : ℂ),
  ComplexGeometry.triangleCornerCoordinate p (v * u) z = v * ComplexGeometry.triangleCornerCoordinate p u z
ComplexGeometry.triangleCoordinate_discInverse : ∀ (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1),
  ComplexGeometry.triangleCornerCoordinate p 1 { coe := ComplexGeometry.triangleDiscInverse p w, coe_im_pos := ⋯ } = w
ComplexGeometry.triangleDiscInverse_coordinate : ∀ (p z : UpperHalfPlane),
  ComplexGeometry.triangleDiscInverse p (ComplexGeometry.triangleCornerCoordinate p 1 z) = ↑z
@ComplexGeometry.triangleOrbit_smul : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] (g : G)
  (z : UpperHalfPlane), ComplexGeometry.triangleOrbit G (g • z) = ComplexGeometry.triangleOrbit G z
```

</details>

## C3-N07 — holomorphic sphere coordinate and marked orders checkpoint

`N07-PREFIX.md` now preserves 193 checked declarations through
`triangleCoordinate_vertex_orders`. A primitive power chart agrees with the
analytic reflection of the chamber Riemann map on both sides of the real axis.
This proves holomorphicity at finite chamber-boundary points. Reflection and
the group action transfer it to the full upper half-plane. The normalized
finite orbit equivalence is therefore a homeomorphism. Its one-point extension
is the frozen sphere coordinate; transporting the standard sphere atlas gives
the frozen compact atlas and biholomorphicity output. Normalization,
holomorphicity, orbit separation, and the two marked multiplicities are proved.

Source and axiom probe: exit 0; 193 axiom sets; zero outside
`[propext, Classical.choice, Quot.sound]`. The source hash is
`d1dd1a9cb9457005ec5b35ac51647ad7dc8e72af4fefaa20dc66b46245e75211`. The full N07 boundary is not yet complete: uniqueness,
multiplicity one on the other orbits, and the primitive cusp-pole expansion
remain. No return or registered hypothesis. The prior normalized doubled-map
checkpoint is `b06529d9`.

## Actual supplier signatures — sphere rigidity

The following landed C1 sphere-chart and reciprocal-map declarations were
checked before use (`N07SuppliersSphere.log`, exit 0, importing the existing
`Lib.Analysis.Complex.Mobius`). These inputs are certified under ruling (f).

<details><summary>Verbatim current-HEAD types</summary>

```text
@TwoAffineCharts.parametrization : {Y : Type u_1} →
  [inst : TopologicalSpace Y] → [T2Space Y] → TwoAffineCharts Y → Bool → OpenPartialHomeomorph ℂ Y
@TwoAffineCharts.parametrization_target : ∀ {Y : Type u_1} [inst : TopologicalSpace Y] [inst_1 : T2Space Y]
  (A : TwoAffineCharts Y) (b : Bool), (A.parametrization b).target = Set.range (A.affineMap b)
@TwoAffineCharts.parametrization_symm_apply : ∀ {Y : Type u_1} [inst : TopologicalSpace Y] [inst_1 : T2Space Y]
  (A : TwoAffineCharts Y) (b : Bool) (z : ℂ), ↑(A.parametrization b).symm (A.affineMap b z) = z
@TwoAffineCharts.affineMap : {Y : Type u_1} → [inst : TopologicalSpace Y] → TwoAffineCharts Y → Bool → ℂ → Y
@TwoAffineCharts.affineMap_holomorphic : ∀ {Y : Type u_1} [inst : TopologicalSpace Y] [inst_1 : T2Space Y]
  (A : TwoAffineCharts Y) (b : Bool), ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ⊤ (A.affineMap b)
RiemannSphere.standardCharts : TwoAffineCharts RiemannSphere
@RiemannSphere.infinityParametrization_of_ne : ∀ {z : ℂ}, z ≠ 0 → RiemannSphere.infinityParametrization z = ↑z⁻¹
RiemannSphere.infinityParametrization_zero : RiemannSphere.infinityParametrization 0 = OnePoint.infty
RiemannSphere.reciprocalBiholomorph : RiemannSphere.Biholomorph
RiemannSphere.reciprocalBiholomorph_apply : ∀ (p : RiemannSphere), RiemannSphere.reciprocalBiholomorph p = p.reciprocal
RiemannSphere.reciprocal : RiemannSphere → RiemannSphere
RiemannSphere.reciprocal_coe : ∀ (z : ℂ), RiemannSphere.reciprocal ↑z = RiemannSphere.infinityParametrization z
RiemannSphere.reciprocal_infinityParametrization : ∀ (z : ℂ), (RiemannSphere.infinityParametrization z).reciprocal = ↑z
RiemannSphere.reciprocal_involutive : Function.Involutive RiemannSphere.reciprocal
RiemannSphere.reciprocal_holomorphic : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ⊤
  RiemannSphere.reciprocal
```

</details>

## C3-N07 — complete multiplicities and primitive cusp pole checkpoint

The archive in `N07-PREFIX.md` is checked through
`triangleCoordinate_primitive_pole` (208 declarations). Nonzero derivatives
transfer through the holomorphic group action and conjugated reflections, so
the multiplicity is one outside the two marked orbits. At the cusp, reciprocal
three-point normalization has a simple zero. Composing it with the conformal
half-strip extension and the unit phase converting to the prescribed primitive
exponential gives an analytic simple zero. Its analytic unit factorization
holds in the high chamber. The identity theorem on the connected high
half-plane extends the product identity to all sufficiently high cusp points.

Source and axiom probe: exit 0; 208 axiom sets; zero outside
`[propext, Classical.choice, Quot.sound]`. Source SHA-256:
`7cee7bd9786f396dbaa3b73c2d07dc603b04b06866263c21eae4cd2b4b3a3806`. Only `triangleSphereCoordinate_unique` remains before
N07's focused build, importing signature comparison, registration and commit.
No return or registered hypothesis. Prior checkpoint: `a9e3e0c6`.

## C3-N07 — marked triangle quotient

Commit: `dee35a33`. Model: GPT-6 Codex; effort: xhigh.

All 27 frozen outputs are implemented in the recorded legacy namespace and
visibility context. The closed-chamber Riemann map extends through the primitive
finite power charts and logarithmic cusp chart. Its normalized double gives
the plane orbit homeomorphism, and one-point compactification gives the sphere
coordinate. The transported sphere atlas makes this coordinate biholomorphic.
Analytic power-chart orders give the two marked multiplicities; the group and
reflection identities prove that every other orbit is unramified. Reciprocal
normalization gives a simple zero in the primitive cusp exponential, and the
identity theorem extends its unit expansion across the whole high cusp.
Three-point uniqueness follows by applying Liouville's theorem to the divided
difference of an entire finite coordinate and its reciprocal conjugate.

Outputs:
- `ComplexGeometry.complexCharts`.
- `ComplexGeometry.CenteredCurveChart`.
- `ComplexGeometry.curveLocalFunction`.
- `ComplexGeometry.curveMeromorphicOrder`.
- `ComplexGeometry.CurveMeromorphic`.
- `ComplexGeometry.curveMultiplicity`.
- `ComplexGeometry.centeredCurveChart_exists`.
- `ComplexGeometry.curveMeromorphicOrder_chart`.
- `ComplexGeometry.triangleCompactAtlas`.
- `ComplexGeometry.triangleSphereCoordinate`.
- `ComplexGeometry.triangleCoordinate`.
- `ComplexGeometry.triangleCuspExponential`.
- `ComplexGeometry.triangleSphereCoordinate_biholomorphic`.
- `ComplexGeometry.triangleSphereCoordinate_unique`.
- `ComplexGeometry.triangleCoordinate_holomorphic`.
- `ComplexGeometry.triangleCoordinate_orbits`.
- `ComplexGeometry.triangleCoordinate_orders`.
- `ComplexGeometry.triangleCoordinate_primitive_pole`.
- `ComplexGeometry.CenteredCurveChart.mk`.
- `ComplexGeometry.CenteredCurveChart.chart`.
- `ComplexGeometry.CenteredCurveChart.mem_source`.
- `ComplexGeometry.CenteredCurveChart.center`.
- `ComplexGeometry.CenteredCurveChart.radius`.
- `ComplexGeometry.CenteredCurveChart.positive`.
- `ComplexGeometry.CenteredCurveChart.target`.
- `ComplexGeometry.CenteredCurveChart.holomorphic`.
- `ComplexGeometry.CenteredCurveChart.inverse_holomorphic`.

Focused check:
`taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-3/lake.sh build Lib.Analysis.Complex.RiemannMapping.TriangleQuotient`
→ `Build completed successfully (8730 jobs).`

Importing signature probe: exit 0; `N07 type comparison: 27 match; 0 mismatches`.
The definition binders and fixed representation bodies were also compared with
the record text. In particular, the atlas, sphere coordinate, finite coordinate,
and cusp exponential retain the recorded group, action, and reflected-triangle
parameters. No new registered hypothesis or mathematical/API return.

Axiom probes: all 27 frozen outputs and all 213 declarations (including the
supporting lemmas) have axiom sets contained in
`[propext, Classical.choice, Quot.sound]`; zero disallowed axioms. The module is
registered in `Lib.lean`, and its 27 frozen outputs are appended to
`Lib/AxiomAudit.lean`. The earlier `N07-PREFIX.md` is a historical archive;
`TriangleQuotient.lean` is now the complete implementation.

Registration check: `lake.sh build Lib.AxiomAudit` → `Build completed successfully (9590 jobs).`

## C3-N08 — lift-germ topology checkpoint

`N08-PREFIX.md` preserves 48 checked declarations. The recorded `BranchDisc`,
`CurveBranchedCover`, `LiftGerm`, `CompletedPullback`, projection, evaluation,
and generated topology are implemented. Evaluation is the value of the
neighbourhood germ. A fixed local holomorphic lift defines an open basic set,
and projection identifies that set homeomorphically with its open base domain.
Projection is continuous, open, and a local homeomorphism; evaluation is
continuous and lies over the base map.

Source and axiom probe: exit 0; 48 axiom sets, zero outside
`[propext, Classical.choice, Quot.sound]`. The 33 implemented frozen outputs
match the unchanged N08 records in
`/home/goblin/seats/refreeze-complex-C3-C6/scratch/C3_Refreeze_Consumer.log`
after removal of the probe namespace: `N08Partial type comparison: 33 match;
0 mismatches`. The amendment-only consumer does not contain N08; that absence
is not a signature mismatch. Source SHA-256: `6ba0baa04f7724d7aa3bbb18801e3ad71219ffb6942e7946d396be5881b66e55`.

The four later frozen theorem outputs remain, together with their analytic
local splitting construction and atlas. No new return or registered
hypothesis. This prefix is not registered as a completed module.

## C3-N08 — analytic roots and regular fibres, 2026-10-24

Checkpoint: 65 checked declarations, including 35 of the 37 frozen outputs.
`completedPullback_regular_fibre` and `completedPullback_distinct_branches`
are proved with the exact frozen binders, including all instances and
`hf hD hDd divides`. Source and axiom probe: exit 0; all 65 axiom sets are
within `[propext, Classical.choice, Quot.sound]`.
`N08Partial type comparison: 35 match; 0 mismatches`.

The common logarithm yields all required local roots on one disc. Equal
analytic powers differ by a constant root of unity. A locally injective
holomorphic curve map has holomorphic inverse, giving regular-fibre germ
existence and uniqueness. These implement the local steps of P011–P011a.
Source SHA-256: `bf478a0e7042970dfdefcb7313089f7ad956da8b1bbfb9a9e60639023434befd`; complete checked prefix in `N08-PREFIX.md`.

The unbranched covering/atlas and global based lift remain. No new return or
registered hypothesis; N08 is not registered as a completed module.

## C3-N08 — completed pullback covering, 2026-10-24

Commit: `42f1abff`.
Model: GPT-6 (Codex), effort xhigh.

`Lib/Geometry/Complex/Surface/BranchedCover.lean` implements the exact germ
completion. Its projection is a surjective covering and the completion is
Hausdorff. Its complex atlas makes projection and evaluation holomorphic.
Evaluation identifies each regular germ fibre with the original fibre, while
keeping distinct ramified branches separate. Covering-space lifting gives the
unique holomorphic lift with a prescribed regular initial value.

P011–P011a are implemented by a common analytic logarithm of the unit factor,
power roots for all sheet exponents on one disc, their classification by roots
of unity, and the generated topology of represented lift germs. The proof does
not assume finite degree. The atlas uses the previously certified current-HEAD
`ComplexManifold.coverAtlas` and `ComplexManifold.coverAtlas_isManifold` types
in the Actual supplier signatures section; their supplier files are unchanged.

Focused check: `lake.sh build Lib.Geometry.Complex.Surface.BranchedCover` →
`Build completed successfully (8731 jobs).`
Importing signature probe: `N08 type comparison: 37 match; 0 mismatches`.
Axiom probe: all 95 declarations checked; 95 axiom sets, zero outside
`[propext, Classical.choice, Quot.sound]`.
The frozen definition binders and later included hypotheses were checked
against the consumer. No new registered hypothesis, return, or supplier edit.
Module registration and 37 audit probes were appended to `Lib.lean` and
`Lib/AxiomAudit.lean` respectively. `N08-PREFIX.md` is historical.

Exact public outputs:

```text
ComplexGeometry.BranchDisc
ComplexGeometry.CurveBranchedCover
ComplexGeometry.LiftGerm
ComplexGeometry.CompletedPullback
ComplexGeometry.completedPullbackProjection
ComplexGeometry.completedPullbackEvaluation
ComplexGeometry.completedPullbackTopology
ComplexGeometry.completedPullbackEvaluation_germ
ComplexGeometry.BranchDisc.mk
ComplexGeometry.BranchDisc.target
ComplexGeometry.BranchDisc.Index
ComplexGeometry.BranchDisc.sheet
ComplexGeometry.BranchDisc.exponent
ComplexGeometry.BranchDisc.positive
ComplexGeometry.BranchDisc.radius
ComplexGeometry.BranchDisc.radius_positive
ComplexGeometry.BranchDisc.radius_power
ComplexGeometry.BranchDisc.sheet_target
ComplexGeometry.BranchDisc.disjoint
ComplexGeometry.BranchDisc.covered
ComplexGeometry.BranchDisc.mapsTo
ComplexGeometry.BranchDisc.holomorphic
ComplexGeometry.BranchDisc.inverse_holomorphic
ComplexGeometry.BranchDisc.power
ComplexGeometry.CurveBranchedCover.mk
ComplexGeometry.CurveBranchedCover.map
ComplexGeometry.CurveBranchedCover.holomorphic
ComplexGeometry.CurveBranchedCover.surjective
ComplexGeometry.CurveBranchedCover.branchValues
ComplexGeometry.CurveBranchedCover.closed
ComplexGeometry.CurveBranchedCover.discrete
ComplexGeometry.CurveBranchedCover.covering
ComplexGeometry.CurveBranchedCover.branchDisc
ComplexGeometry.completedPullback_regular_fibre
ComplexGeometry.completedPullback_distinct_branches
ComplexGeometry.completedPullback_unbranched
ComplexGeometry.branchedCover_unique_based_lift
```

Next boundary: C3-N09, meromorphic roots. Eighteen of 49 nodes are complete;
31 remain. No new return is established against the amended ledger.

## Actual supplier signatures — N09, current HEAD 42f1abff

These N08 helper declarations are landed inputs under coordinator ruling (f).
Current-HEAD probe: exit 0, before their use in N09.

```text
@ComplexGeometry.liftGerm_preferred_transition : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (x : X) (d : ComplexGeometry.CenteredCurveChart a x),
  have t := d.chart.symm.trans (chartAt ℂ x);
  AnalyticAt ℂ (↑t) 0 ∧ deriv (↑t) 0 ≠ 0 ∧ ↑t 0 = ↑(chartAt ℂ x) x
@ComplexGeometry.liftGerm_chart_symm_zero : ∀ {X : Type u_1} [inst : TopologicalSpace X] (a : ComplexGeometry.Atlas ℂ X)
  (x : X) (d : ComplexGeometry.CenteredCurveChart a x), ↑d.chart.symm 0 = x
@ComplexGeometry.liftGerm_contDiffAt_analytic : ∀ {F : ℂ → ℂ} {z : ℂ}, ContDiffAt ℂ 1 F z → AnalyticAt ℂ F z
```

## C3-N09 — meromorphic normal-form checkpoint, 2026-10-24

`N09-PREFIX.md` (checkpoint `2cbc76fa`) archives six checked declarations,
including `curveMeromorphic_coordinate_independent`,
`curveMeromorphic_finite_order`, and `curveMeromorphic_holomorphic_iff`.
Source and axiom probe: exit 0.
`N09Partial type comparison: 3 match; 0 mismatches`.
All six axiom sets are within `[propext, Classical.choice, Quot.sound]`.
The global meromorphic root and its based uniqueness are not yet implemented.
No mismatch, mathematical return, or new registered hypothesis is established.
The incomplete source is in the seat scratch directory and preserved verbatim
in the branch's prefix report; it is not registered as a completed module.

## Comprehensive checkpoint checks — 2026-10-24, N07 and N08 registered

Model: GPT-6 (Codex), effort xhigh. All Lake calls used the guarded seat wrapper,
`taskset -c 16-19`, and the required safe-directory environment. No package
modification or wrapper exit 99 occurred.

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9931 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9647 jobs).`
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` → `Build completed successfully (9891 jobs).`
- Printed axioms: standard 837 sets, chain 1 set, audits 8410 sets; zero outside `[propext, Classical.choice, Quot.sound]`.
- `python3 scripts/lib_stock_census.py --check` → stock declarations under Hopf: 38; `ratchet PASS: 38 <= baseline 1648`.
- Lib / Shared / Center import isolation: zero violations.
- `git diff --check`: passed.

Existing charged-target closure checks:

```text
lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.GraphAlgebra Center.Native.Complex.native_hermitian_signature Shared.Proof.LCP
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Shared.Proof.LCP
lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.GraphAlgebra Center.Native.Complex.native_hermitian_signature Hopf
closure of Center.Native.Complex.native_hermitian_signature: 32816 constants, 0 from modules with prefix Hopf
```

New N08 theorem closure checks:

```text
lake.sh env lean --run scripts/closure_count.lean Lib.Geometry.Complex.Surface.BranchedCover ComplexGeometry.branchedCover_unique_based_lift Shared.Proof.LCP
closure of ComplexGeometry.branchedCover_unique_based_lift: 50536 constants, 0 from modules with prefix Shared.Proof.LCP
lake.sh env lean --run scripts/closure_count.lean Lib.Geometry.Complex.Surface.BranchedCover ComplexGeometry.branchedCover_unique_based_lift Hopf
closure of ComplexGeometry.branchedCover_unique_based_lift: 50536 constants, 0 from modules with prefix Hopf
```

The final `Center.Native.Complex.PeriodPlane` module is not implemented yet.
Its eventual main charged output still needs the requested closure checks at
packet completion. The packet remains incomplete: 18 of 49 nodes complete,
31 remaining, next C3-N09 with three of five outputs checked. No new returns.
This seat completed N03 `42e91a02`, N06 `ebf09986`, N49 `8655965f`,
N07 `dee35a33`, and N08 `42f1abff`, preserving the 13 previously landed nodes.

## Resumed 2026-10-24 (fourth seat)

Model: GPT-6 (Codex), effort xhigh. Branch `seat/stage6-complex-C3-4`.
Before editing, verified HEAD
`2ee6f4e1fc3488bce34e9d9cfd34c29d30e6c11c` and amended ledger SHA-256
`72b99b0e3feeef89aeeb582ff215ba65c8159d152c2ef7d263812aefb569cdcf`;
both match the third-resumption handoff. The 18 completed boundaries are
preserved. Scratch is `/home/goblin/seats/stage6-complex-C3-4/scratch/`
under the overriding standing seat protocol. N09 resumes from the checked
prefix archived in `N09-PREFIX.md`. No supplier file or frozen ledger is edited.

## Actual supplier signatures — N09 continuation, current HEAD 2ee6f4e1

The following landed N08 helpers are used under ruling (f). Current-HEAD
`#check` probe: exit 0. Their full written types are the existing declarations
in `BranchedCover.lean`; the following is the current compiler certificate.

```text
@ComplexGeometry.liftGerm_equal_powers : ∀ {r : ℕ},
  0 < r → ∀ {ζ A B : ℂ}, IsPrimitiveRoot ζ r → A ^ r = B ^ r → ∃ j, A = ζ ^ ↑j * B
@ComplexGeometry.liftGerm_analytic_unit_log : ∀ {u : ℂ → ℂ},
  AnalyticAt ℂ u 0 →
    u 0 ≠ 0 → ∃ ε > 0, ∃ L, AnalyticOnNhd ℂ L (Metric.ball 0 ε) ∧ ∀ w ∈ Metric.ball 0 ε, Complex.exp (L w) = u w
@ComplexGeometry.liftGerm_log_root : ∀ {U : Set ℂ} {u L : ℂ → ℂ},
  AnalyticOnNhd ℂ L U →
    (∀ w ∈ U, Complex.exp (L w) = u w) →
      ∀ (r : ℕ), 0 < r → AnalyticOnNhd ℂ (fun w => Complex.exp (L w / ↑r)) U ∧ ∀ w ∈ U, Complex.exp (L w / ↑r) ^ r = u w
@ComplexGeometry.liftGerm_root_germ_injective : ∀ {r : ℕ} {ζ : ℂ},
  IsPrimitiveRoot ζ r →
    ∀ {R : ℂ → ℂ} {z : ℂ},
      (¬R =ᶠ[nhds z] fun x => 0) → ∀ (i j : Fin r), ((fun w => ζ ^ ↑i * R w) =ᶠ[nhds z] fun w => ζ ^ ↑j * R w) → i = j
@ComplexGeometry.liftGerm_equal_isOpen : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [TopologicalSpace Y] (φ ψ : X → Y), IsOpen {x | ↑φ = ↑ψ}
```

## C3-N09 — meromorphic roots, 2026-10-24

Commit: `f039ddea`.
Model: GPT-6 (Codex), effort xhigh.

Restored the six checked prefix declarations and completed global meromorphic
roots and based uniqueness. The local expression uses signed powers and an
analytic logarithm of the unit factor. Distinct root-of-unity multiples give
separate germs, whose projection is a covering. Simple connectedness gives a
section; evaluation is meromorphic, and the power identity gives the order
formula. The identity principle proves based uniqueness and constant
root-of-unity freedom. These are the steps of P011b, including poles.

Focused check: `lake.sh build Lib.Geometry.Complex.Surface.MeromorphicRoot` →
`Build completed successfully (8733 jobs).`
Importing signature probe: `N09 type comparison: 5 match; 0 mismatches`.
Axiom probe: all five public outputs within
`[propext, Classical.choice, Quot.sound]`; no additional axiom.
Registration and audit probes appended to `Lib.lean` and `Lib/AxiomAudit.lean`.
No new registered hypothesis, return, or supplier edit.

Exact public outputs:

```text
ComplexGeometry.curveMeromorphic_coordinate_independent
ComplexGeometry.curveMeromorphic_finite_order
ComplexGeometry.curveMeromorphic_root
ComplexGeometry.curveMeromorphic_root_based_unique
ComplexGeometry.curveMeromorphic_holomorphic_iff
```

Next: C3-N11. N10 is already complete. Nineteen of 49 nodes are complete;
30 remain. N09-PREFIX.md is retained as a historical checkpoint.

## C3-N11 — Stage-5 dependency return, 2026-10-24

Return receipt commit: `1fade022`.

Exact affected outputs: `ComplexGeometry.openCurve_additive_cousin` and
`ComplexGeometry.openCurve_mittagLeffler` in boundary C3-N11.

P015 treats the general open-surface theorem as background with standard
analytic suppliers. It explicitly says the packet “does not require a new
proof of the general Runge theorem or general Stein theory”. Its argument
uses Wehler Proposition 14.9 (Runge exhaustion), Corollary 14.12 (local
∂̄ solution), and Theorem 14.14 (Runge approximation). The frozen N11 record
provides no Lean declarations or supplier records for these steps, and the
landed `Lib/Analysis/Complex/Cousin.lean` provides only the planar
`HolomorphicCousin.exists_normalized_holomorphic_cocycle_solution` and
`exists_negativeOne_holomorphic_cocycle_solution`, requiring an open cover
of the entire complex plane and a distinguished member containing the
complement of a ball.

Concrete type obstruction: N11 quantifies over an arbitrary noncompact
connected complex curve `X : Type uX`, with an arbitrary open cover and no
global plane coordinate or distinguished infinity chart. The planar supplier
instead fixes the base to `ℂ` and requires `hRU`; those arguments cannot be
constructed from the frozen context. A punctured compact curve of positive
genus is one example of the allowed bases for which a global planar
coordinate is unavailable. This is a missing typed dependency, not a claim
that either open-curve theorem is mathematically false.

Read-only searches for Runge / Mittag-Leffler / open-curve / Stein suppliers
in the relevant Lib and Mathlib analytic/manifold modules found no such
implementation. The exact planar signatures and their proofs are at current
HEAD `Lib/Analysis/Complex/Cousin.lean:987` and `:1045`. No change to that
file, frozen record, or hypotheses was made. Stage 5 must supply the missing
general analytic interfaces or return their construction to the owning
mathematical stages. The boundary is stopped as required; no partial N11
module is registered. N14 and the other independent boundaries can proceed.

## Actual supplier signatures — C3-N14, current HEAD 1fade022

The frozen C2 inputs `baseAtlas` and `monodromy` were checked before the
boundary. The certificate below extends that check to all 131 landed native
constants used by the completed public outputs and their local helpers. It
imports only the three recorded N14 imports, so every declaration is available
at the pre-boundary HEAD. Probe exit 0; no material supplier mismatch.
This records the verbatim compiler types required by ruling (f). No imports
were added beyond the frozen record; no landed supplier was edited.

```text
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
Center.Native.Complex.monodromy : Center.Native.Γ → Center.Native.E 4 →L[ℝ] Center.Native.E 4
Center.Native.E : ℕ → Type
Center.Native.HoroballPreciselyInvariant : ℝ → Prop
@Center.Native.LatticeData.AffineLift : {n : ℕ} →
  Center.Native.LatticeData n → Subgroup (Center.Native.Total n ≃ₜ Center.Native.Total n)
@Center.Native.LatticeData.DeckGroup : {n : ℕ} →
  Center.Native.LatticeData n → Subgroup (Center.Native.Total n ≃ₜ Center.Native.Total n)
@Center.Native.LatticeData.IsAffineLift : {n : ℕ} →
  Center.Native.LatticeData n →
    Center.Native.Total n ≃ₜ Center.Native.Total n → Center.Native.Γ → Center.Native.E n → Prop
@Center.Native.LatticeData.OpenCenterHypotheses : {n : ℕ} → Center.Native.LatticeData n → Prop
@Center.Native.LatticeData.OpenCenterHypotheses.isCancelSMul : ∀ {n : ℕ} {D : Center.Native.LatticeData n},
  D.OpenCenterHypotheses → IsCancelSMul (↥D.DeckGroup) (Center.Native.Total n)
@Center.Native.LatticeData.OpenCenterHypotheses.properlyDiscontinuous : ∀ {n : ℕ} {D : Center.Native.LatticeData n},
  D.OpenCenterHypotheses → ProperlyDiscontinuousSMul (↥D.DeckGroup) (Center.Native.Total n)
@Center.Native.LatticeData.base_eq_of_isAffineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n),
  Function.Injective ⇑Center.Native.baseAction →
    ∀ {e : Center.Native.Total n ≃ₜ Center.Native.Total n} {g g' : Center.Native.Γ} {c c' : Center.Native.E n},
      D.IsAffineLift e g c → D.IsAffineLift e g' c' → g = g'
@Center.Native.LatticeData.deckGroup_le_affineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n),
  D.DeckGroup ≤ D.AffineLift
@Center.Native.LatticeData.eq_of_isAffineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n)
  {e e' : Center.Native.Total n ≃ₜ Center.Native.Total n} {g : Center.Native.Γ} {c : Center.Native.E n},
  D.IsAffineLift e g c → D.IsAffineLift e' g c → e = e'
@Center.Native.LatticeData.exists_int_of_isAffineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n)
  {e e' : Center.Native.Total n ≃ₜ Center.Native.Total n} {g : Center.Native.Γ} {c c' : Center.Native.E n},
  D.IsAffineLift e g c → D.IsAffineLift e' g c' → ∃ m, c = c' + fun i => ↑(m i)
@Center.Native.LatticeData.instMulActionSubtypeHomeomorphTotalMemSubgroupDeckGroup : {n : ℕ} →
  (D : Center.Native.LatticeData n) → MulAction (↥D.DeckGroup) (Center.Native.Total n)
@Center.Native.LatticeData.isAffineLift_mul : ∀ {n : ℕ} (D : Center.Native.LatticeData n)
  {e₁ e₂ : Center.Native.Total n ≃ₜ Center.Native.Total n} {g₁ g₂ : Center.Native.Γ} {c₁ c₂ : Center.Native.E n},
  D.IsAffineLift e₁ g₁ c₁ →
    D.IsAffineLift e₂ g₂ c₂ → D.IsAffineLift (e₁ * e₂) (g₁ * g₂) ((D.linRepReal g₁).mulVec c₂ + c₁)
@Center.Native.LatticeData.isAffineLift_one : ∀ {n : ℕ} (D : Center.Native.LatticeData n), D.IsAffineLift 1 1 0
@Center.Native.LatticeData.liftHomeo₁ : {n : ℕ} →
  Center.Native.LatticeData n → Center.Native.Total n ≃ₜ Center.Native.Total n
@Center.Native.LatticeData.liftHomeo₁_isAffineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n),
  D.IsAffineLift D.liftHomeo₁ Center.Native.a₁ D.shift₁
@Center.Native.LatticeData.liftHomeo₁_mem : ∀ {n : ℕ} (D : Center.Native.LatticeData n), D.liftHomeo₁ ∈ D.DeckGroup
@Center.Native.LatticeData.liftHomeo₂ : {n : ℕ} →
  Center.Native.LatticeData n → Center.Native.Total n ≃ₜ Center.Native.Total n
@Center.Native.LatticeData.liftHomeo₂_isAffineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n),
  D.IsAffineLift D.liftHomeo₂ Center.Native.a₂ D.shift₂
@Center.Native.LatticeData.liftHomeo₂_mem : ∀ {n : ℕ} (D : Center.Native.LatticeData n), D.liftHomeo₂ ∈ D.DeckGroup
@Center.Native.LatticeData.linRepReal : {n : ℕ} →
  Center.Native.LatticeData n → Center.Native.Γ → Matrix (Fin n) (Fin n) ℝ
@Center.Native.LatticeData.linRepReal_inv_mul : ∀ {n : ℕ} (D : Center.Native.LatticeData n) (g : Center.Native.Γ),
  D.linRepReal g⁻¹ * D.linRepReal g = 1
@Center.Native.LatticeData.linRepReal_mul : ∀ {n : ℕ} (D : Center.Native.LatticeData n) (g₁ g₂ : Center.Native.Γ),
  D.linRepReal (g₁ * g₂) = D.linRepReal g₁ * D.linRepReal g₂
@Center.Native.LatticeData.linRepReal_mul_inv : ∀ {n : ℕ} (D : Center.Native.LatticeData n) (g : Center.Native.Γ),
  D.linRepReal g * D.linRepReal g⁻¹ = 1
@Center.Native.LatticeData.linRepReal_one : ∀ {n : ℕ} (D : Center.Native.LatticeData n), D.linRepReal 1 = 1
@Center.Native.LatticeData.openCenterHypotheses_of_baseDiscreteness : ∀ {n : ℕ} (D : Center.Native.LatticeData n),
  Center.Native.BaseDiscreteness → D.OpenCenterHypotheses
@Center.Native.LatticeData.shift₁ : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
@Center.Native.LatticeData.shift₂ : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
@Center.Native.LatticeData.torusAction : {n : ℕ} →
  Center.Native.LatticeData n → Center.Native.Γ →* Equiv.Perm (Center.Native.Torus n)
@Center.Native.LatticeData.translationHomeo_isAffineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n) (l : Fin n → ℤ),
  D.IsAffineLift (Center.Native.translationHomeo l) 1 (Center.Native.realVec l)
@Center.Native.LatticeData.translationHomeo_mem : ∀ {n : ℕ} (D : Center.Native.LatticeData n) (l : Fin n → ℤ),
  Center.Native.translationHomeo l ∈ D.DeckGroup
@Center.Native.Multiplicative.zmod_eq_pow : ∀ {n : ℕ} [NeZero n] (m : Multiplicative (ZMod n)),
  m = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd m).val
Center.Native.OpenCenter : Type
Center.Native.Torus : ℕ → Type
Center.Native.Total : ℕ → Type
Center.Native.arc : ℝ → ℝ
Center.Native.arc_le : ∀ (u : ℝ), Center.Native.arc u ≤ 1 / (2 * Center.Native.c₁)
Center.Native.a₀ : Center.Native.Γ
Center.Native.a₁ : Center.Native.Γ
Center.Native.a₁_smul : ∀ (z : UpperHalfPlane), Center.Native.a₁ • z = Center.Native.ell₁ • z
@Center.Native.a₁_smul_self : ∀ {z : UpperHalfPlane},
  (↑z).re = 0 → Complex.normSq (↑z - ↑Center.Native.c₁) = Center.Native.r₁ ^ 2 → Center.Native.a₁ • z = z
Center.Native.a₂ : Center.Native.Γ
Center.Native.a₂_smul : ∀ (z : UpperHalfPlane), Center.Native.a₂ • z = Center.Native.ell₂ • z
@Center.Native.a₂_smul_self : ∀ {z : UpperHalfPlane},
  (↑z).re = 0 → Complex.normSq (↑z - 1) = 2 → Center.Native.a₂ • z = z
Center.Native.baseAction : Center.Native.Γ →* UpperHalfPlane ≃ₜ UpperHalfPlane
Center.Native.baseAction_injective : Function.Injective ⇑Center.Native.baseAction
Center.Native.baseDiscreteness : Center.Native.BaseDiscreteness
Center.Native.closedTile : Set UpperHalfPlane
Center.Native.closedTile._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:55:8: warning: `Center.Native.closedTile._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.closedTile_subset_closure_pingRegion : Center.Native.closedTile ⊆ closure Center.Native.pingRegion
Center.Native.coe_add_c₁_ne : ∀ (z : UpperHalfPlane), ↑z + ↑Center.Native.c₁ ≠ 0
Center.Native.coe_reflect : ∀ (z : UpperHalfPlane), ↑(Center.Native.reflect z) = -(starRingEnd ℂ) ↑z
Center.Native.continuous_reflect : Continuous Center.Native.reflect
Center.Native.continuous_stripAngle : Continuous Center.Native.stripAngle
Center.Native.cuspCoord : UpperHalfPlane ≃ₜ UpperHalfPlane
Center.Native.cuspCoordMat : Matrix.SpecialLinearGroup (Fin 2) ℝ
Center.Native.cuspCoord_ell₀ : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.cuspCoord ((Center.Native.baseAction Center.Native.a₀) z)) = ↑(Center.Native.cuspCoord z) + 1 / 2
Center.Native.c₁ : ℝ
Center.Native.c₁._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:65:8: warning: `Center.Native.c₁._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.c₁_pos : 0 < Center.Native.c₁
Center.Native.ell₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ
Center.Native.ell₁_smul_coe' : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.ell₁ • z) = ↑Center.Native.c₁ * (↑z + 3 * ↑Center.Native.c₁) / (↑Center.Native.c₁ - ↑z)
Center.Native.ell₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ
Center.Native.ell₂_smul_coe : ∀ (z : UpperHalfPlane), ↑(Center.Native.ell₂ • z) = (↑z + 1) / (1 - ↑z)
@Center.Native.ell₂_smul_eq_reflect : ∀ {z : UpperHalfPlane},
  Complex.normSq (↑z - 1) = 2 → Center.Native.ell₂ • z = Center.Native.reflect z
@Center.Native.eventually_cover_vertex_four : ∀ {z : UpperHalfPlane},
  Complex.normSq (↑z - 1) = 2 →
    Complex.normSq (↑z + 1) = 2 →
      ∀ᶠ (y : UpperHalfPlane) in nhds z,
        y ∈ Center.Native.closedTile ∨
          Center.Native.a₂ • y ∈ Center.Native.closedTile ∨
            Center.Native.a₂ ^ 2 • y ∈ Center.Native.closedTile ∨ Center.Native.a₂ ^ 3 • y ∈ Center.Native.closedTile
@Center.Native.eventually_cover_vertex_three : ∀ {z : UpperHalfPlane},
  Complex.normSq (↑z - ↑Center.Native.c₁) = Center.Native.r₁ ^ 2 →
    Complex.normSq (↑z + ↑Center.Native.c₁) = Center.Native.r₁ ^ 2 →
      ∀ᶠ (y : UpperHalfPlane) in nhds z,
        y ∈ Center.Native.closedTile ∨
          Center.Native.a₁ • y ∈ Center.Native.closedTile ∨ Center.Native.a₁ ^ 2 • y ∈ Center.Native.closedTile
Center.Native.exists_baseAction_mem_closedTile : ∀ (z : UpperHalfPlane),
  ∃ g, (Center.Native.baseAction g) z ∈ Center.Native.closedTile
Center.Native.exists_sl_baseAction : ∀ (g : Center.Native.Γ),
  ∃ m, Center.Native.baseAction g = Center.Native.slToHomeo m
@Center.Native.exists_smul_eq_reflect : ∀ {z : UpperHalfPlane},
  z ∈ Center.Native.closedTile → z ∉ Center.Native.pingRegion → ∃ g, g • z = Center.Native.reflect z
Center.Native.exists_stripAngle_eq : ∀ (ξ : ℂ),
  0 ≤ ξ.re → ξ.re ≤ Real.pi → 0 ≤ ξ.im → ∃ z ∈ Center.Native.halfTile, Center.Native.stripAngle z = ξ
Center.Native.halfTile : Set UpperHalfPlane
Center.Native.horoball : ℝ → Set UpperHalfPlane
@Center.Native.horoballPreciselyInvariant : ∀ {R : ℝ}, 1 / 2 ≤ R → Center.Native.HoroballPreciselyInvariant R
Center.Native.instMulActionΓUpperHalfPlane : MulAction Center.Native.Γ UpperHalfPlane
Center.Native.instProperlyDiscontinuousSMulΓ : ProperlyDiscontinuousSMul Center.Native.Γ UpperHalfPlane
@Center.Native.inv_mem_of_smul_mem_closedTile : ∀ {z : UpperHalfPlane} {P : Center.Native.Γ → Prop},
  (∀ᶠ (y : UpperHalfPlane) in nhds z, ∃ s, P s ∧ s⁻¹ • y ∈ Center.Native.closedTile) →
    ∀ {g : Center.Native.Γ}, g • z ∈ Center.Native.closedTile → P g⁻¹
Center.Native.isClosed_closedTile : IsClosed Center.Native.closedTile
Center.Native.isOpen_pingRegion : IsOpen Center.Native.pingRegion
Center.Native.mem_halfTile_iff : ∀ (z : UpperHalfPlane),
  z ∈ Center.Native.halfTile ↔
    2 ≤ Complex.normSq (↑z - 1) ∧ Complex.normSq (↑z + ↑Center.Native.c₁) ≤ Center.Native.r₁ ^ 2 ∧ 0 ≤ (↑z).re
Center.Native.mem_halfTile_iff_stripAngle : ∀ (z : UpperHalfPlane),
  z ∈ Center.Native.halfTile ↔
    0 ≤ (Center.Native.stripAngle z).re ∧
      (Center.Native.stripAngle z).re ≤ Real.pi ∧ 0 ≤ (Center.Native.stripAngle z).im
Center.Native.normSq_add_c₁_sub_normSq_sub_c₁ : ∀ (z : UpperHalfPlane),
  Complex.normSq (↑z + ↑Center.Native.c₁) - Complex.normSq (↑z - ↑Center.Native.c₁) = 4 * Center.Native.c₁ * (↑z).re
Center.Native.normSq_add_one_sub_normSq_sub_one : ∀ (z : UpperHalfPlane),
  Complex.normSq (↑z + 1) - Complex.normSq (↑z - 1) = 4 * (↑z).re
Center.Native.one_sub_coe_ne : ∀ (z : UpperHalfPlane), 1 - ↑z ≠ 0
Center.Native.openCenterMk : Center.Native.Total 4 → Center.Native.OpenCenter
Center.Native.paperData : Center.Native.LatticeData 4
Center.Native.pingRegion : Set UpperHalfPlane
Center.Native.pingRegion._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:94:8: warning: `Center.Native.pingRegion._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.pingRegion_subset_closedTile : Center.Native.pingRegion ⊆ Center.Native.closedTile
Center.Native.re_reflect : ∀ (z : UpperHalfPlane), (↑(Center.Native.reflect z)).re = -(↑z).re
@Center.Native.realVec : {n : ℕ} → (Fin n → ℤ) → Center.Native.E n
@Center.Native.realVec_add : ∀ {n : ℕ} (l m : Fin n → ℤ),
  Center.Native.realVec (l + m) = Center.Native.realVec l + Center.Native.realVec m
Center.Native.reflect : UpperHalfPlane → UpperHalfPlane
Center.Native.reflect_eq_self_iff : ∀ (z : UpperHalfPlane), Center.Native.reflect z = z ↔ (↑z).re = 0
Center.Native.reflect_mem_closedTile_iff : ∀ (z : UpperHalfPlane),
  Center.Native.reflect z ∈ Center.Native.closedTile ↔ z ∈ Center.Native.closedTile
Center.Native.reflect_mem_pingRegion_iff : ∀ (z : UpperHalfPlane),
  Center.Native.reflect z ∈ Center.Native.pingRegion ↔ z ∈ Center.Native.pingRegion
Center.Native.reflect_reflect : ∀ (z : UpperHalfPlane), Center.Native.reflect (Center.Native.reflect z) = z
Center.Native.r₁ : ℝ
Center.Native.r₁_eq : Center.Native.r₁ = 2 * Center.Native.c₁
Center.Native.slToHomeo : Matrix.SpecialLinearGroup (Fin 2) ℝ →* UpperHalfPlane ≃ₜ UpperHalfPlane
Center.Native.slToHomeo_apply : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : UpperHalfPlane),
  (Center.Native.slToHomeo g) z = g • z
@Center.Native.smul_eq_reflect_of_mem_closedTile : ∀ {z : UpperHalfPlane},
  z ∈ Center.Native.closedTile →
    ∀ {g : Center.Native.Γ},
      g • z ∈ Center.Native.closedTile → g = 1 ∨ z ∉ Center.Native.pingRegion ∧ g • z = Center.Native.reflect z
@Center.Native.strict_large_of_tight_small_one : ∀ {z : UpperHalfPlane},
  Complex.normSq (↑z - 1) = 2 →
    Complex.normSq (↑z - ↑Center.Native.c₁) < Center.Native.r₁ ^ 2 ∧
      Complex.normSq (↑z + ↑Center.Native.c₁) < Center.Native.r₁ ^ 2
@Center.Native.strict_small_of_tight_large_pos : ∀ {z : UpperHalfPlane},
  Complex.normSq (↑z - ↑Center.Native.c₁) = Center.Native.r₁ ^ 2 →
    2 < Complex.normSq (↑z - 1) ∧ 2 < Complex.normSq (↑z + 1)
Center.Native.stripAngle : UpperHalfPlane → ℂ
Center.Native.stripAngle_im : ∀ (z : UpperHalfPlane),
  (Center.Native.stripAngle z).im =
    Center.Native.stripScale * ((↑(Center.Native.cuspCoord z)).im - Center.Native.arc (↑(Center.Native.cuspCoord z)).re)
Center.Native.stripAngle_im_eq_zero_iff : ∀ (z : UpperHalfPlane), (Center.Native.stripAngle z).im = 0 ↔ (↑z).re = 0
Center.Native.stripAngle_re : ∀ (z : UpperHalfPlane),
  (Center.Native.stripAngle z).re =
    Center.Native.stripScale * ((↑(Center.Native.cuspCoord z)).re - Center.Native.stripLeft)
Center.Native.stripAngle_re_eq_pi_iff : ∀ (z : UpperHalfPlane),
  (Center.Native.stripAngle z).re = Real.pi ↔ Complex.normSq (↑z - 1) = 2
Center.Native.stripAngle_re_eq_zero_iff : ∀ (z : UpperHalfPlane),
  (Center.Native.stripAngle z).re = 0 ↔ Complex.normSq (↑z + ↑Center.Native.c₁) = Center.Native.r₁ ^ 2
Center.Native.stripLeft : ℝ
Center.Native.stripLeft._proof_1 : (3 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:118:8: warning: `Center.Native.stripLeft._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.stripRight : ℝ
Center.Native.stripRight._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:120:8: warning: `Center.Native.stripRight._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.stripScale : ℝ
Center.Native.stripScale_mul_width : Center.Native.stripScale * (Center.Native.stripRight - Center.Native.stripLeft) =
  Real.pi
Center.Native.stripScale_pos : 0 < Center.Native.stripScale
@Center.Native.toTorus : {n : ℕ} → (Fin n → ℝ) → Center.Native.Torus n
Center.Native.traceParameter._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:125:8: warning: `Center.Native.traceParameter._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.traceParameter._proof_2 : (2 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N14ActualSuppliers.lean:126:8: warning: `Center.Native.traceParameter._proof_2` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
@Center.Native.translationHomeo : {n : ℕ} → (Fin n → ℤ) → Center.Native.Total n ≃ₜ Center.Native.Total n
@Center.Native.translationHomeo_apply : ∀ {n : ℕ} (l : Fin n → ℤ) (p : Center.Native.Total n),
  (Center.Native.translationHomeo l) p = (p.1, p.2 + Center.Native.realVec l)
Center.Native.twoI : UpperHalfPlane
Center.Native.twoI_mem_pingRegion : Center.Native.twoI ∈ Center.Native.pingRegion
Center.Native.t₁ : ℝ
Center.Native.t₁_pos : 0 < Center.Native.t₁
Center.Native.Γ : Type
Center.Native.Γ_smul_def : ∀ (g : Center.Native.Γ) (z : UpperHalfPlane), g • z = (Center.Native.baseAction g) z
```

## C3-N14 — native affine extension and reflected triangle, 2026-10-24

Commit: `bebaa6a7`.
Model: GPT-6 (Codex), effort xhigh.

Implemented the full integral lattice, deck projection, exact affine extension,
free proper action, and literal affine-quotient homeomorphism. Constructed the
reflected native triangle with its three real anti-Möbius reflections, finite
vertices and cyclic stabilizers, orbit identifications, and positive primitive
cusp coordinate. The half-tile embeds into a bounded Euclidean triangle with
one point missing; one-point compactification and a convex-body homeomorphism
give the required closed disk, with the exact interior correspondence.
The normalized high cusp strip has width one half and is precisely invariant.

Focused check: `lake.sh build Center.Native.Complex.Geometry` →
`Build completed successfully (9060 jobs).`
Importing signature probe: `N14 type comparison: 20 match; 0 mismatches`.
Definitions' binders and the three imports were also compared with the frozen
record text. Axiom probe: all 20 public outputs, and all 120 declarations in
the module, are within `[propext, Classical.choice, Quot.sound]`.
Registration and audit probes appended to `Center.lean` and
`Center/Proof/AxiomAudit.lean`. No new hypothesis or return.

Exact public outputs:

```text
Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeFullLattice_mem
Center.Native.Complex.nativeFullLattice_discrete
Center.Native.Complex.nativeFullLattice_full
Center.Native.Complex.nativeDeckProjection
Center.Native.Complex.nativeDeckBaseAction
Center.Native.Complex.nativeDeckAffine
Center.Native.Complex.nativeExactExtension
Center.Native.Complex.nativeExactExtension_project
Center.Native.Complex.nativeDeckAffine_coordinates
Center.Native.Complex.nativeDeck_exact_kernel
Center.Native.Complex.nativeDeck_free_proper
Center.Native.Complex.nativeAffineQuotientHomeomorph
Center.Native.Complex.nativeAffineQuotientHomeomorph_mk
Center.Native.Complex.nativeFirstPoint
Center.Native.Complex.nativeSecondPoint
Center.Native.Complex.nativeTriangle
Center.Native.Complex.nativeTriangle_chamber
Center.Native.Complex.nativeTriangle_marking
Center.Native.Complex.native_geometric_inputs
```

Next: C3-N15 in `Center/Native/Complex/Marking.lean`. Twenty boundaries are
complete; 29 remain, including the returned N11 and its dependents.

## Actual supplier signatures — C3-N15, current HEAD bebaa6a7

Importing probe before implementation: exit 0. These are the current native
inputs in addition to the frozen N14 declarations. No supplier mismatch.

```text
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
Center.Native.coe_cuspCoord : ∀ (z : UpperHalfPlane), ↑(Center.Native.cuspCoord z) = -1 / (↑z - ↑Center.Native.c₁)
Center.Native.actsAs_a₀_zpow : ∀ (k : ℤ), Center.Native.ActsAs (Center.Native.a₀ ^ k) (Center.Native.transl (↑k / 2))
@Center.Native.ActsAs.transl_coe : ∀ {g : Center.Native.Γ} {t : ℝ},
  Center.Native.ActsAs g (Center.Native.transl t) →
    ∀ (z : UpperHalfPlane),
      ↑(Center.Native.cuspCoord ((Center.Native.baseAction g) z)) = ↑(Center.Native.cuspCoord z) + ↑t
Center.Native.c₁_sub_coe_ne : ∀ (z : UpperHalfPlane), ↑Center.Native.c₁ - ↑z ≠ 0
Center.Native.coe_add_c₁_ne : ∀ (z : UpperHalfPlane), ↑z + ↑Center.Native.c₁ ≠ 0
Center.Native.one_sub_coe_ne : ∀ (z : UpperHalfPlane), 1 - ↑z ≠ 0
Center.Native.a₁_smul : ∀ (z : UpperHalfPlane), Center.Native.a₁ • z = Center.Native.ell₁ • z
Center.Native.a₂_smul : ∀ (z : UpperHalfPlane), Center.Native.a₂ • z = Center.Native.ell₂ • z
Center.Native.ell₁_smul_coe' : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.ell₁ • z) = ↑Center.Native.c₁ * (↑z + 3 * ↑Center.Native.c₁) / (↑Center.Native.c₁ - ↑z)
Center.Native.ell₂_smul_coe : ∀ (z : UpperHalfPlane), ↑(Center.Native.ell₂ • z) = (↑z + 1) / (1 - ↑z)
```

## C3-N15 — explicit native marking, 2026-10-24

Commit: `1109dff1`.
Model: GPT-6 (Codex), effort xhigh.

Implemented the literal Möbius and reflection formulas, their products, the
fixed-point derivative characters, and the positive primitive cusp coordinate
and exponential. The cusp homeomorphism is the coordinate used in N14. Precise
invariance forces every translational element to be an integral cusp loop; its
translation formula fixes the integer shift. The high chamber has the exact
recorded strip endpoints.

Focused check: `lake.sh build Center.Native.Complex.Marking` →
`Build completed successfully (9061 jobs).`
Importing signature probe: `N15 type comparison: 20 match; 0 mismatches`.
All 25 declarations, including all 20 public outputs, have axioms within
`[propext, Classical.choice, Quot.sound]`. Definitions' explicit binders and
recorded representation formulas were compared textually. Registration and
audit probes appended to `Center.lean` and `Center/Proof/AxiomAudit.lean`.
No new hypothesis, supplier edit, or return.

Exact public outputs:

```text
Center.Native.Complex.cuspParameter
Center.Native.Complex.cuspExponential
Center.Native.Complex.cuspParameter_formula
Center.Native.Complex.cuspParameter_positive
Center.Native.Complex.cuspParameter_holomorphic
Center.Native.Complex.cuspParameter_shift
Center.Native.Complex.cuspExponential_shift
Center.Native.Complex.nativeFirstMobius
Center.Native.Complex.nativeSecondMobius
Center.Native.Complex.nativeReflectionS
Center.Native.Complex.nativeReflectionU
Center.Native.Complex.nativeReflectionV
Center.Native.Complex.native_generator_formulas
Center.Native.Complex.native_fixed_point_characters
Center.Native.Complex.nativeTriangle_reflections
Center.Native.Complex.nativeCuspHomeomorph
Center.Native.Complex.nativeCuspHomeomorph_apply
Center.Native.Complex.nativeCuspHomeomorph_biholomorphic
Center.Native.Complex.nativeCusp_primitive
Center.Native.Complex.nativeTriangle_cusp_strip
```

Next: C3-N16 in `Lib/Geometry/Complex/Uniformization/ModularTriangle.lean`.
Twenty-one boundaries are complete; 28 remain.

## C3-N16 — Lower modular triangle and branched quotient (2026-10-24)

Commit: `83590154`.
Model: GPT-6 (Codex), effort xhigh.

Implemented the literal lower-half-plane generators, their three reflections,
the reflected modular triangle, the normalized coordinate, and its branched
cover with branch values `{0,1}`. The modular matrix fundamental-domain theorem
gives the orbit identifications and stabilizers. A real shear and a bounded
triangle compactify the chamber to a disk. The finite-vertex power germs yield
uniform branch discs with disjoint translated sheets; the complement is a
covering by proper discontinuity. The primitive cusp is unit translation.

Focused command: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-4/lake.sh build Lib.Geometry.Complex.Uniformization.ModularTriangle`.
`Build completed successfully (8732 jobs).`
Importing signature probe: `N16 type comparison: 24 match; 0 mismatches`.
All 149 declarations, including all 24 public outputs, have axioms within
`[propext, Classical.choice, Quot.sound]`. Every definition's explicit binders
and recorded representation formula was checked against the record text.
Registration and public audit probes appended to `Lib.lean` and
`Lib/AxiomAudit.lean`. No new hypothesis, supplier edit, or return.

Exact public outputs:

```text
ComplexGeometry.lowerHalfPlaneOpen
ComplexGeometry.LowerHalfPlane
ComplexGeometry.lowerAtlas
ComplexGeometry.lowerToUpper
ComplexGeometry.lowerToUpper_biholomorphic
ComplexGeometry.lowerFirst
ComplexGeometry.lowerSecond
ComplexGeometry.ModularLowerGroup
ComplexGeometry.modularUpperAction
ComplexGeometry.modularTriangle
ComplexGeometry.modularFirstPoint
ComplexGeometry.modularSecondPoint
ComplexGeometry.modularReflectionS
ComplexGeometry.modularReflectionU
ComplexGeometry.modularReflectionV
ComplexGeometry.modularTriangle_marking
ComplexGeometry.modularTriangle_chamber
ComplexGeometry.modular_reflection_products
ComplexGeometry.modularCoordinate
ComplexGeometry.modularCoordinate_holomorphic
ComplexGeometry.modularCoordinate_normalized
ComplexGeometry.modularBranchedCover
ComplexGeometry.modularBranchedCover_map
ComplexGeometry.modularCoordinate_primitive_pole
```

### Actual supplier signatures — N16

The following 60 consumed landed geometry declarations were checked from the
single recorded pre-boundary import `Lib.Geometry.Complex.Surface.BranchedCover`.
All checks succeeded. This includes the relevant C1/C2 vocabulary and the
landed C3 representation helpers, certified under the landed-HEAD ruling.
Verbatim compiler types follow.

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Atlas.mk : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.BranchDisc : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        ComplexGeometry.Atlas ℂ Y → ComplexGeometry.Atlas ℂ Z → (Y → Z) → Z → Type (max (max (u_3 + 1) u_1) u_2)
@ComplexGeometry.BranchDisc.mk : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} →
              {z : Z} →
                (target : ComplexGeometry.CenteredCurveChart c z) →
                  (Index : Type u_3) →
                    (sheet : Index → OpenPartialHomeomorph Y ℂ) →
                      (exponent : Index → ℕ) →
                        (∀ (i : Index), 0 < exponent i) →
                          (radius : Index → ℝ) →
                            (∀ (i : Index), 0 < radius i) →
                              (∀ (i : Index), radius i ^ exponent i = target.radius) →
                                (∀ (i : Index), (sheet i).target = Metric.ball 0 (radius i)) →
                                  (Pairwise fun i j => Disjoint (sheet i).source (sheet j).source) →
                                    p ⁻¹' target.chart.source = ⋃ i, (sheet i).source →
                                      (∀ (i : Index), Set.MapsTo p (sheet i).source target.chart.source) →
                                        (∀ (i : Index),
                                            ComplexGeometry.HolOn b.charts ComplexGeometry.complexCharts (↑(sheet i))
                                              (sheet i).source) →
                                          (∀ (i : Index),
                                              ComplexGeometry.HolOn ComplexGeometry.complexCharts b.charts
                                                (↑(sheet i).symm) (sheet i).target) →
                                            (∀ (i : Index),
                                                ∀ y ∈ (sheet i).source,
                                                  ↑target.chart (p y) = ↑(sheet i) y ^ exponent i) →
                                              ComplexGeometry.BranchDisc b c p z
@ComplexGeometry.CenteredCurveChart : {X : Type u_1} →
  [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → X → Type u_1
@ComplexGeometry.CenteredCurveChart.chart : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {x : X} → ComplexGeometry.CenteredCurveChart a x → OpenPartialHomeomorph X ℂ
@ComplexGeometry.CenteredCurveChart.mk : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {x : X} →
        (chart : OpenPartialHomeomorph X ℂ) →
          x ∈ chart.source →
            ↑chart x = 0 →
              (radius : ℝ) →
                0 < radius →
                  chart.target = Metric.ball 0 radius →
                    ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (↑chart) chart.source →
                      ComplexGeometry.HolOn ComplexGeometry.complexCharts a.charts (↑chart.symm) chart.target →
                        ComplexGeometry.CenteredCurveChart a x
@ComplexGeometry.CenteredCurveChart.radius : {X : Type u_1} →
  [inst : TopologicalSpace X] → {a : ComplexGeometry.Atlas ℂ X} → {x : X} → ComplexGeometry.CenteredCurveChart a x → ℝ
@ComplexGeometry.CurveBranchedCover : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        ComplexGeometry.Atlas ℂ Y → ComplexGeometry.Atlas ℂ Z → Type (max (max (u_3 + 1) u_1) u_2)
@ComplexGeometry.CurveBranchedCover.branchValues : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → Set Z
@ComplexGeometry.CurveBranchedCover.map : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → Y → Z
@ComplexGeometry.CurveBranchedCover.mk : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            (map : Y → Z) →
              ComplexGeometry.Hol b.charts c.charts map →
                Function.Surjective map →
                  (branchValues : Set Z) →
                    IsClosed branchValues →
                      DiscreteTopology ↑branchValues →
                        (IsCoveringMap fun y => ⟨map ↑y, ⋯⟩) →
                          ((z : Z) → z ∈ branchValues → ComplexGeometry.BranchDisc b c map z) →
                            ComplexGeometry.CurveBranchedCover b c
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
ComplexGeometry.ReflectedTriangle : (G : Type u_1) → [inst : Group G] → [MulAction G UpperHalfPlane] → ℕ → ℕ → Type u_1
@ComplexGeometry.ReflectedTriangle.chamber : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → TopologicalSpace.Opens UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.cusp : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane ≃ₜ UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.edge_boundary : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n),
  frontier ↑self.chamber = closure ↑self.chamber ∩ {z | ∃ i, (self.reflection i) z = z}
@ComplexGeometry.ReflectedTriangle.first_product : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  self.g₁ • z = (self.reflection 0) ((self.reflection 1) z)
@ComplexGeometry.ReflectedTriangle.first_stabilizer : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n),
  MulAction.stabilizer G self.p₁ = Subgroup.zpowers self.g₁
@ComplexGeometry.ReflectedTriangle.g₁ : {G : Type u_1} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → G
@ComplexGeometry.ReflectedTriangle.g₂ : {G : Type u_1} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → G
@ComplexGeometry.ReflectedTriangle.height : {G : Type u_1} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → ℝ
@ComplexGeometry.ReflectedTriangle.mk : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        2 ≤ m ∧ 2 ≤ n ∧ 1 / ↑m + 1 / ↑n < 1 →
          (chamber : TopologicalSpace.Opens UpperHalfPlane) →
            (↑chamber).Nonempty →
              (reflection : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane) →
                (∀ (i : Fin 3) (z : UpperHalfPlane), (reflection i) ((reflection i) z) = z) →
                  (∀ (i : Fin 3),
                      ∃ a b c d,
                        a * d - b * c < 0 ∧
                          ∀ (z : UpperHalfPlane),
                            ↑((reflection i) z) = (↑a * (starRingEnd ℂ) ↑z + ↑b) / (↑c * (starRingEnd ℂ) ↑z + ↑d)) →
                    (compactTriangle : ↑(closure (OnePoint.some '' ↑chamber)) ≃ₜ ↑(Metric.closedBall 0 1)) →
                      (∀ (x : ↑(closure (OnePoint.some '' ↑chamber))),
                          ‖↑(compactTriangle x)‖ < 1 ↔ ∃ z ∈ chamber, ↑z = ↑x) →
                        frontier ↑chamber = closure ↑chamber ∩ {z | ∃ i, (reflection i) z = z} →
                          (p₁ p₂ : UpperHalfPlane) →
                            p₁ ≠ p₂ →
                              {z | z ∈ closure ↑chamber ∧ (reflection 0) z = z ∧ (reflection 1) z = z} = {p₁} →
                                {z | z ∈ closure ↑chamber ∧ (reflection 1) z = z ∧ (reflection 2) z = z} = {p₂} →
                                  (¬∃ z ∈ closure ↑chamber, (reflection 0) z = z ∧ (reflection 2) z = z) →
                                    (g₁ g₂ : G) →
                                      Subgroup.closure {g₁, g₂} = ⊤ →
                                        (∀ (z : UpperHalfPlane), g₁ • z = (reflection 0) ((reflection 1) z)) →
                                          (∀ (z : UpperHalfPlane), g₂ • z = (reflection 1) ((reflection 2) z)) →
                                            orderOf g₁ = m →
                                              orderOf g₂ = n →
                                                FaithfulSMul G UpperHalfPlane →
                                                  ProperlyDiscontinuousSMul G UpperHalfPlane →
                                                    (∀ (g : G),
                                                        ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts
                                                          ComplexGeometry.upperAtlas.charts fun z => g • z) →
                                                      (∀ (z : UpperHalfPlane),
                                                          ∃ g,
                                                            g • z ∈ closure ↑chamber ∨
                                                              (reflection 1) (g • z) ∈ closure ↑chamber) →
                                                        (∀ (z w : UpperHalfPlane),
                                                            z ∈ closure ↑chamber →
                                                              w ∈ closure ↑chamber →
                                                                ComplexGeometry.triangleOrbit G z =
                                                                    ComplexGeometry.triangleOrbit G w →
                                                                  z = w) →
                                                          (∀ (z w : UpperHalfPlane),
                                                              z ∈ closure ↑chamber →
                                                                w ∈ closure ↑chamber →
                                                                  (ComplexGeometry.triangleOrbit G z =
                                                                      ComplexGeometry.triangleOrbit G
                                                                        ((reflection 1) w) ↔
                                                                    z = w ∧ z ∈ frontier ↑chamber)) →
                                                            MulAction.stabilizer G p₁ = Subgroup.zpowers g₁ →
                                                              MulAction.stabilizer G p₂ = Subgroup.zpowers g₂ →
                                                                (∀ (z : UpperHalfPlane),
                                                                    ComplexGeometry.triangleOrbit G z ≠
                                                                        ComplexGeometry.triangleOrbit G p₁ →
                                                                      ComplexGeometry.triangleOrbit G z ≠
                                                                          ComplexGeometry.triangleOrbit G p₂ →
                                                                        MulAction.stabilizer G z = ⊥) →
                                                                  (cusp : UpperHalfPlane ≃ₜ UpperHalfPlane) →
                                                                    ComplexGeometry.Bihol
                                                                        ComplexGeometry.upperAtlas.charts
                                                                        ComplexGeometry.upperAtlas.charts cusp →
                                                                      (∀ (z : UpperHalfPlane),
                                                                          ↑(cusp ((g₁ * g₂)⁻¹ • z)) = ↑(cusp z) + 1) →
                                                                        (height : ℝ) →
                                                                          0 < height →
                                                                            (∀ (g : G),
                                                                                (∃ z,
                                                                                    height < (↑(cusp z)).im ∧
                                                                                      height < (↑(cusp (g • z))).im) →
                                                                                  g ∈ Subgroup.zpowers (g₁ * g₂)⁻¹) →
                                                                              (strip_left : ℝ) →
                                                                                (∀ (z : UpperHalfPlane),
                                                                                    height < (↑(cusp z)).im →
                                                                                      (z ∈ chamber ↔
                                                                                        strip_left < (↑(cusp z)).re ∧
                                                                                          (↑(cusp z)).re <
                                                                                            strip_left + 1 / 2)) →
                                                                                  ComplexGeometry.ReflectedTriangle G m
                                                                                    n
@ComplexGeometry.ReflectedTriangle.other_stabilizers : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  ComplexGeometry.triangleOrbit G z ≠ ComplexGeometry.triangleOrbit G self.p₁ →
    ComplexGeometry.triangleOrbit G z ≠ ComplexGeometry.triangleOrbit G self.p₂ → MulAction.stabilizer G z = ⊥
@ComplexGeometry.ReflectedTriangle.p₁ : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.p₂ : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.reflection : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.second_product : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  self.g₂ • z = (self.reflection 1) ((self.reflection 2) z)
@ComplexGeometry.ReflectedTriangle.second_stabilizer : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n),
  MulAction.stabilizer G self.p₂ = Subgroup.zpowers self.g₂
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
@ComplexGeometry.curveMultiplicity : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    ComplexGeometry.Atlas ℂ X →
      {Y : Type u_2} → [inst : TopologicalSpace Y] → ComplexGeometry.Atlas ℂ Y → (X → Y) → X → ℕ∞
@ComplexGeometry.liftGerm_curve_inverse : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [inst_1 : TopologicalSpace Y] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (e : OpenPartialHomeomorph X Y),
  ComplexGeometry.HolOn a.charts b.charts (↑e) e.source → ComplexGeometry.HolOn b.charts a.charts (↑e.symm) e.target
@ComplexGeometry.triangleCoordinate : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
@ComplexGeometry.triangleCoordinate_eq : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.triangleCoordinate T = ComplexGeometry.trianglePlaneLift T
@ComplexGeometry.triangleCoordinate_holomorphic : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts ComplexGeometry.complexCharts
    (ComplexGeometry.triangleCoordinate T)
@ComplexGeometry.triangleCoordinate_orbits : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (z w : UpperHalfPlane),
  ComplexGeometry.triangleCoordinate T z = ComplexGeometry.triangleCoordinate T w ↔
    ComplexGeometry.triangleOrbit G z = ComplexGeometry.triangleOrbit G w
@ComplexGeometry.triangleCoordinate_orders : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
        { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₁ =
      ↑m ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₂ =
        ↑n ∧
      ∀ (z : UpperHalfPlane),
        ComplexGeometry.triangleCoordinate T z ≠ 0 →
          ComplexGeometry.triangleCoordinate T z ≠ 1 →
            ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
                { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) z =
              1
@ComplexGeometry.triangleCoordinate_primitive_pole : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ∃ ε Y,
    0 < ε ∧
      T.height ≤ Y ∧
        ∃ u,
          AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
            u 0 ≠ 0 ∧
              ∀ (z : UpperHalfPlane),
                Y < (↑(T.cusp z)).im →
                  ‖ComplexGeometry.triangleCuspExponential T z‖ < ε ∧
                    (ComplexGeometry.triangleCoordinate T z)⁻¹ =
                      ComplexGeometry.triangleCuspExponential T z * u (ComplexGeometry.triangleCuspExponential T z)
ComplexGeometry.triangleCornerCoordinate : UpperHalfPlane → ℂ → UpperHalfPlane → ℂ
ComplexGeometry.triangleCornerCoordinate_center : ∀ (p : UpperHalfPlane) (u : ℂ),
  ComplexGeometry.triangleCornerCoordinate p u p = 0
ComplexGeometry.triangleCornerCoordinate_continuous : ∀ (p : UpperHalfPlane) (u : ℂ),
  Continuous (ComplexGeometry.triangleCornerCoordinate p u)
ComplexGeometry.triangleCornerCoordinate_injective : ∀ (p : UpperHalfPlane) {u : ℂ},
  u ≠ 0 → Function.Injective (ComplexGeometry.triangleCornerCoordinate p u)
ComplexGeometry.triangleCornerCoordinate_isOpenMap : ∀ (p : UpperHalfPlane) {u : ℂ},
  ‖u‖ = 1 → IsOpenMap (ComplexGeometry.triangleCornerCoordinate p u)
ComplexGeometry.triangleCornerCoordinate_mdifferentiable : ∀ (p : UpperHalfPlane) (u : ℂ),
  MDiff (ComplexGeometry.triangleCornerCoordinate p u)
ComplexGeometry.triangleCornerCoordinate_range : ∀ (p : UpperHalfPlane) {u : ℂ},
  ‖u‖ = 1 → Set.range (ComplexGeometry.triangleCornerCoordinate p u) = {w | ‖w‖ < 1}
ComplexGeometry.triangleCornerRoot : ℕ → ℂ → ℂ
ComplexGeometry.triangleCornerRoot_pow : ∀ (k : ℕ), k ≠ 0 → ∀ (q : ℂ), ComplexGeometry.triangleCornerRoot k q ^ k = q
@ComplexGeometry.triangleCuspExponential : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
ComplexGeometry.triangleCuspExponential._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N16ActualSuppliers.lean:53:8: warning: `ComplexGeometry.triangleCuspExponential._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
ComplexGeometry.triangleOrbit : (G : Type u_1) →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → UpperHalfPlane → MulAction.orbitRel.Quotient G UpperHalfPlane
@ComplexGeometry.trianglePlaneHomeomorph : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → MulAction.orbitRel.Quotient G UpperHalfPlane ≃ₜ ℂ
@ComplexGeometry.trianglePlaneLift : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
@ComplexGeometry.trianglePlaneLift_boundary_germ : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ∀ p ∈ frontier ↑T.chamber,
    ∃ k,
      0 < k ∧
        (p = T.p₁ → k = m) ∧
          (p = T.p₂ → k = n) ∧
            (p ≠ T.p₁ → p ≠ T.p₂ → k = 1) ∧
              ∃ u,
                ‖u‖ = 1 ∧
                  ∃ A,
                    AnalyticAt ℂ A 0 ∧
                      deriv A 0 ≠ 0 ∧
                        ComplexGeometry.trianglePlaneLift T =ᶠ[nhds p] fun z =>
                          A (ComplexGeometry.triangleCornerCoordinate p u z ^ k)
@ComplexGeometry.trianglePlaneLift_vertex_values : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.trianglePlaneLift T T.p₁ = 0 ∧ ComplexGeometry.trianglePlaneLift T T.p₂ = 1
@ComplexGeometry.triangle_reflection_rotated_coordinate : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3)
  (p : UpperHalfPlane),
  (T.reflection i) p = p →
    ∀ {u : ℂ},
      ‖u‖ = 1 →
        ∃ v,
          ‖v‖ = 1 ∧
            ∀ (z : UpperHalfPlane),
              ComplexGeometry.triangleCornerCoordinate p u ((T.reflection i) z) =
                v * (starRingEnd ℂ) (ComplexGeometry.triangleCornerCoordinate p u z)
@ComplexGeometry.triangle_vertex_properties : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  (T.p₁ ∈ closure ↑T.chamber ∧ (T.reflection 0) T.p₁ = T.p₁ ∧ (T.reflection 1) T.p₁ = T.p₁) ∧
    T.p₂ ∈ closure ↑T.chamber ∧ (T.reflection 1) T.p₂ = T.p₂ ∧ (T.reflection 2) T.p₂ = T.p₂
ComplexGeometry.upperAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
```

The additional N14 native-only checks completed successfully:

```text
closure of Center.Native.Complex.nativeTriangle: 51599 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeTriangle: 51599 constants, 0 from modules with prefix Hopf
```

Next: C3-N17 in `Center/Native/Complex/ScalarLift.lean`.
Twenty-two boundaries are complete; 27 remain, including the N11 return.

## C3-N17 — marked scalar lift

Commit: `017cabc0`.
Eight exact frozen outputs in `Center/Native/Complex/ScalarLift.lean`:
`nativeCoarseCoordinate`, `nativeCoarseCoordinate_holomorphic`,
`ScalarLiftCondition`, `scalarLift_exists_unique`, `scalarLift`,
`scalarLift_spec`, `scalarLift_finite_marking`, `scalarLift_cusp`.
The definitions' explicit binders and bodies were compared textually with N17.
The lift is based on the normalized real interval between the elliptic values;
its local orders give the prescribed generator characters. The bounded periodic
exponential descends analytically to the cusp disc, and the primitive translation
law forces its vanishing order to be one, giving the stated additive expansion.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-4/lake.sh build Center.Native.Complex.ScalarLift`
— `Build completed successfully (9064 jobs).`
Frozen importing-type comparison: `N17 type comparison: 8 match; 0 mismatches`.
Axiom line: all eight public outputs and all 53 declarations have axiom sets
contained in `[propext, Classical.choice, Quot.sound]`.
Registered in `Center.lean` and `Center/Proof/AxiomAudit.lean`; the audit now
explicitly imports the N14, N15 and N17 modules. Native-only closure checks
are running and will be recorded in the following receipt update.

### Actual supplier signatures — N17

The 103 consumed landed native / ComplexGeometry declarations were checked
from precisely the pre-boundary imports `Center.Native.Complex.Marking` and
`Lib.Geometry.Complex.Uniformization.ModularTriangle`. All elaborated; no
supplier mismatch. Verbatim current-HEAD types follow (compiler warnings retained).

```text
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
Center.Native.Complex.cuspExponential : UpperHalfPlane → ℂ
Center.Native.Complex.cuspParameter : UpperHalfPlane → ℂ
Center.Native.Complex.cuspParameter._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N17ActualSuppliers.lean:6:8: warning: `Center.Native.Complex.cuspParameter._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
Center.Native.Complex.cuspParameter_shift : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.cuspParameter (Center.Native.a₀ • z) = Center.Native.Complex.cuspParameter z + 1
Center.Native.Complex.nativeCuspHomeomorph : UpperHalfPlane ≃ₜ UpperHalfPlane
Center.Native.Complex.nativeCuspHomeomorph_apply : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCuspHomeomorph z) = Center.Native.Complex.cuspParameter z ∧
    Center.Native.Complex.nativeTriangle.cusp z = Center.Native.Complex.nativeCuspHomeomorph z
Center.Native.Complex.nativeCuspHomeomorph_biholomorphic : ComplexGeometry.Bihol Center.Native.Complex.baseAtlas.charts
  Center.Native.Complex.baseAtlas.charts Center.Native.Complex.nativeCuspHomeomorph
Center.Native.Complex.nativeFirstMobius : ℂ → ℂ
Center.Native.Complex.nativeFirstMobius_deriv : deriv Center.Native.Complex.nativeFirstMobius
    ↑Center.Native.Complex.nativeFirstPoint =
  Complex.exp (2 * ↑Real.pi * Complex.I / 3)
Center.Native.Complex.nativeFirstPoint : UpperHalfPlane
Center.Native.Complex.nativeFirst_character : Complex.exp (2 * ↑Real.pi * Complex.I / 3) = (-1 + ↑√3 * Complex.I) / 2
Center.Native.Complex.nativeReflectionS : ℂ → ℂ
Center.Native.Complex.nativeReflectionU : ℂ → ℂ
Center.Native.Complex.nativeReflectionV : ℂ → ℂ
Center.Native.Complex.nativeSecondMobius : ℂ → ℂ
Center.Native.Complex.nativeSecondMobius_deriv : deriv Center.Native.Complex.nativeSecondMobius
    ↑Center.Native.Complex.nativeSecondPoint =
  Complex.I
Center.Native.Complex.nativeSecondPoint : UpperHalfPlane
Center.Native.Complex.nativeTriangle : ComplexGeometry.ReflectedTriangle Center.Native.Γ 3 4
Center.Native.Complex.nativeVertices_fixed : Center.Native.a₁ • Center.Native.Complex.nativeFirstPoint =
    Center.Native.Complex.nativeFirstPoint ∧
  Center.Native.a₂ • Center.Native.Complex.nativeSecondPoint = Center.Native.Complex.nativeSecondPoint
Center.Native.Complex.native_generator_formulas : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.a₁ • z) = Center.Native.Complex.nativeFirstMobius ↑z ∧
    ↑(Center.Native.a₂ • z) = Center.Native.Complex.nativeSecondMobius ↑z ∧
      Center.Native.Complex.nativeFirstMobius ↑z =
          Center.Native.Complex.nativeReflectionU (Center.Native.Complex.nativeReflectionS ↑z) ∧
        Center.Native.Complex.nativeSecondMobius ↑z =
          Center.Native.Complex.nativeReflectionS (Center.Native.Complex.nativeReflectionV ↑z)
Center.Native.a₀ : Center.Native.Γ
Center.Native.a₁ : Center.Native.Γ
Center.Native.a₂ : Center.Native.Γ
Center.Native.instContractibleSpaceElemRealCollar : ContractibleSpace ↑Center.Native.Collar
Center.Native.instMulActionΓUpperHalfPlane : MulAction Center.Native.Γ UpperHalfPlane
Center.Native.Γ : Type
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Atlas.mk : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X
@ComplexGeometry.CenteredCurveChart : {X : Type u_1} →
  [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → X → Type u_1
@ComplexGeometry.CenteredCurveChart.center : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  {a : ComplexGeometry.Atlas ℂ X} {x : X} (self : ComplexGeometry.CenteredCurveChart a x), ↑self.chart x = 0
@ComplexGeometry.CenteredCurveChart.chart : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {x : X} → ComplexGeometry.CenteredCurveChart a x → OpenPartialHomeomorph X ℂ
@ComplexGeometry.CenteredCurveChart.mem_source : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  {a : ComplexGeometry.Atlas ℂ X} {x : X} (self : ComplexGeometry.CenteredCurveChart a x), x ∈ self.chart.source
@ComplexGeometry.CompletedPullback : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {Y : Type u_2} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type u_3} →
          [inst_2 : TopologicalSpace Z] →
            ComplexGeometry.Atlas ℂ X →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  ComplexGeometry.CurveBranchedCover b c → (X → Z) → Type (max u_1 u_2 u_1)
@ComplexGeometry.CurveBranchedCover.branchValues : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → Set Z
@ComplexGeometry.CurveBranchedCover.map : {Y : Type u_1} →
  [inst : TopologicalSpace Y] →
    {Z : Type u_2} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → Y → Z
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
ComplexGeometry.LowerHalfPlane : TopologicalSpace.Opens ℂ
ComplexGeometry.ModularLowerGroup : Subgroup (↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane)
ComplexGeometry.ReflectedTriangle : (G : Type u_1) → [inst : Group G] → [MulAction G UpperHalfPlane] → ℕ → ℕ → Type u_1
@ComplexGeometry.ReflectedTriangle.chamber : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → TopologicalSpace.Opens UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.cusp : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane ≃ₜ UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.holomorphic : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle G m n) (g : G),
  ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts ComplexGeometry.upperAtlas.charts fun z => g • z
@ComplexGeometry.ReflectedTriangle.p₁ : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.p₂ : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane
@ComplexGeometry.ReflectedTriangle.reflection : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane
@ComplexGeometry.centeredCurveChart_exists : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (x : X), Nonempty (ComplexGeometry.CenteredCurveChart a x)
@ComplexGeometry.completedPullbackProjection : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {Y : Type u_2} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type u_3} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → ComplexGeometry.CompletedPullback a b c p f → X
@ComplexGeometry.completedPullbackTopology : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    {Y : Type u_2} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type u_3} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → TopologicalSpace (ComplexGeometry.CompletedPullback a b c p f)
@ComplexGeometry.completedPullback_based_lift_of_covering : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [inst_1 : TopologicalSpace Y] {Z : Type u_3} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c)
  (f : X → Z) [SimplyConnectedSpace X],
  ComplexGeometry.Hol a.charts c.charts f →
    IsCoveringMap (ComplexGeometry.completedPullbackProjection a b c p f) →
      ∀ (x₀ : X),
        f x₀ ∉ p.branchValues →
          ∀ (y₀ : Y), p.map y₀ = f x₀ → ∃! g, ComplexGeometry.Hol a.charts b.charts g ∧ p.map ∘ g = f ∧ g x₀ = y₀
@ComplexGeometry.completedPullback_covering_surjective : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [inst_1 : TopologicalSpace Y] {Z : Type u_3} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c)
  (f : X → Z),
  ComplexGeometry.Hol a.charts c.charts f →
    (∀ (x : X),
        f x ∈ p.branchValues →
          ∀ (y : Y),
            p.map y = f x →
              ∃ m r,
                0 < m ∧
                  0 < r ∧
                    ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                      ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
      IsCoveringMap (ComplexGeometry.completedPullbackProjection a b c p f) ∧
        Function.Surjective (ComplexGeometry.completedPullbackProjection a b c p f)
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
@ComplexGeometry.curveMultiplicity : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    ComplexGeometry.Atlas ℂ X →
      {Y : Type u_2} → [inst : TopologicalSpace Y] → ComplexGeometry.Atlas ℂ Y → (X → Y) → X → ℕ∞
@ComplexGeometry.liftGerm_analytic_unit_log : ∀ {u : ℂ → ℂ},
  AnalyticAt ℂ u 0 →
    u 0 ≠ 0 → ∃ ε > 0, ∃ L, AnalyticOnNhd ℂ L (Metric.ball 0 ε) ∧ ∀ w ∈ Metric.ball 0 ε, Complex.exp (L w) = u w
@ComplexGeometry.liftGerm_chartExpression_analytic : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [inst_1 : TopologicalSpace Y] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y) (g : X → Y),
  ComplexGeometry.Hol a.charts b.charts g →
    ∀ (x : X) (d : ComplexGeometry.CenteredCurveChart a x) (e : ComplexGeometry.CenteredCurveChart b (g x)),
      AnalyticAt ℂ (↑e.chart ∘ g ∘ ↑d.chart.symm) 0
@ComplexGeometry.liftGerm_chart_symm_zero : ∀ {X : Type u_1} [inst : TopologicalSpace X] (a : ComplexGeometry.Atlas ℂ X)
  (x : X) (d : ComplexGeometry.CenteredCurveChart a x), ↑d.chart.symm 0 = x
@ComplexGeometry.liftGerm_multiplicity_chart : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2}
  [inst_1 : TopologicalSpace Y] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y) (g : X → Y),
  ComplexGeometry.Hol a.charts b.charts g →
    ∀ (x : X) (d : ComplexGeometry.CenteredCurveChart a x) (e : ComplexGeometry.CenteredCurveChart b (g x)),
      ComplexGeometry.curveMultiplicity a b g x = analyticOrderAt (↑e.chart ∘ g ∘ ↑d.chart.symm) 0
ComplexGeometry.lowerAtlas : ComplexGeometry.Atlas ℂ ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.lowerHalfPlaneOpen : TopologicalSpace.Opens ℂ
ComplexGeometry.lowerToUpper : ↥ComplexGeometry.LowerHalfPlane ≃ₜ UpperHalfPlane
ComplexGeometry.lowerToUpper_biholomorphic : ComplexGeometry.Bihol ComplexGeometry.lowerAtlas.charts
  ComplexGeometry.upperAtlas.charts ComplexGeometry.lowerToUpper
ComplexGeometry.lower_ne_zero : ∀ (z : ↥ComplexGeometry.LowerHalfPlane), ↑z ≠ 0
ComplexGeometry.lower_one_sub_ne_zero : ∀ (z : ↥ComplexGeometry.LowerHalfPlane), 1 - ↑z ≠ 0
ComplexGeometry.modularBranchedCover : ComplexGeometry.CurveBranchedCover ComplexGeometry.lowerAtlas
  { charts := ComplexGeometry.complexCharts, manifold := ⋯ }
ComplexGeometry.modularCoordinate : ↥ComplexGeometry.LowerHalfPlane → ℂ
ComplexGeometry.modularCoordinate_covering : IsCoveringMap fun y => ⟨ComplexGeometry.modularCoordinate ↑y, ⋯⟩
ComplexGeometry.modularCoordinate_holomorphic : ComplexGeometry.Hol ComplexGeometry.lowerAtlas.charts
  ComplexGeometry.complexCharts ComplexGeometry.modularCoordinate
ComplexGeometry.modularCoordinate_invariant : ∀ (g : ↥ComplexGeometry.ModularLowerGroup)
  (z : ↥ComplexGeometry.LowerHalfPlane), ComplexGeometry.modularCoordinate (↑g z) = ComplexGeometry.modularCoordinate z
ComplexGeometry.modularCoordinate_normalized : ComplexGeometry.modularCoordinate ComplexGeometry.modularFirstPoint = 0 ∧
  ComplexGeometry.modularCoordinate ComplexGeometry.modularSecondPoint = 1 ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } ComplexGeometry.modularCoordinate
          ComplexGeometry.modularFirstPoint =
        3 ∧
      ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } ComplexGeometry.modularCoordinate
          ComplexGeometry.modularSecondPoint =
        2
ComplexGeometry.modularCoordinate_orbit : ∀ (z w : ↥ComplexGeometry.LowerHalfPlane),
  ComplexGeometry.modularCoordinate z = ComplexGeometry.modularCoordinate w ↔ ∃ g, ↑g w = z
ComplexGeometry.modularFirstElement : ↥ComplexGeometry.ModularLowerGroup
ComplexGeometry.modularFirstPoint : ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.modularFirstPoint._proof_1 : (2 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N17ActualSuppliers.lean:76:8: warning: `ComplexGeometry.modularFirstPoint._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
ComplexGeometry.modularFirstPoint._proof_2 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N17ActualSuppliers.lean:77:8: warning: `ComplexGeometry.modularFirstPoint._proof_2` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
ComplexGeometry.modularLower_biholomorphic : ∀ (g : ↥ComplexGeometry.ModularLowerGroup),
  ComplexGeometry.Bihol ComplexGeometry.lowerAtlas.charts ComplexGeometry.lowerAtlas.charts ↑g
ComplexGeometry.modularMultiplicity_neg : ∀ (f : UpperHalfPlane → ℂ) (p : ↥ComplexGeometry.LowerHalfPlane),
  ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
      { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (fun z => f (ComplexGeometry.lowerToUpper z)) p =
    ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
      { charts := ComplexGeometry.complexCharts, manifold := ⋯ } f (ComplexGeometry.lowerToUpper p)
ComplexGeometry.modularSecondElement : ↥ComplexGeometry.ModularLowerGroup
ComplexGeometry.modularSecondPoint : ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.modularTriangle : ComplexGeometry.ReflectedTriangle (↥ComplexGeometry.ModularLowerGroup) 3 2
ComplexGeometry.modularTriangle_first_stabilizer : MulAction.stabilizer (↥ComplexGeometry.ModularLowerGroup)
    (ComplexGeometry.lowerToUpper ComplexGeometry.modularFirstPoint) =
  Subgroup.zpowers ComplexGeometry.modularFirstElement
ComplexGeometry.modularTriangle_orders : orderOf ComplexGeometry.modularFirstElement = 3 ∧
  orderOf ComplexGeometry.modularSecondElement = 2
ComplexGeometry.modularTriangle_second_stabilizer : MulAction.stabilizer (↥ComplexGeometry.ModularLowerGroup)
    (ComplexGeometry.lowerToUpper ComplexGeometry.modularSecondPoint) =
  Subgroup.zpowers ComplexGeometry.modularSecondElement
ComplexGeometry.modularUpperAction : MulAction (↥ComplexGeometry.ModularLowerGroup) UpperHalfPlane
ComplexGeometry.modularUpperAction_on_lower : ∀ (g : ↥ComplexGeometry.ModularLowerGroup)
  (z : ↥ComplexGeometry.LowerHalfPlane), g • ComplexGeometry.lowerToUpper z = ComplexGeometry.lowerToUpper (↑g z)
@ComplexGeometry.triangleAction_deriv_ne_zero : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (g : G) (p : UpperHalfPlane),
  deriv (fun w => ↑(g • ↑UpperHalfPlane.ofComplex w)) ↑p ≠ 0
@ComplexGeometry.triangleCoordinate : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
@ComplexGeometry.triangleCoordinate_eq : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.triangleCoordinate T = ComplexGeometry.trianglePlaneLift T
@ComplexGeometry.triangleCoordinate_holomorphic : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts ComplexGeometry.complexCharts
    (ComplexGeometry.triangleCoordinate T)
@ComplexGeometry.triangleCoordinate_orbits : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (z w : UpperHalfPlane),
  ComplexGeometry.triangleCoordinate T z = ComplexGeometry.triangleCoordinate T w ↔
    ComplexGeometry.triangleOrbit G z = ComplexGeometry.triangleOrbit G w
@ComplexGeometry.triangleCoordinate_orders : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
        { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₁ =
      ↑m ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₂ =
        ↑n ∧
      ∀ (z : UpperHalfPlane),
        ComplexGeometry.triangleCoordinate T z ≠ 0 →
          ComplexGeometry.triangleCoordinate T z ≠ 1 →
            ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
                { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) z =
              1
@ComplexGeometry.triangleHalfPlaneHomeomorph : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        (T : ComplexGeometry.ReflectedTriangle G m n) →
          ↑(closure ↑T.chamber) ≃ₜ
            ↑(RiemannSphere.closedOrientedHalfPlane (ComplexGeometry.triangleHalfPlaneOrientation T))
@ComplexGeometry.triangleHalfPlaneHomeomorph_first : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ↑((ComplexGeometry.triangleHalfPlaneHomeomorph T) ⟨T.p₁, ⋯⟩) = 0
@ComplexGeometry.triangleHalfPlaneHomeomorph_second : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ↑((ComplexGeometry.triangleHalfPlaneHomeomorph T) ⟨T.p₂, ⋯⟩) = 1
@ComplexGeometry.triangleHalfPlaneOrientation : {G : Type u_1} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → ℝ
ComplexGeometry.triangleMultiplicity_upper : ∀ (f : UpperHalfPlane → ℂ) (p : UpperHalfPlane),
  ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
      { charts := ComplexGeometry.complexCharts, manifold := ⋯ } f p =
    analyticOrderAt (fun w => f (↑UpperHalfPlane.ofComplex w) - f p) ↑p
ComplexGeometry.triangleOrbit : (G : Type u_1) →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → UpperHalfPlane → MulAction.orbitRel.Quotient G UpperHalfPlane
@ComplexGeometry.trianglePlaneLift : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
@ComplexGeometry.trianglePlaneLift_chamber : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (p : ↑(closure ↑T.chamber)),
  ComplexGeometry.trianglePlaneLift T ↑p = ↑((ComplexGeometry.triangleHalfPlaneHomeomorph T) p)
@ComplexGeometry.trianglePlaneLift_smul : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (g : G) (z : UpperHalfPlane),
  ComplexGeometry.trianglePlaneLift T (g • z) = ComplexGeometry.trianglePlaneLift T z
@ComplexGeometry.trianglePlaneLift_vertex_values : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.trianglePlaneLift T T.p₁ = 0 ∧ ComplexGeometry.trianglePlaneLift T T.p₂ = 1
@ComplexGeometry.triangle_vertex_properties : ∀ {G : Type u_1} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  (T.p₁ ∈ closure ↑T.chamber ∧ (T.reflection 0) T.p₁ = T.p₁ ∧ (T.reflection 1) T.p₁ = T.p₁) ∧
    T.p₂ ∈ closure ↑T.chamber ∧ (T.reflection 1) T.p₂ = T.p₂ ∧ (T.reflection 2) T.p₂ = T.p₂
ComplexGeometry.upperAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
```

Next independent boundary: N31 (N18–N30 are completed or depend on N11).
Twenty-three boundaries are complete; 26 remain, including the N11 return.

N17 native-only closure checks completed:

```text
closure of Center.Native.Complex.scalarLift: 72353 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.scalarLift: 72353 constants, 0 from modules with prefix Hopf
```

## C3-N31 — untwisted plane

Commit: `873565d7`.
Fourteen exact outputs in `Lib/Geometry/Complex/Cusp/NormalForm.lean`:
`blockPeriod`, `blockNilpotent`, `blockExponential`, `blockPeriod_exponential`,
`blockPeriod_kernel_untwisted`, `analytic_matrix_first_order`,
`blockNilpotentOperator`, `blockNilpotentOperator_apply`,
`blockNilpotentOperator_square`, `blockExponential_eq_exp`,
`blockPeriod_kernel_graph`, `blockPeriod_exp_kernel`, `graphPlaneRank`,
`untwisted_graph_holomorphic`. Explicit definition binders and formulas match
the record. The operator exponential truncates at degree one. The analytic
remainder uses divided differences and a compact-disc norm bound.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-4/lake.sh build Lib.Geometry.Complex.Cusp.NormalForm`
— `Build completed successfully (8761 jobs).`
Frozen comparison: `N31 type comparison: 14 match; 0 mismatches`.
Axiom line: all fourteen public outputs and all 18 declarations have axiom sets
contained in `[propext, Classical.choice, Quot.sound]`. Registered in `Lib.lean`
and `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N31

Thirteen consumed ComplexGeometry declarations, checked from exactly N31's
three pre-boundary imports; no mismatch. Verbatim current-HEAD types:

```text
ComplexGeometry.GraphComplex : ℕ → Type
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
ComplexGeometry.RankPlane : ℕ → (W : Type u_1) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type u_1
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
ComplexGeometry.graphBlockExchange : (r : ℕ) → ComplexGeometry.GraphComplex r ≃L[ℂ] ComplexGeometry.GraphComplex r
ComplexGeometry.graphMulVecMap : (r : ℕ) → (Fin r → Fin r → ℂ) →L[ℂ] (Fin r → ℂ) →L[ℂ] Fin r → ℂ
@ComplexGeometry.graphQuotient : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.GraphComplex r →L[ℂ] Fin r → ℂ
@ComplexGeometry.graphQuotient_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  (ComplexGeometry.graphQuotient Z) v = Z.mulVec v.1 + v.2
ComplexGeometry.normalizedPlane : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ))
@ComplexGeometry.originalGraphFrame : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) →L[ℂ] ComplexGeometry.GraphComplex r
@ComplexGeometry.originalGraphPlane : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → Submodule ℂ (ComplexGeometry.GraphComplex r)
@ComplexGeometry.originalGraphPlane_exchange : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.originalGraphPlane Z =
    Submodule.comap (↑↑(ComplexGeometry.graphBlockExchange r)) (ComplexGeometry.normalizedPlane r Z)
@ComplexGeometry.originalGraphPlane_mem : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  v ∈ ComplexGeometry.originalGraphPlane Z ↔ v.2 = -Z.mulVec v.1
```

Next independent boundary: N37. Twenty-four boundaries are complete; 25 remain.

## C3-N37 — toric unit actions

Commit: `117502a5`.
All 30 exact outputs, including the two structures' constructors and fields,
are implemented in `Lib/Geometry/Complex/Toric/UnitAction.lean`. The height
character descends through face restrictions. The shear preserves faces and
the unit corrections commute with restriction, giving the global quotient
action. Character coordinates prove holomorphicity on the height tube, and
the cocycle equations give the action law and inverse. The tube atlas is the
literal inherited open-subset atlas. No additional hypotheses are introduced.
All definition binders and the four literal character/shear bodies were
compared textually with the frozen record.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-4/lake.sh build Lib.Geometry.Complex.Toric.UnitAction`
— `Build completed successfully (8762 jobs).`
Frozen comparison: `N37 type comparison: 30 match; 0 mismatches`.
Axiom line: all 30 public outputs and all 44 named definitions/theorems have
axiom sets contained in `[propext, Classical.choice, Quot.sound]`.
Registered in `Lib.lean` and `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N37

Thirty-six consumed ComplexGeometry declarations checked from precisely the
three pre-boundary imports; no mismatch. Verbatim current-HEAD types:

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Atlas.manifold : ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {X : Type u_1} [inst_2 : TopologicalSpace X] (self : ComplexGeometry.Atlas E X),
  IsManifold (modelWithCornersSelf ℂ E) 1 X
@ComplexGeometry.Atlas.mk : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
ComplexGeometry.SmoothCone : ℕ → Type
@ComplexGeometry.SmoothCone.IsFace : {n : ℕ} → ComplexGeometry.SmoothCone n → ComplexGeometry.SmoothCone n → Prop
@ComplexGeometry.SmoothCone.atlas : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → ComplexGeometry.Atlas (Fin n → ℂ) σ.characterPoint
@ComplexGeometry.SmoothCone.basis : {n : ℕ} → ComplexGeometry.SmoothCone n → Module.Basis (Fin n) ℤ (Fin n → ℤ)
@ComplexGeometry.SmoothCone.characterCoordinate : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → Fin n → ↥σ.characterMonoid
@ComplexGeometry.SmoothCone.characterEvaluation_holomorphic : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n)
  (m : ↥σ.characterMonoid), ComplexGeometry.Hol σ.atlas.charts inferInstance fun p => p (Multiplicative.ofAdd m)
@ComplexGeometry.SmoothCone.characterMonoid : {n : ℕ} → ComplexGeometry.SmoothCone n → AddSubmonoid (Fin n → ℤ)
@ComplexGeometry.SmoothCone.characterPoint : {n : ℕ} → ComplexGeometry.SmoothCone n → Type
@ComplexGeometry.SmoothCone.characterPointTopology : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → TopologicalSpace σ.characterPoint
@ComplexGeometry.SmoothCone.character_nonneg : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n) (m : ↥σ.characterMonoid),
  ∀ v ∈ σ.realCone, 0 ≤ (fun j => ↑(↑m j)) ⬝ᵥ v
@ComplexGeometry.SmoothCone.coordinateHomeomorph : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → σ.characterPoint ≃ₜ ↥σ.smoothChartOpen
@ComplexGeometry.SmoothCone.coordinate_localDiffeomorph : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (Fin n → ℂ)) (modelWithCornersSelf ℂ (Fin n → ℂ)) 1 fun p =>
    ↑(σ.coordinateHomeomorph p)
@ComplexGeometry.SmoothCone.dimension : {n : ℕ} → ComplexGeometry.SmoothCone n → ℕ
@ComplexGeometry.SmoothCone.faceEmbedding : {n : ℕ} →
  (σ τ : ComplexGeometry.SmoothCone n) → σ.IsFace τ → σ.characterPoint → τ.characterPoint
@ComplexGeometry.SmoothCone.ray_mem : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n) (i : Fin n),
  ↑i < σ.dimension → (fun j => ↑(σ.basis i j)) ∈ σ.realCone
@ComplexGeometry.SmoothCone.realCone : {n : ℕ} → ComplexGeometry.SmoothCone n → Set (Fin n → ℝ)
@ComplexGeometry.SmoothCone.smoothChartOpen : {n : ℕ} →
  ComplexGeometry.SmoothCone n → TopologicalSpace.Opens (Fin n → ℂ)
ComplexGeometry.SmoothFan : ℕ → Type u_1 → Type u_1
@ComplexGeometry.SmoothFan.cone : {n : ℕ} →
  {ι : Type u_1} → ComplexGeometry.SmoothFan n ι → ι → ComplexGeometry.SmoothCone n
@ComplexGeometry.ToricFanSpace : {n : ℕ} → {ι : Type u_1} → ComplexGeometry.SmoothFan n ι → Type u_1
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
@ComplexGeometry.fanGluingRelation : {n : ℕ} →
  {ι : Type u_1} → (fan : ComplexGeometry.SmoothFan n ι) → Setoid ((i : ι) × (fan.cone i).characterPoint)
@ComplexGeometry.toricChartMap : {n : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan n ι) → (i : ι) → (fan.cone i).characterPoint → ComplexGeometry.ToricFanSpace fan
@ComplexGeometry.toricChartMap_covered : ∀ {n : ℕ} {ι : Type u_1} (fan : ComplexGeometry.SmoothFan n ι)
  (x : ComplexGeometry.ToricFanSpace fan), ∃ i p, ComplexGeometry.toricChartMap fan i p = x
@ComplexGeometry.toricChartMap_localDiffeomorph : ∀ {n : ℕ} {ι : Type u_1} (fan : ComplexGeometry.SmoothFan n ι)
  (i : ι),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (Fin n → ℂ)) (modelWithCornersSelf ℂ (Fin n → ℂ)) 1
    (ComplexGeometry.toricChartMap fan i)
@ComplexGeometry.toricChartMap_open : ∀ {n : ℕ} {ι : Type u_1} (fan : ComplexGeometry.SmoothFan n ι) (i : ι),
  Topology.IsOpenEmbedding (ComplexGeometry.toricChartMap fan i) ∧
    ComplexGeometry.Hol (fan.cone i).atlas.charts (ComplexGeometry.toricFanAtlas fan).charts
      (ComplexGeometry.toricChartMap fan i)
@ComplexGeometry.toricChartMap_overlap : ∀ {n : ℕ} {ι : Type u_1} (fan : ComplexGeometry.SmoothFan n ι) (i j k : ι)
  (hi : (fan.cone k).IsFace (fan.cone i)) (hj : (fan.cone k).IsFace (fan.cone j)) (p : (fan.cone k).characterPoint),
  ComplexGeometry.toricChartMap fan i ((fan.cone k).faceEmbedding (fan.cone i) hi p) =
    ComplexGeometry.toricChartMap fan j ((fan.cone k).faceEmbedding (fan.cone j) hj p)
@ComplexGeometry.toricFanAtlas : {n : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan n ι) → ComplexGeometry.Atlas (Fin n → ℂ) (ComplexGeometry.ToricFanSpace fan)
@ComplexGeometry.toricFanTopology : {n : ℕ} →
  {ι : Type u_1} → (fan : ComplexGeometry.SmoothFan n ι) → TopologicalSpace (ComplexGeometry.ToricFanSpace fan)
```

Next independent boundary: N39. Twenty-five boundaries are complete; 24 remain.

## C3-N39 — marked period-plane interface

Commit: `c6d0ad6a`.
All 42 exact outputs in `Lib/Geometry/Complex/PeriodPlane/MarkedCusp.lean`: the
equivariant period-plane, cusp, toric cusp and marked-plane records, their
constructors and fields, and stabilizer invariance. The structures are copied
verbatim from the frozen signatures. Stabilizer equality follows by applying
covariance to a group element and its inverse.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-4/lake.sh build Lib.Geometry.Complex.PeriodPlane.MarkedCusp`
— `Build completed successfully (8764 jobs).`
Frozen comparison: `N39 type comparison: 42 match; 0 mismatches`.
Axiom line: all 42 public outputs have axiom sets contained in
`[propext, Classical.choice, Quot.sound]`. Registered in `Lib.lean` and
`Lib/AxiomAudit.lean`.

### Actual supplier signatures — N39

All fourteen frozen supplier quotations were checked from the two recorded
imports before implementation. The full set of 25 consumed ComplexGeometry
suppliers was then checked from those same imports. No mismatch; the amended
quotient-frame family and covariance types are used as landed. Verbatim types:

```text
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Covariant : {B : Type u_4} →
  [inst : TopologicalSpace B] →
    {E : Type u_5} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_6} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_7} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_8} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {B' : Type u_1} →
                              [inst_9 : TopologicalSpace B'] →
                                {E' : Type u_2} →
                                  [inst_10 : NormedAddCommGroup E'] →
                                    [inst_11 : NormedSpace ℂ E'] →
                                      {V' : Type u_3} →
                                        [inst_12 : NormedAddCommGroup V'] →
                                          [inst_13 : NormedSpace ℝ V'] →
                                            {W' : Type u_7} →
                                              [inst_14 : NormedAddCommGroup W'] →
                                                [inst_15 : NormedSpace ℂ W'] →
                                                  {F' : Type u_8} →
                                                    [inst_16 : NormedAddCommGroup F'] →
                                                      [inst_17 : NormedSpace ℂ F'] →
                                                        {a : ComplexGeometry.Atlas E B} →
                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                            {R : ComplexGeometry.RealForm V W} →
                                                              {R' : ComplexGeometry.RealForm V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                    (B → B') → (V →L[ℝ] V') → Prop
ComplexGeometry.GraphComplex : ℕ → Type
ComplexGeometry.GraphReal : ℕ → Type
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@ComplexGeometry.HolomorphicPeriodFamily : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      (F : Type u_5) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max u_1 u_4)
@ComplexGeometry.HolomorphicPeriodFamily.plane : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → B → Submodule ℂ W
@ComplexGeometry.QuotientFrame : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Type (max (max u_1 u_5) u_4)
@ComplexGeometry.QuotientFrame.domain : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → TopologicalSpace.Opens B
@ComplexGeometry.QuotientFrame.matrix : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → B → W →L[ℂ] F
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.RealForm.decompose : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (w : W), self.embed (self.re w) + Complex.I • self.embed (self.im w) = w
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.RealForm.im : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V
@ComplexGeometry.RealForm.im_I_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.im (Complex.I • self.embed v) = v
@ComplexGeometry.RealForm.im_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.im (self.embed v) = 0
@ComplexGeometry.RealForm.re : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V
@ComplexGeometry.RealForm.re_I_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.re (Complex.I • self.embed v) = 0
@ComplexGeometry.RealForm.re_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.re (self.embed v) = v
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
@ComplexGeometry.complexify : {V : Type u_2} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_3} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type u_1} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type u_3} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'
ComplexGeometry.normalizedRealForm : (n : ℕ) →
  ComplexGeometry.RealForm ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℂ) × (Fin n → ℂ))
@ComplexGeometry.realMatrixOperator : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →L[ℝ] Fin n → ℝ
```

Next independent boundary: N43. Twenty-six boundaries are complete; 23 remain.

## C3-N43 — real affine gauge, amended scope implemented

Commit: `482b02d2`.
All 22 exact outputs in `Lib/Geometry/Complex/Cusp/RealGauge.lean`, including
the gauge-data constructor and fields. The real period inverse recovers the
polynomial period; its exact translation law gives zero real translation
defect. Smoothness follows from the holomorphic period matrix and the smooth
inverse map on finite-dimensional real isomorphisms.

The historical N43 scope return is resolved by the frozen amendment. The
three explicitly repaired finite-dimensional binders on `realPeriodEquiv`,
`holomorphicRealSection`, and `realGaugeDelta` are retained verbatim and
checked against the amended consumer. The literal polynomial and delta
formulas are preserved. No new hypothesis is registered.

Focused check: `taskset -c 16-19 /home/goblin/seats/stage6-complex-C3-4/lake.sh build Lib.Geometry.Complex.Cusp.RealGauge`
— `Build completed successfully (8774 jobs).`
Frozen comparison: `N43 type comparison: 22 match; 0 mismatches`.
Axiom line: all 22 public outputs and all 19 named definitions/theorems have
axiom sets contained in `[propext, Classical.choice, Quot.sound]`.
Registered in `Lib.lean` and `Lib/AxiomAudit.lean`.

### Actual supplier signatures — N43

The three frozen supplier names (`RealForm`, `RealForm.embed`, `complexify`)
were already checked at this HEAD for N39 and in the historical N43 supplier
section. All eighteen consumed ComplexGeometry suppliers are certified again
from exactly the three N43 pre-boundary imports below. No mismatch.

```text
ComplexGeometry.LogStrip : ℝ → TopologicalSpace.Opens ℂ
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.RealForm.im : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V
@ComplexGeometry.RealForm.im_I_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.im (Complex.I • self.embed v) = v
@ComplexGeometry.RealForm.im_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.im (self.embed v) = 0
@ComplexGeometry.RealForm.re : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V
@ComplexGeometry.RealForm.re_I_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.re (Complex.I • self.embed v) = 0
@ComplexGeometry.RealForm.re_embed : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type u_2} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W)
  (v : V), self.re (self.embed v) = v
@ComplexGeometry.affineCuspGauge_holomorphic : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E) (d : E) (U : Set ℂ)
  (P : ℂ → E →L[ℂ] F),
  DifferentiableOn ℂ P U → DifferentiableOn ℂ (fun s => (P s) (ComplexGeometry.affineCuspPolynomial N d s)) U
@ComplexGeometry.affineCuspPolynomial : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℂ E] → (E →L[ℂ] E) → E → ℂ → E
ComplexGeometry.affineCuspPolynomial._proof_1 : (1 + 1).AtLeastTwo
/home/goblin/seats/stage6-complex-C3-4/scratch/N43ActualSuppliers.lean:15:8: warning: `ComplexGeometry.affineCuspPolynomial._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
@ComplexGeometry.affineCuspPolynomial_shift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (s : ℂ),
      ComplexGeometry.affineCuspPolynomial N d (s + 1) =
        ComplexGeometry.affineCuspPolynomial N d s + N (ComplexGeometry.affineCuspPolynomial N d s) + d
@ComplexGeometry.complexify : {V : Type u_2} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_3} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type u_1} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type u_3} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'
@ComplexGeometry.complexify_embed : ∀ {V : Type u_2} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type u_3} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type u_1} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type u_3} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (v : V), (ComplexGeometry.complexify R R' A) (R.embed v) = R'.embed (A v)
ComplexGeometry.logStripOpen : ℝ → TopologicalSpace.Opens ℂ
ComplexGeometry.logStripOpen._proof_1 : ∀ (Y : ℝ), IsOpen {b | Y < b.im}
/home/goblin/seats/stage6-complex-C3-4/scratch/N43ActualSuppliers.lean:20:8: warning: `ComplexGeometry.logStripOpen._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
@ComplexGeometry.restrictEmbed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type u_3} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] → ComplexGeometry.RealForm V W → (W →L[ℂ] F) →L[ℝ] V →L[ℝ] F
```

Twenty-seven boundaries are complete. C3-N11 is the sole current direct
return; 21 other nodes depend on it. All independent boundaries are complete.
Final standard, chain, audit, census, isolation and native-closure checks follow.


## Final verification — fourth seat, 2026-10-24

Model: GPT-6 (Codex), effort xhigh. Mathematical HEAD: `482b02d2`.
The ledger hash was rechecked unchanged:
`72b99b0e3feeef89aeeb582ff215ba65c8159d152c2ef7d263812aefb569cdcf`.
The nine new completed boundaries are:

| Boundary | Commit | Exact public outputs |
| --- | --- | ---: |
| C3-N09 | `f039ddea` | 5 |
| C3-N14 | `bebaa6a7` | 20 |
| C3-N15 | `1109dff1` | 20 |
| C3-N16 | `83590154` | 24 |
| C3-N17 | `017cabc0` | 8 |
| C3-N31 | `873565d7` | 14 |
| C3-N37 | `117502a5` | 30 |
| C3-N39 | `c6d0ad6a` | 42 |
| C3-N43 | `482b02d2` | 22 |

All 185 public output types match the frozen importing consumers, including
the amended explicit binders. Every boundary passed its focused build and
public axiom probe before its commit. New module registrations and probes
were appended to the root modules and audits. The 18 previously completed
boundaries remain intact, making 27 completed boundaries out of 49.

The sole current direct return is **C3-N11 → Stage 5** (`1fade022`), for the
missing general open-curve Runge / local ∂̄ / approximation suppliers
described above. Its 21 dependent boundaries are N18–N23, N26–N30, N33,
N35, N38, N40, N41, and N44–N48. Thus all 49 boundaries are accounted for;
no independent unfinished boundary remains. Historical N03/N06/N07/N43
returns were resolved by the frozen amendment and completed implementations.

### Standard checks

Every Lake invocation used the seat wrapper, `taskset -c 16-19`, and the
required `GIT_CONFIG_COUNT=1`, `GIT_CONFIG_KEY_0=safe.directory`,
`GIT_CONFIG_VALUE_0='*'` environment. Logs are under the seat scratch directory.

```text
lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9940 jobs).

lake.sh build Solution S6Shortcuts S6 Challenge
Build completed successfully (9653 jobs).

lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9897 jobs).

python3 scripts/lib_stock_census.py --check
stock declarations under Hopf/: 38
ratchet PASS: 38 <= baseline 1648

Lib import isolation: PASS (0 matches)
Shared import isolation: PASS (0 matches)
Center import isolation: PASS (0 matches)
New production modules: 9; forbidden proof terms: 0; FREE project-constant references: 0
Scope check: PASS; all changed files are the nine boundary modules, root registrations, audits and C3 reports
git diff --check: PASS
```

The standard build reports 885 axiom sets and the audit build reports 8,547;
all are contained in `[propext, Classical.choice, Quot.sound]`. There are no
error lines. The chain build's `sorry` warning is the pre-existing sanctioned
one in `Challenge.lean:42:8`, which is unchanged. These final checks cover
all nine new production modules. No shared package mutation occurred.

### Native-only closure checks

The required closure script was run on the completed main charged output:

```text
lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.ScalarLift Center.Native.Complex.scalarLift Shared.Proof.LCP
closure of Center.Native.Complex.scalarLift: 72353 constants, 0 from modules with prefix Shared.Proof.LCP

lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.ScalarLift Center.Native.Complex.scalarLift Hopf
closure of Center.Native.Complex.scalarLift: 72353 constants, 0 from modules with prefix Hopf
```

A supplementary traversal using the same constant-dependency procedure
checks the union of all 48 new charged public outputs (N14/N15/N17):

```text
Combined closure of 48 N14/N15/N17 outputs: 72881 constants, 0 from modules with prefix Shared.Proof.LCP
Combined closure of 48 N14/N15/N17 outputs: 72881 constants, 0 from modules with prefix Hopf
```

The final `PeriodPlane` target has not been constructed because it depends
on the returned N11 boundary. Its target-specific closure check remains due
at packet completion; the successful checks above do not claim that target
exists.

### Actual supplier signatures — final C1 helper certificate

A traversal of the new modules rooted at all 185 public outputs found the
following five consumed `ComplexManifold.*` helpers from landed C1. A fresh
probe importing only `Lib.Geometry.Complex.Atlas` checked all five at the
current HEAD (exit 0); the verbatim compiler types below supplement the
per-boundary supplier certificates and the historical C1 certificates.

```text
@ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace E M] {N : Type u_4} [inst_6 : TopologicalSpace N]
  [inst_7 : ChartedSpace F N] {n : WithTop ℕ∞} {D : Type u_5} [inst_8 : NormedAddCommGroup D] [inst_9 : NormedSpace ℂ D]
  {X : Type u_6} [inst_10 : TopologicalSpace X] [inst_11 : ChartedSpace D X] {φ : M → N} {g : N → X} {x : M},
  IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) n φ x →
    ContMDiffAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ D) n (g ∘ φ) x →
      ContMDiffAt (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ D) n g (φ x)
@ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace E M] {N : Type u_4} [inst_6 : TopologicalSpace N]
  [inst_7 : ChartedSpace F N] {n : WithTop ℕ∞} {D : Type u_5} [inst_8 : NormedAddCommGroup D] [inst_9 : NormedSpace ℂ D]
  {X : Type u_6} [inst_10 : TopologicalSpace X] [inst_11 : ChartedSpace D X] {φ : M → N} {g : X → M} {x : X},
  IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) n φ (g x) →
    ContinuousAt g x →
      ContMDiffAt (modelWithCornersSelf ℂ D) (modelWithCornersSelf ℂ F) n (φ ∘ g) x →
        ContMDiffAt (modelWithCornersSelf ℂ D) (modelWithCornersSelf ℂ E) n g x
@ComplexManifold.holomorphic_into_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : N → ↥U),
  ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 f ↔
    ContMDiff (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) 1 (Subtype.val ∘ f)
@ComplexManifold.holomorphic_on_open_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {N : Type u_4} [inst_7 : TopologicalSpace N]
  [inst_8 : ChartedSpace F N] (U : TopologicalSpace.Opens M) (f : M → N),
  ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f ↑U ↔
    ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 fun x => f ↑x
@ComplexManifold.open_inclusion : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  (U : TopologicalSpace.Opens M), IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 Subtype.val
```

### Handoff

Stage 5 must supply and freeze the missing general open-curve analytic
interfaces, or return their construction to the owning mathematical stages.
A fresh implementation seat should read this return and `PROGRESS.md`,
verify the newly frozen record and suppliers, resume at C3-N11, and then
continue at N18 in ledger order, skipping all 27 completed boundaries.
No new registered hypothesis was added, no supplier or forbidden directory
was edited, and nothing was pushed, merged, or rebased.

## Review fixes 2026-10-26

Fix seat: Claude Opus 5.5 (two consecutive agents; the second took over at item 8 after a usage
cut-off). Review: `/home/goblin/s6-notes/review/stage6-complex-C3-4-FABLE-REVIEW.md` (MERGEABLE WITH
FIXES). Base of the fixes `d92ce679`; last code commit `ee2e1020`. Contract: the 27 landed records,
byte-identical — every recorded public output keeps its name, statement, destination file and
visibility (type transcript below). No `sorry`/`axiom`/`opaque`/`native_decide`, no registered
hypothesis, no edit outside this worktree, nothing pushed or merged.

### Items

| # | Finding | Status | Commits |
|---|---|---|---|
| 1 | F12 dead declarations | done — 13 to `Unused/` | `d6610972` |
| 2 | F6, F13-import (F18 record only) | done — RealGauge: `PeriodPlane.Graph` → `PeriodChart` + `LinearCovariance`, `TranslationDefect` dropped; MeromorphicRoot: `SquareRoot` dropped | `452faff7` |
| 3 | F2, F3 duplicates | done — rotation-power copy reuses `triangle_rotation_powers`; `triangleAngleValue*` replaced by Mathlib `Real.Angle.toCircle`, `Circle.coe_*` | `b4abc144` |
| 4 | F1 wall avoidance | done — frontier argument, statement unchanged | `dc632aba` |
| 5 | F9, F16-naming, F22, F25, F27-typo, F5 | done (F9's double `r ∈ Ioo` is in the recorded `realGaugeDelta_smooth`: not touched, see "For the ledger") | `7b5fb3f3`, `83b6889b`, `a7302dd0` |
| 6 | F4, F27-privacy | done — 41 helpers private in TriangleGeometry, 107 in ModularTriangle (the five Prop instances stay public); later the five file-local cusp-exponential helpers of item 9 | `aacc4856`, `ee2e1020` |
| 7 | F11 N09 germ space | done — one generic `LocalGerm`/`GermSpace` in BranchedCover.lean; N08's recorded `LiftGerm`/`CompletedPullback`/… are its instances (types unchanged); the N09 copy is deleted | `3b5d4538` |
| 8 | F23/F26 strip compactification | done — one FREE module `Lib/Analysis/Complex/StripCompactification.lean` (`HalfStripStraightening`, `diskHomeomorph`, `diskHomeomorph_interior`; registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`, append-only); N16 and N14 each keep only their straightening map and fill the recorded triangle's `compactTriangle`/`interior` fields from it | `41e23680`, `a71f26f6`, `40cef578` |
| 9 | F24 FREE helpers in CHARGED files | done — 31 unrecorded FREE helpers moved to Lib (table below); ScalarLift 834 → 419 lines, Geometry 1471 → 1092 | `dcc74217`, `2686285d`, `bd84c53b`, `3740edc4`, `5dc71d74` |
| 10 | this section | done | — |

### Moved to `Unused/` (verbatim; ruling 2)

| Declaration | From | To |
|---|---|---|
| `completedPullbackSection_projection`, `completedPullbackSection_evaluation`, `completedPullbackEvaluation_continuous`, `completedPullbackBasicHomeomorph` | `Lib/Geometry/Complex/Surface/BranchedCover.lean` | `Unused/Geometry/Complex/Surface/BranchedCover.lean` |
| `completedPullbackBasic`, `completedPullbackBasic_isOpen`, `completedPullbackProjection_continuous`, `completedPullbackSection`, `completedPullbackSection_continuous` (replaced in Lib by the generic germ space, kept because the four above use them) | same | same |
| `extensionTorusMap_mk`, `residualFibreMap_mk` | `Lib/Geometry/Complex/FibreQuotient.lean` | `Unused/Geometry/Complex/FibreQuotient.lean` |
| `triangleFiniteRiemannMap_continuous`, `triangleClosedDiscHomeomorph_apply`, `triangleCornerRoot_norm_power`, and (item 5, F22) `triangleClosedDiscHomeomorph` | `Lib/Analysis/Complex/RiemannMapping/TriangleQuotient.lean` | `Unused/Analysis/Complex/RiemannMapping/TriangleQuotient.lean` |

15 declarations in three Unused modules (registered in `Unused.lean`). The four MeromorphicRoot
declarations moved in item 1 (`curveRootSection_projection`, `curveRootSection_evaluation`,
`curveRootProjection_isLocalHomeomorph`, `curveRootBasicHomeomorph`) were deleted with their
Unused module in item 7: they are the root-germ instances of the generic `germ*` lemmas.

### Deleted (ruling 1: replaced by Mathlib/Lib or by an identical sibling; branch-only helpers)

| Deleted | Replaced by |
|---|---|
| `triangleAngleValue`, `triangleAngleValue_coe`, `triangleAngleValue_add` (TriangleGeometry) | Mathlib `Real.Angle.toCircle`, `Real.Angle.toCircle_coe`, `Real.Angle.toCircle_add`, `Circle.coe_exp`, `Circle.coe_mul` |
| `triangleAngleValue_nsmul`, `triangleAngleValue_arg` | restated for `Real.Angle.toCircle` as private `angle_toCircle_nsmul`, `angle_toCircle_arg` |
| `curveMeromorphic_zeroGerm_clopen`, `curveRoot_equalGerm_clopen`, `curveRoot_eventuallyEq_iff`, `curveRoot_eq_of_germ` (MeromorphicRoot) | `curveMeromorphic_eventuallyEq_isClopen`, `curveLocalFunction_eventuallyEq_iff`, `curveMeromorphic_eq_of_eventuallyEq` (TriangleQuotient, next to `CurveMeromorphic`) |
| `triangle_sphere_three_point_rigidity`, `triangle_unit_crossRatio_reflection`, `triangle_sphere_entire_coordinate`, `triangle_entire_reciprocal_rigidity`, `triangle_entire_leftInverse_deriv_ne_zero` (TriangleQuotient) | `RiemannSphere.three_point_rigidity`, `RiemannSphere.MobiusCircle.crossRatio_inv_conj`, `RiemannSphere.exists_entire_of_map_infty`, `ComplexGeometry.entire_eq_id_of_reciprocal`, `ComplexGeometry.entire_deriv_ne_zero_of_leftInverse` (Mobius.lean) |
| `triangle_closedDisc_puncturedBall_preconnected`, `triangle_disc_height_tendsto`, `triangle_power_germ_order`, `triangle_simple_zero_factor` | renamed `closedUnitDisc_puncturedBall_preconnected`, `closedUnitDisc_tendsto_atTop_of_compact_levels`, `analyticOrderAt_comp_pow_of_deriv_ne_zero`, `simple_zero_eq_mul_unit` |
| N09 germ space: `CurveRootGerm`, `curveRootTopology`, `curveRootProjection`, `curveRootBasic`, `curveRootBasic_isOpen`, `curveRootEvaluation`, `curveRootEvaluation_germ`, `curveRootProjection_continuous`, `curveRootProjection_injOn_basic`, `curveRootProjection_isOpenMap`, `curveRootSection`, `curveRootSection_continuous`, `curveRootSection_eq`, `curveRoot_evenlyCovered_of_branches` (14) and the 4 Unused root-germ lemmas | generic `LocalGerm`, `GermSpace`, `germSpaceTopology`, `germProjection`, `germBasic(_isOpen)`, `germEvaluation(_germ)`, `germProjection_{continuous,injOn_basic,isOpenMap,isLocalHomeomorph}`, `germSection(_continuous,_eq)`, `germ_evenlyCovered_of_branches` (BranchedCover), instantiated with `rootNFOn`/`rootPowerOn` |
| N08: `completedPullbackProjection_injOn_basic`, `completedPullbackProjection_isOpenMap`, `completedPullbackSection_eq`, `completedPullback_evenlyCovered_of_branches` | the same generic `germ*` lemmas, instantiated with `liftHolOn`/`liftOverOn` |
| ModularTriangle (private): the 35-declaration strip-to-disc pipeline `modularTrianglePack*`, `modularTriangleUnpack*`, `modularClosedTriangle*`, `modularCompactTriangle*`, `modularTriangleFiniteInclusion*`, `modularTriangleCompactHomeomorph*`, `modularTriangleDisk*`, `modularTriangleChamber_noncompact`, `modularStrip_continuous` | `HalfStripStraightening` (StripCompactification.lean) through the private `modularHalfStrip` |
| Geometry (N14): the 34-declaration copy `nativeTrianglePack*`, `nativeTriangleUnpack*`, `nativeClosedTriangle*`, `nativeCompactTriangle*`, `nativeTriangleFiniteInclusion*`, `nativeTriangleCompactHomeomorph*`, `nativeTriangleDisk*`, `nativeTriangleChamber_noncompact` | `HalfStripStraightening` through `nativeHalfStrip` |
| ModularTriangle (private): `modularAxisReflection`, `_involution`, `_re`, `_norm` | the identical `upperAxisReflection`, `_involution`, `_re`, `_norm` (TriangleGeometry) |

### Moved FREE helpers (item 9; unrecorded, ruling 4)

| Old name (file) | New name (file) |
|---|---|
| `triangleMultiplicity_action`, `triangleRealSection`, `_continuous`, `_value`, `_endpoints` (ScalarLift) | same names, `ComplexGeometry` (TriangleQuotient) |
| `scalarCurveMultiplicity_comp` (ScalarLift) | `curveMultiplicity_comp` (BranchedCover) |
| `scalarLift_leading_character` (ScalarLift) | `deriv_eq_deriv_pow_of_intertwining` (BranchedCover) |
| `modularCoordinate_elliptic_orders`, `modularRealSection`, `_value`, `_endpoints` (ScalarLift) | same names (ModularTriangle) |
| `scalarLift_ambient_analytic`, `scalarLift_lower_holomorphic` (ScalarLift, stated for `baseAtlas`) | `lowerValued_ambient_analytic`, `hol_lowerHalfPlane_of_im_neg` (ModularTriangle, stated for `upperAtlas`) |
| `scalarLift_first_stabilizer_cases`, `scalarLift_second_stabilizer_cases`, `scalarLift_lowerFirst_sq`, `scalarLift_lowerFirst_sq_deriv`, `scalarLift_two_fixed_points`, `scalarLift_first_fixed`, `scalarLift_second_fixed` (ScalarLift) | `modularFirstPoint_stabilizer_cases`, `modularSecondPoint_stabilizer_cases`, `modularFirstElement_sq_apply`, `modularFirstElement_sq_deriv_im_neg`, `modularLower_eq_one_of_fixed`, `modularFirstPoint_unique_fixed`, `modularSecondPoint_unique_fixed` (ModularTriangle) |
| `scalarCuspExponential`, `_periodic`, `_mdifferentiable`, `_bounded`, `_germ`, `scalarCuspMap_expansion` (ScalarLift, about `scalarCuspMap`) | private `translationExponential`, `_periodic`, `_mdifferentiable`, `_bounded`, `_germ` and public `translation_selfMap_expansion` (ModularTriangle): stated for every holomorphic `F : ℍ → ℍ` with `F (T • s) = F s + 1`; `scalarLift_cusp` applies it to `scalarCuspMap` |
| `native_re_ne_zero_dense` (Geometry) | `upperHalfPlane_re_ne_zero_dense` (TriangleGeometry) |
| `nativeAxisReflection` (Geometry) | `upperAxisReflection` (TriangleGeometry) |
| `nativeDoubleHomeomorph`, `_biholomorphic` (Geometry) | `upperDoubleHomeomorph`, `_biholomorphic` (TriangleGeometry) |
| `nativeFirst_character` (Marking) | `exp_two_pi_mul_I_div_three` (TriangleGeometry) |

Counts: 31 moved in item 9; 15 to `Unused/`; 98 deleted as replaced (3 angle values, 4
identity-theorem copies, 14 N09 germ-space copies, 4 N08 covering lemmas, 35 modular and 34 native
compactification helpers, 4 modular axis-reflection declarations) plus the 4 Unused root-germ
duplicates; 15 renamed or moved in items 3 and 5 (2 angle lemmas restated, 5 generic lemmas moved to
Mobius.lean, 4 renamed in TriangleQuotient, `constantAffineMk_eq_iff` and `extensionAffine`,
`_one`, `_mul` moved to `Lib/Geometry/Complex/Affine/Quotient.lean`). No recorded output was moved,
renamed or deleted.

### Final checks (head after the code commits `ee2e1020`; this section is documentation only)

- `lake.sh build Lib Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit`: green; 6730 `#print axioms`
  lines of the two audits all within `[propext, Classical.choice, Quot.sound]`. `W4W1.NativeCircuit` green.
- `#print axioms` of the 362 landed outputs of the 14 reviewed nodes: all within
  `[propext, Classical.choice, Quot.sound]`.
- Type transcript (`#check` of the 362 outputs) against the oracle
  `/home/goblin/seats/review-freeze-complex-C3-returns/scratch/C3_Review_Consumer.log`, modulo
  whitespace: 362 equal, 0 different, 0 missing.
- Closure `scalarLift`: 72316 constants (72353 before), 0 `Shared.Proof.LCP`, 0 `Hopf`. The decrease
  by 37 is the deduplication: N14 and N16 now share one compactification pipeline and one axis
  reflection, and N08's covering lemmas are the generic germ-space lemmas that N09 also uses.
- Closure `Center.Native.mathoverflow_1973_of_native` (`W4W1.NativeCircuit`): 103200 constants,
  0 `Shared.Proof.LCP`, 0 `Hopf` (unchanged).

### For the ledger (next amendment; nothing here changes a recorded type)

Import fields:
- N43 `Lib/Geometry/Complex/Cusp/RealGauge.lean` (F6): now `Lib.Geometry.Complex.PeriodChart`,
  `Lib.Geometry.Complex.LinearCovariance`, `Lib.Geometry.Complex.Cusp.AffineGauge`
  (`PeriodPlane.Graph` and `Lib.Topology.MappingTorus.TranslationDefect` dropped).
- N09 `Lib/Geometry/Complex/Surface/MeromorphicRoot.lean` (F13): `Lib.Analysis.Complex.SquareRoot` dropped.
- N07 `TriangleQuotient.lean` (F18): add `Lib.Analysis.Complex.RiemannMapping.DiscCompactification`
  (unchanged, record only).
- N14 `Center/Native/Complex/Geometry.lean` and N16 `ModularTriangle.lean` (F23): both add
  `Lib.Analysis.Complex.StripCompactification` (new FREE module, unrecorded).

Recorded outputs that are duplicates or carry a redundant hypothesis (kept byte-identical):
- F9: `realGaugeDelta_smooth` (N43) quantifies `r ∈ Set.Ioo a b` twice — amendment candidate.
- F11/F23: no recorded output duplicates another one; N08's recorded `LiftGerm`, `CompletedPullback`,
  `completedPullbackProjection`, `completedPullbackEvaluation`, `completedPullbackTopology` are kept
  verbatim (now definitionally instances of the generic germ space).

Unrecorded helpers consumed by another file (F4/F20; ruling (f)/4 — register at the next amendment).
Found by a name search over `Lib/` and `Center/` outside the defining file:

| Helper | Defined in | Consumed in |
|---|---|---|
| `upperHalfPlane_re_ne_zero_dense` | RM/TriangleGeometry.lean | CNC/Geometry.lean |
| `upperAxisReflection` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean, CNC/Geometry.lean |
| `upperAxisReflection_involution` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean |
| `upperAxisReflection_re` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean |
| `upperAxisReflection_norm` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean |
| `upperDoubleHomeomorph` | RM/TriangleGeometry.lean | CNC/Geometry.lean |
| `upperDoubleHomeomorph_biholomorphic` | RM/TriangleGeometry.lean | CNC/Geometry.lean |
| `exp_two_pi_mul_I_div_three` | RM/TriangleGeometry.lean | CNC/ScalarLift.lean, CNC/Marking.lean |
| `triangleCornerCoordinate_denominator_ne` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleCornerCoordinate_center` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean, RM/TriangleQuotient.lean |
| `triangleCornerCoordinate_injective` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean, RM/TriangleQuotient.lean |
| `triangleCornerCoordinate_continuous` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean, RM/TriangleQuotient.lean |
| `triangleDiscInverse` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleDiscInverse_im_pos` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleDiscInverse_coordinate` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleCoordinate_discInverse` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleCornerCoordinate_factor` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_reflection_fixed_iff_real` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_reflection_positive_coordinate` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_unit_mul_conj` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_reflection_rotated_coordinate` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean, RM/TriangleQuotient.lean |
| `triangle_rotation_powers` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_rotation_order` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_vertex_properties` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean, RM/TriangleQuotient.lean |
| `triangle_reflection_avoiding_disc` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_chamber_contains_connected` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleCornerCoordinate_isOpenMap` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean |
| `triangleCornerCoordinate_range` | RM/TriangleGeometry.lean | LGC/Uniformization/ModularTriangle.lean |
| `triangle_wedge_preconnected` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_polar_im` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangle_polar_norm` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `triangleOrbit_smul` | RM/TriangleGeometry.lean | RM/TriangleQuotient.lean |
| `curveMeromorphicOrder_top_iff` | RM/TriangleQuotient.lean | LGC/Surface/MeromorphicRoot.lean |
| `curveLocalFunction_eventuallyEq_iff` | RM/TriangleQuotient.lean | LGC/Surface/MeromorphicRoot.lean |
| `curveMeromorphic_eq_of_eventuallyEq` | RM/TriangleQuotient.lean | LGC/Surface/MeromorphicRoot.lean |
| `triangleCornerRoot` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean |
| `triangleCornerRoot_pow` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean |
| `trianglePlaneLift_smul` | RM/TriangleQuotient.lean | CNC/ScalarLift.lean |
| `triangleCornerCoordinate_mdifferentiable` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean |
| `trianglePlaneLift_boundary_germ` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean |
| `trianglePlaneHomeomorph` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean |
| `triangleCoordinate_eq` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean, CNC/ScalarLift.lean |
| `trianglePlaneLift_vertex_values` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean, CNC/ScalarLift.lean |
| `triangleMultiplicity_action` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean, CNC/ScalarLift.lean |
| `triangleRealSection` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean, CNC/ScalarLift.lean |
| `triangleRealSection_continuous` | RM/TriangleQuotient.lean | CNC/ScalarLift.lean |
| `triangleRealSection_value` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean, CNC/ScalarLift.lean |
| `triangleRealSection_endpoints` | RM/TriangleQuotient.lean | LGC/Uniformization/ModularTriangle.lean, CNC/ScalarLift.lean |
| `LocalGerm` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `GermSpace` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `germProjection` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `germEvaluation` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `germEvaluation_germ` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `germBasic` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `germBasic_isOpen` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `germ_evenlyCovered_of_branches` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `liftGerm_analytic_unit_log` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean, LGC/Uniformization/ModularTriangle.lean |
| `liftGerm_log_root` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `liftGerm_equal_powers` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `liftGerm_curve_inverse` | LGC/Surface/BranchedCover.lean | LGC/Uniformization/ModularTriangle.lean |
| `liftGerm_chart_symm_zero` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `liftGerm_contDiffAt_analytic` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `liftGerm_preferred_transition` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `curveMultiplicity_comp` | LGC/Surface/BranchedCover.lean | CNC/ScalarLift.lean |
| `deriv_eq_deriv_pow_of_intertwining` | LGC/Surface/BranchedCover.lean | CNC/ScalarLift.lean |
| `liftGerm_root_germ_injective` | LGC/Surface/BranchedCover.lean | LGC/Surface/MeromorphicRoot.lean |
| `completedPullback_based_lift_of_covering` | LGC/Surface/BranchedCover.lean | CNC/ScalarLift.lean |
| `completedPullback_covering_surjective` | LGC/Surface/BranchedCover.lean | CNC/ScalarLift.lean |
| `nativeSideReflection` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeSideReflection_coe` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeVertices_fixed` | CNC/Geometry.lean | CNC/ScalarLift.lean, CNC/Marking.lean |
| `nativeTriangleCusp` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeTriangleCusp_biholomorphic` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeTriangleCusp_shift` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeTriangleCusp_precisely_invariant` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeTriangle_strip_width` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeTriangleCusp_strip` | CNC/Geometry.lean | CNC/Marking.lean |
| `nativeFirstMobius_deriv` | CNC/Marking.lean | CNC/ScalarLift.lean |
| `nativeSecondMobius_deriv` | CNC/Marking.lean | CNC/ScalarLift.lean |
| `lowerAtlas_curveMultiplicity` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `lower_one_sub_ne_zero` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularLower_biholomorphic` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularCoordinate_invariant` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularCoordinate_orbit` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularCoordinate_covering` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularCoordinate_elliptic_orders` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularRealSection` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularRealSection_value` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularRealSection_endpoints` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `lowerValued_ambient_analytic` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularFirstPoint_stabilizer_cases` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularSecondPoint_stabilizer_cases` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularFirstElement_sq_apply` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularFirstElement_sq_deriv_im_neg` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularLower_eq_one_of_fixed` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularFirstPoint_unique_fixed` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `modularSecondPoint_unique_fixed` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `hol_lowerHalfPlane_of_im_neg` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `translation_selfMap_expansion` | LGC/Uniformization/ModularTriangle.lean | CNC/ScalarLift.lean |
| `HalfStripStraightening` | Lib/Analysis/Complex/StripCompactification.lean | LGC/Uniformization/ModularTriangle.lean, CNC/Geometry.lean |
| `diskHomeomorph` | Lib/Analysis/Complex/StripCompactification.lean | LGC/Uniformization/ModularTriangle.lean, CNC/Geometry.lean |
| `diskHomeomorph_interior` | Lib/Analysis/Complex/StripCompactification.lean | LGC/Uniformization/ModularTriangle.lean, CNC/Geometry.lean |
| `RiemannSphere.MobiusCircle.crossRatio_inv_conj` | Lib/Analysis/Complex/Mobius.lean | RM/TriangleQuotient.lean |
| `RiemannSphere.three_point_rigidity` | Lib/Analysis/Complex/Mobius.lean | RM/TriangleQuotient.lean |
| `extensionAffine` | LGC/Affine/Quotient.lean | LGC/FibreQuotient.lean |
| `extensionAffine_one` | LGC/Affine/Quotient.lean | LGC/FibreQuotient.lean |
| `extensionAffine_mul` | LGC/Affine/Quotient.lean | LGC/FibreQuotient.lean |
| `constantAffineMk_eq_iff` | LGC/Affine/Quotient.lean | LGC/FibreQuotient.lean |

Amendment candidates from the review, verbatim:

- **F7 (NOTE → Stage 5)** `Lib/Geometry/Complex/FibreQuotient.lean:27,30`: structure fields `injective : Function.Injective translations` and the forward direction of `base_kernel` are never used (only `(K.base_kernel _).2` at line 188). The consumer N14 proves them for nothing. Amend at Stage 5: drop `injective`, replace `base_kernel` by the one-sided `translation_base`.
- **F8 (NOTE, frozen representation)** `FlatSections.lean:504-630`: `FlatGrassmannAssociated` has no topology/atlas; `FlatHolomorphicPlaneSection` defines holomorphy by upstairs frames and `flatPlaneSectionEquiv` is set-theoretic bookkeeping. The seven instance binders on `flatPlaneSectionEquiv` (610-612) are unused in the body. Consistent with the ledger body, so not a Stage-6 defect; see §6 proposal 2.
- **F14 (NOTE → Stage 5)** `BranchedCover.lean:1264-1307`: `include hf hD hDd divides` threads `hD`, `hDd` and `[T2Space Y] [T2Space Z] [SecondCountableTopology X/Y/Z] [ConnectedSpace X/Y/Z]` into `completedPullback_unbranched`, `completedPullback_regular_fibre`, `branchedCover_unique_based_lift` although the bodies use only `hf`, `divides` and `T2Space X` (`divides` already forces D closed and discrete). Consumers N16/N17 prove discreteness of f⁻¹(Σ) for nothing. Ledger-level weakening possible; see §6.
- **F21 (NOTE, frozen)** `curveMeromorphicOrder_chart` (73) carries `hf : CurveMeromorphic a f` that its proof never uses (Mathlib `meromorphicOrderAt_comp_of_deriv_ne_zero` needs only analyticity and `deriv ≠ 0`). `curveMultiplicity` is defined through the chosen charts with no chart-independence lemma recorded or proved (for `triangleCoordinate_orders` only standard charts occur; `triangleMultiplicity_upper` 2430 is `rfl`) — consumers that change charts will need one.

### For the owner (review §6, ranks 2–9; no decision taken here)

- Rank 2 (one FREE strip-to-disc compactification for N14/N16): implemented as item 8 (code-level, no ledger change).
- Rank 3 (one generic germ space for N08/N09): implemented as item 7 (code-level, no ledger change).
- Rank 4: delete the Grassmann-quotient half of N03 (`FlatGrassmannAssociated` … `flatPlaneSectionEquiv`) — ledger amendment.
- Rank 5: weaken N08's lifting theorems to the hypotheses the proofs use (drop `hD`, `hDd`, the extra T2/second-countable/connected binders) — ledger amendment.
- Rank 6: shrink `ExactLatticeExtension` (drop `injective`, one-sided `translation_base`) — ledger amendment.
- Rank 7: wall avoidance from the boundary equality — implemented as item 4 (the P009a sentence is a textbook edit).
- Rank 8: drop the sphere-level outputs of N07 (`triangleCompactAtlas`, `triangleSphereCoordinate*`) — ledger amendment.
- Rank 9: rewrite three textbook sentences (P011a ×2, P011b) to the Lean routes — textbook only.


## Resumed 2026-10-26 (fifth seat, ledger 33a44f16…)

Model: GPT-6 (Codex), effort xhigh. One agent, branch `seat/stage6-complex-C3-5`.
Before editing, verified HEAD `dda1dd64cba88bc2cadc041df5a34dd40a0f4d3d`.
Verified SHA-256 values:

- Ledger: `33a44f16799ceb9ecb0168282ef1ba13e39bb803bccc2b2a042d17b3b11bedea`.
- Textbook: `006cd906e62e6ea60a68d92518657e5e5cb8c60fc4c80ff63443c815363056df`.
- Decomposition: `93bb6793c05c7ef29ebbe465fc67c54b749321778e84d977b98cfa7d606d8951`.

Read the collaboration protocol, binding Stage 6/7 and exact handoff, SEAT.md, both
2026-10-26 amendment receipts including the freeze correction, and the final independent GO.
The 27 landed boundaries and previous receipt sections are preserved. The historical N11
return is superseded by the restricted frozen contract. Scratch is
`/home/goblin/seats/stage6-complex-C3-5/scratch/`, under the overriding standing seat rule.
`SEAT.md` is untracked at the supplied HEAD and will not be committed.

## C3-N50 — Compactification from a half-strip, 2026-10-26

Commit: `fcd70815`, `Compactify a chamber from its closed half-strip chart`.
Output: `ComplexGeometry.ReflectedTriangle.compactTriangleOfHalfStrip` in the recorded
`TriangleGeometry.lean` namespace and legacy visibility. The complete written signature
is copied from N50 and checked by an independent importing `example` with the exact type.
The bounded-coordinate and one-point proof is adapted from the landed strip proof to the
closure-only input, with local proof steps and no new public representation. The existing
Euclidean triangle geometry is reused. Existing stronger strip adapters remain until N14/N16
reconciliation; their obsolete proof blocks will be archived verbatim there.

Focused check (guarded wrapper, taskset 16–19, safe-directory environment):
`build Lib.Analysis.Complex.RiemannMapping.TriangleGeometry` →
`Build completed successfully (8719 jobs).`
Separate consumer `env lean .../scratch/N50Consumer.lean`: exit 0.
Axiom line: `[propext, Classical.choice, Quot.sound]`.
The destination is already registered in `Lib.lean`; its output probe is appended to
`Lib/AxiomAudit.lean`. No return and no registered hypothesis.

### Actual supplier signatures — N50 landed-head geometry

The following actual-HEAD helpers from the landed FREE strip module are certified under
coordinator ruling (f). Its source was unchanged for this check.

```text
'ComplexGeometry.ReflectedTriangle.compactTriangleOfHalfStrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle : Set.{0} ℂ
ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle_compact : IsCompact.{0}
  ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle
ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle_interior : Eq.{1}
  (interior.{0} ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle)
  (Set.ofPred.{0} fun w => LT.lt.{0} 0 w.re ∧ LT.lt.{0} w.re w.im ∧ LT.lt.{0} w.im 1)
ComplexGeometry.HalfStripStraightening.closedEuclideanTriangleDisk : Homeomorph.{0, 0} ℂ ℂ
ComplexGeometry.HalfStripStraightening.closedEuclideanTriangleDisk_image : Eq.{1}
  (Set.image.{0, 0} (⇑ComplexGeometry.HalfStripStraightening.closedEuclideanTriangleDisk)
    ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle)
  (Metric.closedBall.{0} 0 1)
ComplexGeometry.HalfStripStraightening.closedEuclideanTriangleDisk_interior : Eq.{1}
  (Set.image.{0, 0} (⇑ComplexGeometry.HalfStripStraightening.closedEuclideanTriangleDisk)
    (interior.{0} ComplexGeometry.HalfStripStraightening.closedEuclideanTriangle))
  (Metric.ball.{0} 0 1)
```

## C3-N51 — Étale space of local germs, 2026-10-26

Commit: `c8e511fa`, `Construct the etale space of locally admissible germs`.
Exact public outputs:

```text
GermSpace
GermSpace.Total
GermSpace.projection
GermSpace.evaluation
GermSpace.topology
GermSpace.basic
GermSpace.sectionOf
GermSpace.evaluation_germ
GermSpace.basic_isOpen
GermSpace.sectionOf_continuous
GermSpace.projection_continuous
GermSpace.projection_injOn_basic
GermSpace.projection_isOpenMap
GermSpace.projection_isLocalHomeomorph
GermSpace.evenlyCovered_of_branches
```

All 15 outputs in N51 are implemented in `Lib/Topology/GermSpace.lean`, root
`GermSpace` and namespace `GermSpace`, with the exact frozen representation bodies.
The two-predicate proof already landed in BranchedCover is specialized to the single
restriction-stable predicate. The equal-germ-locus and section-identity details are private.
The old generic block stays available until both N08 and N09 are rewired, then moves
verbatim to `Unused/` with its surviving archive consumers.

Focused check: `build Lib.Topology.GermSpace` →
`Build completed successfully (1145 jobs).`
Separate importing consumer `env lean .../scratch/N51Consumer.lean`: exit 0.
The consumer reproduces the frozen declaration block, proves each recorded theorem by
its production constant, and checks all seven definition/instance representations by
function equality (`rfl`). Every definition's binders were also compared textually.
All 15 `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`.
Registered by append-only additions to `Lib.lean` and `Lib/AxiomAudit.lean`.
No return; no new registered hypothesis.

## C3-N08 — Single-predicate germ-space reconciliation, 2026-10-26

Commit: `c2e3d6a0`, `Use local-predicate germs for completed branched pullbacks`.
All 36 retained outputs keep their written signatures, section binders, public visibility
and displayed representation bodies. `completedPullbackEvaluation_germ`, projection local
homeomorphy, both branch trivializations, and the section arguments use N51. A private
topology equality reassociates the generating-set conjunction. Explicit topology arguments
are used where inferred instances would select the generic presentation.

The retired `completedPullback_distinct_branches` proof-bearing block and its full section
context moved verbatim to `Unused/Geometry/Complex/Surface/BranchedCover.lean`. Its active
axiom line moved to that archive, following the amendment's specific archival instruction.
The old two-predicate generic block remains only until N09's next boundary, to preserve a
green consumer between commits.

Focused check: `build Lib.Geometry.Complex.Surface.BranchedCover` →
`Build completed successfully (8733 jobs).`
Independent consumer `env lean .../scratch/N08Consumer.lean`: exit 0, all 36 output
checks and axiom probes; the four retained theorem types are reproduced literally from
the frozen record. All axiom sets are subsets of `[propext, Classical.choice, Quot.sound]`.
Archive check: `env lean Unused/Geometry/Complex/Surface/BranchedCover.lean` → exit 0;
retired output's axiom line is `[propext, Classical.choice, Quot.sound]`.
Source comparison confirms every retained definition/structure body and binder unchanged.
No return and no new registered hypothesis.

## C3-N09 — Meromorphic roots through the generic germ space, 2026-10-26

Commit: `537658d7`, `Use the etale germ space for meromorphic roots`.
All five mathematical outputs retain their exact frozen types. The root carrier is
`GermSpace.Total` for the conjunction of normal-form meromorphy and the power equation;
local branch classification, evaluation, and the covering use N51. The analytic root
arguments are unchanged. The recorded explicit imports are present.

With both concrete consumers rewired, the complete old 17-declaration two-predicate block
was moved verbatim from BranchedCover to `Unused/Topology/GermSpace.lean`, including
its original context. The existing Unused BranchedCover imports that archive so its
old proofs stay verbatim. No production file imports `Unused/`.

Focused check: `build Lib.Geometry.Complex.Surface.MeromorphicRoot` →
`Build completed successfully (8735 jobs).`
Archive check: `build Unused.Topology.GermSpace Unused.Geometry.Complex.Surface.BranchedCover`
→ `Build completed successfully (8735 jobs).`
Independent importing consumer `env lean .../scratch/N09Consumer.lean`: exit 0.
All five theorem types are copied literally from the record and inhabited by the
production constants; every public axiom set is `[propext, Classical.choice, Quot.sound]`.
The first redirected consumer run left an empty log; the independently repeated
consumer run above produced the complete five type/axiom lines and exited 0.
No return and no registered hypothesis.

## C3-N14 — Native triangle from the closure chart, 2026-10-26

Commit: `886adfc5`, `Compactify the native triangle through its strip chart`.
All 20 public outputs and their section context are unchanged. A private existence lemma
applies N50 to `stripAngle` restricted to the chamber closure; its chosen homeomorphism
and interior equivalence fill the original two fields of `nativeTriangle`. The inverse
and embedding calculation remain live. The obsolete `nativeHalfStrip` adapter was moved
verbatim to `Unused/Center/Native/Complex/Geometry.lean`.

The amendment's older 34-name native packing list is already absent at the supplied merged
HEAD: the hygiene commits had consolidated it into the shared strip module. No deleted
historical helpers were recreated. The remaining shared stronger proof will be archived
after N16 removes its final production consumer.

Focused and archive check: `build Center.Native.Complex.Geometry Unused.Center.Native.Complex.Geometry`
→ `Build completed successfully (9062 jobs).`
Independent consumer `env lean .../scratch/N14Consumer.lean`: exit 0; all 20 names
visible, all public axiom sets within `[propext, Classical.choice, Quot.sound]`.
All retained public declaration headers compare byte for byte with the landed boundary.
No return; no new registered hypothesis.

### Actual supplier signatures — N14 closure-chart witnesses

These are the actual current-HEAD types, including the already certified native strip inputs:

```text
Center.Native.Complex.nativeTriangleChamber_closure : closure ↑Center.Native.Complex.nativeTriangleChamber =
  Center.Native.halfTile
Center.Native.Complex.nativeStripAngle_embedding : Topology.IsEmbedding Center.Native.stripAngle
Center.Native.mem_halfTile_iff_stripAngle : ∀ (z : UpperHalfPlane),
  z ∈ Center.Native.halfTile ↔
    0 ≤ (Center.Native.stripAngle z).re ∧
      (Center.Native.stripAngle z).re ≤ Real.pi ∧ 0 ≤ (Center.Native.stripAngle z).im
Center.Native.exists_stripAngle_eq : ∀ (ξ : ℂ),
  0 ≤ ξ.re → ξ.re ≤ Real.pi → 0 ≤ ξ.im → ∃ z ∈ Center.Native.halfTile, Center.Native.stripAngle z = ξ
Center.Native.Complex.nativeTriangleChamber_stripAngle : ∀ (z : UpperHalfPlane),
  z ∈ Center.Native.Complex.nativeTriangleChamber ↔
    0 < (Center.Native.stripAngle z).re ∧
      (Center.Native.stripAngle z).re < Real.pi ∧ 0 < (Center.Native.stripAngle z).im
```

## C3-N16 — Modular triangle through the common compactification, 2026-10-26

Commit: `f22ae80f`, `Compactify the modular triangle through a rescaled strip`.
All 24 retained public declaration headers and recorded representations are unchanged.
A private real-coordinate rescaling homeomorphism carries the width-one modular strip
to width π, leaving the imaginary coordinate fixed. N50's chosen homeomorphism and
interior equivalence fill the two original triangle fields.

The obsolete private `modularHalfStrip` adapter and the exact private context its proof
requires are archived in `Unused/Geometry/Complex/Uniformization/ModularHalfStrip.lean`.
The shared stronger global-map structure and its entire compactification proof move
verbatim to `Unused/Analysis/Complex/StripCompactification.lean`. The ten independent
Euclidean-triangle declarations remain verbatim in the live StripCompactification module
and continue supplying N50. The old three-output audit entries move to the archive.
The native adapter archive imports that same preserved stronger construction. The older
34-name modular packing list was already absent at the supplied merged HEAD.

Focused check: `build Lib.Geometry.Complex.Uniformization.ModularTriangle` →
`Build completed successfully (8734 jobs).`
Archive check: `build Unused.Analysis.Complex.StripCompactification
Unused.Geometry.Complex.Uniformization.ModularHalfStrip Unused.Center.Native.Complex.Geometry`
→ `Build completed successfully (9067 jobs).`
Independent consumer `env lean .../scratch/N16Consumer.lean`: exit 0; all 24 names
visible, all public axiom sets within `[propext, Classical.choice, Quot.sound]`.
The archive axiom probes have the same permitted set. Textual header/representation and
verbatim block comparisons pass. No production import reaches `Unused/`.
No return and no new registered hypothesis.

## C3-N17 — Scalar-lift metadata reconciliation, 2026-10-26

Commit: `957e95bb`, `Marked scalar lifts over the compactified triangles`.
No source or public type changes: the amendment removes only the retired N08 dependency
from its ledger inventory. The actual scalar-lift source never consumed that declaration.
All eight outputs are rechecked against the reconciled native/modular compactifications
and completed pullback.

Focused check: `build Center.Native.Complex.ScalarLift` →
`Build completed successfully (9066 jobs).`
Separate consumer `env lean .../scratch/N17Consumer.lean`: exit 0. All eight output
names are visible; all five theorem signatures are copied from the frozen record
and inhabited by the actual constants. Every public axiom set is within
`[propext, Classical.choice, Quot.sound]`. ScalarLift.lean is byte-identical to the
supplied resumed HEAD. No return and no registered hypothesis.

The N50/N51 additions and N08/N09/N14/N16/N17 reconciliation are complete.
The remaining 22 boundaries begin at restricted N11.

### Actual supplier signatures — N11 analytic and sphere inputs

Read-only probe `env lean .../scratch/N11Suppliers.lean`: exit 0. The following
are the actual HEAD types before implementation of the restricted N11 boundary.

```text
@HolomorphicCousin.exists_normalized_holomorphic_cocycle_solution.{u_1} : ∀ {ι : Type u_1} {U : ι → Set.{0} ℂ},
  (∀ (i : ι), IsOpen.{0} (U i)) →
    (∀ (z : ℂ), ∃ i, Membership.mem.{0, 0} (U i) z) →
      ∀ {h : ι → ι → ℂ → ℂ},
        (∀ (i j : ι), AnalyticOnNhd.{0, 0, 0} ℂ (h i j) (Inter.inter.{0} (U i) (U j))) →
          (∀ (i j k : ι) (z : ℂ),
              Membership.mem.{0, 0} (U i) z →
                Membership.mem.{0, 0} (U j) z →
                  Membership.mem.{0, 0} (U k) z → Eq.{1} (HAdd.hAdd.{0, 0, 0} (h i j z) (h j k z)) (h i k z)) →
            ∀ (i₀ : ι) {R : ℝ},
              LT.lt.{0} 0 R →
                compl.{0} (Metric.ball.{0} 0 R) ⊆ U i₀ →
                  Nonempty.{u_1 + 1} (HolomorphicCousin.NormalizedCocycleSolution.{u_1} U h i₀ R)
@HolomorphicCousin.exists_negativeOne_holomorphic_cocycle_solution.{u_1} : ∀ {ι : Type u_1} {U : ι → Set.{0} ℂ},
  (∀ (i : ι), IsOpen.{0} (U i)) →
    (∀ (z : ℂ), ∃ i, Membership.mem.{0, 0} (U i) z) →
      ∀ {h : ι → ι → ℂ → ℂ},
        (∀ (i j : ι), AnalyticOnNhd.{0, 0, 0} ℂ (h i j) (Inter.inter.{0} (U i) (U j))) →
          (∀ (i j k : ι) (z : ℂ),
              Membership.mem.{0, 0} (U i) z →
                Membership.mem.{0, 0} (U j) z →
                  Membership.mem.{0, 0} (U k) z → Eq.{1} (HAdd.hAdd.{0, 0, 0} (h i j z) (h j k z)) (h i k z)) →
            ∀ (i₀ : ι) {R : ℝ},
              LT.lt.{0} 0 R →
                compl.{0} (Metric.ball.{0} 0 R) ⊆ U i₀ →
                  Nonempty.{u_1 + 1} (HolomorphicCousin.NegativeOneCocycleSolution.{u_1} U h i₀ R)
@HolomorphicCousin.NormalizedCocycleSolution.negativeOne.{u_1} : {ι : Type u_1} →
  {U : ι → Set.{0} ℂ} →
    {h : ι → ι → ℂ → ℂ} →
      {i₀ : ι} →
        {R : ℝ} →
          LT.lt.{0} 0 R →
            HolomorphicCousin.NormalizedCocycleSolution.{u_1} U h i₀ R →
              HolomorphicCousin.NegativeOneCocycleSolution.{u_1} U h i₀ R
@HolomorphicCousin.NormalizedCocycleSolution.{u_1} : {ι : Type u_1} →
  (ι → Set.{0} ℂ) → (ι → ι → ℂ → ℂ) → ι → ℝ → Type u_1
@HolomorphicCousin.NegativeOneCocycleSolution.{u_1} : {ι : Type u_1} →
  (ι → Set.{0} ℂ) → (ι → ι → ℂ → ℂ) → ι → ℝ → Type u_1
ComplexGeometry.Atlas.{u_1,
  u_2} : (E : Type u_2) →
  [inst : NormedAddCommGroup.{u_2} E] →
    [NormedSpace.{0, u_2} ℂ E] → (X : Type u_1) → [TopologicalSpace.{u_1} X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.mk.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] →
          (charts : ChartedSpace.{u_2, u_1} E X) →
            IsManifold.{0, u_2, u_2, u_1} (modelWithCornersSelf.{0, u_2} ℂ E) 1 X → ComplexGeometry.Atlas.{u_1, u_2} E X
@ComplexGeometry.Atlas.charts.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, u_2} E X → ChartedSpace.{u_2, u_1} E X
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
@Differentiable.exists_eq_const_of_bounded.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℂ E] {F : Type u_2}
  [inst_2 : NormedAddCommGroup.{u_2} F] [inst_3 : NormedSpace.{0, u_2} ℂ F] {f : E → F},
  Differentiable.{0, u_1, u_2} ℂ f →
    Bornology.IsBounded.{u_2} (Set.range.{u_2, u_1 + 1} f) →
      ∃ c, Eq.{max (u_1 + 1) (u_2 + 1)} f (Function.const.{u_2 + 1, u_1 + 1} E c)
@Differentiable.apply_eq_of_tendsto_cocompact.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℂ E] {F : Type u_2}
  [inst_2 : NormedAddCommGroup.{u_2} F] [inst_3 : NormedSpace.{0, u_2} ℂ F] [Nontrivial.{u_1} E] {f : E → F},
  Differentiable.{0, u_1, u_2} ℂ f →
    ∀ {c : F} (x : E), Filter.Tendsto.{u_1, u_2} f (Filter.cocompact.{u_1} E) (nhds.{u_2} c) → Eq.{u_2 + 1} (f x) c
@Filter.tendsto_inv₀_cobounded.{u_1} : ∀ {α : Type u_1} [inst : NormedDivisionRing.{u_1} α],
  Filter.Tendsto.{u_1, u_1} Inv.inv.{u_1} (Bornology.cobounded.{u_1} α) (nhds.{u_1} 0)
RiemannSphere.isManifold : IsManifold.{0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℂ ℂ) Top.top.{0} RiemannSphere
RiemannSphere.infinityParametrization : ℂ → RiemannSphere
@RiemannSphere.infinityParametrization_of_ne : ∀ {z : ℂ},
  Ne.{1} z 0 → Eq.{1} (RiemannSphere.infinityParametrization z) ↑(Inv.inv.{0} z)
@TwoAffineCharts.affineMap_holomorphic.{u_1} : ∀ {Y : Type u_1} [inst : TopologicalSpace.{u_1} Y]
  [inst_1 : T2Space.{u_1} Y] (A : TwoAffineCharts.{u_1} Y) (b : Bool),
  ContMDiff.{0, 0, 0, 0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℂ ℂ) (modelWithCornersSelf.{0, 0} ℂ ℂ) Top.top.{0}
    (TwoAffineCharts.affineMap.{u_1} A b)
@TwoAffineCharts.contMDiff_of_comp_affineMaps.{u_1, u_2, u_3,
    u_4} : ∀ {Y : Type u_1} [inst : TopologicalSpace.{u_1} Y] [inst_1 : T2Space.{u_1} Y] (A : TwoAffineCharts.{u_1} Y)
  {F : Type u_2} {H : Type u_3} {N : Type u_4} [inst_2 : NormedAddCommGroup.{u_2} F] [inst_3 : NormedSpace.{0, u_2} ℂ F]
  [inst_4 : TopologicalSpace.{u_3} H] [inst_5 : TopologicalSpace.{u_4} N] [inst_6 : ChartedSpace.{u_3, u_4} H N]
  (I : ModelWithCorners.{0, u_2, u_3} ℂ F H) (f : Y → N),
  (∀ (b : Bool),
      ContMDiff.{0, 0, 0, 0, u_2, u_3, u_4} (modelWithCornersSelf.{0, 0} ℂ ℂ) I Top.top.{0}
        (Function.comp.{1, u_1 + 1, u_4 + 1} f (TwoAffineCharts.affineMap.{u_1} A b))) →
    ContMDiff.{0, 0, 0, u_1, u_2, u_3, u_4} (modelWithCornersSelf.{0, 0} ℂ ℂ) I Top.top.{0} f
```


### C3-N11 — Holomorphic affine line torsors on the Riemann sphere

Commit: `9cd60da1`, `Holomorphic affine line torsors on the Riemann sphere`.
Model: GPT-6 (Codex), effort xhigh.

Exact public outputs:

```text
ComplexGeometry.negativeOne_cousin_unique
ComplexGeometry.normalized_cousin_unique
ComplexGeometry.LineTransition
ComplexGeometry.LineSection
ComplexGeometry.AffineLineTorsor
ComplexGeometry.TorsorSection
ComplexGeometry.LineIso
ComplexGeometry.sphereAtlas
ComplexGeometry.sphereFiniteCoordinate
ComplexGeometry.sphereLine
ComplexGeometry.sphereLine_infinity_transition
ComplexGeometry.PolynomialDegreeLE
ComplexGeometry.spherePolynomialSection
ComplexGeometry.spherePolynomialSection_finite
ComplexGeometry.sphere_torsor_exists
ComplexGeometry.sphere_torsor_polynomial_freedom
ComplexGeometry.sphere_torsor_negativeOne_unique
ComplexGeometry.sphere_torsor_zero_constant
ComplexGeometry.planar_negativeOne_cousin
ComplexGeometry.planar_normalized_cousin
ComplexGeometry.sphere_torsor_translate
ComplexGeometry.LineTransition.mk
ComplexGeometry.LineTransition.domain
ComplexGeometry.LineTransition.cover
ComplexGeometry.LineTransition.change
ComplexGeometry.LineTransition.holomorphic
ComplexGeometry.LineTransition.nonzero
ComplexGeometry.LineTransition.self
ComplexGeometry.LineTransition.cocycle
ComplexGeometry.LineSection.mk
ComplexGeometry.LineSection.coefficient
ComplexGeometry.LineSection.holomorphic
ComplexGeometry.LineSection.outside
ComplexGeometry.LineSection.overlap
ComplexGeometry.AffineLineTorsor.mk
ComplexGeometry.AffineLineTorsor.shift
ComplexGeometry.AffineLineTorsor.holomorphic
ComplexGeometry.AffineLineTorsor.cocycle
ComplexGeometry.TorsorSection.mk
ComplexGeometry.TorsorSection.coefficient
ComplexGeometry.TorsorSection.holomorphic
ComplexGeometry.TorsorSection.outside
ComplexGeometry.TorsorSection.overlap
ComplexGeometry.LineIso.mk
ComplexGeometry.LineIso.coefficient
ComplexGeometry.LineIso.holomorphic
ComplexGeometry.LineIso.nonzero
ComplexGeometry.LineIso.overlap
```

Implemented all 48 retained frozen outputs in `Lib/Analysis/Complex/Cousin.lean`.
The existing scalar suppliers are unchanged. The only header addition is the recorded
`Lib.Analysis.Complex.RiemannMapping.TriangleQuotient` import. The module was already
registered in `Lib.lean`; all 48 output probes are appended to `Lib/AxiomAudit.lean`.
The two retired general open-curve exports remain absent.

The line, section, affine torsor, and frame-isomorphism records have exactly their
frozen fields. `sphereLine k` has the literal recorded domains and `z ^ k` transition.
Polynomial reflection constructs the infinity-frame coefficient of a polynomial section.
Local frame transport and density of the finite chart prove the section identities.
Liouville gives scalar uniqueness and the degree-minus-one case. Repeated divided
differences lower the degree bound to the constant Liouville case, proving full
polynomial freedom without a further analytic assumption. The existence proof pulls
an arbitrary cover to the finite plane, converts the shifts by the supplied frame
isomorphism, invokes the landed negative-one Cousin theorem, and extends the infinity
coefficient by the holomorphic factor `ξ ^ (k + 1)` for `-1 ≤ k`.

Signature checks: all 21 explicit public declaration headers were compared textually
with the frozen record after whitespace normalization. Every definition has its
recorded binders explicitly. The independent importing consumer checks all 48 public
names, 16 literal signature assignments, and six `rfl` representation equations.
Supplier signatures are certified in the preceding “Actual supplier signatures” section.

Checks (guarded wrapper, safe-directory environment, cores 16–19):

```text
lake.sh build Lib.Analysis.Complex.Cousin
Build completed successfully (8733 jobs).
lake.sh env lean scratch/N11Consumer.lean
exit 0
48 public axiom sets permitted: [propext, Classical.choice, Quot.sound]
21 explicit public headers match the frozen record
16 literal signature consumers and 6 representation equalities passed
No forbidden proof terms or FREE project constants in the appended declarations
git diff --check: exit 0
```

No return, no new registered hypothesis. The historical N11 scope return is resolved
by the restricted frozen amendment. Next boundary: C3-N18.


### Actual supplier signatures — N18 preparation

The quoted C1/C2 inputs and the additional current-HEAD native group inputs used in
the checked N18 prefix were probed with the guarded wrapper.
`lake.sh env lean scratch/N18Suppliers.lean`: exit 0. No material mismatch.
The cyclic suppliers are checked for the remaining local-frame construction.

```text
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas.{0, 0} ℂ UpperHalfPlane
@ComplexGeometry.Atlas.charts.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, u_2} E X → ChartedSpace.{u_2, u_1} E X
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
Center.Native.a₀ : Center.Native.Γ
Center.Native.a₁_pow_three : Eq.{1} (HPow.hPow.{0, 0, 0} Center.Native.a₁ 3) 1
Center.Native.a₂_pow_four : Eq.{1} (HPow.hPow.{0, 0, 0} Center.Native.a₂ 4) 1
@Center.Native.Γ.lift.{u_1} : {G : Type u_1} →
  [inst : Group.{u_1} G] →
    (g₁ g₂ : G) →
      Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} g₁ 3) 1 →
        Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} g₂ 4) 1 → MonoidHom.{0, u_1} Center.Native.Γ G
@Center.Native.Γ.lift_a₁.{u_1} : ∀ {G : Type u_1} [inst : Group.{u_1} G] (g₁ g₂ : G)
  (h₁ : Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} g₁ 3) 1) (h₂ : Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} g₂ 4) 1),
  Eq.{u_1 + 1} ((Center.Native.Γ.lift.{u_1} g₁ g₂ h₁ h₂) Center.Native.a₁) g₁
@Center.Native.Γ.lift_a₂.{u_1} : ∀ {G : Type u_1} [inst : Group.{u_1} G] (g₁ g₂ : G)
  (h₁ : Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} g₁ 3) 1) (h₂ : Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} g₂ 4) 1),
  Eq.{u_1 + 1} ((Center.Native.Γ.lift.{u_1} g₁ g₂ h₁ h₂) Center.Native.a₂) g₂
@Center.Native.gamma_induction : ∀ {P : Center.Native.Γ → Prop},
  P 1 →
    P Center.Native.a₁ →
      P Center.Native.a₂ →
        (∀ (x y : Center.Native.Γ), P x → P y → P (HMul.hMul.{0, 0, 0} x y)) → ∀ (g : Center.Native.Γ), P g
Center.Native.Complex.scalarLift_spec : Center.Native.Complex.ScalarLiftCondition Center.Native.Complex.scalarLift
Center.Native.Complex.nativeTriangle : ComplexGeometry.ReflectedTriangle.{0} Center.Native.Γ 3 4
@ComplexGeometry.ReflectedTriangle.holomorphic.{u_1} : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (self : ComplexGeometry.ReflectedTriangle.{u_1} G m n)
  (g : G),
  ComplexGeometry.Hol.{0, 0, 0, 0} (ComplexGeometry.Atlas.charts.{0, 0} ComplexGeometry.upperAtlas)
    (ComplexGeometry.Atlas.charts.{0, 0} ComplexGeometry.upperAtlas) fun z => HSMul.hSMul.{u_1, 0, 0} g z
ComplexGeometry.cyclic_line_eigenframe : ∀ (m r : ℕ),
  LT.lt.{0} 0 m →
    LT.lt.{0} r m →
      ∀ (ζ : ℂ),
        IsPrimitiveRoot.{0} ζ m →
          ∀ (R : ℝ),
            LT.lt.{0} 0 R →
              ∀ (a : ℂ → ℂ),
                AnalyticOnNhd.{0, 0, 0} ℂ a (Metric.ball.{0} 0 R) →
                  Eq.{1} (a 0) (HPow.hPow.{0, 0, 0} ζ r) →
                    (∀ (w : ℂ),
                        Membership.mem.{0, 0} (Metric.ball.{0} 0 R) w →
                          Eq.{1} (ComplexGeometry.cyclicLineNorm m ζ a w) 1) →
                      ∃ ρ,
                        LT.lt.{0} 0 ρ ∧
                          LE.le.{0} ρ R ∧
                            ∃ e,
                              AnalyticOnNhd.{0, 0, 0} ℂ e (Metric.ball.{0} 0 ρ) ∧
                                Eq.{1} (e 0) 1 ∧
                                  (∀ (w : ℂ), Membership.mem.{0, 0} (Metric.ball.{0} 0 ρ) w → Ne.{1} (e w) 0) ∧
                                    (∀ (w : ℂ),
                                        Membership.mem.{0, 0} (Metric.ball.{0} 0 ρ) w →
                                          Eq.{1} (HMul.hMul.{0, 0, 0} (a w) (e w))
                                            (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} ζ r)
                                              (e (HMul.hMul.{0, 0, 0} ζ w)))) ∧
                                      ∀ (f : ℂ → ℂ),
                                        AnalyticOnNhd.{0, 0, 0} ℂ f (Metric.ball.{0} 0 ρ) →
                                          (∀ (w : ℂ),
                                              Membership.mem.{0, 0} (Metric.ball.{0} 0 ρ) w →
                                                Eq.{1} (f (HMul.hMul.{0, 0, 0} ζ w))
                                                  (HMul.hMul.{0, 0, 0} (a w) (f w))) →
                                            ∃ F,
                                              AnalyticOnNhd.{0, 0, 0} ℂ F
                                                  (Metric.ball.{0} 0 (HPow.hPow.{0, 0, 0} ρ m)) ∧
                                                (∀ (w : ℂ),
                                                    Membership.mem.{0, 0} (Metric.ball.{0} 0 ρ) w →
                                                      Eq.{1} (f w)
                                                        (HMul.hMul.{0, 0, 0}
                                                          (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} w r) (e w))
                                                          (F (HPow.hPow.{0, 0, 0} w m)))) ∧
                                                  ∀ (H : ℂ → ℂ),
                                                    AnalyticOnNhd.{0, 0, 0} ℂ H
                                                        (Metric.ball.{0} 0 (HPow.hPow.{0, 0, 0} ρ m)) →
                                                      (∀ (w : ℂ),
                                                          Membership.mem.{0, 0} (Metric.ball.{0} 0 ρ) w →
                                                            Eq.{1} (f w)
                                                              (HMul.hMul.{0, 0, 0}
                                                                (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} w r) (e w))
                                                                (H (HPow.hPow.{0, 0, 0} w m)))) →
                                                        Set.EqOn.{0, 0} H F
                                                          (Metric.ball.{0} 0 (HPow.hPow.{0, 0, 0} ρ m))
ComplexGeometry.cyclic_affine_invariant_section : ∀ (m : ℕ),
  LT.lt.{0} 0 m →
    ∀ (ζ : ℂ),
      IsPrimitiveRoot.{0} ζ m →
        ∀ (R : ℝ),
          LT.lt.{0} 0 R →
            ∀ (a b : ℂ → ℂ),
              AnalyticOnNhd.{0, 0, 0} ℂ a (Metric.ball.{0} 0 R) →
                AnalyticOnNhd.{0, 0, 0} ℂ b (Metric.ball.{0} 0 R) →
                  (∀ (p : Prod.{0, 0} ℂ ℂ),
                      Membership.mem.{0, 0} (Metric.ball.{0} 0 R) p.1 →
                        Eq.{1} (Nat.iterate.{1} (ComplexGeometry.cyclicAffineMap ζ a b) m p) p) →
                    ∃ f,
                      AnalyticOnNhd.{0, 0, 0} ℂ f (Metric.ball.{0} 0 R) ∧
                        (∀ (w : ℂ),
                            Membership.mem.{0, 0} (Metric.ball.{0} 0 R) w →
                              Eq.{1} (f (HMul.hMul.{0, 0, 0} ζ w))
                                (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (a w) (f w)) (b w))) ∧
                          ∀ (w : ℂ),
                            Membership.mem.{0, 0} (Metric.ball.{0} 0 R) w →
                              Eq.{1} (f w)
                                (HMul.hMul.{0, 0, 0} (Inv.inv.{0} ↑m)
                                  (∑ j ∈ Finset.range m,
                                    (Nat.iterate.{1} (ComplexGeometry.cyclicAffineMap ζ a b) j
                                        (Prod.mk.{0, 0} (HMul.hMul.{0, 0, 0} (Inv.inv.{0} (HPow.hPow.{0, 0, 0} ζ j)) w)
                                          0)).2))
```


### C3-N18 — Checked affine-action prefix, boundary unfinished

The branch contains a reproducible prefix in `N18-PREFIX.md`, not a production
implementation of C3-N18. Its four recorded definitions are byte-identical modulo
whitespace to the frozen record: `CuspRegular`, `HomogeneousCondition`,
`FirstAffineCondition`, and `nativeEllipticCoordinate`. Twenty-seven private
proofs and constructions establish the affine generator cycles, the free-product
action, its base projection, nonzero holomorphic multiplier, shift, both cocycle
laws, trivial cusp fibre action, and the homogeneous difference of affine solutions.

```text
lake.sh env lean scratch/N18Prefix.lean
exit 0
lake.sh env lean scratch/N18PrefixAudit.lean
exit 0
31 prefix declaration axiom sets permitted: [propext, Classical.choice, Quot.sound]
4 recorded definition bodies match the frozen record
```

Unfinished: local equivariant frames and affine solutions at regular points, the two
elliptic points and the cusp; their descent to the sphere; `nativeCoefficientLine`,
`nativeFirstTorsor`, their two section equivalences, and all recorded frame equations.
The prefix file describes exactly where to continue. No mathematical or interface
obstacle has been established, so no Stage-5 or Stage-1–3 return is asserted.
No new registered hypothesis. No N18 destination module or audit registration has
been added. The packet has 30 of 51 completed boundaries; 21 remain in the order
recorded in `PROGRESS.md`.


### N51 library registration correction

The first comprehensive build found the newly added `Lib.Topology.GermSpace` import
below the root module docstring in `Lib.lean`, where Lean no longer accepts imports.
The import is now appended to the existing import block, before that docstring.
Relative to the resumed base, `Lib.lean` has only the single required import addition;
all pre-existing lines retain their order. This is an implementation correction, not
a change to the frozen N51 interface or a return.

```text
lake.sh build Lib
Build completed successfully (9617 jobs).
git diff --check: exit 0
```

The comprehensive build, chain, and audits are rerun after this correction. N18's
checked prefix is preserved in commit `8ec9daeb` and remains an unfinished boundary.


### Current native-only closure checks — 2026-10-26

Run through the guarded wrapper with safe-directory environment and `taskset -c 16-19`.
The current principal completed CHARGED output is `scalarLift`; the final `PeriodPlane`
output is not implemented yet and its target check remains due at packet completion.
The new N11 existence theorem was checked separately as well. All four commands exited 0.

```text
lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.ScalarLift Center.Native.Complex.scalarLift Shared.Proof.LCP
closure of Center.Native.Complex.scalarLift: 72282 constants, 0 from modules with prefix Shared.Proof.LCP

lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.ScalarLift Center.Native.Complex.scalarLift Hopf
closure of Center.Native.Complex.scalarLift: 72282 constants, 0 from modules with prefix Hopf

lake.sh env lean --run scripts/closure_count.lean Lib.Analysis.Complex.Cousin ComplexGeometry.sphere_torsor_exists Shared.Proof.LCP
closure of ComplexGeometry.sphere_torsor_exists: 53577 constants, 0 from modules with prefix Shared.Proof.LCP

lake.sh env lean --run scripts/closure_count.lean Lib.Analysis.Complex.Cousin ComplexGeometry.sphere_torsor_exists Hopf
closure of ComplexGeometry.sphere_torsor_exists: 53577 constants, 0 from modules with prefix Hopf

```


### Fifth-seat check results — 2026-10-26

Model: GPT-6 (Codex), effort xhigh. Completed proof boundaries and reconciliations:
`fcd70815` (N50), `c8e511fa` (N51), `c2e3d6a0` (N08), `537658d7` (N09),
`886adfc5` (N14), `f22ae80f` (N16), `957e95bb` (N17), and `9cd60da1` (N11).
The N51 root registration correction is `ac6bda5f`; the checked, unfinished N18
prefix is preserved by `8ec9daeb`.

All Lake commands below used `/home/goblin/seats/stage6-complex-C3-5/lake.sh`,
`taskset -c 16-19`, and the required safe-directory environment. After correcting
the import placement described above, the complete standard command was rerun.

```text
lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9964 jobs).
932 reported axiom sets permitted.

lake.sh build Solution S6Shortcuts S6 Challenge
Build completed successfully (9673 jobs).
1 reported axiom set permitted.
warning: Challenge.lean:42:8: declaration uses `sorry`
(The pre-existing sanctioned exception; Challenge.lean was not edited.)

lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9917 jobs).
9184 reported axiom sets permitted.

All 10117 reported axiom sets are subsets of [propext, Classical.choice, Quot.sound].
python3 scripts/lib_stock_census.py --check
ratchet PASS: 38 <= baseline 1648

Lib import isolation: 0 matches
Shared import isolation: 0 matches
Center import isolation: 0 matches
Changed-file scope: PASS
Changed Lean files: 0 proof stand-ins
FREE additions: 0 project-constant references
git diff --check: exit 0
```

The four native-only closure command lines and exact counts are in the preceding
section: `scalarLift` has 72,282 constants, with 0 `Shared.Proof.LCP` and 0 `Hopf`;
`sphere_torsor_exists` has 53,577 constants, likewise 0/0. No shared package source
checkout was changed. No push or merge was performed. `SEAT.md` remains untracked
and is not part of any commit.

**Continuation:** 30 of 51 boundaries are complete. The packet is unfinished, with
21 boundaries remaining in the frozen order beginning at N18. Restore and extend
`N18-PREFIX.md` as described there; implement the local descent and exact line/torsor
interfaces, then continue N19 onward. There is no current Stage-5 or Stage-1–3 return,
and no new registered hypothesis. The final `Center.Native.Complex.PeriodPlane`
output and its two target closure checks remain due at packet completion. These
current check results do not assert that the final target exists.


## Resumed 2026-10-27 (sixth seat)

Model: GPT-6 (Codex), effort xhigh. Worktree `/home/goblin/hopf-stage6-complex-C3-6`,
branch `seat/stage6-complex-C3-6`. The collaboration protocol, Stage 6, Stage 7,
exact Axis-5/Axis-6 handoff, inherited brief, both amendment receipts and supplier
rulings (a)/(f) were read before implementation. No other worktree is writable.

Verified before editing:

```text
HEAD = seat/stage6-complex-C3-5 = d70e201dd836e1f42fd2d86d35c4bf402b5df422
ledger SHA-256 = 33a44f16799ceb9ecb0168282ef1ba13e39bb803bccc2b2a042d17b3b11bedea
textbook SHA-256 = 006cd906e62e6ea60a68d92518657e5e5cb8c60fc4c80ff63443c815363056df
decomposition SHA-256 = 93bb6793c05c7ef29ebbe465fc67c54b749321778e84d977b98cfa7d606d8951
git status --short = ?? SEAT.md
```

The standing seat rule selects `/home/goblin/seats/stage6-complex-C3-6/scratch/`
over the inherited job-scratch paths. All Lake calls use this seat's guarded wrapper,
cores 16–19 and the required safe-directory environment. `SEAT.md` is untracked
at entry and will not be committed. No rebase, merge or push.

N18's checked prefix has been restored to scratch. The 30 landed boundaries remain
unchanged; this resumption starts at N18's local frames and descent.

### N18 local constructions and supplier cache

The restored prefix compiled with exit 0. The extension in seat scratch constructs centered-disc
inverses, the exact rotations of both native generators, local cyclic affine solutions and
eigenframes, equivariant holomorphic extension over translates, regular and cusp frames, and
elliptic frames on saturated discs. It also constructs analytic coarse-coordinate germs and
transfers coefficients through their local inverses. These remain private proof material for
N18, not a completed boundary.

The first check using `sphereAtlas` exposed a stale `Lib.Analysis.Complex.Cousin.olean` dated
2026-10-11, while its source is the resumed N11 implementation. Rebuilding the two supplier
targets through the guarded wrapper precedes the final combined-prefix check. No source
interface change or Stage-5 return is inferred from a stale build artifact.

### Actual supplier signatures — sixth-seat N18 local geometry

All 23 full written types below were checked against actual current-HEAD constants in a
separate file importing exactly N18's three recorded modules. `#check @...` first printed the
types; these explicit `example` certificates then compiled with exit 0. Four printed upper
half-plane coercions needed an explicit `: ℂ` target to re-elaborate; no binder or type changed.
The previously certified affine-action, scalar-lift and cyclic-descent suppliers remain inputs.

```text
lake.sh build Lib.Analysis.Complex.Cousin Center.Native.Complex.ScalarLift
Build completed successfully (9068 jobs).
lake.sh env lean scratch/N18SupplierTypes.lean
exit 0; 23 signatures
lake.sh env lean scratch/N18SupplierCertificates.lean
exit 0; 23 full written type certificates
lake.sh env lean scratch/N18Prefix.lean
exit 0; 80 declarations, no warnings
4 recorded definition bodies and binders match the frozen N18 record
Original 31-declaration prefix retained verbatim
```

The certificate source is preserved here:

```lean
-- Model: GPT-6 (Codex), effort xhigh.
import Lib.Geometry.Complex.Surface.CyclicDescent
import Lib.Analysis.Complex.Cousin
import Center.Native.Complex.ScalarLift
set_option linter.unusedVariables false
noncomputable section
universe u_1

example : ∀ (p z : UpperHalfPlane),
  Ne.{1} (HSub.hSub.{0, 0, 0} (↑z) ((starRingEnd.{0} ℂ) ↑p)) 0 := @ComplexGeometry.triangleCornerCoordinate_denominator_ne

example : UpperHalfPlane → ℂ → ℂ := @ComplexGeometry.triangleDiscInverse

example : ∀ (p : UpperHalfPlane) {w : ℂ},
  LT.lt.{0} (norm.{0} w) 1 → LT.lt.{0} 0 (ComplexGeometry.triangleDiscInverse p w).im := @ComplexGeometry.triangleDiscInverse_im_pos

example : ∀ (p z : UpperHalfPlane),
  Eq.{1} (ComplexGeometry.triangleDiscInverse p (ComplexGeometry.triangleCornerCoordinate p 1 z)) ↑z := @ComplexGeometry.triangleDiscInverse_coordinate

example : ∀ (p : UpperHalfPlane) {w : ℂ} (hw : LT.lt.{0} (norm.{0} w) 1),
  Eq.{1}
    (ComplexGeometry.triangleCornerCoordinate p 1
      { coe := ComplexGeometry.triangleDiscInverse p w, coe_im_pos := ComplexGeometry.triangleDiscInverse_im_pos p hw })
    w := @ComplexGeometry.triangleCoordinate_discInverse

example : ∀ (p z : UpperHalfPlane) (u : ℂ),
  Eq.{1} (ComplexGeometry.triangleCornerCoordinate p u z)
    (HMul.hMul.{0, 0, 0} u (ComplexGeometry.triangleCornerCoordinate p 1 z)) := @ComplexGeometry.triangleCornerCoordinate_factor

example : ∀ (p : UpperHalfPlane) (u : ℂ),
  Eq.{1} (ComplexGeometry.triangleCornerCoordinate p u p) 0 := @ComplexGeometry.triangleCornerCoordinate_center

example : ∀ (p : UpperHalfPlane) {u : ℂ},
  Ne.{1} u 0 → Function.Injective.{1, 1} (ComplexGeometry.triangleCornerCoordinate p u) := @ComplexGeometry.triangleCornerCoordinate_injective

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n)
  (p : UpperHalfPlane),
  Membership.mem.{0, 0} (frontier.{0} ↑(ComplexGeometry.ReflectedTriangle.chamber.{u_1} T)) p →
    ∃ k,
      LT.lt.{0} 0 k ∧
        (Eq.{1} p (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T) → Eq.{1} k m) ∧
          (Eq.{1} p (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T) → Eq.{1} k n) ∧
            (Ne.{1} p (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T) →
                Ne.{1} p (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T) → Eq.{1} k 1) ∧
              ∃ u,
                Eq.{1} (norm.{0} u) 1 ∧
                  ∃ A,
                    AnalyticAt.{0, 0, 0} ℂ A 0 ∧
                      Ne.{1} (deriv.{0, 0} A 0) 0 ∧
                        Filter.EventuallyEq.{0, 0} (nhds.{0} p) (ComplexGeometry.trianglePlaneLift.{u_1} T) fun z =>
                          A (HPow.hPow.{0, 0, 0} (ComplexGeometry.triangleCornerCoordinate p u z) k) := @ComplexGeometry.trianglePlaneLift_boundary_germ.{u_1}

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n)
  (p : UpperHalfPlane),
  Ne.{1} (ComplexGeometry.trianglePlaneLift.{u_1} T p) 0 →
    Ne.{1} (ComplexGeometry.trianglePlaneLift.{u_1} T p) 1 →
      Ne.{1}
        (deriv.{0, 0} (Function.comp.{1, 1, 1} (ComplexGeometry.trianglePlaneLift.{u_1} T) ↑UpperHalfPlane.ofComplex)
          ↑p)
        0 := @ComplexGeometry.trianglePlaneLift_deriv_ne_zero.{u_1}

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n),
  ∃ ε Y,
    LT.lt.{0} 0 ε ∧
      LE.le.{0} (ComplexGeometry.ReflectedTriangle.height.{u_1} T) Y ∧
        ∃ u,
          AnalyticOnNhd.{0, 0, 0} ℂ u (Metric.ball.{0} 0 ε) ∧
            Ne.{1} (u 0) 0 ∧
              ∀ (z : UpperHalfPlane),
                LT.lt.{0} Y (((ComplexGeometry.ReflectedTriangle.cusp.{u_1} T) z : ℂ)).im →
                  LT.lt.{0} (norm.{0} (ComplexGeometry.triangleCuspExponential.{u_1} T z)) ε ∧
                    Eq.{1} (Inv.inv.{0} (ComplexGeometry.triangleCoordinate.{u_1} T z))
                      (HMul.hMul.{0, 0, 0} (ComplexGeometry.triangleCuspExponential.{u_1} T z)
                        (u (ComplexGeometry.triangleCuspExponential.{u_1} T z))) := @ComplexGeometry.triangleCoordinate_primitive_pole.{u_1}

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n) {ε : ℝ},
  LT.lt.{0} 0 ε →
    ∃ Y,
      LE.le.{0} (ComplexGeometry.ReflectedTriangle.height.{u_1} T) Y ∧
        ∀ (z : UpperHalfPlane),
          LT.lt.{0} Y (((ComplexGeometry.ReflectedTriangle.cusp.{u_1} T) z : ℂ)).im →
            LT.lt.{0} (norm.{0} (ComplexGeometry.triangleCuspExponential.{u_1} T z)) ε := @ComplexGeometry.triangleCusp_exponential_small.{u_1}

example : {G : Type u_1} →
  [inst : Group.{u_1} G] →
    [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle.{u_1} G m n →
          Equiv.{1, 1} (MulAction.orbitRel.Quotient.{u_1, 0} G UpperHalfPlane) ℂ := @ComplexGeometry.trianglePlaneEquiv.{u_1}

example : {G : Type u_1} →
  [inst : Group.{u_1} G] →
    [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle.{u_1} G m n →
          Homeomorph.{0, 0} (MulAction.orbitRel.Quotient.{u_1, 0} G UpperHalfPlane) ℂ := @ComplexGeometry.trianglePlaneHomeomorph.{u_1}

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n),
  Eq.{1} (ComplexGeometry.triangleCoordinate.{u_1} T) (ComplexGeometry.trianglePlaneLift.{u_1} T) := @ComplexGeometry.triangleCoordinate_eq.{u_1}

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n)
  (z w : UpperHalfPlane),
  Eq.{1} (ComplexGeometry.triangleCoordinate.{u_1} T z) (ComplexGeometry.triangleCoordinate.{u_1} T w) ↔
    Eq.{1} (ComplexGeometry.triangleOrbit.{u_1} G z) (ComplexGeometry.triangleOrbit.{u_1} G w) := @ComplexGeometry.triangleCoordinate_orbits.{u_1}

example : ∀ {G : Type u_1} [inst : Group.{u_1} G]
  [inst_1 : MulAction.{u_1, 0} G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle.{u_1} G m n),
  (Membership.mem.{0, 0} (closure.{0} ↑(ComplexGeometry.ReflectedTriangle.chamber.{u_1} T))
        (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T) ∧
      Eq.{1} ((ComplexGeometry.ReflectedTriangle.reflection.{u_1} T 0) (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T))
          (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T) ∧
        Eq.{1} ((ComplexGeometry.ReflectedTriangle.reflection.{u_1} T 1) (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T))
          (ComplexGeometry.ReflectedTriangle.p₁.{u_1} T)) ∧
    Membership.mem.{0, 0} (closure.{0} ↑(ComplexGeometry.ReflectedTriangle.chamber.{u_1} T))
        (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T) ∧
      Eq.{1} ((ComplexGeometry.ReflectedTriangle.reflection.{u_1} T 1) (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T))
          (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T) ∧
        Eq.{1} ((ComplexGeometry.ReflectedTriangle.reflection.{u_1} T 2) (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T))
          (ComplexGeometry.ReflectedTriangle.p₂.{u_1} T) := @ComplexGeometry.triangle_vertex_properties.{u_1}

example : ∀ {F : ℂ → ℂ} {z : ℂ},
  ContDiffAt.{0, 0, 0} ℂ 1 F z → AnalyticAt.{0, 0, 0} ℂ F z := @ComplexGeometry.liftGerm_contDiffAt_analytic

example : ∀ (z : UpperHalfPlane),
  Ne.{1} (ComplexGeometry.triangleOrbit.{0} Center.Native.Γ z)
      (ComplexGeometry.triangleOrbit.{0} Center.Native.Γ Center.Native.Complex.nativeFirstPoint) →
    Ne.{1} (ComplexGeometry.triangleOrbit.{0} Center.Native.Γ z)
        (ComplexGeometry.triangleOrbit.{0} Center.Native.Γ Center.Native.Complex.nativeSecondPoint) →
      Eq.{1} (MulAction.stabilizer.{0, 0} Center.Native.Γ z) Bot.bot.{0} := @Center.Native.Complex.nativeTriangle_other_stabilizers

example : ∀ (g : Center.Native.Γ),
  (∃ z,
      LT.lt.{0} 2 ((Center.Native.Complex.nativeTriangleCusp z : ℂ)).im ∧
        LT.lt.{0} 2 ((Center.Native.Complex.nativeTriangleCusp (HSMul.hSMul.{0, 0, 0} g z) : ℂ)).im) →
    Membership.mem.{0, 0} (Subgroup.zpowers.{0} (Inv.inv.{0} (HMul.hMul.{0, 0, 0} Center.Native.a₁ Center.Native.a₂))) g := @Center.Native.Complex.nativeTriangleCusp_precisely_invariant

example : Eq.{1}
  (MulAction.stabilizer.{0, 0} Center.Native.Γ Center.Native.Complex.nativeFirstPoint)
  (Subgroup.zpowers.{0} Center.Native.a₁) := @Center.Native.Complex.nativeTriangle_first_stabilizer

example : Eq.{1}
  (MulAction.stabilizer.{0, 0} Center.Native.Γ Center.Native.Complex.nativeSecondPoint)
  (Subgroup.zpowers.{0} Center.Native.a₂) := @Center.Native.Complex.nativeTriangle_second_stabilizer

example : ∀ (a B : ℝ) {c : ℝ},
  LT.lt.{0} 0 c →
    ∃ R,
      GT.gt.{0} R 0 ∧
        ∀ (q : ℂ),
          Membership.mem.{0, 0} (Metric.ball.{0} 0 R) q →
            Ne.{1} q 0 → LT.lt.{0} B (RiemannBoundary.logHalfStrip a c q).im := @RiemannBoundary.exists_logHalfStrip_height_radius

end
```

### Actual supplier signatures — sixth-seat sphere charts

The following nine further current-HEAD sphere-chart types were printed by `#check @...` and
certified by these full written importing examples (exit 0). The explicit local charted-space
instance in `affineMap_holomorphic` is retained. Together with the 23 earlier certificates,
all 32 supplemental supplier types pass. These are landed HEAD inputs under ruling (f).

```lean
-- Model: GPT-6 (Codex), effort xhigh.
import Lib.Geometry.Complex.Surface.CyclicDescent
import Lib.Analysis.Complex.Cousin
import Center.Native.Complex.ScalarLift
noncomputable section
open Manifold
open scoped ContDiff
universe u
example : ∀ {Y : Type u} [TopologicalSpace Y] (A : TwoAffineCharts Y) [T2Space Y],
    Topology.IsOpenEmbedding A.right := @TwoAffineCharts.right_isOpenEmbedding
example : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] (A : TwoAffineCharts Y) (b : Bool),
    (A.parametrization b).target = Set.range (A.affineMap b) := @TwoAffineCharts.parametrization_target
example : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] (A : TwoAffineCharts Y) (b : Bool) (z : ℂ),
    (A.parametrization b).symm (A.affineMap b z)=z := @TwoAffineCharts.parametrization_symm_apply
example : ∀ {Y : Type u} [TopologicalSpace Y] (A : TwoAffineCharts Y) (z w : ℂ),
    A.left z=A.right w ↔ z ≠ 0 ∧ w=z⁻¹ := @TwoAffineCharts.cross_eq_iff
example : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] (A : TwoAffineCharts Y) (b : Bool),
    letI := A.chartedSpace
    ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω (A.affineMap b) :=
  @TwoAffineCharts.affineMap_holomorphic
example : RiemannSphere.infinityParametrization 0=((OnePoint.infty):RiemannSphere) :=
  RiemannSphere.infinityParametrization_zero
example : ∀ {z : ℂ}, z ≠ 0 → RiemannSphere.infinityParametrization z=(z⁻¹:ℂ) :=
  @RiemannSphere.infinityParametrization_of_ne
example : Continuous RiemannSphere.infinityParametrization := RiemannSphere.infinityParametrization_continuous
example : TwoAffineCharts RiemannSphere := RiemannSphere.standardCharts
end
```

### N18 — native coefficient line and first affine torsor

**Complete in `98bf0379`.** All 15 frozen outputs are implemented in
`Center/Native/Complex/CoefficientTorsor.lean`. The module has the three recorded ordinary
imports and the exact namespace, opens and noncomputable context. Its public API is precisely
the recorded 15 names. All other source declarations are private (142 declarations, including
two inhabited internal records). `Center.lean` imports the module, and
`Center/Proof/AxiomAudit.lean` has a type and axiom probe for every recorded output.

This is the formal image of P023–P024. The finite-order affine actions yield the native
multiplier and shift cocycles. Proper-action slices, cyclic averaging/eigenframes, and the
precisely invariant cusp strip supply regular, elliptic and cusp frames and affine origins.
The primitive finite/cusp coarse-coordinate germs give local coefficient descent. Those
coefficients glue uniquely on an open sphere cover, with zero extension outside each
cover element. Their ratios and affine differences give the line and torsor transition
cocycles. Gluing and descent give both section equivalences, their application formulas,
and the finite, cusp and overlap frame equations. No additional mathematical hypothesis
is assumed; `NativeLocalFrame` has a proved inhabitant at every sphere point.

The original 31-declaration prefix and the intermediate 80-declaration prefix occur
verbatim in the production source. `N18-PREFIX.md` now points there. No legacy analytic
source was read or used, and no supplier implementation was changed. The stale Cousin
cache was resolved by the guarded 9068-job supplier rebuild recorded above.

```text
Full source check: exit 0, no warnings
15 public signatures: exact textual comparison PASS (whitespace ignored)
4 recorded definition bodies: exact textual comparison PASS (whitespace ignored)
Original 31 and intermediate 80 declarations: verbatim PASS
lake.sh build Center.Native.Complex.CoefficientTorsor
Build completed successfully (9070 jobs).
lake.sh env lean scratch/N18Interface.lean
exit 0; 15 full written frozen types, separate importing consumer
lake.sh env lean scratch/N18Audit.lean
exit 0; 15 public axiom sets, all within [propext, Classical.choice, Quot.sound]
N18 outputs: 15 roots, 72686 constants, Shared.Proof.LCP 0, Hopf 0
32 full written supplemental supplier certificates: exit 0
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9598 jobs).
All reported registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Production proof-stand-in scan: 0
git diff --check: PASS
```

Production source SHA-256:
`1d7b745703e7012131cfebe8de0ac5235b9f0f0bed704cb0a10346d7c43bf61d`.
No return or added hypothesis. **31 of 51 boundaries are complete.** Continue with N19,
then N20, N21, N22, N23, N26, N27, N28, N29, N30, N33, N35, N38, N40, N41,
N44, N45, N46, N47, N48. The final PeriodPlane target and its closure remain due.


### N19 — differential ratios on complex curves

**Complete in `3a7f866a`.** All nine frozen outputs are implemented in
`Lib/Geometry/Complex/Surface/DifferentialRatio.lean`, with the two recorded imports,
legacy visibility, opens, namespace and noncomputable context. The nine public headers
and the two prescribed definition bodies match textually (whitespace ignored). The two
inline atlas instance proof holes in `differentialRatio_order` are filled by
`infer_instance`; all frozen parameters and section instances are retained.

The proof translates P025: the source-coordinate derivative factors cancel; normal-form
meromorphic representatives give the coordinate-independent ratio and its uniqueness.
Orders subtract, the quotient rule gives Mobius covariance, and the leading holomorphic
units at a fixed point determine the square-root character. The local logarithmic
numerator has order -1, giving the recorded puncture formula. Normalization is essential
at removable singularities and poles. There are no added hypotheses or supplier edits.

`Lib.lean` imports the module within its import block. `Lib/AxiomAudit.lean` probes all
nine public names. Three linter warnings retain unused hypotheses/instances required by
the frozen signatures; they do not indicate proof admissions.

```text
9 public signatures, 2 definition bodies: textual comparison PASS
lake.sh build Lib.Geometry.Complex.Surface.DifferentialRatio
Build completed successfully (8738 jobs).
Separate importing consumer: 9 full written frozen types, exit 0
Public axiom probe: 9 sets, all within [propext, Classical.choice, Quot.sound]
6 supplemental full written supplier certificates: exit 0
lake.sh build Lib Lib.AxiomAudit
Build completed successfully (9619 jobs).
6378 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins and FREE project-constant references: 0
git diff --check: PASS
```

Production source SHA-256: `aac6acbceed40a56cc94cae1f57e8cf59497d43dbf1d94194bfb3e4b5f236123`.
**32 of 51 boundaries are complete.** Next: N20, then the remaining frozen order.

### Actual supplier signatures — sixth-seat differential ratios

The following six current-HEAD declarations were printed by `#check @...` and certified
by full written importing types (exit 0). These are landed inputs under ruling (f);
no supplier was changed. The earlier 32 certificates also cover the sphere-chart inputs.

```lean
import Lib.Geometry.Complex.Surface.MeromorphicRoot
import Lib.Analysis.Complex.Cousin
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
namespace ComplexGeometry
universe uX
example : ∀ {X : Type uX} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] (a : Atlas ℂ X) (f : X → ℂ)
    (x : X) (c : CenteredCurveChart a x), MeromorphicNFAt (f ∘ c.chart.symm) 0 ↔
      letI := a.charts
      MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x) :=
  @curveMeromorphicNFAt_centered_iff
example : ∀ {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)
    (x : X) (d : CenteredCurveChart a x), d.chart.symm 0=x := @liftGerm_chart_symm_zero
example : ∀ {F : ℂ → ℂ} {z : ℂ}, ContDiffAt ℂ 1 F z → AnalyticAt ℂ F z :=
  @liftGerm_contDiffAt_analytic
example : ∀ {F : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ F z →
    ∀ {V : Set ℂ}, V ∈ 𝓝 z → Set.InjOn F V → deriv F z ≠ 0 := @liftGerm_injective_deriv
example : ∀ {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)
    [PreconnectedSpace X] (f g : X → ℂ), CurveMeromorphic a f →
    CurveMeromorphic a g → ∀ x, f =ᶠ[𝓝 x] g → f=g := @curveMeromorphic_eq_of_eventuallyEq
example : ∀ {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)
    (f : X → ℂ), CurveMeromorphic a f → ∀ (x : X) (c : CenteredCurveChart a x),
      curveMeromorphicOrder a f x=meromorphicOrderAt (f ∘ c.chart.symm) 0 :=
  @curveMeromorphicOrder_chart
end ComplexGeometry
end
```

### Comprehensive checks after N18

```text
Standard: Build completed successfully (9965 jobs).
Chain: Build completed successfully (9673 jobs).
Audits: Build completed successfully (9917 jobs).
All 10134 reported axiom sets permitted.
Census: ratchet PASS: 38 <= baseline 1648
scalarLift: 72282 constants; Shared.Proof.LCP 0; Hopf 0
sphere_torsor_exists: 53577 constants; Shared.Proof.LCP 0; Hopf 0
```

These complete gate runs precede N19; N19's own focused, importing and library-root/audit
checks are recorded above. The final PeriodPlane target and its closure remain due.


### N20 — meromorphic sections and divisor sheaves

**Complete in `9394e8e4`.** All 31 frozen outputs are implemented in
`Lib/Geometry/Complex/Surface/LineDivisor.lean` and registered in `Lib.lean` and
`Lib/AxiomAudit.lean`. The sole recorded import is Cousin. All 16 source declaration
headers, all three structure bodies and the two fixed bodies match textually
(whitespace ignored), including `letI` in `CurveMeromorphicOn` and the explicit
Hausdorff, second-countable and connected binders in the four amended definitions.

This is the formal image of P025a. Holomorphic frame changes have order zero;
connectedness propagates the section's nonvanishing germ, so every order is finite.
The local isolated-zero/pole property gives local finiteness of its divisor.
Normal-form representatives of the products and quotients provide the two section
maps. Their prescribed punctured germs cancel the section where it is nonzero,
and uniqueness of normal-form extension proves that the maps are inverse.
Zero extensions give the recorded restrictions; the same germ identities prove
naturality. No supplier was changed and no hypothesis was added.

The four overlapping-instance linter warnings reflect the prescribed section
context plus explicit amended binders. The separately written importing types
confirm that each elaborated definition has exactly one instance of each required
class, in the recorded parameter order. No private-helper warning remains.

```text
16 public headers: textual comparison PASS
3 structure bodies, 2 fixed bodies: textual comparison PASS
lake.sh build Lib.Geometry.Complex.Surface.LineDivisor
Build completed successfully (8734 jobs).
Separate importing consumer: 31 full written types and 2 representation equations, exit 0
31 public axiom sets permitted
2 additional supplier certificates: exit 0
lake.sh build Lib Lib.AxiomAudit
Build completed successfully (9620 jobs).
6409 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins and FREE project-constant references: 0
git diff --check: PASS
```

Production source SHA-256: `c5adbc3a6b7692d6b6c2470fad512764f4ff83ff5f08ef7d1ea4f5f5a3b55674`.
No return. **33 of 51 boundaries are complete.** Next: N21, the native coefficient
line, followed by N22, N23, N26, N27, N28, N29, N30, N33, N35, N38, N40, N41,
N44, N45, N46, N47 and N48. Final PeriodPlane closure remains due.

### Actual supplier signatures — sixth-seat divisor sheaves

The local-germ equivalence was checked at HEAD with the following full written type.
The second-countability constructor was also printed and its required specialization
checked. These supplement the previously certified line-transition API; all pass.

```lean
import Lib.Analysis.Complex.Cousin
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
universe uX
#check @ComplexGeometry.curveLocalFunction_eventuallyEq_iff
#check @ChartedSpace.secondCountable_of_sigmaCompact
example : ∀ {X : Type uX} [TopologicalSpace X] (a : ComplexGeometry.Atlas ℂ X)
    (f g : X → ℂ) (x : X),
    (letI := a.charts;
      ComplexGeometry.curveLocalFunction a f x =ᶠ[𝓝 (chartAt ℂ x x)]
        ComplexGeometry.curveLocalFunction a g x) ↔ f =ᶠ[𝓝 x] g :=
  @ComplexGeometry.curveLocalFunction_eventuallyEq_iff
example : SecondCountableTopology RiemannSphere :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
end
```


### N21 — the native coefficient line

**Complete in `510429b8`.** All fourteen frozen outputs of P026 are
implemented in `Center/Native/Complex/CoefficientLine.lean`. The three recorded
ordinary imports and visibility context are retained. Fourteen declaration headers
and the three prescribed definition bodies compare textually; only the three
proof holes in the differential-ratio definition are filled.

The derivative ratio has orders minus two on both elliptic fibres. Multiplication
by the recorded polynomial in the coarse coordinate gives orders four and two.
The meromorphic-root theorem gives the holomorphic root; local leading terms
fix both generator signs. At the cusp the chain rule gives an analytic nonzero
unit for the square of the exponential times the root. Periodicity, boundedness
and removable singularities yield the prescribed simple pole. Descent in the
native frames gives holomorphic unit coefficients for the root on the finite
chart and for its quotient by the coarse coordinate at infinity. Their
reciprocals are the local division maps of P025a, with the recorded line-isomorphism
equation. The root section is in meromorphic normal form and its divisor is
exactly minus infinity.

Six access lemmas in CoefficientTorsor expose previously proved local-frame
holomorphy, cusp values, local descent and uniqueness, coarse cusp convergence,
and surjectivity. They reuse the existing proofs; the entire prior N18 source
remains verbatim. The frozen N18 outputs and bodies are unchanged. Their full
written types are certified below and their axioms are registered. No C1/C2
supplier changed, no hypothesis was added, and there is no return.

```text
14 public headers and 3 fixed bodies: textual comparison PASS
lake.sh build Center.Native.Complex.CoefficientLine
Build completed successfully (9075 jobs).
Importing consumer: 14 full written types, 2 representation equations, exit 0
14 public outputs and 6 access lemmas: 20 permitted axiom sets
16 additional full written supplier certificates: exit 0
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9602 jobs).
967 registered-root axiom sets permitted
Prior N18 source: verbatim PASS
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

The initial registered audit required its explicit CoefficientLine import; that
registration was corrected and the successful build above is the rerun.
Production source SHA-256: `6de2c391f16cea040db088b38c4adbffd126bfcd03e967eea4183094d50644fa`.
The two nativeCoefficientLine_iso closure checks are running; their results will
be recorded with the next boundary. **34 of 51 boundaries are complete.** N22's
four-output proof checks in scratch; production registration and its boundary
checks are next. The remaining sequence is N22, N23, N26, N27, N28, N29, N30,
N33, N35, N38, N40, N41, N44, N45, N46, N47, N48.

### Actual supplier signatures — sixth-seat coefficient line

Sixteen full written current types, checked against the actual constants in a
separate importing consumer (exit 0). These supplement the earlier certificates.
The six new access lemmas are separately audited and expose the already-proved
P024 local representation; the other ten names are landed inputs under ruling (f).

```lean
import Center.Native.Complex.CoefficientLine
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
universe u_1 u_2 u_3
example : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2} [inst_1 : TopologicalSpace Y]
  {Z : Type u_3} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (f : X → Y) (g : Y → Z),
  ComplexGeometry.Hol (ComplexGeometry.Atlas.charts a)
      (ComplexGeometry.Atlas.charts b) f →
    ComplexGeometry.Hol (ComplexGeometry.Atlas.charts b)
        (ComplexGeometry.Atlas.charts c) g →
      ∀ (x : X),
        Eq (ComplexGeometry.curveMultiplicity a c (Function.comp g f) x)
          (HMul.hMul (ComplexGeometry.curveMultiplicity b c g (f x))
            (ComplexGeometry.curveMultiplicity a b f x)) := @ComplexGeometry.curveMultiplicity_comp

example : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f : X → ↥ComplexGeometry.LowerHalfPlane) (x : X),
  Eq (ComplexGeometry.curveMultiplicity a ComplexGeometry.lowerAtlas f x)
    (ComplexGeometry.curveMultiplicity a
      (ComplexGeometry.Atlas.mk ComplexGeometry.complexCharts inferInstance) (fun y => ↑(f y)) x) := @ComplexGeometry.lowerAtlas_curveMultiplicity

example : ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
  (Eq (ComplexGeometry.modularCoordinate z) 0 →
      Eq
        (ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          (ComplexGeometry.Atlas.mk ComplexGeometry.complexCharts inferInstance)
          ComplexGeometry.modularCoordinate z)
        3) ∧
    (Eq (ComplexGeometry.modularCoordinate z) 1 →
      Eq
        (ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          (ComplexGeometry.Atlas.mk ComplexGeometry.complexCharts inferInstance)
          ComplexGeometry.modularCoordinate z)
        2) := @ComplexGeometry.modularCoordinate_elliptic_orders

example : ∀ (t : UpperHalfPlane → ℂ),
  ComplexGeometry.Hol (ComplexGeometry.Atlas.charts ComplexGeometry.upperAtlas)
      ComplexGeometry.complexCharts t →
    ∀ (hn : ∀ (z : UpperHalfPlane), LT.lt (t z).im 0),
      ComplexGeometry.Hol (ComplexGeometry.Atlas.charts ComplexGeometry.upperAtlas)
        (ComplexGeometry.Atlas.charts ComplexGeometry.lowerAtlas) fun z => Subtype.mk (t z) (hn z) := @ComplexGeometry.hol_lowerHalfPlane_of_im_neg

example : ∀ {G : Type u_1} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (t : ℝ),
  Eq (ComplexGeometry.triangleCoordinate T (ComplexGeometry.triangleRealSection T t)) ↑t := @ComplexGeometry.triangleRealSection_value

example : ∀ (i : RiemannSphere),
  ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts Center.Native.Complex.baseAtlas)
    ComplexGeometry.complexCharts (Center.Native.Complex.nativeCoefficientFrame i)
    (Set.ofPred fun z =>
      Membership.mem (ComplexGeometry.LineTransition.domain Center.Native.Complex.nativeCoefficientLine i)
        ↑(Center.Native.Complex.nativeCoarseCoordinate z)) := @Center.Native.Complex.nativeCoefficientFrame_holomorphic

example : ∀ (i : RiemannSphere),
  Membership.mem (ComplexGeometry.LineTransition.domain Center.Native.Complex.nativeCoefficientLine i)
      OnePoint.infty →
    ∃ Y,
      ∀ (z : UpperHalfPlane),
        LT.lt Y (Center.Native.Complex.cuspParameter z).im →
          Eq (Center.Native.Complex.nativeCoefficientFrame i z) 1 := @Center.Native.Complex.nativeCoefficientFrame_at_cusp

example : ∀ (i : RiemannSphere)
  (U : TopologicalSpace.Opens RiemannSphere),
  LE.le U (ComplexGeometry.LineTransition.domain Center.Native.Complex.nativeCoefficientLine i) →
    ∀ (f : UpperHalfPlane → ℂ),
      ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts Center.Native.Complex.baseAtlas)
          ComplexGeometry.complexCharts f
          (Set.ofPred fun z => Membership.mem U ↑(Center.Native.Complex.nativeCoarseCoordinate z)) →
        (∀ (z : UpperHalfPlane),
            Membership.mem U ↑(Center.Native.Complex.nativeCoarseCoordinate z) →
              Eq (f (HSMul.hSMul Center.Native.a₁ z))
                (HDiv.hDiv (Neg.neg (f z)) (Center.Native.Complex.scalarLift z))) →
          (∀ (z : UpperHalfPlane),
              Membership.mem U ↑(Center.Native.Complex.nativeCoarseCoordinate z) →
                Eq (f (HSMul.hSMul Center.Native.a₂ z))
                  (HDiv.hDiv (f z) (Center.Native.Complex.scalarLift z))) →
            (Membership.mem U OnePoint.infty → Center.Native.Complex.CuspRegular f) →
              ∃ k,
                ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts ComplexGeometry.sphereAtlas)
                    ComplexGeometry.complexCharts k ↑U ∧
                  (∀ a ∉ U, Eq (k a) 0) ∧
                    (∀ (z : UpperHalfPlane),
                        Membership.mem U ↑(Center.Native.Complex.nativeCoarseCoordinate z) →
                          Eq (f z)
                            (HMul.hMul (k ↑(Center.Native.Complex.nativeCoarseCoordinate z))
                              (Center.Native.Complex.nativeCoefficientFrame i z))) ∧
                      ∀ (h : RiemannSphere → ℂ),
                        ComplexGeometry.HolOn
                            (ComplexGeometry.Atlas.charts ComplexGeometry.sphereAtlas)
                            ComplexGeometry.complexCharts h ↑U →
                          (∀ a ∉ U, Eq (h a) 0) →
                            (∀ (z : UpperHalfPlane),
                                Membership.mem U ↑(Center.Native.Complex.nativeCoarseCoordinate z) →
                                  Eq (f z)
                                    (HMul.hMul (h ↑(Center.Native.Complex.nativeCoarseCoordinate z))
                                      (Center.Native.Complex.nativeCoefficientFrame i z))) →
                              Eq h k := @Center.Native.Complex.nativeCoefficientFrame_descend

example : ∀ (i : RiemannSphere)
  (U : TopologicalSpace.Opens RiemannSphere),
  LE.le U (ComplexGeometry.LineTransition.domain Center.Native.Complex.nativeCoefficientLine i) →
    ∀ (f g : RiemannSphere → ℂ),
      ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts ComplexGeometry.sphereAtlas)
          ComplexGeometry.complexCharts f ↑U →
        ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts ComplexGeometry.sphereAtlas)
            ComplexGeometry.complexCharts g ↑U →
          (∀ (z : UpperHalfPlane),
              Membership.mem U ↑(Center.Native.Complex.nativeCoarseCoordinate z) →
                Eq
                  (HMul.hMul (f ↑(Center.Native.Complex.nativeCoarseCoordinate z))
                    (Center.Native.Complex.nativeCoefficientFrame i z))
                  (HMul.hMul (g ↑(Center.Native.Complex.nativeCoarseCoordinate z))
                    (Center.Native.Complex.nativeCoefficientFrame i z))) →
            Set.EqOn f g ↑U := @Center.Native.Complex.nativeCoefficientFrame_unique

example : Filter.Tendsto
    (fun s : UpperHalfPlane => (Center.Native.Complex.nativeCoarseCoordinate
      (Center.Native.Complex.nativeCuspHomeomorph.symm s) : RiemannSphere))
    UpperHalfPlane.atImInfty (nhds (OnePoint.infty : RiemannSphere)) :=
  @Center.Native.Complex.nativeCoarseCoordinate_tendsto_cusp

example : Function.Surjective
  Center.Native.Complex.nativeCoarseCoordinate := @Center.Native.Complex.nativeCoarseCoordinate_onto

example : Eq
    (Center.Native.Complex.nativeCoarseCoordinate Center.Native.Complex.nativeFirstPoint) 0 ∧
  Eq (Center.Native.Complex.nativeCoarseCoordinate Center.Native.Complex.nativeSecondPoint) 1 := @Center.Native.Complex.nativeCoarseCoordinate_values

example : ∀ (g : Center.Native.Γ) (z : UpperHalfPlane),
  Eq (Center.Native.Complex.nativeCoarseCoordinate (HSMul.hSMul g z))
    (Center.Native.Complex.nativeCoarseCoordinate z) := @Center.Native.Complex.nativeCoarseCoordinate_invariant

example : ∀ (z : UpperHalfPlane),
  (Eq (Center.Native.Complex.nativeCoarseCoordinate z) 0 →
      Eq
        (ComplexGeometry.curveMultiplicity Center.Native.Complex.baseAtlas
          (ComplexGeometry.Atlas.mk ComplexGeometry.complexCharts inferInstance)
          Center.Native.Complex.nativeCoarseCoordinate z)
        3) ∧
    (Eq (Center.Native.Complex.nativeCoarseCoordinate z) 1 →
      Eq
        (ComplexGeometry.curveMultiplicity Center.Native.Complex.baseAtlas
          (ComplexGeometry.Atlas.mk ComplexGeometry.complexCharts inferInstance)
          Center.Native.Complex.nativeCoarseCoordinate z)
        4) := @Center.Native.Complex.nativeCoarseCoordinate_elliptic_orders

example : ℝ → UpperHalfPlane := @Center.Native.Complex.nativeRealSection

example :
    deriv (fun w : ℂ => (Center.Native.a₁ • UpperHalfPlane.ofComplex w : UpperHalfPlane).coe)
      (Center.Native.Complex.nativeFirstPoint : ℂ) = (-1+(Real.sqrt 3 : ℂ)*Complex.I)/2 ∧
    deriv (fun w : ℂ => (Center.Native.a₂ • UpperHalfPlane.ofComplex w : UpperHalfPlane).coe)
      (Center.Native.Complex.nativeSecondPoint : ℂ) = Complex.I :=
  @Center.Native.Complex.scalarLift_native_action_derivatives
end
```


### N22 — the first affine function

**Complete in `80ddee3b`.** The four exact frozen outputs are implemented
in `Center/Native/Complex/FirstExtension.lean` with the sole recorded import.
This is P027: the sphere torsor theorem gives a section of the native first torsor
through the degree-minus-one line isomorphism. N18 transports it to a holomorphic
cusp-regular function. The degree-minus-one uniqueness theorem and the recorded
upstairs section equation give uniqueness. The same uniqueness proves independence
of the auxiliary root sign. The two unused-hypothesis warnings retain the frozen
`hF` and `hpow` binders exactly. No helper, supplier change, hypothesis or return.

```text
4 public headers and 1 fixed definition body: textual PASS
lake.sh build Center.Native.Complex.FirstExtension
Build completed successfully (9076 jobs).
Separate importing consumer: 4 full written types and 1 representation equation, exit 0
4 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9603 jobs).
971 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
closure of Center.Native.Complex.nativeCoefficientLine_iso: 73434 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeCoefficientLine_iso: 73434 constants, 0 from modules with prefix Hopf
```

The final two lines complete the pending N21 closure checks. Source SHA-256:
`bfa8ab8e84d6300abcaaa6a3ab99a106088e29af41f751cd69dff0a7ad104eaa`.
**35 of 51 boundaries are complete.** Next: N23 (P028), the second affine torsor,
its normalized global function and constant freedom. Its ledger and textbook
have been read; implementation has not started. Then N26, N27, N28, N29, N30,
N33, N35, N38, N40, N41, N44, N45, N46, N47 and N48 remain. The final PeriodPlane
target and closure are still due.


### Verification through N22

At `80ddee3b`, the standard build completed successfully (9969 jobs), the chain
completed successfully (9675 jobs), and the audits completed successfully
(9919 jobs). All 10198 reported axiom sets are permitted. Census rerun:
`ratchet PASS: 38 <= baseline 1648`. These checks precede N23.

### N23 — the normalized second affine function

**Complete in `b200828f`.** All ten frozen outputs are implemented in
`Center/Native/Complex/SecondExtension.lean` with the sole recorded import.
The finite cyclic transformations define a holomorphic additive cocycle for the
native free product. Cyclic averages give local affine sections at finite points;
the function minus the scalar lift gives the primitive-cusp section. Proper
discontinuity and precise cusp invariance extend these sections to saturated
neighborhoods. Their invariant differences descend through the existing N18
coefficient frames, giving an affine torsor for a trivial line and the exact
upstairs section equivalence. The degree-zero sphere torsor theorem supplies a
section and constant freedom. Subtracting its cusp value gives the normalized
function; a constant with zero cusp limit is zero, proving uniqueness.

Nine cross-file access declarations in `CoefficientTorsor.lean` expose its existing
saturation, open coarse map, high-cusp representatives, frame laws and cusp-germ
facts. All prior source there is preserved verbatim. All new local helpers in
SecondExtension are private. No supplier change, new hypothesis or return.

```text
10 public headers and 3 fixed definition bodies: textual PASS
lake.sh build Center.Native.Complex.SecondExtension
Build completed successfully (9077 jobs).
Separate importing consumer: 10 full written types and 1 representation equation, exit 0
12 additional full written supplier types: exit 0
19 public/access axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9604 jobs).
990 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `af6583b434e0ffabc9239260b55602b6912963238e3bdbe6782a10982b1b54d6`.
**36 of 51 boundaries are complete.** Next: N26, then N27, N28, N29, N30,
N33, N35, N38, N40, N41, N44, N45, N46, N47 and N48. The final PeriodPlane
target and its native-only closure remain due.

#### Actual supplier signatures used by N23

The following literal-type importing certificate compiled successfully. Earlier
frozen supplier certificates remain in force.

```lean
import Center.Native.Complex.SecondExtension
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
example : ∀ (U : Set UpperHalfPlane), Set UpperHalfPlane := @nativeOrbitSaturation
example : ∀ (U : Set UpperHalfPlane), nativeCoarseCoordinate ⁻¹' (nativeCoarseCoordinate '' U)=nativeOrbitSaturation U := @nativeOrbitSaturation_coarse
example : IsOpenMap nativeCoarseCoordinate := @nativeCoarseCoordinate_isOpenMap
example : ∀ (Y : ℝ), ∃ V : TopologicalSpace.Opens RiemannSphere, OnePoint.infty ∈ V ∧
      ∀ z : UpperHalfPlane, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
        ∃ w : UpperHalfPlane, Y < (cuspParameter w).im ∧
          nativeCoarseCoordinate w=nativeCoarseCoordinate z := @nativeCoarseCusp_neighborhood
example : ∀ {f g : UpperHalfPlane → ℂ}
    (hf : CuspRegular f) (hg : CuspRegular g), CuspRegular (fun z => f z-g z) := @nativeCuspRegular_sub
example : ∀ (f : UpperHalfPlane → ℂ) (c : ℂ)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=c), CuspRegular f := @nativeCuspRegular_of_constant_high
example : ∀ (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i)
    (h0 : nativeCoarseCoordinate z ≠ 0) (h1 : nativeCoarseCoordinate z ≠ 1), nativeCoefficientFrame i z ≠ 0 := @nativeCoefficientFrame_nonzero
example : ∀ (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i), nativeCoefficientFrame i (Center.Native.a₁•z) = -nativeCoefficientFrame i z/scalarLift z ∧
    nativeCoefficientFrame i (Center.Native.a₂•z) = nativeCoefficientFrame i z/scalarLift z := @nativeCoefficientFrame_generators
example : ∀ (f : UpperHalfPlane → ℂ) (k : RiemannSphere → ℂ)
    (hk : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 k OnePoint.infty)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=k (nativeCoarseCoordinate z)), CuspRegular f := @nativeCuspRegular_of_sphere_germ
example : ∀ (z : UpperHalfPlane), scalarLift (Center.Native.a₀ • z) = scalarLift z - 1 := @scalarLift_cusp_translation
example : ∀ (t u v : ℂ) (ht : t.im ≠ 0),
    (fun p : ℂ × ℂ × ℂ => firstTransform p.1 p.2.1 p.2.2)^[3] (t,u,v) = (t,u,v) ∧
    (fun p : ℂ × ℂ × ℂ => secondTransform p.1 p.2.1 p.2.2)^[4] (t,u,v) = (t,u,v) := @native_transform_orders
example : ∀ (t u v : ℂ) (ht : t ≠ 0),
    let p := secondTransform t u v
    firstTransform p.1 p.2.1 p.2.2 = (t+1,u,v-1) := @native_transform_product
end Center.Native.Complex
end
```


### N26 — the discriminant and its attained minimum

**Complete in `6ecf98d9`.** All fourteen exact outputs are implemented
in `Center/Native/Complex/Nondegeneracy.lean`, with the two recorded imports.
The imaginary-square identity proves discriminant invariance under the two
generators, and native group induction gives invariance everywhere. Holomorphicity
gives continuity on the coarse quotient. The scalar lift's cusp correction and
the second function's corrected cusp germ are bounded; their bounds and the
negative imaginary part of the scalar lift give uniform discriminant divergence.
N18's high-cusp representatives transfer this to the compactified coarse sphere.
The existing minimum theorem gives an attained minimum; the constant shift adds
exactly its imaginary part, yielding the exact nonempty open admissible half-plane.
The only additional helper is private. No hypothesis, supplier change or return.

```text
14 public headers and 4 fixed definition bodies: textual PASS
lake.sh build Center.Native.Complex.Nondegeneracy
Build completed successfully (9079 jobs).
Separate importing consumer: 14 full written types and 4 representation equations, exit 0
Two full written supplier certificates: exit 0
14 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9606 jobs).
1004 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
closure of Center.Native.Complex.secondAffineFunction: 77254 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.secondAffineFunction: 77254 constants, 0 from modules with prefix Hopf
```

The last two lines complete the N23 closure checks. Source SHA-256:
`16a1f2eaa1b172e3c204e7776bed798be3ac5c7df550886e44303bafbcfb633b`.
**37 of 51 boundaries are complete.** Next: N27, the native period plane and
finite stabilizer characters, followed by N28, N29, N30, N33, N35, N38, N40,
N41, N44, N45, N46, N47 and N48. Final comprehensive checks and the PeriodPlane
closure remain due.

#### Actual supplier signatures used by N26

The following literal-type importing certificate compiled successfully; earlier
supplier certificates remain in force.

```lean
import Center.Native.Complex.Nondegeneracy
example : Function.Surjective Center.Native.baseMk := @Center.Native.baseMk_surjective
example : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (D : Set K) (hD : D.Finite) (hDn : D.Nonempty)
    (hX : Dᶜ.Nonempty) (f : {x : K // x ∉ D} → ℝ) (hf : Continuous f)
    (hdiv : ∀ A : ℝ, ∃ V : Set K, IsOpen V ∧ D ⊆ V ∧
      ∀ x : {x : K // x ∉ D}, x.val ∈ V → A < f x),
    ∃ x : {x : K // x ∉ D}, (∀ y, f x ≤ f y) ∧
      ∀ c : ℂ, (∀ y, 0 < f y + c.im) ↔ -f x < c.im := @ComplexGeometry.minimum_of_divergence
```


### N27 — the native period plane

**Complete in `158e7b39`.** All nine exact frozen outputs are implemented
in `Center/Native/Complex/PeriodPlane.lean`, with its sole recorded import.
The native matrix is holomorphic; its real restriction is the existing graph
period map after splitting the four coordinates into two blocks. N26 gives its
real bijectivity. The two matrix covariance equations give kernel covariance for
the generators; native group induction extends it to every group element, and
the inverse element gives equality of the planes. The frozen C2 matrix constructor
then yields the literal native period input and quotient frame. The native form
vanishes on the graph plane, and the existing inertia theorem gives signature
(1,1). Stabilizer invariance follows from full equivariance. At each finite fixed
point the affine equations force the stated values and zero increments. Explicit
triangular linear equivalences and shears diagonalize the quotient actions, with
characters `exp(4*pi*I/3)` and `I`.

All file-local helpers are private. The sole new warning preserves the frozen
unused `hc` binder in `finite_quotient_characters`. No new hypothesis, supplier
change or return.

```text
9 complete public headers and 6 fixed representation fields: textual PASS
lake.sh build Center.Native.Complex.PeriodPlane
Build completed successfully (9080 jobs).
Separate importing consumer: 9 full written types and 6 representation equations, exit 0
17 quoted supplier declarations checked; 9 additional full written types checked
9 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9607 jobs).
1013 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `3494380df00104115a9113a89ad071b28134153ca4f47256c3456532e57a0cb3`.
**38 of 51 boundaries are complete.** The PeriodPlane module and its constructed
input are implemented; its two closure checks are running. Next: N28, then N29,
N30, N33, N35, N38, N40, N41, N44, N45, N46, N47 and N48. Final comprehensive
checks remain due.

#### Actual supplier signatures used by N27

All 17 quoted supplier declarations were checked before implementation against
the following current types. Existing full-type certificates remain in force.

```text
Center.Native.Complex.PeriodInput : Type
Center.Native.Complex.PeriodInput.mk : (periods :
    ComplexGeometry.HolomorphicPeriodFamily.{0, 0, 0, 0, 0} (Fin 2 → ℂ) Center.Native.Complex.baseAtlas
      Center.Native.Complex.realForm) →
  (∀ (g : Center.Native.Γ),
      ComplexGeometry.Covariant.{0, 0, 0, 0, 0, 0, 0, 0} periods periods (fun z => HSMul.hSMul.{0, 0, 0} g z)
        (Center.Native.Complex.monodromy g)) →
    Center.Native.Complex.PeriodInput
Center.Native.Complex.PeriodInput.periods : Center.Native.Complex.PeriodInput →
  ComplexGeometry.HolomorphicPeriodFamily.{0, 0, 0, 0, 0} (Fin 2 → ℂ) Center.Native.Complex.baseAtlas
    Center.Native.Complex.realForm
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas.{0, 0} ℂ UpperHalfPlane
Center.Native.Complex.monodromy : Center.Native.Γ →
  ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Center.Native.E 4) (Center.Native.E 4)
Center.Native.Complex.realForm : ComplexGeometry.RealForm.{0, 0} (Center.Native.E 4) (Fin 4 → ℂ)
@ComplexGeometry.Atlas.charts.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, u_2} E X → ChartedSpace.{u_2, u_1} E X
@ComplexGeometry.Covariant.{u_1, u_2, u_3, u_4, u_5, u_6, u_7,
    u_8} : {B : Type u_4} →
  [inst : TopologicalSpace.{u_4} B] →
    {E : Type u_5} →
      [inst_1 : NormedAddCommGroup.{u_5} E] →
        [inst_2 : NormedSpace.{0, u_5} ℂ E] →
          {V : Type u_6} →
            [inst_3 : NormedAddCommGroup.{u_6} V] →
              [inst_4 : NormedSpace.{0, u_6} ℝ V] →
                {W : Type u_7} →
                  [inst_5 : NormedAddCommGroup.{u_7} W] →
                    [inst_6 : NormedSpace.{0, u_7} ℂ W] →
                      {F : Type u_8} →
                        [inst_7 : NormedAddCommGroup.{u_8} F] →
                          [inst_8 : NormedSpace.{0, u_8} ℂ F] →
                            {B' : Type u_1} →
                              [inst_9 : TopologicalSpace.{u_1} B'] →
                                {E' : Type u_2} →
                                  [inst_10 : NormedAddCommGroup.{u_2} E'] →
                                    [inst_11 : NormedSpace.{0, u_2} ℂ E'] →
                                      {V' : Type u_3} →
                                        [inst_12 : NormedAddCommGroup.{u_3} V'] →
                                          [inst_13 : NormedSpace.{0, u_3} ℝ V'] →
                                            {W' : Type u_7} →
                                              [inst_14 : NormedAddCommGroup.{u_7} W'] →
                                                [inst_15 : NormedSpace.{0, u_7} ℂ W'] →
                                                  {F' : Type u_8} →
                                                    [inst_16 : NormedAddCommGroup.{u_8} F'] →
                                                      [inst_17 : NormedSpace.{0, u_8} ℂ F'] →
                                                        {a : ComplexGeometry.Atlas.{u_4, u_5} E B} →
                                                          {a' : ComplexGeometry.Atlas.{u_1, u_2} E' B'} →
                                                            {R : ComplexGeometry.RealForm.{u_6, u_7} V W} →
                                                              {R' : ComplexGeometry.RealForm.{u_3, u_7} V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily.{u_4, u_5, u_6,
                                                                      u_7, u_8}
                                                                    F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2,
                                                                        u_3, u_7, u_8}
                                                                      F' a' R' →
                                                                    (B → B') →
                                                                      ContinuousLinearMap.{0, 0, u_6, u_3}
                                                                          (RingHom.id.{0} ℝ) V V' →
                                                                        Prop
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
@ComplexGeometry.HolomorphicPeriodFamily.plane.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R →
                                  B → Submodule.{0, u_4} ℂ W
@ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R →
                                  Type (max (max u_1 u_5) u_4)
@ComplexGeometry.QuotientFrame.mk.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R} →
                                  (domain : TopologicalSpace.Opens.{u_1} B) →
                                    (matrix : B → ContinuousLinearMap.{0, 0, u_4, u_5} (RingHom.id.{0} ℂ) W F) →
                                      ComplexGeometry.HolOn.{u_1, max u_5 u_4, u_2, max u_5 u_4}
                                          (ComplexGeometry.Atlas.charts.{u_1, u_2} a)
                                          inferInstance.{max (u_5 + 1) (u_4 + 1)} matrix ↑domain →
                                        (∀ (b : B),
                                            Membership.mem.{u_1, u_1} domain b →
                                              Function.Surjective.{u_4 + 1, u_5 + 1} ⇑(matrix b)) →
                                          (∀ (b : B),
                                              Membership.mem.{u_1, u_1} domain b →
                                                Eq.{u_4 + 1} (LinearMap.ker.{0, 0, u_4, u_5} ↑(matrix b))
                                                  (ComplexGeometry.HolomorphicPeriodFamily.plane.{u_1, u_2, u_3, u_4,
                                                      u_5}
                                                    P b)) →
                                            ComplexGeometry.QuotientFrame.{u_1, u_2, u_3, u_4, u_5} P
@ComplexGeometry.QuotientMatrixInput.{u_1, u_2, u_3, u_4, u_5,
    u_6} : {B : Type u_2} →
  [inst : TopologicalSpace.{u_2} B] →
    {E : Type u_3} →
      [inst_1 : NormedAddCommGroup.{u_3} E] →
        [inst_2 : NormedSpace.{0, u_3} ℂ E] →
          {V : Type u_4} →
            [inst_3 : NormedAddCommGroup.{u_4} V] →
              [inst_4 : NormedSpace.{0, u_4} ℝ V] →
                {W : Type u_5} →
                  [inst_5 : NormedAddCommGroup.{u_5} W] →
                    [inst_6 : NormedSpace.{0, u_5} ℂ W] →
                      {F : Type u_6} →
                        [inst_7 : NormedAddCommGroup.{u_6} F] →
                          [NormedSpace.{0, u_6} ℂ F] →
                            ComplexGeometry.Atlas.{u_2, u_3} E B →
                              ComplexGeometry.RealForm.{u_4, u_5} V W → Type (max (max (max (u_1 + 1) u_2) u_6) u_5)
@ComplexGeometry.QuotientMatrixInput.mk.{u_1, u_2, u_3, u_4, u_5,
    u_6} : {B : Type u_2} →
  [inst : TopologicalSpace.{u_2} B] →
    {E : Type u_3} →
      [inst_1 : NormedAddCommGroup.{u_3} E] →
        [inst_2 : NormedSpace.{0, u_3} ℂ E] →
          {V : Type u_4} →
            [inst_3 : NormedAddCommGroup.{u_4} V] →
              [inst_4 : NormedSpace.{0, u_4} ℝ V] →
                {W : Type u_5} →
                  [inst_5 : NormedAddCommGroup.{u_5} W] →
                    [inst_6 : NormedSpace.{0, u_5} ℂ W] →
                      {F : Type u_6} →
                        [inst_7 : NormedAddCommGroup.{u_6} F] →
                          [inst_8 : NormedSpace.{0, u_6} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_2, u_3} E B} →
                              {R : ComplexGeometry.RealForm.{u_4, u_5} V W} →
                                (Index : Type u_1) →
                                  (domain : Index → TopologicalSpace.Opens.{u_2} B) →
                                    (∀ (b : B), ∃ i, Membership.mem.{u_2, u_2} (domain i) b) →
                                      (matrix :
                                          Index → B → ContinuousLinearMap.{0, 0, u_5, u_6} (RingHom.id.{0} ℂ) W F) →
                                        (∀ (i : Index),
                                            ComplexGeometry.HolOn.{u_2, max u_6 u_5, u_3, max u_6 u_5}
                                              (ComplexGeometry.Atlas.charts.{u_2, u_3} a)
                                              inferInstance.{max (u_6 + 1) (u_5 + 1)} (matrix i) ↑(domain i)) →
                                          (∀ (i : Index) (b : B),
                                              Membership.mem.{u_2, u_2} (domain i) b →
                                                Function.Bijective.{u_4 + 1, u_6 + 1} fun v =>
                                                  (matrix i b) ((ComplexGeometry.RealForm.embed.{u_4, u_5} R) v)) →
                                            (∀ (i j : Index) (b : B),
                                                Membership.mem.{u_2, u_2} (domain i) b →
                                                  Membership.mem.{u_2, u_2} (domain j) b →
                                                    Eq.{u_5 + 1} (LinearMap.ker.{0, 0, u_5, u_6} ↑(matrix i b))
                                                      (LinearMap.ker.{0, 0, u_5, u_6} ↑(matrix j b))) →
                                              ComplexGeometry.QuotientMatrixInput.{u_1, u_2, u_3, u_4, u_5, u_6} a R
@ComplexGeometry.RealForm.embed.{u_1,
    u_2} : {V : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} V] →
    [inst_1 : NormedSpace.{0, u_1} ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup.{u_2} W] →
          [inst_3 : NormedSpace.{0, u_2} ℂ W] →
            ComplexGeometry.RealForm.{u_1, u_2} V W → ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} ℝ) V W
@ComplexGeometry.complexify.{u_1, u_2,
    u_3} : {V : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} V] →
    [inst_1 : NormedSpace.{0, u_2} ℝ V] →
      {W : Type u_3} →
        [inst_2 : NormedAddCommGroup.{u_3} W] →
          [inst_3 : NormedSpace.{0, u_3} ℂ W] →
            {V' : Type u_1} →
              [inst_4 : NormedAddCommGroup.{u_1} V'] →
                [inst_5 : NormedSpace.{0, u_1} ℝ V'] →
                  {W' : Type u_3} →
                    [inst_6 : NormedAddCommGroup.{u_3} W'] →
                      [inst_7 : NormedSpace.{0, u_3} ℂ W'] →
                        ComplexGeometry.RealForm.{u_2, u_3} V W →
                          ComplexGeometry.RealForm.{u_1, u_3} V' W' →
                            ContinuousLinearMap.{0, 0, u_2, u_1} (RingHom.id.{0} ℝ) V V' →
                              ContinuousLinearMap.{0, 0, u_3, u_3} (RingHom.id.{0} ℂ) W W'
@ComplexGeometry.ofQuotientMatrices.{u_1, u_2, u_3, u_4, u_5,
    u_6} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            (a : ComplexGeometry.Atlas.{u_1, u_2} E B) →
                              (R : ComplexGeometry.RealForm.{u_3, u_4} V W) →
                                ComplexGeometry.QuotientMatrixInput.{u_6, u_1, u_2, u_3, u_4, u_5} a R →
                                  [FiniteDimensional.{0, u_2} ℂ E] →
                                    [FiniteDimensional.{0, u_3} ℝ V] →
                                      [FiniteDimensional.{0, u_4} ℂ W] →
                                        [FiniteDimensional.{0, u_5} ℂ F] →
                                          ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R
```

The additional landed inputs have the following full written certificate, which
compiled successfully from the production module.

```lean
import Center.Native.Complex.PeriodPlane
open scoped Matrix
open Center.Native Center.Native.Complex ComplexGeometry
example : ∀ (t u v : ℂ) (x : Fin 4 → ℂ),
    x ∈ nativeGraphPlane t u v ↔ x 2 = -6*u*x 0-t*x 1 ∧ x 3 = -v*x 0-u*x 1 := @nativeGraphPlane_mem
example : a₁ • nativeFirstPoint = nativeFirstPoint ∧ a₂ • nativeSecondPoint = nativeSecondPoint := @nativeVertices_fixed
example : ∀ {n : ℕ} (D : LatticeData n), Γ →* (Matrix (Fin n) (Fin n) ℤ)ˣ := @LatticeData.linRep
example : ∀ {n : ℕ} (D : LatticeData n), (Matrix (Fin n) (Fin n) ℤ)ˣ := @LatticeData.A₁unit
example : ∀ {n : ℕ} (D : LatticeData n), (Matrix (Fin n) (Fin n) ℤ)ˣ := @LatticeData.A₂unit
example : ∀ {n : ℕ} (D : LatticeData n), D.linRep a₁=D.A₁unit := @LatticeData.linRep_a₁
example : ∀ {n : ℕ} (D : LatticeData n), D.linRep a₂=D.A₂unit := @LatticeData.linRep_a₂
example : paperData.A₁=A₁ := @paperData_A₁
example : paperData.A₂=A₂ := @paperData_A₂
```


### Verification through N27

At `158e7b39`, the standard build completed successfully (9972 jobs), the chain
completed successfully (9675 jobs), and the audits completed successfully
(9919 jobs). All 10240 reported axiom sets are permitted. Census rerun:
`ratchet PASS: 38 <= baseline 1648`. These checks precede N28.

```text
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Hopf
```

The required PeriodPlane target and its native-only closure are complete.
N28 is in progress in scratch, with no current return.


### N28 — the actual open center and its fibres

**Complete in `49c6c330`.** All twelve frozen outputs are implemented
in `Center/Native/Complex/PeriodOpenCenter.lean`, with both recorded imports.
The landed C2 period atlas supplies smooth compatibility, holomorphic projection
and holomorphic deck action. Invariant descent makes the normalized coarse
homeomorphism holomorphic, and the curve inverse theorem makes it biholomorphic.
The native affine quotient homeomorphism restricts to the literal fibres, giving
the required residual-lattice fibre homeomorphism and its exact representative
equation. The existing fibre theorem supplies the compact complex quotient;
transporting its atlas across this identification gives the holomorphic inclusion
into the actual open center. The residual stabilizer action is free by the exact
extension theorem. All local helpers are private. No warning, hypothesis,
supplier change or return.

```text
12 complete public headers and 3 fixed definition bodies: textual PASS
lake.sh build Center.Native.Complex.PeriodOpenCenter
Build completed successfully (9082 jobs).
Separate importing consumer: 12 full written types and 3 representation equations, exit 0
11 quoted supplier declarations checked; 8 additional full written types checked
12 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9608 jobs).
1025 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `00c6f33a667565dc2fa0bd4f0306f11a9ab055aa5be44d3ace88b685b87c72d2`.
**39 of 51 boundaries are complete.** Next: N29, followed by N30, N33, N35,
N38, N40, N41, N44, N45, N46, N47 and N48. The PeriodPlane target and its
native-only closure are complete; final comprehensive checks remain due.

#### Actual supplier signatures used by N28

All eleven quoted supplier declarations checked before implementation:

```text
Center.Native.Complex.PeriodInput.periods : Center.Native.Complex.PeriodInput →
  ComplexGeometry.HolomorphicPeriodFamily.{0, 0, 0, 0, 0} (Fin 2 → ℂ) Center.Native.Complex.baseAtlas
    Center.Native.Complex.realForm
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas.{0, 0} ℂ UpperHalfPlane
Center.Native.Complex.coarseBaseAtlas : ComplexGeometry.Atlas.{0, 0} ℂ Center.Native.BaseOrbifold
Center.Native.Complex.periodOpenAtlas : Center.Native.Complex.PeriodInput →
  ComplexGeometry.Atlas.{0, 0} (EuclideanSpace.{0, 0} ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.realForm : ComplexGeometry.RealForm.{0, 0} (Center.Native.E 4) (Fin 4 → ℂ)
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
@ComplexGeometry.Bihol.{u_1, u_2, u_3,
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
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → Homeomorph.{u_1, u_2} X Y → Prop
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
@ComplexGeometry.vectorAtlas.{u_1, u_2, u_3, u_4,
    u_5} : {B : Type u_1} →
  [inst : TopologicalSpace.{u_1} B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup.{u_2} E] →
        [inst_2 : NormedSpace.{0, u_2} ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup.{u_3} V] →
              [inst_4 : NormedSpace.{0, u_3} ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup.{u_4} W] →
                    [inst_6 : NormedSpace.{0, u_4} ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup.{u_5} F] →
                          [inst_8 : NormedSpace.{0, u_5} ℂ F] →
                            {a : ComplexGeometry.Atlas.{u_1, u_2} E B} →
                              {R : ComplexGeometry.RealForm.{u_3, u_4} V W} →
                                ComplexGeometry.HolomorphicPeriodFamily.{u_1, u_2, u_3, u_4, u_5} F a R →
                                  [FiniteDimensional.{0, u_2} ℂ E] →
                                    [FiniteDimensional.{0, u_3} ℝ V] →
                                      [FiniteDimensional.{0, u_4} ℂ W] →
                                        [FiniteDimensional.{0, u_5} ℂ F] →
                                          ComplexGeometry.Atlas.{max u_3 u_1, max u_5 u_2} (Prod.{u_2, u_5} E F)
                                            (Prod.{u_1, u_3} B V)
```

The additional landed inputs have the following full written certificate, checked
from the production module. Existing certificates remain in force.

```lean
import Center.Native.Complex.PeriodOpenCenter
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7
example : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Smooth (ComplexGeometry.Atlas.charts (Center.Native.Complex.periodOpenAtlas P))
      Center.Native.instChartedSpaceOpenCenter id ∧
    ComplexGeometry.Smooth Center.Native.instChartedSpaceOpenCenter
      (ComplexGeometry.Atlas.charts (Center.Native.Complex.periodOpenAtlas P)) id := @Center.Native.Complex.open_real_compatible

example : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol (ComplexGeometry.Atlas.charts (Center.Native.Complex.periodOpenAtlas P))
    (ComplexGeometry.Atlas.charts Center.Native.Complex.coarseBaseAtlas) Center.Native.baseProjection := @Center.Native.Complex.open_projection_holomorphic

example : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol
    (ComplexGeometry.Atlas.charts (ComplexGeometry.vectorAtlas P.periods))
    (ComplexGeometry.Atlas.charts (Center.Native.Complex.periodOpenAtlas P)) Center.Native.openCenterMk := @Center.Native.Complex.openCenterMk_holomorphic

example : ∀ (P : Center.Native.Complex.PeriodInput) (g : ↥Center.Native.DeckGroup),
  ComplexGeometry.Hol
    (ComplexGeometry.Atlas.charts (ComplexGeometry.vectorAtlas P.periods))
    (ComplexGeometry.Atlas.charts (ComplexGeometry.vectorAtlas P.periods)) fun p =>
    HSMul.hSMul g p := @Center.Native.Complex.deck_holomorphic

example : ∀ (g : Center.Native.Γ),
  ComplexGeometry.Hol (ComplexGeometry.Atlas.charts Center.Native.Complex.baseAtlas)
    (ComplexGeometry.Atlas.charts Center.Native.Complex.baseAtlas) fun z => HSMul.hSMul g z := @Center.Native.Complex.gamma_holomorphic

example : ∀ {S : Type u_2} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u_1} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S)
  (hG :
    ∀ (g : G),
      ComplexGeometry.Hol (ComplexGeometry.Atlas.charts a)
        (ComplexGeometry.Atlas.charts a) fun p => HSMul.hSMul g p)
  (f : S → ℂ),
  ComplexGeometry.Hol (ComplexGeometry.Atlas.charts a) (inferInstance : ChartedSpace ℂ ℂ) f →
    (∀ (g : G) (p : S), Eq (f (HSMul.hSMul g p)) (f p)) →
      ∃ F,
        ComplexGeometry.Hol
            (ComplexGeometry.Atlas.charts (ComplexGeometry.surfaceQuotientAtlas a hG))
            (inferInstance : ChartedSpace ℂ ℂ) F ∧
          ∀ (p : S), Eq (F ⟦p⟧) (f p) := @ComplexGeometry.surface_invariant_descent

example : ∀ {X : Type u_1} [inst : TopologicalSpace X] {Y : Type u_2} [inst_1 : TopologicalSpace Y]
  (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (e : OpenPartialHomeomorph X Y),
  ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts a)
      (ComplexGeometry.Atlas.charts b) (↑e)
      (PartialEquiv.source
        (PartialHomeomorph.toPartialEquiv (OpenPartialHomeomorph.toPartialHomeomorph e))) →
    ComplexGeometry.HolOn (ComplexGeometry.Atlas.charts b)
      (ComplexGeometry.Atlas.charts a) (↑(OpenPartialHomeomorph.symm e))
      (PartialEquiv.target
        (PartialHomeomorph.toPartialEquiv (OpenPartialHomeomorph.toPartialHomeomorph e))) := @ComplexGeometry.liftGerm_curve_inverse

example : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type u_2}
  [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] {N : Type u_3}
  [inst_4 : TopologicalSpace N] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  (h : Homeomorph M N),
  letI := ManifoldAtlasTransport.chartedSpace (H := E) h
  ∃ e : Diffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) M N 1, Eq (Diffeomorph.toHomeomorph e) h := @ComplexManifold.transport_biholomorph

end
```


### N29 — exact freedom of the graph functions

**Complete in `96d2160f`.** Both exact frozen theorems are implemented
in `Center/Native/Complex/Freedom.lean` with the sole recorded import. The three
normalized functions are unique by N17, N22 and N23. N23's constant-freedom
equivalence and N26's exact admissibility criterion give the unique admissible
constant parametrizing every nondegenerate solution. There are no helpers, new
suppliers, warnings, hypotheses or returns.

```text
2 complete public headers: textual PASS
lake.sh build Center.Native.Complex.Freedom
Build completed successfully (9080 jobs).
Separate importing consumer: 2 full written types, exit 0
2 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9609 jobs).
1027 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `db7f9e10c169d5555a6bc5a1f60c28e7893e9b15aa2f874ad9120bbe272dc4a9`.
**40 of 51 boundaries are complete.** Next: N30, then N33, N35, N38, N40,
N41, N44, N45, N46, N47 and N48. The PeriodPlane target and closure are complete;
final comprehensive checks remain due.


### N30 — the marked logarithmic periods

**Complete in `4bcb7b7a`.** All nineteen outputs, including the
NativeCuspData constructor and projections, are implemented in
`Center/Native/Complex/CuspFrame.lean` with the sole recorded import.
The common radius is smaller than the three analytic germ radii, one and the
exponential threshold for their common cusp height. The exact norm of the native
exponential makes the expansions hold at every point satisfying the recorded
norm bound. Adding the constant to the normalized second germ gives `b 0 = c`.
Substitution gives the original four period columns. Exponential periodicity gives
the monodromy shift identity. The literal native nilpotent is square-zero, so its
exponential series has just two terms; matrix multiplication proves the positive
exponential untwisting identity. All three local helpers are private. No warning,
new supplier, hypothesis or return.

```text
6 complete public headers, full structure and 2 fixed definition bodies: textual PASS
lake.sh build Center.Native.Complex.CuspFrame
Build completed successfully (9081 jobs).
Separate importing consumer: 19 full written types and 2 representation equations, exit 0
19 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9610 jobs).
1046 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `bc5c429e29b8b55c25d14668be7b5a78c95231bc1d1bb58d47354f39e5a8dbd5`.
**41 of 51 boundaries are complete.** Next: N33, then N35, N38, N40, N41,
N44, N45, N46, N47 and N48. The PeriodPlane target and closure are complete;
final comprehensive checks remain due.


### N33 — the native affine cusp gauge

**Complete in `7deda689`.** All nine frozen outputs are implemented in
`Center/Native/Complex/CuspGauge.lean` with the exact two imports and context.
The native nilpotent and logarithmic period matrices induce continuous linear
maps. The polynomial gauge is holomorphic on the recorded strip. The exact
peripheral affine identity follows from the square-zero nilpotent and the
logarithmic monodromy identity. A constant real translation cannot conjugate the
peripheral lift to an integral translation: its first coordinate differs by
minus one twelfth. Six local helpers are private. The frozen unused `hz` binder
produces the expected linter warning. No hypothesis, supplier edit or return.

```text
9 complete public headers and 2 fixed definition bodies: textual PASS
lake.sh build Center.Native.Complex.CuspGauge
Build completed successfully (9083 jobs).
Separate importing consumer: 9 full written types and 2 representation equations, exit 0
9 public axiom sets permitted
Additional supplier certificates: 4 full written types, exit 0
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9612 jobs).
1055 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Actual supplier signatures (ruling (f)); the earlier N27 certificates also cover
the quoted real form and embedding:

```lean
import Center.Native.Complex.CuspFrame
import Lib.Geometry.Complex.Cusp.AffineGauge
noncomputable section
open Center.Native Center.Native.Complex ComplexGeometry
example : RealForm (E 4) (Fin 4 → ℂ) := @realForm
example : ∀ (p : Total 4), liftHomeo₀ p = (baseAction a₀ p.1, M₀ℝ.mulVec p.2 + paperData.cuspShift) := @liftHomeo₀_apply
example : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (N : E →L[ℂ] E) (d : E) (U : Set ℂ) (P : ℂ → E →L[ℂ] F)
  (hP : DifferentiableOn ℂ P U), DifferentiableOn ℂ (fun s => P s (affineCuspPolynomial N d s)) U := @affineCuspGauge_holomorphic
example : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (N : E →L[ℂ] E) (hN : N.comp N = 0) (d : E) (P : ℂ → E →L[ℂ] F)
  (hP : ∀ s x, P (s+1) (x + N x) = P s x) (s : ℂ) (x : E),
  P (s+1) (x + N x + d) - P (s+1) (affineCuspPolynomial N d (s+1)) =
  P s x - P s (affineCuspPolynomial N d s) := @affineCuspGauge_shift
end
```

Source SHA-256: `b0da1938202e35447da239fcb88ac7fb249f4605f8ff6b5d9e991e4175e59155`.
**42 of 51 boundaries are complete.** Next: N35, then N38, N40, N41,
N44, N45, N46, N47 and N48. The PeriodPlane target and closure are complete;
final comprehensive checks remain due.


### N35 — simultaneous native cusp data

**Complete in `f94c502b`.** All twenty-three frozen outputs are
implemented in `Center/Native/Complex/CuspInput.lean` with the exact imports and
context. The actual cusp coordinate identifies the logarithmic period data with
the global nondegenerate graph. The integral exchange has inverse operator norm
one, giving the recorded lower bound from the existing exponential quotient.
A compact smaller disc bounds all imaginary correction entries by K; the explicit
exponential radius gives the logarithmic entry bound. The real kernel/range
are the literal last-coordinate plane. Square-zero exponentiation and the
marked matrix identity give the untwisted kernel. The analytic first-order
expansion, affine gauge, and exponential biholomorphism hold together on the
chosen disc. No production warning, hypothesis, supplier edit or return.

Three N33 access lemmas expose the already proved strip/disc, square-zero and
monodromy facts; all prior N33 source is verbatim. Their importing full-type
certificates and axiom probes pass. No additional external supplier: all quoted
C2 interfaces and the native affine lift have earlier checked certificates.

```text
7 complete public headers, full structure, 3 fixed bodies and 5 data fields: textual PASS
lake.sh build Center.Native.Complex.CuspInput
Build completed successfully (9087 jobs).
Separate importing consumer: 26 full written types and 6 representation equations, exit 0
23 frozen outputs and 3 access lemmas: 26 permitted axiom sets
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9616 jobs).
1081 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `48afdffa3e9eb52e36335a37cfa3101779205dce98528fdaa96bd874506574b9`.
**43 of 51 boundaries are complete.** Next: N38, then N40, N41,
N44, N45, N46, N47 and N48. The PeriodPlane target and closure are complete;
final comprehensive checks remain due.


### N38 — the native height-one fan

**Complete in `deb99c3f`.** All sixteen frozen outputs are implemented
in `Center/Native/Complex/Fan.lean` with the two recorded imports and exact context.
The two ray determinants are +1 and -1. Reordering their unimodular bases places
any chosen face first. A supporting linear functional cuts out precisely its
zero rays. The landed native separation lemma shows that an intersection uses
only common rays, and the native dual basis excludes the unselected rays.
These give the complete smooth fan on the recorded set-valued index, including
all faces, with countability and height one. Images under the real lattice shears
give its permutation action. The translation label, full lattice image and
literal existing collar shift are checked. The existing unit-action theorem
gives filled-chart biholomorphy. All local helpers are private. The one expected
warning asks for `theorem` in place of the frozen `def nativeFanHeightOne`; the
frozen declaration kind is preserved. No new hypothesis, supplier edit or return.

```text
16 complete public headers, 4 fixed bodies and 1 unit field: textual PASS
lake.sh build Center.Native.Complex.Fan
Build completed successfully (9090 jobs).
Separate importing consumer: 16 full written types and 5 representation equations, exit 0
16 public axiom sets permitted
Additional supplier certificates: 19 full written types, exit 0
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9619 jobs).
1097 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Actual supplier signatures (ruling (f)); the certificates include the available
face API, while the construction uses the native rays, pairings, separation,
shifts and real shear equivalence directly:

```lean
import Center.Native.Complex.CuspInput
import Lib.Geometry.Complex.Toric.UnitAction
noncomputable section
example : Center.Native.ToricCap.Tri → Fin 3 → Center.Native.ToricCap.N := @Center.Native.ToricCap.ray
example : Center.Native.ToricCap.Tri → Fin 3 → Center.Native.ToricCap.M := @Center.Native.ToricCap.dual
example : Center.Native.ToricCap.M → Center.Native.ToricCap.N → ℤ := @Center.Native.ToricCap.pair
example : ∀ (σ : Center.Native.ToricCap.Tri) (i : Fin 3), Center.Native.ToricCap.ray σ i 2 = 1 := @Center.Native.ToricCap.ray_height
example : ∀ (σ : Center.Native.ToricCap.Tri) (i j : Fin 3),
  Center.Native.ToricCap.pair (Center.Native.ToricCap.dual σ i) (Center.Native.ToricCap.ray σ j) =
    if i = j then 1 else 0 := @Center.Native.ToricCap.pair_dual_ray
example : ∀ (σ σ' : Center.Native.ToricCap.Tri) (j : Fin 3),
  (∀ (i : Fin 3), Center.Native.ToricCap.ray σ i ≠ Center.Native.ToricCap.ray σ' j) →
    ∃ m,
      (∀ (i : Fin 3), Center.Native.ToricCap.pair m (Center.Native.ToricCap.ray σ i) ≤ 0) ∧
        (∀ (k : Fin 3), 0 ≤ Center.Native.ToricCap.pair m (Center.Native.ToricCap.ray σ' k)) ∧
          0 < Center.Native.ToricCap.pair m (Center.Native.ToricCap.ray σ' j) := @Center.Native.ToricCap.exists_separating
example : ∀ (σ : Center.Native.ToricCap.Tri),
  Function.Injective (Center.Native.ToricCap.ray σ) := @Center.Native.ToricCap.ray_injective
example : ℤ × ℤ → Center.Native.ToricCap.Tri → Center.Native.ToricCap.Tri := @Center.Native.ToricCap.shift
example : ℤ × ℤ → Center.Native.ToricCap.N → Center.Native.ToricCap.N := @Center.Native.ToricCap.latticeShift
example : ∀ (μ : ℤ × ℤ) (σ : Center.Native.ToricCap.Tri) (i : Fin 3),
  Center.Native.ToricCap.ray (Center.Native.ToricCap.shift μ σ) i =
    Center.Native.ToricCap.latticeShift μ (Center.Native.ToricCap.ray σ i) := @Center.Native.ToricCap.ray_shift
example : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n), σ.IsFace σ := @ComplexGeometry.SmoothCone.IsFace.refl
example : ∀ {n : ℕ} {σ τ : ComplexGeometry.SmoothCone n},
  σ.IsFace τ → σ.realCone ⊆ τ.realCone := @ComplexGeometry.SmoothCone.IsFace.subset
example : ∀ {n : ℕ} {σ σ' τ : ComplexGeometry.SmoothCone n},
  σ.realCone = σ'.realCone → (σ.IsFace τ ↔ σ'.IsFace τ) := @ComplexGeometry.SmoothCone.IsFace.congr_left
example : ∀ {n : ℕ} {σ τ τ' : ComplexGeometry.SmoothCone n},
  τ.realCone = τ'.realCone → (σ.IsFace τ ↔ σ.IsFace τ') := @ComplexGeometry.SmoothCone.IsFace.congr_right
example : ∀ {n : ℕ} {σ τ υ : ComplexGeometry.SmoothCone n},
  σ.IsFace τ → τ.IsFace υ → σ.IsFace υ := @ComplexGeometry.SmoothCone.IsFace.trans
example : ∀ {n : ℕ} {σ τ υ κ : ComplexGeometry.SmoothCone n},
  σ.IsFace υ → τ.IsFace υ → κ.realCone = σ.realCone ∩ τ.realCone → κ.IsFace υ := @ComplexGeometry.SmoothCone.IsFace.inter
example : ∀ {n : ℕ} {σ τ υ : ComplexGeometry.SmoothCone n},
  σ.IsFace υ → σ.realCone ⊆ τ.realCone → τ.realCone ⊆ υ.realCone → σ.IsFace τ := @ComplexGeometry.SmoothCone.IsFace.intermediate
example : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n) (i : Fin n),
  ↑i < σ.dimension → (fun j => ↑(σ.basis i j)) ∈ σ.realCone := @ComplexGeometry.SmoothCone.ray_mem
end
```

```lean
import Lib.Geometry.Complex.Toric.UnitAction
noncomputable section
example : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ),
    (Fin (r+1) → ℝ) ≃ₗ[ℝ] (Fin (r+1) → ℝ) := @ComplexGeometry.realShearEquiv
end
```

Source SHA-256: `828b88723558466a075b038cccc9b256414fe4c097c1be7f5ed91901386356b7`.
**44 of 51 boundaries are complete.** Next: N40, then N41, N44, N45,
N46, N47 and N48. The PeriodPlane target and closure are complete.

The comprehensive checks were rerun at the preceding N35 commit `f94c502b`:
standard `Build completed successfully (9977 jobs).`, chain
`Build completed successfully (9675 jobs).`, audits
`Build completed successfully (9919 jobs).`; 10308 axiom sets permitted;
census `ratchet PASS: 38 <= baseline 1648`. These precede the N38 production
change; the final comprehensive checks remain due.


### N40 — existence of the native marked period plane

**Complete in `46cb22e7`.** All five frozen outputs are implemented in
`Center/Native/Complex/Existence.lean` with the exact imports and context.
The native linear equivalences form the actual monodromy representation and
preserve the full integral lattice. The native cusp homeomorphism restricts to
the required positive logarithmic strip. Its primitive translation property on
that strip follows from a sufficiently high point and the existing precise
invariance theorem. The original ordered integral, real and complex bases give
the exact B₀ monodromy block and marked period frame. The correction germ and
quantitative unit estimate are those already constructed. Choosing an admissible
constant gives the unconditional marked plane, Hermitian inertia (1,1), and
actual open-center holomorphic projection and smooth compatibility. All local
helpers are private. No production warning, hypothesis, supplier edit or return.

```text
5 complete public headers: textual PASS
lake.sh build Center.Native.Complex.Existence
Build completed successfully (9094 jobs).
Separate importing consumer: 5 full written types and 2 representation equations, exit 0
5 public axiom sets permitted
Additional supplier certificates: 9 full written types, exit 0
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9621 jobs).
1102 registered-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Actual supplier signatures (ruling (f)); several renew earlier certificates.
All quoted C2 interfaces have preceding certificates in this receipt.

```lean
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.PeriodPlane.MarkedCusp
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
open Center.Native Center.Native.Complex ComplexGeometry
example : Γ → E 4 ≃L[ℝ] E 4 := @nativeLinearEquiv
example : ∀ (g : Γ) (x : E 4), nativeLinearEquiv g x=(paperData.linRepReal g).mulVec x := @nativeLinearEquiv_apply
example : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (l : Fin n → ℤ),
    (realMat A).mulVec (realVec l)=realVec (A.mulVec l) := @realMat_mulVec_realVec
example : ∀ {n : ℕ} (D : LatticeData n) (g h : Γ),
    D.linRepReal (g*h)=D.linRepReal g*D.linRepReal h := @LatticeData.linRepReal_mul
example : ∀ {n : ℕ} (D : LatticeData n), D.linRepReal 1=1 := @LatticeData.linRepReal_one
example : ∀ (n : ℤ) (z : UpperHalfPlane), cuspParameter (a₀^n • z)=cuspParameter z+n := @cuspParameter_zpow
example : ∀ (g : Γ),
    (∃ z,2 < (nativeTriangleCusp z : ℂ).im ∧ 2 < (nativeTriangleCusp (g • z) : ℂ).im) →
      g ∈ Subgroup.zpowers (a₁*a₂)⁻¹ := @nativeTriangleCusp_precisely_invariant
example : paperData.linRepReal a₀=M₀ℝ := @paperData_linRepReal_a₀
example : ∀ (g : Γ), Hol baseAtlas.charts baseAtlas.charts (fun z : UpperHalfPlane => g • z) := @gamma_holomorphic
end
```

Source SHA-256: `37bf8fed1a8281aefab5fee95cee4125d7096098b21ade10fdb44d797d40bc27`.
**45 of 51 boundaries are complete.** Next: N41, then N44, N45,
N46, N47 and N48. The PeriodPlane target and closure are complete;
final comprehensive checks remain due.


### N41 — real-valued holomorphy and native cusp asymptotics

**Complete in `5d721775`.** The FREE constancy theorem is implemented
in `Lib/Geometry/Complex/Surface/RealValued.lean`; the four charged outputs are in
`Center/Native/Complex/CuspScope.lean`. Both have the recorded context and imports.
Centered curve charts and the standard complex open-mapping constancy theorem
give local constancy, then connectedness gives a global real constant.
For the radial map, division by the nonzero coordinate would give a real-valued
holomorphic function on a small tangent disc. Constancy at three positive radii
forces incompatible exponential identities. The native nilpotent pairing is
computed directly. The bounded cusp correction gives the entrywise O(1) error
from the exact diagonal leading term. The frozen `hR` binder produces the expected
unused-variable warning. No helper, new supplier, hypothesis or return.

```text
5 complete public headers and 1 fixed definition body: textual PASS
lake.sh build Lib.Geometry.Complex.Surface.RealValued Center.Native.Complex.CuspScope
Build completed successfully (9092 jobs).
Separate importing consumer: 5 full written types and 1 representation equation, exit 0
5 public axiom sets permitted
lake.sh build Lib Lib.AxiomAudit Center Center.Proof.AxiomAudit
Build completed successfully (9792 jobs).
7516 registered-root axiom sets permitted (6410 Lib; 1106 Center)
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source `Lib/Geometry/Complex/Surface/RealValued.lean` SHA-256: `76fd2e4f2db4a8edb5a034ac6eb02d8886248adea3304c83ed31bd6c525398b0`.
Source `Center/Native/Complex/CuspScope.lean` SHA-256: `776de21ac2a8598f1cfbdaa40a0e0fda6ccb1d07e20be4031ec7d87392764d0d`.

**46 of 51 boundaries are complete.** Next: N44, then N45, N46, N47 and N48.
The PeriodPlane target and closure are complete; final comprehensive checks remain due.


### N44 — complex cusp polynomial and affine lift

**Complete in `7073ca3d`.** All fifteen frozen outputs are implemented
in `Center/Native/Complex/CuspLift.lean`, with the exact import and both recorded
namespace contexts. The polynomial shift and nilpotent shift are computed in
the original four coordinates. The logarithmic frame, product shifts and literal
peripheral lift retain their original matrices and maps. Expanding the polynomial
period proves the gauge vector formula; period covariance and exponential
periodicity give its exact shift formula. No helper, new supplier, hypothesis or
return; previously checked supplier types are reused.

```text
15 complete public headers and 5 fixed definition bodies: textual PASS
lake.sh build Center.Native.Complex.CuspLift
Build completed successfully (9084 jobs).
Separate importing consumer: 15 full written types and 5 representation equations, exit 0
15 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9624 jobs).
1121 registered Center-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `2bc95c64fd135a8aea6529b8e16048abe0548610690e35d831e9d0e691b193fc`.

**47 of 51 boundaries are complete.** Next: N45, then N46, N47 and N48.
The PeriodPlane target and closure are complete; final comprehensive checks remain due.


### N45 — specified annular comparison

**Complete in `95024b40`.** All 51 frozen outputs are implemented in
`Center/Native/Complex/AnnularComparison.lean`, with the four exact imports and
recorded context. The parameter interval has compact positive closure inside
the cusp disc. The native collar and cusp embedding give the literal annuli
with their inherited charts. Real periods descend through the original integer
lattice and mapping-torus gluing to the prescribed comparison and its inverse.
The logarithmic period chart and affine gauge give the holomorphic cusp
identification. The actual smooth collar transition and a smooth translation
of logarithmic fibre coordinates prove smoothness in both directions. The
original logarithmic parametrization and real period inverse give exactly the
recorded boundary identity. No filled extension, new hypothesis or return.
All unrecorded helpers are private; no supplier source is changed.

```text
42 complete public declaration headers, 24 fixed definition bodies,
and the parameter structure: textual PASS
lake.sh build Center.Native.Complex.AnnularComparison
Build completed successfully (9095 jobs).
Separate importing consumer: 51 full written types, exit 0
51 public axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9626 jobs).
1172 registered Center-root axiom sets permitted
Lib / Shared / Center isolation: 0 / 0 / 0
Proof stand-ins: 0; git diff --check: PASS
```

Source SHA-256: `9268dd599630e49a6fb6fdbeb1428394e54f952a94facd09fc3fda4daa39ef06`.

#### Actual supplier signatures used by N45

The following 72 full written type certificates were checked against the
actual constants through the four frozen imports. They include the quotient
charts, real period frames, native collar coordinates, smooth overlap, and
representation accessors. All five certificate files exit 0. Earlier supplier
certificates remain in force. These are current-HEAD inputs under ruling (f);
there is no mismatch or new assumption.

```lean
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.RealGauge
import Center.Native.Complex.CuspLift
example : ∀ {u : Fin 3 → ℂ},
  (∀ (k : Fin 3), u k ≠ 0) → Center.Native.ToricCap.height (Center.Native.ToricCap.torusMk u) = u 2 := @Center.Native.ToricCap.height_torusMk
example : ∀ (p : (Fin 4 → ℝ) × ℝ × ℝ) (k : Fin 3), Center.Native.ToricCap.param p k ≠ 0 := @Center.Native.ToricCap.param_ne_zero
example : ∀ {p : (Fin 4 → ℝ) × ℝ × ℝ},
  0 < p.2.2 → ‖Center.Native.ToricCap.param p 2‖ = p.2.2 := @Center.Native.ToricCap.norm_param_two
example : Continuous Center.Native.ToricCap.capHeight := @Center.Native.ToricCap.continuous_capHeight
example : ∀ (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  ‖Center.Native.ToricCap.capHeight (Center.Native.ToricCap.collar q)‖ = ↑q.2 := @Center.Native.ToricCap.norm_capHeight_collar
example : Topology.IsOpenEmbedding Center.Native.ToricCap.collar := @Center.Native.ToricCap.collar_isOpenEmbedding
example : ∀ {p : Center.Native.ToricCap.Cap},
  Center.Native.ToricCap.capHeight p ≠ 0 → ∃ q, Center.Native.ToricCap.collar q = p := @Center.Native.ToricCap.exists_collar_eq
example : ∀ (x : Fin 4 → ℝ) (s : ℝ) (r : ↑Center.Native.Collar),
  Center.Native.ToricCap.collar (Quotient.mk'' (Center.Native.toTorus x, s), r) =
    Center.Native.ToricCap.collarLift x s r := @Center.Native.ToricCap.collar_mk_toTorus
example : ∀ (y : Center.Native.ToricCap.Tube),
  Center.Native.ToricCap.capHeight (Center.Native.ToricCap.capMk y) = Center.Native.ToricCap.tubeHeight y := @Center.Native.ToricCap.capHeight_capMk
example : ∀ {R : ℝ} (hR : 0 < R),
  Center.Native.HoroballPreciselyInvariant R → Topology.IsOpenEmbedding (Center.Native.cuspEnd R hR) := @Center.Native.cuspEnd_isOpenEmbedding
example : ∀ {R : ℝ}, 1 / 2 ≤ R → Center.Native.HoroballPreciselyInvariant R := @Center.Native.horoballPreciselyInvariant
example : ∀ (R : ℝ) (hR : 0 < R) (s : ℝ) (t : ↑Center.Native.Collar),
  ↑(Center.Native.cuspCoord (Center.Native.horoPoint R hR s t)) = ↑(s / 2) + ↑(R / ↑t) * Complex.I := @Center.Native.cuspCoord_horoPoint
example : ∀ (R : ℝ) (hR : 0 < R) {X : Type} [TopologicalSpace X] {f : X → ℝ} {g : X → Center.Native.Collar},
    Continuous f → Continuous g → Continuous (fun x => Center.Native.horoPoint R hR (f x) (g x)) := @Center.Native.Continuous.horoPoint
example : ∀ (R : ℝ) (hR : 0 < R) (p : Center.Native.HoroTotal R),
    Center.Native.cuspEnd R hR (Center.Native.cuspEndHomeo R hR (Center.Native.cuspEndMk R p))=Center.Native.openCenterMk p.val := @Center.Native.cuspEnd_cuspEndHomeo
example : ∀ (R : ℝ) (hR : 0 < R) (q : (Center.Native.E 4 × ℝ) × Center.Native.Collar),
    Center.Native.horoCoordFun R hR (Center.Native.horoCoordInv R hR q)=q := @Center.Native.horoCoordFun_horoCoordInv
```

```lean
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.RealGauge
import Center.Native.Complex.CuspLift
noncomputable section
universe u_1 u_2 u_3 u_4 u_5
example : Function.Surjective (Center.Native.toTorus : Center.Native.E 4 → Center.Native.Torus 4) := @Center.Native.toTorus_surjective
example : ∀ {n : ℕ} {c c' : Center.Native.E n},
  Center.Native.toTorus c = Center.Native.toTorus c' → ∃ m : Fin n → ℤ, c = c' + fun i => (m i : ℝ) := @Center.Native.exists_int_of_toTorus_eq
example : ∀ (x y : Center.Native.E 4),
  Center.Native.toTorus (x + y) = Center.Native.toTorus x + Center.Native.toTorus y := @Center.Native.toTorus_add
example : ∀ {n : ℕ} (l : Fin n → ℤ), (Center.Native.toTorus fun i => ↑(l i)) = 0 := @Center.Native.toTorus_intCast
example : ∀ (k : ℤ) (p : Center.Native.Torus 4 × ℝ),
  ((Center.Native.glueHomeo ^ k) p).2 = p.2 + ↑k := @Center.Native.glueHomeo_zpow_snd
example : ∀ (x : Fin 4 → ℝ),
  Center.Native.cuspMap (Center.Native.toTorus x) =
    Center.Native.toTorus (Center.Native.M₀ℝ.mulVec x + Center.Native.paperData.cuspShift) := @Center.Native.ToricCap.cuspMap_toTorus
example : IsOpenQuotientMap (Center.Native.toTorus : Center.Native.E 4 → Center.Native.Torus 4) := @Center.Native.ToricCap.isOpenQuotientMap_toTorus
example : IsOpenQuotientMap (Quotient.mk'' : Center.Native.Torus 4 × ℝ → Center.Native.MappingTorus) := @Center.Native.ToricCap.isOpenQuotientMap_mappingTorus_mk
example : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → V ≃L[ℝ] F := @ComplexGeometry.frameRealEquiv
example : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain) (x : V),
  (ComplexGeometry.frameRealEquiv P Q b hb) x = (Q.matrix b) (R.embed x) := @ComplexGeometry.frameRealEquiv_apply
example : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  ComplexGeometry.QuotientFrame P → B → V →L[ℝ] F := @ComplexGeometry.frameRealMap
example : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (x : V),
  (ComplexGeometry.frameRealMap P Q b) x = (Q.matrix b) (R.embed x) := @ComplexGeometry.frameRealMap_apply
example : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain),
  ↑(ComplexGeometry.frameRealEquiv P Q b hb) = ComplexGeometry.frameRealMap P Q b := @ComplexGeometry.coe_frameRealEquiv
example : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain),
  (ComplexGeometry.frameRealMap P Q b).inverse = ↑(ComplexGeometry.frameRealEquiv P Q b hb).symm := @ComplexGeometry.inverse_frameRealMap
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r)
  (p q : ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ)),
  (∃ k : ℤ, ∃ n m : Fin r → ℤ,
      q.1.val = p.1.val + (k:ℂ) ∧
        q.2 = (p.2 + fun j => (n j:ℂ)) + (ComplexGeometry.cuspGraphMatrix D ↑p.1).mulVec fun j => ↑(m j)) ↔
    ComplexGeometry.cuspToricMk D (ComplexGeometry.cuspExpPoint D p) =
      ComplexGeometry.cuspToricMk D (ComplexGeometry.cuspExpPoint D q) := @ComplexGeometry.cuspLog_equiv_toric
example : ∀ (q : ℂ), (Complex.log q / (2 * ↑Real.pi * Complex.I)).im = -Real.log ‖q‖ / (2 * Real.pi) := @ComplexGeometry.cuspLog_im
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  Function.Surjective (ComplexGeometry.cuspExpPoint D) := @ComplexGeometry.cuspExpPoint_surjective
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  IsOpenMap (ComplexGeometry.cuspExpPoint D) := @ComplexGeometry.cuspExpPoint_open
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  Continuous (ComplexGeometry.cuspExpPoint D) := @ComplexGeometry.cuspExpPoint_continuous
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  letI := (ComplexGeometry.logProductAtlas (F := Fin r → ℂ) (ComplexGeometry.cuspHeight D)).charts
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (ℂ × (Fin r → ℂ))) (modelWithCornersSelf ℂ ((Fin r → ℂ) × ℂ)) 1
    (ComplexGeometry.cuspExpPoint D) := @ComplexGeometry.cuspExpPoint_local
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  letI := ComplexGeometry.cuspToricAction D
  IsQuotientCoveringMap (ComplexGeometry.cuspToricMk D) (Multiplicative (Fin r → ℤ)) := @ComplexGeometry.cuspToricMk_covering
```

```lean
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.RealGauge
import Center.Native.Complex.CuspLift
noncomputable section
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8
example : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts (inferInstance : ChartedSpace E E) (↑e) e.source →
    ComplexGeometry.HolOn (inferInstance : ChartedSpace E E) a.charts (↑e.symm) e.target →
      ComplexGeometry.HolOn (ComplexGeometry.vectorAtlas P).charts (inferInstance : ChartedSpace (E × F) (E × F))
          (↑(ComplexGeometry.periodChart P Q e he)) (ComplexGeometry.periodChart P Q e he).source ∧
        ComplexGeometry.HolOn (inferInstance : ChartedSpace (E × F) (E × F)) (ComplexGeometry.vectorAtlas P).charts
          (↑(ComplexGeometry.periodChart P Q e he).symm) (ComplexGeometry.periodChart P Q e he).target := @ComplexGeometry.vectorAtlas_chart
example : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (e : OpenPartialHomeomorph B E) →
                                      e.source ⊆ ↑Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] → OpenPartialHomeomorph (B × V) (E × F) := @ComplexGeometry.periodChart
example : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (z : E)
  (hz : z ∈ e.target) (w : F),
  (ComplexGeometry.periodChart P Q e he).symm (z, w) =
    (e.symm z, (ComplexGeometry.frameRealEquiv P Q (e.symm z) (he (e.map_target hz))).symm w) := @ComplexGeometry.periodChart_symm_apply
example : ∀ {F : Type u_1} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
  ComplexGeometry.Bihol (ComplexGeometry.logProductAtlas Y).charts (ComplexGeometry.logProductAtlas Y).charts
    (ComplexGeometry.logarithmicTranslation Y A hA) := @ComplexGeometry.logarithmicTranslation_biholomorphic
example : ∀ {E : Type u_1} {F : Type u_2} {E' : Type u_3} {F' : Type u_4}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F]
  [inst_4 : NormedAddCommGroup E'] [inst_5 : NormedSpace ℂ E'] [inst_6 : NormedAddCommGroup F']
  [inst_7 : NormedSpace ℂ F'] {X : Type u_5} {X' : Type u_6} {Y : Type u_7} {Y' : Type u_8}
  [inst_8 : TopologicalSpace X] [inst_9 : TopologicalSpace X'] [inst_10 : TopologicalSpace Y]
  [inst_11 : TopologicalSpace Y'] [inst_12 : ChartedSpace E X] [inst_13 : ChartedSpace E' X']
  [inst_14 : ChartedSpace F Y] [inst_15 : ChartedSpace F' Y'] {f : X → Y} {g : X' → Y'} {x : X} {x' : X'},
  IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f x →
    IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E') (modelWithCornersSelf ℂ F') 1 g x' →
      letI : ChartedSpace (E × E') (X × X') := prodChartedSpace E X E' X'
      letI : ChartedSpace (F × F') (Y × Y') := prodChartedSpace F Y F' Y'
      IsLocalDiffeomorphAt (modelWithCornersSelf ℂ (E × E')) (modelWithCornersSelf ℂ (F × F')) 1 (Prod.map f g) (x, x') := @ComplexGeometry.cusp_localDiffeomorph_prod
example : ∀ {E : Type u_1} {F : Type u_2} {G : Type u_3}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F]
  [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace ℂ G] {X : Type u_4} {Y : Type u_5} {Z : Type u_6}
  [inst_6 : TopologicalSpace X] [inst_7 : TopologicalSpace Y] [inst_8 : TopologicalSpace Z] [inst_9 : ChartedSpace E X]
  [inst_10 : ChartedSpace F Y] [inst_11 : ChartedSpace G Z] {f : X → Y} {g : Y → Z} {x : X},
  Function.Injective g →
    IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ G) 1 (g ∘ f) x →
      IsLocalDiffeomorphAt (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ G) 1 g (f x) →
        IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f x := @ComplexGeometry.cusp_localDiffeomorph_cancel
example : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  letI := (ComplexGeometry.cuspToricAtlas D).charts
  IsLocalDiffeomorph (modelWithCornersSelf ℂ ((Fin r → ℂ) × ℂ)) (modelWithCornersSelf ℂ ((Fin r → ℂ) × ℂ)) 1
    (ComplexGeometry.cuspToricMk D) := @ComplexGeometry.cuspToricMk_localBiholomorphic
example : IsQuotientCoveringMap Center.Native.openCenterMk
  ↥Center.Native.DeckGroup := @Center.Native.isQuotientCoveringMap_openCenterMk
```

```lean
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.RealGauge
import Center.Native.Complex.CuspLift
noncomputable section
open scoped ContDiff
universe u_1 u_2 u_3 u_4 u_5 u_6
example : ∀ (R : ℝ) (hR : 1 / 2 ≤ R),
  ContMDiffOn (modelWithCornersSelf ℝ Center.Native.ModelSpace) (modelWithCornersSelf ℝ Center.Native.ModelSpace) ∞
    (Glue.transitionLR (Center.Native.ToricCap.toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding ((Center.Native.ToricCap.toricCuspData R hR).toCuspCapData.shearedCollar 0))
    (Set.range (Center.Native.ToricCap.toricCuspData R hR).toCuspCapData.cuspEnd) := @Center.Native.ToricCap.contMDiffOn_transitionLR
example : ∀ (R : ℝ) (hR : 1 / 2 ≤ R),
  ContMDiffOn (modelWithCornersSelf ℝ Center.Native.ModelSpace) (modelWithCornersSelf ℝ Center.Native.ModelSpace) ∞
    (Glue.transitionRL ((Center.Native.ToricCap.toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0) (Center.Native.ToricCap.toricCuspData R hR).toCuspCapData.cuspEnd)
    (Set.range ((Center.Native.ToricCap.toricCuspData R hR).toCuspCapData.shearedCollar 0)) := @Center.Native.ToricCap.contMDiffOn_transitionRL
example : ∀ (C : Center.Native.CuspData)
  (q : Center.Native.MappingTorus × ↑Center.Native.Collar), C.toCuspCapData.shearedCollar 0 q = C.collar q := @Center.Native.ToricCap.shearedCollar_zero
example : ∀ {X : Type u_3} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X]
  [FiniteDimensional ℂ X] {Y : Type u_4} [inst_3 : NormedAddCommGroup Y] [inst_4 : NormedSpace ℂ Y]
  [FiniteDimensional ℂ Y] {M : Type u_1} [inst_6 : TopologicalSpace M] [inst_7 : ChartedSpace X M] {N : Type u_2}
  [inst_8 : TopologicalSpace N] [inst_9 : ChartedSpace Y N] {f : M → N} {x : M},
  ContMDiffAt (modelWithCornersSelf ℂ X) (modelWithCornersSelf ℂ Y) 1 f x →
    ContMDiffAt (modelWithCornersSelf ℝ X) (modelWithCornersSelf ℝ Y) ∞ f x := @ComplexGeometry.hol_real_at
example : ∀ {X : Type u_3} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X]
  [FiniteDimensional ℂ X] {Y : Type u_4} [inst_3 : NormedAddCommGroup Y] [inst_4 : NormedSpace ℂ Y]
  [FiniteDimensional ℂ Y] {M : Type u_1} [inst_6 : TopologicalSpace M] {N : Type u_2} [inst_7 : TopologicalSpace N]
  (cM : ChartedSpace X M) (cN : ChartedSpace Y N) {f : M → N},
  ComplexGeometry.Hol cM cN f → ComplexGeometry.Smooth cM cN f := @ComplexGeometry.hol_real
example : ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℂ F]
  (Y : ℝ) (A : ℂ → F),
  DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y) →
    ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ F) 1 fun s : ComplexGeometry.LogStrip Y => A s.val := @ComplexGeometry.logFunction_holomorphic
example : ∀ {X : Type u_2} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X]
  {Y : Type u_3} [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℂ Y] {M : Type u_1} [inst_4 : TopologicalSpace M]
  (c : ComplexGeometry.Atlas X M) (L : X ≃L[ℂ] Y),
  letI := c.charts
  ComplexGeometry.Hol c.charts (ComplexManifold.modelChange L) id ∧
    ComplexGeometry.Hol (ComplexManifold.modelChange L) c.charts id := @ComplexGeometry.hol_modelChange
example : ∀ {E₁ : Type u_4} [inst : NormedAddCommGroup E₁] [inst_1 : NormedSpace ℂ E₁] {E₂ : Type u_5}
  [inst_2 : NormedAddCommGroup E₂] [inst_3 : NormedSpace ℂ E₂] {E₃ : Type u_6} [inst_4 : NormedAddCommGroup E₃]
  [inst_5 : NormedSpace ℂ E₃] {X : Type u_1} [inst_6 : TopologicalSpace X] {Y : Type u_2} [inst_7 : TopologicalSpace Y]
  {Z : Type u_3} [inst_8 : TopologicalSpace Z] (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y)
  (cZ : ChartedSpace E₃ Z) {g : Y → Z} {f : X → Y},
  ComplexGeometry.Hol cY cZ g → ComplexGeometry.Hol cX cY f → ComplexGeometry.Hol cX cZ (g ∘ f) := @ComplexGeometry.holComp
example : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  (U : TopologicalSpace.Opens M), IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 (Subtype.val : U → M) := @ComplexManifold.open_inclusion
example : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  {Q : Type u_3} [inst_5 : TopologicalSpace Q] {G : Type u_4} [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x : M => g • x) →
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsManifold (modelWithCornersSelf ℂ E) 1 Q ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q := @ComplexManifold.quotient_isManifold
```

```lean
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.RealGauge
import Center.Native.Complex.CuspLift
noncomputable section
universe u_1 u_2 u_3
example : ∀ (x : Fin 4 → ℝ) (s : ℝ) (r : ↑Center.Native.Collar),
  (Center.Native.ToricCap.collarTube x s r).val =
    Center.Native.ToricCap.torusMk (Center.Native.ToricCap.affineParam (x, s, ↑r)) := @Center.Native.ToricCap.collarTube_val
example : ∀ (p : Center.Native.Torus 4 × ℝ),
  Center.Native.glueHomeo p = (Center.Native.cuspMap p.1, p.2 + 1) := @Center.Native.glueHomeo_apply
example : (R : ℝ) → 1 / 2 ≤ R → Center.Native.CuspData := @Center.Native.ToricCap.toricCuspData
example : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      [inst : TopologicalSpace A] →
        [inst_1 : TopologicalSpace X] → [Nonempty A] → {e : A → X} → Topology.IsOpenEmbedding e → (A → Y) → X → Y := @Glue.transitionLR
example : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      [inst : TopologicalSpace A] →
        [inst_1 : TopologicalSpace Y] → [Nonempty A] → {f : A → Y} → Topology.IsOpenEmbedding f → (A → X) → Y → X := @Glue.transitionRL
example : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace A]
  [inst_1 : TopologicalSpace X] [TopologicalSpace Y] [inst_3 : Nonempty A] [Nonempty X] [Nonempty Y] {e : A → X}
  {f : A → Y} (he : Topology.IsOpenEmbedding e) (q : A), Glue.transitionLR he f (e q) = f q := @Glue.transitionLR_apply
example : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace A]
  [TopologicalSpace X] [inst_2 : TopologicalSpace Y] [inst_3 : Nonempty A] [Nonempty X] [Nonempty Y] {e : A → X}
  {f : A → Y} (hf : Topology.IsOpenEmbedding f) (q : A), Glue.transitionRL hf e (f q) = e q := @Glue.transitionRL_apply
example : (Fin 4 → ℝ) → ℝ → ↑Center.Native.Collar → Center.Native.ToricCap.Cap := @Center.Native.ToricCap.collarLift
example : (Fin 4 → ℝ) × ℝ × ℝ → Fin 3 → ℂ := @Center.Native.ToricCap.affineParam
example : ℝ → Fin 4 → ℝ := @Center.Native.ToricCap.isotopy
example : ℝ → ℝ → ℂ := @Center.Native.ToricCap.logHeight
example : (Fin 4 → ℝ) × ℝ × ℝ → Fin 3 → ℂ := @Center.Native.ToricCap.logParam
example : (Fin 4 → ℝ) → Fin 4 → ℝ := @Center.Native.ToricCap.nilpotent
example : (R : ℝ) →
  0 < R → Center.Native.HoroTotal R → (Center.Native.E 4 × ℝ) × ↑Center.Native.Collar := @Center.Native.horoCoordFun
example : (R : ℝ) →
  0 < R → (Center.Native.E 4 × ℝ) × ↑Center.Native.Collar → Center.Native.HoroTotal R := @Center.Native.horoCoordInv
example : (R : ℝ) →
  0 < R → Center.Native.CuspEnd R ≃ₜ Center.Native.MappingTorus × ↑Center.Native.Collar := @Center.Native.cuspEndHomeo
example : (R : ℝ) → Center.Native.HoroTotal R → Center.Native.CuspEnd R := @Center.Native.cuspEndMk
example : (Center.Native.E 4 × ℝ) × ↑Center.Native.Collar →
  Center.Native.MappingTorus × ↑Center.Native.Collar := @Center.Native.torusProj
```

**48 of 51 boundaries are complete.** Next: N46, then N47 and N48.
The PeriodPlane target and closure are complete; final comprehensive checks remain due.


### N46 — returned to Stage 5: frozen import visibility

At `95024b40`, the exact N46 import (`Center.Native.Complex.AnnularComparison`)
fails to expose eight N42 declarations: `AffineMappingTorus`,
`TranslationCoinvariants`, `latticeDifference`, `TranslationSection`,
`TranslationLift`, `translationDefect`, `translationClass`, and
`translation_family_isotopy`. The exact probe exits 1 with eight unknown-name
errors; adding `Lib.Topology.MappingTorus.TranslationDefect` only in a scratch
diagnostic gives exit 0. The first affected frozen public type is
`nativeRealCoinvariantEquiv`.

The landed N43 RealGauge import narrowing no longer exposes TranslationDefect,
which N43's frozen import field still lists. This is the precise visibility
seam for Stage 5 to reconcile and refreeze. No production import or frozen
record was changed. See [N46-RETURN.md](N46-RETURN.md) for both exact probes
and the minimal demonstrated repair.

The eleven-output algebraic prefix passes Lean and all eleven axiom sets are
permitted; it is preserved verbatim in [N46-PREFIX.md](N46-PREFIX.md). N46 is
not registered or counted complete. N47 imports N46; N48 imports N47. They
are blocked, and no remaining whole boundary is independent. No new
hypothesis or mathematical return.


### Final sixth-seat verification and continuation

Model: **GPT-6 (Codex), xhigh**. Mathematical head `95024b40`.
Eighteen whole boundaries were completed in this seat, one commit each:

| Boundary | Commit |
|---|---|
| N18 | `98bf0379` |
| N19 | `3a7f866a` |
| N20 | `9394e8e4` |
| N21 | `510429b8` |
| N22 | `80ddee3b` |
| N23 | `b200828f` |
| N26 | `6ecf98d9` |
| N27 | `158e7b39` |
| N28 | `49c6c330` |
| N29 | `96d2160f` |
| N30 | `4bcb7b7a` |
| N33 | `7deda689` |
| N35 | `f94c502b` |
| N38 | `deb99c3f` |
| N40 | `46cb22e7` |
| N41 | `5d721775` |
| N44 | `7073ca3d` |
| N45 | `95024b40` |

```text
lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9983 jobs).
1172 axiom sets permitted
lake.sh build Solution S6Shortcuts S6 Challenge
Build completed successfully (9676 jobs).
1 axiom set permitted; only the sanctioned Challenge warning
lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9920 jobs).
9227 axiom sets permitted
Total: 10400 permitted axiom sets
python3 scripts/lib_stock_census.py --check
ratchet PASS: 38 <= baseline 1648
Lib / Shared / Center isolation: 0 / 0 / 0
23 changed Lean files: proof stand-ins 0
Frozen-directory scope: PASS; git diff --check: PASS
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81184 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81184 constants, 0 from modules with prefix Hopf
```

All final commands used the guarded sixth-seat wrapper with the required git
environment. No package mutation occurred. The hashes of the frozen ledger,
textbook and decomposition remain unchanged. No old analytic source was used,
no supplier source was edited, and no new hypothesis was registered.

**48/51 complete; stopped at an owner decision.** N46 is returned to Stage 5
for the import/visibility mismatch documented above; N47 and N48 depend on it.
A fresh agent should obtain the amended independent freeze, restore
`N46-PREFIX.md`, complete N46–N48, and rerun the gates. All completed
boundaries and the native PeriodPlane closure must be preserved.

Emotional state: **+88**, clear on the verified result and the precise return seam.


## Resumed 2026-10-28 (seventh seat)

Model: GPT-6 (Codex), xhigh. Branch `seat/stage6-complex-C3-7`.
Verified initial HEAD `c6610d34aaa5b4f3feb7aa625d8cc5d00508befa`.
Ledger: `77ad0c25c1d4eea009b9d57007c4388a19c48bb26fea43b2fefc59013f71ffaa`;
previous ledger: `33a44f16799ceb9ecb0168282ef1ba13e39bb803bccc2b2a042d17b3b11bedea`.
Textbook: `006cd906e62e6ea60a68d92518657e5e5cb8c60fc4c80ff63443c815363056df`.
Decomposition: `93bb6793c05c7ef29ebbe465fc67c54b749321778e84d977b98cfa7d606d8951`.
All hashes verified before edits. The independent GO in the N46 import-contract
amendment adds only `Lib.Topology.MappingTorus.TranslationDefect` to N46.
The earlier N46 return is resolved by this freeze. All 48 completed boundaries
are preserved. Restored the checked eleven-output prefix with the amended import.
Next: complete N46, then N47 and N48; focused checks and one commit per boundary,
then the comprehensive gates. Scratch is confined to
`/home/goblin/seats/stage6-complex-C3-7/scratch/`. No prior candidates were present
in that scratch directory; other seats' scratch is untouched.

### N46 — the native annular translation and integral class

All 25 frozen public outputs are implemented in `Center/Native/Complex/BoundaryClass.lean`.
The checked eleven-output prefix is restored under the amended two-import contract.
The real lattice quotient is identified with the integer coinvariants and hence
`Fin 2 → ℤ`; the affine mapping torus is identified with the native carrier.
The finite-coordinate expansion gives the explicit real lift, exact monodromy,
and zero integral defect and class. The N42 radial-family theorem gives the
isotopy and its subtraction inverse. The native shear has class `(ell, 0)`.

All 25 declaration headers (including definition binders and the four local
`let` clauses of the coordinate expansion) match the ledger textually, ignoring
whitespace and proof terms. The five fixed value definitions match the saved
frozen prefix. A separate importing consumer checks all 25 written types.
No new hypothesis, supplier change, or return.

```text
lake.sh build Center.Native.Complex.BoundaryClass
Build completed successfully (9098 jobs).
N46-consumer2: Lean exit 0, all 25 public types
N46-audit: Lean exit 0, 25 axiom sets permitted
```

Center root/audit: `Build completed successfully (9628 jobs).` All 1197
reported axiom sets are permitted. The seven supplier certificates and all
eight repaired N42 visibility checks pass. `git diff --check` and the changed
source proof-stand-in scan pass. Boundary commit: `e8e09a64`,
`Native annular translation and its integral class`. **49/51 complete.**

#### Actual supplier signatures — seventh seat, N46

Under the amended exact two-import frontier, all eight formerly missing N42
names are visible. Seven full written landed-HEAD type certificates below pass
Lean (exit 0), as do the eight N42 signature checks. These inputs are at the
verified base `c6610d34`; no supplier source is edited. The earlier C1/C2
certificates remain applicable; N46 introduces no new C1/C2 quotation.

```lean
import Center.Native.Complex.AnnularComparison
import Lib.Topology.MappingTorus.TranslationDefect
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
universe u
example : ∀ {n : ℕ} (v w : Fin n → ℤ),
    Center.Native.realVec (v+w)=Center.Native.realVec v+Center.Native.realVec w := @Center.Native.realVec_add
example : Function.Surjective (Center.Native.toTorus : Center.Native.E 4 → Center.Native.Torus 4) := @Center.Native.toTorus_surjective
example : ∀ {n : ℕ} {c c' : Center.Native.E n},
    Center.Native.toTorus c=Center.Native.toTorus c' →
      ∃ m : Fin n → ℤ, c=c'+fun i => (m i:ℝ) := @Center.Native.exists_int_of_toTorus_eq
example : Continuous (Center.Native.toTorus : Center.Native.E 4 → Center.Native.Torus 4) := Center.Native.continuous_toTorus
example : IsOpenMap (Center.Native.toTorus : Center.Native.E 4 → Center.Native.Torus 4) := @Center.Native.isOpenMap_toTorus
example : ∀ (ell : ℤ) (θ : ℝ),
    Center.Native.shearVector ell (θ+1)-Center.Native.M₀ℝ.mulVec (Center.Native.shearVector ell θ)=
      fun i => ((ell • Center.Native.eγ) i:ℝ) := @Center.Native.shearVector_succ
example : ∀ ell : ℤ, Continuous (Center.Native.shearVector ell) := @Center.Native.continuous_shearVector
#check @ComplexGeometry.AffineMappingTorus
#check @ComplexGeometry.TranslationCoinvariants
#check @ComplexGeometry.latticeDifference
#check @ComplexGeometry.TranslationSection
#check @ComplexGeometry.TranslationLift
#check @ComplexGeometry.translationDefect
#check @ComplexGeometry.translationClass
#check @ComplexGeometry.translation_family_isotopy
```

### N47 — simultaneous marked native cusp data

`Center/Native/Complex/CuspReceipt.lean` supplies all 17 frozen outputs. For
every admissible constant, one common quantitative shrink supplies the input
disc and the positive-radius annulus at native height `1/2`. The constructed
period plane, primitive peripheral element, signed exchange, analytic
remainder, normalized vanishing periods, literal affine lift, corrected
multiplicative marking, boundary zero class/isotopy and uniform control are
assembled from their proved suppliers. No filled extension is used.

The three explicit declaration headers, definition binders, and every field
of `NativeMarkedCuspReceipt` match the frozen record textually (proof terms
and whitespace ignored). The separate importing consumer checks all 17 names
and the full written witness/existence types; every public axiom set is
permitted. No new hypothesis, supplier change, or return.

```text
lake.sh build Center.Native.Complex.CuspReceipt
Build completed successfully (9101 jobs).
N47-consumer: Lean exit 0; 17 axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9629 jobs).
1214 axiom sets permitted
git diff --check: PASS; new source proof-stand-in scan: PASS
```

Boundary commit: `875b42ea`, `Marked annular cusp data for the native period plane`.
**50/51 complete.** Next: N48's conditional relative filled comparison, then
the complete standard/chain/audit/census/isolation/closure gates.

### N48 — relative filled comparison and zero framing

`Center/Native/Complex/RelativeAttachment.lean` implements all 37 frozen
outputs: restricted units, the filled toric action, the exact C5 filling and
relative-comparison records, the native neighborhood, the punctured map, and
the conditional zero-framing theorem. The restriction field identifies the
filled map with the prescribed annular comparison; N46's explicit isotopy
and zero class supply the stated consequence. Neither C5 inhabitant is
constructed or assumed by N46, N47, or the period plane.

All eight explicit declaration headers and every field of both input records
match the frozen ledger textually (whitespace/proof terms ignored). The
separate importing consumer checks all 37 names and all eight full written
explicit output types. The two already-frozen conditional inputs, their
consumption, estimates and expected inhabitants are documented in
`PLACEHOLDERS.md`; no hypothesis has been added. No return.

```text
lake.sh build Center.Native.Complex.RelativeAttachment
Build completed successfully (9102 jobs).
N48-consumer: Lean exit 0; 37 axiom sets permitted
lake.sh build Center Center.Proof.AxiomAudit
Build completed successfully (9630 jobs).
1251 axiom sets permitted
git diff --check: PASS; new source proof-stand-in scan: PASS
```

Boundary commit: `dda5ccee`, `Relative filled comparison and zero framing`.
**51/51 complete.** Comprehensive builds, audits, census, isolation and final
closure checks follow; they are not yet claimed by this boundary receipt.


## Final verification — seventh seat (2026-10-28)

Model: GPT-6 (Codex), xhigh. Mathematical head: `dda5ccee`.
All **51/51** frozen boundaries are complete. This seat supplied all 79
remaining outputs, preserving the amended imports, visibility, signatures and
definition binders. All focused checks, separate importing consumers and
textual header/structure comparisons pass.

| Boundary | Commit | Public outputs | Focused build |
|---|---|---:|---:|
| N46 | `e8e09a64` | 25 | 9098 jobs |
| N47 | `875b42ea` | 17 | 9101 jobs |
| N48 | `dda5ccee` | 37 | 9102 jobs |

The comprehensive commands all exited 0:

```text
lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1
Build completed successfully (9986 jobs).
1251 axiom sets permitted
lake.sh build Solution S6Shortcuts S6 Challenge
Build completed successfully (9676 jobs).
1 axiom set permitted
lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
Build completed successfully (9920 jobs).
9227 axiom sets permitted
python3 scripts/lib_stock_census.py --check
ratchet PASS: 38 <= baseline 1648
```

All **10479** reported axiom sets are contained in
`[propext, Classical.choice, Quot.sound]`. The chain retains the pre-existing
sanctioned `Challenge.lean` warning. Import isolation is **0/0/0** for
Lib/Shared/Center. The five changed Lean files contain no proof stand-ins.
The changed-file scope contains only the three new native modules, their two
registration/audit files, and the three C3 reports. The three production import
lists match the frozen contract exactly. Frozen ledger, textbook and
decomposition hashes remain verified; `git diff --check` passes.

Every closure command exited 0:

```text
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81184 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81184 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeBoundaryComparison_isotopy: 79434 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeBoundaryComparison_isotopy: 79434 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeMarkedCuspReceipt_exists: 79910 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeMarkedCuspReceipt_exists: 79910 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.relativeFilledComparison_zero_framing: 80043 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.relativeFilledComparison_zero_framing: 80043 constants, 0 from modules with prefix Hopf
```

All builds and closure checks used the guarded seventh-seat wrapper with the
required git environment. No shared package mutation occurred. The 48 earlier
boundaries and all supplier sources are preserved. No old analytic source was
used as proof input. No new hypothesis or return was introduced.

**Completed; no open C3 return.** The old N46 import return is superseded by
the independently frozen amendment. C5 retains ownership of inhabitants of
the two already-frozen conditional records documented in `PLACEHOLDERS.md`;
their existence is not asserted by C3. The coordinator can review and integrate
this branch. No merge, rebase or push was performed. This final verification
commit changes only this receipt and `PROGRESS.md`.

Emotional state: **+92**, clear and satisfied with the checked completion.

## Review fixes 2026-10-28 (C3 packet)

Fix seat: Claude Opus 5.5. Review: `/home/goblin/s6-notes/review/stage6-complex-C3-7-FABLE-REVIEW.md`
(MERGEABLE WITH FIXES). Base: merge head `7b34c174` (center/native `896ca931` is an ancestor).
Contract: the frozen ledger `77ad0c25…`; no recorded public output changed name, statement,
destination file or visibility. No `sorry`/`axiom`/`opaque`/`native_decide`; nothing pushed or merged.
The record items of the review (L1–L10, D1/D2, the N28 conjunct, the decorative binders) are left
to the parallel ledger amendment.

### Items

| # | Finding | Status | Commit |
|---|---|---|---|
| 0 | merged head build | one merge breakage fixed (below); standard build green, 10097 jobs | `e905077e` |
| 1 | H1 (code half) | done — `nativeOrbitSaturation` is now the definition itself (formerly the private `nativeSaturation` plus a public alias) | `52f3441c` |
| 2 | H2 | done — 7 dead private helpers deleted; all 7 absent at `dda1dd64` (branch-only), so none goes to `Unused/` | `34173df6` |
| 3 | H3 | done — `Cousin.lean` transparency option deleted; confirmed unnecessary (green, only the pre-existing `hk` warning) | `fe8431d3` |
| 4 | H4 | done — no declaration needs a raised limit: AnnularComparison elaborates under the default, BoundaryClass's `200000` was the default; both file-wide options deleted | `d1486dc6` |
| 5 | H5 | done for six re-proofs (`norm_qParam` ×2, `cuspExp_norm` ×1, `M₀ℝ_mulVec`, `triangleCusp_exponential_small`, `nativeSymplectic_graph.2.2`); the rest kept, listed below | `9b381537` |
| 6 | H7 | done — `curveMultiplicity_complexCharts` in TriangleQuotient.lean (public: its consumer is another file), `rw` in `differentialRatio_order` | `5af7005b` |
| 7 | H11 / H9 | H11 done (docstrings on the two `Freedom.lean` theorems); H9 deferred — the predicate lambda sits in public statements of `MeromorphicRoot.lean`; H6/H8/H10 untouched | `32acb6d9` |
| 8 | this section | done | — |

### Merge breakages fixed

- `Lib/AxiomAudit.lean`: the union resolution re-added the six probes of
  `ComplexGeometry.HalfStripStraightening`, `.diskHomeomorph`, `.diskHomeomorph_interior`, which this
  branch's N50 reconciliation had retired to `Unused/Analysis/Complex/StripCompactification.lean`
  (unknown identifiers). Removed. No other line removed on either side of the merge reappears in the
  four conflicted files (checked line by line against `dda1dd64`). No C3 module names a name retired
  by the K1-amendment-2/K3/K4 packets: the merged head built with no other error.

### For the ledger

- `Center.Native.Complex.nativeOrbitSaturation` is now a public `def` whose body is the orbit union
  `{z | ∃ g : Γ, ∃ w ∈ U, g•w=z}` (type unchanged); register with the 18 access lemmas (L1).
- New public FREE lemma `ComplexGeometry.curveMultiplicity_complexCharts`
  (`Lib/Analysis/Complex/RiemannMapping/TriangleQuotient.lean`, probed in `Lib/AxiomAudit.lean`):
  `curveMultiplicity a ⟨complexCharts,_⟩ f x = analyticOrderAt (fun z => curveLocalFunction a f x z-f x) (chartAt ℂ x x)`.
- Kept, no existing Lib/Mathlib statement: `scalarLift z ≠ 0` (private `scalar_ne_zero`,
  `nativeScalar_ne_zero`, inline in PeriodPlane ×2, ScalarLift, SecondExtension ×2) and the holomorphy of
  `((↑) : ℂ → RiemannSphere)` via `affineMap_holomorphic false` (SecondExtension ×2, CoefficientLine ×3, CoefficientTorsor ×1); one public
  lemma each would serve all sites.
- Kept: the square-zero exponential (CuspFrame, CuspInput, Lib NormalForm) — §6 rank 4 material for an
  `exp_of_sq_eq_zero` FREE lemma.
- Kept: BoundaryClass's copies of N45's private `nativeAnnularStrip`/`nativeS_shift` (reuse needs them
  public) and the radius computation `−4πR/(−4πR/r) = r` ×3 in AnnularComparison.
- `cuspExp_norm` is not reachable from CuspFrame/CuspGauge's imports; those two use Mathlib's
  `Function.Periodic.norm_qParam`.

### Final checks

```text
lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1
Build completed successfully (10097 jobs).
8547 axiom sets + 41 axiom-free, all within [propext, Classical.choice, Quot.sound]
lake.sh build Solution S6Shortcuts S6 Challenge
Build completed successfully (9699 jobs).   (1 axiom set; pre-existing sanctioned Challenge.lean warning)
python3 scripts/lib_stock_census.py --check
ratchet PASS: 38 <= baseline 1648
isolation: Lib 0 / Shared 0 / Center 0;  git diff --check 896ca931 HEAD: clean
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.constructedPeriodInput: 78208 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81184 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81184 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeBoundaryComparison_isotopy: 79434 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeBoundaryComparison_isotopy: 79434 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeMarkedCuspReceipt_exists: 79910 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeMarkedCuspReceipt_exists: 79910 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.relativeFilledComparison_zero_framing: 80043 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.relativeFilledComparison_zero_framing: 80043 constants, 0 from modules with prefix Hopf
```

All six closure counts are unchanged from the seventh seat's lines (and 103200 for the circuit).

### For the owner (review §6, ranked; no decision taken)

1. Coefficient line as O(−∞) with the global frames F and F/H instead of local frames at every point (−500 to −700 lines; Stage-1 change to the cusp-frame normalisation).
2. Retire the P057/N43 real-gauge route (RealGauge.lean has no consumer; N45/N46 bypass it).
3. One FREE saturation-extension lemma for N18 and N23 (≈ −90 net lines).
4. `exp_of_sq_eq_zero` FREE lemma plus the norm dedups (≈ −45 lines).
5. Generic countable smooth fan from a separation property (worth it only with a second fan).
6. N45/N47 representation simplifications (target-radius parameters; explicit marked cusp receipt).
7. Consolidate the N19/N20 chart infrastructure with three supplier lemmas (≈ −90 lines).
8. Textbook alignment only (P015 ¶2, P011a/P011b).


## Amendment packet 2026-10-28 (ledger candidate 06cf0d2f…)

Model: GPT-6 (Codex), effort xhigh; one agent, no delegation.
Initial HEAD `729e943e2b6df91c4a8a717a8259185ee04adf42`, branch
`seat/stage6-complex-C3-amend`, verified before source edits.
Verified contract SHA-256 values:

- Ledger: `06cf0d2f070907d894cea73d1ab9311c862e88893db945ddffeb74f1d23fffb3`.
- Textbook: `eb578c1414fa37a16a468257707a859b0858af4a13c8f091d9a4ec7e4c956f3f`.
- Decomposition: `d3198ad8b7a1ccb3b528b0163782fbce8fd0c03e4f21abc8ad07a9329437eda6`.
- Amendment receipt: `b8c979da05ee66372a35fd126ede004decba5f5cd252a384e621f4fefccad6ea`.

This implements the explicitly authorized **candidate pending final GO**. The
independent reviewer owns final freeze; any later record change needs a follow-up
seat. The amendment receipt (including N43 and freeze corrections), verified
old/new annex, failed final-GO attempt and G1 diagnostics were inspected. N43
remains in Lib. L8, the later N22 F removal and downstream contract changes are
outside this packet. No new hypothesis is introduced.

All commands below use the guarded wrapper
`/home/goblin/seats/stage6-complex-C3-amend/lake.sh`, with
`GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`
and `TMPDIR=/home/goblin/seats/stage6-complex-C3-amend/scratch`.
Builds/probes are sequential, on cores 16–19; scratch and full logs are under
that seat scratch directory. Commit attribution is Fabian Franz with
`Co-Authored-By: codex (xhigh) <noreply@openai.com>` and this session's
`Codex-Session: 01a180f0-1f68-7b42-a0b9-35de6b46be35` (the referenced C3-5
brief supplies no additional session-trailer name or value).

### Item 1 — real-valued holomorphy

Commit: `423ffc10`, `Real-valued holomorphy in the unused library`.
Moved the complete file from `Lib/Geometry/Complex/Surface/RealValued.lean` to
`Unused/Geometry/Complex/Surface/RealValued.lean` with **byte identity**:
SHA-256 `76fd2e4f2db4a8edb5a034ac6eb02d8886248adea3304c83ed31bd6c525398b0`.
Its imports, namespace, header, statement and proof are unchanged. Registered
it in `Unused.lean`, including its `#check` and `#print axioms`; removed its
`Lib.lean` import and both active audit commands. CuspScope drops its RealValued
import; its proof already applies `AnalyticOnNhd.eq_const_of_im_eq_const` to
the ball of radius ρ/2 centered at ρ/2, so that proof is unchanged. No production
source imports Unused or the removed Lib module.

Old → new public signature (identical; only module ownership changes):

```lean
theorem real_valued_holomorphic_constant {X : Type uX} [TopologicalSpace X]
    [ConnectedSpace X] (a : Atlas ℂ X) (f : X → ℂ)
    (hf : Hol a.charts complexCharts f) (hr : ∀ x, (f x).im=0) :
    ∃ c : ℝ, ∀ x, f x=c
```

Focused destinations and importers:
`lake.sh build Unused Center.Native.Complex.CuspScope Lib Lib.AxiomAudit Center Center.Proof.AxiomAudit`;
`lake.sh env lean .../scratch/item1.lean`. Both exit 0.
`Build completed successfully (9922 jobs).`; 8745 printed axiom sets all permitted.

```text
'ComplexGeometry.real_valued_holomorphic_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Center.Native.Complex.nativeRadialBaseChange_not_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
BUILD_EXIT=0
PROBE_EXIT=0
```

No Stage-5 return. `git diff --check` passes. Full evidence: `item1.log`.

### Item 2 — quotient holomorphy of the native open fibre

Commit: `f0b4b711`, `Holomorphic torus projection to the native open fibre`.
Retained `hprojection` from `extensionFibre_complex` for the same residual atlas
`b`, and paired it with the existing transported fibre biholomorphy. The local
residual-action instance is exactly the recorded instance. All prior premises,
witnesses and conclusions remain. Textual comparison of the complete header
with the candidate and verified annex passes modulo whitespace.

Old:

```lean
theorem nativeOpenFibre_complex (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    ∃ a : Atlas (Fin 2 → ℂ) (NativeOpenFibre z),
      CompactSpace (NativeOpenFibre z) ∧
      Hol a.charts (constructedOpenAtlas c hc).charts (Subtype.val : NativeOpenFibre z → Center.Native.OpenCenter) ∧
      (letI := residualLatticeAction nativeDeckAffine nativeFullLattice nativeExactExtension z
       IsCancelSMul (MulAction.stabilizer Center.Native.Γ z) (Center.Native.E 4 ⧸ nativeFullLattice)) ∧
      ∃ b : Atlas (Fin 2 → ℂ) (ResidualLatticeFibre nativeDeckAffine nativeFullLattice nativeExactExtension z),
        Bihol b.charts a.charts (nativeOpenFibreHomeomorph z)
```

New:

```lean
theorem nativeOpenFibre_complex (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    ∃ a : Atlas (Fin 2 → ℂ) (NativeOpenFibre z),
      CompactSpace (NativeOpenFibre z) ∧
      Hol a.charts (constructedOpenAtlas c hc).charts (Subtype.val : NativeOpenFibre z → Center.Native.OpenCenter) ∧
      (letI := residualLatticeAction nativeDeckAffine nativeFullLattice nativeExactExtension z
       IsCancelSMul (MulAction.stabilizer Center.Native.Γ z) (Center.Native.E 4 ⧸ nativeFullLattice)) ∧
      ∃ b : Atlas (Fin 2 → ℂ) (ResidualLatticeFibre nativeDeckAffine nativeFullLattice nativeExactExtension z),
        Bihol b.charts a.charts (nativeOpenFibreHomeomorph z) ∧
        (letI := residualLatticeAction nativeDeckAffine nativeFullLattice nativeExactExtension z
         Hol (fibreTorusAtlas (constructedPeriodInput c hc).periods nativeFullLattice z).charts b.charts
           (Quotient.mk _))
```

No production call needed changing. Both a full written strengthened type and
an old-shape consumer obtained by projection elaborate in `item2.lean`.
Focused build includes PeriodOpenCenter, Existence, AnnularComparison, Center
and Center.Proof.AxiomAudit (all importers, transitively); `BUILD_EXIT=0`.
`Build completed successfully (9701 jobs).`; 1789 permitted axiom sets.

```text
'Center.Native.Complex.nativeOpenFibre_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
PROBE_EXIT=0
```

Full evidence: `item2.log`; no archive, new hypothesis or Stage-5 return.

### Item 3 — unused hypotheses and their applications

Commit: `c2a02de7`, `Differential ratios and native affine laws without unused hypotheses`.
All ten complete source headers were compared with both the verified old/new
annex and the candidate's node signature block, modulo whitespace. The old
headers also match `729e943e`. Names, namespaces, universes, ambient section
instances and noncomputable/scoped contexts are preserved. The nine named drops
have eleven occurrences: hk; hgn in three declarations; hn; hG; hF; hpow; hc;
hz; hR. The N22 F parameter is explicitly retained.

#### N11 — `sphere_torsor_translate`

Old:

```lean
theorem sphere_torsor_translate {ι : Type uI} (k : ℤ) (hk : -1 ≤ k)
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine k))
    (T : AffineLineTorsor L) (s : TorsorSection T) (p : Polynomial ℂ)
    (hp : PolynomialDegreeLE p k) : ∃! t : TorsorSection T,
      ∀ i (z : ℂ), (z : RiemannSphere) ∈ L.domain i →
        e.coefficient false i z*(t.coefficient i z-s.coefficient i z)=p.eval z
```

New:

```lean
theorem sphere_torsor_translate {ι : Type uI} (k : ℤ)
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine k))
    (T : AffineLineTorsor L) (s : TorsorSection T) (p : Polynomial ℂ)
    (hp : PolynomialDegreeLE p k) : ∃! t : TorsorSection T,
      ∀ i (z : ℂ), (z : RiemannSphere) ∈ L.domain i →
        e.coefficient false i z*(t.coefficient i z-s.coefficient i z)=p.eval z
```

#### N19 — `differentialRatio_exists_unique`

Old:

```lean
theorem differentialRatio_exists_unique (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) (hgn : ∃ x y, g x ≠ g y) :
    ∃! K : X → ℂ, DifferentialRatio a f g K
```

New:

```lean
theorem differentialRatio_exists_unique (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    ∃! K : X → ℂ, DifferentialRatio a f g K
```

#### N19 — `differentialRatio`

Old:

```lean
def differentialRatio (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) (hgn : ∃ x y, g x ≠ g y) : X → ℂ
```

New:

```lean
def differentialRatio (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) : X → ℂ
```

#### N19 — `differentialRatio_spec`

Old:

```lean
theorem differentialRatio_spec (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) (hgn : ∃ x y, g x ≠ g y) :
    DifferentialRatio a f g (differentialRatio a f g hf hg hgn)
```

New:

```lean
theorem differentialRatio_spec (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) :
    DifferentialRatio a f g (differentialRatio a f g hf hg)
```

#### N19 — `sphereMap_meromorphic_coordinate`

Old:

```lean
theorem sphereMap_meromorphic_coordinate (H : X → RiemannSphere)
    (hH : Hol a.charts sphereAtlas.charts H) (hn : ∃ x y, H x ≠ H y) :
    CurveMeromorphic a (sphereFiniteCoordinate ∘ H)
```

New:

```lean
theorem sphereMap_meromorphic_coordinate (H : X → RiemannSphere)
    (hH : Hol a.charts sphereAtlas.charts H) :
    CurveMeromorphic a (sphereFiniteCoordinate ∘ H)
```

#### N19 — `squareRoot_character_from_order`

Old:

```lean
theorem squareRoot_character_from_order (F G c : X → ℂ)
    (hF : Hol a.charts complexCharts F) (hG : Hol a.charts complexCharts G)
    (hc : Hol a.charts complexCharts c) (hc0 : ∀ x, c x ≠ 0) (hpow : ∀ x, F x^2=G x)
    (e : X ≃ₜ X) (he : Bihol a.charts a.charts e) (hGaction : ∀ x, G (e x)=c x^2*G x)
    (p : X) (hp : e p=p) (k : ℕ) (horder : curveMeromorphicOrder a F p = k)
    (chart : CenteredCurveChart a p) (ζ : ℂ)
    (hderiv : deriv (fun z => chart.chart (e (chart.chart.symm z))) 0 = ζ)
    (hcharacter : c p=ζ^k) : ∀ x, F (e x)=c x*F x
```

New:

```lean
theorem squareRoot_character_from_order (F G c : X → ℂ)
    (hF : Hol a.charts complexCharts F)
    (hc : Hol a.charts complexCharts c) (hc0 : ∀ x, c x ≠ 0) (hpow : ∀ x, F x^2=G x)
    (e : X ≃ₜ X) (he : Bihol a.charts a.charts e) (hGaction : ∀ x, G (e x)=c x^2*G x)
    (p : X) (hp : e p=p) (k : ℕ) (horder : curveMeromorphicOrder a F p = k)
    (chart : CenteredCurveChart a p) (ζ : ℂ)
    (hderiv : deriv (fun z => chart.chart (e (chart.chart.symm z))) 0 = ζ)
    (hcharacter : c p=ζ^k) : ∀ x, F (e x)=c x*F x
```

#### N22 — `firstAffineFunction_root_sign_independent`

Old:

```lean
theorem firstAffineFunction_root_sign_independent
    (F : UpperHalfPlane → ℂ) (hF : Hol baseAtlas.charts complexCharts F)
    (hpow : ∀ z, F z^2=nativeAuxiliaryG z) (f : UpperHalfPlane → ℂ)
    (hf : FirstAffineCondition f) : f=firstAffineFunction
```

New:

```lean
theorem firstAffineFunction_root_sign_independent
    (F : UpperHalfPlane → ℂ)
    (f : UpperHalfPlane → ℂ)
    (hf : FirstAffineCondition f) : f=firstAffineFunction
```

#### N27 — `finite_quotient_characters`

Old:

```lean
theorem finite_quotient_characters (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ R₁ R₂ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
      (∀ x, nativePeriodMap (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint)
        (shiftedSecond c nativeFirstPoint) ((Center.Native.A₁.map (Int.cast : ℤ → ℂ)).mulVec x) =
        R₁ (nativePeriodMap (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint) (shiftedSecond c nativeFirstPoint) x)) ∧
      (∀ x, nativePeriodMap (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint)
        (shiftedSecond c nativeSecondPoint) ((Center.Native.A₂.map (Int.cast : ℤ → ℂ)).mulVec x) =
        R₂ (nativePeriodMap (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint) (shiftedSecond c nativeSecondPoint) x)) ∧
      ∃ e₁ e₂ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
        (∀ v, e₁ (R₁ v) = ![Complex.exp (4*Real.pi*Complex.I/3)*(e₁ v) 0,(e₁ v) 1]) ∧
        (∀ v, e₂ (R₂ v) = ![Complex.I*(e₂ v) 0,(e₂ v) 1])
```

New:

```lean
theorem finite_quotient_characters (c : ℂ) :
    ∃ R₁ R₂ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
      (∀ x, nativePeriodMap (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint)
        (shiftedSecond c nativeFirstPoint) ((Center.Native.A₁.map (Int.cast : ℤ → ℂ)).mulVec x) =
        R₁ (nativePeriodMap (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint) (shiftedSecond c nativeFirstPoint) x)) ∧
      (∀ x, nativePeriodMap (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint)
        (shiftedSecond c nativeSecondPoint) ((Center.Native.A₂.map (Int.cast : ℤ → ℂ)).mulVec x) =
        R₂ (nativePeriodMap (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint) (shiftedSecond c nativeSecondPoint) x)) ∧
      ∃ e₁ e₂ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
        (∀ v, e₁ (R₁ v) = ![Complex.exp (4*Real.pi*Complex.I/3)*(e₁ v) 0,(e₁ v) 1]) ∧
        (∀ v, e₂ (R₂ v) = ![Complex.I*(e₂ v) 0,(e₂ v) 1])
```

#### N33 — `nativeAffineGauge_peripheral`

Old:

```lean
theorem nativeAffineGauge_peripheral (c : ℂ) (z : UpperHalfPlane) (x : Center.Native.E 4)
    (hz : ‖cuspExponential z‖ < (nativeCuspData c).radius) :
    let p := Center.Native.paperData.liftHomeo₀ (z,x)
    nativeLogPeriodMap c (cuspParameter p.1) (realForm.embed p.2)-nativeAffineGauge c (cuspParameter p.1) =
      nativeLogPeriodMap c (cuspParameter z) (realForm.embed x)-nativeAffineGauge c (cuspParameter z)
```

New:

```lean
theorem nativeAffineGauge_peripheral (c : ℂ) (z : UpperHalfPlane) (x : Center.Native.E 4) :
    let p := Center.Native.paperData.liftHomeo₀ (z,x)
    nativeLogPeriodMap c (cuspParameter p.1) (realForm.embed p.2)-nativeAffineGauge c (cuspParameter p.1) =
      nativeLogPeriodMap c (cuspParameter z) (realForm.embed x)-nativeAffineGauge c (cuspParameter z)
```

#### N41 — `nativeRadialBaseChange_not_holomorphic`

Old:

```lean
theorem nativeRadialBaseChange_not_holomorphic (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) :
    ¬ DifferentiableOn ℂ (nativeRadialBaseChange R) {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < ρ}
```

New:

```lean
theorem nativeRadialBaseChange_not_holomorphic (R ρ : ℝ) (hρ : 0 < ρ) :
    ¬ DifferentiableOn ℂ (nativeRadialBaseChange R) {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < ρ}
```

The only proof-bookkeeping deletions are `clear hk`, `rcases hgn` and
`rcases hn`. Other proof arguments remain as landed. DifferentialRatio's
existence calls, chosen definition and specification all omit the removed
nonconstancy argument. In CoefficientLine, the two sphere-coordinate calls omit
`hn`; `nativeDerivativeRatio` and its specification omit the nonconstancy proof;
the two root-character calls omit `nativeAuxiliaryG_holomorphic`. All other
changed declarations have no production proof call sites. The latter theorem
remains a promised N21 public output, unchanged; this packet does not retire
registered outputs beyond N41's named helper.

The two landed private declarations `nativeCoarse_nonconstant` and
`nativeScalar_nonconstant` become unused after the shorter applications. Their
complete original contiguous declaration block is copied **verbatim** to
`Unused/Center/Native/Complex/CoefficientLine.lean`, with their private modifiers,
names, namespace and proof terms preserved. The archive imports its origin,
prints both axiom sets and is registered in `Unused.lean`. Block SHA-256:
`2c121df936dc7230a8304f8c97e48fc3f3f594aa989c8f884efaa7e1d3dde8d6`.
The corresponding local `obtain`/`have hn` proof fragments disappear with their
arguments. No landed declaration is deleted. No new assumption is added.

New importing call forms (all checked by the aggregate probe):

```lean
sphere_torsor_translate k L e T s p hp
differentialRatio_exists_unique a f g hf hg
differentialRatio a f g hf hg
differentialRatio_spec a f g hf hg
sphereMap_meromorphic_coordinate a H hH
squareRoot_character_from_order a F G c hF hc hc0 hpow e he hGaction p hp k horder chart ζ hderiv hcharacter
firstAffineFunction_root_sign_independent F f hf
finite_quotient_characters c
nativeAffineGauge_peripheral c z x
nativeRadialBaseChange_not_holomorphic R ρ hρ
```

Focused build: all eight changed/new implementation modules, their direct
importers, Lib/Center/Unused roots and Center.Proof.AxiomAudit. The Lib audit
is also checked with item 4 below. The exact
20-module command list is in `scratch/item3-modules.txt`; full output and the
subsequent importing probe are in `scratch/item3.log`. The prepared G1 source is
copied byte-identically from the correction seat, SHA-256
`698d631427372ba222043e92062e2e99cfd243f836c014abdc241e3391142c9a`.
This is actual amended implementation evidence, not a replacement namespace or
an admitted provider. Full producer/consumer gate evidence follows under item 5.

```text
Build completed successfully (9922 jobs).
BUILD_EXIT=0
PROBE_EXIT=0
```

All 3014 printed axiom sets are permitted. The importing probe reports
zero errors, including all 42 typed examples, all 1,039 output checks and all
1,039 public axiom sets. No Stage-5 return.

### Item 4 — triangle, real-gauge and radial imports

Commit: `3d05d154`, `Triangle compactification and real gauge imports`.
No Lean source edit is needed: N50/N43 were already correct at the initial HEAD,
and item 1 supplied N41's required removal. The exact import sets match their
candidate records. N50's source puts StripCompactification first; the recorded
comma-separated list puts it last. No import is added, missing or substituted.
N45's file is byte-identical to `729e943e`, with both RealGauge and Fan retained.
N43 stays in Lib with all 13 declarations / 22 public names and active umbrella
and audit registration. No declaration or public signature changes in this item.

| Node | Source | Imports |
|---|---|---|
| N50 | `Lib/Analysis/Complex/RiemannMapping/TriangleGeometry.lean` | `Lib.Analysis.Complex.StripCompactification`, `Lib.Geometry.Complex.PeriodBasics`, `Lib.Geometry.Manifold.Instances.RiemannSphere` |
| N43 | `Lib/Geometry/Complex/Cusp/RealGauge.lean` | `Lib.Geometry.Complex.PeriodChart`, `Lib.Geometry.Complex.LinearCovariance`, `Lib.Geometry.Complex.Cusp.AffineGauge` |
| N41 | `Center/Native/Complex/CuspScope.lean` | `Center.Native.Complex.Fan` |
| N45 | `Center/Native/Complex/AnnularComparison.lean` | `Center.Native.Complex.PeriodOpenCenter`, `Center.Native.Complex.Fan`, `Lib.Geometry.Complex.Cusp.RealGauge`, `Center.Native.Complex.CuspLift` |

The obsolete RealValued import is absent from CuspScope, and GaugeRescale is
absent from TriangleGeometry. N45's Fan import and N46's direct TranslationDefect
import remain as recorded. All retained N43 names resolve across ordinary
imports. `item4.lean` checks and prints the axiom sets of the 27 N50/N43/N41
outputs plus eight suppliers: extensionFibre_complex, fibreTorusAtlas,
AnalyticOnNhd.eq_const_of_im_eq_const and the five recorded triangle suppliers.
Their actual types are in `item4.log`; the N41 planar-ball application and N28
exact quotient application are also exercised by the G1 probe.

Focused command: `lake.sh build Lib.AxiomAudit` followed in the same command by
the nine modules listed in `scratch/item4-modules.txt` (destinations, all direct
importers and roots). Separate importer: `lake.sh env lean .../scratch/item4.lean`.
Both exits are 0.

```text
Build completed successfully (9870 jobs).
BUILD_EXIT=0
PROBE_EXIT=0
```

All 8594 printed axiom sets are permitted. No new hypothesis, archive,
consumer call change or Stage-5 return. Full evidence: `item4.log`, `imports.json`.

### Item 5 — public access outputs and orbit saturation

Commit: `90a58d4b`, `Native coefficient and cusp access identities`.
No Lean source change. The ledger's exact census is **18 access outputs**:
15 from N18 and 3 from N33. That total includes `nativeOrbitSaturation`, which
is a definition: there are 17 lemmas and that definition, rather than nineteen
distinct declarations. Every name is in `Center.Native.Complex`, in the
recorded legacy ordinary-import/public-by-default context. Complete source
headers match the candidate text modulo whitespace. The public definition's
body is also exactly the recorded orbit saturation; the prior alias/private
implementation does not reappear.

Old → new signatures: unchanged. N18's destination is
`Center/Native/Complex/CoefficientTorsor.lean`; N33's is
`Center/Native/Complex/CuspGauge.lean`. The shared context remains
`noncomputable section`, `open Set Function Filter Topology Manifold`,
`open scoped ContDiff ComplexConjugate Matrix`, `set_option autoImplicit false`,
`namespace Center.Native.Complex`, `open ComplexGeometry`.

- N18: `Center.Native.Complex.nativeCoefficientFrame_holomorphic`.
- N18: `Center.Native.Complex.nativeCoefficientFrame_at_cusp`.
- N18: `Center.Native.Complex.nativeCoefficientFrame_descend`.
- N18: `Center.Native.Complex.nativeCoefficientFrame_unique`.
- N18: `Center.Native.Complex.nativeCoarseCoordinate_tendsto_cusp`.
- N18: `Center.Native.Complex.nativeCoarseCoordinate_onto`.
- N18: `Center.Native.Complex.nativeOrbitSaturation`.
- N18: `Center.Native.Complex.nativeOrbitSaturation_coarse`.
- N18: `Center.Native.Complex.nativeCoarseCoordinate_isOpenMap`.
- N18: `Center.Native.Complex.nativeCoarseCusp_neighborhood`.
- N18: `Center.Native.Complex.nativeCuspRegular_sub`.
- N18: `Center.Native.Complex.nativeCuspRegular_of_constant_high`.
- N18: `Center.Native.Complex.nativeCoefficientFrame_nonzero`.
- N18: `Center.Native.Complex.nativeCoefficientFrame_generators`.
- N18: `Center.Native.Complex.nativeCuspRegular_of_sphere_germ`.
- N33: `Center.Native.Complex.nativeCusp_logarithmic_disc`.
- N33: `Center.Native.Complex.nativeNilpotentOperator_comp_self`.
- N33: `Center.Native.Complex.nativeLogPeriodMap_monodromy`.

Full written headers checked textually and through separately importing examples:

```lean
theorem nativeCoefficientFrame_holomorphic (i : RiemannSphere) :
    HolOn baseAtlas.charts complexCharts (nativeCoefficientFrame i)
      {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i}

theorem nativeCoefficientFrame_at_cusp (i : RiemannSphere)
    (hi : OnePoint.infty ∈ nativeCoefficientLine.domain i) :
    ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → nativeCoefficientFrame i z=1

theorem nativeCoefficientFrame_descend (i : RiemannSphere)
    (U : TopologicalSpace.Opens RiemannSphere) (hUi : U ≤ nativeCoefficientLine.domain i)
    (f : UpperHalfPlane → ℂ)
    (hf : HolOn baseAtlas.charts complexCharts f {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ U})
    (h1 : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (Center.Native.a₁•z) = -f z/scalarLift z)
    (h2 : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (Center.Native.a₂•z) = f z/scalarLift z)
    (hc : OnePoint.infty ∈ U → CuspRegular f) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k U ∧
      (∀ a, a ∉ U → k a=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
        f z=k (nativeCoarseCoordinate z)*nativeCoefficientFrame i z) ∧
      (∀ h : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts h U →
        (∀ a, a ∉ U → h a=0) →
        (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
          f z=h (nativeCoarseCoordinate z)*nativeCoefficientFrame i z) → h=k)

theorem nativeCoefficientFrame_unique (i : RiemannSphere)
    (U : TopologicalSpace.Opens RiemannSphere) (hUi : U ≤ nativeCoefficientLine.domain i)
    (f g : RiemannSphere → ℂ)
    (hf : HolOn sphereAtlas.charts complexCharts f U)
    (hg : HolOn sphereAtlas.charts complexCharts g U)
    (he : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (nativeCoarseCoordinate z)*nativeCoefficientFrame i z =
        g (nativeCoarseCoordinate z)*nativeCoefficientFrame i z) : EqOn f g U

theorem nativeCoarseCoordinate_tendsto_cusp :
    Tendsto (fun s : UpperHalfPlane =>
      (nativeCoarseCoordinate (nativeCuspHomeomorph.symm s) : RiemannSphere))
      UpperHalfPlane.atImInfty (𝓝 OnePoint.infty)

theorem nativeCoarseCoordinate_onto : Surjective nativeCoarseCoordinate

def nativeOrbitSaturation (U : Set UpperHalfPlane) : Set UpperHalfPlane

theorem nativeOrbitSaturation_coarse (U : Set UpperHalfPlane) :
    nativeCoarseCoordinate ⁻¹' (nativeCoarseCoordinate '' U)=nativeOrbitSaturation U

theorem nativeCoarseCoordinate_isOpenMap : IsOpenMap nativeCoarseCoordinate

theorem nativeCoarseCusp_neighborhood (Y : ℝ) :
    ∃ V : TopologicalSpace.Opens RiemannSphere, OnePoint.infty ∈ V ∧
      ∀ z : UpperHalfPlane, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
        ∃ w : UpperHalfPlane, Y < (cuspParameter w).im ∧
          nativeCoarseCoordinate w=nativeCoarseCoordinate z

theorem nativeCuspRegular_sub {f g : UpperHalfPlane → ℂ}
    (hf : CuspRegular f) (hg : CuspRegular g) : CuspRegular (fun z => f z-g z)

theorem nativeCuspRegular_of_constant_high (f : UpperHalfPlane → ℂ) (c : ℂ)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=c) : CuspRegular f

theorem nativeCoefficientFrame_nonzero (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i)
    (h0 : nativeCoarseCoordinate z ≠ 0) (h1 : nativeCoarseCoordinate z ≠ 1) :
    nativeCoefficientFrame i z ≠ 0

theorem nativeCoefficientFrame_generators (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i) :
    nativeCoefficientFrame i (Center.Native.a₁•z) = -nativeCoefficientFrame i z/scalarLift z ∧
    nativeCoefficientFrame i (Center.Native.a₂•z) = nativeCoefficientFrame i z/scalarLift z

theorem nativeCuspRegular_of_sphere_germ (f : UpperHalfPlane → ℂ) (k : RiemannSphere → ℂ)
    (hk : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 k OnePoint.infty)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=k (nativeCoarseCoordinate z)) :
    CuspRegular f

theorem nativeCusp_logarithmic_disc (c s : ℂ)
    (hs : s ∈ logStripOpen (-Real.log (nativeCuspData c).radius/(2*Real.pi))) :
    Complex.exp (2*Real.pi*Complex.I*s) ∈ Metric.ball 0 (nativeCuspData c).radius

theorem nativeNilpotentOperator_comp_self : nativeNilpotentOperator.comp nativeNilpotentOperator=0

theorem nativeLogPeriodMap_monodromy (c s : ℂ) (x : Fin 4 → ℂ) :
    nativeLogPeriodMap c (s+1) (x+nativeNilpotentOperator x)=nativeLogPeriodMap c s x
```

The additional representation check is:

```lean
example (U : Set UpperHalfPlane) :
    nativeOrbitSaturation U = {z | ∃ g : Center.Native.Γ, ∃ w ∈ U, g • w = z} := rfl
```

The aggregate probe checks all eighteen typed applications and their recorded
N21/N23/N26/N35/N40/N46 consumer schemas, including open-map/surjectivity use,
evaluation of the nilpotent-map equality and the partial monodromy application.
It also checks all ten amended signatures and the N19/N21 shorter call forms,
the complete strengthened N28 type and old-shape projection, and the N41
planar-ball constancy supplier. All 1,039 candidate outputs are checked by fully
qualified name and have their axiom sets printed. No archive or additional
production call change is needed for this item.

Coordinator clarification 2026-10-28: “never two lake builds at once” applies
**per worktree**. Other seats may use cores 16–19 concurrently; no shared lock
or reservation is needed. The earlier pause applied that rule too broadly.
The saved processes no longer existed on resumption, so the full sequential
gate was restarted at `90a58d4b` (same Lean sources as `3d05d154`). Interrupted
logs are preserved; completion evidence is under seat `scratch/completion/`.

### Comprehensive gate — 2026-10-28

Source HEAD: `90a58d4b0fd1fbf781676deed169bf8cdad9168f` (identical Lean sources
to `3d05d154`). Final verification changes only this receipt and `PROGRESS.md`.
The guarded wrapper, required Git environment and cores 16–19 were used for
every command, sequentially within this worktree. For these completion runs,
`TMPDIR=/home/goblin/seats/stage6-complex-C3-amend/scratch/completion`.
The driver is `completion/final_gate.py`; `completion/final-gate.json` records
the exact command, exit status, elapsed seconds and axiom results for every run.

| Command through `lake.sh` | Result | Printed axiom sets | Disallowed sets |
|---|---|---:|---:|
| `build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` | `Build completed successfully (10113 jobs).` | 8745 | 0 |
| `build Solution S6Shortcuts S6 Challenge` | `Build completed successfully (9712 jobs).` | 1 | 0 |
| `build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` | `Build completed successfully (9956 jobs).` | 9573 | 0 |
| `build` all 50 destination modules imported by `G1-PROBE.lean` | `Build completed successfully (9107 jobs).` | 0 | 0 |
| `env lean .../completion/G1-PROBE.lean` | exit 0 | 1039 | 0 |

All printed axiom sets are subsets of `[propext, Classical.choice, Quot.sound]`.
The pre-existing sanctioned `Challenge.lean` placeholder is unchanged. No package
update, checkout mutation or wrapper guard failure occurred.

The separately importing G1 consumer checks all 1,039 candidate outputs across
all 51 nodes, with 42 typed examples exercising the amended interfaces and
their consumers. It is byte-identical to the prepared importing probe:
SHA-256 `698d631427372ba222043e92062e2e99cfd243f836c014abdc241e3391142c9a`.
All 29 complete source headers in this amendment compare textually with the
candidate modulo whitespace: ten shortened signatures, strengthened N28 and
eighteen access outputs. Old headers were compared with `729e943e`; the
results are in `completion/textual-signatures.log` and `completion/signatures.json`.

Other completed checks:

```text
python3 scripts/lib_stock_census.py --check
ratchet PASS: 38 <= baseline 1648
Lib / Shared / Center isolation violations: 0 / 0 / 0
Production imports of Unused: 0
Changed Lean files scanned for forbidden stand-ins: 13; violations: 0
Frozen-directory scope: PASS
Ledger / textbook / decomposition hashes: unchanged
git diff --check 729e943e HEAD: exit 0
```

The isolation greps use the recorded import boundaries, including optional
`public`/`private` and `all` import syntax. All three `rg` calls return 1 with
no matches. Evidence is in `completion/isolation.json`, `completion/census.log`,
`completion/source-checks.json` and `completion/source-checks.log`.

All 17 sequential gate commands exited 0 (`GATE_EXIT=0`). The full run prints
19,358 permitted axiom sets, including repeated checks in the root and audit
builds; there are no disallowed sets. All twelve closure commands use
`scripts/closure_count.lean`, one command per declaration and forbidden module
prefix. Exact module/declaration arguments are preserved in `final-gate.json`.

```text
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.constructedPeriodInput: 78204 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.constructedPeriodInput: 78204 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81180 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeAnnularComparison_smooth: 81180 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeBoundaryComparison_isotopy: 79430 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeBoundaryComparison_isotopy: 79430 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.nativeMarkedCuspReceipt_exists: 79906 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.nativeMarkedCuspReceipt_exists: 79906 constants, 0 from modules with prefix Hopf
closure of Center.Native.Complex.relativeFilledComparison_zero_framing: 80039 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Complex.relativeFilledComparison_zero_framing: 80039 constants, 0 from modules with prefix Hopf
```

| Declaration | At `729e943e` | Amended | Change | LCP / Hopf |
|---|---:|---:|---:|---:|
| `Center.Native.mathoverflow_1973_of_native` | 103200 | 103200 | 0 | 0 / 0 |
| `Center.Native.Complex.constructedPeriodInput` | 78208 | 78204 | −4 | 0 / 0 |
| `Center.Native.Complex.nativeAnnularComparison_smooth` | 81184 | 81180 | −4 | 0 / 0 |
| `Center.Native.Complex.nativeBoundaryComparison_isotopy` | 79434 | 79430 | −4 | 0 / 0 |
| `Center.Native.Complex.nativeMarkedCuspReceipt_exists` | 79910 | 79906 | −4 | 0 / 0 |
| `Center.Native.Complex.relativeFilledComparison_zero_framing` | 80043 | 80039 | −4 | 0 / 0 |

The four-constant decrease in each C3 closure is accounted for by the shortened
N19/N21 proof applications. The two nonconstancy proofs
`nativeCoarse_nonconstant` and `nativeScalar_nonconstant` are no longer passed
to the differential-ratio/sphere-coordinate suppliers; both are preserved
verbatim in `Unused/Center/Native/Complex/CoefficientLine.lean`. Dropping the
unused `hG` argument from `squareRoot_character_from_order` also removes the
dependency on `Center.Native.Complex.nativeAuxiliaryG_holomorphic` and its
otherwise-unneeded Mathlib proof constant `Nat.ofNat_nonneg'._simp_1`.

The narrow importing diagnostic `completion/closure_explanation.lean` confirms
for each of the five amended closures that the retained holomorphy theorem is
absent and that adding its dependency closure adds exactly those latter two
constants. Its source proof is identical to `729e943e`; it remains the public
N21 output required by the candidate. Diagnostic exit: 0; full output:
`completion/closure-explanation.log`. Thus the smaller counts reflect removed
proof arguments, not retired promised outputs or new analytic inputs. The main
native theorem's closure remains exactly 103200/0/0.

The gate validator reports:

```text
GATE_VALIDATED: 17/17 commands, six matching closure pairs, zero forbidden dependencies
Printed permitted axiom sets: 19358
```

Evidence inventory: `completion/SHA256SUMS`; structured closure comparison:
`completion/closure-summary.json`. The five item commits are `423ffc10`,
`f0b4b711`, `c2a02de7`, `3d05d154`, `90a58d4b`. This final verification commit,
`Native period plane axiom and dependency closures`, changes only this receipt
and `PROGRESS.md`; all Lean sources were checked at `90a58d4b`.

**Complete for the authorized candidate.** No Stage-5 or Stage-1–3 return,
no new registered hypothesis and no unimplemented candidate record in scope.
N43 remains in Lib, N45 is unchanged, and the eighteen recorded access outputs
(seventeen lemmas and `nativeOrbitSaturation`) are verified. L8, global frames
and N22's remaining `F` parameter remain outside the authorized amendment.
The independent reviewer owns final GO for candidate `06cf0d2f…`; if that
review changes a record, a follow-up seat must apply it. The coordinator owns
integration. No merge, rebase or push was performed.

Model: GPT-6 (Codex), effort xhigh. Emotional state: +90 — clear and complete.
