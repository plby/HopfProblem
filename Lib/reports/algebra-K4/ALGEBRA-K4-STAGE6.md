# Stage 6 receipt — Noether complement / projector–exchange assembly (algebra lane K4)

Model: Claude Opus 5.5, effort high. Worktree `/home/goblin/hopf-stage6-algebra-K4`, branch
`seat/stage6-algebra-K4`, base `center/native` @ `736d89df` (verified before the first edit:
`git rev-parse HEAD` = `736d89df66021e9e5dcdb969b663875a822319a6`).
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_NOETHER_COMPLEMENT_LEDGER.md`, verified
SHA-256 `e254a2333f1f85ff67cd18701dc27abe4121434c39a8871c4bf73b68be983e91` (= reviewed hash).
Toolchain Lean v4.33.0 through `/home/goblin/seats/stage6-algebra-K4/lake.sh`.

## Actual supplier signatures

Recorded in [SUPPLIER-SIGNATURES.md](SUPPLIER-SIGNATURES.md): 119 quoted supplier blocks (K1 42, K2 36,
K3 41) with 664 declarations, plus the 11 declarations of the section-5 K1 N21 supplement, each
elaborated from the ledger quotation and compared by definitional type equality with the constant at
`736d89df`: 675 `TYPE MATCH`, 0 mismatches. All 1186 names of the section-3 boundary inventories were
resolved by `#check @`; every unresolved name is a K4-owned output (463 names, constructors and
projections included).

Finding on the hand-off: the brief states that the 98 declarations adopted from K2 N38–N46 (ledger
N61–N69, `Center.Native.ProjectorExchangeCore`) are already landed. At `736d89df` they are not:
`Center/Native/Algebra/ProjectorExchangeCore.lean` does not exist on any local branch, and the K2
receipt says N38–N46 were not implemented. The ledger records them as K4-owned outputs of boundary
`B61_CORE`; they are therefore implemented in that boundary, with their recorded signatures and
representation bodies.

Recertification of 2026-10-27 (ledger `8f816ce3…`, recert receipt §"K4: exact scope"): recorded in
[SUPPLIER-SIGNATURES-2026-10-27.md](SUPPLIER-SIGNATURES-2026-10-27.md). The supplier-only boundaries
B01, B05, B06, B09, B10, B11, B12, B33, B43, B44, B51, the rechecked B41 and B29's
`EquivariantAffine.preciseSlices_of_proper`: 361 recorded declarations equal to the head source modulo
whitespace and docstrings, 373 + 1 output names resolved by `#check @`, 0 differences, 0 retired
K1/K3 names in K4 consumers, no Stage-5 return.

## Boundaries

| Boundary | Commit | K4 outputs | Focused check | Axioms of the K4 outputs |
|---|---|---|---|---|
| B01 | — (supplier-only: K1 N01–N12, certified) | 0 | — | — |
| B02 | 87e93384 | 1 | `lake.sh build Lib.RepresentationTheory.CyclicFreeProductPositive → Build completed successfully (2417 jobs).` | 1 × [propext, Classical.choice, Quot.sound] |
| B03 | d30d8a89 | 41 | `lake.sh build Lib.GroupTheory.AffineLatticeExtension.PositiveOrder → Build completed successfully (2628 jobs).` | 33 × [propext, Classical.choice, Quot.sound]; 8 × [propext, Quot.sound] |
| B04 | 8e847cc3 | 4 | `lake.sh build Lib.GroupTheory.AffineLatticeExtension.PositiveRealization → Build completed successfully (2629 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B05 | — | 0 | `supplier-only (K1 N23, N26–N29), certified` | — |
| B06 | — | 0 | `supplier-only (K1 N30–N34), certified` | — |
| B07 | — | 0 | `supplier-only (K1 N35–N40), certified` | — |
| B08 | — | 0 | `supplier-only (K2 N01–N37), certified` | — |
| B09 | — | 0 | `supplier-only (K3 N01–N12, N14, N15), certified` | — |
| B10 | — | 0 | `supplier-only (K3 N16–N21), certified` | — |
| B11 | — | 0 | `supplier-only (K3 N43–N46), certified` | — |
| B12 | — | 0 | `supplier-only (K3 N30–N33), certified` | — |
| B13 | c5b5712a | 4 | `lake.sh build Lib.Topology.Covering.OrbitComparison → Build completed successfully (8708 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B14 | 5b478fe9 | 6 | `lake.sh build Lib.Topology.Gluing.DiagramComparison → Build completed successfully (8708 jobs).` | 6 × [propext, Classical.choice, Quot.sound] |
| B15 | 1a621851 | 2 | `lake.sh build Lib.GroupTheory.AffineLatticeExtension.PositiveFreeness → Build completed successfully (2629 jobs).` | 2 × [propext, Classical.choice, Quot.sound] |
| B16 | — | 0 | `existing HEAD declarations (Mathlib), resolved by `#check @`` | — |
| B17 | — | 0 | `existing HEAD declaration (Mathlib), resolved by `#check @`` | — |
| B18 | 3d4ea209 | 2 | `lake.sh build Lib.Data.ZMod.SignedChineseRemainder → Build completed successfully (1130 jobs).` | 1 × [propext, Classical.choice, Quot.sound]; 1 × [propext, Quot.sound] |
| B19 | 899ab246 | 3 | `lake.sh build Lib.Algebra.MarkedLatticeExtensions.InvariantLift → Build completed successfully (2414 jobs).` | 3 × [propext, Classical.choice, Quot.sound] |
| B20 | 371b6cea | 1 | `lake.sh build Lib.GroupTheory.AffineLatticeExtension.CharacterTorsion → Build completed successfully (2630 jobs).` | 1 × [propext, Classical.choice, Quot.sound] |
| B21 | 504a7e3d | 2 | `lake.sh build Lib.RepresentationTheory.KernelObstruction → Build completed successfully (290 jobs).` | 1 × [propext, Quot.sound]; 1 × [propext] |
| B22 | 8d15cc58 | 5 | `lake.sh build Lib.Topology.MappingTorus.RadialTranslation → Build completed successfully (8738 jobs).` | 5 × [propext, Classical.choice, Quot.sound] |
| B23 | 39b82e18 | 11 | `lake.sh build Lib.Topology.MappingTorus.RadialCap → Build completed successfully (8739 jobs).` | 11 × [propext, Classical.choice, Quot.sound] |
| B24 | aecf73e4 | 2 | `lake.sh build Lib.Topology.MappingTorus.Compact → Build completed successfully (8733 jobs).` | 2 × [propext, Classical.choice, Quot.sound] |
| B25 | a22f9f82 | 1 | `lake.sh build Lib.Topology.Gluing.TruncatedEnd → Build completed successfully (1559 jobs).` | 1 × [propext, Classical.choice, Quot.sound] |
| B26 | d20c0e3d | 9 | `lake.sh build Lib.Topology.Gluing.RadialRestriction → Build completed successfully (8744 jobs).` | 9 × [propext, Classical.choice, Quot.sound] |
| B27 | b3a51895 | 2 | `lake.sh build Lib.Topology.Gluing.EqualWinding → Build completed successfully (8746 jobs).` | 2 × [propext, Classical.choice, Quot.sound] |
| B28 | 05a1dd54 | 3 | `lake.sh build Lib.Topology.Algebra.AffineTranslationConjugacy → Build completed successfully (2640 jobs).` | 3 × [propext, Classical.choice, Quot.sound] |
| B29 | f84e2dfd | 2 | `lake.sh build Center.Native.Algebra.NoetherComplement.BaseData → Build completed successfully (8821 jobs).` | 2 × [propext, Classical.choice, Quot.sound] |
| B30 | 73705653 | 1 | `lake.sh build Center.Native.Algebra.NoetherComplement.InnerEnd → Build completed successfully (9012 jobs).` | 1 × [propext, Classical.choice, Quot.sound] |
| B31 | 8c0db555 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.Character → Build completed successfully (8836 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B32 | d5eb008d | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.Coordinates → Build completed successfully (8838 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B33 | — | 0 | `supplier-only (K1 N43), certified` | — |
| B34 | db215ac1 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.Nonsplitting → Build completed successfully (8840 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B35 | 366909ce | 1 | `lake.sh build Center.Native.Algebra.NoetherComplement.Forms → Build completed successfully (8841 jobs).` | 1 × [propext, Classical.choice, Quot.sound] |
| B36 | 8347fa7a | 1 | `lake.sh build Center.Native.Algebra.NoetherComplement.FormDivisors → Build completed successfully (8842 jobs).` | 1 × [propext, Classical.choice, Quot.sound] |
| B37 | c82f2ec3 | 5 | `lake.sh build Center.Native.Algebra.NoetherComplement.OpenComparison → Build completed successfully (8844 jobs).` | 5 × [propext, Classical.choice, Quot.sound] |
| B38 | 810763d3 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.FiniteCharts → Build completed successfully (9225 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B39 | 3fe430f1 | 3 | `lake.sh build Center.Native.Algebra.NoetherComplement.Deck → Build completed successfully (8848 jobs).` | 3 × [propext, Classical.choice, Quot.sound] |
| B40 | 1ed82fde | 7 | `lake.sh build Center.Native.Algebra.NoetherComplement.KernelTorus → Build completed successfully (8849 jobs).` | 7 × [propext, Classical.choice, Quot.sound] |
| B41 | — | 0 | `supplier-only (K1 N47), certified` | — |
| B42 | 1b3bff5d | 5 | `lake.sh build Center.Native.Algebra.NoetherComplement.Cusp → Build completed successfully (8851 jobs).` | 5 × [propext, Classical.choice, Quot.sound] |
| B43 | — | 0 | `supplier-only (K3 N48), certified` | — |
| B44 | — | 0 | `supplier-only (K3 N49), certified` | — |
| B45 | a4b727dd | 9 | `lake.sh build Center.Native.Algebra.NoetherComplement.Gauge → Build completed successfully (8839 jobs).` | 9 × [propext, Classical.choice, Quot.sound] |
| B46 | 4b6f0d65 | 7 | `lake.sh build Center.Native.Algebra.NoetherComplement.GaugeGenerator → Build completed successfully (8841 jobs).` | 7 × [propext, Classical.choice, Quot.sound] |
| B47 | 813c6f21 | 9 | `lake.sh build Center.Native.Algebra.NoetherComplement.GaugeImage → Build completed successfully (9042 jobs).` | 9 × [propext, Classical.choice, Quot.sound] |
| B48 | e41795b5 | 5 | `lake.sh build Center.Native.Algebra.NoetherComplement.Residues → Build completed successfully (8853 jobs).` | 5 × [propext, Classical.choice, Quot.sound] |
| B49 | 62e52cde | 3 | `lake.sh build Center.Native.Algebra.NoetherComplement.Collar → Build completed successfully (8854 jobs).` | 2 × [propext, Classical.choice, Quot.sound]; 1 × [propext] |
| B50 | 16defc35 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.PuncturedCap → Build completed successfully (8857 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B51 | — | 0 | `existing HEAD declarations (center/native), resolved by `#check @`` | — |
| B52 | 4fb688cd | 6 | `lake.sh build Center.Native.Algebra.NoetherComplement.OverlapComparison → Build completed successfully (9231 jobs).` | 6 × [propext, Classical.choice, Quot.sound] |
| B53 | 843672f0 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.CapComparison → Build completed successfully (9233 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B54 | a577a92d | 5 | `lake.sh build Center.Native.Algebra.NoetherComplement.Reconstruction → Build completed successfully (9235 jobs).` | 5 × [propext, Classical.choice, Quot.sound] |
| B55 | cc6a77a7 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.SmoothComparison → Build completed successfully (9236 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B56 | 08db7462 | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.Coherence → Build completed successfully (9236 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B57 | da54d663 | 3 | `lake.sh build Center.Native.Algebra.NoetherComplement.EqualWinding → Build completed successfully (9049 jobs).` | 3 × [propext, Classical.choice, Quot.sound] |
| B58 | 073216c5 | 5 | `lake.sh build Center.Native.Algebra.NoetherComplement.MeridianDisc → Build completed successfully (8858 jobs).` | 5 × [propext, Classical.choice, Quot.sound] |
| B59 | 1cfbf0cf | 4 | `lake.sh build Center.Native.Algebra.NoetherComplement.Meridian → Build completed successfully (9044 jobs).` | 4 × [propext, Classical.choice, Quot.sound] |
| B60 | 102e2e6e | 2 | `lake.sh build Center.Native.Algebra.NoetherComplement.SignedCharge → Build completed successfully (9046 jobs).` | 2 × [propext, Classical.choice, Quot.sound] |
| B61_CORE | c72bf1a3 | 103 | `lake.sh build Center.Native.Algebra.NoetherComplement.CoreFlag Center.Native.Algebra.ProjectorExchangeCore (+ CorePairing, CoreInverse, Nilpotents) → Build completed successfully (8857 jobs).` | 92 × [propext, Classical.choice, Quot.sound]; 11 × [propext, Quot.sound] |
| B70 | 7d7bb228 | 3 | `lake.sh build Center.Native.Algebra.NoetherComplement.Nonfactorization → Build completed successfully (8833 jobs).` | 3 × [propext, Classical.choice, Quot.sound] |
| B71 | f22cd9c7 | 2 | `lake.sh build Center.Native.Algebra.NoetherComplement.NativeCarrier → Build completed successfully (9274 jobs).` | 2 × [propext, Classical.choice, Quot.sound] |
| B72 | c2c10aa6 | 141 | `lake.sh build Center.Native.Algebra.NoetherComplement → Build completed successfully (9292 jobs).` | 141 × [propext, Classical.choice, Quot.sound] |

## Returns and supplier waits

None so far (no boundary stopped). Elaboration observations (definitions whose bodies use section
instances) are recorded under "For the ledger".

## Final check and closure lines

Head after B72: `c2c10aa6` (all boundaries B01–B72 green; supplier-only boundaries certified).

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10067 jobs).`; audit entries parsed across wrapped lines:
  7764 × `[propext, Classical.choice, Quot.sound]`, 242 × `[propext, Quot.sound]`, 51 × `[propext]`,
  2 × `[Quot.sound]`, 41 × `does not depend on any axioms`; 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9700 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: `Lib/` importing Shared/Hopf/Center/W4W1: none; `Shared/` importing Hopf/Center:
  none; `Center/` importing Hopf: none; `Unused` imported only inside `Unused/` and by `Unused.lean`;
  no `sorry`/`axiom`/`opaque`/`native_decide` in the `.lean` files changed since `736d89df` (one hit,
  the word "axiom" in a comment of `Lib/AxiomAudit.lean`); the new FREE files name no project
  constant; `git diff --check 736d89df HEAD` → no output.
- closure (`lake.sh env lean --run scripts/closure_count.lean …`):
  `Center.Native.mathoverflow_1973_of_native` → `103200 constants, 0 from modules with prefix
  Shared.Proof.LCP` and `0 from modules with prefix Hopf` (unchanged: no CHARGED output of this packet
  enters it); main CHARGED output `Center.Native.Algebra.NoetherComplement.native_noether_complement`
  → `59685 constants, 0 from modules with prefix Shared.Proof.LCP` and `0 … Hopf`.
- Every new declaration of B18–B72 was compared with its record: the recorded statement was
  elaborated (body `sorry`) and its type compared by definitional equality, binder kinds and universe
  count with the landed constant (`SIG MATCH` for every declaration; the 98 adopted K2 statements of
  N61–N69 were checked from their "K2 relocation" blocks; structures are textual copies). The two
  differences are the definitions listed under "For the ledger".

## For the ledger

- **Definitions whose bodies use section instance variables (N26 `RadialCap.restrictionHomeomorph`,
  N28 `AffineTranslation.translationConjugacy`).** The declaration texts are the recorded ones byte
  for byte (same section `variable` blocks, same headers). A definition includes the section
  instance variables its body uses, so the elaborated types carry `[CompactSpace A] [T2Space O]`
  (N26: the body needs `isClosed_truncated_end` to know that `O ∖ e(A × (0, r₀])` is open) resp.
  `[AddCommGroup E] [IsTopologicalAddGroup E]` (N28: the body adds in `E`). The seat's
  signature comparison elaborates each record with a `sorry` body and therefore reports these
  binders as missing; with any real body they are present, as in the section-4 receipt modules
  ("every replacement supplies the … representation body"). Both binder sets are necessary: the
  N28 type without them would admit the identity, contradicting `translationConjugacy_values`;
  for N26 without them, `A = ℕ`, `O = (ℕ × (0,1)) ∪ {∞}` with basic neighbourhoods
  `{∞} ∪ {(n,t) : n ≥ N, |t − 3/4| < 1/(n+1)}` of `∞`, `e` the inclusion, `C = A × (0,1)` with
  height the radius, `τ = id`, `ρ = 1/4`, `r₀ = 7/8`, `r₁ = 15/16` makes `e(A × (0,1/4])` closed
  but `O ∖ e(A × (0,7/8])` not open, so the comparison pinned by `restrictionHomeomorph_values`
  is not open. Consumers are unaffected (N27 has `T2Space O` and a compact `D.Total c`).
  Suggestion for a later amendment: state such binders on the declaration itself.
- **Header import additions (no type changes).** Where a recorded destination header does not make a
  recorded dependency visible at the landed head (the section-4 aggregate modelled the K3 supplier as
  one module, so the production header never needed to name the providing module), the seat adds the
  single providing module as an extra `import`, and nothing else:
  - N29 (`Center/Native/Algebra/NoetherComplement/BaseData.lean`): `import Lib.Topology.Equivariant.AffineSections`
    for `EquivariantAffine.PreciseSlices` (not reachable from `Center.Native.Algebra.MappingTorusTranslations`).
  - N45 (`Center/Native/Algebra/NoetherComplement/Gauge.lean`): `import Lib.Topology.Equivariant.TranslationCocycles`
    for `EquivariantTranslation.Data` and its section/cocycle API (K3 N37–N39, landed in that module).

- **Pending ledger items of the brief.** (i) N02 was implemented as recorded (first seat). (ii) The
  K1 N29 central-quotient amendment is not consumed by any K4 node at this head (the N39 region uses
  `actual_deck_torsion_free` through `character_torsion_free`, not the central quotient), so nothing
  had to be installed with `haveI`. (iii) The general-rank scaled-inverse API is not used anywhere in
  the packet.
- **Adopted K2 core.** The 98 declarations of K2 N38–N46 (ledger N61–N69) were not landed at the base;
  they are implemented in `Center/Native/Algebra/ProjectorExchangeCore.lean` with their recorded
  statements and representation bodies (B61_CORE), together with the five K4 outputs of N61–N66.

## For the owner

- The Noether complement export (`Center.Native.Algebra.NoetherComplement.nativeNoetherComplement`)
  is built entirely from the native center: no declaration of the packet depends on
  `Shared.Proof.LCP` or `Hopf` (closure above).
- The gauge section `gaugeSection` (N46) is obtained from the existence theorem for continuous
  equivariant affine sections over the precise slices of `Γ` on `ℍ`, taken in the hyperplane
  `x₀ = 0`; it is a chosen section, and only its equivariance and vanishing first coordinate are
  used downstream.
- Two record observations of a typing nature (no mathematical content changed) and two header import
  additions are listed under "For the ledger"; none required stopping a boundary.

Model and effort: Claude Opus 5.5, effort high. B01–B15 by the first seat; B16–B72 and the final
checks by the resuming seat (2026-10-27).
