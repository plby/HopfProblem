# K3 Stage 6 — progress (mapping-torus translations)

Resume from this file and the branch alone. Brief: `/home/goblin/seats/stage6-algebra-K3/SEAT.md`.
Ledger (frozen): `/home/goblin/s6-notes/S6-W1-W4/LIB_MAPPING_TORUS_TRANSLATIONS_LEDGER.md`
(SHA-256 `8dff6d74…cae3d17a`, verified; amended for N33 only and re-frozen at `52e52ef0…cc45f138`, verified 2026-10-26). Base `f396d684`. Receipt: `ALGEBRA-K3-STAGE6.md` here.

Workflow per boundary: write the recorded declarations, `lake.sh build <module>`, probe all outputs
of the boundary (`#check` + `#print axioms` from an importing file), register the module in
`Lib.lean` / `Center.lean` and its outputs in `Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean`,
append the receipt entry, commit (one boundary per commit).

## Amendment packet 2026-10-27 (ledger cff9368f…) — complete

Brief: `/home/goblin/seats/stage6-algebra-K3-amend/SEAT.md`. Base `736d89df` (center/native), branch
`seat/stage6-algebra-K3-amend`. Frozen: ledger `cff9368f521162089f96dd10b650692c8417f2bf50ba961a50d1bf140c820bbb`,
textbook `9011272d…e39`, decomposition `12c00f1e…a155a2e` (all verified); GO = "Final GO 2026-10-27" of
`LIB_MAPPING_TORUS_TRANSLATIONS_LEDGER_REVIEW.md` (§5 = the work list). Source deltas are exactly the
reviewed scratch overlays `/home/goblin/seats/amend-algebra-K3-review/scratch/overlay-src/` (diff
against HEAD = the restatements + promotion + corollary only).

Plan, one commit per boundary in ledger order (registrations append a section per boundary at the
end of `Lib/AxiomAudit.lean`; all 59 pre-existing names were probed at the base: all within
`[propext, Classical.choice, Quot.sound]`):

| Step | Boundary | Work | Commit |
|---|---|---|---|
| 1 | B04 | register 13 outputs || done (this step's commit; see `git log`) |
| 2 | B06 | register 3 || done (this step's commit; see `git log`) |
| 3 | B08 | register 1 || done (this step's commit; see `git log`) |
| 4 | B12 | `interpolate_covariant` public; register 2 || done (this step's commit; see `git log`) |
| 5 | B14 | register 2 || done (this step's commit; see `git log`) |
| 6 | B16 | register 1 || done (this step's commit; see `git log`) |
| 7 | B19 | register 2 || done (this step's commit; see `git log`) |
| 8 | B22 | register 5 || done (this step's commit; see `git log`) |
| 9 | B23 | `boundary_extension` without `hb hr`; register 8 || done (this step's commit; see `git log`) |
| 10 | B24 | `open_end_extension`, `joint_end_correction`, `smooth_joint_end_correction`; call site; `hT2` of `native_gluing_comparison` || done (this step's commit; see `git log`) |
| 11 | B25 | `end_family_extension` || done (this step's commit; see `git log`) |
| 12 | B26 | register 3 || done (this step's commit; see `git log`) |
| 13 | B28/B29 | retire the 11 shrink/compareShrunk declarations to `Unused/{Topology,Geometry/Manifold}/Gluing/OpenEmbedding.lean` (interdependent: one commit) || done (this step's commit; see `git log`) |
| 14 | B28 | register 5 || done (this step's commit; see `git log`) |
| 15 | B29 | register 4 || done (this step's commit; see `git log`) |
| 16 | B33 | retire `interpolate`, `smooth_interpolation` to `Unused/Topology/Equivariant/AffineSections.lean` || done (this step's commit; see `git log`) |
| 17 | B34 | add `preciseSlices_of_proper`; register || done (this step's commit; see `git log`) |
| 18 | B35/B36 | shared `variable` lines: `invariant_bump`, `invariant_partition`, `smooth_section`; register 3 || done (this step's commit; see `git log`) |
| 19 | B37 | register 2 || done (this step's commit; see `git log`) |
| 20 | B38 | `realize_smooth`; register 4 || done (this step's commit; see `git log`) |
| 21 | B44 | register 2 || done (this step's commit; see `git log`) |
| 22 | B53 | `native_smooth_gluing_of_extension` without `heq` || done (this step's commit; see `git log`) |
| 23 | — | receipt section, final gate, env diff, closure lines | done (this step's commit) |

All 23 steps done; commit hashes per boundary and all check lines are in the receipt section
"Amendment packet 2026-10-27 (ledger cff9368f…)" of `ALGEBRA-K3-STAGE6.md`. No returns, nothing blocked.
Next (not this seat): merge by the coordinator; K4 (`base_geometry` → `preciseSlices_of_proper`) and K5
recertification against the amended K3 types.

Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/algebra-K3-amend/` (base env dump `env-base.tsv`
from `EnvDump.lean`; prepared Unused files in `unused/`).

## Done (original packet)

- B01 (N01) `Lib/Topology/MappingTorus/LatticeModel.lean` — lattice data, torus, affine mapping torus,
  section group, isotopy.
- B02 (N02) `Lib/Topology/Covering/LatticeLifting.lean` — lattice covering, smooth torus, disjoint balls.
- B03 (N03) same file — Hausdorff, second countable, compact torus; parallelepiped representatives.
- B04 (N04) `Lib/Topology/MappingTorus/LatticeModelManifold.lean` — covering projection, charts, smooth structure, base circle and bundle charts, topology, deck freeness/properness, dimension.
- B05 (N05) same file — unique continuous lifts, lifts differ by a lattice vector, smooth lifts.
- B06 (N06) `Lib/Topology/MappingTorus/TranslationDefect.lean` (appended after the existing ComplexGeometry part) — translation by a section, laws, descent criterion, joint continuity and smoothness, uniqueness.
- B07 (N07) same file — the defect of a lift is a constant lattice vector.
- B08 (N08) same file — the full defect class, computed by any lift; change of lift.
- B09 (N09) same file — additivity of the defect, exact-covariance criterion (continuous and smooth).
- B10 (N10) same file — smooth affine recurrence for arbitrary M; every integral class has a smooth representative.
- B11 (N11) same file — isotopy invariance of the defect.
- B12 (N12) same file — isotopy classes ≅ Λ/(I−M)Λ, continuous and smooth.
- B13 (N13) same file — joint lifts, classes and (smooth) isotopies of families over an interval of radii.
- B14 (N14) same file — characters, intertwiners and naturality of the defect, affine conjugacy, the two scope examples.
- B15 (N15) same file — relative defect laws.
- B16 (N16) `Lib/Topology/MappingTorus/AffineUntwisting.lean` — the square-zero polynomial and its recurrence.
- B17 (N17) same file — integer powers M^j = 1 + j(M−1) and binomial defects.
- B18 (N18) same file — polynomial translation sections and multiples.
- B19 (N19) same file — untwisting A_{M,c} → A_{M,0}, conjugacy of translations, polynomial untwisting, naturality.
- B20 (N20) same file — constant conjugacy criterion.
- B21 (N21) same file — smooth untwisting for arbitrary M.
- B22 (N22) `Lib/Topology/MappingTorus/TranslationCollar.lean` — cutoff isotopy on a product collar, joint continuity and smoothness, converse.
- B23 (N23) `Lib/Topology/Collar/Extension.lean`, `Lib/Geometry/Manifold/Collar/Extension.lean` — isotopies, extension by the identity (continuous and smooth), boundary collars.
- B24 (N24) `Collar.open_end_extension`; `joint_end_correction`, `smooth_joint_end_correction` in TranslationCollar — open ends.
- B25 (N25) `Lib/Topology/Collar/Extension.lean` — extension of an end family from one isotopy.
- B26 (N26) gluing files — compatible homeomorphisms of gluings, empty gluings, gluing charts with smooth inclusions, smooth compatible maps.
- B27 (N27) — inner agreement on an open subcap.
- B28 (N28) gluing files — shrinking to an open subcap, continuous and smooth.
- B29 (N29) gluing files — comparison of the original gluings from agreement on a subcap, continuous and smooth.
- B30 (N30) `Lib/Topology/Equivariant/AffineSections.lean` — finite affine averages.
- B31 (N31) same file — precise slices, saturations, local sections.
- B32 (N32) same file — continuous global equivariant section.
- B33 (N33) same file — affine interpolation, equivariance for real t, joint continuity and smoothness (`00ce7fa4`, against the amended ledger).
- B34 (N34) same file — precise relatively compact slices for proper actions.
- B35 (N35) `Lib/Geometry/Manifold/Equivariant/AffineSections.lean` (invariant partition) + topological file (finite quotient preimages).
- B36 (N36) manifold file — smooth equivariant affine section (proof does not use N33).
- B37 (N37) `Lib/Topology/Equivariant/TranslationCocycles.lean` — lattice data with group action, cocycles, H¹, the class of an equivariant map, homotopy invariance.
- B38 (N38) same file — realization, classification, smooth homotopy and smooth realization (proof does not use N33).
- B39 (N39) same file — continuous peripheral restriction.
- B40 (N40) same file — smooth peripheral restriction.
- B41 (N41) same file — finite-order cocycle norm.
- B42 (N42) same file — translations on affine torus quotients.
- B43 (N43) `Lib/Topology/MappingTorus/Convention.lean` — inverse-monodromy convention.
- B44 (N44) same file — translation cocycles, linear convention, transport of translations.
- B45 (N45) same file — square-zero winding datum, bridge, shears.
- B46 (N46) same file — inverse datum, coinvariants of M⁻¹, base reversal.
- B47 (N47) — reparametrizing a gluing span.
- B48 (N48, CHARGED) `Center/Native/Algebra/MappingTorusTranslations.lean` — native lattice datum, coordinates, coinvariants ℤ².
- B49 (N49) — torus coordinates, A_{M₀,c₀} ≅ MT(g₀), the shear section, its polynomial form, agreement with cuspShearHomeo, full class (ℓ, 0).
- B50 (N50) — native translations, continuous and smooth classification, pushed-forward charts, chart compatibility, smoothness of native translations.
- B51 (N51) — the toric cap isotopy is −polynomial(c₀); affineParam as untwisted param.
- B52 (N52) — forward attachment along φ₀ ∘ s_ℓ and its class +(ℓ, 0).
- B53 (N53) — translation attachments, their gluings, the conditional continuous and smooth gluing comparisons.

## Next

- Nothing left: B01–B53 all committed. Final checks re-run after B33 and recorded in the receipt.

## Blocked / returns

- None open (the N33 return was resolved by the 2026-10-26 ledger amendment).

## Review fixes (2026-10-26) — complete

Commits: list `9c849203`, items 1–8 `e0c7308a`, `7b37aa0f`, `3f2f5b73`, `83444151`, `3766e05d`,
`1a24ba28`, `4f0db712`, `ee6d6e32`; item 9 is the commit adding the receipt section
"Review fixes 2026-10-26" (moves, deletions, helper table, "For the ledger", "For the owner", checks).

Review: `/home/goblin/s6-notes/review/stage6-algebra-K3-FABLE-REVIEW.md` (MERGEABLE WITH FIXES).
Brief: `/home/goblin/seats/briefs/fix-stage6-algebra-K3.md`. One commit per item.

1. Finding 3 — six dead public helpers → `Unused/` verbatim — done
2. Finding 5 — drop the dead imports `AffineQuotient` / `SquareZeroWinding` — done
3. Finding 8 — `Glue.emptyGlueHomeomorph` vs `ComplexManifold.emptyGlueHomeomorph` — done
4. Finding 2 — `compareAlong` / `capMap*` / `contMDiff_capMap` / `pushed_homeomorph_smooth` → FREE `Glue` — done
5. Finding 6 — unrecorded public declarations: unconsumed → `private`, consumed → receipt helper table — done (code; helper table in the receipt with item 9)
6. Finding 7 — generalise `Lib/Topology/Covering/Quotient.lean` ℂ→𝕜, delete the ℝ re-proofs — done (LatticeLifting re-proofs deleted; LatticeModelManifold `quotientCovering_smooth` kept, not a drop-in — see receipt)
7. Finding 11 code parts — `torusCongr` namespace; receipt notes — done (code; receipt notes with item 9)
8. Finding 10 — receipt axiom-line arithmetic — done
9. Receipt "Review fixes 2026-10-26" section — done
