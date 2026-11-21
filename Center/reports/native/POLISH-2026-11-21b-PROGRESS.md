# Hygiene pass 6 (polish-2026-11-21b) — progress

Base `c34e9c795`. Model: Claude Opus 5.5.

## Done
- Item 1: `CategoryTheory.InjectiveResolution.extZeroHomComplexIso_hom_comp_homSectionsComplexIso` landed in
  `Lib/Topology/Sheaves/SingularCochainSheaf/InjectiveComparison.lean` (probe in `Lib/AxiomAudit.lean`);
  `singularResolutionHom_sections` shortened (statement unchanged). Commit `66229bc63`.
- Item 2: `ConstantCohomologyNaturality.neighborhoodEvaluation_openComparison_eq_comparison` (the former inner `hL`)
  landed beside `neighborhoodEvaluation_openComparison` (which now rewrites with it); `cohomologyEvaluation_eq_comparison`
  derived from it. Commit: this one.

## In progress
- none

## Next
- Item 3 (`Unused.lean` index), item 4 (local instances), receipt, final checks.

## Blocked
- none
