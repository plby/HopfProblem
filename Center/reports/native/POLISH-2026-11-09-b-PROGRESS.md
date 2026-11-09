# Hygiene pass 2026-11-09 (second pass): progress

Branch `seat/polish-2026-11-09-b`, base center/native `1b92d60b8`. Receipt:
`Center/reports/native/POLISH-2026-11-09-b.md` (written last).

## Done
- Audit commit A (`Lib/AxiomAudit.lean`): probes for `ConstantCohomologyNaturality.pushforwardHom_id_isIso`,
  `neighborhoodCohomologyEquiv_zero_eq` and the 17 FullAlternation/FullNormalization component lemmas; removed
  the probes of `h1EvaluationIso_hom`, the six Poincaré helpers and `homotopy_spec_zero` (moved to `Unused` next).

## In progress
- Unused moves and per-review hygiene commits.

## Next
- One commit per review source; final audit commit for newly public names; gate, chain, checks, receipt.

## Blocked
- none
