# Unused receipt: the tripod retraction and the theta graph of a three-puncture cut

Move of the eleven retired outputs of R13-F3b (FP ledger `c3f432cb…`, record `R13-F3b`, `retired_outputs`) and of the
declarations only they use, verbatim, from `Lib/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean` to
`Unused/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean` (registered by one import line in `Unused.lean`).
The generation of the fundamental group (`cutBasedLoop_generates`) is proved by the two contractible sheets and does not
use the retraction. Full record: `Center/reports/native/FORWARD-PAGE-STAGE6.md`, section "Consumer sync", "Theta move".

Retired outputs (11): `cutTheta`, `cutThetaRetraction`, `cutThetaRetraction_fixed`, `cutThetaHomotopy`,
`cutCapTripodRetraction`, `cutCapTripodRetraction_coordinate`, `cutCapTripodHomotopy`, `cutCapTripodHomotopy_coordinate`,
`cutThetaRetraction_cap`, `cutThetaHomotopy_cap`, `cutThetaHomotopy_fixed` (namespace `TopCat.Sheaf.OrientedSurface`).

Their exclusive support (32): `cut_sorted_max`, `cutMax_comp_neg`, `cutMid_comp_neg`,
`continuous_of_closedEmbedding_cover'`, `continuous_cutGlue`, `cutTripodVector`, `continuous_cutTripodVector`,
`cutTripod_spec`, `cutTripod_mem`, `cutTripod_den_ne`, `cutTripodPoint`, `cutTripodVector_comp_neg`, `le_cutMid_of_mem`,
`cutTripodVector_zero`, `le_cutMax`, `cutTripodVector_of_tripod`, `cutTripod_tripod`, `cutCapTripodRetraction_val`,
`cutArc_half_opposite`, `cutReflection_arc_half_opposite`, `cutRadial_mid_value`, `cutRadial_mid_tripod`,
`cutCrossing_cap`, `cutTripod_eq_radial`, `cutCap_tripod_mem_theta`, `cutCap_compat`, `cutTripod_compat`,
`cutThetaGlue`, `cutThetaGlue_cap`, `continuous_cutThetaGlue`, `cutThetaGlue_mem`, `cutTripodHomotopy_compat`.

Dead set: the used-constant graph of the module (`getUsedConstants`; `X.eq_n`, `X.match_n` count as `X`; abstracted
proof constants `X._proof_n` are separate nodes, since Lean shares them between declarations), closure of the eleven,
minus the closure of every other declaration of the module and of every declaration whose name occurs in another
`.lean` file of the repository. Result 43 = 11 + 32; none of the 43 occurs outside the module.

Checks: every moved block is byte-identical in the new file; the section scaffolding (`section Glue` with its three
`variable` lines, `section Theta` with its `variable` line) is repeated there; the `Lib` file loses the 43 blocks, the
then empty `section Theta`, the tripod header, the tripod/theta paragraph of the module docstring, and the theta header
becomes "Arc midpoints" (it keeps `cutArc_half_of_opposite`, `cutReflection_arc_half_of_opposite`). The non-internal
constants of the old module are exactly those of the new `Lib` module plus those of the `Unused` module. The 22 audit
lines of the eleven outputs leave `Lib/AxiomAudit.lean`; the `Unused` file carries `#print axioms` for all 43.
No statement or proof term changed.
