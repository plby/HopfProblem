import Shared.Proof.Algebra.Group.LatticeImageCollapse
import Shared.Proof.AlgebraicTopology.Hurewicz.DegreeSix
import Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Shared.Proof.Analysis.Complex.RiemannMapping.CornerRoots
import Shared.Proof.Analysis.Complex.RiemannMapping.DiscTriangle
import Shared.Proof.Analysis.Complex.RiemannMapping.SectorRoots
import Shared.Proof.Analysis.Complex.RiemannMapping.TriangleNormalization
import Shared.Proof.Data.Int.SignedResidual
import Shared.Proof.LCP.AnalyticFillings
import Shared.Proof.LCP.CuspSpecialData
import Shared.Proof.LCP.EllipticPeriods
import Shared.Proof.LCP.GlobalAssembly
import Shared.Proof.LCP.LocalModels
import Shared.Proof.LCP.PeriodConstruction
import Shared.Proof.LatticeMatrices
import Shared.Proof.LibShims
import Shared.Proof.Shortcuts
import Shared.Proof.SingularHomology
import Shared.Proof.SphereTopology
import Shared.Proof.Recognition.SixSphere

/-!
# `Shared`: material used by both proofs

`Shared/Proof/` holds the non-library declarations that both the old proof (`Hopf/Proof`) and the
center construction (`Center/Proof`, `W4W1` on `center-solution`) use.  They were moved here
verbatim from `Hopf/Proof/`; the six-dimensional Morse-cancellation recognition (`Shared/Proof/Recognition/`,
`Shared/Proof/Geometry/Manifold/Morse/`, `SphereTopology`, `SingularHomology`, `LibShims`) was moved here
verbatim from `Hopf/` on 2026-10-12 because the native center's `W2 → W1` arrow uses it; on 2026-10-14 the
Morse pieces and `MorseCancellation` went on to `Lib/Geometry/Manifold/Morse/Recognition/` (owner's decision),
`SixSphere`, `SphereTopology`, `SingularHomology` and the shim stay.  On 2026-10-20 the part of
`Hopf/Proof` in the dependency closure of the old threefold's complex atlas (the analytic realization
of the native zero center, `W4W1/LegacyZeroIdentification.lean`) moved here verbatim: `LatticeMatrices`,
`Shortcuts`, `Analysis/Complex/RiemannMapping/{CornerRoots,DiscTriangle}` and `LCP/{LocalModels,
EllipticPeriods, PeriodConstruction, AnalyticFillings, GlobalAssembly, CuspSpecialData}`; the old
proof's modules keep what only they use and import these.  A module of `Shared` imports Mathlib and `Lib` only; `Hopf` and
`Center` may import `Shared`, `Lib` never does.  `Shared/Proof/AxiomAudit.lean` probes the tree
and is not imported here.
-/
