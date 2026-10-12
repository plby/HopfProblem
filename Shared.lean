import Shared.Proof.Algebra.Group.LatticeImageCollapse
import Shared.Proof.AlgebraicTopology.Hurewicz.DegreeSix
import Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Shared.Proof.Analysis.Complex.RiemannMapping.SectorRoots
import Shared.Proof.Analysis.Complex.RiemannMapping.TriangleNormalization
import Shared.Proof.Data.Int.SignedResidual
import Shared.Proof.LibShims
import Shared.Proof.SingularHomology
import Shared.Proof.SphereTopology
import Shared.Proof.Geometry.Manifold.Morse.MinimalSystem
import Shared.Proof.Geometry.Manifold.Morse.SurgeryHomology
import Shared.Proof.Geometry.Manifold.Morse.BeltCancellation
import Shared.Proof.Geometry.Manifold.Morse.Rearrangement.MiddleLevel
import Shared.Proof.Geometry.Manifold.Morse.Rearrangement.SheetArc
import Shared.Proof.Geometry.Manifold.Morse.CutTransport
import Shared.Proof.Geometry.Manifold.Morse.MiddleBlocks
import Shared.Proof.Geometry.Manifold.Morse.OrderedCancellation.MiddleIndexBlocks
import Shared.Proof.Geometry.Manifold.Morse.SurgeryCollapse.BeltIntersections
import Shared.Proof.Geometry.Manifold.Morse.SurgeryCollapse.MiddleFamilies
import Shared.Proof.Geometry.Manifold.Morse.SurgeryCollapse.MiddlePresentation
import Shared.Proof.Geometry.Manifold.Morse.SurgeryCollapse.OuterIndexMinimal
import Shared.Proof.Recognition.MorseCancellation
import Shared.Proof.Recognition.SixSphere

/-!
# `Shared`: material used by both proofs

`Shared/Proof/` holds the non-library declarations that both the old proof (`Hopf/Proof`) and the
center construction (`Center/Proof`, `W4W1` on `center-solution`) use.  They were moved here
verbatim from `Hopf/Proof/`; the six-dimensional Morse-cancellation recognition (`Shared/Proof/Recognition/`,
`Shared/Proof/Geometry/Manifold/Morse/`, `SphereTopology`, `SingularHomology`, `LibShims`) was moved here
verbatim from `Hopf/` on 2026-10-12 because the native center's `W2 → W1` arrow uses it.  A module of `Shared` imports Mathlib and `Lib` only; `Hopf` and
`Center` may import `Shared`, `Lib` never does.  `Shared/Proof/AxiomAudit.lean` probes the tree
and is not imported here.
-/
