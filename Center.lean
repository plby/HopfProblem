import Center.Proof.Algebra.Group.ResidualRelations
import Center.Proof.AlgebraicTopology.FundamentalGroup.VanKampen.FiniteStarCharacter
import Center.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Center.Proof.Analysis.Complex.RiemannMapping.SectorRoots
import Center.Proof.Topology.Sheaves.Cohomology.SphereTwo
import Center.Proof.Compat.Contragredient
import Center.Proof.Compat.LerayDegreeZero
import Center.Native.Lattice
import Center.Native.TriangleGroup
import Center.Native.LatticeData
import Center.Native.Torus
import Center.Native.EulerClass
import Center.Native.LatticeTable
import Center.Native.Carrier
import Center.Native.HomeomorphAction
import Center.Native.HyperbolicBase
import Center.Native.OpenCenter
import Center.Native.DeckGroupStructure
import Center.Native.BaseProjection
import Center.Native.BaseFaithful
import Center.Native.DeckGroupProper
import Center.Native.BaseFixedPoint
import Center.Native.CuspLift
import Center.Native.CuspCoordinate
import Center.Native.CuspEnd
import Center.Native.CuspEndFundamentalGroup
import Center.Native.DeckGroupCharacter
import Center.Native.ClosedCenterFundamentalGroup
import Center.Native.CapFundamentalGroup
import Center.Native.CuspEndProper
import Center.Native.BaseDiscrete
import Center.Native.CuspStabilizer
import Center.Native.Covering
import Center.Native.CompactCore
import Center.Native.TileBoundary
import Center.Native.BasePlane
import Center.Native.BaseCuspEnd
import Center.Native.LerayPage
import Center.Native.OpenCenterFundamentalGroup
import Center.Native.ClosedCenterGluing
import Center.Native.BaseSphere
import Center.Native.BaseCohomology
import Center.Native.LowerPage
import Center.Native.ZeroCohomology
import Center.Native.ToricClosed
import Center.Native.Placeholders
import Center.Native.CuspShear
import Center.Native.ClosedCenter
import Center.Native.LatticeTableHigher
import Center.Native.CyclicCohomology
import Center.Native.RankOne
import Center.Native.ToricCap.Fan
import Center.Native.ToricCap.Charts
import Center.Native.ToricCap.Threefold
import Center.Native.ToricCap.Action
import Center.Native.ToricCap.CollarParam
import Center.Native.ToricCap.Collar
import Center.Native.ToricCap.InnerCap
import Center.Native.ToricCap.Projection
import Center.Native.ToricCap.Freeness
import Center.Native.ToricCap.SimplyConnected
import Center.Native.ToricCap.FundamentalGroup
import Center.Native.ToricCap.CuspData
import Center.Native.ToricCap.CentralFibre
import Center.Native.Smooth.OpenCenter
import Center.Native.Smooth.ToricCap
import Center.Native.Smooth.Overlap
import Center.Native.Smooth.OverlapInverse
import Center.Native.Smooth.ClosedCenter
import Center.Native.RegularLocus
import Center.Native.RegularFibre
import Center.Native.RegularStalk
import Center.Native.RegularConnected
import Center.Native.TorusCohomologyAction
import Center.Native.RegularStalkMap
import Center.Native.RegularLocalConstancy
import Center.Native.RegularLocalSystem
import Center.Native.TorusInvariants
import Center.Native.TorusCohomologyRing
import Center.Native.NoTransfer.PageAbutment
import Center.Native.NoTransfer.FirstHomologyTorsion
import Center.Native.NoTransfer.LocallyContractible
import Center.Native.NoTransfer
import Center.Native.CuspFibre.Invariants
import Center.Native.CuspFibre.BranchRows
import Center.Native.CuspFibre.Divisor
import Center.Native.CuspFibre.Stalk
import Center.Native.CuspFibre.Specialization
import Center.Native.CuspFibre.Geometry
import Center.Native.CuspFibre.Retraction
import Center.Native.ClosedCenterData
import Center.Native.RawLowerPage
import Center.Native.CharacterSection
import Center.Native.CuspFibre.Collapse
import Center.Native.AnalyticRealization
import Center.Native.LatticeAgreement
import Center.Native.BaseAgreement
import Center.Native.FinitePointQuotients
import Center.Native.FinitePointLattices
import Center.Native.FinitePointMappingTori
import Center.Native.FinitePointManifolds
import Center.Native.FinitePointCharts
import Center.Native.FinitePointPolyhedron
import Center.Native.FinitePointWang
import Center.Native.Complex.OpenCenter
import Center.Native.Complex.ToricCap
import Center.Native.Complex.ClosedCenter
import Center.Native.Complex.FinitePointCharts
import Center.Native.Complex.PeriodInput
import Center.Native.Complex.PeriodFamily
import Center.Native.Complex.AttachingInput
import Center.Native.CuspFibre.CollapseCoordinates
import Center.Native.CuspFibre.CollapseSeparation
import Center.Native.CuspFibre.CollapseEdges
import Center.Native.CuspFibre.CollapsePeriods
import Center.Native.CuspFibre.MixedCollapse

/-!
# `Center`: material specific to the center construction

`Center/Proof/` holds declarations that only the center construction (the `W4W1` development of
branch `center-solution`) needs and that are not library mathematics.  `Center/Native/` holds the
native center: the lattice data, the orbifold group and its representations, the fibre torus and
cap maps, the charges, and the carrier interface of the world circuit.  They were moved here
verbatim from `Hopf/Proof/`, whose old proof is frozen.  A module of `Center` imports Mathlib,
`Lib` and `Shared` only; `Center` never imports `Hopf`, `Hopf` never imports `Center`, and `Lib`
imports neither.  `Center/Proof/AxiomAudit.lean` probes the tree and is not imported here.
-/
