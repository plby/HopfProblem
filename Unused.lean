import Unused.Analysis.SpecialFunctions.JacobiTheta.Modular
import Unused.Geometry.Complex.AffineTorsor
import Unused.Geometry.Complex.BaseChange
import Unused.Geometry.Complex.TorusFamily
import Unused.Geometry.Complex.MatrixInput
import Unused.Geometry.Complex.PeriodPlane
import Unused.Geometry.Complex.GraphNormalization
import Unused.Geometry.Complex.PeriodBasics
import Unused.Geometry.Complex.PeriodFrame
import Unused.Geometry.Complex.PeriodChart
import Unused.Geometry.Complex.PeriodFamily
import Unused.Geometry.Complex.Examples.Shear
import Unused.Geometry.Complex.Surface.RotationChart
import Unused.Geometry.Complex.Surface.Quotient
import Unused.AlgebraicTopology.SingularCochains.LatticeTorus
import Unused.AlgebraicTopology.SingularCochains.RelativeCup
import Unused.AlgebraicTopology.SingularHomology.OrientedPolygon
import Unused.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder
import Unused.RepresentationTheory.CyclicIntegralAlgebra
import Unused.Algebra.MarkedLatticeExtensions.Basic
import Unused.Algebra.MarkedLatticeExtensions.Quotients
import Unused.GroupTheory.AffineLatticeExtension.Basic
import Unused.GroupTheory.AffineLatticeExtension.Classification
import Unused.LinearAlgebra.SquareZero.Quotient
import Unused.LinearAlgebra.ExteriorPower.VolumeDuality
import Unused.Center.Native.CuspFibre.CollapseEdges
import Unused.Center.Native.CuspFibre.CollapseFormula
import Unused.Center.Native.CuspFibre.CollapsePeriods
import Unused.Center.Native.CuspFibre.CollapseSeparation
import Unused.Center.Native.CuspFibre.IntegralSpecialization
import Unused.Center.Native.CuspFibre.PolygonClass
import Unused.Center.Native.Algebra.AffineDeckComparison
import Unused.Center.Native.Complex.CoefficientLine
import Unused.Topology.Dimension.CubeBoundaryThreeCells
import Unused.Geometry.Complex.FibreQuotient
import Unused.Geometry.Complex.Surface.BranchedCover
import Unused.Geometry.Complex.Surface.RealValued
import Unused.Geometry.Complex.Surface.DifferentialRatio
import Unused.Geometry.Complex.Surface.PeripheralPresentation
import Unused.Analysis.Complex.RiemannMapping.TriangleQuotient
import Unused.Analysis.SpecialFunctions.Gaussian.TwistedPoisson
import Unused.Topology.Collar.Extension
import Unused.Topology.MappingTorus.LatticeModelManifold
import Unused.Topology.MappingTorus.TranslationDefect
import Unused.Topology.MappingTorus.TranslationCollar
import Unused.Topology.Gluing.OpenEmbedding
import Unused.Geometry.Manifold.Gluing.OpenEmbedding
import Unused.Topology.Equivariant.AffineSections
import Unused.RepresentationTheory.CyclicFreeProductPositive
import Unused.GroupTheory.AffineLatticeExtension.PositiveOrder
import Unused.GroupTheory.AffineLatticeExtension.PositiveRealization
import Unused.GroupTheory.AffineLatticeExtension.PositiveFreeness
import Unused.Topology.MappingTorus.Compact
import Unused.Topology.MappingTorus.RadialTranslation
import Unused.Topology.MappingTorus.RadialCap
import Unused.Geometry.Complex.Cusp.RadialField
import Unused.Geometry.Manifold.VectorBundle.PositiveMetric
import Unused.Topology.MetricSpace.TruncatedMetric
import Unused.Geometry.Manifold.Flow.RadialTransport
import Unused.Geometry.Complex.Surface.CuspAnalyticRealization
import Unused.Geometry.Complex.Cusp.FrameResidual
import Unused.Center.Native.Complex.SphereApplication
import Unused.Topology.MappingTorus.PositiveGenerator
import Unused.Topology.MappingTorus.CovariantTranslation
import Unused.Center.Native.Complex.SignedAnnulus
import Unused.Center.Native.Complex.InitialDiscrepancy
import Unused.RepresentationTheory.ParabolicCocycles
import Unused.Center.Native.ForwardMiddle
import Unused.Center.Native.CuspFibre.NearbyChart
import Unused.Center.Native.CuspFibre.NearbySections
import Unused.Center.Native.CuspFibre.NearbyUnit
import Unused.Further
import Unused.Center.Native.HomologyApplication
import Unused.Topology.Sheaves.Cohomology.ParabolicGluing
import Unused.Lib.Topology.Sheaves.Cohomology.SurfaceTop
import Unused.Topology.Sheaves.Cohomology.ThreePunctureCutCover

/-!
# `Unused`: proved declarations that nothing uses

This tree holds proved declarations that no other declaration of the project uses.  They are
neither deleted nor kept in `Lib`: they are moved here verbatim (statement, proof, docstring and
attributes unchanged; only a visibility modifier may change where the move forces it), so that an
environment diff of the move shows module moves only.  The tree is neither for Mathlib nor for
anything else; it just exists.

Rules: a module of `Unused` may import `Lib` (also with `import all` of a `Lib` module, to reach
the private helpers of the declarations it received) and, for declarations moved out of `Center`,
the `Center` module they came from (a whole file moved here keeps its imports); nothing imports
`Unused` — not `Lib`, not `Hopf`, not a root file.  It is not a default target; the check chain
builds it explicitly with `lake build Unused`.

## Modules

* `Unused.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder`: the dead lemmas of
  `Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder`, and its declarations deleted
  after the CF2 packet, restored (receipt
  `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").
* `Unused.AlgebraicTopology.SingularCochains.LatticeTorus`: the primitive kernel tori of
  `Lib.AlgebraicTopology.SingularCochains.LatticeTorus`, retired from the cone-point packet
  (receipt `Center/reports/native/SIMPLIFY-S1-STAGE6.md`, "B1 move (2026-10-23)").
* `Unused.AlgebraicTopology.SingularCochains.RelativeCup`: a deleted duplicate instance of
  `Lib.AlgebraicTopology.SingularCochains.RelativeCup`, restored (receipt
  `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").
* `Unused.AlgebraicTopology.SingularHomology.OrientedPolygon`: a deleted duplicate instance of
  `Lib.AlgebraicTopology.SingularHomology.OrientedPolygon`, restored (same receipt).
* `Unused.RepresentationTheory.CyclicIntegralAlgebra`: the norm-multiple inclusion, the two
  components of the free-extension splitting and the image-quotient isomorphism of
  `Lib.RepresentationTheory.CyclicIntegralAlgebra`, retired from the cone-point packet (receipt
  `Center/reports/native/SIMPLIFY-S1-STAGE6.md`, "B1 move (2026-10-23)").
* `Unused.Center.Native.CuspFibre.CollapseEdges`, `Unused.Center.Native.CuspFibre.CollapsePeriods`,
  `Unused.Center.Native.CuspFibre.CollapseSeparation`: deleted helpers of the CF2 collapse files,
  restored (same receipt).
* `Unused.Center.Native.CuspFibre.CollapseFormula`: the polygon class `inwardPolygonClass` and the
  two reductions of the collapse formula with their private helpers, retired from the S3 packet
  once the collapse formula became a theorem (receipt `Center/reports/native/CF2-STAGE6.md`,
  "Cleanup moves (2026-10-23)").
* `Unused.Center.Native.CuspFibre.IntegralSpecialization`: the three declarations of the S3 packet
  that took the collapse formula as a hypothesis `hCF2` and are superseded by the unconditional
  CF2 declarations of the same names, and that hypothesis `NativeCollapseFormula` (receipt
  `Center/reports/native/CF2-STAGE6.md`).
* `Unused.Center.Native.CuspFibre.PolygonClass`: a dead helper of the CF2 polygon class
  (same receipt).
* `Unused.Algebra.MarkedLatticeExtensions.Basic`: the finite freeness of the total group `K × ℤ`
  of a reconstructed marked extension, given by the two product instances (receipt
  `Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`).
* `Unused.Algebra.MarkedLatticeExtensions.Quotients`,
  `Unused.Center.Native.Algebra.AffineDeckComparison`: four defining-equation lemmas of the
  lattice tori and of the native deck realization that nothing uses (receipt
  `Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`).
* `Unused.GroupTheory.AffineLatticeExtension.Basic`: the values of the real extensions on pure
  tensors, which are Mathlib's `map_tmul`/`congr_tmul` (receipt
  `Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`, "Amendment packet 2026-10-26").
* `Unused.GroupTheory.AffineLatticeExtension.Classification`: the transport `cyclicCongr` of the
  free products for equal orders with its four lemmas (Mathlib's `MulEquiv.cast`), and the integer
  cancellation helper of the torsion theorem (same receipt).
* `Unused.LinearAlgebra.SquareZero.Quotient`: the saturation predicate `Saturated` of integral
  submodules, which is Mathlib's `AddSubmonoid.NSMulSaturated` (same receipt).
* `Unused.LinearAlgebra.ExteriorPower.VolumeDuality`: the vanishing diagonal of the matrix of an
  alternating form, no longer used by the scaled inverse (same receipt).
* `Unused.Topology.Dimension.CubeBoundaryThreeCells`: the dead lemmas of the pieces of
  `Lib.Topology.Dimension.CubeBoundaryThreeCells` (receipt `Lib/reports/unused/cube3.md`).
* `Unused.Topology.Collar.Extension`: the inverse of an extension by the identity, from
  `Lib.Topology.Collar.Extension` (same receipt as the next item).
* `Unused.Topology.MappingTorus.LatticeModelManifold`,
  `Unused.Topology.MappingTorus.TranslationDefect`,
  `Unused.Topology.MappingTorus.TranslationCollar`: six dead unfolding lemmas of the corresponding
  `Lib.Topology.MappingTorus` files, moved out of the mapping-torus translation packet (receipt
  `Lib/reports/algebra-K3/ALGEBRA-K3-STAGE6.md`, "Review fixes 2026-10-26").
* `Unused.Topology.Gluing.OpenEmbedding`, `Unused.Geometry.Manifold.Gluing.OpenEmbedding`: the
  gluing along an open subcap, its identification with the full gluing and the comparison of two
  gluings obtained through it, continuous and smooth (with verbatim copies of two private lemmas
  of the smooth source file), superseded by `Glue.compareAlong` (receipt
  `Lib/reports/algebra-K3/ALGEBRA-K3-STAGE6.md`, "Amendment packet 2026-10-27").
* `Unused.Topology.Equivariant.AffineSections`: the affine interpolation of two equivariant
  sections and of two smooth maps, from `Lib.Topology.Equivariant.AffineSections` (same receipt).
* `Unused.Geometry.Complex.*`: the retired declarations of the holomorphic torus families, one
  module per source file of `Lib.Geometry.Complex`, together with the verbatim source text of
  replaced proofs and representations (receipt `Lib/reports/complex-C2/COMPLEX-C2-STAGE6.md`).
* `Unused.Geometry.Complex.FibreQuotient`, `Unused.Geometry.Complex.Surface.BranchedCover`,
  `Unused.Analysis.Complex.RiemannMapping.TriangleQuotient`: the dead helpers of the native
  period-plane packet, one module per source file (receipt
  `Lib/reports/complex-C3/COMPLEX-C3-STAGE6.md`, "Review fixes 2026-10-26").
* `Unused.RepresentationTheory.CyclicFreeProductPositive`,
  `Unused.GroupTheory.AffineLatticeExtension.{PositiveOrder,PositiveRealization,PositiveFreeness}`,
  `Unused.Topology.MappingTorus.Compact`: the positive-order copy of the affine lattice extension
  of a cyclic free product and the compactness of mapping tori, whole files moved from `Lib`
  (receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`, "Amendment 2026-10-27").
* `Unused.Topology.MappingTorus.{RadialTranslation,RadialCap}`: the constant correction of a
  radial lift and the second name `RadialCap.Radius` of the interval of radii (same receipt).
* `Unused.Analysis.SpecialFunctions.Gaussian.TwistedPoisson`: twisted Poisson summation and the
  Fourier transform of a complex Gaussian, whole file moved from `Lib`; the theta inversion law
  uses Mathlib's functional equation of `jacobiTheta₂` instead (receipt
  `Lib/reports/algebra-K8/ALGEBRA-K8-STAGE6.md`, "Amendment packet 2026-10-29").
* `Unused.Geometry.Complex.Surface.DifferentialRatio`: the chain rule for ratios of differentials,
  the final section of `Lib.Geometry.Complex.Surface.DifferentialRatio` moved verbatim; the native
  differential ratio is identified by uniqueness instead (same receipt).
* `Unused.Geometry.Complex.Surface.PeripheralPresentation`: the normal closure of the finite
  peripheral powers and the free-product presentation of the group of a plane with two cone
  points, a section of `Lib.Geometry.Complex.Surface.Covering` moved verbatim with its private
  helpers (and verbatim copies of four private lemmas of that file); the native group is
  the free product by definition (receipt `Lib/reports/algebra-K6/ALGEBRA-K6-STAGE6.md`,
  "Amendment packet 2026-10-29 (N46 retired)").
* `Unused.Geometry.Complex.Cusp.RadialField`, `Unused.Geometry.Manifold.VectorBundle.PositiveMetric`,
  `Unused.Topology.MetricSpace.TruncatedMetric`, `Unused.Geometry.Manifold.Flow.RadialTransport`:
  the checked radial fields near a reduced normal-crossing fibre, a smooth positive tangent
  metric, a bounded metric dominated by an extended metric and the uniform-step transport along
  integral curves, proved towards the retired radial lift `normal_crossing_radial_lift` (receipt
  `Lib/reports/complex-C5/COMPLEX-C5-STAGE6.md`, "Resumed 2026-10-29 (fifth seat: the
  common-height tail)").
* `Unused.Geometry.Complex.Surface.CuspAnalyticRealization`: the analytic realization of the native
  closed center pulled back from the completion of a common-height comparison, the whole file
  `Center.Native.Complex.CuspAnalyticRealization` moved verbatim; the endpoint uses the two-cover
  realization `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization` instead (receipt
  `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Simplification packet 2 — 2026-11-01 (C, F)").
* `Unused.Geometry.Complex.Cusp.FrameResidual`: the negative gauge polynomial of a square-zero
  operator and the covariant residual of two real frames, the whole file
  `Lib.Geometry.Complex.Cusp.FrameResidual` moved verbatim; nothing uses them (same receipt).
* `Unused.Center.Native.Complex.SphereApplication`: the complex atlas on the six-sphere from the
  realization of local analytic data, of the constructed realization and of the native
  realization, the whole file `Center.Native.Complex.SphereApplication` moved verbatim with its
  import of `W4W1.NativeCircuit`; the endpoint
  `Center.Native.mathoverflow_1973_of_native_realization` in `W4W1.NativeCircuit` is the same
  application of `Center.Native.mathoverflow_1973_of_native` to the native realization (receipt
  `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Retirement packet — 2026-11-02 (N22, N15
  layer, N28 visibility)").
* `Unused.Center.Native.Complex.InitialDiscrepancy`: the end point and the collar point of
  physical radius `r < a`, the initial discrepancy `Ξ_r` with its specification and its isotopy to
  the identity at one radius inside the annulus, and the wrappers `toCollar`,
  `toCollar_isOpenEmbedding`, `cuspEnd_boundaryMk` of the completed comparison, the final section of
  `Center.Native.Complex.SignedAnnulus` moved verbatim (with a verbatim copy of the private lemma
  `base_nativeConventionBridge` of that file); the restricted comparison uses the discrepancy
  `Center.Native.Complex.CuspFilling.psi` of the completed comparison, the end `endR` and the
  collar point `capPoint` directly, which are these objects by definition (same receipt). Its
  supplier is the archived `Unused.Center.Native.Complex.SignedAnnulus` below (receipt
  `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Dead-annulus archive packet — 2026-11-02").
* `Unused.Topology.MappingTorus.PositiveGenerator`: the homeomorphism of a quotient of `T × ℝ`
  by the positive generator `(x, s) ↦ (g x, s + 1)` with the mapping torus of `g⁻¹`
  (`MappingTorus.homeomorphOfPositiveGenerator` and its specification), the final section of
  `Lib.Topology.MappingTorus.Basic` moved verbatim with its private helpers (same receipt).
* `Unused.Topology.MappingTorus.CovariantTranslation`: the affine homeomorphism `x ↦ L x + π c` of
  a torus and the covariant translations of its mapping torus with their specification, the whole
  file `Lib.Topology.MappingTorus.CovariantTranslation` moved verbatim (same receipt).
* `Unused.Center.Native.Complex.SignedAnnulus`: the native affine cusp homeomorphism, the
  homeomorphism of the native mapping torus with the mapping torus of its inverse, the signed
  residual with its covariance, and the direct annular isotopy from the identity to the native
  boundary comparison, the whole file `Center.Native.Complex.SignedAnnulus` moved verbatim (its
  import of `CovariantTranslation` redirected to the archive and the archived `PositiveGenerator`
  imported); the restricted comparison obtains its isotopy from the discrepancy family
  `Center.Native.Complex.CuspFilling.psi` of the completed comparison instead (same receipt).
* `Unused.RepresentationTheory.ParabolicCocycles`: the product relation `S₀ S₁ S₂ = 1` of the
  peripheral monodromies (`AddEquiv.Parabolic.peripheral_product`), moved verbatim from
  `Lib.RepresentationTheory.ParabolicCocycles`; the normalization proofs use the relation
  `a₀ a₁ a₂ = 1` of the loops directly (receipt `Center/reports/native/POLISH-2026-11-09.md`).
* `Unused.Center.Native.ForwardMiddle`: the germ of a nearby global section as the integer germ of
  its coordinate (`germ_eq_nearbyIntegerGerm`), a private lemma of `Center.Native.ForwardMiddle`
  moved verbatim (same receipt).
* `Unused.Center.Native.CuspFibre.{NearbyChart,NearbySections,NearbyUnit}`: five definitional
  value lemmas of the native cusp chart (`cuspPreimageHomeo_val`, `cuspChart_total_val`,
  `cuspChart_base`), of the native sector values (`nativeSectorValue_restrict`) and of the model
  tube homeomorphism (`modelTubeHomeo_val`), moved verbatim from the three files of the same names
  (same receipt).
* `Unused.Center.Native.HomologyApplication`: 31 private declarations of
  `Center.Native.HomologyApplication` left without a consumer by the reduced two-open data, the
  lower slit piece first and the direct deck gauge — the dead plane-model and chart-disc lemmas
  (membership and monotonicity of the small discs, monotonicity and disjointness of the sector
  overlaps), the upper-first gauge `1, a₁⁻¹, (a₁ a₂)⁻¹`, and the
  reflected marking with the integral involution `J` and `∧² J`; moved verbatim, the private
  helpers they read opened with `open private` (receipt
  `Center/reports/native/HOMOLOGY-RECEIPTS-STAGE6.md`, "Parabolic rework").
* `Unused.Topology.Sheaves.Cohomology.ParabolicGluing`: the injectivity on sections of the first
  map of a short exact sequence of sheaves (`sections_injective`), a private lemma of
  `Lib.Topology.Sheaves.Cohomology.ParabolicGluing` that nothing uses, moved verbatim (same
  receipt).
-/

#check @ComplexGeometry.real_valued_holomorphic_constant
#print axioms ComplexGeometry.real_valued_holomorphic_constant

#check @JacobiTheta.fourier
#print axioms JacobiTheta.fourier
#check @JacobiTheta.gaussian
#print axioms JacobiTheta.gaussian
#check @JacobiTheta.twisted_poisson
#print axioms JacobiTheta.twisted_poisson
#check @JacobiTheta.gaussian_fourier
#print axioms JacobiTheta.gaussian_fourier
#check @JacobiTheta.gaussian_schwartz
#print axioms JacobiTheta.gaussian_schwartz
#check @JacobiTheta.gaussian_derivatives_summable
#print axioms JacobiTheta.gaussian_derivatives_summable
#check @JacobiTheta.sqrt_branch
#print axioms JacobiTheta.sqrt_branch

#check @ComplexGeometry.differentialRatio_chain
#print axioms ComplexGeometry.differentialRatio_chain

#check @RiemannSurface.peripheral_normal_closure
#print axioms RiemannSurface.peripheral_normal_closure
#check @ComplexGeometry.CuspFilling.radialChange
#print axioms ComplexGeometry.CuspFilling.radialChange

#check @Center.Native.Complex.CuspFilling.native_analytic_realization
#print axioms Center.Native.Complex.CuspFilling.native_analytic_realization
#check @Center.Native.Complex.CuspFilling.native_transported_projection_holomorphic
#print axioms Center.Native.Complex.CuspFilling.native_transported_projection_holomorphic
#check @ComplexManifold.squareZero_negativePolynomial
#print axioms ComplexManifold.squareZero_negativePolynomial
#check @ComplexManifold.covariantFrameResidual
#print axioms ComplexManifold.covariantFrameResidual
#check @Center.Native.Complex.FixedCarrier.nativeSphereOfData
#print axioms Center.Native.Complex.FixedCarrier.nativeSphereOfData
#check @Center.Native.Complex.FixedCarrier.nativeSphereOfConstructed
#print axioms Center.Native.Complex.FixedCarrier.nativeSphereOfConstructed
#check @Center.Native.Complex.FixedCarrier.nativeSphere
#print axioms Center.Native.Complex.FixedCarrier.nativeSphere
#check @Center.Native.Complex.FixedCarrier.initialEnd
#print axioms Center.Native.Complex.FixedCarrier.initialEnd
#check @Center.Native.Complex.FixedCarrier.initialCollar
#print axioms Center.Native.Complex.FixedCarrier.initialCollar
#check @Center.Native.Complex.FixedCarrier.toCollar
#print axioms Center.Native.Complex.FixedCarrier.toCollar
#check @Center.Native.Complex.FixedCarrier.toCollar_isOpenEmbedding
#print axioms Center.Native.Complex.FixedCarrier.toCollar_isOpenEmbedding
#check @Center.Native.Complex.FixedCarrier.initialDiscrepancy
#print axioms Center.Native.Complex.FixedCarrier.initialDiscrepancy
#check @Center.Native.Complex.FixedCarrier.initialDiscrepancy_spec
#print axioms Center.Native.Complex.FixedCarrier.initialDiscrepancy_spec
#check @Center.Native.Complex.FixedCarrier.initialDiscrepancy_boundary
#print axioms Center.Native.Complex.FixedCarrier.initialDiscrepancy_boundary
#check @Center.Native.Complex.FixedCarrier.cuspEnd_boundaryMk
#print axioms Center.Native.Complex.FixedCarrier.cuspEnd_boundaryMk

/-! ## Mapping tori presented by a positive generator (C6-N12) -/
#check @MappingTorus.homeomorphOfPositiveGenerator
#print axioms MappingTorus.homeomorphOfPositiveGenerator
#check @MappingTorus.homeomorphOfPositiveGenerator_spec
#print axioms MappingTorus.homeomorphOfPositiveGenerator_spec
/-! ## Covariant translations of an affine mapping torus (C6-N13) -/
#check @MappingTorus.covariantAffineHomeomorph
#print axioms MappingTorus.covariantAffineHomeomorph
#check @MappingTorus.covariantTranslation
#print axioms MappingTorus.covariantTranslation
#check @MappingTorus.covariantTranslation_spec
#print axioms MappingTorus.covariantTranslation_spec
/-! ## `Center.Native.Complex.SignedAnnulus` (C6-N15) -/
#check @Center.Native.Complex.FixedCarrier.nativeAffineHomeomorph
#print axioms Center.Native.Complex.FixedCarrier.nativeAffineHomeomorph
#check @Center.Native.Complex.FixedCarrier.nativeConventionBridge
#print axioms Center.Native.Complex.FixedCarrier.nativeConventionBridge
#check @Center.Native.Complex.FixedCarrier.nativeConventionBridge_mk
#print axioms Center.Native.Complex.FixedCarrier.nativeConventionBridge_mk
#check @Center.Native.Complex.FixedCarrier.signedResidual
#print axioms Center.Native.Complex.FixedCarrier.signedResidual
#check @Center.Native.Complex.FixedCarrier.signedResidual_covariance
#print axioms Center.Native.Complex.FixedCarrier.signedResidual_covariance
#check @Center.Native.Complex.FixedCarrier.directAnnularIsotopy
#print axioms Center.Native.Complex.FixedCarrier.directAnnularIsotopy
#check @Center.Native.Complex.FixedCarrier.directAnnularIsotopy_spec
#print axioms Center.Native.Complex.FixedCarrier.directAnnularIsotopy_spec
