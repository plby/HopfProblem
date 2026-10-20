/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

This file is a formalization of the claim that the six-sphere admits a complex
manifold structure compatible with its standard topology.

The mathematical content is drawn from "A compact complex threefold fibred by
tori over the projective line, and the six-sphere" (https://alpo.ge/s6.pdf),
originally shared by Levent Alpöge on X:
https://x.com/__alpoge__/status/2091639597193368014

The majority of the Lean code in this formalization is written by Codex.

The statement of the final result is adapted from the Formal Conjectures
formalization of MathOverflow question 1973:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/1973.lean

Parts of the complex-analysis development, including the Riemann mapping
theorem, Hurwitz's theorem, analytic factorization, normal-family arguments,
and unit-disc automorphisms, were adapted from Yury Kudryashov's Mathlib work:
https://github.com/leanprover-community/mathlib4/pull/33505
Source commit: d43061d911b1aeae0788591da437a3b115098962
Upstream files:
  Mathlib/Analysis/Complex/RiemannMapping.lean
  Mathlib/Analysis/Complex/UnitDisc/Shift.lean

Additional preliminary Riemann-mapping lemmas were adapted from
Mathlib/Analysis/Complex/RiemannMapping.lean in Mathlib v4.33.0:
https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/Analysis/Complex/RiemannMapping.lean

Parts of the topology development, including simple connectedness of spheres,
the path-factorization portion of the van Kampen development, and associated
compatibility lemmas, were adapted from Sebastian Kumar's Mathlib work:
https://github.com/leanprover-community/mathlib4/pull/28246
Source commit: 037ad801e1e5a5b7aa1750957c07f7769812effc
Upstream files:
  Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnectedSphere.lean
  Mathlib/AlgebraicTopology/FundamentalGroupoid/VanKampen.lean
  Mathlib/Topology/Path.lean
  Mathlib/Logic/Equiv/PartialEquiv.lean

The reused upstream materials were released under the Apache License,
Version 2.0. They were modified, reorganized, and adapted for this
formalization; some results were also strengthened. Their copyright
and author notices are retained below.

Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Authors: Yury Kudryashov

Copyright (c) 2026 Sebastian Kumar. All rights reserved.
Authors: Sebastian Kumar

Copyright 2025 The Formal Conjectures Authors.
-/

/-
Move-only extraction from HopfProblem Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809.
Original source lines 187883--211735; see PROVENANCE.md.
-/

import Shared.Proof.LibShims
import Lib.AlgebraicTopology.SingularHomology.CirclePaths
import Lib.Geometry.Manifold.Morse.Handle
import Lib.Geometry.Manifold.Flow.Compact
import Lib.Geometry.Manifold.RegularLevel
import Lib.Geometry.Manifold.Morse.HandleAttachment
import Lib.Analysis.ODE.SmoothFlow
import Lib.Geometry.Manifold.WhitneyEmbedding
import Lib.Geometry.Manifold.VectorBundle.ProjectionBundle
import Lib.Geometry.Manifold.Transversality.Basic
import Mathlib
import Lib.Topology.Homotopy.HandleRetraction
import Lib.Algebra.Homology.MayerVietorisShortExact
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.AlgebraicTopology.SingularHomology.ModuleHomology
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Lib.AlgebraicTopology.SingularHomology.LocalDegree
import Lib.AlgebraicTopology.SingularHomology.LinearSphereAction
import Lib.Topology.Homotopy.LoopSubdivision
import Lib.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedSphere
import Lib.Geometry.Manifold.Whitney.BigonModel
import Lib.Geometry.Manifold.Morse.Recognition.MinimalSystem
import Lib.Topology.Homotopy.Suspension
import Lib.AlgebraicTopology.SingularHomology.Sphere
import Lib.AlgebraicTopology.SingularHomology.Suspension
import Lib.AlgebraicTopology.SingularHomology.Sum
import Lib.AlgebraicTopology.SingularHomology.CircleProduct
import Lib.AlgebraicTopology.SingularHomology.SphereHomology
import Lib.AlgebraicTopology.SingularHomology.Coproduct
import Lib.Algebra.Module.IntegerPresentation
import Lib.AlgebraicTopology.SingularHomology.LocalContributions
import Lib.Topology.OnePointCollapse
import Lib.AlgebraicTopology.SingularHomology.Naturality
import Lib.Geometry.Manifold.Morse.SublevelSets
import Lib.Geometry.Manifold.Morse.Index
import Lib.Geometry.Manifold.Morse.RearrangementTheorem
import Lib.Geometry.Manifold.Morse.Birth
import Lib.Geometry.Manifold.Morse.CellStructure
import Lib.Geometry.Manifold.Morse.Reeb
import Lib.AlgebraicTopology.SingularHomology.CrossInsert
import Lib.AlgebraicTopology.Hurewicz.SimplexCube
import Lib.AlgebraicTopology.Hurewicz.HomotopyExtension
import Lib.AlgebraicTopology.Hurewicz.CubeTriangulation
import Lib.AlgebraicTopology.Hurewicz.CubeGluing
import Lib.AlgebraicTopology.Hurewicz.Degree
import Lib.AlgebraicTopology.Hurewicz.HopfDegree
import Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover
import Lib.Topology.Homeomorph.DiskCube
import Lib.LinearAlgebra.SquareZero
import Lib.Topology.MappingTorus.Basic
import Lib.Topology.Covering.Quotient
import Lib.Topology.Homotopy.SublevelRetraction
import Lib.AlgebraicTopology.SingularHomology.PathClass
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.Topology.Homotopy.LocalCollapse
import Lib.Topology.Covering.InvariantSubset
import Lib.AlgebraicTopology.SingularHomology.Pontryagin
import Lib.LinearAlgebra.ExteriorPower.MinorCoordinates
import Lib.Topology.Algebra.FreeActionLocus
import Lib.Geometry.Manifold.Quotient.LocalOrbit
import Lib.Geometry.Manifold.Quotient.Atlas
import Lib.Geometry.Manifold.Instances.RiemannSphere
import Lib.Analysis.Complex.Cousin
import Lib.Analysis.Complex.SquareRoot
import Lib.Analysis.Complex.Mobius
import Lib.Analysis.Complex.SchwarzReflection
import Lib.Analysis.Complex.RiemannMapping.Steps
import Lib.Geometry.Manifold.Complex.Biholomorph
import Lib.GroupTheory.Abelianization.SemidirectProduct
import Lib.Topology.MappingTorus.HomologyCover
import Lib.GroupTheory.SplitExtension
import Lib.Topology.FiberBundle.TwoOpenTransition
import Lib.Topology.Covering.DiagonalQuotient
import Lib.AlgebraicTopology.FundamentalGroup.TwoSimplyConnectedCover
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity
import S6.TwoExceptionalGluing
import Shared.Proof.SphereTopology
import Lib.AlgebraicTopology.SingularHomology.SuspensionCover
import Lib.AlgebraicTopology.Hurewicz.CubeSphere
import Lib.Topology.MappingTorus.Wang
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
import Lib.AlgebraicTopology.SingularHomology.TorusCoordinates
import Shared.Proof.Shortcuts
import Shared.Proof.SingularHomology
import Lib.Topology.Homotopy.CellAttachment
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Shared.Proof.LatticeMatrices
import Shared.Proof.LCP.LocalModels
import Shared.Proof.LCP.EllipticPeriods
import Shared.Proof.LCP.PeriodConstruction
import Lib.Analysis.Complex.RiemannMapping.ConformalExtension
import Lib.Analysis.Complex.RiemannMapping.DiscCompactification
import Lib.Analysis.Complex.RiemannMapping.Existence
import Shared.Proof.Analysis.Complex.RiemannMapping.DiscTriangle
import Shared.Proof.Analysis.Complex.RiemannMapping.CornerRoots
import Shared.Proof.LCP.AnalyticFillings
import Lib.Geometry.Manifold.Gluing.OverBase
import Shared.Proof.LCP.GlobalAssembly

/-!
# The special cusp data of the mapping-torus overlap

The restricted cusp family data `ThreefoldOverlapMappingTorus.Cusp.specialData`, the special
punctured piece and its homeomorphism with the punctured quotient, the special height, the
mapping-torus homotopy equivalence and the boundary inclusion.

Moved verbatim from `Hopf/Proof/LCP/BoundaryTopology.lean` on 2026-10-20: the declarations of that
module in the dependency closure of the complex atlas of the old threefold
(`SpecialPeriods.Threefold.space_isManifold`), which the analytic realization of the native zero
center uses (`W4W1/LegacyZeroIdentification.lean`).  The declarations the old proof alone uses
stay in `Hopf/Proof/LCP/BoundaryTopology.lean`, which imports this module.  Names and namespaces
are unchanged.
-/

set_option maxSynthPendingDepth 3

open Set Function Filter Manifold Topology

open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane

universe u v

noncomputable section

local infixr:80 " ≫ₚ " => Path.trans

local notation:100 f " ∣[" k "] " a:100 => SlashAction.map k a f


def ThreefoldOverlapMappingTorus.Cusp.specialData : SpecialPeriods.CuspFamily.Data :=
  SpecialPeriods.Threefold.CuspPiece.restrictedData SpecialPeriods.specialCuspData
    SpecialPeriods.Threefold.specialBaseCover SpecialPeriods.Threefold.specialCuspRadius_le

abbrev ThreefoldOverlapMappingTorus.Cusp.SpecialPuncturedPiece :=
  {x : SpecialPeriods.Threefold.SpecialCuspPiece |
    SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x ∈
      SpecialPeriods.Threefold.regularPatch}

def ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph :
    SpecialPuncturedPiece ≃ₜ
      CuspUniformization.PuncturedQuotient specialData.correction specialData.radius
    where
  toFun
    x :=
    ⟨x.1,
      (SpecialPeriods.Threefold.CuspPiece.projectionToBase_mem_regular_iff
            SpecialPeriods.specialCuspData SpecialPeriods.Threefold.specialBaseCover x.1).mp
        x.property⟩
  invFun
    x :=
    ⟨x.1,
      (SpecialPeriods.Threefold.CuspPiece.projectionToBase_mem_regular_iff
            SpecialPeriods.specialCuspData SpecialPeriods.Threefold.specialBaseCover x.1).mpr
        x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def ThreefoldOverlapMappingTorus.Cusp.specialHeight : Height specialData.radius :=
  ⟨heightThreshold specialData.radius + 1,
    by
    change heightThreshold specialData.radius < heightThreshold specialData.radius + 1
    exact lt_add_one _⟩

def ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquivAt
    (h : Height specialData.radius) : SpecialPuncturedPiece ≃ₕ Boundary :=
  specialPuncturedHomeomorph.toHomotopyEquiv.trans
    (puncturedMappingTorusHomotopyEquiv specialData h)

def ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquiv :
    SpecialPuncturedPiece ≃ₕ Boundary :=
  specialMappingTorusHomotopyEquivAt specialHeight

def ThreefoldOverlapMappingTorus.Cusp.specialBoundaryInclusion :
    C(Boundary, SpecialPuncturedPiece) :=
  specialMappingTorusHomotopyEquiv.invFun


end
