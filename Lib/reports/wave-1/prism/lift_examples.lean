/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.ComposeHomotopies
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.SubdivisionTriangleClass

-- each lifted constant instantiated at universe 0 (the old statement)
example := @Hurewicz.DegreeTwo.SimplyConnected.squareTriangles_diagonal.{0}
example := @Hurewicz.DegreeTwo.SimplyConnected.lowerSquareTriangle_outerFace.{0}
example := @Hurewicz.DegreeTwo.SimplyConnected.upperSquareTriangle_outerFace.{0}
example := @Hurewicz.DegreeTwo.SimplyConnected.subdivisionLowerSquareTriangle_based.{0}
example := @Hurewicz.DegreeTwo.SimplyConnected.subdivisionUpperNegativeSquareTriangle_based.{0}
example := @Hurewicz.DegreeTwo.SimplyConnected.subdivisionUpperPositiveSquareTriangle_based.{0}
example := @Hurewicz.homotopyTrans_compContinuousMap.{0, 0, 0}
example := @Hurewicz.homotopyTrans_const.{0, 0}
example := @Hurewicz.homotopyTrans_congr.{0, 0}
example := @Hurewicz.DegreeTwo.SimplyConnected.tetrahedronSimplexBlendMap.{0}
