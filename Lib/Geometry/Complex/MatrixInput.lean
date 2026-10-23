/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.PeriodProjection
import Lib.Geometry.Complex.TorsorSection
import Lib.Geometry.Complex.FlatBundle
import Lib.Geometry.Complex.AffineDifferential
import Lib.Geometry.Complex.PeriodPlane.Alternating

/-!
# Matrix input and the choice of planes

This module collects, for its importers, the holomorphic period families together with their
constructions: the period family of local holomorphic matrix input
(`ComplexGeometry.QuotientMatrixInput`, `ComplexGeometry.ofQuotientMatrices`,
`ComplexGeometry.ofQuotientMatrices_kernel`, in `Lib.Geometry.Complex.PeriodFrame`) and the
independence of the complex structure of the choice of local quotient matrices
(`ComplexGeometry.fibreAtlas_id_hol`, `ComplexGeometry.period_choice_independent`, in
`Lib.Geometry.Complex.PeriodFamily`).
-/
