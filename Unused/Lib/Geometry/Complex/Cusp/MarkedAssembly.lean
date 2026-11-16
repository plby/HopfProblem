/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Cusp.MarkedAssembly

/-!
# An unused openness statement for the end of a marked analytic assembly

The end `endOpen R` is an open subset of the open part (`endOpen_isOpen`).  Moved verbatim from
`Lib.Geometry.Complex.Cusp.MarkedAssembly`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold

universe u v w

namespace RealizationFunctor

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Completion

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base}

private theorem endOpen_isOpen (R : Radius P) : IsOpen (endOpen R : Set (Open P)) := (endOpen R).isOpen

#print axioms endOpen_isOpen

end Completion

end AnalyticAssembly

end RealizationFunctor

end
