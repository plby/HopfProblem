/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodFamily
import Lib.Geometry.Manifold.Gluing.OpenEmbedding

/-!
# Closed extension requires the actual attaching maps

The closed center `X₀ = X° ∪_{φ₀} N₀` is the gluing of the open center and the toric cusp cap
along the cusp end. Complex structures on the two pieces whose transition maps along the actual
attaching maps are holomorphic in both directions (`AttachingInput`) glue to an analytic
realization of the closed center (`closedRealization`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

open ComplexGeometry

namespace Center.Native.Complex

section
open Center.Native
open scoped UpperHalfPlane

/-- Complex structures on the open center and on the toric cusp cap whose transitions along the
actual attaching maps are holomorphic. -/
structure AttachingInput where
  openPart : Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
  cap : Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.toricCuspCap.Cap
  forward : HolOn openPart.charts cap.charts
    (Glue.transitionLR Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding
      (Center.Native.toricCuspCap.shearedCollar 0)) (Set.range Center.Native.toricCuspCap.cuspEnd)
  backward : HolOn cap.charts openPart.charts
    (Glue.transitionRL (Center.Native.toricCuspCap.shearedCollar_isOpenEmbedding 0)
      Center.Native.toricCuspCap.cuspEnd) (Set.range (Center.Native.toricCuspCap.shearedCollar 0))

/-- The glued complex structure on the closed center. -/
def closedRealization (D : AttachingInput) : ClosedTarget :=
  letI := D.openPart.charts
  letI := D.cap.charts
  haveI := D.openPart.manifold
  haveI := D.cap.manifold
  haveI hA : Nonempty (MappingTorus × Collar) :=
    ⟨(Quotient.mk _ (0, 0), ⟨1 / 2, by norm_num, by norm_num⟩)⟩
  haveI : Nonempty OpenCenter := hA.map Center.Native.toricCuspCap.cuspEnd
  haveI : Nonempty Center.Native.toricCuspCap.Cap :=
    hA.map (Center.Native.toricCuspCap.shearedCollar 0)
  { chartedSpace := Glue.chartedSpace (E := EuclideanSpace ℂ (Fin 3))
      Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding
      (Center.Native.toricCuspCap.shearedCollar_isOpenEmbedding 0)
    isManifold := Glue.isManifold Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding
      (Center.Native.toricCuspCap.shearedCollar_isOpenEmbedding 0) 1 D.forward D.backward }

end

end Center.Native.Complex

end
