import Lib.Geometry.Complex.FiniteQuotient
import Center.Native.FinitePointCharts

/-!
# The native finite-point neighbourhoods as holomorphic quotients

The cyclic actions of the two finite cone points on the torus and on the total family over a
precisely invariant disc are free (`finitePoint_torus_free`, `finitePoint_family_free`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace Center.Native.Complex

section N24
open _root_.Center.Native _root_.Center.Native.FinitePoint

/-- The cyclic action of a finite cone point on the torus is free: a residue with a fixed
point is the identity. -/
theorem finitePoint_torus_free (i : Fin 2)
    (g : Multiplicative (ZMod (order i))) (x : Torus 4) :
    g • x = x → g = 1 :=
  fun h => cyclicAction_free i g x h

/-- The cyclic action of a finite cone point on the total family over a precisely invariant
disc is free: a fixed point of a residue is a fixed point on the torus factor. -/
theorem finitePoint_family_free (i : Fin 2) (r : Charts.Radius i)
    (g : Multiplicative (ZMod (order i))) (p : Charts.disc i r × Torus 4) :
    g • p = p → g = 1 :=
  fun h => Charts.source_free i r g p h
end N24

end Center.Native.Complex

end
