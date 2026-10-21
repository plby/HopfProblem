import Lib.Geometry.Complex.Gluing
import Center.Native.Complex.OpenCenter
import Center.Native.Complex.ToricCap
import Center.Native.ClosedCenterData

/-!
# The native closed center as a holomorphic gluing

Given complex structures on the open center `X°` and on the toric cusp cap `N₀`, the literal
zero member `X₀ = X° ∪_{φ₀} N₀` of the closed toric family carries the glued complex structure
(`closedAtlas`); when both pieces are complex manifolds and the identification of the two images
of the cusp end is biholomorphic, `X₀` is a complex manifold (`closed_isManifold`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace Center.Native.Complex

section N21
open _root_.Center.Native
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The complex structure of the literal zero gluing `X° ∪_{φ₀} N₀`: the glued structure of
complex structures on the two pieces. -/
@[instance_reducible]
def closedAtlas (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap) : ChartedSpace E₃ (ToricClosed 0) :=
  letI := cO
  letI := cN
  ComplexManifold.glueAtlas (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0)

/-- The zero gluing is a complex manifold when both pieces are and the overlap identification
is biholomorphic. -/
theorem closed_isManifold (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap)
    (hO : letI := cO; IsManifold 𝓘(ℂ, E₃) 1 OpenCenter)
    (hN : letI := cN; IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap)
    (hhol : letI := cO; letI := cN
      ComplexManifold.overlapHolomorphic (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
        (toricCuspCap.shearedCollar_isOpenEmbedding 0)) :
    letI := closedAtlas cO cN
    IsManifold 𝓘(ℂ, E₃) 1 (ToricClosed 0) := by
  let _ := cO
  let _ := cN
  have _ : IsManifold 𝓘(ℂ, E₃) 1 OpenCenter := hO
  have _ : IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap := hN
  exact (ComplexManifold.holomorphic_gluing toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) hhol).1
end N21

end Center.Native.Complex

end
