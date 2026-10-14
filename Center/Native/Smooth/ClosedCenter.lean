/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Smooth.OverlapInverse

/-!
# The smooth structure of the closed center `X_0 = X° ∪ N₀`: placeholder P4 discharged

`X_0 = Glue cuspEnd collar` is glued from the open center `X° = (ℍ × ℝ⁴)/Γ̃`
(`Center/Native/Smooth/OpenCenter.lean`) and the toric cap `N₀ = Y_{<1}/Λ̄`
(`Center/Native/Smooth/ToricCap.lean`), both smooth six-manifolds modelled on `ℂ³`, along the
transitions `collar ∘ cuspEnd⁻¹` and `cuspEnd ∘ collar⁻¹`, both smooth
(`Center/Native/Smooth/Overlap.lean`, `OverlapInverse.lean`); the generic gluing theorem
`Glue.isManifold` (`Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean`) makes `X_0` a smooth manifold.

`toricSmoothZero R hR : (toricCuspData R hR).toCuspCapData.SmoothZero` is the paper's
Construction 2.7 ("closed oriented smooth six-manifold", the smooth part) for every horoball
radius `R ≥ 1/2`; the instance `Center.Native.toricSmoothZero` at `R = 1/2` is what
`Center/Native/Placeholders.lean` consumes.
-/

open Set Function Manifold Topology

open scoped ContDiff

noncomputable section

namespace Center.Native

namespace ToricCap

instance : Nonempty (MappingTorus × Collar) := ⟨cuspBase⟩

instance : Nonempty OpenCenter := ⟨openCenterMk (UpperHalfPlane.I, 0)⟩

instance : Nonempty Cap := ⟨collar cuspBase⟩

variable (R : ℝ) (hR : 1 / 2 ≤ R)

instance : Nonempty (toricCuspData R hR).toCuspCapData.Cap := ⟨collar cuspBase⟩

/-- The charted structure of the closed center `X_0`: the charts of `X°` and of `N₀`. -/
@[instance_reducible]
def gluedChartedSpace : ChartedSpace ModelSpace ((toricCuspData R hR).toCuspCapData.Glued 0) :=
  Glue.chartedSpace (toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding
    ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0)

/-- **The closed center `X_0` is a smooth manifold.** -/
theorem gluedIsManifold :
    letI := gluedChartedSpace R hR
    IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ ((toricCuspData R hR).toCuspCapData.Glued 0) :=
  Glue.isManifold (toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding
    ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0) ∞
    (contMDiffOn_transitionLR R hR) (contMDiffOn_transitionRL R hR)

/-- **Placeholder P4 discharged**: the smooth six-manifold structure of the zero member of the
toric closed center, for every horoball radius `R ≥ 1/2`. -/
def toricSmoothZero : (toricCuspData R hR).toCuspCapData.SmoothZero where
  Model := ModelSpace
  finrank_model := finrank_V
  chartedSpace := gluedChartedSpace R hR
  isManifold := gluedIsManifold R hR

end ToricCap

/-- The smooth structure of the zero member of the native center (P4, discharged), at the
radius `R = 1/2` of `toricCusp`. -/
def toricSmoothZero : (ToricCap.toricCuspDataHalf).toCuspCapData.SmoothZero :=
  ToricCap.toricSmoothZero (1 / 2) le_rfl

end Center.Native

end
