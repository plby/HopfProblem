/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Smooth.ClosedCenter
import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible

/-!
# Every member `X_ℓ` of the toric closed family is locally contractible

`Center/Native/Smooth/ClosedCenter.lean` gives the zero member its smooth structure; the
charted structure, however, exists for every framing: `X_ℓ = Glue cuspEnd (collar ∘ s_ℓ⁻¹)` is
glued from the charted spaces `X°` and `N₀` along open embeddings
(`Glue.chartedSpace`), for every `ℓ`.  A space charted on a normed space is locally
contractible, which is what the comparison of constant-sheaf and singular cohomology
(`Lib/Topology/Sheaves/SingularCochainSheaf/Vanishing.lean`) needs on `X_ℓ`.  (Whether the
transitions are smooth for `ℓ ≠ 0` is not needed here and not asserted.)

Everything in this module is proved.
-/

noncomputable section

namespace Center.Native

namespace ToricCap

variable (R : ℝ) (hR : 1 / 2 ≤ R) (ℓ : ℤ)

/-- The charted structure of every member `X_ℓ` of the toric closed family: the charts of `X°`
and of `N₀`. -/
def gluedChartedSpaceAll :
    ChartedSpace ModelSpace ((toricCuspData R hR).toCuspCapData.Glued ℓ) :=
  Glue.chartedSpace (toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding
    ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding ℓ)

/-- Every member of the toric closed family is locally contractible. -/
theorem locallyContractibleSpace_glued :
    LocallyContractibleSpace ((toricCuspData R hR).toCuspCapData.Glued ℓ) := by
  let _ := gluedChartedSpaceAll R hR ℓ
  let _ : StronglyLocallyContractibleSpace ModelSpace :=
    normedSpaceStronglyLocallyContractible ModelSpace
  let _ : StronglyLocallyContractibleSpace ((toricCuspData R hR).toCuspCapData.Glued ℓ) :=
    chartedSpaceStronglyLocallyContractible ModelSpace _
  exact StronglyLocallyContractibleSpace.locallyContractible

end ToricCap

end Center.Native

end
