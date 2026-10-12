/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Center.Native.DeckGroupProper
import Center.Native.BaseFixedPoint

/-!
# The fundamental group of the open center

`ℍ × ℝⁿ` is contractible (`ℍ` is convex in `ℂ`), so under the base statements P1′ and P2′
(freeness and proper discontinuity of the deck action, `Center/Native/DeckGroupStructure.lean`,
`DeckGroupProper.lean`) the quotient map `ℍ × ℝⁿ → X°` is a quotient covering map with a simply
connected total space, and Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv` gives

  `π₁(X°, [p]) ≃* DeckGroupᵐᵒᵖ`   (`LatticeData.fundamentalGroupEquiv`),

the paper's `π₁(J ∪ N₁ ∪ N₂) = Γ̃` (eq. (4.1)–(4.2)).  Also: `X°` is path connected.

This is the open half of placeholder P5; the closed half (`π₁(X_ℓ)` by van Kampen with the cusp
cap, Lemma 2.6, the presentation (4.5) and `coker R_ℓ`) needs the cap (P3).
-/

open UpperHalfPlane Topology

noncomputable section

namespace Center.Native

variable {n : ℕ}

instance : ContractibleSpace (Total n) := inferInstance

instance : SimplyConnectedSpace (Total n) := SimplyConnectedSpace.ofContractible _

instance : PathConnectedSpace (Total n) := inferInstance

namespace LatticeData

variable (D : LatticeData n)

/-- The open center is path connected (image of the path connected `ℍ × ℝⁿ`). -/
instance : PathConnectedSpace D.OpenCenter :=
  (Quotient.mk_surjective).pathConnectedSpace (continuous_quotient_mk')

/-- Under the base statements, the fundamental group of the open center at the image of `p` is
the opposite of the deck group: `π₁(X°) ≅ Γ̃`. -/
def fundamentalGroupEquiv (H₁ : BaseFixedPointConjugate) (H₂ : BaseDiscreteness) (p : Total n) :
    FundamentalGroup D.OpenCenter (D.openCenterMk p) ≃* D.DeckGroupᵐᵒᵖ :=
  (OpenCenterHypotheses.isQuotientCoveringMap
    (OpenCenterHypotheses.ofBaseStatements D H₁ H₂)).fundamentalGroupEquiv ⟨p, rfl⟩

/-- The same from proper discontinuity of `Γ` on `ℍ` alone. -/
def fundamentalGroupEquiv' (H : BaseDiscreteness) (p : Total n) :
    FundamentalGroup D.OpenCenter (D.openCenterMk p) ≃* D.DeckGroupᵐᵒᵖ :=
  D.fundamentalGroupEquiv (baseFixedPointConjugate_of_properlyDiscontinuous H.properlyDiscontinuous)
    H p

end LatticeData

/-- The fundamental group of the paper's open center is the opposite of its deck group, under
proper discontinuity of `Γ` on `ℍ`. -/
def openCenter_fundamentalGroupEquiv (H : BaseDiscreteness) (p : Total 4) :
    FundamentalGroup OpenCenter (openCenterMk p) ≃* DeckGroupᵐᵒᵖ :=
  paperData.fundamentalGroupEquiv' H p

end Center.Native
