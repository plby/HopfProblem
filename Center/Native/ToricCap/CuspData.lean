/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricCap.InnerCap
import Center.Native.ToricCap.Projection
import Center.Native.ToricCap.FundamentalGroup

/-!
# The toric cusp cap as `CuspData`: placeholder P3b discharged

`toricCuspData R hR : CuspData` for every horoball radius `R ≥ 1/2`: the cap is
`N₀ = Y_{<1}/Λ̄` of `Center/Native/ToricCap/Action.lean` (Hausdorff, second countable), the
collar is the log-polar parametrisation of its torus part composed with the affine isotopy
`MT(g₀) ≅ MT(M₀)` (`Center/Native/ToricCap/Collar.lean`, an open embedding with closed outer half
and compact inner cap, `Center/Native/ToricCap/InnerCap.lean`), the projection to the
compactified base is the angle and depth of the height (`Center/Native/ToricCap/Projection.lean`),
and the Lemma 2.6 fields are the naturality of the monodromy identifications for the lift of the
collar to the universal covers (`Center/Native/ToricCap/FundamentalGroup.lean`), with
`π₁(Y_{<1}) = 0` from `Center/Native/ToricCap/SimplyConnected.lean`.

Everything is proved; the instance has no hypotheses beyond `1/2 ≤ R`.
-/

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-- **The toric cusp cap** of the paper's Construction 2.5 as cusp data (placeholder P3b). -/
def toricCuspData (R : ℝ) (hR : 1 / 2 ≤ R) : CuspData where
  R := R
  half_le_R := hR
  Cap := Cap
  collar := collar
  collar_isOpenEmbedding := collar_isOpenEmbedding
  isClosed_outer := isClosed_collar_outer
  isCompact_innerCap := isCompact_compl_collar_outer
  capProjection := capProjection R (lt_of_lt_of_le one_half_pos hR)
  continuous_capProjection := continuous_capProjection hR
  capProjection_collar := capProjection_collar (lt_of_lt_of_le one_half_pos hR)
  collar_surjective := collar_surjective R (lt_of_lt_of_le one_half_pos hR)
  collar_ker := collar_ker R (lt_of_lt_of_le one_half_pos hR)

/-- The cusp data at the radius `1/2`. -/
def toricCuspDataHalf : CuspData := toricCuspData (1 / 2) le_rfl

theorem toricCuspData_Cap (R : ℝ) (hR : 1 / 2 ≤ R) : (toricCuspData R hR).Cap = Cap := rfl

theorem toricCuspData_collar (R : ℝ) (hR : 1 / 2 ≤ R) : (toricCuspData R hR).collar = collar := rfl

theorem toricCuspData_R (R : ℝ) (hR : 1 / 2 ≤ R) : (toricCuspData R hR).R = R := rfl

/-- `π₁(N₀) ≅ ℤ²` for the toric cap, as the cap fields produce it. -/
def toricCapFundamentalGroupEquiv (R : ℝ) (hR : 1 / 2 ≤ R) :
    FundamentalGroup Cap (collar cuspBase) ≃* Multiplicative (ℤ × ℤ) :=
  (toricCuspData R hR).capFundamentalGroupEquiv

end Center.Native.ToricCap
