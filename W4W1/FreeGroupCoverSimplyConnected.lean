/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Homotopy.QuotientCoveringSpace
import W4W1.CenterRegularH1LocalSystem

/-!
# The twice-punctured-plane free-group cover is universal

This specializes the generic faithful-monodromy criterion to the cover used by the regular
geometric `H¹` local system.
-/

noncomputable section

open Function

namespace SpecialPeriods.Triangle

attribute [local instance] discreteFreeGroup discreteFreeGroup_discrete

/-- The explicit free-group quotient cover of the twice-punctured plane is simply connected. -/
theorem freeGroupCover_totalSpace_simplyConnectedSpace :
    SimplyConnectedSpace freeGroupCover.TotalSpace := by
  let _ : PathConnectedSpace freeGroupCover.TotalSpace :=
    freeGroupCover_totalSpace_pathConnectedSpace
  let e := freeGroupCover.basepointU meridianBasepoint freeGroupCover_basepoint_mem.1
  apply
    freeGroupCover.isQuotientCoveringMap
      |>.simplyConnectedSpace_of_fundamentalGroupToMulOpposite_injective e
  intro γ γ' hγ
  have hγ' :
      freeGroupCover.fundamentalGroupToMulOpposite meridianBasepoint
          freeGroupCover_basepoint_mem.1 γ =
        freeGroupCover.fundamentalGroupToMulOpposite meridianBasepoint
          freeGroupCover_basepoint_mem.1 γ' := by
    simpa only [e, TwoOpenTransition.fundamentalGroupToMulOpposite] using hγ
  apply twicePuncturedFundamentalGroupFreeEquiv.injective
  change meridianFreeWordHom γ = meridianFreeWordHom γ'
  change
    (MulEquiv.inv' (FreeGroup Bool)).symm
        (freeGroupCover.fundamentalGroupToMulOpposite meridianBasepoint
          freeGroupCover_basepoint_mem.1 γ) =
      (MulEquiv.inv' (FreeGroup Bool)).symm
        (freeGroupCover.fundamentalGroupToMulOpposite meridianBasepoint
          freeGroupCover_basepoint_mem.1 γ')
  exact congrArg (MulEquiv.inv' (FreeGroup Bool)).symm hγ'

end SpecialPeriods.Triangle
