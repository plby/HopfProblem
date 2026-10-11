/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import W4W1.CenterCuspRadiusPreimage

/-!
# Local contractibility of the actual center cusp fibre

This CHARGED topology owner proves classical local contractibility of both the native central cusp
fibre and the literal zero-center fibre.  The key input is the strict retraction contained in the
native strong-deformation-retraction construction; the proof does not infer local contractibility
from a mere homotopy equivalence.  A sufficiently small smooth cusp quotient supplies a strongly
locally contractible neighborhood, and the generic retract theorem transfers the property first
to the native fibre and then through the literal fibre homeomorphism.

This file makes no constant-sheaf comparison, stalk, nearby-cycle, global-section, Leray-page,
spectral-sequence, abutment, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

noncomputable section

open Set Topology
open scoped ContDiff ContinuousMap

namespace W4W1.CenterCuspLocalContractible

open W4W1.CenterCuspRadiusPreimage

theorem cuspPieceZeroFibre_locallyContractibleSpace :
    LocallyContractibleSpace cuspPieceZeroFibre := by
  let D := ThreefoldOverlapMappingTorus.Cusp.specialData
  let C := D.correction
  let radius := D.radius
  have hradius : 0 < radius := D.radius_pos
  have hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 radius) :=
    D.holomorphic
  obtain ⟨η₀, hη₀, hη₀r, _hη₀1, hex⟩ :=
    CuspPositiveRetraction.exists_closed_quotient_strongDeformationRetraction
      C hradius hC
  have hCη₀ : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 η₀) :=
    fun i j => (hC i j).mono (Metric.ball_subset_ball hη₀r.le)
  obtain ⟨δ, hδ, hδη₀, hδ1, hsmall, hCδ⟩ :=
    CuspQuotient.exists_admissible_radius C hη₀ hCη₀
  obtain ⟨R, hR, _H, _hmono⟩ := hex η₀ hη₀ le_rfl
  have hδr : δ ≤ radius := hδη₀.le.trans hη₀r.le
  letI : StronglyLocallyContractibleSpace (ToricCharts.CoordinateSpace 3) :=
    normedSpaceStronglyLocallyContractible (ToricCharts.CoordinateSpace 3)
  letI : ChartedSpace (ToricCharts.CoordinateSpace 3)
      (CuspQuotient.QuotientSpace C δ) :=
    CuspQuotient.chartedSpace C δ hδ hδ1 hCδ hsmall
  letI : StronglyLocallyContractibleSpace (CuspQuotient.QuotientSpace C δ) :=
    chartedSpaceStronglyLocallyContractible (ToricCharts.CoordinateSpace 3) _
  letI : StronglyLocallyContractibleSpace
      (CuspCentralHomology.OpenQuotient C radius δ) :=
    (CuspCentralHomology.openQuotientRadiusHomeomorph C hδr hC).symm.isOpenEmbedding
      |>.stronglyLocallyContractibleSpace
  let i := CuspCentralHomology.centralIntoOpen C radius δ hδ
  let r := CuspCentralHomology.restrictClosedRetraction
    C radius δ η₀ hδη₀.le R
  have hri : r.comp i =
      ContinuousMap.id (CuspRetraction.QuotientCentralFibre C radius) := by
    apply CuspCentralHomology.restrictClosedRetraction_comp_inclusion
    simpa only [] using hR
  exact LocallyContractibleSpace.of_retract
    StronglyLocallyContractibleSpace.locallyContractible i r hri

theorem cuspFibre_locallyContractibleSpace : LocallyContractibleSpace cuspFibre := by
  let e := cuspPieceZeroFibreHomeomorph
  apply LocallyContractibleSpace.of_retract
    cuspPieceZeroFibre_locallyContractibleSpace
    (e.symm : C(cuspFibre, cuspPieceZeroFibre))
    (e : C(cuspPieceZeroFibre, cuspFibre))
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply x)

end W4W1.CenterCuspLocalContractible
