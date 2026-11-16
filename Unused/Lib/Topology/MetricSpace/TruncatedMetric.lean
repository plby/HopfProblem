/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Unused bounded metric dominated by an extended metric

A compatible pseudo metric dominated by a given pseudo extended metric, through the countable
product `Unit → X`.  Proved towards a radial lift that was retired before it was finished;
nothing uses it.  Moved here verbatim.
-/

noncomputable section

private theorem bounded_metric_of_emetric (X : Type*) [PseudoEMetricSpace X] :
    ∃ D : PseudoMetricSpace X,
      D.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) ∧
      ∀ x y : X, ENNReal.ofReal (@dist X D.toDist x y) ≤ edist x y := by
  let Y := Unit → X
  let : PseudoEMetricSpace Y := PiCountable.pseudoEMetricSpace
  let : PseudoMetricSpace Y := PseudoEMetricSpace.toPseudoMetricSpace
    (fun _ _ => PiCountable.edist_lt_top.ne)
  let e : X ≃ₜ Y := (Homeomorph.funUnique Unit X).symm
  let D := e.isInducing.comapPseudoMetricSpace
  refine ⟨D, rfl, fun x y => ?_⟩
  change ENNReal.ofReal (ENNReal.toReal
    (∑' i : Unit, min (2⁻¹ ^ Encodable.encode i) (edist x y))) ≤ edist x y
  simp only [tsum_fintype, Fintype.sum_unique]
  exact (ENNReal.ofReal_toReal_le).trans (min_le_right _ _)

#print axioms bounded_metric_of_emetric
