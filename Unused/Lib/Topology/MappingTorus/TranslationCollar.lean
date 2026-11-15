/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.MappingTorus.TranslationCollar

/-!
# Unused lemma on scaled translation sections

The negation of a scaled translation section, from `Lib.Topology.MappingTorus.TranslationCollar`;
nothing uses it.  Moved here verbatim.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel.Data

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaledSection_neg (D : Data E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    (μ : ℝ) : -D.scaledSection v hv μ = D.scaledSection v hv (-μ) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  change -D.lattice.mkQ (μ • v s) = D.lattice.mkQ ((-μ) • v s)
  rw [neg_smul, map_neg]

end MappingTorus.LatticeModel.Data

end
