/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.MappingTorus.LatticeModelManifold

/-!
# Unused lemmas on the affine mapping torus as a manifold

Three unfolding lemmas of `Lib.Topology.MappingTorus.LatticeModelManifold` that nothing uses: the
value of the projection `E × ℝ → A_{M,c}`, additivity of the integer powers of the monodromy,
and the value of the swap homeomorphism on a point `[x, s]`.  Moved here verbatim.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel.Data

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem projection_apply (D : Data E) (c : E) (p : E × ℝ) :
    D.projection c p = D.point c (D.lattice.mkQ p.1) p.2 :=
  rfl

/-- Integer powers of the monodromy are additive. -/
theorem monodromy_zpow_add (D : Data E) (n : ℤ) (v w : E) :
    (D.monodromy.toHomeomorph ^ n) (v + w) =
      (D.monodromy.toHomeomorph ^ n) v + (D.monodromy.toHomeomorph ^ n) w := by
  obtain ⟨L, hL⟩ := D.monodromy_zpow_linear n
  rw [hL, hL, hL, map_add]

theorem torusHomeomorph_point (D : Data E) (c : E) (x : D.Fibre) (s : ℝ) :
    D.torusHomeomorph c (D.point c x s) = _root_.MappingTorus.mk (D.affine c).symm (s, x) :=
  rfl

end MappingTorus.LatticeModel.Data

end
