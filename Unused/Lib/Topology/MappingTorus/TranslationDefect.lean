/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# Unused lemmas on translations of affine mapping tori

Two unfolding lemmas of `Lib.Topology.MappingTorus.TranslationDefect` that nothing uses: the value
of the fibrewise translation map and of the descended map on a point `[x, s]`.  Moved here
verbatim.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel.Data

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translateMap_point (D : Data E) (c : E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) (x : D.Fibre) (s : ℝ) :
    D.translateMap c f hf (D.point c x s) = D.point c (x + f s) s :=
  rfl

theorem descend_point {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (D : Data E)
    (D' : Data E') (c : E) (c' : E') (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre)
    (hΦ : Continuous fun p : D.Fibre × ℝ => Φ p.2 p.1)
    (hΦ' : Continuous fun p : D'.Fibre × ℝ => (Φ p.2).symm p.1)
    (hcomm : ∀ s x, Φ (s + 1) (D.affine c x) = D'.affine c' (Φ s x)) (x : D.Fibre) (s : ℝ) :
    D.descend D' c c' Φ hΦ hΦ' hcomm (D.point c x s) = D'.point c' (Φ s x) s :=
  rfl

end MappingTorus.LatticeModel.Data

end
