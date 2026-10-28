/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.TranslationDefect
import Lib.Topology.MappingTorus.TranslationCollar

/-!
# From a restriction class to exact equality on a subset

Let `res : G → A` restrict global translations to translations of a collar, `defect : A → C` be
their class, and `ev : A → (X → E)` their evaluation.  If every translation of class zero agrees on
`K` with the restriction of a global one (the zero-defect cutoff), then every translation whose
class is the class of a restriction agrees on `K` with the restriction of a global one: subtract
the global translation of the same class, correct the zero-class difference, and add back.
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace TranslationRestriction

variable {G A C : Type u} [AddCommGroup G] [AddCommGroup A] [AddCommGroup C]
variable {X E : Type v} [AddCommGroup E]

/-- A translation whose class is the class of a restriction agrees on `K` with the restriction of
a global translation, provided every zero-class translation does. -/
theorem exact_on_subset (res : G →+ A) (defect : A →+ C) (ev : A →+ (X → E))
    (K : Set X) (hkernel : ∀ a : A, defect a=0 →
      ∃ g : G, Set.EqOn (ev (res g)) (ev a) K)
    (a : A) (hclass : defect a ∈ (defect.comp res).range) :
  ∃ g : G, Set.EqOn (ev (res g)) (ev a) K := by
  obtain ⟨g₀, hg₀⟩ := hclass
  have hzero : defect (a - res g₀) = 0 := by
    rw [map_sub, ← AddMonoidHom.comp_apply, hg₀, sub_self]
  obtain ⟨g₁, hg₁⟩ := hkernel (a - res g₀) hzero
  refine ⟨g₁ + g₀, fun x hx => ?_⟩
  have h := hg₁ hx
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply] at h ⊢
  rw [h, sub_add_cancel]

end TranslationRestriction
