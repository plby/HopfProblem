/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Group.Hom.End

/-!
# Conjugating affine actions by a fibre translation

A continuous map `h : U → E` defines the homeomorphism `(z, x) ↦ (z, x + h z)` of `U × E`
(`translationConjugacy`). If `G` acts on `U` and affinely on the fibre by `x ↦ R_g x + b_g`, and
`h (g z) = R_g (h z) + λ_g`, then the conjugated action has translation parts `b_g + λ_g`
(`translationConjugacy_affine`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace AffineTranslation
section
universe u v w
variable {G : Type u} [Group G] {U : Type v} [TopologicalSpace U] [MulAction G U]
    {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The fibre translation `(z, x) ↦ (z, x + h z)` of `U × E`. -/
def translationConjugacy {U : Type v} [TopologicalSpace U]
    {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (h : C(U,E)) : (U × E) ≃ₜ (U × E) where
  toFun p := (p.1, p.2 + h p.1)
  invFun p := (p.1, p.2 - h p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (h.continuous.comp continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.sub (h.continuous.comp continuous_fst))

/-- The fibre translation and its inverse on points. -/
theorem translationConjugacy_values (h : C(U,E)) (z : U) (x : E) :
    translationConjugacy h (z,x) = (z,x+h z) ∧
    (translationConjugacy h).symm (z,x) = (z,x-h z) :=
  ⟨rfl, rfl⟩

/-- Conjugating an affine action by a fibre translation with affine transformation law changes the
translation parts by `λ`. -/
theorem translationConjugacy_affine (R : G → (E →+ E)) (lambda b : G → E)
    (h : C(U,E)) (hh : ∀ g z, h (g • z) = R g (h z) + lambda g) (g : G) (z : U) (x : E) :
    translationConjugacy h (g • z,R g x+b g) =
      (g • (translationConjugacy h (z,x)).1,
        R g (translationConjugacy h (z,x)).2+b g+lambda g) := by
  change (g • z, R g x + b g + h (g • z)) = (g • z, R g (x + h z) + b g + lambda g)
  rw [hh, map_add]
  congr 1
  abel

end
end AffineTranslation
