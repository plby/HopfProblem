/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# Radial families of fibre translations

A continuous family `f : ℝ × (0, 1) → E / Λ` of translation sections, `f (s + 1, r) = M f (s, r)`,
defines the homeomorphism `([x, s], r) ↦ ([x + f (s, r), s], r)` of `A_{M,c} × (0, 1)`
(`familyTranslation`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace MappingTorus.RadialTranslation
section
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open unit interval of radii. -/
abbrev Radius := Set.Ioo (0 : ℝ) 1

/-- The fibrewise translation `([x, s], r) ↦ ([x + f (s, r), s], r)` of `A_{M,c} × (0, 1)` by a
continuous radial family of translation sections. -/
def familyTranslation (D : MappingTorus.LatticeModel.Data E) (c : E)
    (f : C(ℝ × Radius,D.Fibre))
    (hf : ∀ s r, f (s+1,r) = D.fibreMonodromy (f (s,r))) :
    (D.Total c × Radius) ≃ₜ (D.Total c × Radius) where
  toFun z := (D.translation c (D.familySection f hf z.2) z.1, z.2)
  invFun z := ((D.translation c (D.familySection f hf z.2)).symm z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    have h := (D.translation_joint c (D.familySection f hf)
      (f.continuous.comp (continuous_snd.prodMk continuous_fst))).1
    exact (h.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun := by
    have h := (D.translation_joint c (D.familySection f hf)
      (f.continuous.comp (continuous_snd.prodMk continuous_fst))).2
    exact (h.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd

/-- The radial family translation on representatives. -/
theorem familyTranslation_point (D : MappingTorus.LatticeModel.Data E) (c : E)
    (f : C(ℝ × Radius,D.Fibre))
    (hf : ∀ s r, f (s+1,r) = D.fibreMonodromy (f (s,r))) (x : D.Fibre) (s : ℝ) (r : Radius) :
    familyTranslation D c f hf (D.point c x s,r) = (D.point c (x+f (s,r)) s,r) :=
  rfl

/-- The radial family translation preserves the radius. -/
theorem familyTranslation_radius (D : MappingTorus.LatticeModel.Data E) (c : E)
    (f : C(ℝ × Radius,D.Fibre))
    (hf : ∀ s r, f (s+1,r) = D.fibreMonodromy (f (s,r))) (z : D.Total c × Radius) :
    (familyTranslation D c f hf z).2 = z.2 :=
  rfl

end
end MappingTorus.RadialTranslation
