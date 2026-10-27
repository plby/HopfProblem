/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.LatticeModel
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# Radial families of fibre translations

A continuous family `f : ℝ × (0, 1) → E / Λ` of translation sections, `f (s + 1, r) = M f (s, r)`,
defines the homeomorphism `([x, s], r) ↦ ([x + f (s, r), s], r)` of `A_{M,c} × (0, 1)`
(`familyTranslation`). If a vector-valued lift `b` of such a family has constant defect
`d = t - M t` with `t ∈ Λ`, then `b - t` is an exactly covariant lift of the same family
(`relative_corrective_constant`).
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

/-- A lift with constant defect `t - M t`, `t ∈ Λ`, becomes exactly covariant after subtracting
`t`, without changing its class in the torus. -/
theorem relative_corrective_constant (D : MappingTorus.LatticeModel.Data E)
    (b : C(ℝ × Radius,E)) (d t : D.lattice)
    (hb : ∀ s r, b (s+1,r) - D.monodromy (b (s,r)) = d)
    (hd : d = t - D.integral t) :
    (∀ s r, b (s+1,r) - t = D.monodromy (b (s,r) - t)) ∧
    (∀ s r, D.lattice.mkQ (b (s,r) - t) = D.lattice.mkQ (b (s,r))) := by
  refine ⟨fun s r => ?_, fun s r => ?_⟩
  · have h := hb s r
    rw [hd, Submodule.coe_sub, D.integral_apply] at h
    rw [← sub_eq_zero] at h
    rw [map_sub, ← sub_eq_zero, ← h]
    abel
  · have ht : D.lattice.mkQ (t : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).2 t.2
    rw [map_sub, ht, sub_zero]

end
end MappingTorus.RadialTranslation
