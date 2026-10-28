/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Coprod.Basic

/-!
# Factor inversion on free products of commutative groups

On a free product of commutative groups, inverting every factor extends to an involutive
automorphism of the free product. This is the automorphism inverting each generator of a free
product of cyclic groups; it is not inversion of words.
-/

@[expose] public noncomputable section
open Set Function
set_option autoImplicit false
universe u v w a b
namespace Monoid.CoprodI

/-- Factor inversion: the automorphism of a free product of commutative groups which inverts
every factor. -/
def factorInversion {ι : Type u} (G : ι → Type v) [∀ i, CommGroup (G i)] :
    _root_.Monoid.CoprodI G ≃* _root_.Monoid.CoprodI G :=
  let φ : _root_.Monoid.CoprodI G →* _root_.Monoid.CoprodI G :=
    _root_.Monoid.CoprodI.lift fun _ => (_root_.Monoid.CoprodI.of (M := G)).comp invMonoidHom
  have hφ : φ.comp φ = MonoidHom.id _ := by
    ext i g
    simp [φ]
  MonoidHom.toMulEquiv φ φ hφ hφ

theorem factorInversion_of {ι : Type u} (G : ι → Type v) [∀ i, CommGroup (G i)]
    (i : ι) (g : G i) :
    factorInversion G (_root_.Monoid.CoprodI.of (M := G) g) = _root_.Monoid.CoprodI.of (M := G) g⁻¹ := by
  simp [factorInversion]

theorem factorInversion_involutive {ι : Type u} (G : ι → Type v) [∀ i, CommGroup (G i)] :
    Function.Involutive (factorInversion G) := by
  have h : (factorInversion G).toMonoidHom.comp (factorInversion G).toMonoidHom =
      MonoidHom.id _ := by
    ext i g
    simp [factorInversion_of]
  exact fun x => DFunLike.congr_fun h x

end Monoid.CoprodI
namespace Monoid.Coprod

/-- Factor inversion on the free product of two commutative groups. -/
def factorInversion (G : Type u) (H : Type v) [CommGroup G] [CommGroup H] :
    _root_.Monoid.Coprod G H ≃* _root_.Monoid.Coprod G H :=
  let φ : _root_.Monoid.Coprod G H →* _root_.Monoid.Coprod G H :=
    _root_.Monoid.Coprod.lift (_root_.Monoid.Coprod.inl.comp invMonoidHom)
      (_root_.Monoid.Coprod.inr.comp invMonoidHom)
  have hφ : φ.comp φ = MonoidHom.id _ := by
    apply _root_.Monoid.Coprod.hom_ext <;> ext g <;> simp [φ]
  MonoidHom.toMulEquiv φ φ hφ hφ

theorem factorInversion_factors (G : Type u) (H : Type v) [CommGroup G] [CommGroup H] :
    (∀ g : G, factorInversion G H (_root_.Monoid.Coprod.inl g) = _root_.Monoid.Coprod.inl g⁻¹) ∧
    (∀ h : H, factorInversion G H (_root_.Monoid.Coprod.inr h) = _root_.Monoid.Coprod.inr h⁻¹) ∧
    Function.Involutive (factorInversion G H) := by
  have hl : ∀ g : G, factorInversion G H (_root_.Monoid.Coprod.inl g) =
      _root_.Monoid.Coprod.inl g⁻¹ := fun g => by simp [factorInversion]
  have hr : ∀ h : H, factorInversion G H (_root_.Monoid.Coprod.inr h) =
      _root_.Monoid.Coprod.inr h⁻¹ := fun h => by simp [factorInversion]
  have h : (factorInversion G H).toMonoidHom.comp (factorInversion G H).toMonoidHom =
      MonoidHom.id _ := by
    apply _root_.Monoid.Coprod.hom_ext <;> ext g <;> simp [hl, hr]
  exact ⟨hl, hr, fun x => DFunLike.congr_fun h x⟩
end Monoid.Coprod
end
