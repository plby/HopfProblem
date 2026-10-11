/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Topology.Sheaves.OpenRestriction.StalkCriterion
import Lib.Topology.Sheaves.StalkwiseSectionRange
import W4W1.CenterFiniteH1NearbyComparison
import W4W1.CenterRegularH1GlobalSectionsActual

/-!
# The actual degree-one open-restriction unit

For the zero-center projection, this CHARGED adapter constructs the literal unit
`R¹ ⟶ j_*j^*R¹`, proves it is an isomorphism on every regular stalk and a monomorphism on both
finite-puncture stalks, and reduces its global monicity to the single cusp stalk.  It also gives
the canonical integral coordinate on global sections of the target and specializes the generic
stalkwise section-range criterion to this actual sheaf map.

No cusp stalk comparison is asserted.  Consequently this file does not claim an unconditional
global monomorphism, extend a section across the cusp, compute whole-base global sections or a
Leray-page term, or construct a spectral sequence, convergence datum, abutment, filtration,
differential, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterR1OpenRestriction

open W4W1.CenterFiniteH1NearbyComparison
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularH1GlobalSectionsActual
open W4W1.CenterRegularHigherComparison

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

/-- The literal first higher direct image at the zero center. -/
abbrev R1 : TopCat.Sheaf AddCommGrpCat (TopCat.of Base) := RPositive 0

/-- Its literal restriction to the regular locus. -/
abbrev RestrictedR1 : TopCat.Sheaf AddCommGrpCat (TopCat.of regularOpen) :=
  restrictedRPositive 0

/-- The underived direct image of the regular restriction. -/
abbrev JStarR1 : TopCat.Sheaf AddCommGrpCat (TopCat.of Base) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat
    (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).obj RestrictedR1

/-- Canonical unit `R¹ ⟶ j_*j^*R¹`. -/
def restrictionUnit : R1 ⟶ JStarR1 :=
  (TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app R1

theorem restrictionUnit_stalk_eq_nearbyStalkUnit (x : Base) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnit.hom =
      TopCat.Sheaf.OpenRestriction.nearbyStalkUnit regularOpen R1 x :=
  rfl

/-- The restriction unit is an isomorphism on every regular stalk. -/
theorem restrictionUnit_regular_stalk_isIso (x : Base) (hx : x ∈ regularOpen) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnit.hom) := by
  rw [restrictionUnit_stalk_eq_nearbyStalkUnit]
  exact TopCat.Sheaf.OpenRestriction.nearbyStalkUnit_isIso_of_mem regularOpen R1 x hx

/-- Global monicity reduces to the three puncture stalks. -/
theorem restrictionUnit_mono_of_puncture_stalk_mono
    (h : ∀ i : SpecialPeriods.Threefold.Puncture,
      Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat
        (SpecialPeriods.Threefold.puncturePoint i)).map restrictionUnit.hom)) :
    Mono restrictionUnit := by
  apply (TopCat.Presheaf.mono_iff_stalk_mono restrictionUnit).mpr
  intro x
  by_cases hx : x ∈ regularOpen
  · letI : IsIso
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnit.hom) :=
      restrictionUnit_regular_stalk_isIso x hx
    infer_instance
  · obtain ⟨i, rfl⟩ :=
      (SpecialPeriods.Threefold.not_mem_regularPatch_iff x).mp hx
    exact h i

/-- The finite stalk map is definitionally the completed degree-one nearby unit. -/
theorem restrictionUnit_finite_stalk_eq (j : Elliptic.Kind) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
        restrictionUnit.hom = finiteNearbyUnit 0 1 j :=
  rfl

/-- Both finite-puncture stalk maps are unconditionally mono. -/
theorem restrictionUnit_finite_stalk_mono (j : Elliptic.Kind) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
      restrictionUnit.hom) := by
  rw [restrictionUnit_finite_stalk_eq]
  exact finiteNearbyUnitOne_mono j

/-- Only the cusp stalk remains in the global monicity calculation. -/
theorem restrictionUnit_mono_of_cusp
    (hcusp : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat
      (SpecialPeriods.Threefold.puncturePoint none)).map restrictionUnit.hom)) :
    Mono restrictionUnit := by
  apply restrictionUnit_mono_of_puncture_stalk_mono
  intro i
  cases i with
  | none => exact hcusp
  | some j => exact restrictionUnit_finite_stalk_mono j

abbrev WholeBaseSections := ((R1.obj.obj (op (⊤ : Opens Base))) : Type)

abbrev JStarGlobalSections := ((JStarR1.obj.obj (op (⊤ : Opens Base))) : Type)

/-- Global sections of `j_*j^*R¹` are definitionally global sections of the actual regular
restriction. -/
def jStarGlobalSectionsEquivActual :
    JStarGlobalSections ≃+ ActualRegularH1Sections :=
  AddEquiv.refl _

/-- The completed regular comparison gives the canonical integer coordinate on target global
sections. -/
def jStarGlobalSectionsEquivInt : JStarGlobalSections ≃+ ℤ :=
  jStarGlobalSectionsEquivActual.trans actualRegularH1GlobalSectionsEquivInt

/-- Restriction of an actual whole-base section to the regular locus. -/
def restrictionOnGlobalSections : WholeBaseSections →+ JStarGlobalSections :=
  restrictionUnit.hom.app (op (⊤ : Opens Base)) |>.hom

/-- Integral coordinate of an actual whole-base section after regular restriction. -/
def wholeBaseCoordinate : WholeBaseSections →ₗ[ℤ] ℤ :=
  (jStarGlobalSectionsEquivInt.toAddMonoidHom.comp restrictionOnGlobalSections).toIntLinearMap

/-- Once the cusp stalk is mono, the whole-base coordinate is injective. -/
theorem wholeBaseCoordinate_injective_of_cusp
    (hcusp : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat
      (SpecialPeriods.Threefold.puncturePoint none)).map restrictionUnit.hom)) :
    Function.Injective wholeBaseCoordinate := by
  letI : Mono restrictionUnit := restrictionUnit_mono_of_cusp hcusp
  haveI : Mono restrictionUnit.hom := by
    exact (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono _ _ restrictionUnit).mp
      (restrictionUnit_mono_of_cusp hcusp)
  haveI : Mono (restrictionUnit.hom.app (op (⊤ : Opens Base))) := inferInstance
  intro a b hab
  apply (AddCommGrpCat.mono_iff_injective
    (restrictionUnit.hom.app (op (⊤ : Opens Base)))).mp inferInstance
  apply jStarGlobalSectionsEquivInt.injective
  exact hab

/-- Under cusp monicity, a regular global section extends to the whole base exactly when each of
its germs has a preimage under the corresponding actual stalk unit. -/
theorem exists_global_preimage_iff_stalkwise_of_cusp
    (hcusp : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat
      (SpecialPeriods.Threefold.puncturePoint none)).map restrictionUnit.hom))
    (s : JStarGlobalSections) :
    (∃ a : WholeBaseSections, restrictionOnGlobalSections a = s) ↔
      ∀ (x : Base),
        ∃ ax : ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R1.obj x) : Type),
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnit.hom) ax =
            JStarR1.presheaf.germ (⊤ : Opens Base) x trivial s := by
  letI : Mono restrictionUnit := restrictionUnit_mono_of_cusp hcusp
  change
    (∃ a, restrictionUnit.hom.app (op (⊤ : Opens Base)) a = s) ↔ _
  rw [TopCat.Presheaf.app_exists_preimage_iff_stalkwise_exists_preimage
    restrictionUnit (⊤ : Opens Base) s]
  constructor
  · intro h x
    obtain ⟨ax, hax⟩ := h x trivial
    exact ⟨ax, by simpa using hax⟩
  · intro h x hx
    obtain ⟨ax, hax⟩ := h x
    exact ⟨ax, by simpa using hax⟩

end W4W1.CenterR1OpenRestriction
