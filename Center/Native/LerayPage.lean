/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.CategoryTheory.Sites.Leray.ResolutionAbutment
import Center.Native.ClosedCenterGluing

/-!
# The Leray page of the projection `X_ℓ → ℍ/Γ ∪ {cusp}`

For every framing `ℓ` the projection `projection ℓ : X_ℓ → CompactBase` of
`Center/Native/ClosedCenterGluing.lean` is a continuous map of spaces, so `Lib`'s resolution
Postnikov construction attaches to it, with the constant integral sheaf on `X_ℓ`, the Leray
spectral sequence (`spectralSequence ℓ`) whose page-two terms are
`Hᵃ(ℍ/Γ ∪ {cusp}, Rᵇ(projection ℓ)_* ℤ)`.  The lower three-column page of placeholder P9 is now
**this** page: its entries are the literal page-two groups `PageTwoTerm ℓ a b` and its three
lower differentials the literal `d₂ : E₂^{0,b+1} → E₂^{2,b}` (`lowerD₂ ℓ`); what remains of P9 is
the `Packaging ℓ` — rank-one coordinates on the six outer groups and the vanishing of the two
middle groups (the paper's Lemma 4.7, which also identifies the base with `S²`).  P10 is then a
statement about this literal page (`d₂ = ×p`, Props. 4.8–4.9).

This is the native analogue of `W4W1/CenterPageEntrance.lean` and `W4W1/CenterLowerPage.lean`,
for every `ℓ` and on the native compactified base.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Sheaf.Leray

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

/-- The compactified base as an object of `TopCat`. -/
abbrev CompactBaseCat : TopCat := TopCat.of CompactBase

namespace CuspCapData

variable (D : CuspCapData)

/-- `X_ℓ` as an object of `TopCat`. -/
abbrev GluedCat (ℓ : ℤ) : TopCat := TopCat.of (D.Glued ℓ)

/-- The projection `X_ℓ → ℍ/Γ ∪ {cusp}` as a morphism of `TopCat`. -/
def projectionHom (ℓ : ℤ) : D.GluedCat ℓ ⟶ CompactBaseCat :=
  TopCat.ofHom ⟨D.projection ℓ, D.continuous_projection ℓ⟩

theorem projectionHom_apply (ℓ : ℤ) (z : D.Glued ℓ) : D.projectionHom ℓ z = D.projection ℓ z := rfl

/-- The constant integral sheaf on `X_ℓ`. -/
abbrev Coefficients (ℓ : ℤ) : AbelianSheaf (D.GluedCat ℓ) :=
  TopCat.ConstantSheaf.integralSheaf (D.GluedCat ℓ)

/-- Mathlib's chosen injective resolution of the integral sheaf on `X_ℓ`. -/
abbrev Resolution (ℓ : ℤ) : InjectiveResolution (D.Coefficients ℓ) :=
  injectiveResolution (D.Coefficients ℓ)

/-- The Leray spectral sequence of `projection ℓ` with integral coefficients. -/
abbrev spectralSequence (ℓ : ℤ) : E₂CohomologicalSpectralSequenceNat AddCommGrpCat :=
  resolutionPostnikovSpectralSequence (D.projectionHom ℓ) (D.Resolution ℓ)

/-- The literal Leray term `Hᵃ(ℍ/Γ ∪ {cusp}, Rᵇ(projection ℓ)_* ℤ)`. -/
abbrev E₂ (ℓ : ℤ) (a : Fin 3) (b : Fin 4) : Type :=
  CategoryTheory.Sheaf.Leray.E₂ (D.projectionHom ℓ) (D.Coefficients ℓ) a b

instance e₂AddCommGroup (ℓ : ℤ) (a : Fin 3) (b : Fin 4) : AddCommGroup (D.E₂ ℓ a b) :=
  CategoryTheory.Sheaf.Leray.sheafCohomologyAddCommGroup _ _

/-- A page-two group of the literal Leray spectral sequence of `projection ℓ`. -/
abbrev PageTwoTerm (ℓ : ℤ) (a : Fin 3) (b : Fin 4) : Type 1 :=
  (((D.spectralSequence ℓ).page 2).X (a.1, b.1) : AddCommGrpCat)

/-- The literal lower page-two differential `d₂ : E₂^{0,i+1} → E₂^{2,i}`. -/
abbrev lowerD₂ (ℓ : ℤ) (i : Fin 3) : D.PageTwoTerm ℓ 0 i.succ →ₗ[ℤ] D.PageTwoTerm ℓ 2 i.castSucc :=
  (((D.spectralSequence ℓ).page 2).d (0, i.1 + 1) (2, i.1)).hom.toIntLinearMap

/-- Each page-two group is the literal Leray term. -/
def pageTwoTermEquivLeray (ℓ : ℤ) (a : Fin 3) (b : Fin 4) :
    D.PageTwoTerm ℓ a b ≃ₗ[ℤ] D.E₂ ℓ a b :=
  (resolutionPostnikovE₂AddEquiv (D.projectionHom ℓ) (D.Resolution ℓ) a b).toIntLinearEquiv

/-- The packaging of the lower page of `X_ℓ` (placeholder P9): rank-one coordinates on the six
outer groups and the vanishing of the two middle groups of the literal page two. -/
structure Packaging (ℓ : ℤ) where
  source : ∀ i : Fin 3, D.PageTwoTerm ℓ 0 i.succ ≃ₗ[ℤ] ℤ
  target : ∀ i : Fin 3, D.PageTwoTerm ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ
  middle : ∀ j : Fin 2, Subsingleton (D.PageTwoTerm ℓ 1 j.succ.castSucc)

namespace Packaging

variable {D}

/-- Packaging from coordinates and vanishings stated on the identified Leray terms. -/
def ofLeray (ℓ : ℤ)
    (source : ∀ i : Fin 3, D.E₂ ℓ 0 i.succ ≃ₗ[ℤ] ℤ)
    (target : ∀ i : Fin 3, D.E₂ ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ)
    (middle : ∀ j : Fin 2, Subsingleton (D.E₂ ℓ 1 j.succ.castSucc)) : D.Packaging ℓ where
  source i := (D.pageTwoTermEquivLeray ℓ 0 i.succ).trans (source i)
  target i := (D.pageTwoTermEquivLeray ℓ 2 i.castSucc).trans (target i)
  middle j :=
    (D.pageTwoTermEquivLeray ℓ 1 j.succ.castSucc).toEquiv.subsingleton_congr.mpr (middle j)

/-- The lower page of `X_ℓ`: the literal page-two groups and differentials of the Leray spectral
sequence of `projection ℓ`, with the packaging. -/
def page {ℓ : ℤ} (C : D.Packaging ℓ) : ThreeColumnPage.Data ℤ where
  E := D.PageTwoTerm ℓ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  differential := D.lowerD₂ ℓ
  source := C.source
  target := C.target
  middle := C.middle

@[simp] theorem page_E {ℓ : ℤ} (C : D.Packaging ℓ) (a : Fin 3) (b : Fin 4) :
    C.page.E a b = D.PageTwoTerm ℓ a b := rfl

@[simp] theorem page_differential {ℓ : ℤ} (C : D.Packaging ℓ) (i : Fin 3) :
    C.page.differential i = D.lowerD₂ ℓ i := rfl

end Packaging

end CuspCapData

end Center.Native
