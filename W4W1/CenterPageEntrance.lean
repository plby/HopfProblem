/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.CategoryTheory.Sites.Leray.ResolutionTransgression
import W4W1.CenterFamily

/-!
# The actual lower Leray-term entrance for the center family

The groups below are the genuine sheaf-cohomological terms
`Hᵃ(B, Rᵇ(centerProjection ℓ)_* ℤ)` of the literal committed center projection.  The arrows
are the resolution transgressions constructed from Mathlib's actual sheaf pushforward and its
right-derived functors.

This file deliberately does not construct `ThreeColumnPage.Data`: the six rank-one computations,
the two relevant middle-column vanishings, and the identification of these resolution
transgressions with Leray spectral-sequence differentials remain producer obligations.
-/

noncomputable section

open CategoryTheory

namespace W4W1.CenterPageEntrance

open CategoryTheory.Sheaf.Leray

/-- The literal continuous map supplied by the committed center family. -/
abbrev centerProjection (ell : ℤ) := CenterFamily.projectionHom ell

/-- The genuine constant integral coefficient sheaf on the actual center carrier. -/
abbrev integralCoefficients (ell : ℤ) : AbelianSheaf (CenterFamily.CenterSpace ell) :=
  TopCat.ConstantSheaf.integralSheaf (CenterFamily.CenterSpace ell)

/-- The actual lower-page-shaped term `Hᵃ(B, Rᵇ(centerProjection ell)_* ℤ)`. -/
abbrev E₂ (ell : ℤ) (a : Fin 3) (b : Fin 4) : Type :=
  CategoryTheory.Sheaf.Leray.E₂ (centerProjection ell) (integralCoefficients ell) a b

/-- The additive structure inherited from the defining Ext group. -/
instance e₂AddCommGroup (ell : ℤ) (a : Fin 3) (b : Fin 4) :
    AddCommGroup (E₂ ell a b) :=
  CategoryTheory.Sheaf.Leray.sheafCohomologyAddCommGroup _ _

/-- The resolution transgression
`H⁰(B, Rⁱ⁺¹f_* ℤ) → H²(B, Rⁱf_* ℤ)` for the literal center projection. -/
def resolutionDifferential (ell : ℤ) (i : Fin 3) :
    E₂ ell 0 i.succ →ₗ[ℤ] E₂ ell 2 i.castSucc :=
  resolutionTransgression (centerProjection ell) (integralCoefficients ell) i

/-- The entrance is definitionally tied to `CenterFamily.projectionHom`, not a phantom map. -/
theorem resolutionDifferential_eq_centerProjection (ell : ℤ) (i : Fin 3) :
    resolutionDifferential ell i =
      resolutionTransgression (CenterFamily.projectionHom ell)
        (TopCat.ConstantSheaf.integralSheaf (CenterFamily.CenterSpace ell)) i :=
  rfl

end W4W1.CenterPageEntrance
