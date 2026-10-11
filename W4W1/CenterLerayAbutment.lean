/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Algebra.Homology.SpectralObject.TotalFiltration
import Lib.CategoryTheory.Sites.Leray.ResolutionAbutment
import W4W1.CenterSphereCohomology

/-!
# The actual zero-center Leray abutment

This CHARGED adapter specializes the pushed-resolution Postnikov spectral object to the literal
zero-center projection and its integral coefficient sheaf.  It exposes the genuine page sequence,
identifies every displayed page-two term with `CenterPageEntrance.E₂`, equips the actual total
object with its canonical filtration, and transports the proved degree-one-through-four center
cohomology vanishings to that total object.

This file does not identify a stable page with the associated graded, prove finite-page
stabilization or three-column support, or compare the Postnikov `d₂` with the resolution
transgression.  Those convergence and coherence statements remain downstream.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Sheaf.Leray

attribute [local instance] HasDerivedCategory.standard

namespace W4W1.CenterLerayAbutment

/-- The literal integral coefficient sheaf on the zero-center space. -/
abbrev Coefficients := CenterPageEntrance.integralCoefficients 0

/-- Mathlib's chosen injective resolution of the literal zero-center coefficients. -/
abbrev Resolution : InjectiveResolution Coefficients :=
  injectiveResolution Coefficients

/-- The actual pushed-resolution Postnikov spectral object for the zero center. -/
abbrev spectralObject : SpectralObject AddCommGrpCat EInt :=
  resolutionPostnikovSpectralObject (CenterPageEntrance.centerProjection 0) Resolution

/-- The genuine first-quadrant page sequence attached to the actual zero-center resolution. -/
abbrev spectralSequence : E₂CohomologicalSpectralSequenceNat AddCommGrpCat :=
  resolutionPostnikovSpectralSequence (CenterPageEntrance.centerProjection 0) Resolution

/-- Each displayed page-two group is the literal Leray term already exposed by
`CenterPageEntrance`. -/
def pageTwoEquiv (p : Fin 3) (q : Fin 4) :
    ((spectralSequence.page 2).X (p, q)) ≃+ CenterPageEntrance.E₂ 0 p q :=
  resolutionPostnikovE₂AddEquiv (CenterPageEntrance.centerProjection 0) Resolution p q

/-- The total interval group in degree `n` of the actual zero-center spectral object. -/
abbrev Total (n : ℕ) : Type 1 :=
  (((spectralObject.H (n : ℤ)).obj
    (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) : Type 1)

/-- The actual total interval is the Ext-defined integral cohomology of the literal center
space. -/
def totalCohomologyEquiv (n : ℕ) :
    Total n ≃ CenterSphereCohomology.CenterIntegralCohomology n :=
  resolutionPostnikovTotalCohomologyEquiv
    (CenterPageEntrance.centerProjection 0) Resolution n

/-- The canonical filtration on the degree-`n` actual zero-center total interval. -/
abbrev filtration (n : ℕ) (q : EInt) : AddSubgroup (Total n) :=
  spectralObject.totalFiltration (n : ℤ) q

/-- The actual zero-center total filtration is increasing. -/
theorem filtration_mono (n : ℕ) : Monotone (filtration n) :=
  SpectralObject.totalFiltration_mono spectralObject (n : ℤ)

/-- The actual zero-center total filtration starts at zero and ends at the whole group. -/
theorem filtration_bot_top (n : ℕ) :
    filtration n ⊥ = ⊥ ∧ filtration n ⊤ = ⊤ :=
  ⟨SpectralObject.totalFiltration_bot spectralObject (n : ℤ),
    SpectralObject.totalFiltration_top spectralObject (n : ℤ)⟩

/-- Vanishing of actual center cohomology transports to the corresponding total interval. -/
theorem total_subsingleton_of_centerCohomology (n : ℕ)
    (h : Subsingleton (CenterSphereCohomology.CenterIntegralCohomology n)) :
    Subsingleton (Total n) :=
  (totalCohomologyEquiv n).subsingleton_congr.mpr h

/-- The actual total interval vanishes in degree one. -/
theorem totalOne_subsingleton : Subsingleton (Total 1) :=
  total_subsingleton_of_centerCohomology 1 CenterSphereCohomology.centerH1_subsingleton

/-- The actual total interval vanishes in degree two. -/
theorem totalTwo_subsingleton : Subsingleton (Total 2) :=
  total_subsingleton_of_centerCohomology 2 CenterSphereCohomology.centerH2_subsingleton

/-- The actual total interval vanishes in degree three. -/
theorem totalThree_subsingleton : Subsingleton (Total 3) :=
  total_subsingleton_of_centerCohomology 3 CenterSphereCohomology.centerH3_subsingleton

/-- The actual total interval vanishes in degree four. -/
theorem totalFour_subsingleton : Subsingleton (Total 4) :=
  total_subsingleton_of_centerCohomology 4
    (CenterSphereCohomology.centerIntegralCohomology_subsingleton 4 (by decide) (by decide))

/-- Combined abutment receipt in exactly the four total degrees used to transport the three
alternating outer coordinates. -/
theorem totalOneThroughFour_subsingleton :
    Subsingleton (Total 1) ∧
      Subsingleton (Total 2) ∧
        Subsingleton (Total 3) ∧
          Subsingleton (Total 4) :=
  ⟨totalOne_subsingleton, totalTwo_subsingleton,
    totalThree_subsingleton, totalFour_subsingleton⟩

end W4W1.CenterLerayAbutment
