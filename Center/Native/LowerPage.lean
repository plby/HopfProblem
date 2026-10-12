/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Algebra.Homology.SpectralObject.TotalFiltration
import Lib.Algebra.Homology.SpectralObject.FinitePageStabilization
import Lib.Algebra.Homology.SpectralSequence.NatLowerEdge
import Center.Native.BaseCohomology

/-!
# The lower Leray page from the abutment

The packaging of the lower page of `X_ℓ` (placeholder P9) and its lower-transfer condition
(the `ℓ = 0` direction of P10) follow from two inputs and the two-sphere:

* `sections`: rank-one coordinates on the three left-edge groups `E₂^{0,b} = H⁰(B, Rᵇ f_* ℤ)`,
  `b = 1, 2, 3` (the global sections of the higher direct images; Lemma 4.7's left column);
* `totalVanishing`: the constant-sheaf cohomology `Hⁿ(X_ℓ; ℤ)` vanishes for `1 ≤ n ≤ 4` (the
  abutment of the Leray spectral sequence; for `ℓ = 0` this is the cohomological form of P7).

The base is the two-sphere, so every page-two group in a column `a ≥ 3` vanishes
(`BaseCohomology.lean`).  A first-quadrant spectral sequence stabilises at `E_r^{p,q}` for
`r ≥ max p q + 2` to a successive quotient of the filtered total group, which vanishes with the
total group.  This forces, on page two: the bottom differential `d₂ : E₂^{0,1} → E₂^{2,0}`
bijective (`E₄^{0,1} = E₄^{2,0} = 0` from total degrees `1, 2`), the second `d₂ : E₂^{0,2} → E₂^{2,1}`
bijective (`E₂^{3,0} = E₂^{4,0} = 0`, `E₄^{0,2} = E₄^{2,1} = 0` from total degrees `2, 3`), the third
`d₂ : E₂^{0,3} → E₂^{2,2}` bijective (`E₂^{3,1} = E₂^{4,0} = E₂^{4,1} = E₂^{5,0} = 0`,
`E₅^{0,3} = E₄^{2,2} = 0` from total degrees `3, 4`), and the middle groups `E₂^{1,1}`, `E₂^{1,2}`
zero (they survive unchanged to pages three and four, where total degrees `2, 3` kill them).
The right-edge coordinates are transported from the left-edge ones through the bijective
differentials.  This is the native, every-`ℓ` form of `W4W1/CenterLerayAbutment.lean`,
`CenterFinitePageStabilization.lean`, `CenterBottomDifferential.lean`, `CenterSecondDifferential.lean`,
`CenterThirdDifferential.lean`, `CenterFirstMiddleVanishing.lean`, `CenterSecondMiddleVanishing.lean`
and the assembly of `CenterLowerPage.lean`.

Everything in this module is proved.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Sheaf.Leray

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

namespace CuspCapData

variable (D : CuspCapData) (ℓ : ℤ)

/-! ## The abutment -/

/-- The pushed-resolution Postnikov spectral object of `projection ℓ`. -/
abbrev spectralObject : SpectralObject AddCommGrpCat EInt :=
  resolutionPostnikovSpectralObject (D.projectionHom ℓ) (D.Resolution ℓ)

/-- The total group in degree `n` of the spectral object. -/
abbrev Total (n : ℕ) : Type 1 :=
  ((((D.spectralObject ℓ).H (n : ℤ)).obj
    (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) : Type 1)

/-- The total group is the constant-sheaf cohomology `Hⁿ(X_ℓ; ℤ)`. -/
def totalCohomologyEquiv (n : ℕ) :
    D.Total ℓ n ≃ CategoryTheory.Sheaf.H.{0} (D.Coefficients ℓ) n :=
  resolutionPostnikovTotalCohomologyEquiv (D.projectionHom ℓ) (D.Resolution ℓ) n

/-- A page group of the spectral sequence. -/
abbrev Page (r : ℤ) (hr : 2 ≤ r) (p q : ℕ) : Type 1 :=
  ((((D.spectralSequence ℓ).page r hr).X (p, q)) : Type 1)

/-- The stable endpoint in bidegree `(p, q)`. -/
abbrev StableEndpoint (p q : ℕ) : Type 1 :=
  ((D.spectralObject ℓ).stableE (p + q : ℤ) q : Type 1)

/-- The canonical filtration on the total group of degree `n`. -/
abbrev filtration (n : ℕ) (q : EInt) : AddSubgroup (D.Total ℓ n) :=
  (D.spectralObject ℓ).totalFiltration (n : ℤ) q

/-- The `q`-th successive quotient of the filtration on total degree `p + q`. -/
abbrev AssociatedGraded (p q : ℕ) : Type 1 :=
  D.filtration ℓ (p + q) (((q : ℤ) + 1 : ℤ) : EInt) ⧸
    (D.filtration ℓ (p + q) ((q : ℤ) : EInt)).addSubgroupOf
      (D.filtration ℓ (p + q) (((q : ℤ) + 1 : ℤ) : EInt))

/-- A sufficiently late page is its stable endpoint (first-quadrant stabilisation). -/
def pageEquivStableEndpoint (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hstable : max (p : ℤ) (q : ℤ) + 2 ≤ r) :
    D.Page ℓ r hr p q ≃+ D.StableEndpoint ℓ p q := by
  letI : (D.spectralObject ℓ).IsFirstQuadrant := by
    unfold spectralObject CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralObject
    infer_instance
  exact ((D.spectralObject ℓ).firstQuadrantPageIsoStableE r p q hstable).addCommGroupIsoToAddEquiv

/-- The stable endpoint is the successive quotient of the total filtration. -/
def stableEndpointEquivAssociatedGraded (p q : ℕ) :
    D.StableEndpoint ℓ p q ≃+ D.AssociatedGraded ℓ p q :=
  ((D.spectralObject ℓ).totalFiltrationGradedEquiv (p + q : ℤ) q).symm

/-- A vanishing total group kills its successive quotients. -/
theorem associatedGraded_subsingleton_of_total (p q : ℕ)
    (hTotal : Subsingleton (D.Total ℓ (p + q))) :
    Subsingleton (D.AssociatedGraded ℓ p q) := by
  let _ : Subsingleton (D.filtration ℓ (p + q) (((q : ℤ) + 1 : ℤ) : EInt)) :=
    ⟨fun x y ↦ Subtype.ext (hTotal.elim x.1 y.1)⟩
  exact Quotient.instSubsingletonQuotient _

/-- A vanishing total group kills every page in its degree after the stabilisation bound. -/
theorem page_subsingleton_of_total (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hstable : max (p : ℤ) (q : ℤ) + 2 ≤ r)
    (hTotal : Subsingleton (D.Total ℓ (p + q))) :
    Subsingleton (D.Page ℓ r hr p q) :=
  (D.pageEquivStableEndpoint ℓ r hr p q hstable).toEquiv.subsingleton_congr.mpr
    ((D.stableEndpointEquivAssociatedGraded ℓ p q).toEquiv.subsingleton_congr.mpr
      (D.associatedGraded_subsingleton_of_total ℓ p q hTotal))

theorem page_isZero_of_total (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hstable : max (p : ℤ) (q : ℤ) + 2 ≤ r)
    (hTotal : Subsingleton (D.Total ℓ (p + q))) :
    IsZero (((D.spectralSequence ℓ).page r hr).X (p, q)) := by
  let _ := D.page_subsingleton_of_total ℓ r hr p q hstable hTotal
  exact AddCommGrpCat.isZero_of_subsingleton _

/-! ## The inputs of the lower page -/

/-- The inputs from which the lower page of `X_ℓ` is packaged: rank-one coordinates on the
left-edge groups `H⁰(B, Rᵇ f_* ℤ)`, `b = 1, 2, 3`, and the vanishing of the constant-sheaf
cohomology of `X_ℓ` in degrees `1` to `4`. -/
structure PageInputs where
  /-- Rank-one coordinates on `E₂^{0,b}`, `b = 1, 2, 3`. -/
  sections : ∀ i : Fin 3, D.E₂ ℓ 0 i.succ ≃ₗ[ℤ] ℤ
  /-- `Hⁿ(X_ℓ; ℤ) = 0` for `1 ≤ n ≤ 4`. -/
  totalVanishing : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
    Subsingleton (CategoryTheory.Sheaf.H.{0} (D.Coefficients ℓ) n)

namespace PageInputs

variable {D ℓ} (I : D.PageInputs ℓ)
include I

theorem total_subsingleton (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) : Subsingleton (D.Total ℓ n) :=
  (D.totalCohomologyEquiv ℓ n).subsingleton_congr.mpr (I.totalVanishing n h1 h4)

/-- The bottom differential `d₂ : E₂^{0,1} → E₂^{2,0}` is an isomorphism. -/
theorem bottomD₂_isIso : IsIso (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) := by
  have hmono : Mono (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.mono_d₂_zeroOne_twoZero_of_isZero_pageFour
      (D.spectralSequence ℓ)
      (D.page_isZero_of_total ℓ 4 (by omega) 0 1 (by omega) (I.total_subsingleton 1 le_rfl (by omega)))
  have hepi : Epi (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.epi_d₂_zeroOne_twoZero_of_isZero_pageFour
      (D.spectralSequence ℓ)
      (D.page_isZero_of_total ℓ 4 (by omega) 2 0 (by omega) (I.total_subsingleton 2 (by omega) (by omega)))
  exact isIso_of_mono_of_epi _

/-- The second differential `d₂ : E₂^{0,2} → E₂^{2,1}` is an isomorphism. -/
theorem secondD₂_isIso : IsIso (((D.spectralSequence ℓ).page 2).d (0, 2) (2, 1)) :=
  CategoryTheory.SpectralSequence.NatLowerEdge.isIso_d₂_zeroTwo_twoOne_of_isZero_pageFour
    (D.spectralSequence ℓ)
    (D.pageTwo_isZero_of_three_le ℓ 3 0 (by omega))
    (D.pageTwo_isZero_of_three_le ℓ 4 0 (by omega))
    (D.page_isZero_of_total ℓ 4 (by omega) 0 2 (by omega) (I.total_subsingleton 2 (by omega) (by omega)))
    (D.page_isZero_of_total ℓ 4 (by omega) 2 1 (by omega) (I.total_subsingleton 3 (by omega) (by omega)))

/-- The third differential `d₂ : E₂^{0,3} → E₂^{2,2}` is an isomorphism. -/
theorem thirdD₂_isIso : IsIso (((D.spectralSequence ℓ).page 2).d (0, 3) (2, 2)) :=
  CategoryTheory.SpectralSequence.NatLowerEdge.isIso_d₂_zeroThree_twoTwo_of_isZero_pageFour_pageFive
    (D.spectralSequence ℓ)
    (D.pageTwo_isZero_of_three_le ℓ 3 1 (by omega))
    (D.pageTwo_isZero_of_three_le ℓ 4 0 (by omega))
    (D.pageTwo_isZero_of_three_le ℓ 4 1 (by omega))
    (D.pageTwo_isZero_of_three_le ℓ 5 0 (by omega))
    (D.page_isZero_of_total ℓ 5 (by omega) 0 3 (by omega) (I.total_subsingleton 3 (by omega) (by omega)))
    (D.page_isZero_of_total ℓ 4 (by omega) 2 2 (by omega) (I.total_subsingleton 4 (by omega) (by omega)))

/-- The three lower differentials, as integral linear maps, are bijective. -/
theorem lowerD₂_bijective (i : Fin 3) : Function.Bijective (D.lowerD₂ ℓ i) := by
  have key : ∀ (i : Fin 3), IsIso (((D.spectralSequence ℓ).page 2).d (0, i.1 + 1) (2, i.1)) := by
    intro i
    fin_cases i
    · exact I.bottomD₂_isIso
    · exact I.secondD₂_isIso
    · exact I.thirdD₂_isIso
  let _ := key i
  have h := (ConcreteCategory.isIso_iff_bijective (((D.spectralSequence ℓ).page 2).d (0, i.1 + 1) (2, i.1))).mp (key i)
  exact h

/-- The middle groups `E₂^{1,1}` and `E₂^{1,2}` vanish. -/
theorem middle_subsingleton (j : Fin 2) : Subsingleton (D.PageTwoTerm ℓ 1 j.succ.castSucc) := by
  fin_cases j
  · -- `E₂^{1,1} = E₃^{1,1}` since `E₂^{3,0} = 0`, and `E₃^{1,1} = 0` from total degree two
    have h3 : IsZero (((D.spectralSequence ℓ).page 3).X (1, 1)) :=
      D.page_isZero_of_total ℓ 3 (by omega) 1 1 (by omega) (I.total_subsingleton 2 (by omega) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero
      (CategoryTheory.SpectralSequence.NatLowerEdge.isZero_pageTwo_oneOne_of_isZero_pageThree
        (D.spectralSequence ℓ) (D.pageTwo_isZero_of_three_le ℓ 3 0 (by omega)) h3)
  · -- `E₂^{1,2} = E₄^{1,2}` since `E₂^{3,1} = E₂^{4,0} = 0`, and `E₄^{1,2} = 0` from total degree three
    have h4 : IsZero (((D.spectralSequence ℓ).page 4).X (1, 2)) :=
      D.page_isZero_of_total ℓ 4 (by omega) 1 2 (by omega) (I.total_subsingleton 3 (by omega) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero
      (CategoryTheory.SpectralSequence.NatLowerEdge.isZero_pageTwo_oneTwo_of_isZero_pageFour
        (D.spectralSequence ℓ) (D.pageTwo_isZero_of_three_le ℓ 3 1 (by omega))
        (D.pageTwo_isZero_of_three_le ℓ 4 0 (by omega)) h4)

/-- The left-edge coordinates on the literal page two. -/
def source (i : Fin 3) : D.PageTwoTerm ℓ 0 i.succ ≃ₗ[ℤ] ℤ :=
  (D.pageTwoTermEquivLeray ℓ 0 i.succ).trans (I.sections i)

/-- The right-edge coordinates, transported through the bijective differentials. -/
def target (i : Fin 3) : D.PageTwoTerm ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective (D.lowerD₂ ℓ i) (I.lowerD₂_bijective i)).symm.trans (I.source i)

/-- **The packaging of the lower page** (P9 at this `ℓ`) from the inputs. -/
def packaging : D.Packaging ℓ where
  source := I.source
  target := I.target
  middle := I.middle_subsingleton

/-- The third differential is nonzero: it is injective and its source is `ℤ`. -/
theorem lowerD₂_two_ne_zero : D.lowerD₂ ℓ 2 ≠ 0 := by
  intro h
  have hinj := (I.lowerD₂_bijective 2).1
  have : (I.source 2).symm 1 = (I.source 2).symm 0 := by
    apply hinj
    rw [h]; simp
  have := congrArg (I.source 2) this
  simp at this

/-- **The lower-transfer condition** (the `ℓ = 0` direction of P10, Corollary 4.10) on the
packaged page. -/
theorem lowerTransfer :
    ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero I.packaging.page :=
  ⟨I.lowerD₂_bijective 0, I.lowerD₂_bijective 1, I.lowerD₂_two_ne_zero⟩

end PageInputs

end CuspCapData

end Center.Native
