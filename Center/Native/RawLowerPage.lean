/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.CoverTransfer
import Center.Native.ClosedCenterData

/-!
# The raw lower page of the native zero member

The lower Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` read on its literal page-two
groups and differentials, without coordinates: the **raw lower transfer** `RawLowerTransfer D ℓ`
asks that the first two lower differentials `d₂ : E₂^{0,1} → E₂^{2,0}`,
`d₂ : E₂^{0,2} → E₂^{2,1}` be bijective and the third `d₂ : E₂^{0,3} → E₂^{2,2}` be nonzero.

For the zero member, the homology hypotheses give the vanishing of the singular cohomology
`Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 3` (universal coefficients from free chains, `H₀ = ℤ`, and
`H_k = 0` for `0 < k < 6`), hence of the constant-sheaf cohomology (the zero member is a
locally contractible metrizable manifold) and of the total groups of the Leray abutment in
those degrees. The abutment then forces the first two lower differentials to be isomorphisms
and the third to be injective; with a nontrivial `E₂^{0,3}` the third is nonzero. The raw
transfer is the lower-transfer condition of any packaging of the page
(`rawLowerTransfer_iff_packaging`), and a rank-one coordinate on `H⁰(B, R³f_*ℤ)` makes
`E₂^{0,3}` nontrivial.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicTopology.SingularCochains

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

/-! ## Singular homology and cohomology of the zero member -/

/-- The singular chain groups of the native zero member are free. -/
theorem native_singularChains_free (k : ℕ) :
    Module.Free ℤ ((AlgebraicTopology.SingularCochains.chains (ToricClosed 0)).X k) :=
  SingularCohomologyCoverTransfer.singularChains_free (TopCat.of (ToricClosed 0)) k

/-- `H₀(X_0; ℤ) ≅ ℤ`: the zero member is path connected, being simply connected. -/
def native_homologyZeroEquiv :
    (AlgebraicTopology.SingularCochains.chains (ToricClosed 0)).homology 0 ≃ₗ[ℤ] ℤ :=
  letI := toric_simplyConnectedSpace_zero
  SingularHomology.connectedHomologyZeroEquiv (ToricClosed 0)

/-- Under homology vanishing in degrees two to five, `H_k(X_0; ℤ) = 0` for `0 < k < 6`
(degree one by Hurewicz). -/
theorem native_homology_subsingleton (H : closedCenter.HomologyReceipts)
    (k : ℕ) (hk : 0 < k) (hk6 : k < 6) :
    Subsingleton (SingularMayerVietoris.SingularHomology (ToricClosed 0) k) :=
  (ClosedCenter.Receipts.of_homology closedCenter toric_simplyConnectedSpace_zero
    toric_ell_eq_zero_of_simplyConnected H).homology_subsingleton k hk hk6

/-- `H₀(X_0; ℤ)` is projective, being free of rank one. -/
theorem native_homologyZero_projective :
    Module.Projective ℤ ((AlgebraicTopology.SingularCochains.chains (ToricClosed 0)).homology 0) :=
  letI : Module.Free ℤ ((chains (ToricClosed 0)).homology 0) :=
    Module.Free.of_equiv native_homologyZeroEquiv.symm
  Module.Projective.of_free

/-- Under homology vanishing in degrees two to five, the integral singular cohomology of the
zero member vanishes in degrees one to three (universal coefficients). -/
theorem native_singularCohomology_subsingleton (H : closedCenter.HomologyReceipts)
    (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    Subsingleton ((AlgebraicTopology.SingularCochains.complex (ToricClosed 0)
      (AddCommGrpCat.of (ULift.{0} ℤ))).homology n) :=
  (ClosedCenter.Receipts.of_homology closedCenter toric_simplyConnectedSpace_zero
    toric_ell_eq_zero_of_simplyConnected H).singularCohomology_subsingleton n h1 (by omega)

/-! ## Topology of the zero member -/

open TopologicalSpace in
/-- The zero member is locally contractible: it is a smooth manifold. -/
theorem native_locallyContractibleSpace_zero : LocallyContractibleSpace (ToricClosed 0) :=
  closedCenter.locallyContractibleSpace_zero

open TopologicalSpace in
/-- The zero member is metrizable: it is compact Hausdorff and second countable. -/
theorem native_metrizableSpace_zero : MetrizableSpace (ToricClosed 0) := by
  have : T2Space (ToricClosed 0) := closedCenter.t2Space 0
  have : NormalSpace (ToricClosed 0) := NormalSpace.of_compactSpace_r1Space
  have : T4Space (ToricClosed 0) := ⟨⟩
  exact metrizableSpace_of_t3_secondCountable (ToricClosed 0)

/-! ## The abutment of the zero member -/

/-- Under homology vanishing in degrees two to five, the total groups of the Leray abutment of
`projection 0` vanish in degrees one to three. -/
theorem native_total_subsingleton (H : closedCenter.HomologyReceipts)
    (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    Subsingleton (toricCuspCap.Total 0 n) :=
  (toricCuspCap.totalCohomologyEquiv 0 n).subsingleton_congr.mpr
    ((ClosedCenter.Receipts.of_homology closedCenter toric_simplyConnectedSpace_zero
      toric_ell_eq_zero_of_simplyConnected H).sheafCohomology_subsingleton n h1 (by omega))

namespace CuspCapData

variable (D : CuspCapData) (ℓ : ℤ)

/-! ## The raw lower transfer -/

/-- The raw lower transfer on the literal lower page of `X_ℓ`: the first two lower
differentials are bijective and the third is nonzero. -/
def RawLowerTransfer : Prop :=
  Function.Bijective (D.lowerD₂ ℓ 0) ∧
  Function.Bijective (D.lowerD₂ ℓ 1) ∧ D.lowerD₂ ℓ 2 ≠ 0

/-- Vanishing of the total groups in degrees one to three forces the first two lower
differentials to be isomorphisms and the third to be injective, by first-quadrant
stabilisation and the vanishing of the base columns `a ≥ 3`; a nontrivial `E₂^{0,3}` then
makes the third nonzero. -/
theorem rawLowerTransfer_of_total_vanishing
    (hTotal : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → Subsingleton (D.Total ℓ n))
    (h03 : Nontrivial (D.PageTwoTerm ℓ 0 3)) : D.RawLowerTransfer ℓ := by
  have hbottom : IsIso (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) := by
    have hmono : Mono (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) :=
      CategoryTheory.SpectralSequence.NatLowerEdge.mono_d₂_zeroOne_twoZero_of_isZero_pageFour
        (D.spectralSequence ℓ)
        (D.page_isZero_of_total ℓ 4 (by omega) 0 1 (by omega) (hTotal 1 le_rfl (by omega)))
    have hepi : Epi (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) :=
      CategoryTheory.SpectralSequence.NatLowerEdge.epi_d₂_zeroOne_twoZero_of_isZero_pageFour
        (D.spectralSequence ℓ)
        (D.page_isZero_of_total ℓ 4 (by omega) 2 0 (by omega) (hTotal 2 (by omega) (by omega)))
    exact isIso_of_mono_of_epi _
  have hsecond : IsIso (((D.spectralSequence ℓ).page 2).d (0, 2) (2, 1)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.isIso_d₂_zeroTwo_twoOne_of_isZero_pageFour
      (D.spectralSequence ℓ)
      (D.pageTwo_isZero_of_three_le ℓ 3 0 (by omega))
      (D.pageTwo_isZero_of_three_le ℓ 4 0 (by omega))
      (D.page_isZero_of_total ℓ 4 (by omega) 0 2 (by omega) (hTotal 2 (by omega) (by omega)))
      (D.page_isZero_of_total ℓ 4 (by omega) 2 1 (by omega) (hTotal 3 (by omega) (by omega)))
  have hthird : Mono (((D.spectralSequence ℓ).page 2).d (0, 3) (2, 2)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.mono_d₂_zeroThree_twoTwo_of_isZero_pageFive
      (D.spectralSequence ℓ)
      (D.pageTwo_isZero_of_three_le ℓ 3 1 (by omega))
      (D.pageTwo_isZero_of_three_le ℓ 4 0 (by omega))
      (D.page_isZero_of_total ℓ 5 (by omega) 0 3 (by omega) (hTotal 3 (by omega) (by omega)))
  refine ⟨(ConcreteCategory.isIso_iff_bijective _).mp hbottom,
    (ConcreteCategory.isIso_iff_bijective _).mp hsecond, ?_⟩
  have hinj : Function.Injective (D.lowerD₂ ℓ 2) :=
    (AddCommGrpCat.mono_iff_injective _).mp hthird
  have : Nontrivial (D.PageTwoTerm ℓ 0 (Fin.succ 2)) := h03
  exact LinearMap.ne_zero_of_injective hinj

end CuspCapData

/-- Under homology vanishing in degrees two to five and a nontrivial `E₂^{0,3}`, the native
zero member has the raw lower transfer. -/
theorem native_rawLowerTransfer_zero (H : closedCenter.HomologyReceipts)
    (h03 : Nontrivial (toricCuspCap.PageTwoTerm 0 0 3)) :
    toricCuspCap.RawLowerTransfer 0 :=
  toricCuspCap.rawLowerTransfer_of_total_vanishing 0 (native_total_subsingleton H) h03

namespace CuspCapData

variable (D : CuspCapData) (ℓ : ℤ)

/-- Raw world 2 for `X_ℓ`: simple connectivity and the raw lower transfer. -/
def RawW2 : Prop :=
  SimplyConnectedSpace (D.Glued ℓ) ∧ D.RawLowerTransfer ℓ

end CuspCapData

namespace CuspCapData

variable (D : CuspCapData) (ℓ : ℤ)

/-- The raw lower transfer is the lower-transfer condition on the page of any packaging. -/
theorem rawLowerTransfer_iff_packaging (K : D.Packaging ℓ) :
    D.RawLowerTransfer ℓ ↔ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero K.page :=
  Iff.rfl

/-- A rank-one coordinate on `H⁰(B, R³f_*ℤ)` makes the literal `E₂^{0,3}` nontrivial. -/
theorem pageTwo_zeroThree_nontrivial_of_sections (s : D.E₂ ℓ 0 3 ≃ₗ[ℤ] ℤ) :
    Nontrivial (D.PageTwoTerm ℓ 0 3) :=
  ((D.pageTwoTermEquivLeray ℓ 0 3).trans s).toEquiv.nontrivial

end CuspCapData

end Center.Native

end
