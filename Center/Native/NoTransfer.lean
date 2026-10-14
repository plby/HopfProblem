/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Center.Native.NoTransfer.PageAbutment
import Center.Native.NoTransfer.FirstHomologyTorsion
import Center.Native.NoTransfer.LocallyContractible
import Center.Native.Placeholders

/-!
# Placeholder P10 discharged: the lower transfer fails for `ℓ ≠ 0`

The backward route of `Center/reports/native/ITEM-23.md` (f), completed:

* if the page of `X_ℓ` is packaged (`Packaging ℓ`) and the lower transfer holds, then
  `H²(X_ℓ; ℤ) = 0` for the constant sheaf, by the first-quadrant abutment run backward in total
  degree two (`Center/Native/NoTransfer/PageAbutment.lean`);
* `X_ℓ` is locally contractible (charted on `ℂ³`, `Center/Native/NoTransfer/LocallyContractible.lean`)
  and metrizable (compact Hausdorff, second countable), so its constant-sheaf cohomology is its
  singular cohomology (`Lib/Topology/Sheaves/SingularCochainSheaf/Vanishing.lean`);
* for `ℓ ≠ 0`, `H₁(X_ℓ; ℤ)` has a nonzero element of order dividing `p = 12ℓ - 1` (the image of
  the translation `t_{γ̃}`, by the relations `x³ = c`, `y⁴ = c⁻¹`, `xy = c^ℓ` of `Γ̃` modulo the
  cusp relations, detected by the charge character), so `H²(X_ℓ; ℤ) ≠ 0` by the `Ext` half of the
  universal coefficient theorem (`Center/Native/NoTransfer/FirstHomologyTorsion.lean`,
  `Lib/AlgebraicTopology/SingularCochains/DualEvaluation/ExtTerm.lean`).

Hence `notTransfer`: for `ℓ ≠ 0` and any packaging of the page of `X_ℓ`, the lower differentials
are not all bijective with the third nonzero (`toric_notTransfer`).  This is the paper's
Corollary 4.10 for `ℓ ≠ 0` read backward from the topology of `X_ℓ`; the forward statement
`d₂ = ×p` (Prop. 4.8, the clutching computation) is not touched and stays research-level.

`toric_notTransfer_field` has exactly the type of the field `Placeholders.notTransfer`
(`Center/Native/Placeholders.lean`), given the field `packagingNonzero`, so the field can be
replaced by it.

Everything in this module is proved.
-/

noncomputable section

open CategoryTheory

namespace Center.Native

namespace CuspData

variable (C : CuspData) (ℓ : ℤ)

/-- **`H²(X_ℓ; ℤ) ≠ 0` for the constant sheaf**, `ℓ ≠ 0`, given that `X_ℓ` is locally
contractible and Hausdorff. -/
theorem sheafCohomology_two_not_subsingleton (H : OpenCenterHypotheses)
    (hLC : LocallyContractibleSpace (C.cap.Glued ℓ)) (hℓ : ℓ ≠ 0) :
    ¬ Subsingleton (CategoryTheory.Sheaf.H.{0} (C.cap.Coefficients ℓ) 2) := by
  let _ : T2Space (C.cap.Glued ℓ) := C.cap.glued_t2Space H ℓ
  intro hsub
  have hsing := (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (C.cap.GluedCat ℓ) _ hLC 1).mp hsub
  exact not_subsingleton_iff_nontrivial.mpr (C.singularCohomology_two_nontrivial ℓ hℓ) hsing

/-- **The lower transfer fails for `ℓ ≠ 0`** on any packaging of the page of `X_ℓ`: it would
give `H²(X_ℓ; ℤ) = 0`, against the torsion in `H₁(X_ℓ)`. -/
theorem notTransfer (H : OpenCenterHypotheses) (hLC : LocallyContractibleSpace (C.cap.Glued ℓ))
    (hℓ : ℓ ≠ 0) (P : C.cap.Packaging ℓ) :
    ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero P.page := fun h =>
  C.sheafCohomology_two_not_subsingleton ℓ H hLC hℓ
    (C.cap.sheafCohomology_two_subsingleton_of_lowerTransfer ℓ P h)

end CuspData

/-- The toric family is locally contractible in every framing. -/
theorem toric_locallyContractibleSpace (ℓ : ℤ) : LocallyContractibleSpace (ToricClosed ℓ) :=
  ToricCap.locallyContractibleSpace_glued (1 / 2) le_rfl ℓ

/-- **Placeholder P10 discharged** (Corollary 4.10 for `ℓ ≠ 0`, backward): for `ℓ ≠ 0` and any
packaging of the lower page of the toric closed center `X_ℓ`, the lower transfer fails. -/
theorem toric_notTransfer (ℓ : ℤ) (hℓ : ℓ ≠ 0) (P : toricCuspCap.Packaging ℓ) :
    ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero P.page :=
  CuspData.notTransfer toricCusp ℓ
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    (toric_locallyContractibleSpace ℓ) hℓ P

/-- The field `Placeholders.notTransfer`, as a theorem from the field `packagingNonzero`. -/
theorem toric_notTransfer_field (packagingNonzero : ∀ ℓ, ℓ ≠ 0 → toricCuspCap.Packaging ℓ) :
    ∀ ℓ (h : ℓ ≠ 0),
      ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (packagingNonzero ℓ h).page :=
  fun ℓ h => toric_notTransfer ℓ h (packagingNonzero ℓ h)

end Center.Native

end
