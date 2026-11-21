/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Toric.A2.LocalSystem

/-!
# Unused lemmas from the local system of the height

In positive degree the all-degree identification of Ext with the cohomology of the Hom complex
is the positive-degree one, objectwise (`extHomologyIso_symm_eq_positive`, through the cycle-class
comparison `cyclesIsoSc'_inv_abCyclesIso_inv`) and as natural isomorphisms
(`resolutionHomologyExtIsoAll_succ`). Moved verbatim from `Lib.Geometry.Toric.A2.LocalSystem`:
since the positive-degree all-degree normalization holds by `rfl`, nothing uses them.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] HasDerivedCategory.standard

section Agreement
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{v} C]

omit [EnoughInjectives C] [HasExt C] in
/-- The cycle class of a cocycle in the short complex `sc' n (n+1) (n+2)` of the evaluated
resolution is the cycle class in the canonical short complex `sc (n+1)`. -/
theorem cyclesIsoSc'_inv_abCyclesIso_inv {A : C} (I : InjectiveResolution A) (P : C) (n : ℕ)
    (z : P ⟶ I.cocomplex.X (n + 1)) (hz : z ≫ I.cocomplex.d (n + 1) (n + 1 + 1) = 0)
    (hz' : z ≫ I.cocomplex.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) = 0) :
    ((InjectiveResolution.evaluatedResolution I P).cyclesIsoSc' n (n + 1) (n + 1 + 1)
        (by simp) (by simp)).inv
      ((InjectiveResolution.positiveShortComplex I P n).abCyclesIso.inv ⟨z, hz⟩) =
    ((InjectiveResolution.evaluatedResolution I P).sc (n + 1)).abCyclesIso.inv ⟨z, hz'⟩ := by
  apply (AddCommGrpCat.mono_iff_injective
    ((InjectiveResolution.evaluatedResolution I P).iCycles (n + 1))).mp inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  have h2 := ShortComplex.abCyclesIso_inv_apply_iCycles
    ((InjectiveResolution.evaluatedResolution I P).sc (n + 1)) ⟨z, hz'⟩
  have h1 := ShortComplex.abCyclesIso_inv_apply_iCycles
    (InjectiveResolution.positiveShortComplex I P n) ⟨z, hz⟩
  exact h1.trans h2.symm

/-- In positive degree the all-degree identification of Ext with the cohomology of the Hom
complex is the positive-degree one. -/
theorem extHomologyIso_symm_eq_positive {A : C} (I : InjectiveResolution A) (P : C) (n : ℕ) :
    (I.extHomologyIso P (n + 1)).symm = InjectiveResolution.positiveHomologyExtIso I P n := by
  refine Iso.ext ?_
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨z, rfl⟩ := InjectiveResolution.positiveCycleClass_surjective I P n x
  rw [InjectiveResolution.positiveHomologyExtIso_hom_cycleClass]
  apply (AddCommGrpCat.mono_iff_injective (I.extHomologyIso P (n + 1)).hom).mp inferInstance
  change (I.extHomologyIso P (n + 1)).hom ((I.extHomologyIso P (n + 1)).inv
      (InjectiveResolution.positiveCycleClass I P n z)) =
    (I.extHomologyIso P (n + 1)).hom (I.extMk (InjectiveResolution.positiveX₂AddEquiv I P n z.1)
      (n + 1 + 1) rfl (InjectiveResolution.positiveCycle_isCycle I P n z))
  rw [Iso.inv_hom_id_apply, InjectiveResolution.extHomologyIso_hom_extMk]
  show InjectiveResolution.positiveCycleClass I P n z = _
  unfold InjectiveResolution.positiveCycleClass ShortComplex.shortCycleClass
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.π_homologyIsoSc'_inv,
    ConcreteCategory.comp_apply]
  dsimp only
  exact congrArg ((InjectiveResolution.evaluatedResolution I P).homologyπ (n + 1))
    (cyclesIsoSc'_inv_abCyclesIso_inv I P n z.1 _ _)

end Agreement

/-- In positive degree the all-degree identification is the positive-degree one. -/
theorem resolutionHomologyExtIsoAll_succ {X : TopCat.{0}} {G : TopCat.Sheaf AddCommGrpCat X}
    (I : InjectiveResolution G) (n : ℕ) :
    resolutionHomologyExtIsoAll I (n + 1) = InjectiveResolution.positiveHomologyExtNatIso I n := by
  refine Iso.ext (NatTrans.ext (funext fun A => ?_))
  exact congrArg Iso.hom (extHomologyIso_symm_eq_positive I A.unop n)

#check @cyclesIsoSc'_inv_abCyclesIso_inv
#print axioms cyclesIsoSc'_inv_abCyclesIso_inv
#check @extHomologyIso_symm_eq_positive
#print axioms extHomologyIso_symm_eq_positive
#check @resolutionHomologyExtIsoAll_succ
#print axioms resolutionHomologyExtIsoAll_succ

end Geometry.Toric.A2

end
