/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.OverlapComparison
import Center.Native.ToricCap.Collar
import Center.Native.Algebra.NoetherComplement.Collar

/-!
# The cap collar in split coordinates

The toric collar and the framing shear transported to the split mapping torus
(`splitCollar`, `splitShear`) reproduce the sheared collar of the closed toric center
(`cap_square`, `splitShear_conjugacy`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The toric collar on the split mapping torus. -/
def splitCollar (s : Λ) (hs : γ s = 1) : SplitMappingTorus s hs × Collar → ToricCap.Cap :=
    ToricCap.collar ∘ overlapComparison s hs

/-- The framing shear on the split mapping torus. -/
def splitShear (s : Λ) (hs : γ s = 1) (ell : ℤ) :
    (SplitMappingTorus s hs × Collar) ≃ₜ (SplitMappingTorus s hs × Collar) :=
    (overlapComparison s hs).trans
      (((cuspShearHomeo ell).prodCongr (Homeomorph.refl Collar)).trans (overlapComparison s hs).symm)

theorem cap_square (s : Λ) (hs : γ s = 1) (ell : ℤ) (a : SplitMappingTorus s hs × Collar) :
    splitCollar s hs ((splitShear s hs ell).symm a) =
      toricCuspCap.shearedCollar ell (overlapComparison s hs a) := by
  simp only [splitCollar, splitShear, Function.comp_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, Homeomorph.apply_symm_apply]
  rfl

theorem splitShear_conjugacy (s : Λ) (hs : γ s = 1) (ell : ℤ) (a : SplitMappingTorus s hs × Collar) :
    overlapComparison s hs (splitShear s hs ell a) =
      ((cuspShearHomeo ell).prodCongr (Homeomorph.refl Collar)) (overlapComparison s hs a) := by
  simp only [splitShear, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

end
end Center.Native.Algebra.NoetherComplement
