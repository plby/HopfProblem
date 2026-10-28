/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Reconstruction

/-!
# Coherence of the reconstructions

The reconstructions from two charge-one splittings are compared through the closed toric center
(`splittingComparison`); the comparisons compose and are trivial on the diagonal, and every lattice
vector is recovered from its splitting coordinates (`extraction_inverse`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The comparison of the reconstructions from two splittings. -/
def splittingComparison (s t : Λ) (hs : γ s = 1) (ht : γ t = 1) (ell : ℤ) :
    Reconstructed s hs ell ≃ₜ Reconstructed t ht ell :=
    (reconstructionHomeomorph s hs ell).trans (reconstructionHomeomorph t ht ell).symm

theorem splittingComparison_comp (s t u : Λ) (hs : γ s = 1) (ht : γ t = 1) (hu : γ u = 1) (ell : ℤ) :
    (splittingComparison s t hs ht ell).trans (splittingComparison t u ht hu ell) =
      splittingComparison s u hs hu ell := by
  ext z
  simp [splittingComparison]

theorem splittingComparison_identity (s : Λ) (hs : γ s = 1) (ell : ℤ) :
    splittingComparison s s hs hs ell = Homeomorph.refl _ := by
  ext z
  simp [splittingComparison]

theorem extraction_inverse (s : Λ) (hs : γ s = 1) (x : Λ) :
    (nativeReconstruction s hs).totalEquiv ((nativeReconstruction s hs).totalEquiv.symm x) = x ∧
    x = (x - γ x • s) + γ x • s :=
  ⟨AddEquiv.apply_symm_apply _ x, (sub_add_cancel x _).symm⟩

end
end Center.Native.Algebra.NoetherComplement
