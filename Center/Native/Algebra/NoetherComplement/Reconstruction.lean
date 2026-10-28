/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.CapComparison
import Lib.Topology.Gluing.DiagramComparison

/-!
# Reconstruction of the closed toric center from split data

Gluing the split open piece to the toric cap along the split cusp end and the sheared split
collar reconstructs the closed toric center (`reconstructionHomeomorph`): the identification of
the gluing diagrams is the split orbit homeomorphism on the open piece, the identity on the cap
and the overlap comparison on the collar. It is the unique map with these restrictions
(`reconstruction_unique`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The closed center glued from split data. -/
abbrev Reconstructed (s : Λ) (hs : γ s = 1) (ell : ℤ) :=
    Glue (splitEnd s hs) (splitCollar s hs ∘ (splitShear s hs ell).symm)

/-- The identification of the reconstructed center with the closed toric center. -/
def reconstructionHomeomorph (s : Λ) (hs : γ s = 1) (ell : ℤ) :
    Reconstructed s hs ell ≃ₜ ToricClosed ell :=
  Glue.diagramHomeomorph (splitEnd s hs) (splitCollar s hs ∘ (splitShear s hs ell).symm)
    toricCuspCap.cuspEnd (toricCuspCap.shearedCollar ell) (overlapComparison s hs).toEquiv
    (nativeSplitOrbitHomeomorph s hs) (Homeomorph.refl _) (open_square s hs)
    (cap_square s hs ell)

/-- The projection of the reconstructed center to the compactified base. -/
def reconstructedProjection (s : Λ) (hs : γ s = 1) (ell : ℤ) : Reconstructed s hs ell → CompactBase :=
  toricProjection ell ∘ reconstructionHomeomorph s hs ell

theorem reconstruction_values (s : Λ) (hs : γ s = 1) (ell : ℤ) :
    (∀ x, reconstructionHomeomorph s hs ell (Glue.inl _ _ x) =
      toricCuspCap.inclusion ell (nativeSplitOrbitHomeomorph s hs x)) ∧
    (∀ x, reconstructionHomeomorph s hs ell (Glue.inr _ _ x) = toricCuspCap.capInclusion ell x) ∧
    (∀ x, toricProjection ell (reconstructionHomeomorph s hs ell x) = reconstructedProjection s hs ell x) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem reconstruction_unique (s : Λ) (hs : γ s = 1) (ell : ℤ)
    (f : Reconstructed s hs ell → ToricClosed ell)
    (hl : ∀ x, f (Glue.inl _ _ x) = toricCuspCap.inclusion ell (nativeSplitOrbitHomeomorph s hs x))
    (hr : ∀ x, f (Glue.inr _ _ x) = toricCuspCap.capInclusion ell x) :
    f = reconstructionHomeomorph s hs ell :=
  Glue.diagramHomeomorph_unique _ _ _ _ _ _ _ _ _ f hl hr

end
end Center.Native.Algebra.NoetherComplement
