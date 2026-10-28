/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.OpenComparison
import Center.Native.ToricClosed
import Center.Native.Algebra.NoetherComplement.Cusp
import Center.Native.Algebra.NoetherComplement.FiniteCharts

/-!
# The cusp end in split coordinates

Pulling the gluing relation of the cusp mapping torus back along the split torus identification
gives the split mapping torus; the two are homeomorphic (`overlapComparison`), and the cusp end of
the open center in split coordinates is the corresponding end of the split open piece
(`splitEnd`, `open_square`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The gluing relation of the cusp mapping torus in split coordinates. -/
def splitOverlapSetoid (s : Λ) (hs : γ s = 1) : Setoid (SplitTorus × ℝ) :=
    Setoid.comap (fun z => (splitTorusEquiv s hs z.1,z.2))
      (MulAction.orbitRel (MonoidHom.range glueAction) (Torus 4 × ℝ))

/-- The cusp mapping torus in split coordinates. -/
abbrev SplitMappingTorus (s : Λ) (hs : γ s = 1) := Quotient (splitOverlapSetoid s hs)

/-- The split mapping torus is the cusp mapping torus. -/
def overlapComparison (s : Λ) (hs : γ s = 1) :
    (SplitMappingTorus s hs × Collar) ≃ₜ (MappingTorus × Collar) :=
  (OrbitComparison.relationHomeomorph (splitOverlapSetoid s hs)
    (MulAction.orbitRel (MonoidHom.range glueAction) (Torus 4 × ℝ))
    ((splitTorusEquiv s hs).toHomeomorph.prodCongr (Homeomorph.refl ℝ))
    (fun _ _ => Iff.rfl)).prodCongr (Homeomorph.refl Collar)

theorem overlapComparison_mk (s : Λ) (hs : γ s = 1) (x : SplitTorus) (theta : ℝ) (r : Collar) :
    overlapComparison s hs (Quotient.mk _ (x,theta),r) =
      (Quotient.mk'' (splitTorusEquiv s hs x,theta),r) :=
  rfl

/-- The cusp end of the split open piece. -/
def splitEnd (s : Λ) (hs : γ s = 1) : SplitMappingTorus s hs × Collar → SplitOpen s hs :=
    (nativeSplitOrbitHomeomorph s hs).symm ∘ toricCuspCap.cuspEnd ∘ overlapComparison s hs

theorem open_square (s : Λ) (hs : γ s = 1) (a : SplitMappingTorus s hs × Collar) :
    nativeSplitOrbitHomeomorph s hs (splitEnd s hs a) = toricCuspCap.cuspEnd (overlapComparison s hs a) :=
  (nativeSplitOrbitHomeomorph s hs).apply_symm_apply _

end
end Center.Native.Algebra.NoetherComplement
