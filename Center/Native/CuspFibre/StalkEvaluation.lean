/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Stalk
import Center.Native.CuspFibre.Geometry
import Center.Native.CuspFibre.Retraction
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalSingular
import Lib.Geometry.Toric.A2.Model

/-!
# The native cusp stalk in every degree

For every integer framing `ℓ`, the preimages of the Clemens neighbourhoods of the cusp are cofinal
metrizable locally contractible tubes retracting onto the literal point fibre, which the cap
inclusion identifies with the central fibre `W` (`nativeCofinalRetractions`,
`projectionFibreHomeo`).  The canonical stalk evaluation therefore identifies the stalk of
`Rᵇf_{ℓ*}ℤ` at the cusp with `Hᵇ(W; ℤ)` in every degree `b ≥ 0` (`nativeStalkEquivAll`), and in
positive degree this is the positive-degree identification `cuspStalkEquiv`
(`nativeStalkEquivAll_succ`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre
attribute [local instance] HasDerivedCategory.standard
abbrev nativeDirectImage (ℓ : ℤ) (n : ℕ) := CategoryTheory.Sheaf.Leray.higherDirectImageSheaf
  (_root_.Center.Native.toricCuspCap.projectionHom ℓ) (_root_.Center.Native.toricCuspCap.Coefficients ℓ) n

def nativeStalkEvaluation (ℓ : ℤ) (n : ℕ) :
  TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj _root_.Center.Native.cuspPoint ⟶
    _root_.Geometry.Toric.A2.Hco _root_.Center.Native.CuspFibre.W n :=
  _root_.Geometry.Toric.A2.canonicalFibreEvaluation (_root_.Center.Native.toricCuspCap.projectionHom ℓ)
    _root_.Center.Native.cuspPoint (_root_.Center.Native.toricCuspCap.Resolution ℓ) (nativeCofinalRetractions ℓ) n ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso _root_.Geometry.Toric.A2.Zcoeff
      (_root_.Center.Native.CuspFibre.projectionFibreHomeo ℓ).toHomotopyEquiv n).hom

/-- The native stalk evaluation is an isomorphism in every degree. -/
instance nativeStalkEvaluation_isIso (ℓ : ℤ) (n : ℕ) : IsIso (nativeStalkEvaluation ℓ n) := by
  have := _root_.Geometry.Toric.A2.canonicalFibreEvaluation_isIso
    (_root_.Center.Native.toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint
    (_root_.Center.Native.toricCuspCap.Resolution ℓ) (nativeCofinalRetractions ℓ) n
  unfold nativeStalkEvaluation
  infer_instance

def nativeStalkEquivAll (ℓ : ℤ) (n : ℕ) :
  (TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj _root_.Center.Native.cuspPoint : AddCommGrpCat) ≃+
    _root_.Center.Native.CuspFibre.Cohomology n :=
  (asIso (nativeStalkEvaluation ℓ n)).addCommGroupIsoToAddEquiv

theorem nativeStalkEquivAll_evaluation (ℓ : ℤ) (n : ℕ)
  (a : (TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj _root_.Center.Native.cuspPoint : AddCommGrpCat)) :
  nativeStalkEquivAll ℓ n a = (nativeStalkEvaluation ℓ n).hom a :=
  rfl

theorem nativeStalkEquivAll_succ (ℓ : ℤ) (n : ℕ) :
  nativeStalkEquivAll ℓ (n+1) = _root_.Center.Native.CuspFibre.cuspStalkEquiv (clemensNeighbourhoods ℓ) n := by
  have h := _root_.Geometry.Toric.A2.canonicalFibreEvaluation_closed
    (_root_.Center.Native.toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint
    (_root_.Center.Native.toricCuspCap.Resolution ℓ) (nativeCofinalRetractions ℓ) (n + 1)
  rw [_root_.Geometry.Toric.A2.allDegreeNormalization_succ,
    _root_.Geometry.Toric.A2.allDegreeComparison_succ] at h
  ext a
  change (nativeStalkEvaluation ℓ (n + 1)).hom a = _
  unfold nativeStalkEvaluation
  rw [h]
  rfl

end Center.Native.CuspFibre
