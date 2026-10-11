/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyNativeRadius

/-!
# Native-coordinate reduction for the zero-center radius comparison

This CHARGED production owner identifies the regular cover-stalk value of a coordinate-disc
section with its singular-cohomology value in the coherent native fibre coordinates. It combines
the live open-restriction germ formula, canonical constant-sheaf evaluation, and naturality
of the constant-sheaf-to-singular-cohomology comparison.

It does not prove the remaining geometric homotopy or native-coordinate identity, construct a
radius-output record, compute a Leray page or differential, or establish a world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 10000000

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterHigherNearbyNativeRadius

abbrev Coeff : AddCommGrpCat.{0} :=
  W4W1.CenterHigherCohomologySpecialization.A

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open AlgebraicTopology.SingularCochains
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterHigherNearbyRegularRadiusBridge
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherMonodromy
open TopCat.Sheaf.OpenRestriction

/-- The bundled regular-fibre inclusion is the induced map into the coordinate preimage. -/
theorem regularFibreIntoCoordinatePreimage_eq_induced
    (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r) :
    TopCat.ofHom (regularFibreIntoCoordinatePreimage j r base) =
      induced
        (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1).1)
        ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))
        (fibre_mem_preimage
          (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
            (W4W1.CenterRegularHigherComparison.coverProjection base.1).1)
          (W4W1.CenterPageEntrance.centerProjection 0)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1).1
          (map_fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
            (W4W1.CenterRegularHigherComparison.coverProjection base.1).1)
          (finiteCoordinateDisc j r) base.2) := by
  rfl

/-- Continuous-map form of `regularFibreIntoCoordinatePreimage_eq_induced`. -/
theorem regularFibreIntoCoordinatePreimage_eq_induced_hom
    (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r) :
    regularFibreIntoCoordinatePreimage j r base =
      (induced
        (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1).1)
        ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))
        (fibre_mem_preimage
          (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
            (W4W1.CenterRegularHigherComparison.coverProjection base.1).1)
          (W4W1.CenterPageEntrance.centerProjection 0)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1).1
          (map_fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
            (W4W1.CenterRegularHigherComparison.coverProjection base.1).1)
          (finiteCoordinateDisc j r) base.2)).hom := by
  rfl

/-- The regular comparison's cover-stalk coordinate for an ambient coordinate-disc class. -/
def coordinateCoverStalkValue
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) (q + 1)
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    Module.Dual ℤ (FibreHomology (q + 1)) :=
  coverStalkMap q base.1
        ((restrictedRPositive q).presheaf.germ (regularCoordinateDisc j r)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1) base.2
          (restrictedCoordinateSection q j r
            (coordinateHigherDirectImageSection 0 q j r a)))

/-- The same class evaluated after native pullback to the coherently marked regular fibre. -/
def coordinateRegularNativeValue
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) (q + 1)
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    Module.Dual ℤ (FibreHomology (q + 1)) :=
  fibreNativeToDual q
        (W4W1.CenterRegularHigherComparison.coverProjection base.1)
        (sourceLift base.1) (sourceLift_baseQuotient base.1)
        (HomologicalComplex.homologyMap
          (pullback Coeff (regularFibreIntoCoordinatePreimage j r base)) (q + 1)
          ((coordinateOpenExtToNative 0 q j r).hom
            (coordinateIntrinsicOpenClass 0 q j r a)))

set_option backward.isDefEq.respectTransparency false in
/-- The actual cover-stalk coordinate agrees with native singular-cohomology evaluation on the
coherently marked regular fibre. -/
theorem coordinateCoverStalkValue_eq_coordinateRegularNativeValue
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) (q + 1)
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    coordinateCoverStalkValue q j r base a =
      coordinateRegularNativeValue q j r base a := by
  let b := W4W1.CenterRegularHigherComparison.coverProjection base.1
  let i := fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1
  let W := (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
    (finiteCoordinateDisc j r)
  let hW := fibre_mem_preimage i
    (W4W1.CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1)
    (finiteCoordinateDisc j r) base.2
  let f := induced i W hW
  let hi := fibreInclusion_isClosedMap
    (W4W1.CenterPageEntrance.centerProjection 0) b.1
  let hfinite := fibreInclusion_finite_fibres
    (W4W1.CenterPageEntrance.centerProjection 0) b.1
  let hf := induced_isClosedMap i W hW hi
  let hff := induced_finite_fibres i W hW hfinite
  let aW := coordinateIntrinsicOpenClass 0 q j r a
  let qExt := TopCat.ConstantSheafCohomology.pullback f hf hff Coeff (q + 1)
  let sNative := HomologicalComplex.homologyMap (pullback Coeff f.hom) (q + 1)
  have hrestricted := stalkIso_inv_restrictedCoordinateSection_germ
    q j r base (coordinateHigherDirectImageSection 0 q j r a)
  have hcanonical :=
    canonicalStalkToFibre_neighborhoodGermPositive
      (W4W1.CenterPageEntrance.centerProjection 0) b.1 Coeff
      (W4W1.CenterR1ResolutionModel.integralResolution 0) q
      (finiteCoordinateDisc j r) base.2
  have hsection :=
    canonicalDerivedNeighborhoodSectionPositive_comp_germ
      (W4W1.CenterPageEntrance.centerProjection 0) b.1
      (W4W1.CenterR1ResolutionModel.integralResolution 0) q
      (finiteCoordinateDisc j r) base.2
  have hsectionA := ConcreteCategory.congr_hom hsection a
  simp only [ConcreteCategory.comp_apply] at hsectionA
  have hcanonicalA := ConcreteCategory.congr_hom hcanonical a
  simp only [ConcreteCategory.comp_apply] at hcanonicalA
  dsimp only [b] at hsectionA hcanonicalA
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W := W.isOpen.stronglyLocallyContractibleSpace
  let hTargetLC : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  let _ : CompactSpace (Fibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtCompact b
  let _ : T2Space (Fibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  let _ : StronglyLocallyContractibleSpace (Fibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtStronglyLocallyContractible b
  let hSourceLC : LocallyContractibleSpace (Fibre b) :=
    StronglyLocallyContractibleSpace.locallyContractible
  have hnorm := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfinite Coeff (q + 1) a
  have hnat :=
    TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality
      f hf hff Coeff hSourceLC hTargetLC q
  have hnatA := ConcreteCategory.congr_hom hnat aW
  change fibreNativeToDual q b (sourceLift base.1) (sourceLift_baseQuotient base.1)
      ((fibreExtToNative q b).hom
        (stalkToFibreExt q b
          ((stalkIso regularOpen (RPositive q) b).inv
            ((restrictedRPositive q).presheaf.germ (regularCoordinateDisc j r)
              b base.2 (restrictedCoordinateSection q j r
                (coordinateHigherDirectImageSection 0 q j r a)))))) = _
  rw [hrestricted]
  rw [show coordinateHigherDirectImageSection 0 q j r =
      canonicalDerivedNeighborhoodSectionPositive
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CenterR1ResolutionModel.integralResolution 0) q
        (finiteCoordinateDisc j r) from rfl]
  rw [hsectionA]
  rw [show canonicalDerivedNeighborhoodGermPositive
      (F := TopCat.ConstantSheaf.sheaf
        (W4W1.CenterFamily.CenterSpace 0) Coeff)
      (W4W1.CenterPageEntrance.centerProjection 0)
      (W4W1.CenterRegularHigherComparison.coverProjection base.1).1
      (W4W1.CenterR1ResolutionModel.integralResolution 0) q
      (finiteCoordinateDisc j r) base.2 =
    canonicalNeighborhoodGermPositive
      (W4W1.CenterPageEntrance.centerProjection 0)
      (W4W1.CenterRegularHigherComparison.coverProjection base.1).1 Coeff
      (W4W1.CenterR1ResolutionModel.integralResolution 0) q
      (finiteCoordinateDisc j r) base.2 from rfl]
  rw [show stalkToFibreExt q
      (W4W1.CenterRegularHigherComparison.coverProjection base.1) =
      canonicalStalkToFibrePositive
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CenterRegularHigherComparison.coverProjection base.1).1 Coeff
        (W4W1.CenterR1ResolutionModel.integralResolution 0) q from rfl]
  rw [hcanonicalA]
  change fibreNativeToDual q b (sourceLift base.1) (sourceLift_baseQuotient base.1)
      ((fibreExtToNative q b).hom
        (canonicalConstantEvaluation i W hW hi hfinite Coeff (q + 1) a)) = _
  have hnorm' : canonicalConstantEvaluation i W hW hi hfinite Coeff (q + 1) a =
      qExt aW := hnorm
  rw [hnorm']
  change fibreNativeToDual q b (sourceLift base.1) (sourceLift_baseQuotient base.1)
      ((fibreExtToNative q b).hom (qExt aW)) = _
  have hnatA' : (fibreExtToNative q b).hom (qExt aW) = sNative
      ((coordinateOpenExtToNative 0 q j r).hom aW) := by
    exact hnatA
  rw [hnatA']
  simp only [coordinateRegularNativeValue, f, sNative, aW, b, i, W,
    regularFibreIntoCoordinatePreimage_eq_induced_hom]

end W4W1.CenterHigherNearbyNativeRadius
