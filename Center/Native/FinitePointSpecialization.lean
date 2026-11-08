/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointCharts
import Center.Native.FinitePointWang
import Lib.Topology.Sheaves.ConstantCohomologyNaturality
import Lib.Topology.Sheaves.EquivariantSliceComparison

/-!
# The higher direct images at the two finite cone points

For the projection `f = f_ℓ : X_ℓ → S²` and a cone point `bᵢ = [pᵢ]` of the compactified base:

* the stalk `(Rʳf_*ℤ)_{bᵢ}` is the cohomology of the central fibre `f⁻¹(bᵢ) ≅ Sᵢ = T⁴/Cᵢ`
  (`epsilon`): over the image of every precisely invariant disc about `pᵢ` the inclusion of the
  central fibre into the preimage is a homotopy equivalence, so the restriction to the fibre is
  bijective there (`cofinal_evaluation`) and the cofinal lift-and-kill criterion applies
  (`positive_evaluation_isIso`, `zero_evaluation_isIso`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native TopologicalSpace Opposite
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts SingularIntegralCohomology
open CategoryTheory.Sheaf.Leray CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open AlgebraicTopology
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open scoped ContinuousMap

namespace Center.Native.FinitePoint.Specialization

/-! ## The stalks at the cone points -/

/-- The higher direct image `Rʳf_*ℤ` on the compactified base. -/
abbrev directImage (ℓ : ℤ) (r : ℕ) : TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat :=
  higherDirectImageSheaf (toricCuspCap.projectionHom ℓ) (toricCuspCap.Coefficients ℓ) r

/-- The stalk `(Rʳf_*ℤ)_{bᵢ}` at the cone point `bᵢ`. -/
abbrev Stalk (ℓ : ℤ) (i : Fin 2) (r : ℕ) : AddCommGrpCat.{0} :=
  TopCat.Presheaf.stalk (directImage ℓ r).obj (basePoint i)

/-- The inclusion of the central fibre into the preimage of a disc is a homotopy equivalence,
with homotopy inverse the retraction `[(z, x)] ↦ [x]`. -/
def fibreHomotopyEquiv (ℓ : ℤ) (i : Fin 2) (d : Radius i) :
    Neighborhood ℓ i d ≃ₕ Charts.Fibre ℓ i where
  toFun := retraction ℓ i d
  invFun := fibreInclusion ℓ i d
  left_inv := ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun p => contraction ℓ i d (p.1, p.2)
       continuous_toFun := (contraction ℓ i d).continuous
       map_zero_left := fun x => contraction_zero ℓ i d x
       map_one_left := fun x => contraction_one ℓ i d x }⟩
  right_inv := by
    rw [retraction_inclusion]


/-- Over the image of a precisely invariant disc, the restriction from the cohomology of the
preimage to the cohomology of the central fibre is an isomorphism in every degree. -/
theorem neighborhoodEvaluation_isIso (ℓ : ℤ) (i : Fin 2) (d : Radius i) (r : ℕ) :
    IsIso (ConstantCohomologyNaturality.neighborhoodEvaluation
      (toricCuspCap.projectionHom ℓ) (basePoint i) IntCoeff r (baseDisc i d) (baseDisc_center i d)) := by
  have hW : LocallyContractibleSpace
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (baseDisc i d)) :=
    neighborhood_locallyContractible ℓ i d
  have key := ConstantCohomologyNaturality.comparison_naturality
    (ConstantCohomologyNaturality.fibreIntoPreimage (toricCuspCap.projectionHom ℓ) (basePoint i)
      (baseDisc i d) (baseDisc_center i d)) IntCoeff (fibre_locallyContractible ℓ i) hW r
  have hsing : IsIso (HomologicalComplex.homologyMap (SingularCochains.pullback IntCoeff
      (ConstantCohomologyNaturality.fibreIntoPreimage (toricCuspCap.projectionHom ℓ) (basePoint i)
        (baseDisc i d) (baseDisc_center i d)).hom) r) :=
    inferInstanceAs (IsIso (SingularCochains.homotopyEquivCohomologyIso IntCoeff
      (fibreHomotopyEquiv ℓ i d) r).inv)
  have h : ConstantCohomologyNaturality.neighborhoodEvaluation
      (toricCuspCap.projectionHom ℓ) (basePoint i) IntCoeff r (baseDisc i d) (baseDisc_center i d) =
      (ConstantCohomologyNaturality.comparison _ IntCoeff hW r).hom ≫
        HomologicalComplex.homologyMap (SingularCochains.pullback IntCoeff
          (ConstantCohomologyNaturality.fibreIntoPreimage (toricCuspCap.projectionHom ℓ) (basePoint i)
            (baseDisc i d) (baseDisc_center i d)).hom) r ≫
        (ConstantCohomologyNaturality.comparison _ IntCoeff (fibre_locallyContractible ℓ i) r).inv := by
    rw [← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  rw [h]
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hsing (Iso.isIso_inv _))

/-- **Cofinal fibre evaluation at a cone point**: every neighbourhood of `bᵢ` contains the image
of a precisely invariant disc, over which the restriction to the central fibre is bijective. -/
theorem cofinal_evaluation (ℓ : ℤ) (i : Fin 2) (r : ℕ) (U : Opens CompactBaseCat) (hp : basePoint i ∈ U) :
    ∃ V : Opens CompactBaseCat, ∃ hVU : V ≤ U, ∃ hpV : basePoint i ∈ V,
      Function.Bijective (ConstantCohomologyNaturality.neighborhoodEvaluation
        (toricCuspCap.projectionHom ℓ) (basePoint i) IntCoeff r V hpV) := by
  obtain ⟨d, hd⟩ := radius_cofinal i U hp
  refine ⟨baseDisc i d, hd, baseDisc_center i d, ?_⟩
  have := neighborhoodEvaluation_isIso ℓ i d r
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

/-- The canonical evaluation `(Rʳf_*ℤ)_{bᵢ} → Hʳ(f⁻¹(bᵢ))` is an isomorphism in every degree. -/
theorem canonicalEvaluation_isIso (ℓ : ℤ) (i : Fin 2) (r : ℕ) :
    IsIso (ConstantCohomologyNaturality.canonicalEvaluation (toricCuspCap.projectionHom ℓ)
      (basePoint i) IntCoeff (toricCuspCap.Resolution ℓ) r) := by
  have := ConstantCohomologyNaturality.cofinalEvaluation_isIso _ _ _
    (ConstantCohomologyNaturality.evaluationData (toricCuspCap.projectionHom ℓ) (basePoint i)
      IntCoeff r) (fun U hU => cofinal_evaluation ℓ i r U hU)
  unfold ConstantCohomologyNaturality.canonicalEvaluation
  infer_instance

/-- The positive-degree canonical stalk-to-fibre map at `bᵢ` is an isomorphism. -/
theorem positive_evaluation_isIso (ℓ : ℤ) (i : Fin 2) (n : ℕ) :
    IsIso (canonicalStalkToFibrePositive (toricCuspCap.projectionHom ℓ) (basePoint i) IntCoeff (toricCuspCap.Resolution ℓ) n) := by
  rw [← ConstantCohomologyNaturality.canonicalEvaluation_positive]
  exact canonicalEvaluation_isIso ℓ i (n + 1)

/-- The degree-zero canonical evaluation at `bᵢ` is an isomorphism. -/
theorem zero_evaluation_isIso (ℓ : ℤ) (i : Fin 2) :
    IsIso (ConstantCohomologyNaturality.canonicalEvaluation (toricCuspCap.projectionHom ℓ) (basePoint i) IntCoeff (toricCuspCap.Resolution ℓ) 0) :=
  canonicalEvaluation_isIso ℓ i 0

/-! ## The marked stalk isomorphism -/

/-- The coefficient group `ULift ℤ` of the Leray page is the integers. -/
def integerCoefficients : IntCoeff ≅ AddCommGrpCat.of ℤ :=
  { hom := AddCommGrpCat.ofHom { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl },
    inv := AddCommGrpCat.ofHom { toFun := ULift.up, map_zero' := rfl, map_add' := fun _ _ => rfl },
    hom_inv_id := by ext x; rfl, inv_hom_id := by ext x; rfl }

/-- Changing the coefficients along an isomorphism and back is the identity on cochains. -/
theorem coefficientMap_comp_symm (X : TopCat.{0}) {A B : AddCommGrpCat.{0}} (e : A ≅ B) :
    ConstantCohomologyNaturality.coefficientMap X e ≫
      ConstantCohomologyNaturality.coefficientMap X e.symm = 𝟙 _ := by
  ext n c
  apply AddMonoidHom.ext
  intro z
  change e.inv (e.hom ((show SingularCochains.Cochains X A n from c) z)) =
    (show SingularCochains.Cochains X A n from c) z
  exact ConcreteCategory.congr_hom e.hom_inv_id _

/-- The isomorphism of cochain complexes induced by an isomorphism of coefficient groups. -/
def coefficientIso (X : TopCat.{0}) {A B : AddCommGrpCat.{0}} (e : A ≅ B) :
    SingularCochains.complex X A ≅ SingularCochains.complex X B where
  hom := ConstantCohomologyNaturality.coefficientMap X e
  inv := ConstantCohomologyNaturality.coefficientMap X e.symm
  hom_inv_id := coefficientMap_comp_symm X e
  inv_hom_id := coefficientMap_comp_symm X e.symm

/-- Singular cohomology with coefficients `ULift ℤ` is integral singular cohomology. -/
def integerCohomology (X : TopCat.{0}) (r : ℕ) : (SingularCochains.complex X IntCoeff).homology r ≃+ Coh X r :=
  (HomologicalComplex.homologyMapIso (coefficientIso X integerCoefficients) r).addCommGroupIsoToAddEquiv

theorem integerCohomology_apply (X : TopCat.{0}) (r : ℕ) (x : (SingularCochains.complex X IntCoeff).homology r) :
    integerCohomology X r x = HomologicalComplex.homologyMap (ConstantCohomologyNaturality.coefficientMap X integerCoefficients) r x :=
  rfl

/-- The coefficient change commutes with the pullback of cochains. -/
theorem pullback_comp_coefficientMap {X Y : TopCat.{0}} (f : X ⟶ Y) {A B : AddCommGrpCat.{0}} (e : A ≅ B) :
    SingularCochains.pullback A f.hom ≫ ConstantCohomologyNaturality.coefficientMap X e =
      ConstantCohomologyNaturality.coefficientMap Y e ≫ SingularCochains.pullback B f.hom := by
  ext n c
  apply AddMonoidHom.ext
  intro z
  rfl

/-- The identification with integral cohomology is natural for pullbacks. -/
theorem pullback_integerCohomology {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (x : (SingularCochains.complex Y IntCoeff).homology r) :
    pullback f r (integerCohomology Y r x) =
      integerCohomology X r (HomologicalComplex.homologyMap (SingularCochains.pullback IntCoeff f.hom) r x) := by
  change (HomologicalComplex.homologyMap (ConstantCohomologyNaturality.coefficientMap Y integerCoefficients) r ≫
      HomologicalComplex.homologyMap (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) r) x =
    (HomologicalComplex.homologyMap (SingularCochains.pullback IntCoeff f.hom) r ≫
      HomologicalComplex.homologyMap (ConstantCohomologyNaturality.coefficientMap X integerCoefficients) r) x
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    pullback_comp_coefficientMap]

/-- Pullback along a homeomorphism, as an equivalence of integral cohomology groups. -/
def homeomorphCohomology {X Y : TopCat.{0}} (e : X ≃ₜ Y) (r : ℕ) : Coh Y r ≃ₗ[ℤ] Coh X r :=
  LinearEquiv.ofLinearMap (pullback (TopCat.ofHom (e : C(X, Y))) r) (pullback (TopCat.ofHom (e.symm : C(Y, X))) r)
    (by
      have h : TopCat.ofHom (e : C(X, Y)) ≫ TopCat.ofHom (e.symm : C(Y, X)) = 𝟙 X := by
        ext x
        exact e.symm_apply_apply x
      rw [← pullback_comp, h, pullback_id])
    (by
      have h : TopCat.ofHom (e.symm : C(Y, X)) ≫ TopCat.ofHom (e : C(X, Y)) = 𝟙 Y := by
        ext y
        exact e.apply_symm_apply y
      rw [← pullback_comp, h, pullback_id])

/-- **The marked exceptional stalk** `ε : (Rʳf_*ℤ)_{bᵢ} ≃ Hʳ(Sᵢ; ℤ)`: the canonical evaluation on
the central fibre, the sheaf–singular comparison on the fibre, and the pullback along the fibre
homeomorphism `Sᵢ ≃ f⁻¹(bᵢ)`. -/
def epsilon (ℓ : ℤ) (i : Fin 2) (r : ℕ) : Stalk ℓ i r ≃+ Coh (TopCat.of (Space i)) r :=
  letI := canonicalEvaluation_isIso ℓ i r
  let ev := asIso (ConstantCohomologyNaturality.canonicalEvaluation (toricCuspCap.projectionHom ℓ)
    (basePoint i) IntCoeff (toricCuspCap.Resolution ℓ) r)
  let cmp := ConstantCohomologyNaturality.comparison
    (TopCat.of (Center.Native.FinitePoint.Charts.Fibre ℓ i)) IntCoeff (fibre_locallyContractible ℓ i) r
  ((ev ≪≫ cmp).addCommGroupIsoToAddEquiv.trans
    (integerCohomology (TopCat.of (Center.Native.FinitePoint.Charts.Fibre ℓ i)) r)).trans
    (homeomorphCohomology (X := TopCat.of (Space i))
      (Y := TopCat.of (Center.Native.FinitePoint.Charts.Fibre ℓ i)) (fibreHomeo ℓ i) r).toAddEquiv

theorem epsilon_apply (ℓ : ℤ) (i : Fin 2) (r : ℕ) (x : Stalk ℓ i r) :
    epsilon ℓ i r x = pullback (TopCat.ofHom (fibreHomeo ℓ i : C(Space i,Center.Native.FinitePoint.Charts.Fibre ℓ i))) r
      (integerCohomology (TopCat.of (Center.Native.FinitePoint.Charts.Fibre ℓ i)) r
        ((ConstantCohomologyNaturality.comparison (TopCat.of (Center.Native.FinitePoint.Charts.Fibre ℓ i)) IntCoeff (fibre_locallyContractible ℓ i) r).hom
          (ConstantCohomologyNaturality.canonicalEvaluation (toricCuspCap.projectionHom ℓ) (basePoint i) IntCoeff (toricCuspCap.Resolution ℓ) r x))) :=
  rfl

end Center.Native.FinitePoint.Specialization
