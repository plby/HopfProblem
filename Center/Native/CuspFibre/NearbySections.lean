/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.NearbyChart
import Center.Native.CuspFibre.IntegralSpecialization
import Lib.Geometry.Toric.A2.NearbyUnit

/-!
# Sections of the native higher direct images over the punctured cusp disc

Through the chart of the native family over the punctured disc of radius `1/2` by the model
family (`cuspChart`), every sector `O` of that disc has a native image over which the native
family is the product of the sector with the four-torus.  The stalk of `Rᵇf_{ℓ*}ℤ` at the image
of a point of the sector is evaluated on the fibre torus through the sector marking
(`nativeSectorEvaluation`), an isomorphism; the pullback of a class of the torus along the
projection of the trivialization is a section over the image of the sector whose germs all
evaluate to the class (`nativeSectorSection`).  Hence the values of a section on a connected
sector are constant, and on overlaps of sectors whose arguments differ by `k` they differ by the
circuit matrix.  Covering the punctured disc by the two slit discs identifies the sections of
`Rᵇf_{ℓ*}ℤ` over the image of the punctured disc of radius `ε < 1/2` with the fixed lattice
`(∧ᵇV)^{T₀}` by evaluation at any positive real point (`nativePuncturedCoordinates`,
`nativePuncturedCoordinates_evaluation`), compatibly with restriction.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open _root_.Geometry.Toric.A2 (Sector Hco Hpull Zcoeff sectorFibreHomeo sectorProjection
  sectorCap sectorCofinalRetractions cap_open_locallyContractible canonicalFibreEvaluation
  canonicalFibreEvaluation_isIso singularSection canonicalFibreEvaluation_singularSection
  circuitMatrix Hpull_comp_apply sectorProjection_fibre)
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] nativeModelHypotheses HasDerivedCategory.standard

/-! ### Native sectors -/

/-- The point of the punctured disc of a point of a sector inside it. -/
abbrev sectorPoint (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) : cuspDomain :=
  ⟨t, hO t.2⟩

/-- The point of the compactified base over a point of a sector. -/
abbrev sectorBase (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    CompactBaseCat :=
  (cuspChart ℓ).base (sectorPoint O hO t)

/-- The fibre of the native family over the image of a point of a sector, marked by the sector
marking. -/
def nativeSectorFibreHomeo (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    _root_.Geometry.Toric.A2.F ≃ₜ Fibre (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t) :=
  (sectorFibreHomeo O t).trans ((cuspChart ℓ).fibreHomeo (sectorPoint O hO t))

theorem nativeSectorCofinal (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    _root_.Geometry.Toric.A2.CofinalRetractions (toricCuspCap.projectionHom ℓ)
      (sectorBase ℓ O hO t) :=
  (cuspChart ℓ).cofinalRetractions (sectorPoint O hO t) (sectorCofinalRetractions O t)

/-- The stalk of `Rⁿf_{ℓ*}ℤ` at the image of a point of a sector evaluated on the fibre torus. -/
def nativeSectorEvaluation (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain)
    (n : ℕ) :
    TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj (sectorBase ℓ O hO t) ⟶ Hco _root_.Geometry.Toric.A2.F n :=
  canonicalFibreEvaluation (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t)
    (toricCuspCap.Resolution ℓ) (nativeSectorCofinal ℓ O hO t) n ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
      (nativeSectorFibreHomeo ℓ O hO t).toHomotopyEquiv n).hom

instance nativeSectorEvaluation_isIso (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (t : O.domain) (n : ℕ) : IsIso (nativeSectorEvaluation ℓ O hO t n) := by
  have := canonicalFibreEvaluation_isIso (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t)
    (toricCuspCap.Resolution ℓ) (nativeSectorCofinal ℓ O hO t) n
  unfold nativeSectorEvaluation
  infer_instance

theorem nativeSectorEvaluation_injective (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (t : O.domain) (n : ℕ) : Function.Injective (nativeSectorEvaluation ℓ O hO t n).hom :=
  (ConcreteCategory.bijective_of_isIso (nativeSectorEvaluation ℓ O hO t n)).1

/-- The image of a sector in the compactified base. -/
abbrev nativeSectorOpen (ℓ : ℤ) (O : Sector) : Opens CompactBaseCat := (cuspChart ℓ).image O.domain

theorem sectorBase_mem (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    sectorBase ℓ O hO t ∈ nativeSectorOpen ℓ O :=
  (cuspChart ℓ).base_mem_image (sectorPoint O hO t) t.2

instance nativeImage_metric (ℓ : ℤ) (V : Opens (TopCat.of ℂ)) :
    MetrizableSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj ((cuspChart ℓ).image V)) :=
  (cuspChart ℓ).image_metrizable V

theorem nativeSectorPreimage_lc (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) :
    LocallyContractibleSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O)) :=
  _root_.Geometry.Toric.A2.locallyContractibleSpace_of_homeomorph
    ((cuspChart ℓ).preimageHomeo O.domain hO) (cap_open_locallyContractible _ (sectorCap O).isOpen)

/-- The class on the native preimage of a sector of a class of the fibre torus, pulled back along
the projection of the trivialization. -/
def nativeSectorClass (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ) :
    Hco _root_.Geometry.Toric.A2.F n →+
      Hco ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O)) n :=
  Hpull ((sectorProjection O).comp
    ⟨((cuspChart ℓ).preimageHomeo O.domain hO).symm, ((cuspChart ℓ).preimageHomeo O.domain hO).symm.continuous⟩) n

/-- The section of `Rⁿf_{ℓ*}ℤ` over the image of a sector represented by a class of the fibre
torus. -/
def nativeSectorSection (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    (v : Hco _root_.Geometry.Toric.A2.F n) :
    (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativeSectorOpen ℓ O)) :=
  singularSection (toricCuspCap.projectionHom ℓ) (toricCuspCap.Resolution ℓ) n
    (nativeSectorOpen ℓ O) (nativeSectorPreimage_lc ℓ O hO) (nativeSectorClass ℓ O hO n v)

/-- The projection of the trivialization restricted to the marked fibre is the marking. -/
theorem nativeSectorProjection_fibre (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (t : O.domain) :
    ((sectorProjection O).comp ⟨((cuspChart ℓ).preimageHomeo O.domain hO).symm, ((cuspChart ℓ).preimageHomeo O.domain hO).symm.continuous⟩).comp
      ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t))
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (sectorBase_mem ℓ O hO t))).hom.comp
        (nativeSectorFibreHomeo ℓ O hO t).toHomotopyEquiv.toFun) =
      ContinuousMap.id _root_.Geometry.Toric.A2.F := by
  refine ContinuousMap.ext fun x => ?_
  have h := (cuspChart ℓ).preimageHomeo_induced O.domain hO (sectorPoint O hO t) t.2
    (sectorFibreHomeo O t x)
  have h' : ((cuspChart ℓ).preimageHomeo O.domain hO).symm
      ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t))
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (sectorBase_mem ℓ O hO t))).hom
          (nativeSectorFibreHomeo ℓ O hO t x)) =
      (induced (fibreInclusion (TopCat.ofHom _root_.Geometry.Toric.A2.q) (t : ℂ))
        ((Opens.map (TopCat.ofHom _root_.Geometry.Toric.A2.q)).obj O.domain)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ t.2)).hom (sectorFibreHomeo O t x) := by
    rw [Homeomorph.symm_apply_eq]
    exact h.symm
  have hp := congrArg (fun g => g x) (sectorProjection_fibre O t)
  exact (congrArg (sectorProjection O) h').trans hp

/-- The evaluation of the germ of `nativeSectorSection` at the image of every point of the sector
is the class. -/
theorem nativeSectorEvaluation_section (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    (v : Hco _root_.Geometry.Toric.A2.F n) (t : O.domain) :
    (nativeSectorEvaluation ℓ O hO t n).hom
      ((nativeDirectImage ℓ n).presheaf.germ (nativeSectorOpen ℓ O) (sectorBase ℓ O hO t)
        (sectorBase_mem ℓ O hO t) (nativeSectorSection ℓ O hO n v)) = v := by
  unfold nativeSectorEvaluation nativeSectorSection
  rw [CategoryTheory.comp_apply]
  erw [canonicalFibreEvaluation_singularSection (toricCuspCap.projectionHom ℓ)
    (sectorBase ℓ O hO t) (toricCuspCap.Resolution ℓ) (nativeSectorCofinal ℓ O hO t) n
    (nativeSectorOpen ℓ O) (sectorBase_mem ℓ O hO t) (nativeSectorPreimage_lc ℓ O hO)]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change Hpull _ n (Hpull _ n (nativeSectorClass ℓ O hO n v)) = v
  unfold nativeSectorClass
  rw [Hpull_comp_apply, Hpull_comp_apply]
  refine (congrArg (fun g => Hpull g n v) (nativeSectorProjection_fibre ℓ O hO t)).trans ?_
  change (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff
    (ContinuousMap.id _)) n).hom v = v
  rw [AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
  rfl

end Center.Native.CuspFibre
