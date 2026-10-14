/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Sheaves.SheafificationLocal
import Lib.CategoryTheory.Sites.Leray.SheafificationNeighborhoodGerm
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalizationConsequences
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
import Center.Native.RegularStalkMap

/-!
# Local constancy of the stalk comparison along sections

The stalk maps `stalkMap z : (Rᵇ f_* ℤ|_{B°})_{[z]} → Hᵇ(T⁴; ℤ)` of
`Center/Native/RegularStalkMap.lean`, applied to the germs of one section `s` over an open
`U ⊆ B°`, give a function on the lifted open `p⁻¹(U) ⊆ ℍ°`; this module proves it is **locally
constant** — the last field of `Lib`'s `PrincipalCoverLocalSystem.StalkComparisonData`.

The argument: a section of the higher direct image is, near any point, represented by a class
`a ∈ Hᵇ(f⁻¹V; ℤ)` (sheafification is locally surjective; `Lib/Topology/Sheaves/SheafificationLocal.lean`),
and at every point `y' ∈ V` the stalk-to-fibre map carries the germ of `s` to the restriction of
`a` to the fibre over `y'` (`Lib/CategoryTheory/Sites/Leray/SheafificationNeighborhoodGerm.lean`,
`canonicalStalkToFibre_neighborhoodGermPositive`).  Shrinking `V` to the image of a free
contractible disc `U₁ ∋ z`, the restriction factors as the intrinsic class of `a` on `W = f⁻¹V`
followed by the pullback along the fibre inclusion (`Lib/.../ConstantNormalizationConsequences.lean`),
and through the sheaf–singular comparison the whole stalk map at `z' ∈ U₁` is the singular pullback
along the slice `T⁴ → W`, `x ↦ [(z', x)]`, of one fixed class.  The slices at two points of `U₁`
are homotopic (`U₁` is path connected and the slices move continuously), so the values agree.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Set
open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open TopCat.Sheaf.OpenRestriction
open scoped ContinuousMap

noncomputable section

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

variable (ℓ : ℤ) (n : ℕ)

/-- The coefficient sheaf on `X_ℓ`, as the constant sheaf with coefficients `IntCoeff`. -/
abbrev CoeffSheaf : AbelianSheaf (toricCuspCap.GluedCat ℓ) :=
  TopCat.ConstantSheaf.sheaf (toricCuspCap.GluedCat ℓ) IntCoeff

/-- The normalisation of the pushed resolution to the Ext-defined cohomology presheaf. -/
abbrev normalization :=
  canonicalResolutionCohomologyNormalizationPositive (projHom ℓ) (toricCuspCap.Resolution ℓ) n

/-- The Ext-defined cohomology `H^{n+1}(f⁻¹V; ℤ)` of the preimage of an open `V` of the base. -/
abbrev ClassOver (V : Opens CompactBaseCat) : Type :=
  CategoryTheory.Sheaf.H'.{0} (CoeffSheaf ℓ) (n + 1) ((Opens.map (projHom ℓ)).obj V)

/-! ## Local representatives of sections of the higher direct image -/

/-- A section of `R^{n+1} f_* ℤ` over `O` is, near any `y ∈ O`, represented by a class
`a ∈ H^{n+1}(f⁻¹V; ℤ)`: at every point `y' ∈ V` the normalised neighbourhood germ of `a` is the
germ of the section. -/
theorem exists_localRepresentative (O : Opens CompactBaseCat)
    (s : (DirectImage ℓ n).obj.obj (op O)) {y : CompactBase} (hy : y ∈ O) :
    ∃ (V : Opens CompactBaseCat) (hVO : V ≤ O), y ∈ V ∧ ∃ a : ClassOver ℓ n V,
      ∀ (y' : CompactBase) (hy' : y' ∈ V),
        canonicalNeighborhoodGermPositive (projHom ℓ) y' IntCoeff (toricCuspCap.Resolution ℓ) n V hy' a =
          (DirectImage ℓ n).presheaf.germ O y' (hVO hy') s := by
  obtain ⟨V, hVO, t, hyV, hrep⟩ :=
    TopCat.SheafificationLocal.exists_local_representative
      (homologyPresheaf (pushedResolution (projHom ℓ) (toricCuspCap.Resolution ℓ)) (n + 1)) O
      ((higherDirectImageResolutionSheafificationIso (projHom ℓ) (CoeffSheaf ℓ)
        (toricCuspCap.Resolution ℓ) (n + 1)).hom.hom.app (op O) s) y hy
  refine ⟨V, hVO, hyV, (normalization ℓ n).hom.app (op V) t, fun y' hy' => ?_⟩
  exact derivedNeighborhoodGerm_eq_germ_of_localRepresentative (projHom ℓ) (CoeffSheaf ℓ)
    (toricCuspCap.Resolution ℓ) (n + 1) (normalization ℓ n) hVO s t hrep y' hy'

/-! ## The stalk map on a germ represented by a class -/

/-- The value of a composite in `AddCommGrpCat`. -/
theorem AddCommGrpCat_comp_apply {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) := rfl

/-- The value of a fourfold composite in `AddCommGrpCat`. -/
theorem AddCommGrpCat_comp₃_apply {A B C D E : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) (k : D ⟶ E) (x : A) : (f ≫ g ≫ h ≫ k) x = k (h (g (f x))) := rfl

/-- The stalk map through `φ`, unfolded on an element. -/
theorem stalkMapAt_apply (y : regularOpen) (φ : C(Torus 4, FibreOver ℓ y.1))
    (x : (RegularSheaf ℓ n).presheaf.stalk y) :
    stalkMapAt ℓ n y φ x =
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) (n + 1))
        ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of (FibreOver ℓ y.1))
          IntCoeff (fibreOver_locallyContractible ℓ y) n).hom
          (canonicalStalkToFibrePositive (projHom ℓ) y.1 IntCoeff (toricCuspCap.Resolution ℓ) n
            ((stalkIso regularOpen (DirectImage ℓ n) y).inv x))) :=
  AddCommGrpCat_comp₃_apply _ _ _ _ x

/-- On the germ of a section represented near `y` by `a ∈ H^{n+1}(f⁻¹V)`, the stalk map through
`φ` is the pullback along `φ` of the comparison of the evaluation of `a` on the fibre. -/
theorem stalkMapAt_germ_of_rep (y : regularOpen) (φ : C(Torus 4, FibreOver ℓ y.1))
    (U : Opens regularOpen) (hyU : y ∈ U) (s : (RegularSheaf ℓ n).obj.obj (op U))
    (V : Opens CompactBaseCat) (hyV : y.1 ∈ V) (a : ClassOver ℓ n V)
    (ha : canonicalNeighborhoodGermPositive (projHom ℓ) y.1 IntCoeff (toricCuspCap.Resolution ℓ) n
        V hyV a =
      (DirectImage ℓ n).presheaf.germ ((openImage regularOpen).obj U) y.1
        (inclusion_mem_openImage regularOpen U y hyU) s) :
    stalkMapAt ℓ n y φ ((RegularSheaf ℓ n).presheaf.germ U y hyU s) =
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) (n + 1))
        ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of (FibreOver ℓ y.1))
          IntCoeff (fibreOver_locallyContractible ℓ y) n).hom
          (cohomologyEvaluation (fibreInclusion (projHom ℓ) y.1)
            (fibreInclusion_isClosedMap _ _) (fibreInclusion_finite_fibres _ _)
            (TopCat.ConstantSheaf.pushforwardHom IntCoeff (fibreInclusion _ _))
            ((Opens.map (projHom ℓ)).obj V)
            (fibre_mem_preimage (fibreInclusion _ _) _ _ (map_fibreInclusion _ _) V hyV) (n + 1) a)) := by
  have hinv : (stalkIso regularOpen (DirectImage ℓ n) y).inv
      ((RegularSheaf ℓ n).presheaf.germ U y hyU s) =
      canonicalNeighborhoodGermPositive (projHom ℓ) y.1 IntCoeff (toricCuspCap.Resolution ℓ) n
        V hyV a := by
    rw [ha]
    exact stalkIso_inv_germ regularOpen (DirectImage ℓ n) U y hyU s
  have hev := ConcreteCategory.congr_hom
    (canonicalStalkToFibre_neighborhoodGermPositive (projHom ℓ) y.1 IntCoeff
      (toricCuspCap.Resolution ℓ) n V hyV) a
  have hev' := (AddCommGrpCat_comp_apply _ _ a).symm.trans hev
  refine (stalkMapAt_apply ℓ n y φ _).trans ?_
  refine (congrArg (fun x => (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) (n + 1))
      ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of (FibreOver ℓ y.1))
        IntCoeff (fibreOver_locallyContractible ℓ y) n).hom
        (canonicalStalkToFibrePositive (projHom ℓ) y.1 IntCoeff (toricCuspCap.Resolution ℓ) n x)))
    hinv).trans ?_
  exact congrArg (fun x => (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) (n + 1))
      ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of (FibreOver ℓ y.1))
        IntCoeff (fibreOver_locallyContractible ℓ y) n).hom x)) hev'

/-! ## The slice maps and their homotopies -/

/-- The open `[U₁] ⊆ S²` of an open `U₁ ⊆ ℍ`. -/
def imageOpen {U₁ : Set ℍ} (hU₁ : IsOpen U₁) : Opens CompactBaseCat :=
  ⟨(↑) '' (baseMk '' U₁), isOpen_coe_image_baseMk_image hU₁⟩

theorem mem_imageOpen {U₁ : Set ℍ} (hU₁ : IsOpen U₁) {z : ℍ} (hz : z ∈ U₁) :
    ((baseMk z : BaseOrbifold) : CompactBase) ∈ imageOpen hU₁ :=
  ⟨baseMk z, ⟨z, hz, rfl⟩, rfl⟩

/-- The preimage `f⁻¹[U₁] ⊆ X_ℓ`. -/
abbrev Preimage {U₁ : Set ℍ} (hU₁ : IsOpen U₁) : Opens (toricCuspCap.GluedCat ℓ) :=
  (Opens.map (projHom ℓ)).obj (imageOpen hU₁)

theorem fibreAt_mem_preimage {U₁ : Set ℍ} (hU₁ : IsOpen U₁) {z : ℍ} (hz : z ∈ U₁) (x : Torus 4) :
    fibreAt ℓ z x ∈ Preimage ℓ hU₁ := by
  change toricProjection ℓ (fibreAt ℓ z x) ∈ imageOpen hU₁
  rw [toricProjection_fibreAt]
  exact mem_imageOpen hU₁ hz

/-- The slice `T⁴ → f⁻¹[U₁]`, `x ↦ [(z, x)]`, at `z ∈ U₁`. -/
def sliceMap {U₁ : Set ℍ} (hU₁ : IsOpen U₁) (z : U₁) : C(Torus 4, Preimage ℓ hU₁) :=
  ⟨fun x => ⟨fibreAt ℓ z.1 x, fibreAt_mem_preimage ℓ hU₁ z.2 x⟩,
    (continuous_fibreAt ℓ z.1).subtype_mk _⟩

@[simp] theorem sliceMap_apply_val {U₁ : Set ℍ} (hU₁ : IsOpen U₁) (z : U₁) (x : Torus 4) :
    ((sliceMap ℓ hU₁ z x : Preimage ℓ hU₁) : ToricClosed ℓ) = fibreAt ℓ z.1 x := rfl

/-- The slice at `z` is the fibre map at `z` followed by the inclusion of the fibre into
`f⁻¹[U₁]`. -/
theorem induced_comp_fibreAtMap {U₁ : Set ℍ} (hU₁ : IsOpen U₁) (z : U₁) :
    (induced (fibreInclusion (projHom ℓ) ((baseMk z.1 : BaseOrbifold) : CompactBase))
        (Preimage ℓ hU₁) (fibre_mem_preimage (fibreInclusion _ _) _ _ (map_fibreInclusion _ _)
          (imageOpen hU₁) (mem_imageOpen hU₁ z.2))).hom.comp (fibreAtMap ℓ z.1) =
      sliceMap ℓ hU₁ z := by
  ext x
  rfl

/-- Two slices at points of a path connected `U₁` are homotopic: move the base point along a
path. -/
theorem sliceMap_homotopic {U₁ : Set ℍ} (hU₁ : IsOpen U₁) [PathConnectedSpace U₁] (z z' : U₁) :
    (sliceMap ℓ hU₁ z).Homotopic (sliceMap ℓ hU₁ z') := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined z z'
  refine ⟨{ toFun := fun p => ⟨fibreAt ℓ (γ p.1).1 p.2, fibreAt_mem_preimage ℓ hU₁ (γ p.1).2 p.2⟩
            continuous_toFun := ?_
            map_zero_left := fun x => by simp [sliceMap]
            map_one_left := fun x => by simp [sliceMap] }⟩
  apply Continuous.subtype_mk
  have : (fun p : unitInterval × Torus 4 => fibreAt ℓ (γ p.1).1 p.2) =
      fun p => closedLocalTriv ℓ Set.univ (⟨(γ p.1).1, Set.mem_univ _⟩, p.2) := by
    funext p
    rw [closedLocalTriv_eq_fibreAt]
  rw [this]
  exact (continuous_closedLocalTriv ℓ Set.univ).comp
    ((((continuous_subtype_val.comp γ.continuous).comp continuous_fst).subtype_mk _).prodMk
      continuous_snd)

/-! ## The product neighbourhood -/

/-- Over the image of a free open `U₁`, the preimage is the product `U₁ × T⁴`. -/
def preimageHomeo {U₁ : Set ℍ} (hU₁ : IsFreeOpen U₁) : Preimage ℓ hU₁.isOpen ≃ₜ U₁ × Torus 4 :=
  (Homeomorph.setCongr (Set.ext fun _ => Iff.rfl)).trans (closedLocalTrivHomeo ℓ hU₁).symm

theorem preimage_stronglyLocallyContractible {U₁ : Set ℍ} (hU₁ : IsFreeOpen U₁) :
    StronglyLocallyContractibleSpace (Preimage ℓ hU₁.isOpen) :=
  letI : StronglyLocallyContractibleSpace U₁ := hU₁.isOpen.stronglyLocallyContractibleSpace
  (preimageHomeo ℓ hU₁).isOpenEmbedding.stronglyLocallyContractibleSpace

/-! ## The fixed class and the value of the stalk maps over a free disc -/

/-- The singular class on `W₁ = f⁻¹[U₁]` carried by a class `a` on a larger `f⁻¹V`: the
sheaf–singular comparison of the intrinsic class of the restriction of `a`. -/
def fixedClass {U₁ : Set ℍ} (hU₁ : IsFreeOpen U₁) (V : Opens CompactBaseCat)
    (hV₁V : imageOpen hU₁.isOpen ≤ V) (a : ClassOver ℓ n V) :
    (AlgebraicTopology.SingularCochains.complex (Preimage ℓ hU₁.isOpen) IntCoeff).homology (n + 1) :=
  letI : StronglyLocallyContractibleSpace (Preimage ℓ hU₁.isOpen) :=
    preimage_stronglyLocallyContractible ℓ hU₁
  letI : LocallyConnectedSpace (TopCat.of (Preimage ℓ hU₁.isOpen)) :=
    inferInstanceAs (LocallyConnectedSpace (Preimage ℓ hU₁.isOpen))
  (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of (Preimage ℓ hU₁.isOpen)) IntCoeff
    StronglyLocallyContractibleSpace.locallyContractible n).hom
    (intrinsicOpenClass (Preimage ℓ hU₁.isOpen) IntCoeff (n + 1)
      ((CategoryTheory.Sheaf.cohomologyPresheaf (CoeffSheaf ℓ) (n + 1)).map
        ((Opens.map (projHom ℓ)).map (homOfLE hV₁V)).op a))

/-- Pulling back along `φ` after pulling back along `ψ` is pulling back along `ψ ∘ φ`. -/
theorem homologyMap_pullback_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (φ : C(X, Y)) (ψ : C(Y, Z)) (m : ℕ)
    (x : (AlgebraicTopology.SingularCochains.complex Z IntCoeff).homology m) :
    (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) m)
        ((HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff ψ) m) x) =
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback IntCoeff (ψ.comp φ)) m) x := by
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

set_option maxHeartbeats 1000000 in
/-- Over a free contractible disc `U₁` whose image lies in `V`, with `a` a local representative of
`s` on `V`, the stalk map at any `z' ∈ U₁` applied to the germ of `s` is the pullback of the fixed
class along the slice at `z'`. -/
theorem stalkMap_germ_eq_slice {U₁ : Set ℍ} (hU₁ : IsFreeOpen U₁)
    (U : Opens regularOpen) (s : (RegularSheaf ℓ n).obj.obj (op U))
    (V : Opens CompactBaseCat) (hVO : V ≤ (openImage regularOpen).obj U)
    (hV₁V : imageOpen hU₁.isOpen ≤ V) (a : ClassOver ℓ n V)
    (ha : ∀ (y' : CompactBase) (hy' : y' ∈ V),
      canonicalNeighborhoodGermPositive (projHom ℓ) y' IntCoeff (toricCuspCap.Resolution ℓ) n V hy' a =
        (DirectImage ℓ n).presheaf.germ ((openImage regularOpen).obj U) y' (hVO hy') s)
    (e' : PrincipalCoverLocalSystem.LiftedOpen regularMkOpen U) (hz' : e'.1.1 ∈ U₁) :
    stalkMap ℓ n e'.1 ((RegularSheaf ℓ n).presheaf.germ U (regularMkOpen e'.1) e'.2 s) =
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback IntCoeff (sliceMap ℓ hU₁.isOpen ⟨e'.1.1, hz'⟩))
        (n + 1)) (fixedClass ℓ n hU₁ V hV₁V a) := by
  have : StronglyLocallyContractibleSpace (Preimage ℓ hU₁.isOpen) :=
    preimage_stronglyLocallyContractible ℓ hU₁
  have : LocallyConnectedSpace (TopCat.of (Preimage ℓ hU₁.isOpen)) :=
    inferInstanceAs (LocallyConnectedSpace (Preimage ℓ hU₁.isOpen))
  have hy'V : (regularMkOpen e'.1).1 ∈ V := hV₁V (mem_imageOpen hU₁.isOpen hz')
  have hy'V₁ : (regularMkOpen e'.1).1 ∈ imageOpen hU₁.isOpen := mem_imageOpen hU₁.isOpen hz'
  let i := fibreInclusion (projHom ℓ) (regularMkOpen e'.1).1
  let hi := fibreInclusion_isClosedMap (projHom ℓ) (regularMkOpen e'.1).1
  let hfin := fibreInclusion_finite_fibres (projHom ℓ) (regularMkOpen e'.1).1
  let κ := TopCat.ConstantSheaf.pushforwardHom IntCoeff i
  let r₁ : (Opens.map (projHom ℓ)).obj (imageOpen hU₁.isOpen) ⟶ (Opens.map (projHom ℓ)).obj V :=
    (Opens.map (projHom ℓ)).map (homOfLE hV₁V)
  let a₁ : ClassOver ℓ n (imageOpen hU₁.isOpen) :=
    (CategoryTheory.Sheaf.cohomologyPresheaf (CoeffSheaf ℓ) (n + 1)).map r₁.op a
  have hW₁ : ∀ t, i t ∈ Preimage ℓ hU₁.isOpen :=
    fibre_mem_preimage i (projHom ℓ) _ (map_fibreInclusion _ _) (imageOpen hU₁.isOpen) hy'V₁
  -- step 1: the stalk map on the germ is the pullback of the evaluation of `a`
  have h1 := stalkMapAt_germ_of_rep ℓ n (regularMkOpen e'.1) (fibreAtMap ℓ e'.1.1) U e'.2 s V hy'V a
    (ha _ hy'V)
  -- step 2: restrict the evaluation to `W₁`
  have h2 : cohomologyEvaluation i hi hfin κ ((Opens.map (projHom ℓ)).obj V)
      (fibre_mem_preimage i _ _ (map_fibreInclusion _ _) V hy'V) (n + 1) a =
      cohomologyEvaluation i hi hfin κ ((Opens.map (projHom ℓ)).obj (imageOpen hU₁.isOpen)) hW₁ (n + 1) a₁ :=
    (cohomologyEvaluation_restrict i hi hfin κ r₁ hW₁ _ (n + 1) a).symm
  -- step 3: the evaluation on `W₁` is the pullback of the intrinsic class
  have h3 : cohomologyEvaluation i hi hfin κ ((Opens.map (projHom ℓ)).obj (imageOpen hU₁.isOpen))
      hW₁ (n + 1) a₁ =
      TopCat.ConstantSheafCohomology.pullback (induced i (Preimage ℓ hU₁.isOpen) hW₁)
        (induced_isClosedMap i _ hW₁ hi) (induced_finite_fibres i _ hW₁ hfin) IntCoeff (n + 1)
        (intrinsicOpenClass (Preimage ℓ hU₁.isOpen) IntCoeff (n + 1) a₁) :=
    canonicalConstantEvaluation_eq_intrinsicConstantPullback i (Preimage ℓ hU₁.isOpen) hW₁ hi hfin
      IntCoeff (n + 1) a₁
  -- step 4: naturality of the sheaf–singular comparison along the fibre inclusion
  have h4 : (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
        (TopCat.of (FibreOver ℓ (regularMkOpen e'.1).1)) IntCoeff
        (fibreOver_locallyContractible ℓ (regularMkOpen e'.1)) n).hom
        (TopCat.ConstantSheafCohomology.pullback (induced i (Preimage ℓ hU₁.isOpen) hW₁)
          (induced_isClosedMap i _ hW₁ hi) (induced_finite_fibres i _ hW₁ hfin) IntCoeff (n + 1)
          (intrinsicOpenClass (Preimage ℓ hU₁.isOpen) IntCoeff (n + 1) a₁)) =
      (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff
        (induced i (Preimage ℓ hU₁.isOpen) hW₁).hom) (n + 1))
        ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
          (TopCat.of (Preimage ℓ hU₁.isOpen)) IntCoeff
          StronglyLocallyContractibleSpace.locallyContractible n).hom
          (intrinsicOpenClass (Preimage ℓ hU₁.isOpen) IntCoeff (n + 1) a₁)) := by
    have hnat := ConcreteCategory.congr_hom
      (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality
        (induced i (Preimage ℓ hU₁.isOpen) hW₁) (induced_isClosedMap i _ hW₁ hi)
        (induced_finite_fibres i _ hW₁ hfin) IntCoeff
        (fibreOver_locallyContractible ℓ (regularMkOpen e'.1))
        StronglyLocallyContractibleSpace.locallyContractible n)
      (intrinsicOpenClass (Preimage ℓ hU₁.isOpen) IntCoeff (n + 1) a₁)
    exact hnat
  -- assemble
  refine h1.trans ?_
  refine (congrArg (fun x => (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff (fibreAtMap ℓ e'.1.1)) (n + 1))
      ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
        (TopCat.of (FibreOver ℓ (regularMkOpen e'.1).1)) IntCoeff
        (fibreOver_locallyContractible ℓ (regularMkOpen e'.1)) n).hom x)) h2).trans ?_
  refine (congrArg (fun x => (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff (fibreAtMap ℓ e'.1.1)) (n + 1))
      ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
        (TopCat.of (FibreOver ℓ (regularMkOpen e'.1).1)) IntCoeff
        (fibreOver_locallyContractible ℓ (regularMkOpen e'.1)) n).hom x)) h3).trans ?_
  refine (congrArg (fun x => (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff (fibreAtMap ℓ e'.1.1)) (n + 1)) x) h4).trans ?_
  refine (homologyMap_pullback_comp (fibreAtMap ℓ e'.1.1) (induced i (Preimage ℓ hU₁.isOpen) hW₁).hom
    (n + 1) _).trans ?_
  exact congrArg (fun ψ => (HomologicalComplex.homologyMap
    (AlgebraicTopology.SingularCochains.pullback IntCoeff ψ) (n + 1))
    (fixedClass ℓ n hU₁ V hV₁V a)) (induced_comp_fibreAtMap ℓ hU₁.isOpen ⟨e'.1.1, hz'⟩)

/-! ## Local constancy -/

/-- **The stalk maps are locally constant along sections** (the field `section_isLocallyConstant`
of the comparison data): the function `e ↦ stalkMap e (germ s)` on the lifted open `p⁻¹(U)` is
locally constant. -/
theorem stalkMap_germ_isLocallyConstant (U : Opens regularOpen)
    (s : (RegularSheaf ℓ n).obj.obj (op U)) :
    IsLocallyConstant fun e : PrincipalCoverLocalSystem.LiftedOpen regularMkOpen U =>
      stalkMap ℓ n e.1 ((RegularSheaf ℓ n).presheaf.germ U (regularMkOpen e.1) e.2 s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro e
  -- a local representative `a ∈ H^{n+1}(f⁻¹V)` of `s` near `[e]`
  obtain ⟨V, hVO, hyV, a, ha⟩ := exists_localRepresentative ℓ n ((openImage regularOpen).obj U) s
    (inclusion_mem_openImage regularOpen U (regularMkOpen e.1) e.2)
  -- a free contractible disc `U₁ ∋ e` whose image lies in `V`
  have hcont : Continuous fun w : ℍ => ((baseMk w : BaseOrbifold) : CompactBase) :=
    OnePoint.continuous_coe.comp continuous_baseMk
  have hO : IsOpen ((fun w : ℍ => ((baseMk w : BaseOrbifold) : CompactBase)) ⁻¹' (V : Set CompactBase)) :=
    V.isOpen.preimage hcont
  obtain ⟨U₀, hU₀, hzU₀, hU₀O⟩ := exists_isFreeOpen_subset e.1.2 (hO.mem_nhds hyV)
  obtain ⟨r, hr, hdisc⟩ := exists_disc_subset hU₀.isOpen hzU₀
  have hr'pos : 0 < min r e.1.1.im := lt_min hr e.1.1.im_pos
  have hr'im : min r e.1.1.im ≤ e.1.1.im := min_le_right _ _
  have hU₁sub : disc e.1.1 (min r e.1.1.im) ⊆ U₀ := (disc_mono e.1.1 (min_le_left _ _)).trans hdisc
  have hU₁ : IsFreeOpen (disc e.1.1 (min r e.1.1.im)) := hU₀.mono (isOpen_disc _ _) hU₁sub
  have hzU₁ : e.1.1 ∈ disc e.1.1 (min r e.1.1.im) := mem_disc_self e.1.1 hr'pos
  have : ContractibleSpace (disc e.1.1 (min r e.1.1.im)) := contractibleSpace_disc e.1.1 hr'pos hr'im
  have hV₁V : imageOpen hU₁.isOpen ≤ V := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hU₀O (hU₁sub hw)
  refine ⟨{e' | e'.1.1 ∈ disc e.1.1 (min r e.1.1.im)}, ?_, hzU₁, fun e' hz' => ?_⟩
  · exact hU₁.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  · rw [stalkMap_germ_eq_slice ℓ n hU₁ U s V hVO hV₁V a ha e' hz',
      stalkMap_germ_eq_slice ℓ n hU₁ U s V hVO hV₁V a ha e hzU₁]
    have := AlgebraicTopology.SingularCochains.homologyMap_eq_of_homotopy IntCoeff
      (Classical.choice (sliceMap_homotopic ℓ hU₁.isOpen ⟨e'.1.1, hz'⟩ ⟨e.1.1, hzU₁⟩)) (n + 1)
    rw [this]

end Center.Native

end
