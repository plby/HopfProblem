/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalSingular
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Topology.Homotopy.CofinalRetraction

/-!
# Higher direct images over an identified piece of the base

A singular class on the preimage `f⁻¹V` of an open `V` with metrizable locally contractible
preimage represents a section of `Rⁿf_*ℤ` over `V` (`singularSection`); its germ at a point is the
singular germ of the class, so the canonical stalk evaluation sends it to the restriction of the
class to the fibre (`canonicalFibreEvaluation_singularSection`).

A `BaseChart` of `f'` by `f` identifies the preimage under `f` of an open `D` of the base of `f`
with the preimage under `f'` of the image of an open embedding `φ : D → Y'`, over `φ`.  It
identifies the preimages of the opens `V ⊆ D` with the preimages of their images
(`BaseChart.preimageHomeo`) and the fibres over `d` and `φ d` (`BaseChart.fibreHomeo`),
compatibly with the inclusions of the fibres, and carries cofinal retractions onto the fibre over
`d` to cofinal retractions onto the fibre over `φ d` (`BaseChart.cofinalRetractions`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] HasDerivedCategory.standard

/-! ### Sections represented by singular classes -/

/-- The section of `Rⁿf_*ℤ` over `V` represented by a singular class on `f⁻¹V`. -/
def singularSection {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ) (V : Opens Y)
    [MetrizableSpace ((Opens.map f).obj V)] (hLC : LocallyContractibleSpace ((Opens.map f).obj V)) :
    Hco ((Opens.map f).obj V) n →+
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
        (TopCat.ConstantSheaf.sheaf X Zcoeff) n).obj.obj (Opposite.op V) :=
  (derivedNeighborhoodSection f I n (allDegreeNormalization f I n) V).hom.comp
    (singularOpenComparison ((Opens.map f).obj V) hLC n).symm.toAddMonoidHom

/-- The germ of a section represented by a singular class is its singular germ. -/
theorem germ_singularSection {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ) (V : Opens Y)
    [MetrizableSpace ((Opens.map f).obj V)] (hLC : LocallyContractibleSpace ((Opens.map f).obj V))
    (p : Y) (hp : p ∈ V) (a : Hco ((Opens.map f).obj V) n) :
    (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
        (TopCat.ConstantSheaf.sheaf X Zcoeff) n).presheaf.germ V p hp
        (singularSection f I n V hLC a) =
      cofinalSingularGerm f p I n V hp hLC a :=
  derivedNeighborhoodSection_germ f p I n (allDegreeNormalization f I n) V hp _

/-- The canonical stalk evaluation of the germ of a section represented by a singular class is
the restriction of the class to the fibre. -/
theorem canonicalFibreEvaluation_singularSection {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
    (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
    (H : CofinalRetractions f p) (n : ℕ) (V : Opens Y) (hp : p ∈ V)
    [MetrizableSpace ((Opens.map f).obj V)] (hLC : LocallyContractibleSpace ((Opens.map f).obj V))
    (a : Hco ((Opens.map f).obj V) n) :
    (canonicalFibreEvaluation f p I H n).hom
        ((CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
          (TopCat.ConstantSheaf.sheaf X Zcoeff) n).presheaf.germ V p hp
          (singularSection f I n V hLC a)) =
      Hpull (induced (fibreInclusion f p) ((Opens.map f).obj V)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hp)).hom n a := by
  rw [germ_singularSection]
  exact canonicalFibreEvaluation_singular_germ f p I H n V hp hLC a

/-- The marked canonical evaluation at a point depends only on the point: transporting the
marking along an equality of points does not change the evaluation of a germ. -/
theorem canonicalFibreEvaluation_point_congr {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
    (f : X ⟶ Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) {T : Type}
    [TopologicalSpace T] {y y' : Y} (h : y = y') (H : CofinalRetractions f y)
    (H' : CofinalRetractions f y') (e : T ≃ₜ Fibre f y) (n : ℕ) (U : Opens Y) (hy : y ∈ U)
    (hy' : y' ∈ U)
    (s : (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.sheaf X Zcoeff) n).obj.obj (Opposite.op U)) :
    (canonicalFibreEvaluation f y' I H' n ≫
      (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
        (e.trans (Homeomorph.setCongr (by rw [h]))).toHomotopyEquiv n).hom).hom
        ((CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
          (TopCat.ConstantSheaf.sheaf X Zcoeff) n).presheaf.germ U y' hy' s) =
    (canonicalFibreEvaluation f y I H n ≫
      (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
        e.toHomotopyEquiv n).hom).hom
        ((CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
          (TopCat.ConstantSheaf.sheaf X Zcoeff) n).presheaf.germ U y hy s) := by
  subst h
  have he : (e.trans (Homeomorph.setCongr rfl)).toHomotopyEquiv.toFun = e.toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun _ => rfl
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom,
    AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom, he]

/-! ### Charts of the base -/

/-- An identification of `f` over an open `D` of its base with `f'` over the image of an open
embedding `φ : D → Y'`. -/
structure BaseChart {X Y X' Y' : TopCat.{0}} (f : X ⟶ Y) (f' : X' ⟶ Y') where
  /-- The open of the base of `f`. -/
  domain : Opens Y
  /-- The open embedding of the domain into the base of `f'`. -/
  base : domain → Y'
  base_isOpenEmbedding : IsOpenEmbedding base
  /-- The identification of the preimages. -/
  total : (Opens.map f).obj domain ≃ₜ (f' ⁻¹' Set.range base)
  total_over : ∀ x, f' (total x).1 = base ⟨f x.1, x.2⟩

namespace BaseChart

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'} (C : BaseChart f f')

/-- The image of an open of the base of `f` (its trace on the domain) as an open of the base of
`f'`. -/
def image (V : Opens Y) : Opens Y' :=
  ⟨C.base '' {d | (d : Y) ∈ V},
    C.base_isOpenEmbedding.isOpenMap _ (V.isOpen.preimage continuous_subtype_val)⟩

theorem base_mem_image {V : Opens Y} (d : C.domain) (hd : (d : Y) ∈ V) :
    C.base d ∈ C.image V :=
  ⟨d, hd, rfl⟩

theorem mem_image_iff {V : Opens Y} (d : C.domain) : C.base d ∈ C.image V ↔ (d : Y) ∈ V := by
  constructor
  · rintro ⟨d', hd', h⟩
    rw [← C.base_isOpenEmbedding.injective h]
    exact hd'
  · exact C.base_mem_image d

theorem image_mono {V W : Opens Y} (h : V ≤ W) : C.image V ≤ C.image W := by
  rintro _ ⟨d, hd, rfl⟩
  exact ⟨d, h hd, rfl⟩

theorem image_subset_range (V : Opens Y) : (C.image V : Set Y') ⊆ Set.range C.base := by
  rintro _ ⟨d, -, rfl⟩
  exact ⟨d, rfl⟩

/-- A point of `f⁻¹V` for `V ⊆ D` as a point of `f⁻¹D`. -/
def toDomain {V : Opens Y} (hV : V ≤ C.domain) (x : (Opens.map f).obj V) :
    (Opens.map f).obj C.domain :=
  ⟨x.1, hV x.2⟩

/-- The point of `f'⁻¹(φ D)` of a point of `f'⁻¹(φ V)`. -/
def toRange {V : Opens Y} (y : (Opens.map f').obj (C.image V)) : (f' ⁻¹' Set.range C.base) :=
  ⟨y.1, C.image_subset_range V y.2⟩

theorem total_symm_mem {V : Opens Y} (y : (Opens.map f').obj (C.image V)) :
    (C.total.symm (C.toRange y)).1 ∈ (Opens.map f).obj V := by
  show f (C.total.symm (C.toRange y)).1 ∈ V
  have h1 := C.total_over (C.total.symm (C.toRange y))
  rw [Homeomorph.apply_symm_apply] at h1
  have h2 : f' y.1 ∈ C.image V := y.2
  change f' (C.toRange y).1 ∈ C.image V at h2
  rw [h1, C.mem_image_iff] at h2
  exact h2

theorem total_symm_total (x : (Opens.map f).obj C.domain) (h : (C.total x).1 ∈ f' ⁻¹' Set.range C.base) :
    C.total.symm ⟨(C.total x).1, h⟩ = x := by
  rw [show (⟨(C.total x).1, h⟩ : f' ⁻¹' Set.range C.base) = C.total x from Subtype.ext rfl,
    Homeomorph.symm_apply_apply]

theorem total_total_symm (y : f' ⁻¹' Set.range C.base) (h : (C.total.symm y).1 ∈ (Opens.map f).obj C.domain) :
    C.total ⟨(C.total.symm y).1, h⟩ = y := by
  rw [show (⟨(C.total.symm y).1, h⟩ : (Opens.map f).obj C.domain) = C.total.symm y from Subtype.ext rfl,
    Homeomorph.apply_symm_apply]

theorem total_mem {V : Opens Y} (hV : V ≤ C.domain) (x : (Opens.map f).obj V) :
    (C.total (C.toDomain hV x)).1 ∈ (Opens.map f').obj (C.image V) := by
  show f' _ ∈ C.image V
  rw [C.total_over]
  exact C.base_mem_image _ x.2

theorem isEmbedding_toRange (V : Opens Y) : IsEmbedding (C.toRange (V := V)) :=
  IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal

/-- The preimage of the image of every open is metrizable when the preimage of the domain is. -/
theorem image_metrizable [MetrizableSpace ((Opens.map f).obj C.domain)] (V : Opens Y) :
    MetrizableSpace ((Opens.map f').obj (C.image V)) :=
  (C.total.symm.isEmbedding.comp (C.isEmbedding_toRange V)).metrizableSpace

/-- The preimages of an open `V ⊆ D` and of its image are identified. -/
def preimageHomeo (V : Opens Y) (hV : V ≤ C.domain) :
    (Opens.map f).obj V ≃ₜ (Opens.map f').obj (C.image V) where
  toFun x := ⟨(C.total (C.toDomain hV x)).1, C.total_mem hV x⟩
  invFun y := ⟨(C.total.symm (C.toRange y)).1, C.total_symm_mem y⟩
  left_inv x := by
    refine Subtype.ext ?_
    have h := C.total_symm_total (C.toDomain hV x) (C.toRange (V := V) ⟨_, C.total_mem hV x⟩).2
    have h2 := congrArg Subtype.val h
    exact h2
  right_inv y := by
    refine Subtype.ext ?_
    have h := C.total_total_symm (C.toRange y) (C.toDomain hV ⟨_, C.total_symm_mem y⟩).2
    have h2 := congrArg Subtype.val h
    exact h2
  continuous_toFun := (continuous_subtype_val.comp (C.total.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (C.total.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem preimageHomeo_val (V : Opens Y) (hV : V ≤ C.domain) (x : (Opens.map f).obj V) :
    (C.preimageHomeo V hV x).1 = (C.total (C.toDomain hV x)).1 :=
  rfl

theorem preimageHomeo_symm_val (V : Opens Y) (hV : V ≤ C.domain)
    (y : (Opens.map f').obj (C.image V)) :
    ((C.preimageHomeo V hV).symm y).1 = (C.total.symm (C.toRange y)).1 :=
  rfl

theorem fibre_mem_domain (d : C.domain) (x : Fibre f (d : Y)) : x.1 ∈ (Opens.map f).obj C.domain := by
  show f x.1 ∈ C.domain
  rw [show f x.1 = d from Set.mem_singleton_iff.mp x.2]
  exact d.2

theorem fibre_mem_range (d : C.domain) (y : Fibre f' (C.base d)) : y.1 ∈ f' ⁻¹' Set.range C.base :=
  ⟨d, (Set.mem_singleton_iff.mp y.2).symm⟩

theorem fibre_total_mem (d : C.domain) (x : Fibre f (d : Y)) :
    (C.total ⟨x.1, C.fibre_mem_domain d x⟩).1 ∈ f' ⁻¹' {C.base d} := by
  refine Set.mem_singleton_iff.mpr ?_
  rw [C.total_over]
  congr 1
  exact Subtype.ext (Set.mem_singleton_iff.mp x.2)

theorem fibre_total_symm_mem (d : C.domain) (y : Fibre f' (C.base d)) :
    (C.total.symm ⟨y.1, C.fibre_mem_range d y⟩).1 ∈ f ⁻¹' {(d : Y)} := by
  refine Set.mem_singleton_iff.mpr ?_
  have h1 := C.total_over (C.total.symm ⟨y.1, C.fibre_mem_range d y⟩)
  rw [Homeomorph.apply_symm_apply] at h1
  have h2 : f' y.1 = C.base d := Set.mem_singleton_iff.mp y.2
  rw [h2] at h1
  exact (congrArg Subtype.val (C.base_isOpenEmbedding.injective h1)).symm

/-- The fibres over `d` and `φ d` are identified. -/
def fibreHomeo (d : C.domain) : Fibre f (d : Y) ≃ₜ Fibre f' (C.base d) where
  toFun x := ⟨(C.total ⟨x.1, C.fibre_mem_domain d x⟩).1, C.fibre_total_mem d x⟩
  invFun y := ⟨(C.total.symm ⟨y.1, C.fibre_mem_range d y⟩).1, C.fibre_total_symm_mem d y⟩
  left_inv x := by
    refine Subtype.ext ?_
    have h := C.total_symm_total ⟨x.1, C.fibre_mem_domain d x⟩ (C.fibre_mem_range d ⟨_, C.fibre_total_mem d x⟩)
    have h2 := congrArg Subtype.val h
    exact h2
  right_inv y := by
    refine Subtype.ext ?_
    have h := C.total_total_symm ⟨y.1, C.fibre_mem_range d y⟩ (C.fibre_mem_domain d ⟨_, C.fibre_total_symm_mem d y⟩)
    have h2 := congrArg Subtype.val h
    exact h2
  continuous_toFun := (continuous_subtype_val.comp (C.total.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (C.total.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem fibreHomeo_val (d : C.domain) (x : Fibre f (d : Y)) :
    (C.fibreHomeo d x).1 = (C.total ⟨x.1, C.fibre_mem_domain d x⟩).1 :=
  rfl

/-- The identifications of the preimages and of the fibres commute with the inclusions of the
fibres. -/
theorem preimageHomeo_induced (V : Opens Y) (hV : V ≤ C.domain) (d : C.domain) (hd : (d : Y) ∈ V)
    (x : Fibre f (d : Y)) :
    C.preimageHomeo V hV ((induced (fibreInclusion f (d : Y)) ((Opens.map f).obj V)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hd)).hom x) =
      (induced (fibreInclusion f' (C.base d)) ((Opens.map f').obj (C.image V))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) (C.image V)
          (C.base_mem_image d hd))).hom (C.fibreHomeo d x) :=
  Subtype.ext rfl

/-- Cofinal retractions onto the fibre over `d` give cofinal retractions onto the fibre over
`φ d`. -/
theorem cofinalRetractions (d : C.domain) (H : CofinalRetractions f (d : Y)) :
    CofinalRetractions f' (C.base d) where
  fibre_lc := locallyContractibleSpace_of_homeomorph (C.fibreHomeo d) H.fibre_lc
  fibre_metric := by
    have := H.fibre_metric
    exact (C.fibreHomeo d).symm.isEmbedding.metrizableSpace
  fibre_contractible_basis :=
    contractible_basis_of_homeomorph (C.fibreHomeo d) H.fibre_contractible_basis
  cofinal U' hU' := by
    let U : Opens Y := ⟨Subtype.val '' (C.base ⁻¹' (U' : Set Y')),
      C.domain.isOpen.isOpenMap_subtype_val _ (U'.isOpen.preimage C.base_isOpenEmbedding.continuous)⟩
    have hdU : (d : Y) ∈ U := ⟨d, hU', rfl⟩
    obtain ⟨V, hVU, hdV, hm, hlc, hcb, e, he⟩ := H.cofinal U hdU
    have hV : V ≤ C.domain := by
      intro y hy
      obtain ⟨d', -, rfl⟩ := hVU hy
      exact d'.2
    refine ⟨C.image V, ?_, C.base_mem_image d hdV, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨d', hd', rfl⟩
      obtain ⟨d'', hd'', h⟩ := hVU hd'
      rw [← Subtype.ext h]
      exact hd''
    · exact (C.preimageHomeo V hV).symm.isEmbedding.metrizableSpace
    · exact locallyContractibleSpace_of_homeomorph (C.preimageHomeo V hV) hlc
    · exact contractible_basis_of_homeomorph (C.preimageHomeo V hV) hcb
    · refine ⟨(C.preimageHomeo V hV).symm.toHomotopyEquiv.trans
        (e.trans (C.fibreHomeo d).toHomotopyEquiv), ?_⟩
      refine ContinuousMap.ext fun y => ?_
      have hy := congrArg (fun g : C(Fibre f (d : Y), (Opens.map f).obj V) =>
        C.preimageHomeo V hV (g ((C.fibreHomeo d).symm y))) he
      refine hy.trans ?_
      rw [C.preimageHomeo_induced V hV d hdV, Homeomorph.apply_symm_apply]

end BaseChart

end Geometry.Toric.A2
