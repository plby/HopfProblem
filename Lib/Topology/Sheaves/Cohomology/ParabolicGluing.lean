/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.IntegerExtensions
public import Lib.Topology.Sheaves.Cohomology.TwoOpenIntegerExtensions
public import Lib.Topology.Sheaves.Cohomology.ParabolicFiniteAlgebra

/-!
# Gluing the two lifts and the adjoint retraction

If the difference cochain of two lifts `t₀, t₁` of `1` over the pieces is the two-open coboundary
`(x - T_k y)_k`, then `t₀ - x` and `t₁ - y` (subtracting the constant sections of `L`) agree on
every overlap component, hence on the overlap, and glue to a global lift of `1`; the restricted
extension of `L` splits.

For an open inclusion `j : U → X`, a sheaf `A` on `X` and `r : A|_U ⟶ L`, the adjoint
`A ⟶ j_*j^*A ⟶ j_*L` of `r` retracts a map `i : j_*L ⟶ A` as soon as `i|_U` followed by `r` is
the counit `(j_*L)|_U ⟶ L`, by naturality of the unit and the triangle identity (Mac Lane,
*Categories for the Working Mathematician*, IV.1).  Hence the original extension of `j_*L`
splits and its class vanishes.

## Main results

* `TopCat.Sheaf.Parabolic.integerExtension_globalLift_of_twoOpenCoboundary`.
* `TopCat.Sheaf.Parabolic.retraction_of_restriction_retraction`.
* `TopCat.Sheaf.Parabolic.integerExtension_class_eq_zero_of_twoOpenCoboundary`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- The adjoint `A ⟶ j_*j^*A ⟶ j_*L` of a morphism `r : A|_U ⟶ L`. -/
def adjointRetraction {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (A : TopCat.Sheaf AddCommGrpCat.{0} X) (r : (restriction U).obj A ⟶ L) :
    A ⟶ directImage U L :=
  (nearbyRestrictionUnit U).app A ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (inclusion U)).map r

/-- The first map of a short exact sequence of sheaves is injective on sections. -/
private theorem sections_injective {X : TopCat.{0}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hT : T.ShortExact) (W : Opens X) :
    Function.Injective (T.f.hom.app (op W)) := by
  have : Mono T.f.hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
      (Opens.grothendieckTopology X) AddCommGrpCat T.f).mp hT.mono_f
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- The constant section `1` restricts to `1`. -/
private theorem integerOne_restrict' {X : TopCat.{0}} {V W : Opens X} (h : W ≤ V) :
    sectionRestrict (TopCat.ConstantSheaf.integralSheaf X) h (integerOne V) = integerOne W :=
  (ConcreteCategory.congr_hom
    ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).naturality
      (homOfLE h).op) (ULift.up 1)).symm

/-- A morphism of sheaves commutes with restriction of sections. -/
private theorem hom_sectionRestrict {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) {V W : Opens X} (h : W ≤ V) (t : Sections F V) :
    f.hom.app (op W) (sectionRestrict F h t) = sectionRestrict G h (f.hom.app (op V) t) :=
  f.hom.naturality_apply (homOfLE h).op t

/-- Restriction of sections is transitive. -/
private theorem sectionRestrict_sectionRestrict {X : TopCat.{0}}
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) {V W Z : Opens X} (h₁ : W ≤ V) (h₂ : Z ≤ W)
    (t : Sections F V) :
    sectionRestrict F h₂ (sectionRestrict F h₁ t) = sectionRestrict F (h₂.trans h₁) t := by
  change ((F.obj.map (homOfLE h₁).op) ≫ F.obj.map (homOfLE h₂).op) t = _
  rw [← Functor.map_comp]
  rfl

/-- If the difference cochain is the two-open coboundary of `(x, y)`, the lifts corrected by the
constant sections `x` and `y` glue to a global lift of `1`. -/
theorem integerExtension_globalLift_of_twoOpenCoboundary {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension L) (d : TwoOpenLiftDifference U ρ L D E)
    (x y : M) (hc : d.cochain = twoOpenCoboundary ρ x y) : Nonempty (E.Lift ⊤) := by
  let G := D.geometry
  let e : ∀ s, Sections L (G.piece s) := fun s =>
    (D.coefficients.coordinate s (G.piece s) le_rfl (G.connected s)).symm (![x, y] s)
  let t' : ∀ s, Sections E.middle (G.piece s) := fun s =>
    (d.lift s).value - E.injection.hom.app (op (G.piece s)) (e s)
  -- the corrected lifts agree on every overlap component
  have hk : ∀ k, sectionRestrict E.middle (G.overlap_le k 0) (t' 0) =
      sectionRestrict E.middle (G.overlap_le k 1) (t' 1) := by
    intro k
    have hzero : d.difference k - sectionRestrict L (G.overlap_le k 0) (e 0) +
        sectionRestrict L (G.overlap_le k 1) (e 1) = 0 := by
      apply (D.coefficients.coordinate 0 (G.overlap k) (G.overlap_le k 0)
        (G.overlap_connected k)).injective
      rw [map_zero, map_add, map_sub]
      have h0 : D.coefficients.coordinate 0 (G.overlap k) (G.overlap_le k 0)
          (G.overlap_connected k) (sectionRestrict L (G.overlap_le k 0) (e 0)) = x := by
        rw [D.coefficients.coordinate_restrict 0 (G.piece 0) (G.overlap k) le_rfl
          (G.overlap_le k 0) (G.connected 0) (G.overlap_connected k) (e 0)]
        exact AddEquiv.apply_symm_apply _ _
      have h1 : D.coefficients.coordinate 0 (G.overlap k) (G.overlap_le k 0)
          (G.overlap_connected k) (sectionRestrict L (G.overlap_le k 1) (e 1)) =
          transition ρ k y := by
        rw [D.coefficients.transition_eq k,
          D.coefficients.coordinate_restrict 1 (G.piece 1) (G.overlap k) le_rfl
          (G.overlap_le k 1) (G.connected 1) (G.overlap_connected k) (e 1)]
        exact congrArg (transition ρ k) (AddEquiv.apply_symm_apply _ _)
      have hck : D.coefficients.coordinate 0 (G.overlap k) (G.overlap_le k 0)
          (G.overlap_connected k) (d.difference k) = x - transition ρ k y :=
        congrFun hc k
      rw [hck, h0, h1]
      abel
    have himg := congrArg (E.injection.hom.app (op (G.overlap k))) hzero
    rw [map_zero, map_add, map_sub, d.injection_difference, hom_sectionRestrict,
      hom_sectionRestrict] at himg
    change sectionRestrict E.middle _ ((d.lift 0).value - _) =
      sectionRestrict E.middle _ ((d.lift 1).value - _)
    rw [map_sub, map_sub]
    rw [← sub_eq_zero, ← himg]
    abel
  -- hence on the overlap of the two pieces
  have hV : ∀ (W : Opens U) (h₀ : W ≤ G.piece 0) (h₁ : W ≤ G.piece 1),
      sectionRestrict E.middle h₀ (t' 0) = sectionRestrict E.middle h₁ (t' 1) := by
    intro W h₀ h₁
    have hW : W ≤ G.piece 0 ⊓ G.piece 1 := le_inf h₀ h₁
    rw [← sectionRestrict_sectionRestrict E.middle (inf_le_left : G.piece 0 ⊓ G.piece 1 ≤ _) hW,
      ← sectionRestrict_sectionRestrict E.middle (inf_le_right : G.piece 0 ⊓ G.piece 1 ≤ _) hW]
    congr 1
    apply TopCat.Sheaf.eq_of_locally_eq' E.middle G.overlap (G.piece 0 ⊓ G.piece 1)
      (fun k => homOfLE (le_inf (G.overlap_le k 0) (G.overlap_le k 1)))
      (le_of_eq G.overlap_cover.symm)
    intro k
    change sectionRestrict E.middle _ (sectionRestrict E.middle _ (t' 0)) =
      sectionRestrict E.middle _ (sectionRestrict E.middle _ (t' 1))
    rw [sectionRestrict_sectionRestrict, sectionRestrict_sectionRestrict]
    exact hk k
  -- glue
  have hcompat : TopCat.Presheaf.IsCompatible E.middle.obj G.piece t' := by
    intro i j
    change sectionRestrict E.middle inf_le_left (t' i) =
      sectionRestrict E.middle inf_le_right (t' j)
    fin_cases i <;> fin_cases j
    · rfl
    · exact hV _ inf_le_left inf_le_right
    · exact (hV _ inf_le_right inf_le_left).symm
    · rfl
  have hcov : (⊤ : Opens U) ≤ iSup G.piece := by
    rw [← G.cover]
    exact sup_le (le_iSup G.piece 0) (le_iSup G.piece 1)
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' E.middle G.piece ⊤
    (fun s => homOfLE le_top) hcov t' hcompat
  refine ⟨⟨g, ?_⟩⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (TopCat.ConstantSheaf.integralSheaf (TopCat.of U)) G.piece ⊤
    (fun s => homOfLE le_top) hcov
  intro s
  change sectionRestrict _ (le_top : G.piece s ≤ ⊤) (E.projection.hom.app (op ⊤) g) =
    sectionRestrict _ (le_top : G.piece s ≤ ⊤) (integerOne ⊤)
  rw [← hom_sectionRestrict, integerOne_restrict']
  have hgs : sectionRestrict E.middle (le_top : G.piece s ≤ ⊤) g = t' s := hg s
  rw [hgs]
  change E.projection.hom.app _ ((d.lift s).value - E.injection.hom.app _ (e s)) = _
  rw [map_sub, (d.lift s).projection_eq]
  have hz : E.projection.hom.app (op (G.piece s)) (E.injection.hom.app (op (G.piece s)) (e s)) =
      0 := by
    have h := congrArg (fun φ => φ.hom.app (op (G.piece s)) (e s)) E.zero
    exact h
  rw [hz, sub_zero]

/-- The literal restriction adjunction `j^* ⊣ j_*`. -/
private def restrictionAdjunction' {X : TopCat.{0}} (U : Opens X) :
    restriction U ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{0} (inclusion U) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (inclusion U)).ofNatIsoLeft
    (pullbackRestrictionIso U)

/-- Its unit is the open-restriction unit. -/
private theorem restrictionAdjunction'_unit {X : TopCat.{0}} (U : Opens X)
    (A : TopCat.Sheaf AddCommGrpCat.{0} X) :
    (restrictionAdjunction' U).unit.app A = (nearbyRestrictionUnit U).app A := by
  simp [restrictionAdjunction', nearbyRestrictionUnit, Adjunction.ofNatIsoLeft]

/-- Its counit is `restrictionCounit`. -/
private theorem restrictionAdjunction'_counit {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) :
    (restrictionAdjunction' U).counit.app L = restrictionCounit U L := by
  simp [restrictionAdjunction', restrictionCounit, Adjunction.ofNatIsoLeft]

/-- The adjoint of a morphism `r : A|_U ⟶ L` retracts `i : j_*L ⟶ A` when `i|_U ≫ r` is the
counit. -/
theorem retraction_of_restriction_retraction {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (A : TopCat.Sheaf AddCommGrpCat.{0} X)
    (i : directImage U L ⟶ A) (r : (restriction U).obj A ⟶ L)
    (hr : (restriction U).map i ≫ r = restrictionCounit U L) :
    i ≫ adjointRetraction U L A r = 𝟙 (directImage U L) := by
  let adj := restrictionAdjunction' U
  have hnat : i ≫ adj.unit.app A = adj.unit.app (directImage U L) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (inclusion U)).map ((restriction U).map i) :=
    adj.unit.naturality i
  unfold adjointRetraction
  rw [← restrictionAdjunction'_unit, ← Category.assoc]
  change (i ≫ adj.unit.app A) ≫ _ = _
  rw [hnat, Category.assoc, ← Functor.map_comp, hr, ← restrictionAdjunction'_counit]
  exact adj.right_triangle_components L

/-- If the difference cochain of the restricted extension is a two-open coboundary, the class of
the original extension of `j_*L` vanishes. -/
theorem integerExtension_class_eq_zero_of_twoOpenCoboundary {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension (directImage U L)) (R : RestrictedIntegerExtension U L E)
    (d : TwoOpenLiftDifference U ρ L D R.extension)
    (x y : M) (hc : d.cochain = twoOpenCoboundary ρ x y) : E.class = 0 := by
  obtain ⟨t⟩ := integerExtension_globalLift_of_twoOpenCoboundary U ρ L D R.extension d x y hc
  obtain ⟨r', hr'⟩ := integerExtension_retraction_of_lift R.extension t
  have hinj : (restriction U).map E.injection =
      R.kernelIso.hom ≫ R.extension.injection ≫ R.middleIso.hom := by
    rw [R.injection_eq, Iso.hom_inv_id_assoc]
  apply IntegerExtension.class_eq_zero_of_retraction E
    (adjointRetraction U L E.middle (R.middleIso.inv ≫ r'))
  apply retraction_of_restriction_retraction
  rw [hinj, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hr', Category.comp_id,
    R.kernelIso_hom]

end TopCat.Sheaf.Parabolic
