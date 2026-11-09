/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.RefinedCupDerivation
public import Lib.CategoryTheory.Sites.Leray.SingularDerivation
public import Lib.CategoryTheory.Sites.Leray.SingularCup
public import Lib.CategoryTheory.Sites.Leray.ResolutionPostnikov
public import Lib.CategoryTheory.Sites.Leray.ResolutionPostnikovD2Transgression
public import Lib.Topology.Sheaves.Cohomology.Cech.DirectedSystem
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNormalization
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.SingularCochainSheaf.ZeroComparison
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ext
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# The multiplicative page-two differential

The signed Čech–singular cup product of representatives descends to a bilinear product on the
singular page-two terms `Ȟᵃ(Y; U ↦ Hᵇ(f⁻¹U; ℤ))`: the vertical class of a product is the
sectionwise cup product of the vertical classes, so it depends only on the classes of the
factors.  Transported along the page-two comparison, this is the page-two product of the
resolution Leray spectral sequence, and the page-two differential is a derivation for it in
the bidegrees `(0, q + 1)`, `(0, r + 1)`:

`d₂(xy) = d₂(x) y + (-1)^{q+1} x d₂(y)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-! ## Vertical classes of cup products -/

section CupClasses

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The class of a cycle of the singular cochain presheaf, read in the singular cohomology of the
inverse image, is the class of the corresponding cycle of the singular cochain complex. -/
private theorem singularEvaluation_homologyπ (V : Opens Y) (n : ℕ)
    (u : ((singularPresheafComplex f).cycles n).obj (op V)) :
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (X := Y) V
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := Y) V
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := Y) V
    singularEvaluation f V n (((singularPresheafComplex f).homologyπ n).app (op V) u) =
      (((singularPresheafComplex f).sc n).map
        (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V)).homologyπ
        ((((singularPresheafComplex f).sc n).mapCyclesIso
          (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V)).inv u) := by
  intro _ _ _
  let E := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V
  let S0 := (singularPresheafComplex f).sc n
  have h := homologyπ_mapHomologyIso_hom S0 E
  have h' : (S0.map E).homologyπ =
      (S0.mapCyclesIso E).hom ≫ E.map S0.homologyπ ≫ (S0.mapHomologyIso E).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h']
  change (S0.mapHomologyIso E).inv (E.map S0.homologyπ u) =
    ((S0.mapCyclesIso E).hom ≫ E.map S0.homologyπ ≫ (S0.mapHomologyIso E).inv)
      ((S0.mapCyclesIso E).inv u)
  rw [← Category.assoc, ConcreteCategory.comp_apply (_ ≫ _), ConcreteCategory.comp_apply]
  erw [Iso.inv_hom_id_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of cycles of the evaluated complex is the evaluated inclusion of cycles. -/
private theorem iCycles_mapCyclesIso_inv (V : Opens Y) (n : ℕ)
    (u : ((singularPresheafComplex f).cycles n).obj (op V)) :
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (X := Y) V
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := Y) V
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := Y) V
    (((singularPresheafComplex f).sc n).map
        (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V)).iCycles
        ((((singularPresheafComplex f).sc n).mapCyclesIso
          (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V)).inv u) =
      ((singularPresheafComplex f).iCycles n).app (op V) u := by
  intro _ _ _
  let E := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V
  let S0 := (singularPresheafComplex f).sc n
  rw [← S0.mapCyclesIso_hom_iCycles E, ConcreteCategory.comp_apply]
  erw [Iso.inv_hom_id_apply]
  rfl

/-- The class of a cycle lifting the cup product of two cycles is the cup product of their
classes. -/
theorem homologyπ_cup (V : Opens Y) (b d : ℕ)
    (u : ((singularPresheafComplex f).cycles b).obj (op V))
    (v : ((singularPresheafComplex f).cycles d).obj (op V))
    (w : ((singularPresheafComplex f).cycles (b + d)).obj (op V))
    (hw : ((singularPresheafComplex f).iCycles (b + d)).app (op V) w =
      AlgebraicTopology.SingularCochains.cup b d
        (((singularPresheafComplex f).iCycles b).app (op V) u)
        (((singularPresheafComplex f).iCycles d).app (op V) v)) :
    ((singularPresheafComplex f).homologyπ (b + d)).app (op V) w =
      preCohomologyCup f b d V (((singularPresheafComplex f).homologyπ b).app (op V) u)
        (((singularPresheafComplex f).homologyπ d).app (op V) v) := by
  apply (singularEvaluation f V (b + d)).injective
  rw [preCohomologyCup_evaluation, singularEvaluation_homologyπ, singularEvaluation_homologyπ,
    singularEvaluation_homologyπ]
  refine (AlgebraicTopology.SingularCochains.cohomologyCup_cycles _ b d _ _ _ ?_).symm
  have e1 := iCycles_mapCyclesIso_inv f V (b + d) w
  have e2 := iCycles_mapCyclesIso_inv f V b u
  have e3 := iCycles_mapCyclesIso_inv f V d v
  exact e1.trans (hw.trans (congrArg₂ _ e2.symm e3.symm))

/-- The signed sectionwise cup product of Čech cochains of singular cohomology classes,
`(x ⋆ y)_{i₀…i_{a+c}} = (-1)^{bc} x_{i₀…iₐ} ⌣ y_{iₐ…i_{a+c}}`. -/
private def classCup {ι : Type} (U : ι → Opens Y) (a b c d : ℕ) :
    TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a →ₗ[ℤ]
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) c →ₗ[ℤ]
        TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) (a + c) :=
  LinearMap.mk₂ ℤ
    (fun x y i => (-1 : ℤ) ^ (b * c) •
      preCohomologyCup f b d (TopologicalSpace.OpenCover.IndexTuple.intersection U i)
        ((preCohomology f b).map (frontIntersectionHom U a c i).op (x (frontIndex a c i)))
        ((preCohomology f d).map (backIntersectionHom U a c i).op (y (backIndex a c i))))
    (fun x x' y => funext fun i => by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, smul_add])
    (fun n x y => funext fun i => by
      simp only [Pi.smul_apply, map_zsmul, LinearMap.smul_apply, smul_comm n])
    (fun x y y' => funext fun i => by
      simp only [Pi.add_apply, map_add, smul_add])
    (fun n x y => funext fun i => by
      simp only [Pi.smul_apply, map_zsmul, smul_comm n])

private theorem classCup_apply {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (x : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a)
    (y : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) c)
    (i : Fin (a + c + 1) → ι) :
    classCup f U a b c d x y i = (-1 : ℤ) ^ (b * c) •
      preCohomologyCup f b d (TopologicalSpace.OpenCover.IndexTuple.intersection U i)
        ((preCohomology f b).map (frontIntersectionHom U a c i).op (x (frontIndex a c i)))
        ((preCohomology f d).map (backIntersectionHom U a c i).op (y (backIndex a c i))) :=
  rfl

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem neg_one_pow_eq_of_mod {m n : ℕ} (h : m % 2 = n % 2) : (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

private theorem neg_one_pow_smul_smul {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • x = x := by
  rw [smul_smul, neg_one_pow_mul_self, one_smul]

/-- The vertical class of a signed cup product of cochains of singular cocycles is the signed
sectionwise cup product of the vertical classes. -/
private theorem verticalClass_cechCup {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (w : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c)
    (hw : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d d (d + 1)) c w = 0)
    (hzw : TopologicalSpace.OpenCover.FullCech.coefficientMap U
      ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c) (cechCup f U a b c d z w) = 0) :
    verticalClass f U (a + c) (b + d) (cechCup f U a b c d z w) hzw =
      classCup f U a b c d (verticalClass f U a b z hz) (verticalClass f U c d w hw) := by
  apply verticalClass_eq_of
  intro i
  let P := singularPresheafComplex f
  obtain ⟨wz, hwz⟩ := exists_iCycles_app P b _ _ (congrFun hz (frontIndex a c i))
  obtain ⟨ww, hww⟩ := exists_iCycles_app P d _ _ (congrFun hw (backIndex a c i))
  obtain ⟨t, ht⟩ := exists_iCycles_app P (b + d) _ _ (congrFun hzw i)
  let s : ℤ := (-1 : ℤ) ^ (b * c)
  let u := (P.cycles b).map (frontIntersectionHom U a c i).op wz
  let v := (P.cycles d).map (backIntersectionHom U a c i).op ww
  have hu : (P.iCycles b).app _ u = (P.X b).map (frontIntersectionHom U a c i).op (z (frontIndex a c i)) := by
    rw [NatTrans.naturality_apply, hwz]
  have hv : (P.iCycles d).app _ v = (P.X d).map (backIntersectionHom U a c i).op (w (backIndex a c i)) := by
    rw [NatTrans.naturality_apply, hww]
  have ht' : (P.iCycles (b + d)).app _ (s • t) =
      AlgebraicTopology.SingularCochains.cup b d ((P.iCycles b).app _ u) ((P.iCycles d).app _ v) := by
    rw [map_zsmul, ht, cechCup_apply, hu, hv]
    exact neg_one_pow_smul_smul _ _
  have hπ := homologyπ_cup f _ b d u v (s • t) ht'
  refine ⟨t, ht, ?_⟩
  rw [classCup_apply, verticalClass_component f U a b z hz _ wz hwz,
    verticalClass_component f U c d w hw _ ww hww, ← NatTrans.naturality_apply,
    ← NatTrans.naturality_apply]
  change _ = s • preCohomologyCup f b d _ ((P.homologyπ b).app _ u) ((P.homologyπ d).app _ v)
  rw [← hπ, map_zsmul]
  exact (neg_one_pow_smul_smul _ _).symm

end CupClasses

/-! ## Classes in the refinement limit -/

section Classes

variable {Y : TopCat.{0}} {P : TopCat.Presheaf AddCommGrpCat.{0} Y}
  {U : TopologicalSpace.OpenCover.SetOpenCover Y}

/-- The class in the refinement limit is additive in the cocycle. -/
private theorem classToRefined_add {a : ℕ}
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P a x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U.family P a y = 0)
    (hxy : TopologicalSpace.OpenCover.FullCech.differential U.family P a (x + y) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined P U a (x + y) hxy =
      TopologicalSpace.OpenCover.FullCech.classToRefined P U a x hx +
        TopologicalSpace.OpenCover.FullCech.classToRefined P U a y hy := by
  unfold TopologicalSpace.OpenCover.FullCech.classToRefined
  rw [← map_add, ← map_add, ← map_add]
  rfl

/-- The class in the refinement limit commutes with integer multiples. -/
private theorem classToRefined_zsmul {a : ℕ} (k : ℤ)
    (x : TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P a x = 0)
    (hkx : TopologicalSpace.OpenCover.FullCech.differential U.family P a (k • x) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined P U a (k • x) hkx =
      k • TopologicalSpace.OpenCover.FullCech.classToRefined P U a x hx := by
  unfold TopologicalSpace.OpenCover.FullCech.classToRefined
  rw [← map_zsmul, ← map_zsmul, ← map_zsmul]
  rfl

/-- The class in the refinement limit of an integral linear combination of cocycles. -/
private theorem classToRefined_linComb {a : ℕ} (k₁ k₂ : ℤ)
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P a x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U.family P a y = 0)
    (hxy : TopologicalSpace.OpenCover.FullCech.differential U.family P a (k₁ • x + k₂ • y) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined P U a (k₁ • x + k₂ • y) hxy =
      k₁ • TopologicalSpace.OpenCover.FullCech.classToRefined P U a x hx +
        k₂ • TopologicalSpace.OpenCover.FullCech.classToRefined P U a y hy := by
  rw [classToRefined_add _ _ (by rw [map_zsmul, hx, smul_zero]) (by rw [map_zsmul, hy, smul_zero]),
    classToRefined_zsmul _ _ hx, classToRefined_zsmul _ _ hy]

/-- Cocycles differing by a Čech coboundary have the same class. -/
private theorem classToRefined_eq_of_sub {n : ℕ}
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U.family P (n + 1))
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P (n + 1) x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U.family P (n + 1) y = 0)
    (c : TopologicalSpace.OpenCover.FullCech.cochains U.family P n)
    (hc : x - y = TopologicalSpace.OpenCover.FullCech.differential U.family P n c) :
    TopologicalSpace.OpenCover.FullCech.classToRefined P U (n + 1) x hx =
      TopologicalSpace.OpenCover.FullCech.classToRefined P U (n + 1) y hy := by
  unfold TopologicalSpace.OpenCover.FullCech.classToRefined
  congr 2
  rw [CochainCocycle.cocycleClass_eq_iff_succ]
  refine ⟨c, ?_⟩
  rw [TopologicalSpace.OpenCover.FullCech.complex_d]
  exact hc.symm

/-- In positive degree, two full Čech cocycles with the same class in the refinement limit differ
by a coboundary after a refinement. -/
private theorem exists_refine_sub_eq_of_classToRefined_eq {n : ℕ}
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U.family P (n + 1))
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P (n + 1) x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U.family P (n + 1) y = 0)
    (h : TopologicalSpace.OpenCover.FullCech.classToRefined P U (n + 1) x hx =
      TopologicalSpace.OpenCover.FullCech.classToRefined P U (n + 1) y hy) :
    ∃ (W : TopologicalSpace.OpenCover.SetOpenCover Y)
      (ρ : TopologicalSpace.OpenCover.Refinement W.family U.family)
      (c : TopologicalSpace.OpenCover.FullCech.cochains W.family P n),
      TopologicalSpace.OpenCover.FullCech.refine ρ P (n + 1) x -
          TopologicalSpace.OpenCover.FullCech.refine ρ P (n + 1) y =
        TopologicalSpace.OpenCover.FullCech.differential W.family P n c := by
  unfold TopologicalSpace.OpenCover.FullCech.classToRefined at h
  rw [TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology_apply_eq_iff_exists_refinement] at h
  obtain ⟨W, hUW, hW⟩ := h
  let ρ := TopologicalSpace.OpenCover.SetOpenCover.refinementOfLE hUW
  rw [TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_eq P hUW ρ (n + 1)] at hW
  have key := TopologicalSpace.OpenCover.FullCech.toOrdered_refinement_homology P ρ (n + 1)
  have hW' := (ConcreteCategory.congr_hom key _).trans (hW.trans (ConcreteCategory.congr_hom key _).symm)
  simp only [ConcreteCategory.comp_apply] at hW'
  have hinj : Function.Injective (HomologicalComplex.homologyMap
      (TopologicalSpace.OpenCover.FullCech.toOrdered P W) (n + 1)) := by
    have := TopologicalSpace.OpenCover.FullCech.toOrdered_quasiIso P W
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hc := hinj hW'
  change CohomologyLongExact.cohomologyHom _ (n + 1) _ =
    CohomologyLongExact.cohomologyHom _ (n + 1) _ at hc
  rw [CochainCocycle.cohomologyHom_cocycleClass, CochainCocycle.cohomologyHom_cocycleClass,
    CochainCocycle.cocycleClass_eq_iff_succ] at hc
  obtain ⟨c, hc⟩ := hc
  refine ⟨W, ρ, c, ?_⟩
  rw [TopologicalSpace.OpenCover.FullCech.complex_d] at hc
  exact hc.symm

end Classes

/-! ## Linearity of vertical classes -/

section VerticalLinear

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

private theorem verticalClass_add {a b : ℕ}
    (z z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z' = 0)
    (hzz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a (z + z') = 0) :
    verticalClass f U a b (z + z') hzz' = verticalClass f U a b z hz + verticalClass f U a b z' hz' := by
  apply verticalClass_eq_of
  intro i
  obtain ⟨w, hw⟩ := exists_iCycles_app (singularPresheafComplex f) b _ _ (congrFun hz i)
  obtain ⟨w', hw'⟩ := exists_iCycles_app (singularPresheafComplex f) b _ _ (congrFun hz' i)
  refine ⟨w + w', by rw [map_add, hw, hw']; rfl, ?_⟩
  rw [map_add, Pi.add_apply, verticalClass_component f U a b z hz i w hw,
    verticalClass_component f U a b z' hz' i w' hw']

private theorem verticalClass_zsmul {a b : ℕ} (k : ℤ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hkz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a (k • z) = 0) :
    verticalClass f U a b (k • z) hkz = k • verticalClass f U a b z hz := by
  apply verticalClass_eq_of
  intro i
  obtain ⟨w, hw⟩ := exists_iCycles_app (singularPresheafComplex f) b _ _ (congrFun hz i)
  refine ⟨k • w, by rw [map_zsmul, hw]; rfl, ?_⟩
  rw [map_zsmul, Pi.smul_apply, verticalClass_component f U a b z hz i w hw]

private theorem verticalClass_sub {a b : ℕ}
    (z z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z' = 0)
    (hzz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a (z - z') = 0) :
    verticalClass f U a b (z - z') hzz' = verticalClass f U a b z hz - verticalClass f U a b z' hz' := by
  apply verticalClass_eq_of
  intro i
  obtain ⟨w, hw⟩ := exists_iCycles_app (singularPresheafComplex f) b _ _ (congrFun hz i)
  obtain ⟨w', hw'⟩ := exists_iCycles_app (singularPresheafComplex f) b _ _ (congrFun hz' i)
  refine ⟨w - w', by rw [map_sub, hw, hw']; rfl, ?_⟩
  rw [map_sub, Pi.sub_apply, verticalClass_component f U a b z hz i w hw,
    verticalClass_component f U a b z' hz' i w' hw']

/-- Vertical classes commute with transport along an equality of Čech degrees. -/
private theorem verticalClass_cast {a a' b : ℕ} (ha : a = a')
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a')
    (H' : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a =
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a')
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a' (cast H z) = 0) :
    verticalClass f U a' b (cast H z) hz' = cast H' (verticalClass f U a b z hz) := by
  subst ha
  rfl

/-- Pullback along a refinement preserves the vanishing of the Čech differential of a vertical
class. -/
private theorem refine_differential_verticalClass {κ : Type} {V : κ → Opens Y}
    (ρ : TopologicalSpace.OpenCover.Refinement V U) {a b : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hδ : TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f b) a
      (verticalClass f U a b z hz) = 0) :
    TopologicalSpace.OpenCover.FullCech.differential V (preCohomology f b) a
      (verticalClass f V a b (TopologicalSpace.OpenCover.FullCech.refine ρ ((singularPresheafComplex f).X b) a z)
        (refine_isVerticalCocycle f ρ z hz)) = 0 := by
  rw [verticalClass_refine f U ρ z hz]
  have e := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
    (preCohomology f b) a) (verticalClass f U a b z hz)
  refine e.symm.trans ?_
  change TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f b) (a + 1)
    (TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f b) a
      (verticalClass f U a b z hz)) = 0
  rw [hδ, map_zero]

end VerticalLinear

/-! ## The sectionwise cup product of classes -/

section ClassCup

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

/-- Transport of zero along an equality of singular degrees is zero. -/
private theorem cast_zero_singular {a n n' : ℕ} (h : n = n')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a) :
    cast H 0 = 0 := by
  subst h
  rfl

/-- Transport of zero along an equality of Čech degrees is zero. -/
private theorem cast_zero_cech {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {a a' : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U P a =
      TopologicalSpace.OpenCover.FullCech.cochains U P a') :
    cast H 0 = 0 := by
  subst h
  rfl

/-- Transport along an equality of Čech degrees is additive. -/
private theorem cast_add_cech {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {a a' : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U P a =
      TopologicalSpace.OpenCover.FullCech.cochains U P a')
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U P a) :
    cast H (x + y) = cast H x + cast H y := by
  subst h
  rfl

/-- Transport along an equality of Čech degrees commutes with integer multiples. -/
private theorem cast_zsmul_cech {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {a a' : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U P a =
      TopologicalSpace.OpenCover.FullCech.cochains U P a') (k : ℤ)
    (x : TopologicalSpace.OpenCover.FullCech.cochains U P a) :
    cast H (k • x) = k • cast H x := by
  subst h
  rfl

/-- The signed cup product of cochains of singular cocycles is a cochain of singular cocycles. -/
private theorem cechCup_isVerticalCocycle {a b c d : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (w : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c)
    (hw : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d d (d + 1)) c w = 0) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U
      ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c) (cechCup f U a b c d z w) = 0 := by
  have h := cechCup_vertical_differential f U a b c d z w
  rw [hz, hw, map_zero, LinearMap.zero_apply, map_zero, cast_zero_singular f U (by omega),
    cast_zero_singular f U (by omega), smul_zero, smul_zero, add_zero] at h
  have h2 := congrArg (fun x => (-1 : ℤ) ^ (a + c) • x) h
  simp only [smul_zero] at h2
  rwa [neg_one_pow_smul_smul] at h2

/-- Every Čech cochain of singular cohomology classes is the vertical class of a cochain of
singular cocycles. -/
private theorem exists_verticalClass_eq {a b : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a) :
    ∃ (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
      (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d b (b + 1)) a z = 0),
      verticalClass f U a b z hz = x := by
  let P := singularPresheafComplex f
  choose w hw using fun i => homologyπ_app_surjective P b _ (x i)
  refine ⟨fun i => (P.iCycles b).app _ (w i), funext fun i => ?_, ?_⟩
  · change ((P.iCycles b ≫ P.d b (b + 1)).app _) (w i) = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  · exact verticalClass_eq_of f U _ _ x fun i => ⟨w i, rfl, hw i⟩

/-- Transport along an equality of Čech degrees preserves cochains of singular cocycles. -/
private theorem cast_isVerticalCocycle {a a' b : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a')
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a'
      (cast H z) = 0 := by
  subst h
  exact hz

/-- The Čech Leibniz rule for the signed sectionwise cup product of classes,
`δ(x ⋆ y) = δx ⋆ y + (-1)^{a+b} x ⋆ δy`. -/
private theorem classCup_differential {a b c d : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a)
    (y : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) c)
    (H1 : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) (a + 1 + c) =
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) (a + c + 1))
    (H2 : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) (a + (c + 1)) =
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) (a + c + 1)) :
    TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f (b + d)) (a + c)
        (classCup f U a b c d x y) =
      cast H1 (classCup f U (a + 1) b c d
        (TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f b) a x) y) +
      (-1 : ℤ) ^ (a + b) • cast H2 (classCup f U a b (c + 1) d x
        (TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f d) c y)) := by
  obtain ⟨z, hz, rfl⟩ := exists_verticalClass_eq f U x
  obtain ⟨w, hw, rfl⟩ := exists_verticalClass_eq f U y
  have hzw := cechCup_isVerticalCocycle f U z hz w hw
  have hδz := coefficientMap_d_differential f U z hz
  have hδw := coefficientMap_d_differential f U w hw
  have h1 := cechCup_isVerticalCocycle f U _ hδz w hw
  have h2 := cechCup_isVerticalCocycle f U z hz _ hδw
  have hL := cechCup_horizontal_differential f U a b c d z w
  have hR : TopologicalSpace.OpenCover.FullCech.coefficientMap U
      ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c + 1)
      (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (b + d)) (a + c)
        (cechCup f U a b c d z w)) = 0 := coefficientMap_d_differential f U _ hzw
  rw [← verticalClass_cechCup f U a b c d z hz w hw hzw,
    verticalClass_differential f U _ hzw hR,
    verticalClass_congr f U hL hR (by rw [← hL]; exact hR),
    verticalClass_add f U _ _ (cast_isVerticalCocycle f U (by omega) _ _ h1)
      (by rw [map_zsmul, cast_isVerticalCocycle f U (by omega) _ _ h2, smul_zero]),
    verticalClass_zsmul f U _ _ (cast_isVerticalCocycle f U (by omega) _ _ h2),
    verticalClass_cast f U (by omega) _ h1 _ H1, verticalClass_cast f U (by omega) _ h2 _ H2,
    verticalClass_cechCup f U (a + 1) b c d _ hδz w hw h1,
    verticalClass_cechCup f U a b (c + 1) d z hz _ hδw h2,
    verticalClass_differential f U z hz hδz, verticalClass_differential f U w hw hδw]

/-- The signed sectionwise cup product of classes commutes with pullback along a refinement. -/
private theorem classCup_refine {κ : Type} {V : κ → Opens Y}
    (ρ : TopologicalSpace.OpenCover.Refinement V U) {a b c d : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a)
    (y : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) c) :
    TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (a + c) (classCup f U a b c d x y) =
      classCup f V a b c d (TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f b) a x)
        (TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f d) c y) := by
  obtain ⟨z, hz, rfl⟩ := exists_verticalClass_eq f U x
  obtain ⟨w, hw, rfl⟩ := exists_verticalClass_eq f U y
  have hzw := cechCup_isVerticalCocycle f U z hz w hw
  have hρz := refine_isVerticalCocycle f ρ z hz
  have hρw := refine_isVerticalCocycle f ρ w hw
  rw [← verticalClass_cechCup f U a b c d z hz w hw hzw,
    ← verticalClass_refine f U ρ _ hzw (refine_isVerticalCocycle f ρ _ hzw),
    verticalClass_congr f V (cechCup_refine f U V ρ a b c d z w) _
      (cechCup_isVerticalCocycle f V _ hρz _ hρw),
    verticalClass_cechCup f V a b c d _ hρz _ hρw,
    verticalClass_refine f U ρ z hz hρz, verticalClass_refine f U ρ w hw hρw]

/-- The signed sectionwise cup product of two Čech cocycles of classes is a Čech cocycle. -/
private theorem classCup_isCocycle {a b c d : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a)
    (y : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) c)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f b) a x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f d) c y = 0) :
    TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f (b + d)) (a + c)
      (classCup f U a b c d x y) = 0 := by
  rw [classCup_differential f U x y (by congr 1; omega) (by congr 1), hx, hy, map_zero,
    LinearMap.zero_apply, map_zero, cast_zero_cech U (by omega), cast_zero_cech U (by omega),
    smul_zero, add_zero]

end ClassCup

section ClassCupCongr

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- Cocycles differing by a transported Čech coboundary have the same class. -/
private theorem classToRefined_eq_of_sub_cast {P : TopCat.Presheaf AddCommGrpCat.{0} Y}
    {U : TopologicalSpace.OpenCover.SetOpenCover Y} {m a : ℕ} (hm : m + 1 = a)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U.family P (m + 1) =
      TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P a x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U.family P a y = 0)
    (c : TopologicalSpace.OpenCover.FullCech.cochains U.family P m)
    (hc : x - y = cast H (TopologicalSpace.OpenCover.FullCech.differential U.family P m c)) :
    TopologicalSpace.OpenCover.FullCech.classToRefined P U a x hx =
      TopologicalSpace.OpenCover.FullCech.classToRefined P U a y hy := by
  subst hm
  exact classToRefined_eq_of_sub x y hx hy c hc

/-- The class of `x ⋆ y` depends only on the class of the cocycle `x`. -/
private theorem classToRefined_classCup_left {a b c d : ℕ} (V : TopologicalSpace.OpenCover.SetOpenCover Y)
    (x₁ x₂ : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f b) a)
    (hx₁ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) a x₁ = 0)
    (hx₂ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) a x₂ = 0)
    (y : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f d) c)
    (hy : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) c y = 0)
    (hcl : TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) V a x₁ hx₁ =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) V a x₂ hx₂) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d x₁ y) (classCup_isCocycle f V.family x₁ y hx₁ hy) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d x₂ y) (classCup_isCocycle f V.family x₂ y hx₂ hy) := by
  cases a with
  | zero =>
    obtain ⟨W, ρ, hρ⟩ := exists_refine_eq_of_classToRefined_eq x₁ x₂ hx₁ hx₂ hcl
    have e : TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (0 + c)
        (classCup f V.family 0 b c d x₁ y) =
        TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (0 + c)
          (classCup f V.family 0 b c d x₂ y) := by
      rw [classCup_refine, classCup_refine, hρ]
    have h₁ : TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (b + d)) (0 + c)
        (TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (0 + c)
          (classCup f V.family 0 b c d x₁ y)) = 0 := by
      have := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
        (preCohomology f (b + d)) (0 + c)) (classCup f V.family 0 b c d x₁ y)
      refine this.symm.trans ?_
      change TopologicalSpace.OpenCover.FullCech.refine ρ _ _
        (TopologicalSpace.OpenCover.FullCech.differential V.family _ _ _) = 0
      rw [classCup_isCocycle f V.family x₁ y hx₁ hy, map_zero]
    rw [← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ h₁,
      ← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (e ▸ h₁)]
    exact TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W _ e _ _
  | succ n =>
    obtain ⟨W, ρ, e, he⟩ := exists_refine_sub_eq_of_classToRefined_eq x₁ x₂ hx₁ hx₂ hcl
    let y' := TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f d) c y
    have hy' : TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f d) c y' = 0 := by
      have := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
        (preCohomology f d) c) y
      refine this.symm.trans ?_
      change TopologicalSpace.OpenCover.FullCech.refine ρ _ _
        (TopologicalSpace.OpenCover.FullCech.differential V.family _ _ _) = 0
      rw [hy, map_zero]
    have H1 : TopologicalSpace.OpenCover.FullCech.cochains W.family (preCohomology f (b + d)) (n + 1 + c) =
        TopologicalSpace.OpenCover.FullCech.cochains W.family (preCohomology f (b + d)) (n + c + 1) := by
      congr 1; omega
    have hCL := classCup_differential f W.family e y' H1 (by congr 1)
    rw [hy', map_zero, cast_zero_cech W.family (by omega), smul_zero, add_zero] at hCL
    have hdiff : ∀ x : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f b) (n + 1),
        TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) (n + 1) x = 0 →
        TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (b + d)) (n + 1 + c)
          (TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (n + 1 + c)
            (classCup f V.family (n + 1) b c d x y)) = 0 := by
      intro x hx
      have := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
        (preCohomology f (b + d)) (n + 1 + c)) (classCup f V.family (n + 1) b c d x y)
      refine this.symm.trans ?_
      change TopologicalSpace.OpenCover.FullCech.refine ρ _ _
        (TopologicalSpace.OpenCover.FullCech.differential V.family _ _ _) = 0
      rw [classCup_isCocycle f V.family x y hx hy, map_zero]
    rw [← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (hdiff x₁ hx₁),
      ← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (hdiff x₂ hx₂)]
    refine classToRefined_eq_of_sub_cast (m := n + c) (by omega) H1.symm _ _ _ _
      (classCup f W.family n b c d e y') ?_
    rw [classCup_refine, classCup_refine, ← LinearMap.sub_apply, ← map_sub, he, hCL]
    exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm

/-- The class of `x ⋆ y` depends only on the class of the cocycle `y`. -/
private theorem classToRefined_classCup_right {a b c d : ℕ} (V : TopologicalSpace.OpenCover.SetOpenCover Y)
    (x : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f b) a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) a x = 0)
    (y₁ y₂ : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f d) c)
    (hy₁ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) c y₁ = 0)
    (hy₂ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) c y₂ = 0)
    (hcl : TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f d) V c y₁ hy₁ =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f d) V c y₂ hy₂) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d x y₁) (classCup_isCocycle f V.family x y₁ hx hy₁) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d x y₂) (classCup_isCocycle f V.family x y₂ hx hy₂) := by
  have hdiff : ∀ {W : TopologicalSpace.OpenCover.SetOpenCover Y}
      (ρ : TopologicalSpace.OpenCover.Refinement W.family V.family)
      (y : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f d) c),
      TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) c y = 0 →
      TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (b + d)) (a + c)
        (TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (a + c)
          (classCup f V.family a b c d x y)) = 0 := by
    intro W ρ y hy
    have := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
      (preCohomology f (b + d)) (a + c)) (classCup f V.family a b c d x y)
    refine this.symm.trans ?_
    change TopologicalSpace.OpenCover.FullCech.refine ρ _ _
      (TopologicalSpace.OpenCover.FullCech.differential V.family _ _ _) = 0
    rw [classCup_isCocycle f V.family x y hx hy, map_zero]
  cases c with
  | zero =>
    obtain ⟨W, ρ, hρ⟩ := exists_refine_eq_of_classToRefined_eq y₁ y₂ hy₁ hy₂ hcl
    have e : TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (a + 0)
        (classCup f V.family a b 0 d x y₁) =
        TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f (b + d)) (a + 0)
          (classCup f V.family a b 0 d x y₂) := by
      rw [classCup_refine, classCup_refine, hρ]
    rw [← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (hdiff ρ y₁ hy₁),
      ← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (hdiff ρ y₂ hy₂)]
    exact TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W _ e _ _
  | succ n =>
    obtain ⟨W, ρ, e, he⟩ := exists_refine_sub_eq_of_classToRefined_eq y₁ y₂ hy₁ hy₂ hcl
    let x' := TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f b) a x
    have hx' : TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f b) a x' = 0 := by
      have := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
        (preCohomology f b) a) x
      refine this.symm.trans ?_
      change TopologicalSpace.OpenCover.FullCech.refine ρ _ _
        (TopologicalSpace.OpenCover.FullCech.differential V.family _ _ _) = 0
      rw [hx, map_zero]
    have H2 : TopologicalSpace.OpenCover.FullCech.cochains W.family (preCohomology f (b + d)) (a + (n + 1)) =
        TopologicalSpace.OpenCover.FullCech.cochains W.family (preCohomology f (b + d)) (a + n + 1) := by
      congr 1
    have hCL := classCup_differential f W.family x' e (by congr 1; omega) H2
    rw [hx', map_zero, LinearMap.zero_apply, cast_zero_cech W.family (by omega), zero_add] at hCL
    rw [← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (hdiff ρ y₁ hy₁),
      ← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ ρ _ _ _ (hdiff ρ y₂ hy₂)]
    refine classToRefined_eq_of_sub_cast (m := a + n) (by omega) H2.symm _ _ _ _
      ((-1 : ℤ) ^ (a + b) • classCup f W.family a b n d x' e) ?_
    rw [classCup_refine, classCup_refine, ← map_sub, he, map_zsmul, hCL,
      neg_one_pow_smul_smul]
    exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm

end ClassCupCongr

/-! ## Representatives of the singular page-two terms and their products -/

/-- Representatives of the singular page-two term `Ȟᵃ(Y; Hᵇ)`: a set-valued cover with a Čech
`a`-cochain of singular `b`-cocycles whose vertical class is a Čech cocycle. -/
def PageRepresentative {X Y : TopCat.{0}} (f : X ⟶ Y) (a b : ℕ) : Type :=
  Σ U : TopologicalSpace.OpenCover.SetOpenCover Y,
  { z : TopologicalSpace.OpenCover.FullCech.cochains U.family ((singularPresheafComplex f).X b) a //
    ∃ hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d b (b + 1)) a z = 0,
      TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f b) a (verticalClass f U.family a b z hz) = 0 }

/-- The class of a page representative in the singular page-two term. -/
def pageRepresentativeClass {X Y : TopCat.{0}} (f : X ⟶ Y) (a b : ℕ) (r : PageRepresentative f a b) : singularPageTwo f a b :=
  TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) r.1 a
    (verticalClass f r.1.family a b r.2.val r.2.property.choose) r.2.property.choose_spec

/-- Every class of the singular page-two term is the class of a page representative: lift the
components of a Čech cocycle of classes to singular cocycles on the same cover. -/
theorem pageRepresentativeClass_surjective {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (a b : ℕ) :
    Function.Surjective (pageRepresentativeClass f a b) := by
  intro x
  obtain ⟨U, c, rfl⟩ :=
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology_exists_cocycle_rep (preCohomology f b) a x
  let c' : TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f b) a :=
    (TopologicalSpace.OpenCover.FullCech.fromOrdered (preCohomology f b) U).f a c.1
  have hc' : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f b) a c' = 0 :=
    (ConcreteCategory.congr_hom
      (TopologicalSpace.OpenCover.FullCech.fromOrderedDegree_differential (preCohomology f b) U a) c.1).trans
      ((congrArg (fun y => TopologicalSpace.OpenCover.FullCech.fromOrderedDegree (preCohomology f b) U (a + 1) y)
        (AddMonoidHom.mem_ker.1 c.2)).trans (map_zero _))
  obtain ⟨z, hz, hzc⟩ := exists_verticalClass_eq f U.family c'
  refine ⟨⟨U, ⟨z, hz, hzc ▸ hc'⟩⟩, ?_⟩
  change TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) U a
    (verticalClass f U.family a b z _) _ = _
  rw [TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ U a hzc _ hc',
    TopologicalSpace.OpenCover.FullCech.classToRefined_eq]
  congr 2
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f a) (TopologicalSpace.OpenCover.FullCech.fromOrdered_toOrdered (preCohomology f b) U)) c.1

/-- The vertical class of the product of two page representatives on the common refinement of
their covers is a Čech cocycle. -/
private theorem pageRepresentativeProduct_spec {X Y : TopCat.{0}} (f : X ⟶ Y) (a b c d : ℕ)
    (r : PageRepresentative f a b) (s : PageRepresentative f c d) :
    ∃ hz : TopologicalSpace.OpenCover.FullCech.coefficientMap
        (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family
        ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c)
        (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family a b c d
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 s.1)
            ((singularPresheafComplex f).X b) a r.2.val)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 s.1)
            ((singularPresheafComplex f).X d) c s.2.val)) = 0,
      TopologicalSpace.OpenCover.FullCech.differential
        (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family
        (preCohomology f (b + d)) (a + c)
        (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family
          (a + c) (b + d) _ hz) = 0 := by
  let W := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1
  let i := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 s.1
  let j := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 s.1
  have hz := refine_isVerticalCocycle f i r.2.val r.2.property.choose
  have hw := refine_isVerticalCocycle f j s.2.val s.2.property.choose
  refine ⟨cechCup_isVerticalCocycle f W.family _ hz _ hw, ?_⟩
  rw [verticalClass_cechCup f W.family a b c d _ hz _ hw]
  exact classCup_isCocycle f W.family _ _
    (refine_differential_verticalClass f r.1.family i r.2.val _ r.2.property.choose_spec)
    (refine_differential_verticalClass f s.1.family j s.2.val _ s.2.property.choose_spec)

/-- The product of two page representatives: the signed cup product of their cochains on the
common refinement of their covers. -/
def pageRepresentativeProduct {X Y : TopCat.{0}} (f : X ⟶ Y) (a b c d : ℕ)
    (r : PageRepresentative f a b) (s : PageRepresentative f c d) : PageRepresentative f (a + c) (b + d) :=
  ⟨TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1,
  ⟨cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family a b c d
    (TopologicalSpace.OpenCover.FullCech.refine (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 s.1) ((singularPresheafComplex f).X b) a r.2.val)
    (TopologicalSpace.OpenCover.FullCech.refine (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 s.1) ((singularPresheafComplex f).X d) c s.2.val),
    by exact pageRepresentativeProduct_spec f a b c d r s⟩⟩

/-- The class of a product of page representatives, unfolded. -/
private theorem pageRepresentativeClass_product_def {X Y : TopCat.{0}} (f : X ⟶ Y) {a b c d : ℕ}
    (r : PageRepresentative f a b) (s : PageRepresentative f c d) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d))
        (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1) (a + c)
        (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family (a + c) (b + d)
          (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1).family a b c d
            (TopologicalSpace.OpenCover.FullCech.refine
              (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 s.1) _ a r.2.val)
            (TopologicalSpace.OpenCover.FullCech.refine
              (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 s.1) _ c s.2.val))
          (pageRepresentativeProduct_spec f a b c d r s).choose)
        (pageRepresentativeProduct_spec f a b c d r s).choose_spec :=
  rfl

section ProductClasses

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- Pullback along a refinement preserves Čech cocycles. -/
private theorem refine_isCocycle {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {ι κ : Type}
    {U : ι → Opens Y} {V : κ → Opens Y} (ρ : TopologicalSpace.OpenCover.Refinement V U) {a : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U P a x = 0) :
    TopologicalSpace.OpenCover.FullCech.differential V P a
      (TopologicalSpace.OpenCover.FullCech.refine ρ P a x) = 0 := by
  have := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ P a) x
  refine this.symm.trans ?_
  change TopologicalSpace.OpenCover.FullCech.refine ρ P (a + 1)
    (TopologicalSpace.OpenCover.FullCech.differential U P a x) = 0
  rw [hx, map_zero]

/-- The class of the product of two refined cocycles of classes may be computed on any further
refinement. -/
private theorem classToRefined_classCup_refine {a b c d : ℕ} {U₁ U₂ : TopologicalSpace.OpenCover.SetOpenCover Y}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U₁.family (preCohomology f b) a)
    (y : TopologicalSpace.OpenCover.FullCech.cochains U₂.family (preCohomology f d) c)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U₁.family (preCohomology f b) a x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U₂.family (preCohomology f d) c y = 0)
    {V V' : TopologicalSpace.OpenCover.SetOpenCover Y}
    (i : TopologicalSpace.OpenCover.Refinement V.family U₁.family)
    (j : TopologicalSpace.OpenCover.Refinement V.family U₂.family)
    (k : TopologicalSpace.OpenCover.Refinement V'.family V.family) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d (TopologicalSpace.OpenCover.FullCech.refine i _ a x)
          (TopologicalSpace.OpenCover.FullCech.refine j _ c y))
        (classCup_isCocycle f V.family _ _ (refine_isCocycle i x hx) (refine_isCocycle j y hy)) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V' (a + c)
        (classCup f V'.family a b c d (TopologicalSpace.OpenCover.FullCech.refine (i.comp k) _ a x)
          (TopologicalSpace.OpenCover.FullCech.refine (j.comp k) _ c y))
        (classCup_isCocycle f V'.family _ _ (refine_isCocycle (i.comp k) x hx)
          (refine_isCocycle (j.comp k) y hy)) := by
  have e : TopologicalSpace.OpenCover.FullCech.refine k (preCohomology f (b + d)) (a + c)
      (classCup f V.family a b c d (TopologicalSpace.OpenCover.FullCech.refine i _ a x)
        (TopologicalSpace.OpenCover.FullCech.refine j _ c y)) =
      classCup f V'.family a b c d (TopologicalSpace.OpenCover.FullCech.refine (i.comp k) _ a x)
        (TopologicalSpace.OpenCover.FullCech.refine (j.comp k) _ c y) := by
    rw [classCup_refine, ← TopologicalSpace.OpenCover.FullCech.refine_comp,
      ← TopologicalSpace.OpenCover.FullCech.refine_comp]
    rfl
  rw [← TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ k (a + c) _ _
    (refine_isCocycle k _ (classCup_isCocycle f V.family _ _ (refine_isCocycle i x hx)
      (refine_isCocycle j y hy)))]
  exact TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V' _ e _ _

/-- The class of the product of two cocycles of classes, refined to a common cover, does not
depend on the common cover or on the refinements. -/
private theorem classToRefined_classCup_independent {a b c d : ℕ}
    {U₁ U₂ : TopologicalSpace.OpenCover.SetOpenCover Y}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U₁.family (preCohomology f b) a)
    (y : TopologicalSpace.OpenCover.FullCech.cochains U₂.family (preCohomology f d) c)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U₁.family (preCohomology f b) a x = 0)
    (hy : TopologicalSpace.OpenCover.FullCech.differential U₂.family (preCohomology f d) c y = 0)
    {V₁ V₂ : TopologicalSpace.OpenCover.SetOpenCover Y}
    (i₁ : TopologicalSpace.OpenCover.Refinement V₁.family U₁.family)
    (j₁ : TopologicalSpace.OpenCover.Refinement V₁.family U₂.family)
    (i₂ : TopologicalSpace.OpenCover.Refinement V₂.family U₁.family)
    (j₂ : TopologicalSpace.OpenCover.Refinement V₂.family U₂.family) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V₁ (a + c)
        (classCup f V₁.family a b c d (TopologicalSpace.OpenCover.FullCech.refine i₁ _ a x)
          (TopologicalSpace.OpenCover.FullCech.refine j₁ _ c y))
        (classCup_isCocycle f V₁.family _ _ (refine_isCocycle i₁ x hx) (refine_isCocycle j₁ y hy)) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V₂ (a + c)
        (classCup f V₂.family a b c d (TopologicalSpace.OpenCover.FullCech.refine i₂ _ a x)
          (TopologicalSpace.OpenCover.FullCech.refine j₂ _ c y))
        (classCup_isCocycle f V₂.family _ _ (refine_isCocycle i₂ x hx) (refine_isCocycle j₂ y hy)) := by
  let V₃ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement V₁ V₂
  let k₁ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft V₁ V₂
  let k₂ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight V₁ V₂
  rw [classToRefined_classCup_refine f x y hx hy i₁ j₁ k₁,
    classToRefined_classCup_refine f x y hx hy i₂ j₂ k₂]
  have hxx : TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) V₃ a
      (TopologicalSpace.OpenCover.FullCech.refine (i₁.comp k₁) _ a x) (refine_isCocycle _ x hx) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) V₃ a
        (TopologicalSpace.OpenCover.FullCech.refine (i₂.comp k₂) _ a x) (refine_isCocycle _ x hx) :=
    (TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ _ a x hx _).trans
      (TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ _ a x hx _).symm
  have hyy : TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f d) V₃ c
      (TopologicalSpace.OpenCover.FullCech.refine (j₁.comp k₁) _ c y) (refine_isCocycle _ y hy) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f d) V₃ c
        (TopologicalSpace.OpenCover.FullCech.refine (j₂.comp k₂) _ c y) (refine_isCocycle _ y hy) :=
    (TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ _ c y hy _).trans
      (TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ _ c y hy _).symm
  exact (classToRefined_classCup_left f V₃ _ _ _ _ _ (refine_isCocycle _ y hy) hxx).trans
    (classToRefined_classCup_right f V₃ _ (refine_isCocycle _ x hx) _ _ _ _ hyy)

end ProductClasses

section ProductFormula

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The class of the vertical class of a product of refined cochains of singular cocycles is the
class of the sectionwise product of their vertical classes, refined to any common cover. -/
private theorem classToRefined_verticalClass_cechCup {a b c d : ℕ}
    {U₁ U₂ W V : TopologicalSpace.OpenCover.SetOpenCover Y}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U₁.family ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U₁.family ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hδz : TopologicalSpace.OpenCover.FullCech.differential U₁.family (preCohomology f b) a
      (verticalClass f U₁.family a b z hz) = 0)
    (w : TopologicalSpace.OpenCover.FullCech.cochains U₂.family ((singularPresheafComplex f).X d) c)
    (hw : TopologicalSpace.OpenCover.FullCech.coefficientMap U₂.family ((singularPresheafComplex f).d d (d + 1)) c w = 0)
    (hδw : TopologicalSpace.OpenCover.FullCech.differential U₂.family (preCohomology f d) c
      (verticalClass f U₂.family c d w hw) = 0)
    (i0 : TopologicalSpace.OpenCover.Refinement W.family U₁.family)
    (j0 : TopologicalSpace.OpenCover.Refinement W.family U₂.family)
    (i : TopologicalSpace.OpenCover.Refinement V.family U₁.family)
    (j : TopologicalSpace.OpenCover.Refinement V.family U₂.family)
    (hzw : TopologicalSpace.OpenCover.FullCech.coefficientMap W.family
      ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c)
      (cechCup f W.family a b c d (TopologicalSpace.OpenCover.FullCech.refine i0 _ a z)
        (TopologicalSpace.OpenCover.FullCech.refine j0 _ c w)) = 0)
    (hδzw : TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (b + d)) (a + c)
      (verticalClass f W.family (a + c) (b + d) _ hzw) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) W (a + c)
        (verticalClass f W.family (a + c) (b + d) _ hzw) hδzw =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d
          (TopologicalSpace.OpenCover.FullCech.refine i _ a (verticalClass f U₁.family a b z hz))
          (TopologicalSpace.OpenCover.FullCech.refine j _ c (verticalClass f U₂.family c d w hw)))
        (classCup_isCocycle f V.family _ _ (refine_isCocycle i _ hδz) (refine_isCocycle j _ hδw)) := by
  have hz0 := refine_isVerticalCocycle f i0 z hz
  have hw0 := refine_isVerticalCocycle f j0 w hw
  have e := (verticalClass_cechCup f W.family a b c d _ hz0 _ hw0 hzw).trans
    (congrArg₂ (fun x y => classCup f W.family a b c d x y) (verticalClass_refine f U₁.family i0 z hz hz0)
      (verticalClass_refine f U₂.family j0 w hw hw0))
  refine (TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W _ e _
    (classCup_isCocycle f W.family _ _ (refine_isCocycle i0 _ hδz)
      (refine_isCocycle j0 _ hδw))).trans ?_
  exact classToRefined_classCup_independent f _ _ hδz hδw i0 j0 i j

/-- The class of the product of two page representatives is the class of the sectionwise product
of their vertical classes, refined to any common cover. -/
private theorem pageRepresentativeClass_product_eq {a b c d : ℕ}
    (r : PageRepresentative f a b) (s : PageRepresentative f c d)
    {V : TopologicalSpace.OpenCover.SetOpenCover Y}
    (i : TopologicalSpace.OpenCover.Refinement V.family r.1.family)
    (j : TopologicalSpace.OpenCover.Refinement V.family s.1.family) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
        (classCup f V.family a b c d
          (TopologicalSpace.OpenCover.FullCech.refine i _ a
            (verticalClass f r.1.family a b r.2.val r.2.property.choose))
          (TopologicalSpace.OpenCover.FullCech.refine j _ c
            (verticalClass f s.1.family c d s.2.val s.2.property.choose)))
        (classCup_isCocycle f V.family _ _ (refine_isCocycle i _ r.2.property.choose_spec)
          (refine_isCocycle j _ s.2.property.choose_spec)) :=
  classToRefined_verticalClass_cechCup f r.2.val r.2.property.choose r.2.property.choose_spec
    s.2.val s.2.property.choose s.2.property.choose_spec _ _ i j _ _

/-- The class of a page representative is the class of its vertical class refined to any
finer cover. -/
private theorem pageRepresentativeClass_eq_refine {a b : ℕ} (r : PageRepresentative f a b)
    {V : TopologicalSpace.OpenCover.SetOpenCover Y}
    (i : TopologicalSpace.OpenCover.Refinement V.family r.1.family) :
    pageRepresentativeClass f a b r =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) V a
        (TopologicalSpace.OpenCover.FullCech.refine i _ a
          (verticalClass f r.1.family a b r.2.val r.2.property.choose))
        (refine_isCocycle i _ r.2.property.choose_spec) :=
  (TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ i a _ _ _).symm

/-- Page representatives with the same classes have products with the same class. -/
theorem pageRepresentativeProduct_congr {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (a b c d : ℕ)
    (r r' : PageRepresentative f a b) (s s' : PageRepresentative f c d)
    (hr : pageRepresentativeClass f a b r = pageRepresentativeClass f a b r')
    (hs : pageRepresentativeClass f c d s = pageRepresentativeClass f c d s') :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s) =
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r' s') := by
  let V₁ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1
  let V₂ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r'.1 s'.1
  let V := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement V₁ V₂
  let k₁ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft V₁ V₂
  let k₂ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight V₁ V₂
  let i := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 s.1).comp k₁
  let j := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 s.1).comp k₁
  let i' := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r'.1 s'.1).comp k₂
  let j' := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r'.1 s'.1).comp k₂
  have hx := (pageRepresentativeClass_eq_refine f r i).symm.trans
    (hr.trans (pageRepresentativeClass_eq_refine f r' i'))
  have hy := (pageRepresentativeClass_eq_refine f s j).symm.trans
    (hs.trans (pageRepresentativeClass_eq_refine f s' j'))
  exact (pageRepresentativeClass_product_eq f r s i j).trans
    (((classToRefined_classCup_left f V _ _ _ _ _ (refine_isCocycle j _ s.2.property.choose_spec) hx).trans
      (classToRefined_classCup_right f V _ (refine_isCocycle i' _ r'.2.property.choose_spec) _ _ _ _ hy)).trans
      (pageRepresentativeClass_product_eq f r' s' i' j').symm)

/-- The class of a product is linear in the class of the first factor. -/
private theorem pageRepresentativeProduct_linear_left {a b c d : ℕ}
    (r₁ r₂ r₃ : PageRepresentative f a b) (s : PageRepresentative f c d) (k₁ k₂ : ℤ)
    (h : pageRepresentativeClass f a b r₃ =
      k₁ • pageRepresentativeClass f a b r₁ + k₂ • pageRepresentativeClass f a b r₂) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r₃ s) =
      k₁ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r₁ s) +
        k₂ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r₂ s) := by
  let V₁ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r₁.1 r₂.1
  let V₂ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r₃.1 s.1
  let V := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement V₁ V₂
  let i₁ := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r₁.1 r₂.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft V₁ V₂)
  let i₂ := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r₁.1 r₂.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft V₁ V₂)
  let i₃ := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r₃.1 s.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight V₁ V₂)
  let j := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r₃.1 s.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight V₁ V₂)
  let x₁ := TopologicalSpace.OpenCover.FullCech.refine i₁ (preCohomology f b) a
    (verticalClass f r₁.1.family a b r₁.2.val r₁.2.property.choose)
  let x₂ := TopologicalSpace.OpenCover.FullCech.refine i₂ (preCohomology f b) a
    (verticalClass f r₂.1.family a b r₂.2.val r₂.2.property.choose)
  let x₃ := TopologicalSpace.OpenCover.FullCech.refine i₃ (preCohomology f b) a
    (verticalClass f r₃.1.family a b r₃.2.val r₃.2.property.choose)
  let y := TopologicalSpace.OpenCover.FullCech.refine j (preCohomology f d) c
    (verticalClass f s.1.family c d s.2.val s.2.property.choose)
  have hx₁ := refine_isCocycle i₁ _ r₁.2.property.choose_spec
  have hx₂ := refine_isCocycle i₂ _ r₂.2.property.choose_spec
  have hx₃ := refine_isCocycle i₃ _ r₃.2.property.choose_spec
  have hy := refine_isCocycle j _ s.2.property.choose_spec
  have hsum : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) a
      (k₁ • x₁ + k₂ • x₂) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, hx₁, hx₂, smul_zero, smul_zero, add_zero]
  have hsx : k₁ • pageRepresentativeClass f a b r₁ + k₂ • pageRepresentativeClass f a b r₂ =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) V a (k₁ • x₁ + k₂ • x₂) hsum :=
    ((congrArg₂ (fun p q => k₁ • p + k₂ • q) (pageRepresentativeClass_eq_refine f r₁ i₁)
      (pageRepresentativeClass_eq_refine f r₂ i₂)).trans
      (classToRefined_linComb k₁ k₂ x₁ x₂ hx₁ hx₂ hsum).symm)
  have hcl := (pageRepresentativeClass_eq_refine f r₃ i₃).symm.trans (h.trans hsx)
  have hl := classToRefined_classCup_left f V _ _ hx₃ hsum y hy hcl
  have e : classCup f V.family a b c d (k₁ • x₁ + k₂ • x₂) y =
      k₁ • classCup f V.family a b c d x₁ y + k₂ • classCup f V.family a b c d x₂ y := by
    rw [map_add, map_zsmul, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  have hc₁ := classCup_isCocycle f V.family x₁ y hx₁ hy
  have hc₂ := classCup_isCocycle f V.family x₂ y hx₂ hy
  have hsum' : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (b + d)) (a + c)
      (k₁ • classCup f V.family a b c d x₁ y + k₂ • classCup f V.family a b c d x₂ y) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, hc₁, hc₂, smul_zero, smul_zero, add_zero]
  have hend : TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
      (k₁ • classCup f V.family a b c d x₁ y + k₂ • classCup f V.family a b c d x₂ y) hsum' =
      k₁ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r₁ s) +
        k₂ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r₂ s) :=
    (classToRefined_linComb k₁ k₂ _ _ hc₁ hc₂ hsum').trans
      (congrArg₂ (fun p q => k₁ • p + k₂ • q) (pageRepresentativeClass_product_eq f r₁ s i₁ j).symm
        (pageRepresentativeClass_product_eq f r₂ s i₂ j).symm)
  exact (pageRepresentativeClass_product_eq f r₃ s i₃ j).trans (hl.trans
    ((TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V _ e _ hsum').trans hend))

/-- The class of a product is linear in the class of the second factor. -/
private theorem pageRepresentativeProduct_linear_right {a b c d : ℕ}
    (r : PageRepresentative f a b) (s₁ s₂ s₃ : PageRepresentative f c d) (k₁ k₂ : ℤ)
    (h : pageRepresentativeClass f c d s₃ =
      k₁ • pageRepresentativeClass f c d s₁ + k₂ • pageRepresentativeClass f c d s₂) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s₃) =
      k₁ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s₁) +
        k₂ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s₂) := by
  let V₁ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement s₁.1 s₂.1
  let V₂ := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement s₃.1 r.1
  let V := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement V₁ V₂
  let j₁ := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft s₁.1 s₂.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft V₁ V₂)
  let j₂ := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight s₁.1 s₂.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft V₁ V₂)
  let j₃ := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft s₃.1 r.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight V₁ V₂)
  let i := (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight s₃.1 r.1).comp
    (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight V₁ V₂)
  let y₁ := TopologicalSpace.OpenCover.FullCech.refine j₁ (preCohomology f d) c
    (verticalClass f s₁.1.family c d s₁.2.val s₁.2.property.choose)
  let y₂ := TopologicalSpace.OpenCover.FullCech.refine j₂ (preCohomology f d) c
    (verticalClass f s₂.1.family c d s₂.2.val s₂.2.property.choose)
  let y₃ := TopologicalSpace.OpenCover.FullCech.refine j₃ (preCohomology f d) c
    (verticalClass f s₃.1.family c d s₃.2.val s₃.2.property.choose)
  let x := TopologicalSpace.OpenCover.FullCech.refine i (preCohomology f b) a
    (verticalClass f r.1.family a b r.2.val r.2.property.choose)
  have hy₁ := refine_isCocycle j₁ _ s₁.2.property.choose_spec
  have hy₂ := refine_isCocycle j₂ _ s₂.2.property.choose_spec
  have hy₃ := refine_isCocycle j₃ _ s₃.2.property.choose_spec
  have hx := refine_isCocycle i _ r.2.property.choose_spec
  have hsum : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) c
      (k₁ • y₁ + k₂ • y₂) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, hy₁, hy₂, smul_zero, smul_zero, add_zero]
  have hsy : k₁ • pageRepresentativeClass f c d s₁ + k₂ • pageRepresentativeClass f c d s₂ =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f d) V c (k₁ • y₁ + k₂ • y₂) hsum :=
    ((congrArg₂ (fun p q => k₁ • p + k₂ • q) (pageRepresentativeClass_eq_refine f s₁ j₁)
      (pageRepresentativeClass_eq_refine f s₂ j₂)).trans
      (classToRefined_linComb k₁ k₂ y₁ y₂ hy₁ hy₂ hsum).symm)
  have hcl := (pageRepresentativeClass_eq_refine f s₃ j₃).symm.trans (h.trans hsy)
  have hr := classToRefined_classCup_right f V x hx _ _ hy₃ hsum hcl
  have e : classCup f V.family a b c d x (k₁ • y₁ + k₂ • y₂) =
      k₁ • classCup f V.family a b c d x y₁ + k₂ • classCup f V.family a b c d x y₂ := by
    rw [map_add, map_zsmul, map_zsmul]
  have hc₁ := classCup_isCocycle f V.family x y₁ hx hy₁
  have hc₂ := classCup_isCocycle f V.family x y₂ hx hy₂
  have hsum' : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (b + d)) (a + c)
      (k₁ • classCup f V.family a b c d x y₁ + k₂ • classCup f V.family a b c d x y₂) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, hc₁, hc₂, smul_zero, smul_zero, add_zero]
  have hend : TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V (a + c)
      (k₁ • classCup f V.family a b c d x y₁ + k₂ • classCup f V.family a b c d x y₂) hsum' =
      k₁ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s₁) +
        k₂ • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s₂) :=
    (classToRefined_linComb k₁ k₂ _ _ hc₁ hc₂ hsum').trans
      (congrArg₂ (fun p q => k₁ • p + k₂ • q) (pageRepresentativeClass_product_eq f r s₁ i j₁).symm
        (pageRepresentativeClass_product_eq f r s₂ i j₂).symm)
  exact (pageRepresentativeClass_product_eq f r s₃ i j₃).trans (hr.trans
    ((TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V _ e _ hsum').trans hend))

end ProductFormula

/-- The product of chosen representatives of two classes is additive in the second class. -/
private theorem chosenProduct_add_right {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y]
    (a b c d : ℕ) (x : singularPageTwo f a b) (y y' : singularPageTwo f c d) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
        (Classical.choose (pageRepresentativeClass_surjective f a b x))
        (Classical.choose (pageRepresentativeClass_surjective f c d (y + y')))) =
      pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
          (Classical.choose (pageRepresentativeClass_surjective f a b x))
          (Classical.choose (pageRepresentativeClass_surjective f c d y))) +
        pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
          (Classical.choose (pageRepresentativeClass_surjective f a b x))
          (Classical.choose (pageRepresentativeClass_surjective f c d y'))) := by
  have := pageRepresentativeProduct_linear_right f
    (Classical.choose (pageRepresentativeClass_surjective f a b x))
    (Classical.choose (pageRepresentativeClass_surjective f c d y))
    (Classical.choose (pageRepresentativeClass_surjective f c d y'))
    (Classical.choose (pageRepresentativeClass_surjective f c d (y + y'))) 1 1 (by
    rw [Classical.choose_spec (pageRepresentativeClass_surjective f c d (y + y')),
      Classical.choose_spec (pageRepresentativeClass_surjective f c d y),
      Classical.choose_spec (pageRepresentativeClass_surjective f c d y'), one_smul, one_smul])
  rwa [one_smul, one_smul] at this

private theorem chosenProduct_smul_right {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y]
    (a b c d : ℕ) (x : singularPageTwo f a b) (k : ℤ) (y : singularPageTwo f c d) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
        (Classical.choose (pageRepresentativeClass_surjective f a b x))
        (Classical.choose (pageRepresentativeClass_surjective f c d (k • y)))) =
      k • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
          (Classical.choose (pageRepresentativeClass_surjective f a b x))
          (Classical.choose (pageRepresentativeClass_surjective f c d y))) := by
  have := pageRepresentativeProduct_linear_right f
    (Classical.choose (pageRepresentativeClass_surjective f a b x))
    (Classical.choose (pageRepresentativeClass_surjective f c d y))
    (Classical.choose (pageRepresentativeClass_surjective f c d y))
    (Classical.choose (pageRepresentativeClass_surjective f c d (k • y))) k 0 (by
    rw [Classical.choose_spec (pageRepresentativeClass_surjective f c d (k • y)),
      Classical.choose_spec (pageRepresentativeClass_surjective f c d y), zero_smul, add_zero])
  rwa [zero_smul, add_zero] at this

private theorem chosenProduct_add_left {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y]
    (a b c d : ℕ) (x x' : singularPageTwo f a b) (y : singularPageTwo f c d) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
        (Classical.choose (pageRepresentativeClass_surjective f a b (x + x')))
        (Classical.choose (pageRepresentativeClass_surjective f c d y))) =
      pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
          (Classical.choose (pageRepresentativeClass_surjective f a b x))
          (Classical.choose (pageRepresentativeClass_surjective f c d y))) +
        pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
          (Classical.choose (pageRepresentativeClass_surjective f a b x'))
          (Classical.choose (pageRepresentativeClass_surjective f c d y))) := by
  have := pageRepresentativeProduct_linear_left f
    (Classical.choose (pageRepresentativeClass_surjective f a b x))
    (Classical.choose (pageRepresentativeClass_surjective f a b x'))
    (Classical.choose (pageRepresentativeClass_surjective f a b (x + x')))
    (Classical.choose (pageRepresentativeClass_surjective f c d y)) 1 1 (by
    rw [Classical.choose_spec (pageRepresentativeClass_surjective f a b (x + x')),
      Classical.choose_spec (pageRepresentativeClass_surjective f a b x),
      Classical.choose_spec (pageRepresentativeClass_surjective f a b x'), one_smul, one_smul])
  rwa [one_smul, one_smul] at this

private theorem chosenProduct_smul_left {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y]
    (a b c d : ℕ) (k : ℤ) (x : singularPageTwo f a b) (y : singularPageTwo f c d) :
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
        (Classical.choose (pageRepresentativeClass_surjective f a b (k • x)))
        (Classical.choose (pageRepresentativeClass_surjective f c d y))) =
      k • pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d
          (Classical.choose (pageRepresentativeClass_surjective f a b x))
          (Classical.choose (pageRepresentativeClass_surjective f c d y))) := by
  have := pageRepresentativeProduct_linear_left f
    (Classical.choose (pageRepresentativeClass_surjective f a b x))
    (Classical.choose (pageRepresentativeClass_surjective f a b x))
    (Classical.choose (pageRepresentativeClass_surjective f a b (k • x)))
    (Classical.choose (pageRepresentativeClass_surjective f c d y)) k 0 (by
    rw [Classical.choose_spec (pageRepresentativeClass_surjective f a b (k • x)),
      Classical.choose_spec (pageRepresentativeClass_surjective f a b x), zero_smul, add_zero])
  rwa [zero_smul, add_zero] at this

/-- The product of the singular page-two terms, `Ȟᵃ(Y; Hᵇ) × Ȟᶜ(Y; Hᵈ) → Ȟᵉ(Y; Hᵍ)` for
`a + c = e`, `b + d = g`: the class of the product of representatives. -/
def singularPageProduct {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g) :
    singularPageTwo f a b →ₗ[ℤ] singularPageTwo f c d →ₗ[ℤ] singularPageTwo f e g := by
  subst e
  subst g
  exact
    { toFun := fun x =>
        { toFun := fun y => pageRepresentativeClass f (a + c) (b + d)
            (pageRepresentativeProduct f a b c d
              (Classical.choose (pageRepresentativeClass_surjective f a b x))
              (Classical.choose (pageRepresentativeClass_surjective f c d y)))
          map_add' := fun y y' => by exact chosenProduct_add_right f a b c d x y y'
          map_smul' := fun k y => by exact chosenProduct_smul_right f a b c d x k y }
      map_add' := fun x x' => by
        ext y
        exact chosenProduct_add_left f a b c d x x' y
      map_smul' := fun k x => by
        ext y
        exact chosenProduct_smul_left f a b c d k x y }

/-- The singular page product of the classes of two page representatives is the class of their
product. -/
theorem singularPageProduct_common_refinement {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (a b c d : ℕ)
    (r : PageRepresentative f a b) (s : PageRepresentative f c d) :
    singularPageProduct f a b c d (a + c) (b + d) rfl rfl
      (pageRepresentativeClass f a b r) (pageRepresentativeClass f c d s) =
    pageRepresentativeClass f (a + c) (b + d) (pageRepresentativeProduct f a b c d r s) :=
  pageRepresentativeProduct_congr f a b c d _ _ _ _
    (Classical.choose_spec (pageRepresentativeClass_surjective f a b _))
    (Classical.choose_spec (pageRepresentativeClass_surjective f c d _))

/-- On representatives on one cover, the singular page product is the class of the vertical
class of the signed cup product of the cochains. -/
theorem singularPageProduct_representatives {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y]
    (U : TopologicalSpace.OpenCover.SetOpenCover Y) (a b c d : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U.family ((singularPresheafComplex f).X b) a)
    (w : TopologicalSpace.OpenCover.FullCech.cochains U.family ((singularPresheafComplex f).X d) c)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hw : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d d (d + 1)) c w = 0)
    (hδz : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f b) a (verticalClass f U.family a b z hz) = 0)
    (hδw : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f d) c (verticalClass f U.family c d w hw) = 0)
    (hprod : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c)
      (cechCup f U.family a b c d z w) = 0)
    (hδprod : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f (b + d)) (a + c)
      (verticalClass f U.family (a + c) (b + d) (cechCup f U.family a b c d z w) hprod) = 0) :
    singularPageProduct f a b c d (a + c) (b + d) rfl rfl
      (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f b) U a (verticalClass f U.family a b z hz) hδz)
      (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f d) U c (verticalClass f U.family c d w hw) hδw) =
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) U (a + c)
      (verticalClass f U.family (a + c) (b + d) (cechCup f U.family a b c d z w) hprod) hδprod := by
  let r : PageRepresentative f a b := ⟨U, ⟨z, hz, hδz⟩⟩
  let s : PageRepresentative f c d := ⟨U, ⟨w, hw, hδw⟩⟩
  refine (singularPageProduct_common_refinement f a b c d r s).trans
    ((pageRepresentativeClass_product_eq f r s (TopologicalSpace.OpenCover.Refinement.refl U.family)
      (TopologicalSpace.OpenCover.Refinement.refl U.family)).trans ?_)
  have e : classCup f U.family a b c d
      (TopologicalSpace.OpenCover.FullCech.refine (TopologicalSpace.OpenCover.Refinement.refl U.family) _ a
        (verticalClass f U.family a b z hz))
      (TopologicalSpace.OpenCover.FullCech.refine (TopologicalSpace.OpenCover.Refinement.refl U.family) _ c
        (verticalClass f U.family c d w hw)) =
      verticalClass f U.family (a + c) (b + d) (cechCup f U.family a b c d z w) hprod := by
    rw [TopologicalSpace.OpenCover.FullCech.refine_id, TopologicalSpace.OpenCover.FullCech.refine_id,
      verticalClass_cechCup f U.family a b c d z hz w hw hprod]
    rfl
  exact TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ U _ e _ _

/-- The literal page product of the resolution Leray spectral sequence: the singular page product
transported along the page-two comparison. -/
def literalPageProduct {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y]
    (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g) :
    (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (a, b)) →ₗ[ℤ] (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (c, d)) →ₗ[ℤ] (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (e, g)) :=
  { toFun := fun x =>
      { toFun := fun y => pageTwoComparison f hLC I e g
          (singularPageProduct f a b c d e g ha hb
            ((pageTwoComparison f hLC I a b).symm x) ((pageTwoComparison f hLC I c d).symm y))
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

/-- The literal page product is the transported singular page product. -/
theorem literalPageProduct_eq_transport {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y]
    (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g)
    (x : (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (a, b))) (y : (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (c, d))) :
    literalPageProduct f hLC I a b c d e g ha hb x y =
    pageTwoComparison f hLC I e g
      (singularPageProduct f a b c d e g ha hb
        ((pageTwoComparison f hLC I a b).symm x) ((pageTwoComparison f hLC I c d).symm y)) :=
  rfl

/-! ## The derivation property of the page-two differential -/

section Derivation

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The signed cup product into a prescribed bidegree is the transported signed cup product. -/
private theorem cechCupTo_eq_cast {ι : Type} (U : ι → Opens Y) (a b c d e g : ℕ) (ha : a + c = e)
    (hb : b + d = g)
    (u : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (v : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b + d)) (a + c) =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X g) e) :
    cechCupTo f U a b c d e g ha hb u v = cast H (cechCup f U a b c d u v) := by
  subst ha hb
  rfl

/-- Vertical classes commute with transport along an equality of singular degrees. -/
private theorem verticalClass_castS {ι : Type} (U : ι → Opens Y) {a n n' : ℕ} (h : n = n')
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n (n + 1)) a z = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a)
    (H' : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f n') a)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n' (n' + 1)) a (cast H z) = 0) :
    verticalClass f U a n' (cast H z) hz' = cast H' (verticalClass f U a n z hz) := by
  subst h
  rfl

/-- Transport along an equality of singular degrees preserves cochains of singular cocycles. -/
private theorem castS_isVerticalCocycle {ι : Type} (U : ι → Opens Y) {a n n' : ℕ} (h : n = n')
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n (n + 1)) a z = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n' (n' + 1)) a (cast H z) = 0 := by
  subst h
  exact hz

/-- Classes in the refinement limit commute with transport along an equality of singular
degrees. -/
private theorem classToRefined_castS (U : TopologicalSpace.OpenCover.SetOpenCover Y) {a n n' : ℕ} (h : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f n) a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f n) a x = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f n') a)
    (hx' : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f n') a (cast H x) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f n') U a (cast H x) hx' =
      cast (congrArg (fun k => (singularPageTwo f a k : Type)) h)
        (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f n) U a x hx) := by
  subst h
  rfl

/-- The singular page product into a prescribed bidegree is the transported product. -/
private theorem singularPageProduct_eq_cast [CompactSpace Y] [T2Space Y] (a b c d e g : ℕ)
    (ha : a + c = e) (hb : b + d = g) (x : singularPageTwo f a b) (y : singularPageTwo f c d) :
    singularPageProduct f a b c d e g ha hb x y =
      cast (by subst ha hb; rfl)
        (singularPageProduct f a b c d (a + c) (b + d) rfl rfl x y) := by
  subst ha hb
  rfl

/-- Pullback along a refinement of a refined representative is a refined representative. -/
private theorem refine_representative_relation (q : ℕ) (R : RefinedRepresentative f q)
    {W : TopologicalSpace.OpenCover.SetOpenCover Y}
    (ρ : TopologicalSpace.OpenCover.Refinement W.family R.1.family) :
    TopologicalSpace.OpenCover.FullCech.differential W.family ((singularPresheafComplex f).X (q + 1)) 0
        (TopologicalSpace.OpenCover.FullCech.refine ρ _ 0 R.2.val.1) =
      TopologicalSpace.OpenCover.FullCech.coefficientMap W.family ((singularPresheafComplex f).d q (q + 1)) 1
        (TopologicalSpace.OpenCover.FullCech.refine ρ _ 1 R.2.val.2) := by
  have e1 := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential ρ
    ((singularPresheafComplex f).X (q + 1)) 0) R.2.val.1
  have e2 := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_coefficientMap ρ
    ((singularPresheafComplex f).X q) 1 ((singularPresheafComplex f).X (q + 1))
    ((singularPresheafComplex f).d q (q + 1))) R.2.val.2
  refine e1.symm.trans (Eq.trans ?_ e2)
  change TopologicalSpace.OpenCover.FullCech.refine ρ _ 1
      (TopologicalSpace.OpenCover.FullCech.differential R.1.family _ 0 R.2.val.1) =
    TopologicalSpace.OpenCover.FullCech.refine ρ _ 1
      (TopologicalSpace.OpenCover.FullCech.coefficientMap R.1.family _ 1 R.2.val.2)
  rw [R.2.property.2]

/-- The product of the first lifts of two refined representatives has Čech differential the
vertical differential of `z ⋆ h' + h ⋆ z'`. -/
private theorem product_relation {ι : Type} (U : ι → Opens Y) (q r : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (q + 1)) 0)
    (h : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X q) 1)
    (z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (r + 1)) 0)
    (h' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X r) 1)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + 1) (q + 1 + 1)) 0 z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (r + 1) (r + 1 + 1)) 0 z' = 0)
    (hh : TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (q + 1)) 0 z =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d q (q + 1)) 1 h)
    (hh' : TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (r + 1)) 0 z' =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d r (r + 1)) 1 h')
    (hN : q + 1 + (r + 1) = q + r + 1 + 1) :
    TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (q + r + 1 + 1)) 0
        (castC f U (rfl : 0 + 0 = 0) hN (cechCup f U 0 (q + 1) 0 (r + 1) z z')) =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 1
        (cechCupTo f U 0 (q + 1) 1 r 1 (q + r + 1) rfl (by omega) z h' +
          cechCupTo f U 1 q 0 (r + 1) 1 (q + r + 1) rfl (by omega) h z') := by
  have v1 := cechCup_vertical_differential f U 0 (q + 1) 1 r z h'
  have v2 := cechCup_vertical_differential f U 1 q 0 (r + 1) h z'
  rw [hz, map_zero, LinearMap.zero_apply, cast_zero_singular f U (by omega), smul_zero] at v1
  rw [hz', map_zero, cast_zero_singular f U (by omega), smul_zero] at v2
  simp only [zero_add] at v1
  simp only [add_zero] at v2
  rw [differential_castC, cechCup_horizontal_differential, hh, hh', cechCupTo_eq_castC,
    cechCupTo_eq_castC, map_add, coefficientMap_castC, coefficientMap_castC]
  simp (disch := omega) only [cast_eq_castC f U, castC_add, castC_smul, castC_castC] at v1 v2 ⊢
  let dh := TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d q (q + 1)) 1 h
  let dh' := TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d r (r + 1)) 1 h'
  have hA : q + 1 + (r + 1) = q + r + 1 + 1 := by omega
  let A := castC f U (rfl : (1 : ℕ) = 1) hA (cechCup f U 1 (q + 1) 0 (r + 1) dh z')
  let B := castC f U (rfl : (1 : ℕ) = 1) hA (cechCup f U 0 (q + 1) 1 (r + 1) z dh')
  have e1 : castC f U (rfl : (1 : ℕ) = 1) (show q + 1 + r + 1 = q + r + 1 + 1 by omega)
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (q + 1 + r) (q + 1 + r + 1)) 1 (cechCup f U 0 (q + 1) 1 r z h')) =
      (-1 : ℤ) ^ (q + 1) • B := by
    have v1' := congrArg (fun t => (-1 : ℤ) ^ 1 • t) v1
    simp only [neg_one_pow_smul_smul] at v1'
    rw [v1', smul_smul, ← pow_add, castC_smul, castC_castC,
      neg_one_pow_eq_of_mod (show (1 + (q + 1 + 1)) % 2 = (q + 1) % 2 by omega)]
  have e2 : castC f U (rfl : (1 : ℕ) = 1) (show q + (r + 1) + 1 = q + r + 1 + 1 by omega)
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (q + (r + 1)) (q + (r + 1) + 1)) 1 (cechCup f U 1 q 0 (r + 1) h z')) =
      A := by
    have v2' := congrArg (fun t => (-1 : ℤ) ^ 1 • t) v2
    simp only [neg_one_pow_smul_smul] at v2'
    rw [v2', castC_castC]
  change A + (-1 : ℤ) ^ (0 + (q + 1)) • B =
    castC f U (rfl : (1 : ℕ) = 1) (show q + 1 + r + 1 = q + r + 1 + 1 by omega)
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (q + 1 + r) (q + 1 + r + 1)) 1 (cechCup f U 0 (q + 1) 1 r z h')) +
    castC f U (rfl : (1 : ℕ) = 1) (show q + (r + 1) + 1 = q + r + 1 + 1 by omega)
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (q + (r + 1)) (q + (r + 1) + 1)) 1 (cechCup f U 1 q 0 (r + 1) h z'))
  have hs : (-1 : ℤ) ^ (0 + (q + 1)) = (-1 : ℤ) ^ (q + 1) := by rw [Nat.zero_add]
  rw [e1, e2, hs]
  exact add_comm _ _

private theorem castC_zero {ι : Type} (U : ι → Opens Y) {a a' n n' : ℕ} (ha : a = a') (hn : n = n') :
    castC f U ha hn 0 = 0 := by
  subst ha hn
  rfl

/-- The class of the vertical class of a transported cochain is the transported class. -/
private theorem classToRefined_verticalClass_castC (U : TopologicalSpace.OpenCover.SetOpenCover Y)
    {a a' n n' : ℕ} (ha : a = a') (hn : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U.family ((singularPresheafComplex f).X n) a)
    (hx : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d n (n + 1)) a x = 0)
    (hδ : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f n) a
      (verticalClass f U.family a n x hx) = 0)
    (hx' : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d n' (n' + 1)) a'
      (castC f U.family ha hn x) = 0)
    (hδ' : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f n') a'
      (verticalClass f U.family a' n' (castC f U.family ha hn x) hx') = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f n') U a'
        (verticalClass f U.family a' n' (castC f U.family ha hn x) hx') hδ' =
      cast (by subst ha hn; rfl)
        (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f n) U a
          (verticalClass f U.family a n x hx) hδ) := by
  subst ha hn
  rfl

private theorem differential_verticalClass_castC {ι : Type} (U : ι → Opens Y) {a a' n n' : ℕ}
    (ha : a = a') (hn : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a)
    (hx : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n (n + 1)) a x = 0)
    (hδ : TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f n) a
      (verticalClass f U a n x hx) = 0)
    (hx' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n' (n' + 1)) a'
      (castC f U ha hn x) = 0) :
    TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f n') a'
      (verticalClass f U a' n' (castC f U ha hn x) hx') = 0 := by
  subst ha hn
  exact hδ

/-- The refined representative of a product: on the common refinement of the covers, the first
lift `z ⋆ z'` and the second lift `z ⋆ h' + h ⋆ z'`. -/
private def productRepresentative (q r : ℕ) (R₁ : RefinedRepresentative f q)
    (R₂ : RefinedRepresentative f r) : RefinedRepresentative f (q + r + 1) :=
  ⟨TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1,
    ⟨(castC f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
        (rfl : 0 + 0 = 0) (show q + 1 + (r + 1) = q + r + 1 + 1 by omega)
        (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 0 (q + 1) 0 (r + 1)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1)),
      cechCupTo f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 0 (q + 1) 1 r 1
          (q + r + 1) rfl (by omega)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 1 R₂.2.val.2) +
        cechCupTo f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 1 q 0 (r + 1) 1
          (q + r + 1) rfl (by omega)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 1 R₁.2.val.2)
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1)),
    by
      refine ⟨?_, ?_⟩
      · change TopologicalSpace.OpenCover.FullCech.coefficientMap _
          ((singularPresheafComplex f).d (q + r + 1 + 1) (q + r + 1 + 1 + 1)) 0 _ = 0
        rw [coefficientMap_castC, cechCup_isVerticalCocycle f _ _
          (refine_isVerticalCocycle f _ R₁.2.val.1 R₁.2.property.1) _
          (refine_isVerticalCocycle f _ R₂.2.val.1 R₂.2.property.1), castC_zero]
      · exact product_relation f _ q r _ _ _ _
          (refine_isVerticalCocycle f _ R₁.2.val.1 R₁.2.property.1)
          (refine_isVerticalCocycle f _ R₂.2.val.1 R₂.2.property.1)
          (refine_representative_relation f q R₁ _) (refine_representative_relation f r R₂ _) _⟩⟩

/-- A refined representative as a page representative of its class. -/
private def RefinedRepresentative.toPage {q : ℕ} (R : RefinedRepresentative f q) :
    PageRepresentative f 0 (q + 1) :=
  ⟨R.1, ⟨R.2.val.1, R.2.property.1, by exact representative_isCocycle f q R⟩⟩

private theorem pageRepresentativeClass_toPage {q : ℕ} (R : RefinedRepresentative f q) :
    pageRepresentativeClass f 0 (q + 1) (RefinedRepresentative.toPage f R) = representativeClass f q R :=
  rfl

/-- The obstruction cocycle of a refined representative as a page representative. -/
private def RefinedRepresentative.obstructionPage {q : ℕ} (R : RefinedRepresentative f q) :
    PageRepresentative f 2 q :=
  ⟨R.1, ⟨TopologicalSpace.OpenCover.FullCech.differential R.1.family ((singularPresheafComplex f).X q) 1 R.2.val.2,
    representative_boundary_closed f q R, by exact representative_obstruction_isCocycle f q R⟩⟩

private theorem pageRepresentativeClass_obstructionPage {q : ℕ} (R : RefinedRepresentative f q) :
    pageRepresentativeClass f 2 q (RefinedRepresentative.obstructionPage f R) = representativeObstruction f q R :=
  rfl

/-- The class of the product representative is the singular page product of the classes. -/
private theorem representativeClass_productRepresentative [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (R₁ : RefinedRepresentative f q) (R₂ : RefinedRepresentative f r) :
    representativeClass f (q + r + 1) (productRepresentative f q r R₁ R₂) =
      singularPageProduct f 0 (q + 1) 0 (r + 1) 0 (q + r + 1 + 1) rfl (by omega)
        (representativeClass f q R₁) (representativeClass f r R₂) := by
  let W := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1
  let Z := cechCup f W.family 0 (q + 1) 0 (r + 1)
    (TopologicalSpace.OpenCover.FullCech.refine
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
    (TopologicalSpace.OpenCover.FullCech.refine
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1)
  have hspec := pageRepresentativeProduct_spec f 0 (q + 1) 0 (r + 1) (RefinedRepresentative.toPage f R₁)
    (RefinedRepresentative.toPage f R₂)
  have hZ : TopologicalSpace.OpenCover.FullCech.coefficientMap W.family
      ((singularPresheafComplex f).d (q + 1 + (r + 1)) (q + 1 + (r + 1) + 1)) (0 + 0) Z = 0 := hspec.choose
  have hδZ : TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (q + 1 + (r + 1))) (0 + 0)
      (verticalClass f W.family (0 + 0) (q + 1 + (r + 1)) Z hZ) = 0 := hspec.choose_spec
  have h1 := classToRefined_verticalClass_castC f W (rfl : 0 + 0 = 0)
    (show q + 1 + (r + 1) = q + r + 1 + 1 by omega) Z hZ hδZ
    (productRepresentative f q r R₁ R₂).2.property.1
    (representative_isCocycle f (q + r + 1) (productRepresentative f q r R₁ R₂))
  have h2 := singularPageProduct_common_refinement f 0 (q + 1) 0 (r + 1)
    (RefinedRepresentative.toPage f R₁) (RefinedRepresentative.toPage f R₂)
  have h3 := singularPageProduct_eq_cast f 0 (q + 1) 0 (r + 1) 0 (q + r + 1 + 1) rfl
    (show q + 1 + (r + 1) = q + r + 1 + 1 by omega) (representativeClass f q R₁) (representativeClass f r R₂)
  exact h1.trans ((congrArg _ h2.symm).trans h3.symm)

/-- The obstruction of a product of corrected cochains: by the filtration-two derivation identity,
`[[δ(z ⋆ h' + h ⋆ z')]] = [[δh ⋆ z']] + (-1)^{q+1} [[z ⋆ δh']]`, the vertical boundary
`d(h ⋆ h')` having zero vertical class. -/
private theorem obstruction_product (V : TopologicalSpace.OpenCover.SetOpenCover Y) (q r : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains V.family ((singularPresheafComplex f).X (q + 1)) 0)
    (h : TopologicalSpace.OpenCover.FullCech.cochains V.family ((singularPresheafComplex f).X q) 1)
    (z' : TopologicalSpace.OpenCover.FullCech.cochains V.family ((singularPresheafComplex f).X (r + 1)) 0)
    (h' : TopologicalSpace.OpenCover.FullCech.cochains V.family ((singularPresheafComplex f).X r) 1)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family ((singularPresheafComplex f).d (q + 1) (q + 2)) 0 z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family ((singularPresheafComplex f).d (r + 1) (r + 2)) 0 z' = 0)
    (hh : TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X (q + 1)) 0 z =
      TopologicalSpace.OpenCover.FullCech.coefficientMap V.family ((singularPresheafComplex f).d q (q + 1)) 1 h)
    (hh' : TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X (r + 1)) 0 z' =
      TopologicalSpace.OpenCover.FullCech.coefficientMap V.family ((singularPresheafComplex f).d r (r + 1)) 1 h')
    (hH : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X (q + r + 1)) 1
        (cechCupTo f V.family 0 (q + 1) 1 r 1 (q + r + 1) rfl (by omega) z h' +
          cechCupTo f V.family 1 q 0 (r + 1) 1 (q + r + 1) rfl (by omega) h z')) = 0)
    (hδH : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (q + r + 1)) 2
      (verticalClass f V.family 2 (q + r + 1) _ hH) = 0)
    (h₁ : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + (r + 1)) (q + (r + 1) + 1)) (2 + 0)
      (cechCup f V.family 2 q 0 (r + 1)
        (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X q) 1 h) z') = 0)
    (hδ₁ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (q + (r + 1))) (2 + 0)
      (verticalClass f V.family (2 + 0) (q + (r + 1)) _ h₁) = 0)
    (h₂ : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + 1 + r) (q + 1 + r + 1)) (0 + 2)
      (cechCup f V.family 0 (q + 1) 2 r z
        (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X r) 1 h')) = 0)
    (hδ₂ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (q + 1 + r)) (0 + 2)
      (verticalClass f V.family (0 + 2) (q + 1 + r) _ h₂) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + r + 1)) V 2
        (verticalClass f V.family 2 (q + r + 1) _ hH) hδH =
      cast (congrArg (fun k => (singularPageTwo f 2 k : Type)) (show q + (r + 1) = q + r + 1 by omega))
          (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + (r + 1))) V (2 + 0)
            (verticalClass f V.family (2 + 0) (q + (r + 1)) _ h₁) hδ₁) +
        (-1 : ℤ) ^ (q + 1) • cast (congrArg (fun k => (singularPageTwo f 2 k : Type)) (show q + 1 + r = q + r + 1 by omega))
          (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1 + r)) V (0 + 2)
            (verticalClass f V.family (0 + 2) (q + 1 + r) _ h₂) hδ₂) := by
  have N := filtrationTwo_derivation f V.family q r z h z' h' hz hz' hh hh'
  have eδ := eq_sub_of_add_eq N
  have e1 := cechCupTo_eq_castC f V.family 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
    (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X q) 1 h) z'
  have e2 := cechCupTo_eq_castC f V.family 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega) z
    (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X r) 1 h')
  have hT1 : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      (cechCupTo f V.family 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
        (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X q) 1 h) z') = 0 := by
    rw [e1, coefficientMap_castC, h₁, castC_zero]
  have hT2 : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      (cechCupTo f V.family 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega) z
        (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X r) 1 h')) = 0 := by
    rw [e2, coefficientMap_castC, h₂, castC_zero]
  have hD := coefficientMap_d_d f V.family (m := q + r)
    (cechCupTo f V.family 1 q 1 r 2 (q + r) rfl rfl h h')
  have hsT : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      ((-1 : ℤ) ^ (q + 1) • cechCupTo f V.family 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega) z
        (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X r) 1 h')) = 0 := by
    rw [map_zsmul, hT2, smul_zero]
  have hsum : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      (cechCupTo f V.family 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
          (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X q) 1 h) z' +
        (-1 : ℤ) ^ (q + 1) • cechCupTo f V.family 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega) z
          (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X r) 1 h')) = 0 := by
    rw [map_add, hT1, hsT, add_zero]
  have hv : verticalClass f V.family 2 (q + r + 1) _ hH =
      verticalClass f V.family 2 (q + r + 1) _ hT1 +
        (-1 : ℤ) ^ (q + 1) • verticalClass f V.family 2 (q + r + 1) _ hT2 := by
    rw [verticalClass_congr f V.family eδ hH (by rw [← eδ]; exact hH),
      verticalClass_sub f V.family _ _ hsum hD, verticalClass_boundary f V.family _ hD, sub_zero,
      verticalClass_add f V.family _ _ hT1 hsT, verticalClass_zsmul f V.family _ _ hT2]
  have hT1' : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      (castC f V.family (rfl : 2 + 0 = 2) (show q + (r + 1) = q + r + 1 by omega)
        (cechCup f V.family 2 q 0 (r + 1)
          (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X q) 1 h) z')) = 0 :=
    e1 ▸ hT1
  have hT2' : TopologicalSpace.OpenCover.FullCech.coefficientMap V.family
      ((singularPresheafComplex f).d (q + r + 1) (q + r + 1 + 1)) 2
      (castC f V.family (rfl : 0 + 2 = 2) (show q + 1 + r = q + r + 1 by omega)
        (cechCup f V.family 0 (q + 1) 2 r z
          (TopologicalSpace.OpenCover.FullCech.differential V.family ((singularPresheafComplex f).X r) 1 h'))) = 0 :=
    e2 ▸ hT2
  have hδ₁' := differential_verticalClass_castC f V.family (rfl : 2 + 0 = 2)
    (show q + (r + 1) = q + r + 1 by omega) _ h₁ hδ₁ hT1'
  have hδ₂' := differential_verticalClass_castC f V.family (rfl : 0 + 2 = 2)
    (show q + 1 + r = q + r + 1 by omega) _ h₂ hδ₂ hT2'
  have ev1 := verticalClass_congr f V.family e1 hT1 hT1'
  have ev2 := verticalClass_congr f V.family e2 hT2 hT2'
  have hδT1 : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (q + r + 1)) 2
      (verticalClass f V.family 2 (q + r + 1) _ hT1) = 0 := ev1 ▸ hδ₁'
  have hδT2 : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (q + r + 1)) 2
      (verticalClass f V.family 2 (q + r + 1) _ hT2) = 0 := ev2 ▸ hδ₂'
  have c1 := classToRefined_verticalClass_castC f V (rfl : 2 + 0 = 2)
    (show q + (r + 1) = q + r + 1 by omega) _ h₁ hδ₁ hT1' hδ₁'
  have c2 := classToRefined_verticalClass_castC f V (rfl : 0 + 2 = 2)
    (show q + 1 + r = q + r + 1 by omega) _ h₂ hδ₂ hT2' hδ₂'
  have hlin : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (q + r + 1)) 2
      ((1 : ℤ) • verticalClass f V.family 2 (q + r + 1) _ hT1 +
        (-1 : ℤ) ^ (q + 1) • verticalClass f V.family 2 (q + r + 1) _ hT2) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, hδT1, hδT2, smul_zero, smul_zero, add_zero]
  have hv' : verticalClass f V.family 2 (q + r + 1) _ hH =
      (1 : ℤ) • verticalClass f V.family 2 (q + r + 1) _ hT1 +
        (-1 : ℤ) ^ (q + 1) • verticalClass f V.family 2 (q + r + 1) _ hT2 := by
    rw [one_smul]; exact hv
  refine (TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V 2 hv' hδH hlin).trans ?_
  rw [classToRefined_linComb 1 ((-1 : ℤ) ^ (q + 1)) _ _ hδT1 hδT2 hlin, one_smul,
    TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V 2 ev1 hδT1 hδ₁',
    TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V 2 ev2 hδT2 hδ₂', c1, c2]

/-- The first term of the obstruction of a product representative, on the common refinement. -/
private theorem productObstruction_first [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (R₁ : RefinedRepresentative f q) (R₂ : RefinedRepresentative f r)
    (h₁ : TopologicalSpace.OpenCover.FullCech.coefficientMap
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      ((singularPresheafComplex f).d (q + (r + 1)) (q + (r + 1) + 1)) (2 + 0)
      (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 2 q 0 (r + 1)
        (TopologicalSpace.OpenCover.FullCech.differential
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
          ((singularPresheafComplex f).X q) 1
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 1 R₁.2.val.2))
        (TopologicalSpace.OpenCover.FullCech.refine
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1)) = 0)
    (hδ₁ : TopologicalSpace.OpenCover.FullCech.differential
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      (preCohomology f (q + (r + 1))) (2 + 0)
      (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
        (2 + 0) (q + (r + 1)) _ h₁) = 0) :
    singularPageProduct f 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
        (representativeObstruction f q R₁) (representativeClass f r R₂) =
      cast (congrArg (fun k => (singularPageTwo f 2 k : Type)) (show q + (r + 1) = q + r + 1 by omega))
        (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + (r + 1)))
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1) (2 + 0)
          (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
            (2 + 0) (q + (r + 1)) _ h₁) hδ₁) := by
  let W := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1
  let i := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1
  let P := singularPresheafComplex f
  have E₁ : TopologicalSpace.OpenCover.FullCech.refine i (P.X q) 2
      (TopologicalSpace.OpenCover.FullCech.differential R₁.1.family (P.X q) 1 R₁.2.val.2) =
      TopologicalSpace.OpenCover.FullCech.differential W.family (P.X q) 1
        (TopologicalSpace.OpenCover.FullCech.refine i (P.X q) 1 R₁.2.val.2) :=
    DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential i (P.X q) 1) R₁.2.val.2
  have s₁ := pageRepresentativeProduct_spec f 2 q 0 (r + 1) (RefinedRepresentative.obstructionPage f R₁)
    (RefinedRepresentative.toPage f R₂)
  have ec₁ : cechCup f W.family 2 q 0 (r + 1)
      (TopologicalSpace.OpenCover.FullCech.refine i (P.X q) 2
        (TopologicalSpace.OpenCover.FullCech.differential R₁.1.family (P.X q) 1 R₁.2.val.2))
      (TopologicalSpace.OpenCover.FullCech.refine
        (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1) =
      cechCup f W.family 2 q 0 (r + 1)
        (TopologicalSpace.OpenCover.FullCech.differential W.family (P.X q) 1
          (TopologicalSpace.OpenCover.FullCech.refine i (P.X q) 1 R₁.2.val.2))
        (TopologicalSpace.OpenCover.FullCech.refine
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1) := by
    rw [E₁]
  have ev₁ := verticalClass_congr f W.family ec₁ s₁.choose h₁
  have q1 : singularPageProduct f 2 q 0 (r + 1) (2 + 0) (q + (r + 1)) rfl rfl
      (representativeObstruction f q R₁) (representativeClass f r R₂) =
      pageRepresentativeClass f (2 + 0) (q + (r + 1)) (pageRepresentativeProduct f 2 q 0 (r + 1)
        (RefinedRepresentative.obstructionPage f R₁) (RefinedRepresentative.toPage f R₂)) := by
    rw [← pageRepresentativeClass_obstructionPage, ← pageRepresentativeClass_toPage]
    exact singularPageProduct_common_refinement f 2 q 0 (r + 1) _ _
  have q2 := (pageRepresentativeClass_product_def f (RefinedRepresentative.obstructionPage f R₁)
    (RefinedRepresentative.toPage f R₂)).trans
    (TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W _ ev₁ _ hδ₁)
  exact (singularPageProduct_eq_cast f 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
    (representativeObstruction f q R₁) (representativeClass f r R₂)).trans (congrArg (cast _) (q1.trans q2))

/-- The second term of the obstruction of a product representative, on the common refinement. -/
private theorem productObstruction_second [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (R₁ : RefinedRepresentative f q) (R₂ : RefinedRepresentative f r)
    (h₂ : TopologicalSpace.OpenCover.FullCech.coefficientMap
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      ((singularPresheafComplex f).d (q + 1 + r) (q + 1 + r + 1)) (0 + 2)
      (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 0 (q + 1) 2 r
        (TopologicalSpace.OpenCover.FullCech.refine
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
        (TopologicalSpace.OpenCover.FullCech.differential
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
          ((singularPresheafComplex f).X r) 1
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 1 R₂.2.val.2))) = 0)
    (hδ₂ : TopologicalSpace.OpenCover.FullCech.differential
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      (preCohomology f (q + 1 + r)) (0 + 2)
      (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
        (0 + 2) (q + 1 + r) _ h₂) = 0) :
    singularPageProduct f 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
        (representativeClass f q R₁) (representativeObstruction f r R₂) =
      cast (congrArg (fun k => (singularPageTwo f 2 k : Type)) (show q + 1 + r = q + r + 1 by omega))
        (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1 + r))
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1) (0 + 2)
          (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
            (0 + 2) (q + 1 + r) _ h₂) hδ₂) := by
  let W := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1
  let j := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1
  let P := singularPresheafComplex f
  have E₂ : TopologicalSpace.OpenCover.FullCech.refine j (P.X r) 2
      (TopologicalSpace.OpenCover.FullCech.differential R₂.1.family (P.X r) 1 R₂.2.val.2) =
      TopologicalSpace.OpenCover.FullCech.differential W.family (P.X r) 1
        (TopologicalSpace.OpenCover.FullCech.refine j (P.X r) 1 R₂.2.val.2) :=
    DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential j (P.X r) 1) R₂.2.val.2
  have s₂ := pageRepresentativeProduct_spec f 0 (q + 1) 2 r (RefinedRepresentative.toPage f R₁)
    (RefinedRepresentative.obstructionPage f R₂)
  have ec₂ : cechCup f W.family 0 (q + 1) 2 r
      (TopologicalSpace.OpenCover.FullCech.refine
        (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
      (TopologicalSpace.OpenCover.FullCech.refine j (P.X r) 2
        (TopologicalSpace.OpenCover.FullCech.differential R₂.1.family (P.X r) 1 R₂.2.val.2)) =
      cechCup f W.family 0 (q + 1) 2 r
        (TopologicalSpace.OpenCover.FullCech.refine
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
        (TopologicalSpace.OpenCover.FullCech.differential W.family (P.X r) 1
          (TopologicalSpace.OpenCover.FullCech.refine j (P.X r) 1 R₂.2.val.2)) := by
    rw [E₂]
  have ev₂ := verticalClass_congr f W.family ec₂ s₂.choose h₂
  have q3 : singularPageProduct f 0 (q + 1) 2 r (0 + 2) (q + 1 + r) rfl rfl
      (representativeClass f q R₁) (representativeObstruction f r R₂) =
      pageRepresentativeClass f (0 + 2) (q + 1 + r) (pageRepresentativeProduct f 0 (q + 1) 2 r
        (RefinedRepresentative.toPage f R₁) (RefinedRepresentative.obstructionPage f R₂)) := by
    rw [← pageRepresentativeClass_obstructionPage, ← pageRepresentativeClass_toPage]
    exact singularPageProduct_common_refinement f 0 (q + 1) 2 r _ _
  have q4 := (pageRepresentativeClass_product_def f (RefinedRepresentative.toPage f R₁)
    (RefinedRepresentative.obstructionPage f R₂)).trans
    (TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W _ ev₂ _ hδ₂)
  exact (singularPageProduct_eq_cast f 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
    (representativeClass f q R₁) (representativeObstruction f r R₂)).trans (congrArg (cast _) (q3.trans q4))


/-- The obstruction of the product representative in terms of the two products of vertical
classes on the common refinement. -/
private theorem productObstruction_key [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (R₁ : RefinedRepresentative f q) (R₂ : RefinedRepresentative f r)
    (h₁ : TopologicalSpace.OpenCover.FullCech.coefficientMap
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      ((singularPresheafComplex f).d (q + (r + 1)) (q + (r + 1) + 1)) (2 + 0)
      (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 2 q 0 (r + 1)
        (TopologicalSpace.OpenCover.FullCech.differential
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
          ((singularPresheafComplex f).X q) 1
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 1 R₁.2.val.2))
        (TopologicalSpace.OpenCover.FullCech.refine
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 0 R₂.2.val.1)) = 0)
    (hδ₁ : TopologicalSpace.OpenCover.FullCech.differential
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      (preCohomology f (q + (r + 1))) (2 + 0)
      (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
        (2 + 0) (q + (r + 1)) _ h₁) = 0)
    (h₂ : TopologicalSpace.OpenCover.FullCech.coefficientMap
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      ((singularPresheafComplex f).d (q + 1 + r) (q + 1 + r + 1)) (0 + 2)
      (cechCup f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family 0 (q + 1) 2 r
        (TopologicalSpace.OpenCover.FullCech.refine
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1) _ 0 R₁.2.val.1)
        (TopologicalSpace.OpenCover.FullCech.differential
          (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
          ((singularPresheafComplex f).X r) 1
          (TopologicalSpace.OpenCover.FullCech.refine
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1) _ 1 R₂.2.val.2))) = 0)
    (hδ₂ : TopologicalSpace.OpenCover.FullCech.differential
      (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
      (preCohomology f (q + 1 + r)) (0 + 2)
      (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
        (0 + 2) (q + 1 + r) _ h₂) = 0) :
    representativeObstruction f (q + r + 1) (productRepresentative f q r R₁ R₂) =
      cast (congrArg (fun k => (singularPageTwo f 2 k : Type)) (show q + (r + 1) = q + r + 1 by omega))
          (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + (r + 1)))
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1) (2 + 0)
            (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
              (2 + 0) (q + (r + 1)) _ h₁) hδ₁) +
        (-1 : ℤ) ^ (q + 1) • cast (congrArg (fun k => (singularPageTwo f 2 k : Type)) (show q + 1 + r = q + r + 1 by omega))
          (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1 + r))
            (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1) (0 + 2)
            (verticalClass f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1).family
              (0 + 2) (q + 1 + r) _ h₂) hδ₂) :=
  obstruction_product f (TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1) q r _ _ _ _
    (refine_isVerticalCocycle f _ R₁.2.val.1 R₁.2.property.1)
    (refine_isVerticalCocycle f _ R₂.2.val.1 R₂.2.property.1)
    (refine_representative_relation f q R₁ _) (refine_representative_relation f r R₂ _)
    (representative_boundary_closed f (q + r + 1) (productRepresentative f q r R₁ R₂))
    (representative_obstruction_isCocycle f (q + r + 1) (productRepresentative f q r R₁ R₂))
    h₁ hδ₁ h₂ hδ₂

/-- A refined representative pulled back along a refinement. -/
private def RefinedRepresentative.pullback {q : ℕ} (R : RefinedRepresentative f q)
    {W : TopologicalSpace.OpenCover.SetOpenCover Y}
    (ρ : TopologicalSpace.OpenCover.Refinement W.family R.1.family) : RefinedRepresentative f q :=
  ⟨W, ⟨(TopologicalSpace.OpenCover.FullCech.refine ρ _ 0 R.2.val.1,
      TopologicalSpace.OpenCover.FullCech.refine ρ _ 1 R.2.val.2),
    refine_isVerticalCocycle f ρ R.2.val.1 R.2.property.1, refine_representative_relation f q R ρ⟩⟩

/-- The obstruction of the product representative is `o(R₁) ⋆ [z₂] + (-1)^{q+1} [z₁] ⋆ o(R₂)`. -/
private theorem representativeObstruction_productRepresentative [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (R₁ : RefinedRepresentative f q) (R₂ : RefinedRepresentative f r) :
    representativeObstruction f (q + r + 1) (productRepresentative f q r R₁ R₂) =
      singularPageProduct f 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
          (representativeObstruction f q R₁) (representativeClass f r R₂) +
        (-1 : ℤ) ^ (q + 1) • singularPageProduct f 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
          (representativeClass f q R₁) (representativeObstruction f r R₂) := by
  let W := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement R₁.1 R₂.1
  let R₁' := RefinedRepresentative.pullback f R₁ (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft R₁.1 R₂.1)
  let R₂' := RefinedRepresentative.pullback f R₂ (TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight R₁.1 R₂.1)
  have b₁ := representative_boundary_closed f q R₁'
  have b₂ := representative_boundary_closed f r R₂'
  have c₁ := representative_obstruction_isCocycle f q R₁'
  have c₂ := representative_obstruction_isCocycle f r R₂'
  have k₁ := representative_isCocycle f q R₁'
  have k₂ := representative_isCocycle f r R₂'
  have h₁ := cechCup_isVerticalCocycle f W.family _ b₁ _ R₂'.2.property.1
  have h₂ := cechCup_isVerticalCocycle f W.family _ R₁'.2.property.1 _ b₂
  have hδ₁ := (verticalClass_cechCup f W.family 2 q 0 (r + 1) _ b₁ _ R₂'.2.property.1 h₁).symm ▸
    classCup_isCocycle f W.family _ _ c₁ k₂
  have hδ₂ := (verticalClass_cechCup f W.family 0 (q + 1) 2 r _ R₁'.2.property.1 _ b₂ h₂).symm ▸
    classCup_isCocycle f W.family _ _ k₁ c₂
  exact (productObstruction_key f q r R₁ R₂ h₁ hδ₁ h₂ hδ₂).trans
    (congrArg₂ (fun u v => u + (-1 : ℤ) ^ (q + 1) • v)
      (productObstruction_first f q r R₁ R₂ h₁ hδ₁).symm (productObstruction_second f q r R₁ R₂ h₂ hδ₂).symm)

/-- The singular two-lift map is a derivation of the singular page product in the bidegrees
`(0, q + 1)`, `(0, r + 1)`. -/
private theorem singularLift_product [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (x : singularPageTwo f 0 (q + 1)) (y : singularPageTwo f 0 (r + 1)) :
    singularLift f (q + r + 1)
        (singularPageProduct f 0 (q + 1) 0 (r + 1) 0 (q + r + 1 + 1) rfl (by omega) x y) =
      singularPageProduct f 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega) (singularLift f q x) y +
        (-1 : ℤ) ^ (q + 1) • singularPageProduct f 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
          x (singularLift f r y) := by
  obtain ⟨R₁, rfl⟩ := representativeClass_surjective f q x
  obtain ⟨R₂, rfl⟩ := representativeClass_surjective f r y
  rw [← representativeClass_productRepresentative, ← representativeObstruction_eq_lift,
    ← representativeObstruction_eq_lift, ← representativeObstruction_eq_lift]
  exact representativeObstruction_productRepresentative f q r R₁ R₂

/-- Under the page-two comparison, the literal page-two differential `d₂ : E₂^{0,n+1} → E₂^{2,n}`
is the singular two-lift map. -/
private theorem page_d_pageTwoComparison (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (n : ℕ)
    (u : singularPageTwo f 0 (n + 1)) :
    ((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d
        (0, n + 1) (2, n) (pageTwoComparison f hLC I 0 (n + 1) u) =
      pageTwoComparison f hLC I 2 n (singularLift f n u) := by
  apply (_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 2 n).injective
  rw [pageTwoComparison_singularLift, AddEquiv.apply_symm_apply]
  exact _root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂_d₂_eq_transgression f I n _

end Derivation

/-- The derivation identity with the bidegree of the product given by an equation. -/
private theorem literal_d2_leibniz_aux {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (x : (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (0, q + 1))) (y : (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (0, r + 1)))
    (g : ℕ) (hg : (q + 1) + (r + 1) = g) :
    ((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d (0, g) (2, q + r + 1)
      (literalPageProduct f hLC I 0 (q + 1) 0 (r + 1) 0 g rfl hg x y) =
    literalPageProduct f hLC I 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
      (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d (0, q + 1) (2, q) x) y +
    (-1 : ℤ) ^ (q + 1) • literalPageProduct f hLC I 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
      x (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d (0, r + 1) (2, r) y) := by
  obtain rfl : g = q + r + 1 + 1 := by omega
  obtain ⟨x', rfl⟩ := (pageTwoComparison f hLC I 0 (q + 1)).surjective x
  obtain ⟨y', rfl⟩ := (pageTwoComparison f hLC I 0 (r + 1)).surjective y
  rw [literalPageProduct_eq_transport, literalPageProduct_eq_transport, literalPageProduct_eq_transport,
    page_d_pageTwoComparison, page_d_pageTwoComparison, page_d_pageTwoComparison,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, singularLift_product, map_add, map_zsmul]

/-- The literal page-two differential of the resolution Leray spectral sequence is a derivation
of the literal page product: `d₂(xy) = d₂(x) y + (-1)^{q+1} x d₂(y)` for `x ∈ E₂^{0,q+1}`,
`y ∈ E₂^{0,r+1}`, in `E₂^{2,q+r+1}`. -/
theorem literal_d2_leibniz {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (q r : ℕ)
    (x : (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (0, q + 1))) (y : (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (0, r + 1))) :
    ((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d (0, (q + 1) + (r + 1)) (2, q + r + 1)
      (literalPageProduct f hLC I 0 (q + 1) 0 (r + 1) 0 ((q + 1) + (r + 1)) rfl rfl x y) =
    literalPageProduct f hLC I 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
      (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d (0, q + 1) (2, q) x) y +
    (-1 : ℤ) ^ (q + 1) • literalPageProduct f hLC I 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
      x (((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d (0, r + 1) (2, r) y) := by
  convert literal_d2_leibniz_aux f hLC I q r x y ((q + 1) + (r + 1)) rfl using 2

/-! ## Products with a class of degree zero -/

section SectionProducts

/-- A full Čech `0`-cocycle of a sheaf is the family of restrictions of the global section
corresponding to its class. -/
private theorem classToRefined_zero_component {Y : TopCat.{0}} (G : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (V : TopologicalSpace.OpenCover.SetOpenCover Y)
    (w : TopologicalSpace.OpenCover.FullCech.cochains V.family G.presheaf 0)
    (hw : TopologicalSpace.OpenCover.FullCech.differential V.family G.presheaf 0 w = 0) (j : V.Index) :
    w (fun _ => j) = G.presheaf.map (homOfLE le_top).op
      ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections G).hom
        (TopologicalSpace.OpenCover.FullCech.classToRefined G.presheaf V 0 w hw)) := by
  let c : TopologicalSpace.OpenCover.SetOpenCover.CechCocycle G.presheaf V 0 :=
    ⟨(TopologicalSpace.OpenCover.FullCech.toOrdered G.presheaf V).f 0 w,
      TopologicalSpace.OpenCover.FullCech.toOrdered_isCocycle G.presheaf V 0 w hw⟩
  let s := (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections G).hom
    (TopologicalSpace.OpenCover.FullCech.classToRefined G.presheaf V 0 w hw)
  have h1 : s = (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyZeroIsoGlobalSections G V).hom
      (TopologicalSpace.OpenCover.SetOpenCover.cocycleClass G.presheaf V 0 c) := by
    change (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections G).hom
      (TopologicalSpace.OpenCover.FullCech.classToRefined G.presheaf V 0 w hw) = _
    rw [TopologicalSpace.OpenCover.FullCech.classToRefined_eq, ← ConcreteCategory.comp_apply,
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology_comp_zeroIsoGlobalSections]
  have h2 : (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyZeroIsoGlobalSections G V).inv s =
      TopologicalSpace.OpenCover.SetOpenCover.cocycleClass G.presheaf V 0 c := by
    rw [h1]
    exact Iso.hom_inv_id_apply _ _
  let K := TopologicalSpace.OpenCover.SetOpenCover.normalizedCechComplex G.presheaf V
  have h3 : (K.homologyπ 0) (TopologicalSpace.OpenCover.SetOpenCover.globalToZeroCycles G V s) =
      (K.homologyπ 0) ((K.sc 0).abCyclesIso.inv
        (TopologicalSpace.OpenCover.SetOpenCover.cocycleKernelEquiv G.presheaf V 0 c)) := h2
  have hinj : Function.Injective (K.homologyπ 0) :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h4 := congrArg (K.iCycles 0) (hinj h3)
  have h5 : (TopologicalSpace.OpenCover.SetOpenCover.globalToZeroCochain G V) s =
      (TopologicalSpace.OpenCover.FullCech.toOrdered G.presheaf V).f 0 w := by
    refine (ConcreteCategory.congr_hom (TopologicalSpace.OpenCover.SetOpenCover.globalToZeroCycles_iCycles G V) s).symm.trans ?_
    rw [ConcreteCategory.comp_apply, h4]
    exact ShortComplex.abCyclesIso_inv_apply_iCycles _ _
  let σ : TopologicalSpace.OpenCover.OrderedSimplex V.Index 0 :=
    @OrderEmbedding.ofStrictMono (Fin (0 + 1)) V.Index _
      (TopologicalSpace.OpenCover.SetOpenCover.indexLinearOrder V).toPreorder (fun _ => j)
      (by intro a b h; omega)
  have h6 := congrArg (TopologicalSpace.OpenCover.OrderedCech.π G.presheaf V.family 0 σ) h5
  rw [TopologicalSpace.OpenCover.FullCech.toOrdered_component] at h6
  rw [← ConcreteCategory.comp_apply, TopologicalSpace.OpenCover.SetOpenCover.globalToZeroCochain_π] at h6
  change w σ = _
  exact h6.symm

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, the Čech-to-Ext comparison followed by the evaluation of degree-zero
cohomology on the whole space is the identification of degree-zero Čech cohomology with global
sections. -/
private theorem equiv₀_cechCohomologyToExt_zero {Y : TopCat.{0}} [CompactSpace Y] [T2Space Y]
    (G : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (c : TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) G.presheaf 0) :
    CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop
        ((((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app 0).app G) c) =
      (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections G).hom c := by
  refine (TopCat.SingularCochainSheaf.extFunctorObjZeroIsoGlobalSections_hom_app_eq Y G _).symm.trans ?_
  rw [TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt_app_zero]
  change ((TopCat.ConstantSheaf.extFunctorObjZeroIsoGlobalSections Y).inv.app G ≫
    (TopCat.ConstantSheaf.extFunctorObjZeroIsoGlobalSections Y).hom.app G)
      (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyDeltaFunctor_zeroIsoGlobalSections Y).hom.app G) c) = _
  rw [← NatTrans.comp_app, Iso.inv_hom_id]
  rfl

/-- Restrictions of the components of a full Čech cochain at equal tuples agree. -/
private theorem map_component_congr {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    (P : TopCat.Presheaf AddCommGrpCat.{0} Y) {a : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U P a) {τ τ' : Fin (a + 1) → ι} (h : τ = τ')
    {W : Opens Y} (g : W ⟶ TopologicalSpace.OpenCover.IndexTuple.intersection U τ)
    (g' : W ⟶ TopologicalSpace.OpenCover.IndexTuple.intersection U τ') :
    P.map g.op (z τ) = P.map g'.op (z τ') := by
  subst h
  rw [Subsingleton.elim g g']

/-- Two successive restrictions are one restriction. -/
private theorem map_map_section {Y : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} Y)
    {A B C : Opens Y} (g : A ⟶ B) (h : B ⟶ C) (k : A ⟶ C) (x : P.obj (op C)) :
    P.map g.op (P.map h.op x) = P.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, Subsingleton.elim (g ≫ h) k]

/-- On cochains, the signed product with a degree-zero cocycle whose classes are the restrictions
of a global section `s` of `Rᵇf_*ℤ` becomes, after the cohomology unit, pairing with `s`. -/
private theorem cohomologyUnit_classCup_left {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] {ι : Type} (U : ι → Opens Y) (n b d : ℕ)
    (x₀ : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) 0)
    (y₀ : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) n)
    (s : (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b).obj.obj (op ⊤))
    (hs : ∀ j : ι, (cohomologyUnit f hLC I b).app _ (x₀ (fun _ => j)) =
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b).obj.map
        (homOfLE le_top).op s)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) (0 + n) =
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f (b + d)) n) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I (b + d)) n
        (cast H (classCup f U 0 b n d x₀ y₀)) =
      (-1 : ℤ) ^ (b * n) • TopologicalSpace.OpenCover.FullCech.coefficientMap U
        (leftSectionMorphism _ _ _ (sheafCup f hLC I b d) s).hom n
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I d) n y₀) := by
  funext i
  rw [Pi.smul_apply]
  change (cohomologyUnit f hLC I (b + d)).app _ (cast H (classCup f U 0 b n d x₀ y₀) i) =
    (-1 : ℤ) ^ (b * n) • (sheafCup f hLC I b d).val _
      ((_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b).obj.map
        (homOfLE le_top).op s) ((cohomologyUnit f hLC I d).app _ (y₀ i))
  rw [cochains_cast_cech_apply U _ (by omega) H, classCup_apply, map_zsmul, map_zsmul,
    NatTrans.naturality_apply, ← sheafCup_cohomologyUnit, (sheafCup f hLC I b d).property]
  have hs' : ∀ τ : Fin (0 + 1) → ι, (cohomologyUnit f hLC I b).app _ (x₀ τ) =
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b).obj.map
        (homOfLE le_top).op s := by
    intro τ
    obtain ⟨j, rfl⟩ : ∃ j, τ = fun _ => j := ⟨τ 0, funext fun k => by fin_cases k; rfl⟩
    exact hs j
  have hback : (backIndex 0 n fun k => i (Fin.cast (by omega) k)) = i := by
    funext k
    simp only [backIndex]
    congr 1
    ext
    simp
  congr 2
  · rw [NatTrans.naturality_apply, hs', map_map_section _ _ _ (homOfLE le_top),
      map_map_section _ _ _ (homOfLE le_top)]
  · rw [NatTrans.naturality_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    change _ = (TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I d) n y₀) i
    change (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d).obj.map _
      ((TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I d) n y₀)
        (backIndex 0 n fun k => i (Fin.cast (by omega) k))) = _
    rw [map_component_congr U _ _ hback _ (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl

/-- Change of coefficients preserves Čech cocycles. -/
private theorem coefficientMap_isCocycle {Y : TopCat.{0}} {P Q : TopCat.Presheaf AddCommGrpCat.{0} Y}
    {ι : Type} (U : ι → Opens Y) (η : P ⟶ Q) {a : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U P a x = 0) :
    TopologicalSpace.OpenCover.FullCech.differential U Q a
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U η a x) = 0 := by
  rw [← TopologicalSpace.OpenCover.FullCech.coefficientMap_differential, hx, map_zero]

/-- Transport along an equality of Čech degrees preserves Čech cocycles. -/
private theorem cast_isCocycle_cech {Y : TopCat.{0}} {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {ι : Type}
    (U : ι → Opens Y) {a a' : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U P a =
      TopologicalSpace.OpenCover.FullCech.cochains U P a')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U P a x = 0) :
    TopologicalSpace.OpenCover.FullCech.differential U P a' (cast H x) = 0 := by
  subst h
  exact hx

/-- Classes in the refinement limit commute with transport along an equality of Čech degrees. -/
private theorem classToRefined_castCech {Y : TopCat.{0}} {P : TopCat.Presheaf AddCommGrpCat.{0} Y}
    (U : TopologicalSpace.OpenCover.SetOpenCover Y) {a a' : ℕ} (h : a = a')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family P a x = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U.family P a =
      TopologicalSpace.OpenCover.FullCech.cochains U.family P a')
    (hx' : TopologicalSpace.OpenCover.FullCech.differential U.family P a' (cast H x) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined P U a' (cast H x) hx' =
      cast (congrArg (fun k => (TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) P k : Type)) h)
        (TopologicalSpace.OpenCover.FullCech.classToRefined P U a x hx) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the singular page-two terms, the cohomology unit carries the product with a class of
degree zero to pairing with the corresponding global section of `Rᵇf_*ℤ`. -/
private theorem coefficientMap_singularPageProduct_left {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (n b d : ℕ)
    (x : singularPageTwo f 0 b) (y : singularPageTwo f n d) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (cohomologyUnit f hLC I (b + d)) n
        (singularPageProduct f 0 b n d n (b + d) (by omega) rfl x y) =
      (-1 : ℤ) ^ (b * n) • TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
        (cohomologyUnit f hLC I d ≫ (leftSectionMorphism _ _ _ (sheafCup f hLC I b d)
          ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections _).hom
            (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (cohomologyUnit f hLC I b) 0 x))).hom) n y := by
  obtain ⟨r, rfl⟩ := pageRepresentativeClass_surjective f 0 b x
  obtain ⟨t, rfl⟩ := pageRepresentativeClass_surjective f n d y
  let V := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 t.1
  let i := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 t.1
  let j := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 t.1
  let x₀ := TopologicalSpace.OpenCover.FullCech.refine i (preCohomology f b) 0
    (verticalClass f r.1.family 0 b r.2.val r.2.property.choose)
  let y₀ := TopologicalSpace.OpenCover.FullCech.refine j (preCohomology f d) n
    (verticalClass f t.1.family n d t.2.val t.2.property.choose)
  have hx₀ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) 0 x₀ = 0 :=
    refine_isCocycle i _ r.2.property.choose_spec
  have hy₀ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) n y₀ = 0 :=
    refine_isCocycle j _ t.2.property.choose_spec
  have hxy := classCup_isCocycle f V.family x₀ y₀ hx₀ hy₀
  have H : TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f (b + d)) (0 + n) =
      TopologicalSpace.OpenCover.FullCech.cochains V.family (preCohomology f (b + d)) n := by
    rw [Nat.zero_add]
  have hxy' : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f (b + d)) n
      (cast H (classCup f V.family 0 b n d x₀ y₀)) = 0 := by
    have := cast_isCocycle_cech V.family (show 0 + n = n by omega) H _ hxy
    exact this
  have hm : singularPageProduct f 0 b n d n (b + d) (by omega) rfl
      (pageRepresentativeClass f 0 b r) (pageRepresentativeClass f n d t) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V n
        (cast H (classCup f V.family 0 b n d x₀ y₀)) hxy' :=
    (singularPageProduct_eq_cast f 0 b n d n (b + d) (by omega) rfl _ _).trans
      ((congrArg (cast _) ((singularPageProduct_common_refinement f 0 b n d r t).trans
        (pageRepresentativeClass_product_eq f r t i j))).trans
        (classToRefined_castCech V (show 0 + n = n by omega) _ hxy H hxy').symm)
  let u := cohomologyUnit f hLC I
  let Rb := _root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b
  have hw : TopologicalSpace.OpenCover.FullCech.differential V.family Rb.presheaf 0
      (TopologicalSpace.OpenCover.FullCech.coefficientMap V.family (u b) 0 x₀) = 0 := by
    rw [← TopologicalSpace.OpenCover.FullCech.coefficientMap_differential, hx₀, map_zero]
  have e : TopologicalSpace.OpenCover.FullCech.classToRefined Rb.presheaf V 0
      (TopologicalSpace.OpenCover.FullCech.coefficientMap V.family (u b) 0 x₀) hw =
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (u b) 0
        (pageRepresentativeClass f 0 b r) :=
    (classToRefined_coefficientMap (u b) V 0 x₀ hx₀ hw).trans
      (congrArg _ (pageRepresentativeClass_eq_refine f r i).symm)
  have hs : ∀ j' : V.Index, (u b).app _ (x₀ (fun _ => j')) =
      Rb.obj.map (homOfLE le_top).op ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections Rb).hom
        (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (u b) 0
          (pageRepresentativeClass f 0 b r))) := fun j' =>
    (classToRefined_zero_component Rb V _ hw j').trans (by rw [e])
  have hCI := cohomologyUnit_classCup_left f hLC I V.family n b d x₀ y₀ _ hs H
  let L := leftSectionMorphism _ _ _ (sheafCup f hLC I b d)
    ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections Rb).hom
      (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (u b) 0
        (pageRepresentativeClass f 0 b r)))
  have hz₁ := coefficientMap_isCocycle V.family (u (b + d)) _ hxy'
  have hu₀ := coefficientMap_isCocycle V.family (u d) _ hy₀
  have hz₂ := coefficientMap_isCocycle V.family L.hom _ hu₀
  have hz₃ : TopologicalSpace.OpenCover.FullCech.differential V.family _ n
      ((-1 : ℤ) ^ (b * n) • TopologicalSpace.OpenCover.FullCech.coefficientMap V.family L.hom n
        (TopologicalSpace.OpenCover.FullCech.coefficientMap V.family (u d) n y₀)) = 0 := by
    rw [map_zsmul, hz₂, smul_zero]
  rw [hm, ← classToRefined_coefficientMap (u (b + d)) V n _ hxy' hz₁,
    TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V n hCI hz₁ hz₃,
    classToRefined_zsmul _ _ hz₂, classToRefined_coefficientMap L.hom V n _ hu₀ hz₂,
    classToRefined_coefficientMap (u d) V n y₀ hy₀ hu₀, ← pageRepresentativeClass_eq_refine f t j,
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_comp, ConcreteCategory.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The literal page product with a class of `E₂^{0,b} = H⁰(Y, Rᵇf_*ℤ)` is, up to the sign
`(-1)^{bn}`, the map induced on `Hⁿ(Y, -)` by pairing with the corresponding global section. -/
theorem literalPageProduct_left_section {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (n b d : ℕ)
    (x : ((CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (0, b)) (y : ((CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (n, d)) :
    CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I n (b + d)
      (literalPageProduct f hLC I 0 b n d n (b + d) (by omega) rfl x y) =
    (-1 : ℤ) ^ (b * n) • CategoryTheory.Sheaf.H.map
      (leftSectionMorphism (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b) (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d) (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b + d))
        (sheafCup f hLC I b d)
        (CategoryTheory.Sheaf.H.equiv₀ (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b) isTerminalTop (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 0 b x))) n
      (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I n d y) := by
  obtain ⟨x', rfl⟩ := (pageTwoComparison f hLC I 0 b).surjective x
  obtain ⟨y', rfl⟩ := (pageTwoComparison f hLC I n d).surjective y
  rw [literalPageProduct_eq_transport, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    pageTwoComparison_coordinate, pageTwoComparison_coordinate, pageTwoComparison_coordinate,
    coefficientMap_singularPageProduct_left, map_zsmul, equiv₀_cechCohomologyToExt_zero,
    CategoryTheory.Sheaf.H.map_apply,
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_comp, ConcreteCategory.comp_apply,
    cechCohomologyToExt_coefficientMap]

/-- On cochains, the product with a degree-zero cocycle on the right whose classes are the
restrictions of a global section `t` of `Rᵈf_*ℤ` becomes, after the cohomology unit, pairing with
`t`. -/
private theorem cohomologyUnit_classCup_right {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] {ι : Type} (U : ι → Opens Y) (n b d : ℕ)
    (x₀ : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) n)
    (y₀ : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f d) 0)
    (t : (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d).obj.obj (op ⊤))
    (ht : ∀ j : ι, (cohomologyUnit f hLC I d).app _ (y₀ (fun _ => j)) =
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d).obj.map
        (homOfLE le_top).op t) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I (b + d)) n
        (classCup f U n b 0 d x₀ y₀) =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U
        (rightSectionMorphism _ _ _ (sheafCup f hLC I b d) t).hom n
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I b) n x₀) := by
  funext i
  change (cohomologyUnit f hLC I (b + d)).app _ (classCup f U n b 0 d x₀ y₀ i) =
    (sheafCup f hLC I b d).val _ ((cohomologyUnit f hLC I b).app _ (x₀ i))
      ((_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d).obj.map
        (homOfLE le_top).op t)
  rw [classCup_apply, Nat.mul_zero, pow_zero, one_smul, ← sheafCup_cohomologyUnit]
  have ht' : ∀ τ : Fin (0 + 1) → ι, (cohomologyUnit f hLC I d).app _ (y₀ τ) =
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d).obj.map
        (homOfLE le_top).op t := by
    intro τ
    obtain ⟨j, rfl⟩ : ∃ j, τ = fun _ => j := ⟨τ 0, funext fun k => by fin_cases k; rfl⟩
    exact ht j
  have hfront : frontIndex n 0 i = i := by
    funext k
    rfl
  refine congrArg₂ (fun p q => (sheafCup f hLC I b d).val _ p q) ?_ ?_
  · rw [NatTrans.naturality_apply]
    change _ = (TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I b) n x₀) i
    change (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b).obj.map _
      ((TopologicalSpace.OpenCover.FullCech.coefficientMap U (cohomologyUnit f hLC I b) n x₀)
        (frontIndex n 0 i)) = _
    rw [map_component_congr U _ _ hfront _ (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [NatTrans.naturality_apply, ht', map_map_section _ _ _ (homOfLE le_top)]

set_option backward.isDefEq.respectTransparency false in
/-- On the singular page-two terms, the cohomology unit carries the product with a class of
degree zero on the right to pairing with the corresponding global section of `Rᵈf_*ℤ`. -/
private theorem coefficientMap_singularPageProduct_right {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (n b d : ℕ)
    (x : singularPageTwo f n b) (y : singularPageTwo f 0 d) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (cohomologyUnit f hLC I (b + d)) n
        (singularPageProduct f n b 0 d n (b + d) (by omega) rfl x y) =
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
        (cohomologyUnit f hLC I b ≫ (rightSectionMorphism _ _ _ (sheafCup f hLC I b d)
          ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections _).hom
            (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (cohomologyUnit f hLC I d) 0 y))).hom) n x := by
  obtain ⟨r, rfl⟩ := pageRepresentativeClass_surjective f n b x
  obtain ⟨t, rfl⟩ := pageRepresentativeClass_surjective f 0 d y
  let V := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 t.1
  let i := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 t.1
  let j := TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 t.1
  let x₀ := TopologicalSpace.OpenCover.FullCech.refine i (preCohomology f b) n
    (verticalClass f r.1.family n b r.2.val r.2.property.choose)
  let y₀ := TopologicalSpace.OpenCover.FullCech.refine j (preCohomology f d) 0
    (verticalClass f t.1.family 0 d t.2.val t.2.property.choose)
  have hx₀ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f b) n x₀ = 0 :=
    refine_isCocycle i _ r.2.property.choose_spec
  have hy₀ : TopologicalSpace.OpenCover.FullCech.differential V.family (preCohomology f d) 0 y₀ = 0 :=
    refine_isCocycle j _ t.2.property.choose_spec
  have hxy := classCup_isCocycle f V.family x₀ y₀ hx₀ hy₀
  have hm : singularPageProduct f n b 0 d n (b + d) (by omega) rfl
      (pageRepresentativeClass f n b r) (pageRepresentativeClass f 0 d t) =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (b + d)) V n
        (classCup f V.family n b 0 d x₀ y₀) hxy :=
    (singularPageProduct_eq_cast f n b 0 d n (b + d) (by omega) rfl _ _).trans
      ((cast_eq _ _).trans ((singularPageProduct_common_refinement f n b 0 d r t).trans
        (pageRepresentativeClass_product_eq f r t i j)))
  let u := cohomologyUnit f hLC I
  let Rd := _root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d
  have hw : TopologicalSpace.OpenCover.FullCech.differential V.family Rd.presheaf 0
      (TopologicalSpace.OpenCover.FullCech.coefficientMap V.family (u d) 0 y₀) = 0 := by
    rw [← TopologicalSpace.OpenCover.FullCech.coefficientMap_differential, hy₀, map_zero]
  have e : TopologicalSpace.OpenCover.FullCech.classToRefined Rd.presheaf V 0
      (TopologicalSpace.OpenCover.FullCech.coefficientMap V.family (u d) 0 y₀) hw =
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (u d) 0
        (pageRepresentativeClass f 0 d t) :=
    (classToRefined_coefficientMap (u d) V 0 y₀ hy₀ hw).trans
      (congrArg _ (pageRepresentativeClass_eq_refine f t j).symm)
  have ht : ∀ j' : V.Index, (u d).app _ (y₀ (fun _ => j')) =
      Rd.obj.map (homOfLE le_top).op ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections Rd).hom
        (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (u d) 0
          (pageRepresentativeClass f 0 d t))) := fun j' =>
    (classToRefined_zero_component Rd V _ hw j').trans (by rw [e])
  have hCI := cohomologyUnit_classCup_right f hLC I V.family n b d x₀ y₀ _ ht
  let L := rightSectionMorphism _ _ _ (sheafCup f hLC I b d)
    ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyZeroIsoGlobalSections Rd).hom
      (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (u d) 0
        (pageRepresentativeClass f 0 d t)))
  have hz₁ := coefficientMap_isCocycle V.family (u (b + d)) _ hxy
  have hu₀ := coefficientMap_isCocycle V.family (u b) _ hx₀
  have hz₂ := coefficientMap_isCocycle V.family L.hom _ hu₀
  rw [hm, ← classToRefined_coefficientMap (u (b + d)) V n _ hxy hz₁,
    TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ V n hCI hz₁ hz₂,
    classToRefined_coefficientMap L.hom V n _ hu₀ hz₂,
    classToRefined_coefficientMap (u b) V n x₀ hx₀ hu₀, ← pageRepresentativeClass_eq_refine f r i,
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_comp, ConcreteCategory.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The literal page product with a class of `E₂^{0,d} = H⁰(Y, Rᵈf_*ℤ)` on the right is the map
induced on `Hⁿ(Y, -)` by pairing with the corresponding global section. -/
theorem literalPageProduct_right_section {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (n b d : ℕ)
    (x : ((CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (n, b)) (y : ((CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (0, d)) :
    CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I n (b + d)
      (literalPageProduct f hLC I n b 0 d n (b + d) (by omega) rfl x y) =
    CategoryTheory.Sheaf.H.map
      (rightSectionMorphism (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b) (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d) (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b + d))
        (sheafCup f hLC I b d)
        (CategoryTheory.Sheaf.H.equiv₀ (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) d) isTerminalTop (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 0 d y))) n
      (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I n b x) := by
  obtain ⟨x', rfl⟩ := (pageTwoComparison f hLC I n b).surjective x
  obtain ⟨y', rfl⟩ := (pageTwoComparison f hLC I 0 d).surjective y
  rw [literalPageProduct_eq_transport, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    pageTwoComparison_coordinate, pageTwoComparison_coordinate, pageTwoComparison_coordinate,
    coefficientMap_singularPageProduct_right, equiv₀_cechCohomologyToExt_zero,
    CategoryTheory.Sheaf.H.map_apply,
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_comp, ConcreteCategory.comp_apply,
    cechCohomologyToExt_coefficientMap]

end SectionProducts

end CategoryTheory.Sheaf.Leray.SingularComparison
