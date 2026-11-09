/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.DerivedCategory.KInjectiveCohomology
public import Lib.Topology.Sheaves.ConstantPushforward.GlobalSections
public import Lib.Topology.Sheaves.Cohomology.Cech.TotalComparison
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Ext

/-!
# Refined total Čech cohomology and hypercohomology

For a complex `K` of sheaves of abelian groups on `X` the hypercohomology `ℍ^n(X, K)` is the group
of morphisms `ℤ_X[0] ⟶ K[n]` in the derived category of sheaves. For a bounded below complex `J`
of injective sheaves, `J` is K-injective, so these morphisms are computed by the cohomology of the
complex of global sections `Γ(X, J) = Hom(ℤ_X, J)`.

For a reduced bounded below complex `K` of presheaves on a compact Hausdorff space and a bounded
below injective resolution `g : K^sh → J`, composing the comparison
`H^n_ref(K) → H^n(Γ(X, J))` with this identification and with the inverse of `Q(g)[n]` gives the
canonical comparison `H^n_ref(K) → ℍ^n(X, K^sh)`. It is an isomorphism and does not depend on the
choice of the resolution (Godement, *Topologie algébrique et théorie des faisceaux*, II.5.9).

## Main definitions

* `hypercohomology`, `coyonedaGlobalSectionsIso`
* `sectionsHypercohomologyEquiv`, `sectionsHypercohomologyAddEquiv`
* `canonicalTotalComparison`
* `sheafificationCounitIso`

## Main results

* `totalCoefficientHomotopy`: a homotopy of morphisms of complexes of presheaves gives a
  homotopy of the morphisms of total Čech complexes.
* `sectionsHypercohomologyEquiv_naturality`
* `canonicalTotalComparison_bijective`
* `canonicalTotalComparison_independent`: two bounded below injective resolutions give the same
  comparison, since a comparison map of resolutions exists up to homotopy and both the Čech
  comparison and the identification with derived morphisms are natural.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

omit [HasDerivedCategory.{w} C] in
/-- The class of a cycle of the Hom complex is the cohomology class of the cycle. -/
theorem homologyAddEquiv_homologyπ (K L : CochainComplex C ℤ) (n : ℤ)
    (w : (CochainComplex.HomComplex K L).cycles n) (c : CochainComplex.HomComplex.Cocycle K L n)
    (hc : (c : CochainComplex.HomComplex.Cochain K L n) =
      (CochainComplex.HomComplex K L).iCycles n w) :
    CochainComplex.HomComplex.homologyAddEquiv K L n
        ((CochainComplex.HomComplex K L).homologyπ n w) =
      CochainComplex.HomComplex.CohomologyClass.mk c := by
  let h := CochainComplex.HomComplex.leftHomologyData K L n
  have e1 := ConcreteCategory.congr_hom h.homologyπ_comp_homologyIso_hom w
  have e2 := ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i w
  refine e1.trans ?_
  change CochainComplex.HomComplex.CohomologyClass.mk (h.cyclesIso.hom w) = _
  congr 1
  ext1
  exact e2.trans hc.symm

/-- The class of a cycle `f : X ⟶ Kⁿ` of `Hom(X, K•)` corresponds to the derived morphism
`X[0] ⟶ K[n]` represented by `f`. -/
theorem homEquivCoyonedaHomologyOfIsKInjective_symm_homologyπ (X : C) (K : CochainComplex C ℤ)
    (n : ℤ) [K.IsKInjective]
    [Localization.HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) K]
    (z : (CochainComplex.HomComplex.coyonedaComplex X K).cycles n)
    (c : CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj X) K n)
    (hc : (c : CochainComplex.HomComplex.Cochain ((CochainComplex.singleFunctor C 0).obj X) K n) =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        ((CochainComplex.HomComplex.coyonedaComplex X K).iCycles n z) (zero_add n)) :
    (homEquivCoyonedaHomologyOfIsKInjective X K n).symm
        ((CochainComplex.HomComplex.coyonedaComplex X K).homologyπ n z) =
      ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm c) Q := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  let W := HomologicalComplex.quasiIso C (.up ℤ)
  let w := HomologicalComplex.cyclesMap (CochainComplex.HomComplex.fromSingleIso X K).inv n z
  have h1 : (Localization.SmallShiftedHom.equiv W Q).symm
      (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm c) Q) =
        (CochainComplex.HomComplex.CohomologyClass.mk c).toSmallShiftedHom :=
    (Equiv.symm_apply_eq _).mpr
      (CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk c).symm
  have h2 : CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective.symm
      (CochainComplex.HomComplex.CohomologyClass.mk c).toSmallShiftedHom =
        CochainComplex.HomComplex.CohomologyClass.mk c :=
    (Equiv.symm_apply_eq _).mpr rfl
  have h3 : (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor C 0).obj X) K n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk c) =
      (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj X) K).homologyπ n w := by
    refine (AddEquiv.symm_apply_eq _).mpr (homologyAddEquiv_homologyπ _ _ n w c ?_).symm
    refine hc.trans ?_
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (CochainComplex.HomComplex.fromSingleIso X K).inv n) z).symm
  have h4 : (CochainComplex.HomComplex.fromSingleHomologyIso X K n).hom
      ((CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj X) K).homologyπ n w) =
        (CochainComplex.HomComplex.coyonedaComplex X K).homologyπ n z := by
    have e := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (CochainComplex.HomComplex.fromSingleIso X K).hom n) w
    have e' : HomologicalComplex.cyclesMap (CochainComplex.HomComplex.fromSingleIso X K).hom n
        w = z := by
      change HomologicalComplex.cyclesMap (CochainComplex.HomComplex.fromSingleIso X K).hom n
        (HomologicalComplex.cyclesMap (CochainComplex.HomComplex.fromSingleIso X K).inv n z) = z
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.cyclesMap_comp, Iso.inv_hom_id,
        HomologicalComplex.cyclesMap_id, ConcreteCategory.id_apply]
    exact e.trans ((ConcreteCategory.comp_apply _ _ w).trans (congrArg _ e'))
  show _ = (CochainComplex.HomComplex.fromSingleHomologyIso X K n).hom
      ((CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor C 0).obj X) K n).symm
        (CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective.symm
          ((Localization.SmallShiftedHom.equiv W Q).symm
            (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm c) Q))))
  rw [h1, h2, h3, h4]

/-- Every morphism of the derived category into a K-injective complex comes from a morphism of
complexes. -/
theorem exists_Q_map_eq_of_isKInjective {K L : CochainComplex C ℤ} [L.IsKInjective]
    (ψ : Q.obj K ⟶ Q.obj L) : ∃ φ : K ⟶ L, Q.map φ = ψ := by
  obtain ⟨β, hβ⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj K) L).surjective
      ((quotientCompQhIso C).hom.app K ≫ ψ ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C _).map_surjective β
  refine ⟨φ, ?_⟩
  have e := quotientCompQhIso_hom_naturality φ
  rw [hβ, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    cancel_epi] at e
  exact e.symm

/-- Two morphisms into a K-injective complex with the same image in the derived category are
homotopic. -/
theorem nonempty_homotopy_of_Q_map_eq {K L : CochainComplex C ℤ} [L.IsKInjective]
    (f f' : K ⟶ L) (h : Q.map f = Q.map f') : Nonempty (Homotopy f f') := by
  have e : Qh.map ((HomotopyCategory.quotient C _).map f) =
      Qh.map ((HomotopyCategory.quotient C _).map f') := by
    rw [← cancel_mono ((quotientCompQhIso C).hom.app L), quotientCompQhIso_hom_naturality,
      quotientCompQhIso_hom_naturality, h]
  exact ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKInjective.Qh_map_bijective _ L).injective e)⟩

end DerivedCategory

namespace TopologicalSpace.OpenCover.FullCech

/-- The hypercohomology `ℍ^n(X, K) = Hom(ℤ_X[0], K[n])` in the derived category of sheaves. -/
abbrev hypercohomology {X : TopCat.{u}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) : Type (u + 1) :=
  ((DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat.{u} X) 0).obj
      (TopCat.ConstantSheaf.integralSheaf X) ⟶
    (DerivedCategory.Q.obj K)⟦n⟧)

/-- The complex `Hom(ℤ_X, J•)` is the complex of global sections of `J`. -/
def coyonedaGlobalSectionsIso {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) :
    CochainComplex.HomComplex.coyonedaComplex (TopCat.ConstantSheaf.integralSheaf X) J ≅ sectionsIntegerComplex J ⊤ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (TopCat.ConstantSheaf.integralHomGlobalEquiv X (J.X n)).toAddCommGrpIso)
    (by
      intro i j hij
      apply AddCommGrpCat.ext
      intro h
      exact TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality X h (J.d i j))

/-- For a bounded below complex of injective sheaves, the cohomology of the global sections is
the hypercohomology. -/
def sectionsHypercohomologyEquiv {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    (sectionsIntegerComplex J ⊤).homology n ≃ hypercohomology J n := by
  letI : J.IsStrictlyGE bound := (CochainComplex.isStrictlyGE_iff J bound).mpr hbound
  letI : ∀ k, Injective (J.X k) := hinjective
  letI : J.IsKInjective := CochainComplex.isKInjective_of_injective J bound
  letI : CategoryTheory.Localization.HasSmallLocalizedShiftedHom.{u + 1}
      (HomologicalComplex.quasiIso (TopCat.Sheaf AddCommGrpCat.{u} X) (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{u} X) 0).obj (TopCat.ConstantSheaf.integralSheaf X)) J :=
    fun _ _ => CategoryTheory.Localization.hasSmallLocalizedHom_of_isLocalization
      (HomologicalComplex.quasiIso (TopCat.Sheaf AddCommGrpCat.{u} X) (.up ℤ)) DerivedCategory.Q
  exact (HomologicalComplex.homologyMapIso (coyonedaGlobalSectionsIso J) n).addCommGroupIsoToAddEquiv.symm.toEquiv.trans
    (DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective.{u + 1} (TopCat.ConstantSheaf.integralSheaf X) J n).symm

/-! ## Homotopy invariance of the change of coefficients on total complexes -/

/-- Change of coefficients is additive in the morphism of coefficients. -/
theorem coefficientMap_add {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (φ ψ : P ⟶ Q) (a : ℕ) (z : cochains U P a) :
    coefficientMap U (φ + ψ) a z = coefficientMap U φ a z + coefficientMap U ψ a z := by
  funext i
  change (φ + ψ).app _ (z i) = φ.app _ (z i) + ψ.app _ (z i)
  rw [NatTrans.app_add]
  rfl

/-- Change of coefficients along a family of morphisms commutes with the transport of cochains
along equalities of degrees. -/
theorem coefficientMap_family_degreeCast {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (h : ∀ i j : ℤ, K.X i ⟶ L.X j)
    (a : ℕ) {i i' j j' : ℤ} (hi : i = i') (hj : j = j') (z : cochains U (K.X i) a) :
    coefficientMap U (h i' j') a (degreeCast U K a hi z) =
      degreeCast U L a hj (coefficientMap U (h i j) a z) := by
  subst hi
  subst hj
  rfl

/-- The degree-lowering maps of total complexes induced by a family `h` of morphisms of the
coefficient complexes: `(-1)^a` times change of coefficients along `h` in Čech degree `a`. -/
def totalHomotopyTerm {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (h : ∀ i j : ℤ, K.X i ⟶ L.X j)
    (i j : ℤ) : totalTerm U K i →+ totalTerm U L j :=
  DirectSum.toAddMonoid fun a =>
    ((-1 : ℤ) ^ a) • (DirectSum.of (fun k : ℕ => cochains U (L.X (j - k)) k) a).comp
      (coefficientMap U (h (i - a) (j - a)) a)

/-- The degree-lowering map on a summand of Čech degree `a`. -/
theorem totalHomotopyTerm_of {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (h : ∀ i j : ℤ, K.X i ⟶ L.X j)
    (i j : ℤ) (a : ℕ) (z : cochains U (K.X (i - a)) a) :
    totalHomotopyTerm U h i j (DirectSum.of (fun k : ℕ => cochains U (K.X (i - k)) k) a z) =
      (-1 : ℤ) ^ a • DirectSum.of (fun k : ℕ => cochains U (L.X (j - k)) k) a
        (coefficientMap U (h (i - a) (j - a)) a z) := by
  rw [totalHomotopyTerm, DirectSum.toAddMonoid_of]
  rfl

/-- The total differential on a summand of Čech degree `a`, with the Čech part transported to the
next total degree. -/
theorem totalDifferential_single {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (a : ℕ)
    (z : cochains U (K.X (n - a)) a) :
    totalDifferential U K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (a + 1)
        (degreeCast U K (a + 1) (by omega) (differential U (K.X (n - a)) a z)) +
      (-1 : ℤ) ^ a • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) a
        (coefficientMap U (K.d (n - a) (n + 1 - a)) a z) := by
  rw [totalDifferential, DirectSum.toAddMonoid_of]
  rfl

/-- The homotopy identity `f = D h + h D + g` on a summand of Čech degree `a`: the Čech parts of
`D h` and `h D` cancel because of the sign `(-1)^a`, and the remaining parts are change of
coefficients along `d h + h d`. -/
theorem totalHomotopy_identity {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) (m : ℤ) (a : ℕ) (z : cochains U (K.X (m + 1 - a)) a) :
    DirectSum.of (fun k : ℕ => cochains U (L.X (m + 1 - k)) k) a
        (coefficientMap U (f.f (m + 1 - a)) a z) =
      totalHomotopyTerm U h.hom (m + 1 + 1) (m + 1)
          (totalDifferential U K (m + 1)
            (DirectSum.of (fun k : ℕ => cochains U (K.X (m + 1 - k)) k) a z)) +
        totalDifferential U L m (totalHomotopyTerm U h.hom (m + 1) m
          (DirectSum.of (fun k : ℕ => cochains U (K.X (m + 1 - k)) k) a z)) +
        DirectSum.of (fun k : ℕ => cochains U (L.X (m + 1 - k)) k) a
          (coefficientMap U (g.f (m + 1 - a)) a z) := by
  have hcomm := h.comm (m + 1 - a)
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (m + 1 - a) (m + 1 + 1 - a) by
      change _ = _; omega),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (m - a) (m + 1 - a) by
      change _ = _; omega)] at hcomm
  rw [totalDifferential_single, map_add, map_zsmul, totalHomotopyTerm_of, totalHomotopyTerm_of,
    totalHomotopyTerm_of, map_zsmul, totalDifferential_single,
    coefficientMap_family_degreeCast U h.hom (a + 1) (by omega : m + 1 - a = m + 1 + 1 - (a + 1 : ℕ))
      (by omega : m - a = m + 1 - (a + 1 : ℕ)), coefficientMap_differential]
  rw [hcomm, coefficientMap_add, coefficientMap_add, coefficientMap_comp, coefficientMap_comp]
  simp only [map_add, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul, pow_succ, mul_neg_one, neg_smul]
  abel

/-- The degree-lowering maps of total complexes induced by a family of morphisms of the
coefficient complexes, as morphisms of abelian groups. -/
def totalHomotopyHom {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (h : ∀ i j : ℤ, K.X i ⟶ L.X j)
    (i j : ℤ) : (totalComplex U K).X i ⟶ (totalComplex U L).X j :=
  AddCommGrpCat.ofHom (totalHomotopyTerm U h i j)

/-- A homotopy of morphisms of complexes of presheaves induces a homotopy of the morphisms of
total complexes. -/
def totalCoefficientHomotopy {X : TopCat.{u}}
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    Homotopy (totalCoefficientMap f U) (totalCoefficientMap g U) where
  hom i j := totalHomotopyHom U.family h.hom i j
  zero i j hij := by
    apply AddCommGrpCat.hom_ext
    apply DirectSum.addHom_ext'
    intro a
    refine AddMonoidHom.ext fun z => ?_
    change totalHomotopyTerm U.family h.hom i j
      (DirectSum.of (fun k : ℕ => cochains U.family (K.X (i - k)) k) a z) = 0
    rw [totalHomotopyTerm_of, h.zero (i - a) (j - a) (fun hr => hij (by
      change _ = _ at hr ⊢
      omega))]
    change (-1 : ℤ) ^ a • DirectSum.of (fun k : ℕ => cochains U.family (L.X (j - k)) k) a
      (coefficientMap U.family 0 a z) = 0
    rw [coefficientMap_zero, map_zero, smul_zero]
  comm n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl),
      totalComplex_d, totalComplex_d]
    apply AddCommGrpCat.hom_ext
    apply DirectSum.addHom_ext'
    intro a
    refine AddMonoidHom.ext fun z => ?_
    change (totalCoefficientMap f U).f (m + 1)
        (DirectSum.of (fun k : ℕ => cochains U.family (K.X (m + 1 - k)) k) a z) = _
    rw [totalCoefficientMap_component]
    refine (totalHomotopy_identity U.family h m a z).trans ?_
    rw [← totalCoefficientMap_component g U (m + 1) a z]
    rfl

/-- Homotopic morphisms of complexes of presheaves induce the same maps on the cohomology of the
total complexes. -/
theorem homologyMap_totalCoefficientMap_eq_of_homotopy {X : TopCat.{u}}
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) (U : TopologicalSpace.OpenCover.SetOpenCover X) (n : ℤ) :
    HomologicalComplex.homologyMap (totalCoefficientMap f U) n =
      HomologicalComplex.homologyMap (totalCoefficientMap g U) n :=
  (totalCoefficientHomotopy h U).homologyMap_eq n

/-- The cocycle `ℤ_X[0] → J` of degree `n` represented by a cocycle of global sections. -/
def sectionCocycle {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (z : (sectionsIntegerComplex J ⊤).cycles n) :
    CochainComplex.HomComplex.Cocycle
      ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{u} X) 0).obj
        (TopCat.ConstantSheaf.integralSheaf X)) J n :=
  CochainComplex.HomComplex.Cocycle.fromSingleMk
    ((TopCat.ConstantSheaf.integralHomGlobalEquiv X (J.X n)).symm
      ((sectionsIntegerComplex J ⊤).iCycles n z)) (zero_add n) (n + 1) rfl (by
    apply (TopCat.ConstantSheaf.integralHomGlobalEquiv X (J.X (n + 1))).injective
    refine (TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality X _ _).trans ?_
    have h := ConcreteCategory.congr_hom ((sectionsIntegerComplex J ⊤).iCycles_d n (n + 1)) z
    rw [map_zero]
    refine (congrArg (fun s => (J.d n (n + 1)).hom.app (op ⊤) s)
      (AddEquiv.apply_symm_apply _ _)).trans ?_
    exact (ConcreteCategory.comp_apply _ _ z).symm.trans h)

/-- The class of a cycle of global sections corresponds to the derived morphism represented by the
cycle. -/
theorem sectionsHypercohomologyEquiv_homologyπ {X : TopCat.{u}}
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) (z : (sectionsIntegerComplex J ⊤).cycles n) :
    sectionsHypercohomologyEquiv J bound hbound hinjective n
        ((sectionsIntegerComplex J ⊤).homologyπ n z) =
      ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm (sectionCocycle J n z))
        DerivedCategory.Q := by
  have : J.IsStrictlyGE bound := (CochainComplex.isStrictlyGE_iff J bound).mpr hbound
  have : ∀ k, Injective (J.X k) := hinjective
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J bound
  have : CategoryTheory.Localization.HasSmallLocalizedShiftedHom.{u + 1}
      (HomologicalComplex.quasiIso (TopCat.Sheaf AddCommGrpCat.{u} X) (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{u} X) 0).obj (TopCat.ConstantSheaf.integralSheaf X)) J :=
    fun _ _ => CategoryTheory.Localization.hasSmallLocalizedHom_of_isLocalization
      (HomologicalComplex.quasiIso (TopCat.Sheaf AddCommGrpCat.{u} X) (.up ℤ)) DerivedCategory.Q
  let zc := HomologicalComplex.cyclesMap (coyonedaGlobalSectionsIso J).inv n z
  have hA : (HomologicalComplex.homologyMapIso (coyonedaGlobalSectionsIso J) n).addCommGroupIsoToAddEquiv.symm
      ((sectionsIntegerComplex J ⊤).homologyπ n z) =
        (CochainComplex.HomComplex.coyonedaComplex (TopCat.ConstantSheaf.integralSheaf X) J).homologyπ n zc :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (coyonedaGlobalSectionsIso J).inv n) z).trans (ConcreteCategory.comp_apply _ _ zc)
  refine (congrArg (DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective.{u + 1}
    (TopCat.ConstantSheaf.integralSheaf X) J n).symm hA).trans ?_
  exact DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective_symm_homologyπ _ J n zc _
    (congrArg (fun f => CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n))
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (coyonedaGlobalSectionsIso J).inv n) z).symm)

/-- Every cohomology class of a complex of abelian groups is the class of a cycle. -/
theorem homologyπ_surjective (K : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    Function.Surjective (K.homologyπ n) :=
  (AddCommGrpCat.epi_iff_surjective _).mp inferInstance

/-- The cocycle represented by a sum of cycles of global sections is the sum of the cocycles. -/
theorem sectionCocycle_add {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (n : ℤ) (z z' : (sectionsIntegerComplex J ⊤).cycles n) :
    sectionCocycle J n (z + z') = sectionCocycle J n z + sectionCocycle J n z' := by
  apply CochainComplex.HomComplex.Cocycle.ext
  rw [CochainComplex.HomComplex.Cocycle.coe_add]
  change CochainComplex.HomComplex.Cochain.fromSingleMk _ (zero_add n) =
    CochainComplex.HomComplex.Cochain.fromSingleMk _ (zero_add n) +
      CochainComplex.HomComplex.Cochain.fromSingleMk _ (zero_add n)
  rw [map_add]
  exact (congrArg (fun f => CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n))
    (map_add (TopCat.ConstantSheaf.integralHomGlobalEquiv X (J.X n)).symm _ _)).trans
      (CochainComplex.HomComplex.Cochain.fromSingleMk_add _ _ _)

/-- The cocycle represented by the image of a cycle of global sections under a morphism of
complexes of sheaves is the composite of the cocycle with the morphism. -/
theorem sectionCocycle_naturality {X : TopCat.{u}}
    {J J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ} (φ : J ⟶ J') (n : ℤ)
    (z : (sectionsIntegerComplex J ⊤).cycles n) :
    sectionCocycle J' n (HomologicalComplex.cyclesMap (sectionsIntegerMap φ ⊤) n z) =
      (sectionCocycle J n z).postcomp φ := by
  apply CochainComplex.HomComplex.Cocycle.ext
  change CochainComplex.HomComplex.Cochain.fromSingleMk _ (zero_add n) =
    (CochainComplex.HomComplex.Cochain.fromSingleMk _ (zero_add n)).comp
      (CochainComplex.HomComplex.Cochain.ofHom φ) (add_zero n)
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp]
  refine congrArg (fun f => CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n)) ?_
  apply (TopCat.ConstantSheaf.integralHomGlobalEquiv X (J'.X n)).injective
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality X _ _).symm
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (sectionsIntegerMap φ ⊤) n) z).trans ?_
  exact congrArg (fun s => (φ.f n).hom.app (op ⊤) s) (AddEquiv.apply_symm_apply _ _).symm

/-- The identification of the cohomology of global sections with hypercohomology is additive. -/
theorem sectionsHypercohomologyEquiv_add {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ)
    (x y : (sectionsIntegerComplex J ⊤).homology n) :
    sectionsHypercohomologyEquiv J bound hbound hinjective n (x + y) =
      sectionsHypercohomologyEquiv J bound hbound hinjective n x +
      sectionsHypercohomologyEquiv J bound hbound hinjective n y := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ n x
  obtain ⟨z', rfl⟩ := homologyπ_surjective _ n y
  rw [← map_add, sectionsHypercohomologyEquiv_homologyπ, sectionsHypercohomologyEquiv_homologyπ,
    sectionsHypercohomologyEquiv_homologyπ, sectionCocycle_add, map_add, ShiftedHom.map_add]
  rfl

/-- The additive identification of the cohomology of global sections with hypercohomology. -/
def sectionsHypercohomologyAddEquiv {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    (sectionsIntegerComplex J ⊤).homology n ≃+ hypercohomology J n :=
  { __ := sectionsHypercohomologyEquiv J bound hbound hinjective n
    map_add' := sectionsHypercohomologyEquiv_add J bound hbound hinjective n }

/-- The identification of the cohomology of global sections with hypercohomology is natural in
the complex of sheaves. -/
theorem sectionsHypercohomologyEquiv_naturality {X : TopCat.{u}}
    {J J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ} (φ : J ⟶ J')
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n))
    (bound' : ℤ) (hbound' : ∀ n, n < bound' → IsZero (J'.X n))
    (hinjective' : ∀ n, Injective (J'.X n)) (n : ℤ)
    (y : (sectionsIntegerComplex J ⊤).homology n) :
    sectionsHypercohomologyEquiv J' bound' hbound' hinjective' n
        (HomologicalComplex.homologyMap (sectionsIntegerMap φ ⊤) n y) =
      sectionsHypercohomologyEquiv J bound hbound hinjective n y ≫
        (shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).map
          (DerivedCategory.Q.map φ) := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ n y
  have e := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (sectionsIntegerMap φ ⊤) n) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  rw [e, sectionsHypercohomologyEquiv_homologyπ, sectionsHypercohomologyEquiv_homologyπ,
    sectionCocycle_naturality, CochainComplex.HomComplex.Cocycle.equivHomShift_symm_postcomp]
  change DerivedCategory.Q.map (_ ≫ _) ≫ _ = (DerivedCategory.Q.map _ ≫ _) ≫ _
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t => DerivedCategory.Q.map _ ≫ t)
    ((DerivedCategory.Q.commShiftIso n).hom.naturality φ)

/-- Homotopic morphisms into the resolution give the same comparison. -/
theorem totalComparison_eq_of_homotopy {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (g₁ g₂ : sheafifiedComplex K ⟶ J) [QuasiIso g₁] [QuasiIso g₂] (hg : Homotopy g₁ g₂)
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    totalComparison K bound hbound hreduced J g₁ Jbound hJbound hinjective n =
      totalComparison K bound hbound hreduced J g₂ Jbound hJbound hinjective n := by
  apply colimit.hom_ext
  intro U
  change toRefinedTotal K n U ≫ _ = toRefinedTotal K n U ≫ _
  rw [totalComparison_on_cover, totalComparison_on_cover]
  exact congrArg (fun t => t ≫ _) (homologyMap_totalCoefficientMap_eq_of_homotopy
    (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomotopy hg).compLeft (sheafificationUnit K))
      U n)

/-- The canonical comparison `H^n_ref(K) → ℍ^n(X, K^sh)`: the comparison with the sections of the
resolution `g : K^sh → J`, followed by the identification with hypercohomology of `J` and the
inverse of `Q(g)[n]`. -/
def canonicalTotalComparison {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    refinedTotalCohomology K n →+ hypercohomology (sheafifiedComplex K) n :=
  { toFun := fun x =>
      sectionsHypercohomologyAddEquiv J Jbound hJbound hinjective n
        (totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n x) ≫
          ((shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).mapIso
            (asIso (DerivedCategory.Q.map g))).inv
    map_zero' := by simp
    map_add' := by intros; simp only [map_add, Preadditive.add_comp] }

/-- The canonical comparison is bijective. -/
theorem canonicalTotalComparison_bijective {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    Function.Bijective (canonicalTotalComparison K bound hbound hreduced J g Jbound hJbound hinjective n) := by
  have hT : Function.Bijective
      (totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (totalComparison_isIso K bound hbound hreduced J g Jbound hJbound hinjective n)
  let e := (shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).mapIso
    (asIso (DerivedCategory.Q.map g))
  have hpost : Function.Bijective (fun f : hypercohomology J n => f ≫ e.inv) := by
    refine ⟨fun a b h => ?_, fun b => ⟨b ≫ e.hom, by simp⟩⟩
    simpa using congrArg (· ≫ e.hom) h
  exact hpost.comp ((sectionsHypercohomologyAddEquiv J Jbound hJbound hinjective n).bijective.comp hT)

/-- Composed with `Q(g)[n]`, the canonical comparison is the comparison with the sections of the
resolution. -/
theorem canonicalTotalComparison_to_resolution {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) (x : refinedTotalCohomology K n) :
    canonicalTotalComparison K bound hbound hreduced J g Jbound hJbound hinjective n x ≫
      (shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).map (DerivedCategory.Q.map g) =
    sectionsHypercohomologyAddEquiv J Jbound hJbound hinjective n
      (totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n x) := by
  let e := (shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).mapIso
    (asIso (DerivedCategory.Q.map g))
  change (_ ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The canonical comparison does not depend on the bounded below injective resolution. -/
theorem canonicalTotalComparison_independent {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ)
    (J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (g' : sheafifiedComplex K ⟶ J') [QuasiIso g']
    (Jbound' : ℤ) (hJbound' : ∀ k, k < Jbound' → IsZero (J'.X k))
    (hinjective' : ∀ k, Injective (J'.X k)) :
    canonicalTotalComparison K bound hbound hreduced J g Jbound hJbound hinjective n =
    canonicalTotalComparison K bound hbound hreduced J' g' Jbound' hJbound' hinjective' n := by
  have : J'.IsKInjective := by
    have : J'.IsStrictlyGE Jbound' := (CochainComplex.isStrictlyGE_iff J' Jbound').mpr hJbound'
    have : ∀ k, Injective (J'.X k) := hinjective'
    exact CochainComplex.isKInjective_of_injective J' Jbound'
  obtain ⟨φ, hφ⟩ := DerivedCategory.exists_Q_map_eq_of_isKInjective
    (inv (DerivedCategory.Q.map g) ≫ DerivedCategory.Q.map g')
  have hgφ : DerivedCategory.Q.map (g ≫ φ) = DerivedCategory.Q.map g' := by
    rw [Functor.map_comp, hφ, IsIso.hom_inv_id_assoc]
  obtain ⟨H⟩ := DerivedCategory.nonempty_homotopy_of_Q_map_eq (g ≫ φ) g' hgφ
  have : QuasiIso (g ≫ φ) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hgφ]
    infer_instance
  have hT : totalComparison K bound hbound hreduced J' g' Jbound' hJbound' hinjective' n =
      totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n ≫
        HomologicalComplex.homologyMap (sectionsIntegerMap φ ⊤) n :=
    (totalComparison_eq_of_homotopy K bound hbound hreduced J' (g ≫ φ) g' H Jbound' hJbound'
      hinjective' n).symm.trans
      (totalComparison_independent K bound hbound hreduced J g Jbound hJbound hinjective n J'
        (g ≫ φ) Jbound' hJbound' hinjective' φ rfl).symm
  ext x
  change sectionsHypercohomologyEquiv J Jbound hJbound hinjective n
      (totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n x) ≫
        (shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).map
          (inv (DerivedCategory.Q.map g)) =
    sectionsHypercohomologyEquiv J' Jbound' hJbound' hinjective' n
      (totalComparison K bound hbound hreduced J' g' Jbound' hJbound' hinjective' n x) ≫
        (shiftFunctor (DerivedCategory (TopCat.Sheaf AddCommGrpCat.{u} X)) n).map
          (inv (DerivedCategory.Q.map g'))
  rw [hT, ConcreteCategory.comp_apply, sectionsHypercohomologyEquiv_naturality φ Jbound hJbound
    hinjective Jbound' hJbound' hinjective', Category.assoc, ← Functor.map_comp, hφ,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The counit of sheafification identifies the sheafification of the underlying complex of
presheaves of a complex of sheaves with the complex itself. -/
def sheafificationCounitIso {X : TopCat.{u}} (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) :
    sheafifiedComplex (underlyingComplex K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => @asIso (TopCat.Sheaf AddCommGrpCat.{u} X) inferInstance _ _
      ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).counit.app (K.X n))
      (CategoryTheory.isIso_sheafificationAdjunction_counit (K.X n)))
    (by
      intro i j hij
      exact ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).counit.naturality (K.d i j)).symm)

/-- The components of `sheafificationCounitIso` are the counit of sheafification. -/
theorem sheafificationCounitIso_component {X : TopCat.{u}} (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    (sheafificationCounitIso K).hom.f n =
      (CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).counit.app (K.X n) :=
  rfl

end TopologicalSpace.OpenCover.FullCech
