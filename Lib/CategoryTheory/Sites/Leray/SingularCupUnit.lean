/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SingularCechCup
public import Lib.CategoryTheory.Sites.Leray.TwoOpenClutching
public import Lib.Topology.Sheaves.SingularCochainSheaf.ZeroComparison

/-!
# The degree-zero unit of the cup product of higher direct images

Let `f : X → Y` be continuous, `X` locally contractible, Hausdorff and hereditarily paracompact,
and `I` an injective resolution of `ℤ_X`.  The cup product pairing
`μ : R⁰f_*ℤ × Rⁿf_*ℤ → R⁰⁺ⁿf_*ℤ` of `SingularCechCup` is the sheafification of the sectionwise
singular cup products.  This file proves that the unit `ℤ_Y → R⁰f_*ℤ_X` acts through `μ` as
multiplication by the coefficient, in every degree `n` (`sheafCup_constantBaseUnit`):

`μ(k, x) = k • x`  for `k ∈ ℤ` and every section `x` of `Rⁿf_*ℤ_X`,

read in `R⁰⁺ⁿf_*ℤ_X = Rⁿf_*ℤ_X` along `0 + n = n`; `sheafCup_constantBaseUnit_two` is the case
`n = 2`, where the identification is definitional.

The proof has two steps.

* In degree zero the unit on the constant section `1` over an open `W` is the cohomology unit
  of the singular unit class `1 ∈ H⁰(f⁻¹W; ℤ)`.  Both sections are compared after the
  injective map `R⁰f_*ℤ ≅ H⁰(f_*I) → (f_*I)⁰ / B⁰` (the opcycles, which equal `(f_*I)⁰` in
  degree zero): the unit side is the pushed-forward augmentation
  of `I` on the constant section (`constantBaseUnit_homologyι`), and the singular side is the
  image of the constant cochain `1` under `C⁰(f⁻¹W; ℤ) → Γ(f⁻¹W, 𝒮⁰) → Γ(f⁻¹W, I⁰)`, which
  is again the augmentation of `I`, since the comparison `𝒮^• → I^•` extends the identity of
  `ℤ_X`.
* A section `x` of `Rⁿf_*ℤ_X` is, near every point, the cohomology unit of a singular class `y`.
  There `μ(1, x) = αₙ(1 ⌣ y) = αₙ(y) = x` by the defining property of `μ` and the unit property
  of the singular cup product (on a singular `n`-simplex, `(1 ⌣ v)(σ) = 1 · v(σ)`, the back face
  of `σ` being `σ` itself), and sections of a sheaf agreeing near every point agree.  No global
  lift of `x` is used.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Abelian.Ext
  CategoryTheory.InjectiveResolution Opposite TopologicalSpace CategoryTheory.Sheaf.Leray
  CategoryTheory.Sheaf.Leray.SingularComparison

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- Transport along an equality of degrees commutes with a degreewise family of maps. -/
private theorem transport_natural {F G : ℕ → Type*} (g : ∀ m, F m → G m) {a b : ℕ}
    (h : a = b) (x : F a) :
    g b (h ▸ x) = h ▸ g a x := by
  subst h
  rfl

/-- A cochain transported along an equality of degrees `a = b`, evaluated on a `b`-simplex, is the
original cochain evaluated on the same simplex read as an `a`-simplex. -/
private theorem transport_cochain_simplex (Z : Type) [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) a)
    (σ : TopCat.SingularSmallChains.SingularSimplex Z b) :
    (h ▸ v) (TopCat.SingularSmallChains.simplexChain Z b σ) =
      v (TopCat.SingularSmallChains.simplexChain Z a (σ.comp (SingularCapProduct.simplexMap
        (fun i : Fin (a + 1) => (⟨i.val, h ▸ i.isLt⟩ : Fin (b + 1)))))) := by
  subst h
  rw [show (fun i : Fin (a + 1) => (⟨i.val, i.isLt⟩ : Fin (a + 1))) = id from rfl,
    SingularCapProduct.simplexMap_id]
  rfl

/-- The constant `0`-cochain `1` is a left unit for the cup product with `n`-cochains. -/
private theorem constantCochain_one_cup (Z : Type) [TopologicalSpace Z]
    (n : ℕ) (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) n) :
    AlgebraicTopology.SingularCochains.cup 0 n
      (TopCat.SingularCochainSheaf.constantCochain Z (AddCommGrpCat.of ℤ) 1) v = (Nat.zero_add n).symm ▸ v := by
  refine AlgebraicTopology.SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) (0 + n) fun σ => ?_
  refine (AlgebraicTopology.SingularCochains.cup_simplex 0 n _ v σ).trans ?_
  rw [TopCat.SingularCochainSheaf.constantCochain_simplexChain, one_mul, transport_cochain_simplex]
  have h : (fun i : Fin (n + 1) => (⟨0 + i.val, by omega⟩ : Fin (0 + n + 1))) =
      fun i => ⟨i.val, (Nat.zero_add n).symm ▸ i.isLt⟩ :=
    funext fun i => Fin.ext (Nat.zero_add _)
  change v (TopCat.SingularSmallChains.simplexChain Z n (σ.comp (SingularCapProduct.simplexMap
    (fun i : Fin (n + 1) => (⟨0 + i.val, by omega⟩ : Fin (0 + n + 1)))))) = _
  rw [h]

/-- The degree-zero cycle of the constant cochain `1`. -/
private def constantCycle (Z : Type) [TopologicalSpace Z] :
    (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).cycles 0 :=
  ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).sc 0).abCyclesIso.inv
    ⟨TopCat.SingularCochainSheaf.constantCochain Z (AddCommGrpCat.of ℤ) 1,
      CochainCocycle.sc_g_apply_eq_zero _ 0 (CochainCocycle.mkCocycle _ 0 _
        (TopCat.SingularCochainSheaf.constantCochain_d_zero Z (AddCommGrpCat.of ℤ) 1))⟩

/-- The constant zero-cycle `1` is sent by the cycle inclusion to the constant cochain `1`. -/
private theorem constantCycle_iCycles (Z : Type) [TopologicalSpace Z] :
    (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).iCycles 0
      (constantCycle Z) = TopCat.SingularCochainSheaf.constantCochain Z (AddCommGrpCat.of ℤ) 1 :=
  ShortComplex.abCyclesIso_inv_apply_iCycles _ _

/-- The unit class `1 ∈ H⁰(Z; ℤ)`, the class of the constant cochain `1`. -/
def singularUnit (Z : Type) [TopologicalSpace Z] :
    AlgebraicTopology.SingularCochains.integralCohomology Z 0 :=
  (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).homologyπ 0 (((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).sc 0).abCyclesIso.inv
    ⟨TopCat.SingularCochainSheaf.constantCochain Z (AddCommGrpCat.of ℤ) 1,
      CochainCocycle.sc_g_apply_eq_zero _ 0 (CochainCocycle.mkCocycle _ 0 _
        (TopCat.SingularCochainSheaf.constantCochain_d_zero Z (AddCommGrpCat.of ℤ) 1))⟩)

/-- The unit class is the class of the constant zero-cycle `1`. -/
private theorem singularUnit_eq (Z : Type) [TopologicalSpace Z] :
    singularUnit Z =
      (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).homologyπ 0
        (constantCycle Z) :=
  rfl

/-- The unit class is a left unit for the cup product with degree-`n` classes. -/
private theorem singularUnit_cup (Z : Type) [TopologicalSpace Z]
    (n : ℕ) (y : AlgebraicTopology.SingularCochains.integralCohomology Z n) :
    AlgebraicTopology.SingularCochains.cohomologyCup Z 0 n (singularUnit Z) y = (Nat.zero_add n).symm ▸ y := by
  obtain ⟨v, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).homologyπ n)).1
      inferInstance y
  rw [singularUnit_eq]
  refine (AlgebraicTopology.SingularCochains.cohomologyCup_cycles Z 0 n _ v
    ((Nat.zero_add n).symm ▸ v) ?_).trans ?_
  · rw [constantCycle_iCycles]
    exact (transport_natural (fun m (c : (AlgebraicTopology.SingularCochains.complex Z
      (AddCommGrpCat.of ℤ)).cycles m) =>
        (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).iCycles m c) _ v).trans
      (constantCochain_one_cup Z n _).symm
  · exact transport_natural (fun m (c : (AlgebraicTopology.SingularCochains.complex Z
      (AddCommGrpCat.of ℤ)).cycles m) =>
        (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).homologyπ m c) _ v

/-- The unit class of `H⁰(f⁻¹W; ℤ)` as a section of the singular cohomology presheaf. -/
private def preUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) :
    (preCohomology f 0).obj (op W) :=
  (singularEvaluation f W 0).symm (singularUnit _)

/-- The presheaf unit is the inverse evaluation of the unit class. -/
private theorem preUnit_eq {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) :
    preUnit f W = (singularEvaluation f W 0).symm (singularUnit ((Opens.map f).obj W)) :=
  rfl

/-- The sectionwise cup product with the unit class is the identity in every degree. -/
private theorem preCohomologyCup_preUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y)
    (n : ℕ) (y : (preCohomology f n).obj (op W)) :
    preCohomologyCup f 0 n W (preUnit f W) y = (Nat.zero_add n).symm ▸ y := by
  apply (singularEvaluation f W (0 + n)).injective
  rw [preCohomologyCup_evaluation, preUnit, AddEquiv.apply_symm_apply, singularUnit_cup]
  exact (transport_natural (fun m (z : (preCohomology f m).obj (op W)) =>
    singularEvaluation f W m z) _ y).symm

/-- On a constant cochain, the comparison `C⁰(f⁻¹W; ℤ) → Γ(W, f_*I⁰)` is the augmentation of `I`
on the constant section. -/
private theorem presheafComparison_constantCochain {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (W : Opens Y) :
    ((presheafComparison f hLC I).f 0).app (op W)
        (TopCat.SingularCochainSheaf.constantCochain ((Opens.map f).obj W) (AddCommGrpCat.of ℤ) 1) =
      (I.ι.f 0).hom.app (op ((Opens.map f).obj W))
        ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).app
          (op ((Opens.map f).obj W)) (ULift.up 1)) := by
  let U' : Opens X := (Opens.map f).obj W
  let σ := TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
    (integerResolution X I)
  have hA := ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.toSheafify_naturality
    (Opens.grothendieckTopology X)
      (TopCat.SingularCochainSheaf.presheafAugmentation X (AddCommGrpCat.of ℤ))) (op U')) (1 : ℤ)
  have hσ := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ => φ.hom)
    (TopCat.SingularCochainSheaf.toInjectiveResolution_augmentation X (AddCommGrpCat.of ℤ) hLC
      (integerResolution X I))) (op U'))
    ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of ℤ)).app (op U') (1 : ℤ))
  have hι : (integerResolution X I).ι.f 0 = (integerCoefficientIso X).hom ≫ I.ι.f 0 := by
    change ((CochainComplex.single₀ _).map (integerCoefficientIso X).hom).f 0 ≫ I.ι.f 0 = _
    rw [CochainComplex.single₀_map_f_zero]
    rfl
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.toSheafify_naturality
    (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).map (show AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift.{0} ℤ) from
        (AddEquiv.ulift.{0, 0} (α := ℤ)).symm.toAddCommGrpIso.hom)))
      (op U')) (show AddCommGrpCat.of ℤ from (1 : ℤ))
  exact (congrArg (fun t => (σ.f 0).hom.app (op U') t) hA).trans (hσ.trans
    ((congrArg (fun φ => φ.hom.app (op U')
      ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of ℤ)).app (op U') (1 : ℤ))) hι).trans
      (congrArg (fun t => (I.ι.f 0).hom.app (op U') t) he.symm)))

/-- The unit `ℤ_Y → R⁰f_*ℤ_X` on the constant section `1`, read in `(f_*I)⁰ / B⁰`. -/
private theorem constantBaseUnit_one_homologyι {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (W : Opens Y) :
    ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom ≫
        (pushedResolution f I).homologyι 0).hom.app (op W)
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op W)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up 1))) =
      ((pushedResolution f I).pOpcycles 0).hom.app (op W)
        ((I.ι.f 0).hom.app (op ((Opens.map f).obj W))
          ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).app
            (op ((Opens.map f).obj W)) (ULift.up 1))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ => φ.hom)
    (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit_homologyι f I)) (op W))
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up 1))
  exact h.trans (congrArg (fun t => ((pushedResolution f I).pOpcycles 0).hom.app (op W)
    ((I.ι.f 0).hom.app (op ((Opens.map f).obj W)) t))
    (TopCat.ConstantSheaf.pushforwardHom_app_unit (AddCommGrpCat.of (ULift.{0} ℤ)) f W (ULift.up 1)))

/-- The cohomology unit of the singular unit class, read in `(f_*I)⁰ / B⁰`, is the comparison
image of the constant cochain `1`. -/
private theorem cohomologyUnit_preUnit_homologyι {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (W : Opens Y) :
    ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom ≫
        (pushedResolution f I).homologyι 0).hom.app (op W)
      ((cohomologyUnit f hLC I 0).app (op W) (preUnit f W)) =
      ((pushedResolution f I).pOpcycles 0).hom.app (op W)
        (((presheafComparison f hLC I).f 0).app (op W)
          (TopCat.SingularCochainSheaf.constantCochain ((Opens.map f).obj W)
            (AddCommGrpCat.of ℤ) 1)) := by
  have := presheafEvaluation_additive (X := Y) W
  have := presheafEvaluation_preservesFiniteLimits (X := Y) W
  have := presheafEvaluation_preservesFiniteColimits (X := Y) W
  let K := pushedResolution f I
  let S := singularPresheafComplex f
  let P := underlyingPresheafComplex K
  let E := presheafEvaluation (X := Y) W
  let pC := presheafComparison f hLC I
  let c' : ((S.sc 0).map E).cycles := constantCycle ((Opens.map f).obj W)
  let c₀ : (S.cycles 0).obj (op W) := ((S.sc 0).mapCyclesIso E).hom c'
  have h1 : preUnit f W = (S.homologyπ 0).app (op W) c₀ :=
    ConcreteCategory.congr_hom (homologyπ_mapHomologyIso_hom (S.sc 0) E) c'
  have h2 : (S.iCycles 0).app (op W) c₀ =
      TopCat.SingularCochainSheaf.constantCochain ((Opens.map f).obj W) (AddCommGrpCat.of ℤ) 1 :=
    (ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (S.sc 0) E) c').trans
      (constantCycle_iCycles _)
  let c : (P.cycles 0).obj (op W) := (HomologicalComplex.cyclesMap pC 0).app (op W) c₀
  have h3 : (HomologicalComplex.homologyMap pC 0).app (op W) ((S.homologyπ 0).app (op W) c₀) =
      (P.homologyπ 0).app (op W) c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (HomologicalComplex.homologyπ_naturality pC 0) (op W)) c₀
  have h4 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (CategoryTheory.CochainComplex.MappingFibre.homologyπ_toSheafify_sheafHomologyIso_inv K 0)
      (op W)) c
  let w := ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (P.cycles 0) ≫
      ((P.sc 0).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv.hom ≫
        (HomologicalComplex.cyclesMap (sheafificationComplexIso K).hom 0).hom).app (op W)) c
  have h5 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun φ => φ.hom) (K.homology_π_ι 0)) (op W)) w
  have h6 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (CategoryTheory.CochainComplex.MappingFibre.sheafifiedCycles_iCycles K 0) (op W)) c
  have h7 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (HomologicalComplex.cyclesMap_i pC 0) (op W)) c₀
  have he₀ : ∀ z, (higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom.hom.app
      (op W) ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).inv.hom.app
        (op W) z) = z := fun z =>
    congrArg (fun φ => φ.hom.app (op W) z)
      (higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).inv_hom_id
  change (K.homologyι 0).hom.app (op W)
    ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom.hom.app (op W)
      ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).inv.hom.app (op W)
        ((sheafHomologyIsoSheafification K 0).inv.hom.app (op W)
          ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (homologyPresheaf K 0)).app (op W)
            ((HomologicalComplex.homologyMap pC 0).app (op W) (preUnit f W)))))) = _
  rw [he₀, h1, h3]
  refine (congrArg (fun z => (K.homologyι 0).hom.app (op W) z) h4).trans ?_
  refine h5.trans ?_
  exact congrArg (fun z => (K.pOpcycles 0).hom.app (op W) z)
    (h6.trans (h7.trans (congrArg (fun z => (pC.f 0).app (op W) z) h2)))

/-- **Degree-zero unit.** The unit `ℤ_Y → R⁰f_*ℤ_X` on the constant section `1` is the
cohomology unit of the singular unit class: the augmentation identity of `constantBaseUnit` in
degree zero. -/
theorem constantBaseUnit_one {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (W : Opens Y) :
    (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op W)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up 1)) =
      (cohomologyUnit f hLC I 0).app (op W) ((singularEvaluation f W 0).symm (singularUnit ((Opens.map f).obj W))) := by
  have : Mono ((pushedResolution f I).homologyι 0) :=
    inferInstanceAs (Mono ((pushedResolution f I).sc 0).homologyι)
  have : Mono ((pushedResolution f I).homologyι 0).hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono (Opens.grothendieckTopology Y) AddCommGrpCat
      _).mp this
  have hι : Function.Injective (((pushedResolution f I).homologyι 0).hom.app (op W)) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have he : Function.Injective
      ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom.hom.app
        (op W)) := fun a b hab => by
    have hinv : ∀ z,
        (higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).inv.hom.app
          (op W)
          ((higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom.hom.app
            (op W) z) = z := fun z =>
      congrArg (fun φ => φ.hom.app (op W) z)
        (higherDirectImageResolutionIso f (TopCat.ConstantSheaf.integralSheaf X) I 0).hom_inv_id
    rw [← hinv a, ← hinv b, hab]
  apply he
  apply hι
  exact (constantBaseUnit_one_homologyι f I W).trans
    ((congrArg (fun z => ((pushedResolution f I).pOpcycles 0).hom.app (op W) z)
      (presheafComparison_constantCochain f hLC I W).symm).trans
        (cohomologyUnit_preUnit_homologyι f hLC I W).symm)

/-- The unit `ℤ_Y → R⁰f_*ℤ_X` acts on `Rⁿf_*ℤ_X` through the cup product pairing of higher
direct images as multiplication by the coefficient: `μ(k, x) = k • x`, read in
`R⁰⁺ⁿf_*ℤ_X = Rⁿf_*ℤ_X`. -/
theorem sheafCup_constantBaseUnit {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (n : ℕ) (V : Opens Y) (k : ℤ)
    (x : (higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) n).obj.obj (op V)) :
    (sheafCup f hLC I 0 n).val V
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up k))) x = (Nat.zero_add n).symm ▸ (k • x) := by
  have hW : (Opens.grothendieckTopology Y).W (cohomologyUnit f hLC I n) :=
    ((Opens.grothendieckTopology Y).W_iff _).2 (cohomologyUnit_sheafification_isIso f hLC I n)
  have := hW.isLocallySurjective
  have hk : ULift.up.{0} k = k • ULift.up.{0} (1 : ℤ) := by
    ext; simp
  have hc : (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up k)) =
      k • (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up 1)) := by
    rw [hk, map_zsmul]
    exact map_zsmul
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)).hom k _
  rw [hc, LinearMap.map_smul, LinearMap.smul_apply]
  refine Eq.trans ?_ (transport_natural (fun m (z : (higherDirectImageSheaf f
    (TopCat.ConstantSheaf.integralSheaf X) m).obj.obj (op V)) => k • z) (Nat.zero_add n).symm x)
  congr 1
  have hloc : ∀ p ∈ V, ∃ (W : Opens Y) (i : W ⟶ V), p ∈ W ∧
      (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (0 + n)).obj.map i.op
          ((sheafCup f hLC I 0 n).val V
            ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
              ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
                ((Functor.const (Opens Y)ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up 1))) x) =
        (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (0 + n)).obj.map i.op
          ((Nat.zero_add n).symm ▸ x) := by
    intro p hp
    obtain ⟨W, hWV, ⟨y, hy⟩, hpW⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff (cohomologyUnit f hLC I n)).1 this V x p hp
    refine ⟨W, homOfLE hWV, hpW, ?_⟩
    rw [(sheafCup f hLC I 0 n).property]
    have hcW : (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0).obj.map
          (homOfLE hWV).op
          ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
            ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
              ((Functor.const (Opens Y)ᵒᵖ).obj
                (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up 1))) =
        (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op W)
          ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
            ((Functor.const (Opens Y)ᵒᵖ).obj
              (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up 1)) := by
      have h1 := ConcreteCategory.congr_hom
        ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.naturality
          (homOfLE hWV).op)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up 1))
      have h2 := ConcreteCategory.congr_hom
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).naturality (homOfLE hWV).op) (ULift.up 1)
      exact h1.symm.trans (congrArg (fun z =>
        (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op W) z) h2.symm)
    have hy' : (cohomologyUnit f hLC I n).app (op W) y =
        (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) n).obj.map
          (homOfLE hWV).op x := hy
    rw [hcW, constantBaseUnit_one f hLC I W, ← preUnit_eq, ← hy', sheafCup_cohomologyUnit,
      preCohomologyCup_preUnit]
    refine (transport_natural (fun m (z : (preCohomology f m).obj (op W)) =>
      (cohomologyUnit f hLC I m).app (op W) z) (Nat.zero_add n).symm y).trans ?_
    refine Eq.trans ?_ (transport_natural (fun m (z : (higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) m).obj.obj (op V)) =>
        (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) m).obj.map
          (homOfLE hWV).op z) (Nat.zero_add n).symm x).symm
    rw [hy']
  choose W i hp hW using hloc
  refine (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (0 + n)).eq_of_locally_eq'
    (fun p : V => W p.1 p.2) V (fun p => i p.1 p.2) ?_ _ _ (fun p => hW p.1 p.2)
  intro p hpV
  exact Opens.mem_iSup.2 ⟨⟨p, hpV⟩, hp p hpV⟩

/-- The unit `ℤ_Y → R⁰f_*ℤ_X` acts on `R²f_*ℤ_X` through the cup product pairing of higher
direct images as multiplication by the coefficient: `μ(k, x) = k • x`. -/
theorem sheafCup_constantBaseUnit_two {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (V : Opens Y) (k : ℤ)
    (x : (higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) 2).obj.obj (op V)) :
    (sheafCup f hLC I 0 2).val V
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up k))) x = k • x :=
  sheafCup_constantBaseUnit f hLC I 2 V k x

end CategoryTheory.Sheaf.Leray.SingularComparison
