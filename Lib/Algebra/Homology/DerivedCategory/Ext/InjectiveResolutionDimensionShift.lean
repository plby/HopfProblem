/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.DerivedCategory.Ext.ExactAugmentedCochainComplex
public import Lib.Algebra.Homology.DerivedCategory.Ext.AcyclicResolutionExactFunctor
public import Lib.Algebra.Homology.DerivedCategory.Ext.InjectiveResolutionHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Dimension shifting along an injective resolution

For an injective resolution `I` of `F` in an abelian category and an object `P`, this file
identifies `Ext^{n+1}(P, F)` with the homology `H^{n+1}(Hom(P, I•))` by dimension shifting: the
resolution breaks into the short exact sequences of its cycle objects, each term `Iⁱ` is
`Ext`-acyclic because it is injective, and the iterated connecting isomorphisms of
`AcyclicResolution.extIsoHomology` end at the homology of the complex `Ext⁰(P, I•)`, which is
termwise `Hom(P, I•)`.  No cone, altered differential or sign enters the construction.

The identification is natural in `P` (`dimensionShiftIso_naturality_left`), so its inverses form
a natural isomorphism `dimensionShiftNatIso` between the represented homology functor and
`Ext^{n+1}(-, F)`.

## Main definitions

* `CategoryTheory.Abelian.Ext.ExactAugmentedCochainComplex.ofInjectiveResolution`: an injective
  resolution as an exact augmented complex.
* `CategoryTheory.InjectiveResolution.dimensionShiftIso`:
  `Ext^{n+1}(P, F) ≅ H^{n+1}(Hom(P, I•))`.
* `CategoryTheory.InjectiveResolution.dimensionShiftNatIso`: the inverse identifications as a
  natural isomorphism in `P`.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], Exercise 2.4.3 (dimension
  shifting) and §2.5 (`Ext` computed from an injective resolution).
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v

namespace CategoryTheory.Abelian.Ext.ExactAugmentedCochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {Y : C}

/-- An injective resolution as an exact augmented complex. -/
def ofInjectiveResolution (I : InjectiveResolution Y) : ExactAugmentedCochainComplex (C := C) where
  F := Y
  complex := I.cocomplex
  ι := I.ι.f 0
  zero := I.ι_f_zero_comp_complex_d
  initialExact := I.exact₀
  mono_ι := by
    have : Mono (I.ι.f 0) := inferInstance
    exact this
  positiveExact n := I.exact_succ n

end CategoryTheory.Abelian.Ext.ExactAugmentedCochainComplex

namespace CategoryTheory.InjectiveResolution

open CategoryTheory.InjectiveResolution CategoryTheory.Abelian.Ext Opposite

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{v} D]
variable {F : D} (I : InjectiveResolution F) (P : D)

set_option backward.isDefEq.respectTransparency false

/-- The tower of short exact sequences of cycle objects of an injective resolution, as an
indexed acyclic resolution of the resolved object. -/
abbrev dimensionShiftTower := (ExactAugmentedCochainComplex.ofInjectiveResolution I).toAcyclicResolution

/-- The complex `Ext⁰(P, I•)` of the dimension-shift tower is termwise the complex `Hom(P, I•)`,
through `Ext.addEquiv₀`. -/
def extZeroHomComplexIso :
    (dimensionShiftTower I).evaluatedComplex P ≅ evaluatedResolution I P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun _ => Ext.addEquiv₀.toAddCommGrpIso)
    (by
      rintro i j rfl
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      rw [AcyclicResolution.evaluatedComplex_d]
      change Ext.addEquiv₀ (Ext.mk₀ φ) ≫ I.cocomplex.d i (i+1) =
        Ext.addEquiv₀ ((Ext.mk₀ φ).comp (Ext.mk₀ ((dimensionShiftTower I).d i)) (add_zero 0))
      rw [Ext.mk₀_comp_mk₀, ExactAugmentedCochainComplex.toAcyclicResolution_d]
      exact (congrArg (fun f => f ≫ I.cocomplex.d i (i+1))
        (Ext.addEquiv₀.apply_symm_apply φ)).trans
          (Ext.addEquiv₀.apply_symm_apply (φ ≫ I.cocomplex.d i (i+1))).symm)

/-- The terms of an injective resolution are `Ext`-acyclic: `Ext^{q}(P, Iⁱ) = 0` for `q > 0`. -/
theorem dimensionShiftAcyclic : (dimensionShiftTower I).IsAcyclicFor P := by
  intro i q hq
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q-1, by omega⟩
  have : Injective ((dimensionShiftTower I).X i) := I.injective i
  exact ⟨fun a b => (Ext.eq_zero_of_injective a).trans (Ext.eq_zero_of_injective b).symm⟩

/-- Dimension shifting: `Ext^{n+1}(P, F) ≅ H^{n+1}(Hom(P, I•))`, the iterated connecting
isomorphisms of the cycle tower followed by the termwise identification `Ext⁰ = Hom`. -/
def dimensionShiftIso (n : ℕ) :
    AddCommGrpCat.of (Ext P F (n+1)) ≅ (evaluatedResolution I P).homology (n+1) :=
  (dimensionShiftTower I).extIsoHomology P (dimensionShiftAcyclic I P) n ≪≫
    HomologicalComplex.homologyMapIso (extZeroHomComplexIso I P) (n+1)

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.InjectiveResolution

open CategoryTheory.InjectiveResolution CategoryTheory.Abelian.Ext Opposite

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{v} D]
variable [EnoughInjectives D] {F : D} (I : InjectiveResolution F)

set_option backward.isDefEq.respectTransparency false

/-- Dimension shifting is natural in the first variable: for `a : P' ⟶ P`, precomposition with
`a` on `Ext^{n+1}(-, F)` corresponds to precomposition with `a` on `H^{n+1}(Hom(-, I•))`. -/
theorem dimensionShiftIso_naturality_left {P P' : D} (a : P' ⟶ P) (n : ℕ) :
    ((extFunctor (C := D) (n + 1)).map a.op).app F ≫
      (dimensionShiftIso I P' n).hom =
    (dimensionShiftIso I P n).hom ≫
      HomologicalComplex.homologyMap (evaluatedResolutionMap I a) (n + 1) := by
  have h := AcyclicResolution.extIsoHomology_naturality
    (𝟭 D) a (dimensionShiftTower I) (dimensionShiftAcyclic I P) (dimensionShiftAcyclic I P') n
  have he : AcyclicResolution.comparisonHom (𝟭 D) a F (n+1) =
      ((extFunctor (C := D) (n+1)).map a.op).app F := by
    apply AddCommGrpCat.ext
    intro x
    change (Ext.mk₀ a).comp (x.mapExactFunctor (𝟭 D)) (zero_add _) = _
    rw [Ext.mapExactFunctor_id]
    rfl
  have hc : AcyclicResolution.evaluatedComplexMap (𝟭 D) a (dimensionShiftTower I) ≫
      (extZeroHomComplexIso I P').hom =
      (extZeroHomComplexIso I P).hom ≫ evaluatedResolutionMap I a := by
    ext i x
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    change Ext.addEquiv₀ (ExactFunctorComparison.map (𝟭 D) a ((dimensionShiftTower I).X i) 0
      (Ext.mk₀ φ)) = a ≫ Ext.addEquiv₀ (Ext.mk₀ φ)
    rw [ExactFunctorComparison.map_mk₀]
    change Ext.addEquiv₀ (Ext.mk₀ (a ≫ φ)) = a ≫ Ext.addEquiv₀ (Ext.mk₀ φ)
    exact (Ext.addEquiv₀.apply_symm_apply (a ≫ φ)).trans
      (congrArg (fun f => a ≫ f) (Ext.addEquiv₀.apply_symm_apply φ)).symm
  have hh := congrArg (fun k => HomologicalComplex.homologyMap k (n+1)) hc
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hh
  change AcyclicResolution.comparisonHom (𝟭 D) a F (n+1) ≫
    ((dimensionShiftTower I).extIsoHomology P' (dimensionShiftAcyclic I P') n).hom = _ at h
  rw [he] at h
  change _ ≫ ((dimensionShiftTower I).extIsoHomology P' (dimensionShiftAcyclic I P') n).hom ≫
      HomologicalComplex.homologyMap (extZeroHomComplexIso I P').hom (n+1) = _
  rw [← Category.assoc, h, Category.assoc, hh]
  rfl

/-- The inverse dimension-shift identifications `H^{n+1}(Hom(P, I•)) ≅ Ext^{n+1}(P, F)`, as a
natural isomorphism in `P`. -/
def dimensionShiftNatIso (n : ℕ) :
    coyonedaHomologyFunctor I.cocomplex (n+1) ≅
      (extFunctor (C := D) (n+1)).flip.obj F :=
  NatIso.ofComponents (fun P => (dimensionShiftIso I P.unop n).symm) (by
    intro P P' a
    change HomologicalComplex.homologyMap (evaluatedResolutionMap I a.unop) (n+1) ≫
      (dimensionShiftIso I P'.unop n).inv =
      (dimensionShiftIso I P.unop n).inv ≫ ((extFunctor (n+1)).map a).app F
    have hn := dimensionShiftIso_naturality_left I a.unop n
    change ((extFunctor (C := D) (n+1)).map a).app F ≫
      (dimensionShiftIso I P'.unop n).hom =
      (dimensionShiftIso I P.unop n).hom ≫
      HomologicalComplex.homologyMap (evaluatedResolutionMap I a.unop) (n+1) at hn
    apply (cancel_mono (dimensionShiftIso I P'.unop n).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
      (congrArg (fun k => (dimensionShiftIso I P.unop n).inv ≫ k) hn).symm)

end CategoryTheory.InjectiveResolution
