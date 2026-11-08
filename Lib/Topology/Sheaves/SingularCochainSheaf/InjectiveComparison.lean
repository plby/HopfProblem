/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.SingularCochainSheaf.ResolutionPositive
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Comparison of the singular-cochain resolution with an injective resolution

The resolution-comparison theorem: an exact augmented complex `0 → F → K⁰ → K¹ → ⋯` maps to any
injective resolution of `F` by a chain map extending the identity of `F`, unique up to chain
homotopy.  The map is built degree by degree, extending first the augmentation through
injectivity and then across boundaries using exactness of the source.  We apply this to the
resolution of the constant sheaf by the singular-cochain sheaves `𝒮^•_X` of a locally
contractible space.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], Comparison
  Theorem 2.3.7 (dual form).
* [G. E. Bredon, *Sheaf theory*][bredon97], III.1.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Abelian.Ext.ExactAugmentedCochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : ExactAugmentedCochainComplex (C := C)) {Y : C} (I : InjectiveResolution Y)

section Desc

variable (f : R.F ⟶ Y)

/-- Degree zero of the comparison: extend `F ⟶ Y ⟶ I⁰` along the monomorphism `F ⟶ K⁰`. -/
def injectiveDescFZero : R.complex.X 0 ⟶ I.cocomplex.X 0 :=
  have := R.mono_ι
  Injective.factorThru (f ≫ I.ι.f 0) R.ι

@[reassoc (attr := simp)]
theorem ι_injectiveDescFZero : R.ι ≫ R.injectiveDescFZero I f = f ≫ I.ι.f 0 := by
  have := R.mono_ι
  exact Injective.comp_factorThru _ _

/-- Degree one of the comparison, extended across the image of `K⁰ ⟶ K¹`. -/
def injectiveDescFOne : R.complex.X 1 ⟶ I.cocomplex.X 1 :=
  R.initialExact.descToInjective (R.injectiveDescFZero I f ≫ I.cocomplex.d 0 1) (by
    change R.ι ≫ R.injectiveDescFZero I f ≫ I.cocomplex.d 0 1 = 0
    have h₀ : I.ι.f 0 ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
    rw [ι_injectiveDescFZero_assoc]
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => f ≫ k) h₀).trans Limits.comp_zero))

@[simp]
theorem injectiveDescFOne_zero_comm :
    R.complex.d 0 1 ≫ R.injectiveDescFOne I f =
      R.injectiveDescFZero I f ≫ I.cocomplex.d 0 1 :=
  R.initialExact.comp_descToInjective _ _

/-- The inductive step of the comparison, extended across the image of `Kⁿ⁺¹ ⟶ Kⁿ⁺²`. -/
def injectiveDescFSucc (n : ℕ)
    (g : R.complex.X n ⟶ I.cocomplex.X n) (g' : R.complex.X (n + 1) ⟶ I.cocomplex.X (n + 1))
    (w : R.complex.d n (n + 1) ≫ g' = g ≫ I.cocomplex.d n (n + 1)) :
    Σ' g'' : R.complex.X (n + 2) ⟶ I.cocomplex.X (n + 2),
      R.complex.d (n + 1) (n + 2) ≫ g'' = g' ≫ I.cocomplex.d (n + 1) (n + 2) :=
  ⟨(R.positiveExact n).descToInjective
    (g' ≫ I.cocomplex.d (n + 1) (n + 2)) (by
      change R.complex.d n (n + 1) ≫ g' ≫ I.cocomplex.d (n + 1) (n + 2) = 0
      rw [reassoc_of% w, HomologicalComplex.d_comp_d, Limits.comp_zero]),
      (R.positiveExact n).comp_descToInjective _ _⟩

/-- The comparison chain map `K^• ⟶ I^•` extending `f : F ⟶ Y`. -/
def injectiveDesc : R.complex ⟶ I.cocomplex :=
  CochainComplex.mkHom _ _ (R.injectiveDescFZero I f) (R.injectiveDescFOne I f)
    (R.injectiveDescFOne_zero_comm I f).symm
    fun n ⟨g, g', w⟩ =>
      ⟨(R.injectiveDescFSucc I n g g' w.symm).1, (R.injectiveDescFSucc I n g g' w.symm).2.symm⟩

/-- The comparison chain map extends `f` through the augmentations. -/
@[reassoc (attr := simp)]
theorem ι_injectiveDesc_f_zero : R.ι ≫ (R.injectiveDesc I f).f 0 = f ≫ I.ι.f 0 := by
  rw [injectiveDesc, CochainComplex.mkHom_f_0, ι_injectiveDescFZero]

end Desc

section Homotopy

variable {R I} (φ : R.complex ⟶ I.cocomplex) (comm : R.ι ≫ φ.f 0 = 0)

/-- Degree zero of a null-homotopy of a chain map killing the augmentation. -/
def injectiveDescHomotopyZeroZero : R.complex.X 1 ⟶ I.cocomplex.X 0 :=
  R.initialExact.descToInjective (φ.f 0) comm

@[reassoc (attr := simp)]
theorem comp_injectiveDescHomotopyZeroZero :
    R.complex.d 0 1 ≫ injectiveDescHomotopyZeroZero φ comm = φ.f 0 :=
  R.initialExact.comp_descToInjective _ _

/-- Degree one of a null-homotopy of a chain map killing the augmentation. -/
def injectiveDescHomotopyZeroOne : R.complex.X 2 ⟶ I.cocomplex.X 1 :=
  (R.positiveExact 0).descToInjective
    (φ.f 1 - injectiveDescHomotopyZeroZero φ comm ≫ I.cocomplex.d 0 1) (by
      change R.complex.d 0 1 ≫ (φ.f 1 - injectiveDescHomotopyZeroZero φ comm ≫
        I.cocomplex.d 0 1) = 0
      rw [Preadditive.comp_sub, comp_injectiveDescHomotopyZeroZero_assoc,
        HomologicalComplex.Hom.comm, sub_self])

@[reassoc (attr := simp)]
theorem comp_injectiveDescHomotopyZeroOne :
    R.complex.d 1 2 ≫ injectiveDescHomotopyZeroOne φ comm =
      φ.f 1 - injectiveDescHomotopyZeroZero φ comm ≫ I.cocomplex.d 0 1 :=
  (R.positiveExact 0).comp_descToInjective _ _

/-- The inductive step of a null-homotopy of a chain map killing the augmentation. -/
def injectiveDescHomotopyZeroSucc (n : ℕ) (g : R.complex.X (n + 1) ⟶ I.cocomplex.X n)
    (g' : R.complex.X (n + 2) ⟶ I.cocomplex.X (n + 1))
    (w : φ.f (n + 1) = R.complex.d (n + 1) (n + 2) ≫ g' + g ≫ I.cocomplex.d n (n + 1)) :
    R.complex.X (n + 3) ⟶ I.cocomplex.X (n + 2) :=
  (R.positiveExact (n + 1)).descToInjective (φ.f (n + 2) - g' ≫ I.cocomplex.d _ _) (by
      change R.complex.d (n + 1) (n + 2) ≫ (φ.f (n + 2) - g' ≫ I.cocomplex.d _ _) = 0
      rw [Preadditive.comp_sub, ← HomologicalComplex.Hom.comm, w, Preadditive.add_comp,
        Category.assoc, Category.assoc, HomologicalComplex.d_comp_d, Limits.comp_zero,
        add_zero, sub_self])

@[reassoc (attr := simp)]
theorem comp_injectiveDescHomotopyZeroSucc (n : ℕ) (g : R.complex.X (n + 1) ⟶ I.cocomplex.X n)
    (g' : R.complex.X (n + 2) ⟶ I.cocomplex.X (n + 1))
    (w : φ.f (n + 1) = R.complex.d (n + 1) (n + 2) ≫ g' + g ≫ I.cocomplex.d n (n + 1)) :
    R.complex.d (n + 2) (n + 3) ≫ injectiveDescHomotopyZeroSucc φ n g g' w =
      φ.f (n + 2) - g' ≫ I.cocomplex.d _ _ :=
  (R.positiveExact (n + 1)).comp_descToInjective _ _

/-- A chain map from an exact augmented complex to an injective resolution which kills the
augmentation is null-homotopic. -/
def injectiveDescHomotopyZero : _root_.Homotopy φ 0 :=
  Homotopy.mkCoinductive _ (injectiveDescHomotopyZeroZero φ comm) (by simp)
    (injectiveDescHomotopyZeroOne φ comm) (by simp) (fun n ⟨g, g', w⟩ =>
    ⟨injectiveDescHomotopyZeroSucc φ n g g' (by simp only [w, add_comm]), by simp⟩)

end Homotopy

/-- Two chain maps from an exact augmented complex to an injective resolution which agree on
the augmentation are chain homotopic. -/
def injectiveDescHomotopy {R : ExactAugmentedCochainComplex (C := C)} {I : InjectiveResolution Y}
    (g h : R.complex ⟶ I.cocomplex) (hgh : R.ι ≫ g.f 0 = R.ι ≫ h.f 0) :
    _root_.Homotopy g h :=
  Homotopy.equivSubZero.invFun (injectiveDescHomotopyZero (g - h) (by
    rw [HomologicalComplex.sub_f_apply, Preadditive.comp_sub, hgh, sub_self]))

end CategoryTheory.Abelian.Ext.ExactAugmentedCochainComplex

namespace TopCat.SingularCochainSheaf

open CategoryTheory.Abelian.Ext

/-- The augmentation-extending comparison `σ : 𝒮^•_X ⟶ I^•` from the singular-cochain
resolution of the constant sheaf to an injective resolution of it. -/
def toInjectiveResolution (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) :
    TopCat.SingularCochainSheaf.complexSheaf X A ⟶ I.cocomplex :=
  (exactAugmentedComplex X A hLC).injectiveDesc I (𝟙 _)

/-- The comparison extends the identity of the constant sheaf. -/
theorem toInjectiveResolution_augmentation (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) :
    TopCat.SingularCochainSheaf.sheafAugmentation X A ≫
      (toInjectiveResolution X A hLC I).f 0 = I.ι.f 0 :=
  ((exactAugmentedComplex X A hLC).ι_injectiveDesc_f_zero I (𝟙 _)).trans (Category.id_comp _)

/-- Any chain map `𝒮^•_X ⟶ I^•` extending the identity of the constant sheaf is chain homotopic
to the comparison. -/
def toInjectiveResolution_homotopy (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A))
    (σ : TopCat.SingularCochainSheaf.complexSheaf X A ⟶ I.cocomplex)
    (hσ : TopCat.SingularCochainSheaf.sheafAugmentation X A ≫ σ.f 0 = I.ι.f 0) :
    _root_.Homotopy σ (toInjectiveResolution X A hLC I) :=
  ExactAugmentedCochainComplex.injectiveDescHomotopy (R := exactAugmentedComplex X A hLC)
    σ (toInjectiveResolution X A hLC I)
    (hσ.trans (toInjectiveResolution_augmentation X A hLC I).symm)

end TopCat.SingularCochainSheaf
