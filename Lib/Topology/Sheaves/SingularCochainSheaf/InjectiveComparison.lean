/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.DerivedCategory.Ext.InjectiveResolutionDimensionShift
public import Lib.Topology.Sheaves.SingularCochainSheaf.ResolutionPositive
public import Lib.Topology.Sheaves.SingularCochainSheaf.AllOpenComparison
public import Lib.Topology.Sheaves.ConstantCohomologyNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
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

On a Hausdorff space all of whose open subspaces are paracompact, both `𝒮^•_X` and `I^•` are
acyclic for sections over any open `U` (flasque sheaves restrict to flasque sheaves, injective
sheaves are injective), so both section complexes compute the cohomology of `U` with
coefficients in the constant sheaf and `Γ(U, σ)` is a quasi-isomorphism.  In degree zero this
is left exactness of sections; in positive degrees it is the naturality of the identification of
`Ext(ℤ_U, -)` with the cohomology of `Hom(ℤ_U, -)` applied to an acyclic resolution, for the map
of resolutions induced by `σ`, which is the identity on the constant sheaf.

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

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A chain map of nonnegatively graded cochain complexes induces an isomorphism on `H⁰` when it
commutes with two kernels of the first differentials having the same source. -/
theorem isIso_homologyMap_zero_of_isKernel {K L : CochainComplex C ℕ} (φ : K ⟶ L) {F : C}
    (ιK : F ⟶ K.X 0) (ιL : F ⟶ L.X 0) (wK : ιK ≫ K.d 0 1 = 0) (wL : ιL ≫ L.d 0 1 = 0)
    (hK : IsLimit (KernelFork.ofι ιK wK)) (hL : IsLimit (KernelFork.ofι ιL wL))
    (h : ιK ≫ φ.f 0 = ιL) : IsIso (HomologicalComplex.homologyMap φ 0) := by
  have liftIso : ∀ {M : CochainComplex C ℕ} (ι : F ⟶ M.X 0) (w : ι ≫ M.d 0 1 = 0),
      IsLimit (KernelFork.ofι ι w) → IsIso (M.liftCycles ι 1 (by simp) w) := by
    intro M ι w hι
    let e := IsLimit.conePointUniqueUpToIso hι (M.cyclesIsKernel 0 1 (by simp))
    have he : e.hom = M.liftCycles ι 1 (by simp) w := by
      apply (cancel_mono (M.iCycles 0)).mp
      rw [HomologicalComplex.liftCycles_i]
      exact IsLimit.conePointUniqueUpToIso_hom_comp hι _ WalkingParallelPair.zero
    rw [← he]
    infer_instance
  let lK := K.liftCycles ιK 1 (by simp) wK
  let lL := L.liftCycles ιL 1 (by simp) wL
  have hKi : IsIso lK := liftIso ιK wK hK
  have hLi : IsIso lL := liftIso ιL wL hL
  have hc : lK ≫ HomologicalComplex.cyclesMap φ 0 = lL := by
    apply (cancel_mono (L.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc, h,
      HomologicalComplex.liftCycles_i]
  have : IsIso (HomologicalComplex.cyclesMap φ 0) := by
    have : IsIso (lK ≫ HomologicalComplex.cyclesMap φ 0) := by
      rw [hc]
      exact hLi
    exact IsIso.of_isIso_comp_left lK (HomologicalComplex.cyclesMap φ 0)
  have hn := HomologicalComplex.homologyπ_naturality φ 0
  have : IsIso (K.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.homologyπ 0) _

end CochainComplex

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

namespace TopCat.SingularCochainSheaf

open CategoryTheory.Abelian CategoryTheory.Abelian.Ext TopCat.Sheaf.OpenRestriction

/-- The complex of sections over an open `U` of a complex of sheaves. -/
def sectionsComplex (X : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ) (U : Opens X) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  { X := fun n => (K.X n).obj.obj (op U)
    d := fun i j => (K.d i j).hom.app (op U)
    shape := fun i j hij => congrArg (fun f => f.hom.app (op U)) (K.shape i j hij)
    d_comp_d' := fun i j k _ _ => congrArg (fun f => f.hom.app (op U)) (K.d_comp_d i j k) }

/-- The map of section complexes over `U` induced by a map of complexes of sheaves. -/
def sectionsMap (X : TopCat.{0})
    {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ}
    (σ : K ⟶ L) (U : Opens X) : sectionsComplex X K U ⟶ sectionsComplex X L U :=
  { f := fun n => (σ.f n).hom.app (op U)
    comm' := fun i j _ => congrArg (fun f => f.hom.app (op U)) (σ.comm i j) }

/-- The maps of section complexes commute with restriction. -/
theorem sectionsMap_restrict (X : TopCat.{0})
    {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ}
    (σ : K ⟶ L) {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    (sectionsMap X σ V).f n ≫ (L.X n).obj.map i.op =
      (K.X n).obj.map i.op ≫ (sectionsMap X σ U).f n :=
  ((σ.f n).hom.naturality i.op).symm

section Comparison

variable {X : TopCat.{0}}

/-- Sections over `U`, as a functor on sheaves. -/
abbrev sectionsFunctor (U : Opens X) : TopCat.Sheaf AddCommGrpCat.{0} X ⥤ AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op U)

instance sectionsFunctor_preservesLimitsOfShape (U : Opens X) :
    PreservesLimitsOfShape WalkingParallelPair (sectionsFunctor U) := by
  have h₁ : PreservesLimitsOfShape WalkingParallelPair (TopCat.Sheaf.forget AddCommGrpCat.{0} X) :=
    inferInstance
  have h₂ : PreservesLimitsOfShape WalkingParallelPair
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op U)) := inferInstance
  exact @Limits.comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁ h₂

instance sectionsFunctor_preservesZeroMorphisms (U : Opens X) :
    (sectionsFunctor U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Sections over `U` of an exact augmented complex of sheaves: the augmentation is a kernel of
the first differential (left exactness of sections). -/
def sectionsIsKernel (E : ExactAugmentedCochainComplex (C := TopCat.Sheaf AddCommGrpCat.{0} X))
    (U : Opens X) :
    IsLimit (KernelFork.ofι ((sectionsFunctor U).map E.ι)
      (show (sectionsFunctor U).map E.ι ≫ (sectionsComplex X E.complex U).d 0 1 = 0 by
        change (sectionsFunctor U).map E.ι ≫ (sectionsFunctor U).map (E.complex.d 0 1) = 0
        rw [← Functor.map_comp, E.zero, Functor.map_zero])) := by
  have := E.mono_ι
  exact KernelFork.mapIsLimit _ E.initialExact.fIsKernel (sectionsFunctor U)

/-- Degree-zero `Ext` out of the free sheaf on `U`, applied to an exact augmented complex, is its
complex of sections over `U`. -/
def evaluatedSectionsIso
    (E : ExactAugmentedCochainComplex (C := TopCat.Sheaf AddCommGrpCat.{0} X)) (U : Opens X) :
    E.toAcyclicResolution.evaluatedComplex (freeOpen U) ≅ sectionsComplex X E.complex U :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (Ext.addEquiv₀.trans (freeHomAddEquiv U (E.complex.X n))).toAddCommGrpIso)
    (by
      rintro i j rfl
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      have h₂ : ∀ {F : TopCat.Sheaf AddCommGrpCat.{0} X} (ψ : freeOpen U ⟶ F),
          Ext.addEquiv₀ (Ext.mk₀ ψ : Ext _ _ 0) = ψ :=
        fun ψ => Ext.addEquiv₀.apply_symm_apply ψ
      rw [AcyclicResolution.evaluatedComplex_d]
      change (E.complex.d i (i + 1)).hom.app (op U)
          (freeHomEquiv U _ (Ext.addEquiv₀ (Ext.mk₀ φ))) =
        freeHomEquiv U _ (Ext.addEquiv₀ ((Ext.mk₀ φ).comp
          (Ext.mk₀ (E.toAcyclicResolution.d i)) (add_zero 0)))
      rw [Ext.mk₀_comp_mk₀, ExactAugmentedCochainComplex.toAcyclicResolution_d]
      let φ' : freeOpen U ⟶ E.complex.X i := φ
      change (E.complex.d i (i + 1)).hom.app (op U)
          (freeHomEquiv U (E.complex.X i) (Ext.addEquiv₀ (Ext.mk₀ φ'))) =
        freeHomEquiv U (E.complex.X (i + 1))
          (Ext.addEquiv₀ (Ext.mk₀ (φ' ≫ E.complex.d i (i + 1))))
      rw [h₂, h₂]
      rfl)

/-- The identification of degree-zero `Ext` with sections is natural for maps of resolutions
given degreewise by a chain map. -/
theorem evaluatedSectionsIso_naturality
    {E E' : ExactAugmentedCochainComplex (C := TopCat.Sheaf AddCommGrpCat.{0} X)}
    (f : AcyclicResolution.Hom E.toAcyclicResolution E'.toAcyclicResolution)
    (σ : E.complex ⟶ E'.complex) (hσ : ∀ n, f.x n = σ.f n) (U : Opens X) :
    f.evaluatedComplexMap (freeOpen U) ≫ (evaluatedSectionsIso E' U).hom =
      (evaluatedSectionsIso E U).hom ≫ sectionsMap X σ U := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h₂ : ∀ {F : TopCat.Sheaf AddCommGrpCat.{0} X} (ψ : freeOpen U ⟶ F),
      Ext.addEquiv₀ (Ext.mk₀ ψ : Ext _ _ 0) = ψ :=
    fun ψ => Ext.addEquiv₀.apply_symm_apply ψ
  change freeHomEquiv U _ (Ext.addEquiv₀ ((Ext.mk₀ φ).comp (Ext.mk₀ (f.x n)) (add_zero 0))) =
    (σ.f n).hom.app (op U) (freeHomEquiv U _ (Ext.addEquiv₀ (Ext.mk₀ φ)))
  rw [Ext.mk₀_comp_mk₀, hσ]
  let φ' : freeOpen U ⟶ E.complex.X n := φ
  change freeHomEquiv U (E'.complex.X n) (Ext.addEquiv₀ (Ext.mk₀ (φ' ≫ σ.f n))) =
    (σ.f n).hom.app (op U) (freeHomEquiv U (E.complex.X n) (Ext.addEquiv₀ (Ext.mk₀ φ')))
  rw [h₂, h₂]
  rfl

/-- Degree-zero `Ext` out of the free sheaf on `U`, read through `Ext⁰ = Hom` and then as
sections, is the sections identification of the injective resolution. -/
theorem _root_.CategoryTheory.InjectiveResolution.extZeroHomComplexIso_hom_comp_homSectionsComplexIso
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} (I : InjectiveResolution F) (U : Opens X) :
    (InjectiveResolution.extZeroHomComplexIso I (freeOpen U)).hom ≫
        (CategoryTheory.Sheaf.Leray.homSectionsComplexIso I.cocomplex U).hom =
      (evaluatedSectionsIso (ExactAugmentedCochainComplex.ofInjectiveResolution I) U).hom := by
  ext i x
  rfl

/-- A sheaf whose restriction to the open subspace `U` has no positive cohomology is acyclic
for `Ext` out of the free sheaf on `U`. -/
theorem ext_freeOpen_subsingleton (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{0} X) (q : ℕ)
    (h : Subsingleton (restrictedCohomologyGroup U F q)) :
    Subsingleton (Ext (freeOpen U) F q) :=
  (cohomologyEquiv U F q).toEquiv.subsingleton

/-- The restriction of a flasque sheaf to an open subspace is flasque. -/
theorem isFlasque_restriction (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    [F.IsFlasque] : ((restriction U).obj F).IsFlasque := by
  constructor
  intro V W i
  change Epi (F.obj.map ((openImage U).op.map i))
  infer_instance

/-- The singular-cochain resolution is acyclic for `Ext` out of the free sheaf on any open, when
every open subspace of the Hausdorff space `X` is paracompact. -/
theorem resolution_isAcyclicFor_freeOpen [T2Space X] [∀ U : Opens X, ParacompactSpace U]
    (A : AddCommGrpCat.{0}) (hLC : LocallyContractibleSpace X) (U : Opens X) :
    (resolution X A hLC).IsAcyclicFor (freeOpen U) := by
  intro i q hq
  have := isFlasque_of_hereditarily_paracompact X A i
  have := isFlasque_restriction U (sheaf X A i)
  exact ext_freeOpen_subsingleton U (sheaf X A i) q
    (TopCat.SheafCohomology.subsingleton_h_of_isFlasque ((restriction U).obj (sheaf X A i)) q hq)

/-- An injective resolution is acyclic for `Ext` out of any sheaf. -/
theorem injectiveResolution_isAcyclicFor {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (I : InjectiveResolution F) (P : TopCat.Sheaf AddCommGrpCat.{0} X) :
    (ExactAugmentedCochainComplex.ofInjectiveResolution I).toAcyclicResolution.IsAcyclicFor P := by
  intro i q hq
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  refine ⟨fun a b => ?_⟩
  have : Injective
      ((ExactAugmentedCochainComplex.ofInjectiveResolution I).toAcyclicResolution.X i) :=
    I.injective i
  rw [Ext.eq_zero_of_injective a, Ext.eq_zero_of_injective b]

/-- The map of indexed resolutions from the singular-cochain resolution to an injective
resolution induced by the comparison `σ`; it is the identity on the constant sheaf. -/
def toInjectiveResolutionHom (A : AddCommGrpCat.{0}) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) :
    AcyclicResolution.Hom (resolution X A hLC)
      (ExactAugmentedCochainComplex.ofInjectiveResolution I).toAcyclicResolution :=
  ConstantCohomologyNaturality.homToExactAugmented (resolution X A hLC)
    (ExactAugmentedCochainComplex.ofInjectiveResolution I)
    (fun n => (toInjectiveResolution X A hLC I).f n) (𝟙 _)
    (fun n => by
      rw [resolution_d]
      exact (toInjectiveResolution X A hLC I).comm n (n + 1))
    ((Category.id_comp _).trans (toInjectiveResolution_augmentation X A hLC I).symm)

end Comparison

/-- On a locally contractible Hausdorff space all of whose open subspaces are paracompact, the
comparison `σ : 𝒮^•_X ⟶ I^•` induces a quasi-isomorphism `Γ(U, 𝒮^•_X) ⟶ Γ(U, I^•)` on every
open `U`. -/
theorem sectionsComparison_isIso (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A))
    [T2Space X] [∀ U : Opens X, ParacompactSpace U] (U : Opens X) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (sectionsMap X (toInjectiveResolution X A hLC I) U) n) := by
  cases n with
  | zero =>
      exact CochainComplex.isIso_homologyMap_zero_of_isKernel _ _ _ _ _
        (sectionsIsKernel (exactAugmentedComplex X A hLC) U)
        (sectionsIsKernel (ExactAugmentedCochainComplex.ofInjectiveResolution I) U)
        (congrArg (fun k => k.hom.app (op U)) (toInjectiveResolution_augmentation X A hLC I))
  | succ n =>
      let f := toInjectiveResolutionHom A hLC I
      have hS := resolution_isAcyclicFor_freeOpen A hLC U
      have hI := injectiveResolution_isAcyclicFor I (freeOpen U)
      have nat := f.extIsoHomology_naturality (freeOpen U) hS hI n
      have hz : IsIso (f.z 0) := by
        change IsIso (𝟙 (TopCat.ConstantSheaf.sheaf X A))
        infer_instance
      have hH : IsIso (HomologicalComplex.homologyMap (f.evaluatedComplexMap (freeOpen U))
          (n + 1)) := by
        have h₀ : IsIso ((extFunctorObj (freeOpen U) (n + 1)).map (f.z 0) ≫
            ((ExactAugmentedCochainComplex.ofInjectiveResolution I).toAcyclicResolution.extIsoHomology
              (freeOpen U) hI n).hom) := by
          have : IsIso ((extFunctorObj (freeOpen U) (n + 1)).map (f.z 0)) :=
            Functor.map_isIso _ _
          exact IsIso.comp_isIso' this (Iso.isIso_hom _)
        rw [nat] at h₀
        exact @IsIso.of_isIso_comp_left _ _ _ _ _
          ((resolution X A hLC).extIsoHomology (freeOpen U) hS n).hom _ (Iso.isIso_hom _) h₀
      have sq := congrArg (fun k => HomologicalComplex.homologyMap k (n + 1))
        (evaluatedSectionsIso_naturality (E := exactAugmentedComplex X A hLC)
          (E' := ExactAugmentedCochainComplex.ofInjectiveResolution I) f
          (toInjectiveResolution X A hLC I) (fun _ => rfl) U)
      simp only [HomologicalComplex.homologyMap_comp] at sq
      have hc : IsIso (HomologicalComplex.homologyMap
          (evaluatedSectionsIso (exactAugmentedComplex X A hLC) U).hom (n + 1) ≫
          HomologicalComplex.homologyMap
            (sectionsMap X (toInjectiveResolution X A hLC I) U) (n + 1)) := by
        have : IsIso (HomologicalComplex.homologyMap (f.evaluatedComplexMap (freeOpen U)) (n + 1) ≫
            HomologicalComplex.homologyMap
              (evaluatedSectionsIso (ExactAugmentedCochainComplex.ofInjectiveResolution I) U).hom
                (n + 1)) := inferInstance
        exact sq ▸ this
      exact @IsIso.of_isIso_comp_left _ _ _ _ _
        (HomologicalComplex.homologyMap
          (evaluatedSectionsIso (exactAugmentedComplex X A hLC) U).hom (n + 1)) _
        inferInstance hc

end TopCat.SingularCochainSheaf
