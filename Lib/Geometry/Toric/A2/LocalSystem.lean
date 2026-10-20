/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.CategoryTheory.Abelian.Injective.Ext
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.CategoryTheory.Sites.Leray.ResolutionCohomologyPresheaf
import Lib.Topology.Sheaves.OpenRestrictionStalk
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Marking
import Lib.Geometry.Toric.A2.Model

/-!
# The higher direct image of the height on the punctured disc

Over a sector `O` of the punctured disc the sector marking identifies `q⁻¹(O)` with `O × F`
(`sectorTrivialization`), so the fibre of the height over every `t ∈ O` is the four-torus
(`sectorFibreHomeo`), metrizable and locally contractible.  The all-degree normalization of the
higher direct image presheaf of an injective resolution (`allDegreeNormalization`) is built from
the natural identification of Ext with the cohomology of the Hom complex
(`resolutionHomologyExtIsoAll`), natural in the represented open set.

This module is the part of the node proved so far; the sheaf/singular comparison in every
degree, the constancy of the restriction of `Rᵇq_*ℤ` to a contractible sector, and the circuit
monodromy of its stalk evaluations are not yet proved.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] HasDerivedCategory.standard

/-! ### The all-degree normalization -/

section Agreement
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{v} C]

omit [EnoughInjectives C] [HasExt C] in
/-- The cycle class of a cocycle in the short complex `sc' n (n+1) (n+2)` of the evaluated
resolution is the cycle class in the canonical short complex `sc (n+1)`. -/
theorem cyclesIsoSc'_inv_abCyclesIso_inv {A : C} (I : InjectiveResolution A) (P : C) (n : ℕ)
    (z : P ⟶ I.cocomplex.X (n + 1)) (hz : z ≫ I.cocomplex.d (n + 1) (n + 1 + 1) = 0)
    (hz' : z ≫ I.cocomplex.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) = 0) :
    ((InjectiveResolution.evaluatedResolution I P).cyclesIsoSc' n (n + 1) (n + 1 + 1)
        (by simp) (by simp)).inv
      ((InjectiveResolution.positiveShortComplex I P n).abCyclesIso.inv ⟨z, hz⟩) =
    ((InjectiveResolution.evaluatedResolution I P).sc (n + 1)).abCyclesIso.inv ⟨z, hz'⟩ := by
  apply (AddCommGrpCat.mono_iff_injective
    ((InjectiveResolution.evaluatedResolution I P).iCycles (n + 1))).mp inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  have h2 := ShortComplex.abCyclesIso_inv_apply_iCycles
    ((InjectiveResolution.evaluatedResolution I P).sc (n + 1)) ⟨z, hz'⟩
  have h1 := ShortComplex.abCyclesIso_inv_apply_iCycles
    (InjectiveResolution.positiveShortComplex I P n) ⟨z, hz⟩
  exact h1.trans h2.symm

/-- In positive degree the all-degree identification of Ext with the cohomology of the Hom
complex is the positive-degree one. -/
theorem extHomologyIso_symm_eq_positive {A : C} (I : InjectiveResolution A) (P : C) (n : ℕ) :
    (I.extHomologyIso P (n + 1)).symm = InjectiveResolution.positiveHomologyExtIso I P n := by
  refine Iso.ext ?_
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨z, rfl⟩ := InjectiveResolution.positiveCycleClass_surjective I P n x
  rw [InjectiveResolution.positiveHomologyExtIso_hom_cycleClass]
  apply (AddCommGrpCat.mono_iff_injective (I.extHomologyIso P (n + 1)).hom).mp inferInstance
  change (I.extHomologyIso P (n + 1)).hom ((I.extHomologyIso P (n + 1)).inv
      (InjectiveResolution.positiveCycleClass I P n z)) =
    (I.extHomologyIso P (n + 1)).hom (I.extMk (InjectiveResolution.positiveX₂AddEquiv I P n z.1)
      (n + 1 + 1) rfl (InjectiveResolution.positiveCycle_isCycle I P n z))
  rw [Iso.inv_hom_id_apply, InjectiveResolution.extHomologyIso_hom_extMk]
  show InjectiveResolution.positiveCycleClass I P n z = _
  unfold InjectiveResolution.positiveCycleClass ShortComplex.shortCycleClass
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.π_homologyIsoSc'_inv,
    ConcreteCategory.comp_apply]
  dsimp only
  exact congrArg ((InjectiveResolution.evaluatedResolution I P).homologyπ (n + 1))
    (cyclesIsoSc'_inv_abCyclesIso_inv I P n z.1 _ _)

end Agreement

def resolutionHomologyExtIsoAll {X : TopCat.{0}} {G : TopCat.Sheaf AddCommGrpCat X}
  (I : InjectiveResolution G) (n : ℕ) :
  CategoryTheory.InjectiveResolution.coyonedaHomologyFunctor I.cocomplex n ≅
    (CategoryTheory.Abelian.extFunctor (C := TopCat.Sheaf AddCommGrpCat X) n).flip.obj G :=
  NatIso.ofComponents (fun A => (I.extHomologyIso A.unop n).symm) (by
    intro A B a
    have h := I.extHomologyIso_hom_naturality_left n a.unop
    show (InjectiveResolution.coyonedaHomologyFunctor I.cocomplex n).map a ≫
      (I.extHomologyIso B.unop n).inv =
      (I.extHomologyIso A.unop n).inv ≫ ((Abelian.extFunctor n).flip.obj G).map a
    refine (Iso.comp_inv_eq (I.extHomologyIso B.unop n)).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Iso.eq_inv_comp (I.extHomologyIso A.unop n)).mpr ?_
    exact h)

def allDegreeNormalization {X Y : TopCat.{0}}
  (f : X ⟶ Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ) :
  ConstantNormalization f Zcoeff I n :=
  CategoryTheory.Sheaf.Leray.homologyPresheafPushforwardIso f I.cocomplex n ≪≫
    Functor.isoWhiskerLeft (Opens.map f).op
      ((CategoryTheory.Sheaf.Leray.representedHomologyPresheafIso I.cocomplex n).symm ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Sheaf.Leray.freeOpenFunctor X).op
          (resolutionHomologyExtIsoAll I n))

/-- The sheaf/singular comparison in every degree: degree zero through the degree-zero
comparison of the sheafified singular cochains, positive degrees through
`constantSheafCohomologyIsoSingular`. -/
def allDegreeComparison (X : TopCat.{0}) [MetrizableSpace X] (hLC : LocallyContractibleSpace X) (n : ℕ) :
  AddCommGrpCat.of (CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf X Zcoeff) n) ≅ Hco X n :=
  match n with
  | 0 => TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingularZero X Zcoeff hLC
  | n + 1 => TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular X Zcoeff hLC n

theorem allDegreeComparison_succ (X : TopCat.{0}) [MetrizableSpace X] (hLC : LocallyContractibleSpace X) (n : ℕ) :
  allDegreeComparison X hLC (n+1) = TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular X Zcoeff hLC n := rfl

/-- In positive degree the all-degree identification is the positive-degree one. -/
theorem resolutionHomologyExtIsoAll_succ {X : TopCat.{0}} {G : TopCat.Sheaf AddCommGrpCat X}
    (I : InjectiveResolution G) (n : ℕ) :
    resolutionHomologyExtIsoAll I (n + 1) = InjectiveResolution.positiveHomologyExtNatIso I n := by
  refine Iso.ext (NatTrans.ext (funext fun A => ?_))
  exact congrArg Iso.hom (extHomologyIso_symm_eq_positive I A.unop n)

theorem allDegreeNormalization_succ {X Y : TopCat.{0}}
  (f : X ⟶ Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ) :
  allDegreeNormalization f I (n+1) = CategoryTheory.Sheaf.Leray.pushedResolutionCohomologyPresheafIsoPositive f I n := by
  unfold allDegreeNormalization CategoryTheory.Sheaf.Leray.pushedResolutionCohomologyPresheafIsoPositive
    CategoryTheory.Sheaf.Leray.resolutionCohomologyPresheafIsoPositive
  rw [resolutionHomologyExtIsoAll_succ]

/-- The value of a degree-zero singular cohomology class at a point. -/
def zeroCohomologyValue (X : Type) [TopologicalSpace X] (a : Hco X 0) (x : X) : ℤ :=
  (TopCat.SingularCochainSheaf.zeroCochainEvaluate X Zcoeff
    (((AlgebraicTopology.SingularCochains.complex X Zcoeff).iCycles 0).hom
      ((CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv.hom a)) x).down

/-- The higher direct image sheaves of the height of the cap. -/
abbrev modelDirectImage (n : ℕ) := CategoryTheory.Sheaf.Leray.higherDirectImageSheaf
  (TopCat.ofHom q) (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff) n

/-! ### The fibres over a sector -/

/-- Every point of a torus lies in the source of a chart to `ℝⁿ`. -/
theorem exists_torus_chart (n : ℕ) (x : Torus n) :
    ∃ e : OpenPartialHomeomorph (Torus n) (Fin n → ℝ), x ∈ e.source := by
  have h : ∀ i : Fin n, ∃ e : OpenPartialHomeomorph ℝ (AddCircle (1:ℝ)), x i ∈ e.target := by
    intro i
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (x i)
    obtain ⟨e, hze, he⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) z
    refine ⟨e, ?_⟩
    rw [← hz, he]
    exact e.map_source hze
  choose e he using h
  refine ⟨(OpenPartialHomeomorph.pi e).symm, ?_⟩
  show x ∈ Set.pi Set.univ fun i => (e i).target
  exact fun i _ => he i

/-- The torus is locally contractible. -/
theorem torus_locallyContractible (n : ℕ) : LocallyContractibleSpace (Torus n) :=
  locallyContractibleSpace_of_charts (exists_torus_chart n)

def sectorFibreHomeo [ModelHypotheses] (O : Sector) (t : O.domain) :
  F ≃ₜ Fibre (TopCat.ofHom q) (t:ℂ) where
  toFun x := ⟨sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x, by
    show q (sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x) ∈ ({(t:ℂ)} : Set ℂ)
    rw [mem_singleton_iff, q_sectorMark]
    exact (O.polar t).symm⟩
  invFun p := ((sectorTrivialization O).symm ⟨p.1, by
    show q p.1 ∈ O.domain
    have hp : q p.1 = (t:ℂ) := p.2
    rw [hp]
    exact t.2⟩).2
  left_inv x := by
    have h : (⟨sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x, by
        show q (sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x) ∈ O.domain
        rw [q_sectorMark, ← O.polar t]
        exact t.2⟩ : {p : Cap // q p ∈ O.domain}) = sectorTrivialization O (t, x) := rfl
    show ((sectorTrivialization O).symm _).2 = x
    rw [h, Homeomorph.symm_apply_apply]
  right_inv p := by
    refine Subtype.ext ?_
    have hp : q p.1 = (t:ℂ) := p.2
    set y : {p : Cap // q p ∈ O.domain} := ⟨p.1, by
      show q p.1 ∈ O.domain
      rw [hp]
      exact t.2⟩ with hy
    have h1 : sectorTrivialization O ((sectorTrivialization O).symm y) = y :=
      (sectorTrivialization O).apply_symm_apply y
    have h2 : ((sectorTrivialization O).symm y).1 = t := by
      refine Subtype.ext ?_
      have := sectorTrivialization_base O ((sectorTrivialization O).symm y)
      rw [h1] at this
      exact this.symm.trans hp |>.symm ▸ rfl
    show sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) ((sectorTrivialization O).symm y).2 = p.1
    have h3 : (sectorTrivialization O ((sectorTrivialization O).symm y)).1 = p.1 := by rw [h1]
    rw [← h3]
    conv_rhs => rw [show (sectorTrivialization O).symm y =
      (((sectorTrivialization O).symm y).1, ((sectorTrivialization O).symm y).2) from rfl, h2]
    rfl
  continuous_toFun := by
    have h := continuous_sectorMark_uncurry (X := Unit) (r := fun _ => ‖(t:ℂ)‖)
      (s := fun _ => O.argument t) continuous_const (fun _ => O.radius t t.2) continuous_const
    exact (h.comp (continuous_const.prodMk continuous_id : Continuous fun x : F => ((), x))).subtype_mk _
  continuous_invFun :=
    continuous_snd.comp ((sectorTrivialization O).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem sectorFibreHomeo_val [ModelHypotheses] (O : Sector) (t : O.domain) (x : F) :
  (sectorFibreHomeo O t x).1 = sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x := rfl

instance sectorFibre_metric [ModelHypotheses] (O : Sector) (t : O.domain) :
  MetrizableSpace (Fibre (TopCat.ofHom q) (t:ℂ)) :=
  (sectorFibreHomeo O t).symm.isEmbedding.metrizableSpace

theorem sectorFibre_lc [ModelHypotheses] (O : Sector) (t : O.domain) :
  LocallyContractibleSpace (Fibre (TopCat.ofHom q) (t:ℂ)) :=
  locallyContractibleSpace_of_homeomorph (sectorFibreHomeo O t) (torus_locallyContractible 4)

/-- The stalk of `Rⁿq_*ℤ` at a point of a sector evaluated on the fibre torus. -/
def sectorStalkEvaluation [ModelHypotheses] (O : Sector) (t : O.domain) (n : ℕ) :
  TopCat.Presheaf.stalk (modelDirectImage n).obj (t:ℂ) ⟶ Hco F n :=
  stalkToFibre (TopCat.ofHom q) (t:ℂ) Zcoeff
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
    (allDegreeNormalization (TopCat.ofHom q) _ n) ≫
    (allDegreeComparison (TopCat.of (Fibre (TopCat.ofHom q) (t:ℂ))) (sectorFibre_lc O t) n).hom ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff (sectorFibreHomeo O t).toHomotopyEquiv n).hom

/-- The circuit matrix `M₀^{-k}` for `k` turns. -/
def circuitMatrix (k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := if 0≤k then M0inv^k.natAbs else M0^k.natAbs

end Geometry.Toric.A2
