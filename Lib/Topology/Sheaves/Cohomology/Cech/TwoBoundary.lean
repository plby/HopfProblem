/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.DerivedCategory.Ext.CochainTransgressionHomology
public import Lib.CategoryTheory.Abelian.Injective.ExtConnecting
public import Lib.Topology.Sheaves.Cohomology.Cech.Ext
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNormalization
public import Lib.Topology.Sheaves.Cohomology.Cech.TotalBoundary
public import Lib.Topology.Sheaves.ConstantPushforward.GlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The Čech two-boundary and the Ext transgression

For a two-step resolution `0 → F → X₁ → X₂ → H → 0` of abelian sheaves on a paracompact Hausdorff
space, the composite of the two Čech connecting maps `Ȟ⁰(H) → Ȟ¹(ker) → Ȟ²(F)` is carried by the
Čech-to-Ext comparison to the composite of the two Ext connecting maps applied to the degree-zero
comparison.

The comparison morphism commutes with connecting maps by its delta-functor structure; the
remaining point is that the boundary of the Ext long exact sequence obtained from the
right-derived functors of `Hom(P, -)` is the Yoneda product with the extension class of the short
exact sequence, without sign (`CategoryTheory.Abelian.extConnecting_apply`, in
`Lib.CategoryTheory.Abelian.Injective.ExtConnecting`).

## Main results

* `TopologicalSpace.OpenCover.SetOpenCover.twoBoundary_compare`: the Čech two-boundary maps to the
  Ext transgression.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §1.3, §2.4 and §3.4
  (connecting maps and Yoneda extension classes).
* [A. Grothendieck, *Sur quelques points d'algèbre homologique*][grothendieck57], §2
  (universal delta-functors).
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopologicalSpace.OpenCover.SetOpenCover

/-- For a two-step resolution `0 → F → X₁ → X₂ → H → 0` of abelian sheaves on a paracompact
Hausdorff space, the Čech-to-Ext comparison in degree two of the composite of the two Čech
connecting maps of the resolution is the two-step Ext transgression of the degree-zero
comparison. -/
theorem twoBoundary_compare {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X))
    (x : TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{u}) R.complex.X₃.presheaf 0) :
    (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 2).app R.F) (TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.first_shortExact 1 (TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.second_shortExact 0 x)) =
      CategoryTheory.Abelian.ExtTransgression.TwoStepResolution.connectingTwo.{u,u,u+1} R
        (TopCat.ConstantSheaf.integralSheaf X)
        (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 0).app R.complex.X₃ x) := by
  have e1 := ConcreteCategory.congr_hom ((cechCohomologyToExt X).comm R.first_shortExact 1)
    (connectingHom R.second_shortExact 0 x)
  have e0 := ConcreteCategory.congr_hom ((cechCohomologyToExt X).comm R.second_shortExact 0) x
  refine e1.trans
    ((congrArg (CategoryTheory.Abelian.extConnecting _ R.first_shortExact 1) e0).trans ?_)
  refine (CategoryTheory.Abelian.extConnecting_apply _ R.first_shortExact 1 _).trans ?_
  refine (congrArg (fun y => CategoryTheory.Abelian.Ext.comp y R.first_shortExact.extClass rfl)
    (CategoryTheory.Abelian.extConnecting_apply _ R.second_shortExact 0 _)).trans ?_
  rfl

end TopologicalSpace.OpenCover.SetOpenCover

/-! ## The two-lift obstruction map -/

namespace TopologicalSpace.OpenCover.SetOpenCover

/-- For a two-step resolution `0 → F → X₁ → X₂ → H → 0` of abelian sheaves on a paracompact
Hausdorff space, the two-lift obstruction map `Ȟ⁰(H) → Ȟ²(F)`: the composite of the Čech
connecting maps of `0 → B → X₂ → H → 0` and of `0 → F → X₁ → B → 0`, where `B` is the kernel of
`X₂ → H`. -/
def refinedLift {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X)) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology R.complex.X₃.presheaf 0 ⟶
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomology R.F.presheaf 2 :=
  TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.second_shortExact 0 ≫
    TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.first_shortExact 1

/-- The two-lift obstruction map is the composite of the two Čech connecting maps. -/
theorem refinedLift_eq_two_boundaries {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X)) :
    refinedLift R = TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.second_shortExact 0 ≫
      TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.first_shortExact 1 :=
  rfl

/-- The Čech-to-Ext comparison in degree two of the two-lift obstruction map is the two-step Ext
transgression of the degree-zero comparison. -/
theorem refinedLift_compare {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X))
    (x : TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{u}) R.complex.X₃.presheaf 0) :
    (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 2).app R.F) (refinedLift R x) =
      CategoryTheory.Abelian.ExtTransgression.TwoStepResolution.connectingTwo.{u,u,u+1} R
        (TopCat.ConstantSheaf.integralSheaf X)
        (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 0).app R.complex.X₃ x) :=
  twoBoundary_compare R x

/-- For a complex `K` of abelian sheaves, the two-lift obstruction map
`Ȟ⁰(H^{q+1}K) → Ȟ²(H^qK)` of the canonical four-term sequence
`0 → H^qK → K^q/B^qK → Z^{q+1}K → H^{q+1}K → 0`. -/
def homologyRefinedLift {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (q : ℤ) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (K.homology (q + 1)).presheaf 0 ⟶
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (K.homology q).presheaf 2 :=
  refinedLift (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolutionInt K q)

end TopologicalSpace.OpenCover.SetOpenCover

namespace TopologicalSpace.OpenCover.FullCech

section ClassToRefined

variable {X : TopCat.{0}}

/-- The projection of full cochains to normalized cochains commutes with the differentials. -/
theorem toOrdered_differential_apply (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a) :
    OrderedCech.differential P U.family a ((toOrdered P U).f a z) =
      (toOrdered P U).f (a + 1) (differential U.family P a z) :=
  ConcreteCategory.congr_hom (evaluate_differential P U a) z

/-- The projection of full cochains to normalized cochains commutes with change of
coefficients. -/
theorem toOrdered_coefficientMap_apply {P Q : TopCat.Presheaf AddCommGrpCat.{0} X} (η : P ⟶ Q)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a) :
    OrderedCech.coefficientMapDegree η U.family a ((toOrdered P U).f a z) =
      (toOrdered Q U).f a (coefficientMap U.family η a z) := by
  apply (Limits.Concrete.productEquiv
    (fun σ : OrderedSimplex U.Index a => Q.obj (op (σ.intersection U.family)))).injective
  funext σ
  simp only [Limits.Concrete.productEquiv_apply_apply]
  change OrderedCech.π Q U.family a σ _ = OrderedCech.π Q U.family a σ _
  rw [toOrdered_component]
  refine (ConcreteCategory.congr_hom (OrderedCech.coefficientMapDegree_π η U.family a σ)
    ((toOrdered P U).f a z)).trans ?_
  change η.app _ (OrderedCech.π P U.family a σ ((toOrdered P U).f a z)) = _
  rw [toOrdered_component]
  rfl

/-- The projection of a full cocycle is a normalized cocycle. -/
theorem toOrdered_isCocycle (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a)
    (hz : differential U.family P a z = 0) :
    (toOrdered P U).f a z ∈ AddMonoidHom.ker (OrderedCech.differential P U.family a).hom := by
  rw [AddMonoidHom.mem_ker]
  refine (toOrdered_differential_apply P U a z).trans ?_
  rw [hz]
  exact map_zero _

/-- The class in the refinement limit of a full cocycle is the class of its projection to the
normalized complex. -/
theorem classToRefined_eq (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a)
    (hz : differential U.family P a z = 0) :
    classToRefined P U a z hz =
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
        (TopologicalSpace.OpenCover.SetOpenCover.cocycleClass P U a
          ⟨(toOrdered P U).f a z, toOrdered_isCocycle P U a z hz⟩) := by
  unfold classToRefined
  congr 1
  change CohomologyLongExact.cohomologyHom (toOrdered P U) a _ = _
  rw [CochainCocycle.cohomologyHom_cocycleClass]
  rfl

/-- The class in the refinement limit of a full cocycle depends only on the cochain. -/
theorem classToRefined_congr (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) {z z' : cochains U.family P a}
    (h : z = z') (hz : differential U.family P a z = 0) (hz' : differential U.family P a z' = 0) :
    classToRefined P U a z hz = classToRefined P U a z' hz' := by
  subst h
  rfl

/-- Pulling a full cocycle back along a refinement does not change its class in the refinement
limit. -/
theorem classToRefined_refine (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (ρ : TopologicalSpace.OpenCover.Refinement V.family U.family) (a : ℕ)
    (z : cochains U.family P a) (hz : differential U.family P a z = 0)
    (hz' : differential V.family P a (refine ρ P a z) = 0) :
    classToRefined P V a (refine ρ P a z) hz' = classToRefined P U a z hz := by
  unfold classToRefined
  have e1 : CochainCocycle.cocycleClass (complex P V) a
      (CochainCocycle.mkCocycle (complex P V) a (refine ρ P a z) (by rw [complex_d]; exact hz')) =
      HomologicalComplex.homologyMap (coefficientRefinementMap P ρ) a
        (CochainCocycle.cocycleClass (complex P U) a
          (CochainCocycle.mkCocycle (complex P U) a z (by rw [complex_d]; exact hz))) := by
    change _ = CohomologyLongExact.cohomologyHom (coefficientRefinementMap P ρ) a _
    rw [CochainCocycle.cohomologyHom_cocycleClass]
    rfl
  have key : ∀ y : (complex P U).homology a,
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a V
          (HomologicalComplex.homologyMap (toOrdered P V) a
            (HomologicalComplex.homologyMap (coefficientRefinementMap P ρ) a y)) =
        TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
          (HomologicalComplex.homologyMap (toOrdered P U) a y) := by
    intro y
    have e2 := ConcreteCategory.congr_hom (toOrdered_refinement_homology P ρ a) y
    have e3 := ConcreteCategory.congr_hom
      (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_comp_toCechCohomology
        P a (show U ≤ V from ⟨ρ⟩)) (HomologicalComplex.homologyMap (toOrdered P U) a y)
    rw [TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_eq P _ ρ a] at e3
    exact (congrArg (TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a V) e2).trans e3
  rw [e1]
  exact key _

end ClassToRefined

end TopologicalSpace.OpenCover.FullCech

namespace TopologicalSpace.OpenCover.SetOpenCover

/-- A refined two-lift representative for a two-step resolution `0 → F → X₁ → X₂ → H → 0`: a
set-valued cover `U` with a full Čech `0`-cochain `z` in `X₂`, a `1`-cochain `h` in `X₁` and a
`2`-cochain `w` in `F` such that `f h = δ z`, `ι w = δ h`, the image of `z` in `H` is a cocycle and
`w` is a cocycle. -/
def TwoLiftRepresentative {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) : Type :=
  Σ U : TopologicalSpace.OpenCover.SetOpenCover X,
    { zhw : TopologicalSpace.OpenCover.FullCech.cochains U.family R.complex.X₂.presheaf 0 ×
        TopologicalSpace.OpenCover.FullCech.cochains U.family R.complex.X₁.presheaf 1 ×
        TopologicalSpace.OpenCover.FullCech.cochains U.family R.F.presheaf 2 //
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.f.hom 1 zhw.2.1 =
        TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₂.presheaf 0 zhw.1 ∧
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.ι.hom 2 zhw.2.2 =
        TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₁.presheaf 1 zhw.2.1 ∧
      TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₃.presheaf 0
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.g.hom 0 zhw.1) = 0 ∧
      TopologicalSpace.OpenCover.FullCech.differential U.family R.F.presheaf 2 zhw.2.2 = 0 }

/-- The class in `Ȟ⁰(H)` of the image of the first lift of a two-lift representative. -/
def twoLiftSource {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) (r : TwoLiftRepresentative R) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) R.complex.X₃.presheaf 0 :=
  TopologicalSpace.OpenCover.FullCech.classToRefined R.complex.X₃.presheaf r.1 0
    (TopologicalSpace.OpenCover.FullCech.coefficientMap r.1.family R.complex.g.hom 0 r.2.val.1)
    r.2.property.2.2.1

/-- The class in `Ȟ²(F)` of the final cocycle of a two-lift representative. -/
def twoLiftObstruction {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) (r : TwoLiftRepresentative R) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) R.F.presheaf 2 :=
  TopologicalSpace.OpenCover.FullCech.classToRefined R.F.presheaf r.1 2 r.2.val.2.2
    r.2.property.2.2.2

section TwoLift

open TopologicalSpace.OpenCover.FullCech

variable {X : TopCat.{0}}
  (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
    (C := TopCat.Sheaf AddCommGrpCat.{0} X))

/-- The first middle arrow factors through the boundary object, on underlying presheaves. -/
private theorem toBoundary_hom_comp_kernelι_hom :
    R.toBoundary.hom ≫ (kernel.ι R.complex.g).hom = R.complex.f.hom :=
  congrArg (fun φ => φ.hom) R.toBoundary_ι

/-- Change of coefficients along `X₁ → B → X₂` is change of coefficients along `X₁ → X₂`. -/
private theorem coefficientMap_kernelι_toBoundary {U : TopologicalSpace.OpenCover.SetOpenCover X}
    {a : ℕ} (h : cochains U.family R.complex.X₁.presheaf a) :
    coefficientMap U.family (kernel.ι R.complex.g).hom a
        (coefficientMap U.family R.toBoundary.hom a h) =
      coefficientMap U.family R.complex.f.hom a h := by
  rw [← coefficientMap_comp, toBoundary_hom_comp_kernelι_hom]

/-- Pullback along the identity refinement is the identity on normalized cochains. -/
private theorem refinementMapDegree_refl_apply (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (q : ℕ)
    (x : OrderedCech.object (A := AddCommGrpCat.{0}) P U.family q) :
    OrderedCech.refinementMapDegree P (Refinement.refl U.family) q x = x := by
  have h := congrArg (fun k => k.f q) (OrderedCech.refinementMap_refl P U.family)
  exact ConcreteCategory.congr_hom h x

/-- Every full Čech `0`-cocycle with values in `H` is, after refinement, the source of a refined
two-lift representative. -/
private theorem exists_twoLiftRepresentative [ParacompactSpace X] [T2Space X]
    (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (c : cochains U.family R.complex.X₃.presheaf 0)
    (hc : differential U.family R.complex.X₃.presheaf 0 c = 0) :
    ∃ r : TwoLiftRepresentative R,
      twoLiftSource R r = classToRefined R.complex.X₃.presheaf U 0 c hc := by
  obtain ⟨V, ρ, z, hz⟩ := exists_refinement_coefficientMap_eq R.complex.g U 0 c
  change coefficientMap V.family R.complex.g.hom 0 z = refine ρ R.complex.X₃.presheaf 0 c at hz
  have hc₁ : differential V.family R.complex.X₃.presheaf 0
      (refine ρ R.complex.X₃.presheaf 0 c) = 0 :=
    (DFunLike.congr_fun (refine_differential ρ R.complex.X₃.presheaf 0) c).symm.trans
      ((congrArg (refine ρ R.complex.X₃.presheaf 1) hc).trans (map_zero _))
  have hgdz : coefficientMap V.family R.complex.g.hom 1
      (differential V.family R.complex.X₂.presheaf 0 z) = 0 :=
    (coefficientMap_differential V.family R.complex.g.hom 0 z).trans
      ((congrArg (differential V.family R.complex.X₃.presheaf 0) hz).trans hc₁)
  choose k hk using fun j => exists_sections_eq_of_shortExact R.second_shortExact _
    (differential V.family R.complex.X₂.presheaf 0 z j) (congrFun hgdz j)
  have : Epi R.toBoundary := R.first_shortExact.epi_g
  obtain ⟨V', ρ', h, hh⟩ := exists_refinement_coefficientMap_eq R.toBoundary V 1 k
  change coefficientMap V'.family R.toBoundary.hom 1 h = refine ρ' (kernel R.complex.g).presheaf 1 k
    at hh
  have hk' : coefficientMap V.family (kernel.ι R.complex.g).hom 1 k =
      differential V.family R.complex.X₂.presheaf 0 z := funext hk
  let z' := refine ρ' R.complex.X₂.presheaf 0 z
  have hfh : coefficientMap V'.family R.complex.f.hom 1 h =
      differential V'.family R.complex.X₂.presheaf 0 z' :=
    (coefficientMap_kernelι_toBoundary R h).symm.trans
      ((congrArg (coefficientMap V'.family (kernel.ι R.complex.g).hom 1) hh).trans
        ((DFunLike.congr_fun (refine_coefficientMap ρ' (kernel R.complex.g).presheaf 1
          R.complex.X₂.presheaf (kernel.ι R.complex.g).hom) k).symm.trans
          ((congrArg (refine ρ' R.complex.X₂.presheaf 1) hk').trans
            (DFunLike.congr_fun (refine_differential ρ' R.complex.X₂.presheaf 0) z))))
  have htb₀ : coefficientMap V'.family (kernel.ι R.complex.g).hom 2
      (coefficientMap V'.family R.toBoundary.hom 2
        (differential V'.family R.complex.X₁.presheaf 1 h)) = 0 :=
    (coefficientMap_kernelι_toBoundary R _).trans
      ((coefficientMap_differential V'.family R.complex.f.hom 1 h).trans
        ((congrArg (differential V'.family R.complex.X₂.presheaf 1) hfh).trans
          (differential_differential _ _ 0 z')))
  have htb : coefficientMap V'.family R.toBoundary.hom 2
      (differential V'.family R.complex.X₁.presheaf 1 h) = 0 := by
    funext j
    apply sections_injective_of_shortExact R.second_shortExact
    exact (congrFun htb₀ j).trans (map_zero _).symm
  choose w hw using fun j => exists_sections_eq_of_shortExact R.first_shortExact _
    (differential V'.family R.complex.X₁.presheaf 1 h j) (congrFun htb j)
  have hιw : coefficientMap V'.family R.ι.hom 2 w =
      differential V'.family R.complex.X₁.presheaf 1 h := funext hw
  have hdw₀ : coefficientMap V'.family R.ι.hom 3 (differential V'.family R.F.presheaf 2 w) = 0 :=
    (coefficientMap_differential V'.family R.ι.hom 2 w).trans
      ((congrArg (differential V'.family R.complex.X₁.presheaf 2) hιw).trans
        (differential_differential _ _ 1 h))
  have hdw : differential V'.family R.F.presheaf 2 w = 0 := by
    funext j
    apply sections_injective_of_shortExact R.first_shortExact
    exact (congrFun hdw₀ j).trans (map_zero _).symm
  have hgz' : coefficientMap V'.family R.complex.g.hom 0 z' =
      refine ρ' R.complex.X₃.presheaf 0 (refine ρ R.complex.X₃.presheaf 0 c) :=
    (DFunLike.congr_fun (refine_coefficientMap ρ' R.complex.X₂.presheaf 0
      R.complex.X₃.presheaf R.complex.g.hom) z).symm.trans
      (congrArg (refine ρ' R.complex.X₃.presheaf 0) hz)
  have hc₂ : differential V'.family R.complex.X₃.presheaf 0
      (refine ρ' R.complex.X₃.presheaf 0 (refine ρ R.complex.X₃.presheaf 0 c)) = 0 :=
    (DFunLike.congr_fun (refine_differential ρ' R.complex.X₃.presheaf 0)
      (refine ρ R.complex.X₃.presheaf 0 c)).symm.trans
      ((congrArg (refine ρ' R.complex.X₃.presheaf 1) hc₁).trans (map_zero _))
  have hgz'c : differential V'.family R.complex.X₃.presheaf 0
      (coefficientMap V'.family R.complex.g.hom 0 z') = 0 :=
    (congrArg (differential V'.family R.complex.X₃.presheaf 0) hgz').trans hc₂
  refine ⟨⟨V', ⟨(z', h, w), hfh, hιw, hgz'c, hdw⟩⟩, ?_⟩
  exact (classToRefined_congr R.complex.X₃.presheaf V' 0 hgz' hgz'c hc₂).trans
    ((classToRefined_refine R.complex.X₃.presheaf ρ' 0 _ hc₁ hc₂).trans
      (classToRefined_refine R.complex.X₃.presheaf ρ 0 c hc hc₁))

/-- On a compact Hausdorff space every class of `Ȟ⁰(H)` is the source of a refined two-lift
representative. -/
theorem twoLiftSource_surjective {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) [CompactSpace X] [T2Space X] :
    Function.Surjective (twoLiftSource R) := by
  intro x
  obtain ⟨U, c, rfl⟩ := cechCohomology_exists_cocycle_rep R.complex.X₃.presheaf 0 x
  let c' : cochains U.family R.complex.X₃.presheaf 0 :=
    (fromOrdered R.complex.X₃.presheaf U).f 0 c.1
  have hc' : differential U.family R.complex.X₃.presheaf 0 c' = 0 :=
    (ConcreteCategory.congr_hom (fromOrderedDegree_differential R.complex.X₃.presheaf U 0) c.1).trans
      ((congrArg (fun y => fromOrderedDegree R.complex.X₃.presheaf U 1 y)
        (AddMonoidHom.mem_ker.1 c.2)).trans (map_zero _))
  obtain ⟨r, hr⟩ := exists_twoLiftRepresentative R U c' hc'
  refine ⟨r, hr.trans ((classToRefined_eq _ U 0 c' hc').trans ?_)⟩
  congr 2
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f 0) (fromOrdered_toOrdered R.complex.X₃.presheaf U)) c.1

/-- The class of the final cocycle of a refined two-lift representative is the two-lift
obstruction of the class of its first lift: the two lifts are lift--differentiate--descend
presentations of the two Čech connecting maps. -/
theorem twoLiftObstruction_eq_refinedLift {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) [CompactSpace X] [T2Space X]
    (r : TwoLiftRepresentative R) : twoLiftObstruction R r = refinedLift R (twoLiftSource R r) := by
  obtain ⟨U, ⟨⟨z, h, w⟩, hfh, hιw, hgz, hdw⟩⟩ := r
  change classToRefined R.F.presheaf U 2 w hdw =
    (connectingHom R.second_shortExact 0 ≫ connectingHom R.first_shortExact 1)
      (classToRefined R.complex.X₃.presheaf U 0 (coefficientMap U.family R.complex.g.hom 0 z) hgz)
  let kh := coefficientMap U.family R.toBoundary.hom 1 h
  have hkh₀ : coefficientMap U.family (kernel.ι R.complex.g).hom 2
      (differential U.family (kernel R.complex.g).presheaf 1 kh) = 0 :=
    (coefficientMap_differential U.family (kernel.ι R.complex.g).hom 1 kh).trans
      ((congrArg (differential U.family R.complex.X₂.presheaf 1)
        ((coefficientMap_kernelι_toBoundary R h).trans hfh)).trans
        (differential_differential _ _ 0 z))
  have hkh : differential U.family (kernel R.complex.g).presheaf 1 kh = 0 := by
    funext j
    apply sections_injective_of_shortExact R.second_shortExact
    exact (congrFun hkh₀ j).trans (map_zero _).symm
  let P₂ : BoundaryPresentation R.second U 0
      ⟨(toOrdered R.complex.X₃.presheaf U).f 0 (coefficientMap U.family R.complex.g.hom 0 z),
        toOrdered_isCocycle _ U 0 _ hgz⟩ :=
    { cover := U
      refinement := Refinement.refl U.family
      lift := (toOrdered R.complex.X₂.presheaf U).f 0 z
      descended := (toOrdered (kernel R.complex.g).presheaf U).f 1 kh
      lift_eq := (toOrdered_coefficientMap_apply R.complex.g.hom U 0 z).trans
        (refinementMapDegree_refl_apply _ U 0 _).symm
      descended_eq := (toOrdered_coefficientMap_apply (kernel.ι R.complex.g).hom U 1 kh).trans
        ((congrArg (fun y => (toOrdered R.complex.X₂.presheaf U).f 1 y)
          ((coefficientMap_kernelι_toBoundary R h).trans hfh)).trans
          (toOrdered_differential_apply _ U 0 z).symm) }
  let P₁ : BoundaryPresentation R.first U 1
      ⟨(toOrdered (kernel R.complex.g).presheaf U).f 1 kh,
        toOrdered_isCocycle _ U 1 _ hkh⟩ :=
    { cover := U
      refinement := Refinement.refl U.family
      lift := (toOrdered R.complex.X₁.presheaf U).f 1 h
      descended := (toOrdered R.F.presheaf U).f 2 w
      lift_eq := (toOrdered_coefficientMap_apply R.toBoundary.hom U 1 h).trans
        (refinementMapDegree_refl_apply _ U 1 _).symm
      descended_eq := (toOrdered_coefficientMap_apply R.ι.hom U 2 w).trans
        ((congrArg (fun y => (toOrdered R.complex.X₁.presheaf U).f 2 y) hιw).trans
          (toOrdered_differential_apply _ U 1 h).symm) }
  have e₂ := connectingHom_cocycleClass_eq_cechClass R.second_shortExact U 0 _ P₂
  have e₁ := connectingHom_cocycleClass_eq_cechClass R.first_shortExact U 1 _ P₁
  refine (classToRefined_eq _ U 2 w hdw).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun y => (connectingHom R.second_shortExact 0 ≫ connectingHom R.first_shortExact 1) y)
    (classToRefined_eq _ U 0 _ hgz)).symm
  exact ((congrArg (connectingHom R.first_shortExact 1) e₂).trans e₁).symm

end TwoLift

end TopologicalSpace.OpenCover.SetOpenCover
