/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Sheaves.ConstantCohomologyNaturality
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalizationConsequences
import Lib.CategoryTheory.Sites.Leray.SheafificationNeighborhoodGerm
import Lib.Topology.Homotopy.CofinalRetraction
import Lib.Topology.Homotopy.LocallyContractibleConnected

/-!
# Stalk evaluation through singular cohomology on cofinal preimages

For a continuous map `f : X → Y` and a point `p`, the stalk-to-fibre map of `Rⁿf_*A_X`
relative to any resolution normalization, followed by the sheaf/singular comparison of the
fibre, sends the germ of a class on `f⁻¹V` to the singular restriction to the fibre of the
singular class of the intrinsic class on `f⁻¹V` (`comparison_stalkToFibre_germ`).  If every
neighbourhood of `p` contains one whose preimage is metrizable and locally contractible with
restriction to the fibre bijective on singular cohomology (`CofinalSingularData`), the
stalk-to-fibre map is bijective (`stalkToFibre_bijective_of_cofinal`); this holds under cofinal
retractions onto the fibre (`stalkToFibre_isIso_of_cofinalRetractions`).  Every germ is the germ
of an actual section (`derivedNeighborhoodSection`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology

namespace CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open ConstantCohomologyNaturality

variable {X Y : TopCat.{0}} [T2Space X] [T1Space Y] (f : X ⟶ Y) (p : Y) (A : AddCommGrpCat.{0})
  (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) (n : ℕ)
  (ρ : ConstantNormalization f A I n)

/-- The inclusion of the fibre into the preimage of a neighbourhood. -/
abbrev fibreToPreimage (V : Opens Y) (hp : p ∈ V) : C(Fibre f p, (Opens.map f).obj V) :=
  (induced (fibreInclusion f p) ((Opens.map f).obj V)
    (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hp)).hom

theorem comparison_stalkToFibre_germ (V : Opens Y) (hp : p ∈ V)
    [MetrizableSpace ((Opens.map f).obj V)] (hV : LocallyContractibleSpace ((Opens.map f).obj V))
    [LocallyConnectedSpace (TopCat.of ((Opens.map f).obj V))]
    [MetrizableSpace (Fibre f p)] (hF : LocallyContractibleSpace (Fibre f p))
    (x : CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X A) n ((Opens.map f).obj V)) :
    (comparison (TopCat.of (Fibre f p)) A hF n).hom
        ((stalkToFibre f p A I n ρ) (neighborhoodGerm f p A I n ρ V hp x)) =
      HomologicalComplex.homologyMap (SingularCochains.pullback A (fibreToPreimage f p V hp)) n
        ((comparison (TopCat.of ((Opens.map f).obj V)) A hV n).hom
          (intrinsicOpenClass ((Opens.map f).obj V) A n x)) := by
  have h1 := ConcreteCategory.congr_hom (stalkToFibre_neighborhoodGerm f p A I n ρ V hp) x
  rw [ConcreteCategory.comp_apply] at h1
  rw [h1]
  change (comparison (TopCat.of (Fibre f p)) A hF n).hom
    (canonicalConstantEvaluation (fibreInclusion f p) _ _ (fibreInclusion_isClosedMap f p)
      (fibreInclusion_finite_fibres f p) A n x) = _
  rw [canonicalConstantEvaluation_eq_intrinsicConstantPullback]
  unfold intrinsicConstantPullback
  rw [← pullback_finiteClosed]
  rw [← ConcreteCategory.comp_apply, comparison_naturality]
  rfl


omit [T2Space X] [T1Space Y] in
/-- Every element of the stalk of `Rⁿf_*A_X` at `p` is the germ of a class on the preimage of
some neighbourhood of `p`. -/
theorem exists_neighborhoodGerm_eq
    (s : (TopCat.Presheaf.stalk (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.sheaf X A) n).obj p : AddCommGrpCat)) :
    ∃ (U : Opens Y) (hp : p ∈ U)
      (x : CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X A) n ((Opens.map f).obj U)),
      neighborhoodGerm f p A I n ρ U hp x = s := by
  obtain ⟨U, hp, x, hx⟩ := TopCat.Presheaf.exists_germ_eq
    (sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X A) f n)
    ((derivedStalkIso (F := TopCat.ConstantSheaf.sheaf X A) f p I n ρ).hom s)
  refine ⟨U, hp, x, ?_⟩
  change (derivedStalkIso (F := TopCat.ConstantSheaf.sheaf X A) f p I n ρ).inv
    ((sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X A) f n).germ U p hp x) = s
  rw [hx]
  exact (derivedStalkIso (F := TopCat.ConstantSheaf.sheaf X A) f p I n ρ).hom_inv_id_apply s

omit [T2Space X] [T1Space Y] in
/-- The germ of a class on the preimage of `U` is the germ of its restriction to `V ⊆ U`. -/
theorem neighborhoodGerm_restrict {U V : Opens Y} (hVU : V ≤ U) (hp : p ∈ V)
    (x : CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X A) n ((Opens.map f).obj U)) :
    neighborhoodGerm f p A I n ρ V hp
        ((sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X A) f n).map
          (homOfLE hVU).op x) =
      neighborhoodGerm f p A I n ρ U (hVU hp) x := by
  change (derivedStalkIso (F := TopCat.ConstantSheaf.sheaf X A) f p I n ρ).inv _ =
    (derivedStalkIso (F := TopCat.ConstantSheaf.sheaf X A) f p I n ρ).inv _
  exact congrArg _ (ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res
    (sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X A) f n) (homOfLE hVU) p hp) x)

/-- Cofinal comparison data at `p`: every neighbourhood of `p` contains one whose preimage is
metrizable, locally contractible and locally connected, with restriction of singular cohomology
to the fibre bijective. -/
def CofinalSingularData : Prop :=
  ∀ U : Opens Y, p ∈ U → ∃ (V : Opens Y) (_ : V ≤ U) (hpV : p ∈ V)
    (_ : MetrizableSpace ((Opens.map f).obj V)) (_ : LocallyContractibleSpace ((Opens.map f).obj V))
    (_ : LocallyConnectedSpace (TopCat.of ((Opens.map f).obj V))),
      Function.Bijective (HomologicalComplex.homologyMap
        (SingularCochains.pullback A (fibreToPreimage f p V hpV)) n)

theorem stalkToFibre_bijective_of_cofinal [MetrizableSpace (Fibre f p)]
    (hF : LocallyContractibleSpace (Fibre f p)) (H : CofinalSingularData f p A n) :
    Function.Bijective (stalkToFibre f p A I n ρ) := by
  let c := comparison (TopCat.of (Fibre f p)) A hF n
  have hc : Function.Bijective c.hom := ConcreteCategory.bijective_of_isIso c.hom
  -- the evaluation of a germ on a cofinal neighbourhood, as a bijection
  have key : ∀ (V : Opens Y) (hpV : p ∈ V) (hm : MetrizableSpace ((Opens.map f).obj V))
      (hl : LocallyContractibleSpace ((Opens.map f).obj V))
      (_ : LocallyConnectedSpace (TopCat.of ((Opens.map f).obj V))),
      Function.Bijective (HomologicalComplex.homologyMap
        (SingularCochains.pullback A (fibreToPreimage f p V hpV)) n) →
      Function.Bijective (fun x => c.hom (stalkToFibre f p A I n ρ
        (neighborhoodGerm f p A I n ρ V hpV x))) := by
    intro V hpV hm hl hlc hb
    have hfun : (fun x => c.hom (stalkToFibre f p A I n ρ (neighborhoodGerm f p A I n ρ V hpV x))) =
        (HomologicalComplex.homologyMap
          (SingularCochains.pullback A (fibreToPreimage f p V hpV)) n) ∘
          ((comparison (TopCat.of ((Opens.map f).obj V)) A hl n).hom ∘
            intrinsicOpenClass ((Opens.map f).obj V) A n) := by
      funext x
      exact comparison_stalkToFibre_germ f p A I n ρ V hpV hl hF x
    rw [hfun]
    exact hb.comp ((ConcreteCategory.bijective_of_isIso _).comp
      (intrinsicOpenClass_bijective _ A n))
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    rw [← sub_eq_zero] at h ⊢
    rw [← map_sub] at h
    obtain ⟨U, hpU, x, hx⟩ := exists_neighborhoodGerm_eq f p A I n ρ (s₁ - s₂)
    obtain ⟨V, hVU, hpV, hm, hl, hlc, hb⟩ := H U hpU
    rw [← hx, ← neighborhoodGerm_restrict f p A I n ρ hVU hpV] at h ⊢
    have h' : c.hom (stalkToFibre f p A I n ρ (neighborhoodGerm f p A I n ρ V hpV
        ((sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X A) f n).map
          (homOfLE hVU).op x))) = c.hom (stalkToFibre f p A I n ρ
            (neighborhoodGerm f p A I n ρ V hpV 0)) := by
      simp only [h, map_zero]
    rw [(key V hpV hm hl hlc hb).1 h', map_zero]
  · intro b
    obtain ⟨V, -, hpV, hm, hl, hlc, hb⟩ := H ⊤ trivial
    obtain ⟨x, hx⟩ := (key V hpV hm hl hlc hb).2 (c.hom b)
    exact ⟨neighborhoodGerm f p A I n ρ V hpV x, hc.1 hx⟩


omit [T2Space X] [T1Space Y] in
/-- Cofinal retractions onto the fibre supply cofinal singular comparison data. -/
theorem cofinalSingularData_of_cofinalRetractions (H : Geometry.Toric.A2.CofinalRetractions f p) :
    CofinalSingularData f p A n := by
  intro U hU
  obtain ⟨V, hVU, hpV, hm, hl, -, e, he⟩ := H.cofinal U hU
  refine ⟨V, hVU, hpV, hm, hl, Geometry.Toric.A2.locallyConnectedSpace_of_locallyContractible hl,
    ?_⟩
  have h : fibreToPreimage f p V hpV = e.symm.toFun := he.symm
  rw [h]
  exact ConcreteCategory.bijective_of_isIso
    (SingularCochains.homotopyEquivCohomologyIso A e.symm n).hom

/-- Under cofinal retractions onto the fibre the stalk-to-fibre map is an isomorphism, in every
degree. -/
theorem stalkToFibre_isIso_of_cofinalRetractions (H : Geometry.Toric.A2.CofinalRetractions f p) :
    IsIso (stalkToFibre f p A I n ρ) := by
  let _ := H.fibre_metric
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (stalkToFibre_bijective_of_cofinal f p A I n ρ H.fibre_lc
      (cofinalSingularData_of_cofinalRetractions f p A n H))

end CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

namespace CategoryTheory.Sheaf.Leray.FibreStalkEvaluation

universe u
variable {X Y : TopCat.{u}} {F : AbelianSheaf X}

/-- The actual higher-direct-image section over `U` represented by a normalized class on
`f⁻¹U`: the sheafification unit of the resolution homology presheaf. -/
def derivedNeighborhoodSection (f : X ⟶ Y) (I : InjectiveResolution F) (n : ℕ)
    (ρ : ResolutionCohomologyNormalization (F := F) f I n) (U : Opens Y) :
    (sourceCohomologyPresheaf (F := F) f n).obj (op U) ⟶
      (higherDirectImageSheaf f F n).obj.obj (op U) :=
  ρ.inv.app (op U) ≫
    (TopCat.SheafificationLocal.unit (homologyPresheaf (pushedResolution f I) n)).app (op U) ≫
    (higherDirectImageResolutionSheafificationIso f F I n).inv.hom.app (op U)

set_option backward.isDefEq.respectTransparency false in
/-- The germ of the represented section is the normalized neighbourhood germ. -/
theorem derivedNeighborhoodSection_germ (f : X ⟶ Y) (y : Y) (I : InjectiveResolution F) (n : ℕ)
    (ρ : ResolutionCohomologyNormalization (F := F) f I n) (U : Opens Y) (hy : y ∈ U)
    (a : (sourceCohomologyPresheaf (F := F) f n).obj (op U)) :
    (higherDirectImageSheaf f F n).presheaf.germ U y hy (derivedNeighborhoodSection f I n ρ U a) =
      derivedNeighborhoodGerm (F := F) f y I n ρ U hy a := by
  let P := homologyPresheaf (pushedResolution f I) n
  let ι := TopCat.SheafificationLocal.unit P
  let e := higherDirectImageResolutionSheafificationIso f F I n
  let eP := (TopCat.Sheaf.forget AddCommGrpCat Y).mapIso e
  let t := ρ.inv.app (op U) a
  let s := e.inv.hom.app (op U) (ι.app (op U) t)
  have ha : ρ.hom.app (op U) t = a := by
    change ρ.hom.app (op U) (ρ.inv.app (op U) a) = a
    rw [← ConcreteCategory.comp_apply, ρ.inv_hom_id_app]
    rfl
  have he : e.inv.hom.app (op U) ≫ e.hom.hom.app (op U) = 𝟙 _ := by
    change eP.inv.app (op U) ≫ eP.hom.app (op U) = 𝟙 _
    exact eP.inv_hom_id_app (op U)
  have he_apply : e.hom.hom.app (op U) (e.inv.hom.app (op U) (ι.app (op U) t)) =
      ι.app (op U) t := by
    have he' := ConcreteCategory.congr_hom he (ι.app (op U) t)
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using he'
  have hrep : ι.app (op U) t =
      (TopCat.SheafificationLocal.sheaf P).obj.map (homOfLE (le_refl U)).op
        (e.hom.hom.app (op U) s) := by
    dsimp only [s]
    rw [he_apply]
    simp
  have hlocal :=
    CategoryTheory.Sheaf.Leray.derivedNeighborhoodGerm_eq_germ_of_localRepresentative
      f F I n ρ (le_refl U) s t hrep y hy
  rw [ha] at hlocal
  exact hlocal.symm

end CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
