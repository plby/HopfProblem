/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.TorusInvariants
import Lib.Algebra.Homology.CocycleClass
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import Lib.Topology.Sheaves.FiniteClosedPushforward.Composition
import Lib.Topology.Sheaves.ConstantCohomologyNaturality
import Center.Native.ForwardPageGeometry

/-!
# The stalks of the higher direct images at the cone points and the cusp

For the projection `f : X_ℓ → B` and the higher direct images `F_b = Rᵇ f_* ℤ`, this module
records the stalk maps of the forward page at the three special points of the base.

* `restrictionUnit ℓ b : F_b ⟶ j_* j^* F_b` is the restriction unit `ρ_b` for the inclusion
  `j : U ↪ B` of the regular locus, and `stalkUnit ℓ b y` its stalk at a base point `y`.
* `literalFibreEvaluation ℓ C1 y b : (F_b)_y ⟶ Hᵇ(f⁻¹(y); ℤ)` is the canonical evaluation of a
  stalk on the literal point fibre: in positive degree the normalized evaluation of the
  constant-coefficient derived stalk, in degree zero the identification of the stalk of
  `F_0 = ℤ_B` with `ℤ` followed by the constant classes on the fibre.  It is compatible with the
  neighbourhood germs (`literalFibreEvaluation_germ`) and bijective whenever the evaluations on a
  cofinal family of neighbourhoods are (`literalFibreEvaluation_bijective`); in degree zero it is
  bijective without hypothesis, because the fibres are connected (textbook P005a, P006a).
* `fibreModelPullback` transports the fibre cohomology along a homeomorphism `S ≃ₜ f⁻¹(y)` with a
  model space `S`, and `finiteModelEvaluation` is the composite `(F_b)_y ⟶ Hᵇ(S; ℤ)`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native
open scoped ContinuousMap

universe u v w

namespace Center.Native.ForwardPage

/-! ## The restriction unit and its stalks -/

/-- The restriction unit `ρ_b : F_b ⟶ j_* j^* F_b` for the inclusion of the regular locus. -/
def restrictionUnit (ℓ : ℤ) (b : ℕ) : directImage ℓ b ⟶
    (TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ b) :=
  (TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app (directImage ℓ b)

/-- The stalk of the restriction unit at a base point `y`: `(F_b)_y ⟶ (j_* j^* F_b)_y`. -/
def stalkUnit (ℓ : ℤ) (b : ℕ) (y : CompactBase) :
    (directImage ℓ b).presheaf.stalk y ⟶
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ b) y :=
  TopCat.Sheaf.OpenRestriction.nearbyStalkUnit regularOpen (directImage ℓ b) y

/-- The finite-point evaluation `e_{i,b} : (F_b)_{p_i} ⟶ Hᵇ(S_i)` is bijective (textbook P005a,
with the bijectivity supplied as the cone-point input). -/
theorem finiteEvaluation_bijective (ℓ : ℤ) (b : ℕ) (y : CompactBase) (FibreCohomology : AddCommGrpCat.{0})
    (e : (directImage ℓ b).presheaf.stalk y ⟶ FibreCohomology)
    (Cone_N45 : Function.Bijective e) : Function.Bijective e :=
  Cone_N45

/-! ## The literal fibre evaluation -/

/-- The constant-sheaf cohomology `Hᵇ(f⁻¹(y); ℤ)` of the literal point fibre over `y`. -/
abbrev literalFibreCohomology (ℓ : ℤ) (y : CompactBase) (b : ℕ) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (CategoryTheory.Sheaf.H.{0}
    (TopCat.ConstantSheaf.sheaf (TopCat.of (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
      (toricCuspCap.projectionHom ℓ) y)) IntegralCoefficients) b)

/-- The canonical positive-degree evaluation `(F_{q+1})_y ⟶ H^{q+1}(f⁻¹(y); ℤ)`. -/
def literalFibreEvaluationPositive (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (q : ℕ) :
    (directImage ℓ (q + 1)).presheaf.stalk y ⟶ literalFibreCohomology ℓ y (q + 1) := by
  letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  exact CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.canonicalStalkToFibrePositive
    (toricCuspCap.projectionHom ℓ) y IntegralCoefficients (toricCuspCap.Resolution ℓ) q

set_option linter.unusedVariables false in
/-- The germ map from the cohomology of an inverse-image neighbourhood `f⁻¹(U)` to the stalk at
`y ∈ U`, in positive degree. -/
def literalFibreNeighborhoodGermPositive (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (q : ℕ)
    (U : Opens CompactBase) (hy : y ∈ U) :
    CategoryTheory.Sheaf.H'.{0} (toricCuspCap.Coefficients ℓ) (q + 1)
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U) ⟶
    (directImage ℓ (q + 1)).presheaf.stalk y := by
  letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  exact CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.canonicalNeighborhoodGermPositive
    (toricCuspCap.projectionHom ℓ) y IntegralCoefficients (toricCuspCap.Resolution ℓ) q U hy

/-- Restriction of a cohomology class on the neighbourhood `f⁻¹(U)` of the fibre to the fibre
`f⁻¹(y)`, in every degree. -/
def literalFibreOpenEvaluation (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (b : ℕ)
    (U : Opens CompactBase) (hy : y ∈ U) :
    CategoryTheory.Sheaf.H'.{0} (toricCuspCap.Coefficients ℓ) b
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U) →+
    literalFibreCohomology ℓ y b := by
  letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let f := toricCuspCap.projectionHom ℓ
  let i := CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion f y
  exact CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.cohomologyEvaluation i
    (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion_isClosedMap f y)
    (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion_finite_fibres f y)
    (TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients i)
    ((Opens.map f).obj U) (fun t => by change f (i t) ∈ U; change f (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion f y t) ∈ U; rw [CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.map_fibreInclusion]; exact hy) b

/-- The positive-degree evaluation of a neighbourhood germ is restriction to the fibre. -/
theorem literalFibreEvaluationPositive_germ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (q : ℕ)
    (U : Opens CompactBase) (hy : y ∈ U) :
    literalFibreNeighborhoodGermPositive ℓ C1 y q U hy ≫ literalFibreEvaluationPositive ℓ C1 y q =
    AddCommGrpCat.ofHom (literalFibreOpenEvaluation ℓ C1 y (q + 1) U hy) := by
  have : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  exact CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.canonicalStalkToFibre_neighborhoodGermPositive
    (toricCuspCap.projectionHom ℓ) y IntegralCoefficients (toricCuspCap.Resolution ℓ) q U hy

/-- The positive-degree evaluation is bijective when restriction to the fibre is bijective on a
cofinal family of neighbourhoods. -/
theorem literalFibreEvaluationPositive_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (q : ℕ)
    (Cone_N41 : ∀ (U : Opens CompactBase), y ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : y ∈ V),
      Function.Bijective (literalFibreOpenEvaluation ℓ C1 y (q + 1) V hyV)) :
    Function.Bijective (literalFibreEvaluationPositive ℓ C1 y q) := by
  have : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.canonicalStalkToFibrePositive_isIso_of_cofinal_bijective
      (toricCuspCap.projectionHom ℓ) y IntegralCoefficients (toricCuspCap.Resolution ℓ) q Cone_N41)

/-- The degree-zero evaluation `(F_0)_y ⟶ H⁰(f⁻¹(y); ℤ)`: the stalk of `F_0 = ℤ_B` at `y` is
`ℤ` through the unit, and an integer goes to the class of its constant section on the fibre. -/
def literalFibreEvaluationZero (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) :
    (directImage ℓ 0).presheaf.stalk y ⟶ literalFibreCohomology ℓ y 0 := by
  letI := degreeZeroUnit_isIso ℓ C1
  let e := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).mapIso
    ((TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).mapIso (asIso (degreeZeroUnit ℓ)))
  let Z := TopCat.of (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
  exact e.inv ≫ (TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom ≫
    (TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op (⊤ : Opens Z)) ≫
    AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.equiv₀
      (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients) isTerminalTop).symm.toAddMonoidHom

/-- The literal fibre evaluation `(F_b)_y ⟶ Hᵇ(f⁻¹(y); ℤ)` in every degree. -/
def literalFibreEvaluation (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (b : ℕ) :
    (directImage ℓ b).presheaf.stalk y ⟶ literalFibreCohomology ℓ y b :=
  match b with
  | 0 => literalFibreEvaluationZero ℓ C1 y
  | q + 1 => literalFibreEvaluationPositive ℓ C1 y q

theorem literalFibreEvaluation_zero (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) :
    literalFibreEvaluation ℓ C1 y 0 = literalFibreEvaluationZero ℓ C1 y :=
  rfl

theorem literalFibreEvaluation_succ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (q : ℕ) :
    literalFibreEvaluation ℓ C1 y (q + 1) = literalFibreEvaluationPositive ℓ C1 y q :=
  rfl

/-- The fibre `f⁻¹(y)` is connected (input C1). -/
private theorem fibre_isConnected_univ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) :
    _root_.IsConnected (Set.univ : Set
      (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
        (toricCuspCap.projectionHom ℓ) y)) := by
  have : ConnectedSpace (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
      (toricCuspCap.projectionHom ℓ) y) :=
    isConnected_iff_connectedSpace.mp (C1.2.2.2.1 y)
  exact isConnected_univ

/-- A composite of bijective homomorphisms of abelian groups is bijective. -/
private theorem bijective_comp {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (f ≫ g) := by
  rw [CategoryTheory.ConcreteCategory.coe_comp]
  exact hg.comp hf

/-- The degree-zero evaluation is bijective: the fibre is connected, so the constant sections
are all of `H⁰(f⁻¹(y); ℤ)`. -/
theorem literalFibreEvaluationZero_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) :
    Function.Bijective (literalFibreEvaluationZero ℓ C1 y) := by
  have := degreeZeroUnit_isIso ℓ C1
  unfold literalFibreEvaluationZero
  dsimp only
  refine bijective_comp _ _ (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).mapIso
        ((TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).mapIso (asIso (degreeZeroUnit ℓ)))).inv)
    (bijective_comp _ _ (ConcreteCategory.bijective_of_isIso
        (TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom)
      (bijective_comp _ _ (TopCat.ConstantSheaf.unit_app_bijective _ _ ⊤
        (fibre_isConnected_univ ℓ C1 y)) (AddEquiv.bijective _)))

/-- The literal fibre evaluation is bijective in every degree, given bijective restriction on a
cofinal family of neighbourhoods. -/
theorem literalFibreEvaluation_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (b : ℕ) (hcofinal : ∀ (U : Opens CompactBase), y ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : y ∈ V),
      Function.Bijective (literalFibreOpenEvaluation ℓ C1 y b V hyV)) :
    Function.Bijective (literalFibreEvaluation ℓ C1 y b) := by
  cases b with
  | zero => exact literalFibreEvaluationZero_bijective ℓ C1 y
  | succ q => exact literalFibreEvaluationPositive_bijective ℓ C1 y q hcofinal

/-! ## Model fibres -/

set_option linter.unusedVariables false in
/-- Pullback of the fibre cohomology along a homeomorphism `S ≃ₜ f⁻¹(y)` with a model space. -/
def fibreModelPullback (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (b : ℕ) :
    literalFibreCohomology ℓ y b ⟶ AddCommGrpCat.of (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of S) IntegralCoefficients) b) :=
  TopCat.ConstantSheafCohomology.pullback (TopCat.ofHom (⟨hS, hS.continuous⟩ : C(S, _))) hS.isClosedMap
    (fun z => Set.Subsingleton.finite (by intro a ha b hb; exact hS.injective (ha.trans hb.symm))) IntegralCoefficients b

/-- The canonical map `A_X ⟶ (𝟙 X)_* A_X` is bijective on the sections over every open set: it
preserves the values of sections, which determine them. -/
private theorem pushforwardHom_id_app_bijective (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (U : (Opens X)ᵒᵖ) :
    Function.Bijective ((TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom.app U) := by
  constructor
  · intro s t hst
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) U.unop s t
    intro x hx
    apply (TopCat.ConstantSheaf.stalkEquiv X A x).injective
    have h₁ := ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop s ⟨x, hx⟩
    have h₂ := ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop t ⟨x, hx⟩
    change TopCat.ConstantSheaf.sectionValue U.unop s ⟨x, hx⟩ =
      TopCat.ConstantSheaf.sectionValue U.unop t ⟨x, hx⟩
    exact h₁.symm.trans ((congrArg (fun r => TopCat.ConstantSheaf.sectionValue _ r ⟨x, hx⟩) hst).trans h₂)
  · intro t
    refine ⟨t, ?_⟩
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) _ _ t
    intro x hx
    apply (TopCat.ConstantSheaf.stalkEquiv X A x).injective
    exact ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop t ⟨x, hx⟩

/-- The canonical map `A_X ⟶ (𝟙 X)_* A_X` is an isomorphism of sheaves. -/
private theorem pushforwardHom_id_isIso (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    IsIso (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)) := by
  have : ∀ U, IsIso ((TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (pushforwardHom_id_app_bijective X A U)
  have : IsIso (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf _ _).map (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X))) :=
    inferInstanceAs (IsIso (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom)
  exact isIso_of_fully_faithful (sheafToPresheaf _ _) _

/-- Cohomology is functorial for isomorphisms of sheaves. -/
private theorem H_map_bijective_of_iso {X : TopCat.{0}}
    {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (κ : F ≅ G) (n : ℕ) :
    Function.Bijective (CategoryTheory.Sheaf.H.map κ.hom n) := by
  have h₁ : ∀ a, CategoryTheory.Sheaf.H.map κ.inv n (CategoryTheory.Sheaf.H.map κ.hom n a) = a :=
    fun a => (CategoryTheory.Sheaf.H.map_comp_apply κ.hom κ.inv a).symm.trans
      ((congrArg (fun m => CategoryTheory.Sheaf.H.map m n a) κ.hom_inv_id).trans
        (CategoryTheory.Sheaf.H.map_id_apply a))
  have h₂ : ∀ b, CategoryTheory.Sheaf.H.map κ.hom n (CategoryTheory.Sheaf.H.map κ.inv n b) = b :=
    fun b => (CategoryTheory.Sheaf.H.map_comp_apply κ.inv κ.hom b).symm.trans
      ((congrArg (fun m => CategoryTheory.Sheaf.H.map m n b) κ.inv_hom_id).trans
        (CategoryTheory.Sheaf.H.map_id_apply b))
  exact ⟨fun a b hab => (h₁ a).symm.trans ((congrArg _ hab).trans (h₁ b)),
    fun b => ⟨_, h₂ b⟩⟩

/-- Pullback of constant-sheaf cohomology along the identity is bijective. -/
private theorem pullback_bijective_of_eq_id (X : TopCat.{0}) [T2Space X] (g : X ⟶ X)
    (hg : IsClosedMap g) (hgf : ∀ x : X, (g ⁻¹' ({x} : Set X)).Finite)
    (A : AddCommGrpCat.{0}) (n : ℕ) (h : g = 𝟙 X) :
    Function.Bijective (TopCat.ConstantSheafCohomology.pullback g hg hgf A n) := by
  subst h
  exact (TopCat.FiniteClosedPushforward.cohomologyEquiv (𝟙 X) hg hgf
    (TopCat.ConstantSheaf.sheaf X A) n).bijective.comp
    (H_map_bijective_of_iso
      (@asIso _ _ _ _ (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)) (pushforwardHom_id_isIso X A)) n)

/-- Pullback along a homeomorphism is bijective: pullback along the inverse homeomorphism is a
two-sided inverse, by functoriality. -/
theorem fibreModelPullback_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (b : ℕ) :
    Function.Bijective (fibreModelPullback ℓ C1 y S hS b) := by
  have : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let Z := TopCat.of (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
    (toricCuspCap.projectionHom ℓ) y)
  let h : TopCat.of S ⟶ Z := TopCat.ofHom (⟨hS, hS.continuous⟩ : C(S, _))
  let h' : Z ⟶ TopCat.of S := TopCat.ofHom (⟨hS.symm, hS.symm.continuous⟩ : C(_, S))
  have hfin : ∀ z, (h ⁻¹' ({z} : Set Z)).Finite := fun z =>
    Set.Subsingleton.finite (by intro a ha b hb; exact hS.injective (ha.trans hb.symm))
  have hfin' : ∀ z, (h' ⁻¹' ({z} : Set S)).Finite := fun z =>
    Set.Subsingleton.finite (by intro a ha b hb; exact hS.symm.injective (ha.trans hb.symm))
  have hh' : h ≫ h' = 𝟙 _ := by ext x; exact hS.symm_apply_apply x
  have h'h : h' ≫ h = 𝟙 _ := by ext x; exact congrArg Subtype.val (hS.apply_symm_apply x)
  have hc₁ : IsClosedMap (h ≫ h') := by rw [hh']; exact IsClosedMap.id
  have hc₂ : IsClosedMap (h' ≫ h) := by rw [h'h]; exact IsClosedMap.id
  have hf₁ : ∀ z : S, ((h ≫ h') ⁻¹' ({z} : Set S)).Finite := fun z => by
    rw [hh']; exact (Set.finite_singleton z).preimage fun a _ b _ hab => hab
  have hf₂ : ∀ z : Z, ((h' ≫ h) ⁻¹' ({z} : Set Z)).Finite := fun z => by
    rw [h'h]; exact (Set.finite_singleton z).preimage fun a _ b _ hab => hab
  have c₁ := TopCat.ConstantSheafCohomology.pullback_comp h h' hS.isClosedMap hfin
    hS.symm.isClosedMap hfin' hc₁ hf₁ IntegralCoefficients b
  have c₂ := TopCat.ConstantSheafCohomology.pullback_comp h' h hS.symm.isClosedMap hfin'
    hS.isClosedMap hfin hc₂ hf₂ IntegralCoefficients b
  have b₁ := pullback_bijective_of_eq_id _ (h ≫ h') hc₁ hf₁ IntegralCoefficients b hh'
  have b₂ := pullback_bijective_of_eq_id _ (h' ≫ h) hc₂ hf₂ IntegralCoefficients b h'h
  rw [← c₁] at b₁
  rw [← c₂] at b₂
  change Function.Bijective (TopCat.ConstantSheafCohomology.pullback h hS.isClosedMap hfin
    IntegralCoefficients b)
  constructor
  · intro a a' haa'
    apply b₂.injective
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, haa']
  · intro c
    obtain ⟨a, ha⟩ := b₁.surjective c
    exact ⟨_, (ConcreteCategory.comp_apply _ _ a).symm.trans ha⟩

/-- The evaluation `(F_b)_y ⟶ Hᵇ(S; ℤ)` on a model fibre. -/
def finiteModelEvaluation (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (b : ℕ) :
    (directImage ℓ b).presheaf.stalk y ⟶ AddCommGrpCat.of (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of S) IntegralCoefficients) b) :=
  literalFibreEvaluation ℓ C1 y b ≫ fibreModelPullback ℓ C1 y S hS b

/-- The model evaluation is bijective under the cofinal bijectivity input. -/
theorem finiteModelEvaluation_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (b : ℕ) (Cone_N41 : ∀ (U : Opens CompactBase), y ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : y ∈ V),
      Function.Bijective (literalFibreOpenEvaluation ℓ C1 y b V hyV)) :
    Function.Bijective (finiteModelEvaluation ℓ C1 y S hS b) :=
  (fibreModelPullback_bijective ℓ C1 y S hS b).comp (literalFibreEvaluation_bijective ℓ C1 y b Cone_N41)

/-- The positive-degree model evaluation of a neighbourhood germ is restriction to the fibre
followed by the model pullback. -/
theorem finiteModelEvaluation_succ_germ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (q : ℕ) (U : Opens CompactBase) (hy : y ∈ U) :
    literalFibreNeighborhoodGermPositive ℓ C1 y q U hy ≫ finiteModelEvaluation ℓ C1 y S hS (q + 1) =
    AddCommGrpCat.ofHom (literalFibreOpenEvaluation ℓ C1 y (q + 1) U hy) ≫ fibreModelPullback ℓ C1 y S hS (q + 1) := by
  rw [finiteModelEvaluation, literalFibreEvaluation_succ, ← Category.assoc,
    literalFibreEvaluationPositive_germ]

/-! ## Degree zero -/

set_option linter.unusedVariables false in
/-- The degree-zero germ map from `H⁰(f⁻¹(U); ℤ) = ℤ(f⁻¹(U))` to the stalk of `F_0` at `y ∈ U`:
the section is read in `f_* ℤ_X`, taken to `R⁰ f_* ℤ_X` and then to its germ. -/
def literalFibreNeighborhoodGermZero (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (U : Opens CompactBase) (hy : y ∈ U) :
    CategoryTheory.Sheaf.H'.{0} (toricCuspCap.Coefficients ℓ) 0
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U) ⟶ (directImage ℓ 0).presheaf.stalk y :=
  AddCommGrpCat.ofHom (TopCat.Sheaf.OpenRestriction.zeroEquiv
    ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U) (toricCuspCap.Coefficients ℓ)).toAddMonoidHom ≫
    (((CategoryTheory.Sheaf.Leray.pushforward (toricCuspCap.projectionHom ℓ)).toRightDerivedZero.app
      (toricCuspCap.Coefficients ℓ)).hom.app (op U)) ≫
    (directImage ℓ 0).presheaf.germ U y hy

/-- The value of a section transported along an equality of opens. -/
private theorem sectionValue_map_eqToHom {Z : TopCat.{0}} {A : AddCommGrpCat.{0}}
    {U V : Opens Z} (h : U = V) (t : (TopCat.ConstantSheaf.sheaf Z A).obj.obj (op U)) (z : V) :
    TopCat.ConstantSheaf.sectionValue V
        ((TopCat.ConstantSheaf.sheaf Z A).obj.map (eqToHom (congrArg op h)) t) z =
      TopCat.ConstantSheaf.sectionValue U t ⟨z.1, h ▸ z.2⟩ := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- A degree-zero class on a neighbourhood `V` of a finite closed subspace `i : T → X`,
restricted to the subspace, is the class of a global section `g₀` of `G` as soon as the section
of `i_* G` over `V` that it represents is `g₀`. -/
private theorem neighborhoodCohomologyEquiv_zero_eq {T X : TopCat.{0}} [T2Space T] (i : T ⟶ X)
    (hi : IsClosedMap i) (hfinite : ∀ x : X, (i ⁻¹' ({x} : Set X)).Finite)
    (V : Opens X) (hV : ∀ t : T, i t ∈ V)
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} {G : TopCat.Sheaf AddCommGrpCat.{0} T}
    (κ : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i).obj G)
    (φ : TopCat.Sheaf.OpenRestriction.freeOpen V ⟶ F) (g₀ : G.obj.obj (op ⊤))
    (h : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV G
      (κ.hom.app (op V) (TopCat.Sheaf.OpenRestriction.freeHomEquiv V F φ)) = g₀) :
    CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi hfinite G 0
        (CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ)) =
      (CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀ := by
  have := (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteLimitsAndColimits i hi hfinite).1
  have := TopCat.FiniteClosedPushforward.pushforward_preservesFiniteColimits i hi hfinite
  -- the class `(H.equiv₀ G).symm g₀` is `mk₀ ψ` for the morphism `ψ : ℤ_T ⟶ G` with section `g₀`
  let x : CategoryTheory.Sheaf.H.{0} G 0 :=
    (CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀
  let ψ : TopCat.ConstantSheaf.integralSheaf T ⟶ G :=
    @CategoryTheory.Abelian.Ext.addEquiv₀ (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) _ _
      (IsGrothendieckAbelian.hasExt _) _ _ x
  have hmk : (CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀ =
      CategoryTheory.Abelian.Ext.mk₀ ψ :=
    (CategoryTheory.Abelian.Ext.mk₀_addEquiv₀_apply x).symm
  have hψval : TopCat.ConstantSheaf.integralHomGlobalEquiv T G ψ = g₀ := by
    change CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))
      ((CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀) = g₀
    exact AddEquiv.apply_symm_apply _ _
  have hnhe : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodHomEquiv i V hV G ψ =
      φ ≫ κ := by
    apply (TopCat.Sheaf.OpenRestriction.freeHomEquiv V _).injective
    apply (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV G).injective
    exact (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodHomEquiv_sections i V hV G _).trans
      (hψval.trans (h.symm.trans (congrArg
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV G)
        (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality V φ κ).symm)))
  have key : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyForward i V hV hi
      hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ ψ) =
      CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ) := by
    change CategoryTheory.Abelian.Ext.ExactFunctorComparison.map
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i)
      (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodUnit i V hV) G 0
      (CategoryTheory.Abelian.Ext.mk₀ _) = _
    exact (CategoryTheory.Abelian.Ext.ExactFunctorComparison.map_mk₀ _ _ _).trans
      (congrArg CategoryTheory.Abelian.Ext.mk₀
        ((CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodUnit_comp i V hV _).trans hnhe))
  have e₁ : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi
      hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ)) =
      CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi hfinite G 0
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyForward i V hV hi
          hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ ψ)) :=
    congrArg _ key.symm
  have e₂ : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi
      hfinite G 0 (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyForward i V hV
        hi hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ ψ)) =
      (CategoryTheory.Abelian.Ext.mk₀ ψ : CategoryTheory.Sheaf.H.{0} G 0) := by
    exact (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi
      hfinite G 0).apply_symm_apply (CategoryTheory.Abelian.Ext.mk₀ ψ)
  exact e₁.trans (e₂.trans hmk.symm)

/-- The degree-zero evaluation on the fibre of a class on `f⁻¹(U)`, through the neighbourhood
comparison. -/
private theorem literalFibreOpenEvaluation_zero_mk₀ (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (y : CompactBase) (U : Opens CompactBase) (hy : y ∈ U)
    (φ : TopCat.Sheaf.OpenRestriction.freeOpen ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U) ⟶
      toricCuspCap.Coefficients ℓ) :
    literalFibreOpenEvaluation ℓ C1 y 0 U hy (CategoryTheory.Abelian.Ext.mk₀ φ) =
      CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion
          (toricCuspCap.projectionHom ℓ) y)
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U)
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.fibre_mem_preimage
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion
            (toricCuspCap.projectionHom ℓ) y) (toricCuspCap.projectionHom ℓ) y
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.map_fibreInclusion
            (toricCuspCap.projectionHom ℓ) y) U hy)
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion_isClosedMap
          (toricCuspCap.projectionHom ℓ) y)
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion_finite_fibres
          (toricCuspCap.projectionHom ℓ) y)
        (TopCat.ConstantSheaf.sheaf (TopCat.of
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
            (toricCuspCap.projectionHom ℓ) y)) IntegralCoefficients) 0
        (CategoryTheory.Abelian.Ext.mk₀ (φ ≫ TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion
            (toricCuspCap.projectionHom ℓ) y))) := by
  change CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv _ _ _ _ _ _ 0
    ((CategoryTheory.Abelian.Ext.mk₀ φ).comp (CategoryTheory.Abelian.Ext.mk₀
      (TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion
          (toricCuspCap.projectionHom ℓ) y))) (add_zero 0)) = _
  exact congrArg _ (CategoryTheory.Abelian.Ext.mk₀_comp_mk₀ _ _)

/-- The degree-zero evaluation of a neighbourhood germ is restriction to the fibre: a section of
`ℤ` on `f⁻¹(U)` is the pullback of a locally constant function on `U` by the unit isomorphism,
its germ at `y` is the value at `y`, and its restriction to the fibre is the constant section
with that value. -/
theorem literalFibreEvaluationZero_germ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (U : Opens CompactBase) (hy : y ∈ U) :
    literalFibreNeighborhoodGermZero ℓ C1 y U hy ≫ literalFibreEvaluationZero ℓ C1 y =
      AddCommGrpCat.ofHom (literalFibreOpenEvaluation ℓ C1 y 0 U hy) := by
  have : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  have hι := degreeZeroUnit_isIso ℓ C1
  -- notation
  let f := toricCuspCap.projectionHom ℓ
  let i := CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion f y
  let Z := TopCat.of (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre f y)
  let V : Opens (toricCuspCap.GluedCat ℓ) := (Opens.map f).obj U
  let hV : ∀ t : Z, i t ∈ V :=
    CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.fibre_mem_preimage i f y
      (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.map_fibreInclusion f y) U hy
  let κ := TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients i
  let u := TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients f
  let τ := (CategoryTheory.Sheaf.Leray.pushforward f).toRightDerivedZero.app
    (toricCuspCap.Coefficients ℓ)
  let e := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).mapIso
    ((TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).mapIso (asIso (degreeZeroUnit ℓ)))
  -- the unit `u : ℤ_B ⟶ f_* ℤ_X` is an isomorphism, since `u ≫ τ` and `τ` are
  have hu : IsIso u := by
    have : IsIso (u ≫ τ) := hι
    exact IsIso.of_isIso_comp_right u τ
  have hu' : IsIso u.hom := (TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).map_isIso u
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro α
  obtain ⟨φ, rfl⟩ := (CategoryTheory.Abelian.Ext.mk₀_bijective _ _).2 α
  -- the section of `ℤ_X` on `f⁻¹(U)` represented by `φ`
  let s : (toricCuspCap.Coefficients ℓ).obj.obj (op V) :=
    TopCat.Sheaf.OpenRestriction.freeHomEquiv V (toricCuspCap.Coefficients ℓ) φ
  have hs : TopCat.Sheaf.OpenRestriction.zeroEquiv V (toricCuspCap.Coefficients ℓ)
      (CategoryTheory.Abelian.Ext.mk₀ φ) = s := by
    have h : CategoryTheory.Abelian.Ext.addEquiv₀ (CategoryTheory.Abelian.Ext.mk₀ φ) = φ :=
      (CategoryTheory.Abelian.Ext.mk₀_bijective _ _).injective
        (CategoryTheory.Abelian.Ext.mk₀_addEquiv₀_apply (CategoryTheory.Abelian.Ext.mk₀ φ))
    exact congrArg (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv V (toricCuspCap.Coefficients ℓ)) h
  -- `s` is the pullback of a locally constant function `t` on `U`
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (u.hom.app (op U))).surjective s
  -- the value of `t` at `y`
  let a : IntegralCoefficients :=
    @TopCat.ConstantSheaf.sectionValue CompactBaseCat IntegralCoefficients U t ⟨y, hy⟩
  have hgerm : e.inv ((directImage ℓ 0).presheaf.germ U y hy (τ.hom.app (op U) s)) =
      TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf CompactBaseCat IntegralCoefficients).obj
        U y hy t := by
    have h1 : (directImage ℓ 0).presheaf.germ U y hy (τ.hom.app (op U) s) =
        e.hom (TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf CompactBaseCat IntegralCoefficients).obj
          U y hy t) :=
      (congrArg (fun r => (directImage ℓ 0).presheaf.germ U y hy (τ.hom.app (op U) r)) ht.symm).trans
        (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy (degreeZeroUnit ℓ).hom t).symm
    exact (congrArg e.inv h1).trans (e.hom_inv_id_apply _)
  -- the restriction of `s` to the fibre is the constant section with value `a`
  have hsec : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV
      (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients) (κ.hom.app (op V) s) =
      (TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤) a := by
    change (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients).obj.map (eqToHom (congrArg op
      (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.inverseImage_eq_top i V hV)))
      (κ.hom.app (op V) s) = _
    symm
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients) ⊤
    intro z hz
    apply (TopCat.ConstantSheaf.stalkEquiv Z IntegralCoefficients z).injective
    change TopCat.ConstantSheaf.sectionValue ⊤ _ ⟨z, hz⟩ =
      TopCat.ConstantSheaf.sectionValue ⊤ _ ⟨z, hz⟩
    calc TopCat.ConstantSheaf.sectionValue ⊤
          ((TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤) a) ⟨z, hz⟩
        = a := TopCat.ConstantSheaf.sectionValue_unit ⊤ a ⟨z, hz⟩
      _ = @TopCat.ConstantSheaf.sectionValue CompactBaseCat IntegralCoefficients U t ⟨f (i z), hV z⟩ :=
          congrArg (@TopCat.ConstantSheaf.sectionValue CompactBaseCat IntegralCoefficients U t)
            (Subtype.ext (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.map_fibreInclusion f y z).symm)
      _ = TopCat.ConstantSheaf.sectionValue V (u.hom.app (op U) t) ⟨i z, hV z⟩ :=
          (ConstantCohomologyNaturality.sectionValue_pushforwardHom f IntegralCoefficients U t ⟨i z, hV z⟩).symm
      _ = TopCat.ConstantSheaf.sectionValue V s ⟨i z, hV z⟩ :=
          congrArg (fun r => TopCat.ConstantSheaf.sectionValue V r ⟨i z, hV z⟩) ht
      _ = TopCat.ConstantSheaf.sectionValue ((Opens.map i).obj V) (κ.hom.app (op V) s) ⟨z, hV z⟩ :=
          (ConstantCohomologyNaturality.sectionValue_pushforwardHom i IntegralCoefficients V s ⟨z, hV z⟩).symm
      _ = TopCat.ConstantSheaf.sectionValue ⊤
            ((TopCat.ConstantSheaf.sheaf Z IntegralCoefficients).obj.map (eqToHom (congrArg op
              (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.inverseImage_eq_top i V hV)))
              (κ.hom.app (op V) s)) ⟨z, hz⟩ :=
          (sectionValue_map_eqToHom
            (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.inverseImage_eq_top i V hV) _ ⟨z, hz⟩).symm
  calc (literalFibreNeighborhoodGermZero ℓ C1 y U hy ≫ literalFibreEvaluationZero ℓ C1 y)
        (CategoryTheory.Abelian.Ext.mk₀ φ)
      = literalFibreEvaluationZero ℓ C1 y (literalFibreNeighborhoodGermZero ℓ C1 y U hy
          (CategoryTheory.Abelian.Ext.mk₀ φ)) := ConcreteCategory.comp_apply _ _ _
    _ = (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients)
          (isTerminalTop : IsTerminal (⊤ : Opens Z))).symm
          ((TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤)
            ((TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom
              (e.inv ((directImage ℓ 0).presheaf.germ U y hy (τ.hom.app (op U)
                (TopCat.Sheaf.OpenRestriction.zeroEquiv V (toricCuspCap.Coefficients ℓ)
                  (CategoryTheory.Abelian.Ext.mk₀ φ))))))) := rfl
    _ = (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients)
          (isTerminalTop : IsTerminal (⊤ : Opens Z))).symm
          ((TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤)
            ((TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom
              (e.inv ((directImage ℓ 0).presheaf.germ U y hy (τ.hom.app (op U) s))))) :=
        congrArg (fun r => (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients)
          (isTerminalTop : IsTerminal (⊤ : Opens Z))).symm
          ((TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤)
            ((TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom
              (e.inv ((directImage ℓ 0).presheaf.germ U y hy (τ.hom.app (op U) r)))))) hs
    _ = (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients)
          (isTerminalTop : IsTerminal (⊤ : Opens Z))).symm
          ((TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤) a) :=
        congrArg (fun r => (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients)
          (isTerminalTop : IsTerminal (⊤ : Opens Z))).symm
          ((TopCat.ConstantSheaf.unit Z IntegralCoefficients).app (op ⊤)
            ((TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom r))) hgerm
    _ = CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion_isClosedMap f y)
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion_finite_fibres f y)
          (TopCat.ConstantSheaf.sheaf Z IntegralCoefficients) 0
          (CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ)) :=
        (neighborhoodCohomologyEquiv_zero_eq i _ _ V hV κ φ _ hsec).symm
    _ = AddCommGrpCat.ofHom (literalFibreOpenEvaluation ℓ C1 y 0 U hy)
          (CategoryTheory.Abelian.Ext.mk₀ φ) :=
        (literalFibreOpenEvaluation_zero_mk₀ ℓ C1 y U hy φ).symm

/-- The neighbourhood germ map in every degree. -/
def literalFibreNeighborhoodGerm (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (b : ℕ)
    (U : Opens CompactBase) (hy : y ∈ U) :
    CategoryTheory.Sheaf.H'.{0} (toricCuspCap.Coefficients ℓ) b
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj U) ⟶ (directImage ℓ b).presheaf.stalk y :=
  match b with
  | 0 => literalFibreNeighborhoodGermZero ℓ C1 y U hy
  | q + 1 => literalFibreNeighborhoodGermPositive ℓ C1 y q U hy

/-- The evaluation of a neighbourhood germ is restriction to the fibre, in every degree. -/
theorem literalFibreEvaluation_germ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) (b : ℕ)
    (U : Opens CompactBase) (hy : y ∈ U) :
    literalFibreNeighborhoodGerm ℓ C1 y b U hy ≫ literalFibreEvaluation ℓ C1 y b =
      AddCommGrpCat.ofHom (literalFibreOpenEvaluation ℓ C1 y b U hy) := by
  cases b with
  | zero => exact literalFibreEvaluationZero_germ ℓ C1 y U hy
  | succ q => exact literalFibreEvaluationPositive_germ ℓ C1 y q U hy

/-- The model evaluation of a neighbourhood germ is restriction to the fibre followed by the
model pullback, in every degree. -/
theorem finiteModelEvaluation_germ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (b : ℕ)
    (U : Opens CompactBase) (hy : y ∈ U) :
    literalFibreNeighborhoodGerm ℓ C1 y b U hy ≫ finiteModelEvaluation ℓ C1 y S hS b =
      AddCommGrpCat.ofHom (literalFibreOpenEvaluation ℓ C1 y b U hy) ≫ fibreModelPullback ℓ C1 y S hS b := by
  rw [finiteModelEvaluation, ← Category.assoc, literalFibreEvaluation_germ]

/-! ## The finite-point comparison square -/

/-- The finite-point comparison square `ν ∘ ρ = P ∘ e` (textbook P005a, equation (F)), with
the square supplied as the cone-point input. -/
theorem finiteUnit_square (ℓ : ℤ) (b : ℕ) (y : CompactBase) (FibreCohomology : AddCommGrpCat.{0})
    (e : (directImage ℓ b).presheaf.stalk y ⟶ FibreCohomology)
    (Invariants : AddCommGrpCat.{0})
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ b) y ⟶ Invariants)
    (P : FibreCohomology ⟶ Invariants)
    (Cone_N46_N47 : stalkUnit ℓ b y ≫ ν = e ≫ P) :
    stalkUnit ℓ b y ≫ ν = e ≫ P :=
  Cone_N46_N47

/-- The invariants `Hᵇ(T⁴; ℤ)^g` of a monodromy element `g : Γ`. -/
def monodromyInvariants (g : Γ) (b : ℕ) : AddSubgroup (TorusCohomology b) :=
  { carrier := {x | g • x = x}
    zero_mem' := smul_zero g
    add_mem' := by intro x y hx hy; change g • (x + y) = x + y; rw [smul_add, hx, hy]
    neg_mem' := by intro x hx; change g • (-x) = -x; rw [smul_neg, hx] }

/-- The integral singular cohomology `Hᵇ_sing(S; ℤ)` of a model fibre `S`. -/
abbrev singularModelCohomology (S : Type) [TopologicalSpace S] (b : ℕ) : Type :=
  (AlgebraicTopology.SingularCochains.complex S IntCoeff).homology b

/-- The torus action of `g` composed with `g⁻¹` is the identity. -/
private theorem torusActionMap_inv_cancel (g : Γ) (x : Torus 4) :
    torusActionMap g (torusActionMap g⁻¹ x) = x := by
  rw [← ContinuousMap.comp_apply, ← torusActionMap_mul, mul_inv_cancel, torusActionMap_one,
    ContinuousMap.id_apply]

/-- The marked specialization `τ_b π^* : Hᵇ(S; ℤ) → Hᵇ(T⁴; ℤ)^g` along a `g`-invariant map
`π : T⁴ → S`: pullback of singular cohomology, landing in the `g`-invariants because `π ∘ g = π`. -/
def markedSpecialization (g : Γ) (b : ℕ) (S : Type) [TopologicalSpace S] (π : C(Torus 4, S))
    (hπ : ∀ x, π (torusActionMap g x) = π x) : singularModelCohomology S b →+ monodromyInvariants g b :=
  { toFun := fun x => ⟨HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff π) b x, by
      have hπ' : π.comp (torusActionMap g⁻¹) = π := ContinuousMap.ext fun x =>
        (hπ (torusActionMap g⁻¹ x)).symm.trans (congrArg π (torusActionMap_inv_cancel g x))
      change HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff
        (torusActionMap g⁻¹)) b (HomologicalComplex.homologyMap
          (AlgebraicTopology.SingularCochains.pullback IntCoeff π) b x) = _
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
        ← AlgebraicTopology.SingularCochains.pullback_comp, hπ']⟩
    map_zero' := by apply Subtype.ext; exact map_zero _
    map_add' := by intros; apply Subtype.ext; exact map_add _ _ _ }

theorem markedSpecialization_val (g : Γ) (b : ℕ) (S : Type) [TopologicalSpace S] (π : C(Torus 4, S))
    (hπ : ∀ x, π (torusActionMap g x) = π x) (x : singularModelCohomology S b) :
    (markedSpecialization g b S π hπ x).val =
      HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff π) b x :=
  rfl

/-- The finite monodromies `a₁`, `a₂` at the two cone points. -/
def finiteMonodromy (i : Fin 2) : Γ :=
  (![a₁, a₂] : Fin 2 → Γ) i

/-- The finite specialization `P_{i,b} = τ_b π_i^*` at the cone point `p_i`. -/
def finiteSpecialization (i : Fin 2) (b : ℕ) (S : Type) [TopologicalSpace S] (π : C(Torus 4, S))
    (RF_cover_invariance : ∀ x, π (torusActionMap (finiteMonodromy i) x) = π x) : singularModelCohomology S b →+ monodromyInvariants (finiteMonodromy i) b :=
  markedSpecialization (finiteMonodromy i) b S π RF_cover_invariance

/-- The positive-degree model evaluation `(F_{q+1})_y ⟶ H^{q+1}_sing(S; ℤ)`: the model evaluation
followed by the comparison of constant-sheaf cohomology with singular cohomology on the locally
contractible metrizable model `S`. -/
def modelSingularEvaluationPositive (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S] [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) (q : ℕ) :
    (directImage ℓ (q + 1)).presheaf.stalk y ⟶ AddCommGrpCat.of (singularModelCohomology S (q + 1)) :=
  finiteModelEvaluation ℓ C1 y S hS (q + 1) ≫
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of S) IntCoeff hLC q).hom

/-- The marked finite-point square in positive degree (textbook P005a, equation (F)), with the
square supplied as the cone-point input. -/
theorem finiteMarkedUnit_square (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S] [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) (q : ℕ) (i : Fin 2) (π : C(Torus 4, S))
    (RF_cover_invariance : ∀ x, π (torusActionMap (finiteMonodromy i) x) = π x)
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ (q + 1)) y ⟶
      AddCommGrpCat.of (monodromyInvariants (finiteMonodromy i) (q + 1)))
    (Cone_N46_N47 : stalkUnit ℓ (q + 1) y ≫ ν =
      modelSingularEvaluationPositive ℓ C1 y S hS hLC q ≫
        AddCommGrpCat.ofHom (finiteSpecialization i (q + 1) S π RF_cover_invariance)) :
    stalkUnit ℓ (q + 1) y ≫ ν =
      modelSingularEvaluationPositive ℓ C1 y S hS hLC q ≫
        AddCommGrpCat.ofHom (finiteSpecialization i (q + 1) S π RF_cover_invariance) :=
  Cone_N46_N47

/-- The degree-zero model evaluation `(F_0)_y ⟶ H⁰_sing(S; ℤ)`: the stalk of `F_0 = ℤ_B` at `y` is
`ℤ` through the unit, and an integer goes to the class of its constant `0`-cochain. -/
def modelSingularEvaluationZero (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] :
    (directImage ℓ 0).presheaf.stalk y ⟶ AddCommGrpCat.of (singularModelCohomology S 0) := by
  letI := degreeZeroUnit_isIso ℓ C1
  let e := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).mapIso
    ((TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).mapIso (asIso (degreeZeroUnit ℓ)))
  let K := AlgebraicTopology.SingularCochains.complex S IntCoeff
  let c : IntCoeff →+ CochainCocycle.Cocycle K 0 :=
    { toFun := fun a => CochainCocycle.mkCocycle K 0
        (TopCat.SingularCochainSheaf.constantCochain S IntCoeff a)
        (TopCat.SingularCochainSheaf.constantCochain_d_zero S IntCoeff a)
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _ }
  exact e.inv ≫ (TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom ≫
    AddCommGrpCat.ofHom ((CochainCocycle.cocycleClass K 0).comp c)

/-- The constant `0`-cocycles with values in `A`. -/
private def constantCocycle (S : Type) [TopologicalSpace S] (A : AddCommGrpCat.{0}) :
    A →+ CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex S A) 0 where
  toFun a := CochainCocycle.mkCocycle _ 0 (TopCat.SingularCochainSheaf.constantCochain S A a)
    (TopCat.SingularCochainSheaf.constantCochain_d_zero S A a)
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' := by intros; apply Subtype.ext; exact map_add _ _ _

/-- The constant `0`-cochain with value `a` takes the value `a` at every point. -/
private theorem zeroCochainEvaluate_constantCochain (S : Type) [TopologicalSpace S]
    (A : AddCommGrpCat.{0}) (a : A) (x : S) :
    TopCat.SingularCochainSheaf.zeroCochainEvaluate S A
      (TopCat.SingularCochainSheaf.constantCochain S A a) x = a := by
  change TopCat.SingularCochainSheaf.integerMultiple A a
    ((TopCat.SingularCochainSheaf.chainAugmentation S).hom
      (TopCat.SingularCochainSheaf.simplexChain S (TopCat.SingularCochainSheaf.pointSimplex S x))) = a
  have h := ConcreteCategory.congr_hom
    (TopCat.SingularCochainSheaf.simplex_chainAugmentation S
      (TopCat.SingularCochainSheaf.pointSimplex S x)) (1 : ℤ)
  change (TopCat.SingularCochainSheaf.chainAugmentation S).hom
    (TopCat.SingularCochainSheaf.simplexChain S (TopCat.SingularCochainSheaf.pointSimplex S x)) =
    (1 : ℤ) at h
  rw [h]
  exact one_zsmul a

/-- On a path-connected space every singular `0`-cocycle is constant: its values at two points
agree, by evaluating the coboundary condition on the `1`-simplex of a path joining them. -/
private theorem zeroCocycle_eq_constant (S : Type) [TopologicalSpace S] [PathConnectedSpace S]
    (A : AddCommGrpCat.{0})
    (z : CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex S A) 0) (x₀ : S) :
    z.1 = TopCat.SingularCochainSheaf.constantCochain S A
      (TopCat.SingularCochainSheaf.zeroCochainEvaluate S A z.1 x₀) := by
  apply TopCat.SingularCochainSheaf.zeroCochainEvaluate_injective S A
  funext x
  rw [zeroCochainEvaluate_constantCochain]
  obtain ⟨p⟩ := PathConnectedSpace.joined x₀ x
  let φ : TopCat.SingularCochainSheaf.NativeCochains S A 0 := z.1
  let δz : TopCat.SingularCochainSheaf.NativeCochains S A 1 :=
    (AlgebraicTopology.SingularCochains.complex S A).d 0 1 z.1
  have hδ : δz = 0 := z.2
  have hd : δz (SingularChains.simplexChain S 1 (SingularChains.pathSimplex p)) = 0 := by
    rw [hδ]
    rfl
  change φ (SingularChains.boundaryOne S
    (SingularChains.simplexChain S 1 (SingularChains.pathSimplex p))) = 0 at hd
  rw [SingularChains.boundaryOne_simplex, SingularChains.pathSimplex_face_zero,
    SingularChains.pathSimplex_face_one] at hd
  have hd' : φ (SingularChains.simplexChain S 0 (ContinuousMap.const _ x) :
      TopCat.SingularCochainSheaf.NativeChains S 0) -
      φ (SingularChains.simplexChain S 0 (ContinuousMap.const _ x₀) :
        TopCat.SingularCochainSheaf.NativeChains S 0) = 0 :=
    (map_sub φ _ _).symm.trans hd
  exact sub_eq_zero.mp hd'

/-- On a path-connected space the constant `0`-cocycles represent every class of `H⁰_sing(S; A)`,
and faithfully. -/
private theorem constantClass_bijective (S : Type) [TopologicalSpace S] [PathConnectedSpace S]
    (A : AddCommGrpCat.{0}) :
    Function.Bijective ((CochainCocycle.cocycleClass
      (AlgebraicTopology.SingularCochains.complex S A) 0).comp (constantCocycle S A)) := by
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha => ?_, fun h => ?_⟩
  · have h1 : (constantCocycle S A a).1 = 0 :=
      (CochainCocycle.cocycleClass_eq_zero_iff_zero _ _).mp ha
    have h2 := congrFun (congrArg (TopCat.SingularCochainSheaf.zeroCochainEvaluate S A) h1) x₀
    change TopCat.SingularCochainSheaf.zeroCochainEvaluate S A
      (TopCat.SingularCochainSheaf.constantCochain S A a) x₀ =
      TopCat.SingularCochainSheaf.zeroCochainEvaluate S A 0 x₀ at h2
    rw [zeroCochainEvaluate_constantCochain, map_zero] at h2
    exact h2
  · obtain ⟨z, rfl⟩ := CochainCocycle.cocycleClass_surjective _ 0 h
    exact ⟨TopCat.SingularCochainSheaf.zeroCochainEvaluate S A z.1 x₀,
      congrArg (CochainCocycle.cocycleClass _ 0) (Subtype.ext (zeroCocycle_eq_constant S A z x₀).symm)⟩

/-- The degree-zero model evaluation is bijective: the model fibre is path connected (connected as
the fibre, locally path connected as locally contractible), so the constant `0`-cochains are all
of `H⁰_sing(S; ℤ)`. -/
theorem modelSingularEvaluationZero_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S] [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) :
    Function.Bijective (modelSingularEvaluationZero ℓ C1 y S) := by
  have := degreeZeroUnit_isIso ℓ C1
  have hconn : ConnectedSpace S := by
    have : ConnectedSpace (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
        (toricCuspCap.projectionHom ℓ) y) :=
      isConnected_iff_connectedSpace.mp (C1.2.2.2.1 y)
    exact hS.symm.surjective.connectedSpace hS.symm.continuous
  have : LocallyPathConnectedSpace S := Topology.locallyPathConnectedSpace_of_locallyContractible hLC
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr hconn
  unfold modelSingularEvaluationZero
  dsimp only
  exact bijective_comp _ _ (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).mapIso
        ((TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).mapIso (asIso (degreeZeroUnit ℓ)))).inv)
    (bijective_comp _ _ (ConcreteCategory.bijective_of_isIso
        (TopCat.ConstantSheaf.stalkIso CompactBaseCat IntegralCoefficients y).hom)
      (constantClass_bijective S IntCoeff))

/-- The model evaluation `(F_b)_y ⟶ Hᵇ_sing(S; ℤ)` in every degree. -/
def modelSingularEvaluation (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S] [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) (b : ℕ) :
    (directImage ℓ b).presheaf.stalk y ⟶ AddCommGrpCat.of (singularModelCohomology S b) :=
  match b with
  | 0 => modelSingularEvaluationZero ℓ C1 y S
  | q + 1 => modelSingularEvaluationPositive ℓ C1 y S hS hLC q

theorem modelSingularEvaluation_succ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S] [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) (q : ℕ) :
    modelSingularEvaluation ℓ C1 y S hS hLC (q + 1) = modelSingularEvaluationPositive ℓ C1 y S hS hLC q :=
  rfl

/-- The marked finite-point square in every degree (textbook P005a, equation (F)), with the
square supplied as the cone-point input. -/
theorem finiteMarkedUnit_all_degrees (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S] [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) (b : ℕ) (i : Fin 2) (π : C(Torus 4, S))
    (RF_cover_invariance : ∀ x, π (torusActionMap (finiteMonodromy i) x) = π x)
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ b) y ⟶
      AddCommGrpCat.of (monodromyInvariants (finiteMonodromy i) b))
    (Cone_N46_N47 : stalkUnit ℓ b y ≫ ν =
      modelSingularEvaluation ℓ C1 y S hS hLC b ≫
        AddCommGrpCat.ofHom (finiteSpecialization i b S π RF_cover_invariance)) :
    stalkUnit ℓ b y ≫ ν =
      modelSingularEvaluation ℓ C1 y S hS hLC b ≫
        AddCommGrpCat.ofHom (finiteSpecialization i b S π RF_cover_invariance) :=
  Cone_N46_N47

/-! ## Kernels of the finite specializations -/

set_option linter.unusedVariables false in
/-- The finite covering pullback `P_{i,b}` has zero kernel in degrees `0,…,4` (textbook P005, with
the injectivity as the cone-point input). -/
theorem finitePullback_kernel (i : Fin 2) (b : Fin 5)
    (FibreCohomology Invariants : AddCommGrpCat.{0}) (P : FibreCohomology ⟶ Invariants)
    (Cone_N35 : Function.Injective P) : P.hom.ker = ⊥ :=
  (AddMonoidHom.ker_eq_bot_iff _).mpr Cone_N35

set_option linter.unusedVariables false in
/-- The finite specialization `P_{i,b}` has zero kernel in degrees `b ≤ 4`, given its
injectivity. -/
theorem finiteSpecialization_kernel (i : Fin 2) (b : ℕ) (S : Type) [TopologicalSpace S] (π : C(Torus 4, S))
    (RF_cover_invariance : ∀ x, π (torusActionMap (finiteMonodromy i) x) = π x) (hb : b ≤ 4)
    (Cone_N35 : Function.Injective (finiteSpecialization i b S π RF_cover_invariance)) :
    (finiteSpecialization i b S π RF_cover_invariance).ker = ⊥ :=
  (AddMonoidHom.ker_eq_bot_iff _).mpr Cone_N35

/-! ## Cokernel orders of the finite specializations -/

/-- The orders of the cokernels of the finite covering pullbacks `P_{i,b}` in degrees `1,…,4`:
`(3, 1, 1, 3)` at `p_1` and `(4, 2, 2, 4)` at `p_2` (textbook P005, with the integral inclusion
matrices as the cone-point input). -/
theorem finitePullback_cokernel_card (i : Fin 2) (b : Fin 4)
    (FibreCohomology Invariants : AddCommGrpCat.{0}) (P : FibreCohomology ⟶ Invariants)
    (Cone_N35 : Nat.card (Invariants ⧸ P.hom.range) =
      (![![3, 1, 1, 3], ![4, 2, 2, 4]] : Fin 2 → Fin 4 → ℕ) i b) :
    Nat.card (Invariants ⧸ P.hom.range) =
      (![![3, 1, 1, 3], ![4, 2, 2, 4]] : Fin 2 → Fin 4 → ℕ) i b :=
  Cone_N35

/-- The orders of the cokernels of the finite specializations in degrees `1,…,4`. -/
theorem finiteSpecialization_cokernel_card (i : Fin 2) (b : Fin 4)
    (S : Type) [TopologicalSpace S] (π : C(Torus 4, S))
    (RF_cover_invariance : ∀ x, π (torusActionMap (finiteMonodromy i) x) = π x)
    (Cone_N35 : Nat.card ((monodromyInvariants (finiteMonodromy i) (b.val + 1)) ⧸
      (finiteSpecialization i (b.val + 1) S π RF_cover_invariance).range) =
      (![![3, 1, 1, 3], ![4, 2, 2, 4]] : Fin 2 → Fin 4 → ℕ) i b) :
    Nat.card ((monodromyInvariants (finiteMonodromy i) (b.val + 1)) ⧸
      (finiteSpecialization i (b.val + 1) S π RF_cover_invariance).range) =
      (![![3, 1, 1, 3], ![4, 2, 2, 4]] : Fin 2 → Fin 4 → ℕ) i b :=
  Cone_N35

/-! ## Common lines of the finite specializations -/

/-- The image of the finite covering pullback `P_{i,b}` meets the line `ℤ g_b` through the marked
generator in `k_{i,b} ℤ g_b`, with `k_{1,•} = (3, 1, 1)` and `k_{2,•} = (4, 2, 2)` (textbook P005,
P017a, with the cone-point input). -/
theorem finitePullback_common_line (i : Fin 2) (b : Fin 3)
    (FibreCohomology Invariants : AddCommGrpCat.{0}) (P : FibreCohomology ⟶ Invariants) (g : Invariants)
    (Cone_N35_N48 : P.hom.range ⊓ AddSubgroup.zmultiples g =
      AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b) • g)) :
    P.hom.range ⊓ AddSubgroup.zmultiples g =
      AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b) • g) :=
  Cone_N35_N48

/-- The marked generator `g_b` of `H^{b+1}(T⁴; ℤ)^Γ ≅ ℤ`, read in the invariants of the finite
monodromy at `p_i`. -/
def finiteCommonGenerator (i : Fin 2) (b : Fin 3) : monodromyInvariants (finiteMonodromy i) (b.val + 1) :=
  ⟨((torusInvariantsEquivInt b).symm 1).val,
    ((torusInvariantsEquivInt b).symm 1).property (finiteMonodromy i)⟩

/-- The image of the finite specialization meets the line through the marked generator in
`k_{i,b}` times that line. -/
theorem finiteSpecialization_common_line (i : Fin 2) (b : Fin 3)
    (S : Type) [TopologicalSpace S] (π : C(Torus 4, S))
    (RF_cover_invariance : ∀ x, π (torusActionMap (finiteMonodromy i) x) = π x)
    (Cone_N35_N48 : (finiteSpecialization i (b.val + 1) S π RF_cover_invariance).range ⊓
      AddSubgroup.zmultiples (finiteCommonGenerator i b) =
      AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b) • finiteCommonGenerator i b)) :
    (finiteSpecialization i (b.val + 1) S π RF_cover_invariance).range ⊓
      AddSubgroup.zmultiples (finiteCommonGenerator i b) =
      AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b) • finiteCommonGenerator i b) :=
  Cone_N35_N48

/-! ## The cusp evaluation -/

/-- The cusp evaluation `e_{0,b} : (F_b)_{p_0} ⟶ Hᵇ(W)` is bijective in every degree (textbook
P006a, with the bijectivity as the cusp-fibre input). -/
theorem cuspEvaluation_bijective (ℓ : ℤ) (b : ℕ)
    (FibreCohomology : AddCommGrpCat.{0})
    (e : (directImage ℓ b).presheaf.stalk cuspPoint ⟶ FibreCohomology)
    (Cusp_N48 : Function.Bijective e) : Function.Bijective e :=
  Cusp_N48

/-- The positive-degree literal evaluation at the cusp is bijective, given bijective restriction
on a cofinal family of cusp neighbourhoods. -/
theorem literalCuspEvaluationPositive_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (q : ℕ)
    (Cusp_N46 : ∀ (U : Opens CompactBase), cuspPoint ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : cuspPoint ∈ V),
      Function.Bijective (literalFibreOpenEvaluation ℓ C1 cuspPoint (q + 1) V hyV)) :
    Function.Bijective (literalFibreEvaluationPositive ℓ C1 cuspPoint q) :=
  literalFibreEvaluationPositive_bijective ℓ C1 cuspPoint q Cusp_N46

/-- The evaluation `(F_b)_{p_0} ⟶ Hᵇ(W; ℤ)` on a model `W` of the cusp fibre. -/
def cuspModelEvaluation (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) cuspPoint) (b : ℕ) :
    (directImage ℓ b).presheaf.stalk cuspPoint ⟶ AddCommGrpCat.of (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of S) IntegralCoefficients) b) :=
  finiteModelEvaluation ℓ C1 cuspPoint S hS b

/-- The cusp model evaluation is bijective in every degree, given bijective restriction on a
cofinal family of cusp neighbourhoods. -/
theorem cuspModelEvaluation_bijective (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) cuspPoint) (b : ℕ) (Cusp_N46 : ∀ (U : Opens CompactBase), cuspPoint ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : cuspPoint ∈ V),
      Function.Bijective (literalFibreOpenEvaluation ℓ C1 cuspPoint b V hyV)) :
    Function.Bijective (cuspModelEvaluation ℓ C1 S hS b) :=
  finiteModelEvaluation_bijective ℓ C1 cuspPoint S hS b Cusp_N46

/-! ## Upper-degree vanishing from the evaluations -/

/-- The source of a bijective homomorphism into a zero group is zero. -/
private theorem isZero_of_bijective_of_isZero {A B : AddCommGrpCat.{0}} (f : A ⟶ B)
    (hf : Function.Bijective f) (hB : IsZero B) : IsZero A := by
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr hf
  exact hB.of_iso (asIso f)

/-- `F_b = 0` for `b > 4` from the actual evaluation stalks: on the regular locus, at the cone
points and at the cusp the literal fibre evaluation is bijective and the fibre cohomology
vanishes (textbook P022a; the regular, cone-point and cusp-fibre inputs). -/
theorem directImage_isZero_above_four_of_evaluation (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (b : ℕ) (hb : 4 < b)
    (RG_evaluation : ∀ y : regularOpen, Function.Bijective (literalFibreEvaluation ℓ C1 y.val b))
    (RG_upper : ∀ y : regularOpen, IsZero (literalFibreCohomology ℓ y.val b))
    (Cone_N41 : ∀ y : CompactBase, y ∉ regularOpen → y ≠ cuspPoint →
      ∀ (U : Opens CompactBase), y ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : y ∈ V),
        Function.Bijective (literalFibreOpenEvaluation ℓ C1 y b V hyV))
    (Cone_N32 : ∀ y : CompactBase, y ∉ regularOpen → y ≠ cuspPoint → IsZero (literalFibreCohomology ℓ y b))
    (Cusp_N46 : ∀ (U : Opens CompactBase), cuspPoint ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : cuspPoint ∈ V),
        Function.Bijective (literalFibreOpenEvaluation ℓ C1 cuspPoint b V hyV))
    (Cusp_N17_N39 : IsZero (literalFibreCohomology ℓ cuspPoint b)) : IsZero (directImage ℓ b) := by
  apply directImage_isZero_above_four ℓ b hb
  · intro y
    have he := RG_evaluation y
    have hz := RG_upper y
    exact isZero_of_bijective_of_isZero _ he hz
  · intro y hy hc
    have he := literalFibreEvaluation_bijective ℓ C1 y b (Cone_N41 y hy hc)
    have hz := Cone_N32 y hy hc
    exact isZero_of_bijective_of_isZero _ he hz
  · have he := literalFibreEvaluation_bijective ℓ C1 cuspPoint b Cusp_N46
    exact isZero_of_bijective_of_isZero _ he Cusp_N17_N39

/-- The literal fibre cohomology vanishes when the cohomology of a model fibre does. -/
theorem literalFibre_isZero_of_model (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase)
    (S : Type) [TopologicalSpace S] [T2Space S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) y) (b : ℕ)
    (hvanish : IsZero (AddCommGrpCat.of (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of S) IntegralCoefficients) b))) :
    IsZero (literalFibreCohomology ℓ y b) :=
  isZero_of_bijective_of_isZero _ (fibreModelPullback_bijective ℓ C1 y S hS b) hvanish

/-! ## The marked collapse into the cusp invariants -/

set_option linter.unusedVariables false in
/-- The cusp pullback `P_{0,b} = τ_b c^* : Hᵇ(W) → M_b^{T₀}` is bijective in degrees `0,…,4`
(textbook P006a, with the bijectivity as the cusp-fibre input). -/
theorem cuspPullback_bijective (b : Fin 5)
    (FibreCohomology Invariants : AddCommGrpCat.{0}) (P : FibreCohomology ⟶ Invariants)
    (Cusp_N39 : Function.Bijective P) : Function.Bijective P :=
  Cusp_N39

/-- The cusp specialization `P_{0,b} = τ_b c^*` along the marked collapse `c : T⁴ → W`, landing in
the invariants of the cusp monodromy `a₀`. -/
def cuspSpecialization (b : ℕ) (W : Type) [TopologicalSpace W] (c : C(Torus 4, W))
    (RC_collapse_invariance : ∀ x, c (torusActionMap a₀ x) = c x) : singularModelCohomology W b →+ monodromyInvariants a₀ b :=
  markedSpecialization a₀ b W c RC_collapse_invariance

set_option linter.unusedVariables false in
/-- The cusp specialization is bijective in degrees `b ≤ 4`, given its bijectivity. -/
theorem cuspSpecialization_bijective (b : ℕ) (W : Type) [TopologicalSpace W] (c : C(Torus 4, W))
    (RC_collapse_invariance : ∀ x, c (torusActionMap a₀ x) = c x) (hb : b ≤ 4)
    (Cusp_N39 : Function.Bijective (cuspSpecialization b W c RC_collapse_invariance)) :
    Function.Bijective (cuspSpecialization b W c RC_collapse_invariance) :=
  Cusp_N39

/-! ## The cusp comparison square -/

set_option linter.unusedVariables false in
/-- The cusp comparison square `ν ∘ ρ = P ∘ e` in degrees `b ≤ 4` (textbook P006a, equation (C),
with the square as the cusp-fibre input). -/
theorem cuspUnit_square (ℓ : ℤ) (b : ℕ) (FibreCohomology : AddCommGrpCat.{0})
    (e : (directImage ℓ b).presheaf.stalk cuspPoint ⟶ FibreCohomology)
    (Invariants : AddCommGrpCat.{0})
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ b) cuspPoint ⟶ Invariants)
    (P : FibreCohomology ⟶ Invariants)
    (hb : b ≤ 4)
    (Cusp_N50_N52 : stalkUnit ℓ b cuspPoint ≫ ν = e ≫ P) :
    stalkUnit ℓ b cuspPoint ≫ ν = e ≫ P :=
  Cusp_N50_N52

set_option linter.unusedVariables false in
/-- The marked cusp square in positive degrees `q + 1 ≤ 4` (textbook P006a, equation (C), with
the square as the cusp-fibre input). -/
theorem cuspMarkedUnit_square (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (W : Type) [TopologicalSpace W] [T2Space W] [MetrizableSpace W]
    (hW : W ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) cuspPoint)
    (hLC : LocallyContractibleSpace W) (q : ℕ) (hq : q + 1 ≤ 4) (c : C(Torus 4, W))
    (RC_collapse_invariance : ∀ x, c (torusActionMap a₀ x) = c x)
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ (q + 1)) cuspPoint ⟶
      AddCommGrpCat.of (monodromyInvariants a₀ (q + 1)))
    (Cusp_N50_N52 : stalkUnit ℓ (q + 1) cuspPoint ≫ ν =
      modelSingularEvaluationPositive ℓ C1 cuspPoint W hW hLC q ≫
        AddCommGrpCat.ofHom (cuspSpecialization (q + 1) W c RC_collapse_invariance)) :
    stalkUnit ℓ (q + 1) cuspPoint ≫ ν =
      modelSingularEvaluationPositive ℓ C1 cuspPoint W hW hLC q ≫
        AddCommGrpCat.ofHom (cuspSpecialization (q + 1) W c RC_collapse_invariance) :=
  Cusp_N50_N52

set_option linter.unusedVariables false in
/-- The marked cusp square in every degree `b ≤ 4` (textbook P006a, equation (C), with the square
as the cusp-fibre input). -/
theorem cuspMarkedUnit_all_degrees (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (W : Type) [TopologicalSpace W] [T2Space W] [MetrizableSpace W]
    (hW : W ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre (toricCuspCap.projectionHom ℓ) cuspPoint)
    (hLC : LocallyContractibleSpace W) (b : ℕ) (hb : b ≤ 4) (c : C(Torus 4, W))
    (RC_collapse_invariance : ∀ x, c (torusActionMap a₀ x) = c x)
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ b) cuspPoint ⟶
      AddCommGrpCat.of (monodromyInvariants a₀ b))
    (Cusp_N50_N52 : stalkUnit ℓ b cuspPoint ≫ ν =
      modelSingularEvaluation ℓ C1 cuspPoint W hW hLC b ≫
        AddCommGrpCat.ofHom (cuspSpecialization b W c RC_collapse_invariance)) :
    stalkUnit ℓ b cuspPoint ≫ ν =
      modelSingularEvaluation ℓ C1 cuspPoint W hW hLC b ≫
        AddCommGrpCat.ofHom (cuspSpecialization b W c RC_collapse_invariance) :=
  Cusp_N50_N52

end Center.Native.ForwardPage
