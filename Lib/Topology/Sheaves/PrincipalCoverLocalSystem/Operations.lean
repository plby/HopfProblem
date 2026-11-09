/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module
public import Lib.LinearAlgebra.TensorProduct.RightComplexification
public import Mathlib
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.DeckTranslate
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Restriction
public import Lib.Topology.Sheaves.SheafificationLocal

/-!
# Operations on principal-cover local systems

For a principal `G`-cover `p : E → B` the associated local system of a `G`-module `M` has as
sections over `U` the equivariant locally constant functions on `p⁻¹(U)`. An equivariant
additive map of coefficients induces a morphism of local systems by composition; for an invariant
subgroup `A ≤ M` this gives the inclusion of the local system of `A` and the projection onto that of
`M/A`, which is the cokernel of the inclusion. A section of the cover over `U` trivializes the
local system there, and a lift `e` of a point identifies the stalk with `M`; changing the lift by
`g` acts by `g`, and transport around a loop acts by the inverse deck monodromy. The dual of a
representation, its complexification, the dual of the complexification and the endomorphisms
give local systems; tensor products of sections, sheafified, recover them: the evaluation pairing
of the dual with the system lands in the constant sheaf, tensoring with the constant sheaf `ℂ`
complexifies, and the complex tensor product of the system with its dual is the system of
endomorphisms.
-/

@[expose] public section
noncomputable section
set_option warn.classDefReducibility false
open Set Function Topology Manifold
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius
universe u v w t

namespace PrincipalCoverLocalSystem
open CategoryTheory Opposite TopologicalSpace

/-- The local system associated with the cover and the coefficients `M`. -/
abbrev associatedSheaf {G : Type v} {E B M : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [DistribMulAction G M] (p : E → B) (hp : IsQuotientCoveringMap p G) :=
  sheaf (M := M) p hp

theorem associatedSheaf_restriction {G : Type v} {E B M : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [DistribMulAction G M] (p : E → B) (hp : IsQuotientCoveringMap p G)
    {U V : Opens B} (h : U ≤ V) (s : equivariantSections (M := M) p hp V)
    (e : LiftedOpen p U) :
    (restrict p hp h s).val e = s.val ⟨e.val,h e.property⟩ := rfl

/-- Composition of sections with an equivariant map of coefficients. -/
def coefficientSections {G : Type v} {E B M N : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (p : E → B) (hp : IsQuotientCoveringMap p G) (a : M →+ N)
    (ha : ∀ g : G, ∀ m : M, a (g • m) = g • a m) (U : Opens B) :
    equivariantSections (M := M) p hp U →+ equivariantSections (M := N) p hp U where
  toFun s := ⟨LocallyConstant.map a s.val, fun g e => by
    change a (s.val (liftedAction p hp U g e)) = g • a (s.val e)
    rw [s.property g e, ha]⟩
  map_zero' := Subtype.ext (LocallyConstant.ext fun _ => map_zero a)
  map_add' s t := Subtype.ext (LocallyConstant.ext fun _ => map_add a _ _)

/-- The morphism of local systems induced by an equivariant map of coefficients. -/
def coefficientHom {G : Type v} {E B M N : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (p : E → B) (hp : IsQuotientCoveringMap p G) (a : M →+ N)
    (ha : ∀ g : G, ∀ m : M, a (g • m) = g • a m) :
    associatedSheaf (M := M) p hp ⟶ associatedSheaf (M := N) p hp :=
  ObjectProperty.homMk
    { app := fun U => AddCommGrpCat.ofHom (coefficientSections p hp a ha (unop U))
      naturality := fun _ _ _ => rfl }

theorem coefficientHom_apply {G : Type v} {E B M N : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (p : E → B) (hp : IsQuotientCoveringMap p G) (a : M →+ N)
    (ha : ∀ g : G, ∀ m : M, a (g • m) = g • a m)
    (U : Opens B) (s : equivariantSections (M := M) p hp U) (e : LiftedOpen p U) :
    (((coefficientHom p hp a ha).hom.app (op U) s).val e) = a (s.val e) := rfl

theorem coefficientHom_restriction {G : Type v} {E B M N : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (p : E → B) (hp : IsQuotientCoveringMap p G) (a : M →+ N)
    (ha : ∀ g : G, ∀ m : M, a (g • m) = g • a m)
    {U V : Opens B} (h : U ≤ V) (s : equivariantSections (M := M) p hp V) :
    restrict (M := N) p hp h ((coefficientHom p hp a ha).hom.app (op V) s) =
      (coefficientHom p hp a ha).hom.app (op U) (restrict (M := M) p hp h s) := rfl

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- The deck action on an invariant subgroup. -/
def subgroupAction {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) : DistribMulAction G A where
  smul g x := ⟨g • x.val,hA g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

/-- The inclusion of the local system of an invariant subgroup. -/
def subgroupInclusion {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    letI := subgroupAction A hA
    associatedSheaf (M := A) p hp ⟶ associatedSheaf (M := M) p hp :=
  letI := subgroupAction A hA
  coefficientHom p hp A.subtype (fun _ _ => rfl)

theorem subgroupInclusion_value {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    letI := subgroupAction A hA
    ∀ U (s : equivariantSections (M := A) p hp U) (e : LiftedOpen p U),
      (((subgroupInclusion p hp A hA).hom.app (op U) s).val e) = (s.val e).val :=
  fun _ _ _ => rfl

/-- The deck action on the quotient by an invariant subgroup. -/
def quotientAction {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) : DistribMulAction G (M ⧸ A) where
  smul g := QuotientAddGroup.map A A (DistribSMul.toAddMonoidHom M g) (fun x hx => hA g x hx)
  one_smul x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg QuotientAddGroup.mk (one_smul G x)
  mul_smul g h x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg QuotientAddGroup.mk (mul_smul g h x)
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y

theorem quotientAction_value {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    letI := quotientAction A hA
    ∀ (g : G) (x : M), g • (QuotientAddGroup.mk x : M ⧸ A) = QuotientAddGroup.mk (g • x) :=
  fun _ _ => rfl

/-- The projection onto the local system of the quotient. -/
def quotientHom {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    letI := quotientAction A hA
    associatedSheaf (M := M) p hp ⟶ associatedSheaf (M := M ⧸ A) p hp :=
  letI := quotientAction A hA
  coefficientHom p hp (QuotientAddGroup.mk' A) (fun _ _ => rfl)

theorem quotientHom_value {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    letI := quotientAction A hA
    ∀ U (s : equivariantSections (M := M) p hp U) (e : LiftedOpen p U),
      (((quotientHom p hp A hA).hom.app (op U) s).val e) = QuotientAddGroup.mk (s.val e) :=
  fun _ _ _ => rfl

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- The deck coordinate of a point over `U` relative to a section over `U`. -/
def localCoordinate (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) (e : LiftedOpen p U) : G :=
  letI := restrictedMulAction p hp U
  sectionCoordinate (restrictedProjection p U) (restrictedProjection_isQuotientCoveringMap p hp U)
    (restrictedCoverSection p U σ hσ) (restrictedProjection_restrictedCoverSection p U σ hσ) e

theorem localCoordinate_smul_section (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) (e : LiftedOpen p U) :
    localCoordinate p hp U σ hσ e • σ ⟨p e.val, e.property⟩ = e.val := by
  let := restrictedMulAction p hp U
  exact congrArg Subtype.val (sectionCoordinate_smul_section (restrictedProjection p U)
    (restrictedProjection_isQuotientCoveringMap p hp U) (restrictedCoverSection p U σ hσ)
    (restrictedProjection_restrictedCoverSection p U σ hσ) e)

theorem localCoordinate_smul (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) (g : G) (e : LiftedOpen p U) :
    localCoordinate p hp U σ hσ (liftedAction p hp U g e) = g * localCoordinate p hp U σ hσ e := by
  let := restrictedMulAction p hp U
  exact sectionCoordinate_smul (restrictedProjection p U)
    (restrictedProjection_isQuotientCoveringMap p hp U) (restrictedCoverSection p U σ hσ)
    (restrictedProjection_restrictedCoverSection p U σ hσ) g e

theorem localCoordinate_isLocallyConstant (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) :
    IsLocallyConstant (localCoordinate p hp U σ hσ) := by
  let := restrictedMulAction p hp U
  exact sectionCoordinate_isLocallyConstant (restrictedProjection p U)
    (restrictedProjection_isQuotientCoveringMap p hp U) (restrictedCoverSection p U σ hσ)
    (restrictedProjection_restrictedCoverSection p U σ hσ)

theorem localCoordinate_section (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) (x : U) :
    localCoordinate p hp U σ hσ ⟨σ x, by rw [hσ]; exact x.property⟩ = 1 := by
  have h := localCoordinate_smul_section p hp U σ hσ ⟨σ x, by rw [hσ]; exact x.property⟩
  have hx : (⟨p (σ x), by rw [hσ]; exact x.property⟩ : U) = x := Subtype.ext (hσ x)
  rw [hx] at h
  have h1 := (hp.fiberEquivGroup_eq_iff (⟨σ x, rfl⟩ : p ⁻¹' {p (σ x)}) ⟨σ x, rfl⟩
    (localCoordinate p hp U σ hσ ⟨σ x, by rw [hσ]; exact x.property⟩)).2 h.symm
  rw [hp.fiberEquivGroup_self] at h1
  exact h1.symm

/-- A section of the cover over `U` trivializes the local system over `U`. -/
def sectionTrivialization {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) :
    (TopCat.Sheaf.OpenRestriction.restriction (X := TopCat.of B) U).obj (associatedSheaf (M := M) p hp) ≅
      TopCat.ConstantSheaf.sheaf (TopCat.of U) (AddCommGrpCat.of M) :=
  (constantSheafRestrictionIsoOfSection (M := M) p hp U σ hσ).symm

theorem section_mem_lifted (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) (x : V) : p (σ ⟨x.val,hVU x.property⟩) ∈ V := by
  rw [hσ]; exact x.property

/-- The value of a section along the section of the cover. -/
def sectionTrivializationForward {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) (s : equivariantSections (M := M) p hp V) : LocallyConstant V M :=
  ⟨fun x => s.val ⟨σ ⟨x.val,hVU x.property⟩, section_mem_lifted p U σ hσ V hVU x⟩,
    s.val.isLocallyConstant.comp_continuous
      ((σ.continuous.comp ((continuous_subtype_val).subtype_mk _)).subtype_mk _)⟩

theorem sectionTrivializationForward_apply {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) (s : equivariantSections (M := M) p hp V) (x : V) :
    sectionTrivializationForward p hp U σ hσ V hVU s x =
      s.val ⟨σ ⟨x.val,hVU x.property⟩, section_mem_lifted p U σ hσ V hVU x⟩ := rfl

omit [TopologicalSpace E] in
theorem lifted_mem_U (U : Opens B) (V : Opens B) (hVU : V ≤ U) (e : LiftedOpen p V) : p e.val ∈ U :=
  hVU e.property

/-- The equivariant section with given values along the section of the cover. -/
def sectionTrivializationInverse {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) (c : LocallyConstant V M) : equivariantSections (M := M) p hp V :=
  ⟨⟨fun e => localCoordinate p hp U σ hσ ⟨e.val, lifted_mem_U p U V hVU e⟩ • c ⟨p e.val, e.property⟩,
    ((localCoordinate_isLocallyConstant p hp U σ hσ).comp_continuous
      (continuous_subtype_val.subtype_mk _)).comp₂
      (c.isLocallyConstant.comp_continuous ((hp.continuous.comp continuous_subtype_val).subtype_mk _))
      (fun g m => g • m)⟩, fun g e => by
    show localCoordinate p hp U σ hσ ⟨(liftedAction p hp V g e).val, lifted_mem_U p U V hVU _⟩ •
        c ⟨p (liftedAction p hp V g e).val, (liftedAction p hp V g e).property⟩ =
      g • (localCoordinate p hp U σ hσ ⟨e.val, lifted_mem_U p U V hVU e⟩ • c ⟨p e.val, e.property⟩)
    have h1 : localCoordinate p hp U σ hσ ⟨(liftedAction p hp V g e).val, lifted_mem_U p U V hVU _⟩ =
        g * localCoordinate p hp U σ hσ ⟨e.val, lifted_mem_U p U V hVU e⟩ :=
      localCoordinate_smul p hp U σ hσ g ⟨e.val, lifted_mem_U p U V hVU e⟩
    have h2 : (⟨p (liftedAction p hp V g e).val, (liftedAction p hp V g e).property⟩ : V) =
        ⟨p e.val, e.property⟩ := Subtype.ext (hp.map_smul g)
    rw [h1, mul_smul, h2]⟩

theorem sectionTrivializationInverse_apply {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) (c : LocallyConstant V M) (e : LiftedOpen p V) :
    (sectionTrivializationInverse p hp U σ hσ V hVU c).val e =
      localCoordinate p hp U σ hσ ⟨e.val, lifted_mem_U p U V hVU e⟩ • c ⟨p e.val, e.property⟩ := rfl

/-- The values of sections over `V ⊆ U` along a section of the cover over `U`. -/
def sectionTrivializationValues {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) : equivariantSections (M := M) p hp V ≃+ LocallyConstant V M where
  toFun := sectionTrivializationForward p hp U σ hσ V hVU
  invFun := sectionTrivializationInverse p hp U σ hσ V hVU
  left_inv s := by
    apply Subtype.ext
    refine LocallyConstant.ext fun e => ?_
    rw [sectionTrivializationInverse_apply, sectionTrivializationForward_apply]
    rw [← s.property]
    congr 1
    apply Subtype.ext
    exact localCoordinate_smul_section p hp U σ hσ ⟨e.val, lifted_mem_U p U V hVU e⟩
  right_inv c := by
    refine LocallyConstant.ext fun x => ?_
    rw [sectionTrivializationForward_apply, sectionTrivializationInverse_apply]
    have h1 := localCoordinate_section p hp U σ hσ ⟨x.val, hVU x.property⟩
    rw [h1, one_smul]
    congr 1
    exact Subtype.ext (hσ _)
  map_add' s t := rfl

theorem sectionTrivializationValues_spec {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens B) (hVU : V ≤ U) :
    (∀ s x, sectionTrivializationValues (M := M) p hp U σ hσ V hVU s x =
      s.val ⟨σ ⟨x.val,hVU x.property⟩,section_mem_lifted p U σ hσ V hVU x⟩) ∧
    ∀ t (x : V) (g : G), ((sectionTrivializationValues (M := M) p hp U σ hσ V hVU).symm t).val
      ⟨g • σ ⟨x.val,hVU x.property⟩,by rw [hp.map_smul]; exact section_mem_lifted p U σ hσ V hVU x⟩ = g • t x := by
  refine ⟨fun _ _ => rfl, fun c x g => ?_⟩
  show (sectionTrivializationInverse p hp U σ hσ V hVU c).val _ = _
  rw [sectionTrivializationInverse_apply]
  have h1 := localCoordinate_smul p hp U σ hσ g ⟨σ ⟨x.val, hVU x.property⟩, by rw [hσ]; exact hVU x.property⟩
  have h2 := localCoordinate_section p hp U σ hσ ⟨x.val, hVU x.property⟩
  have h3 : localCoordinate p hp U σ hσ ⟨g • σ ⟨x.val, hVU x.property⟩, by
      rw [hp.map_smul, hσ]; exact hVU x.property⟩ = g := by
    rw [show (⟨g • σ ⟨x.val, hVU x.property⟩, _⟩ : LiftedOpen p U) =
      liftedAction p hp U g ⟨σ ⟨x.val, hVU x.property⟩, by rw [hσ]; exact hVU x.property⟩ from rfl, h1, h2, mul_one]
  rw [h3]
  congr 2
  apply Subtype.ext
  show p (g • σ ⟨x.val, hVU x.property⟩) = x.val
  rw [hp.map_smul, hσ]

theorem section_mem_image (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) (V : Opens U) (x : V) :
    p (σ x.val) ∈ (TopCat.Sheaf.OpenRestriction.openImage (X := TopCat.of B) U).obj V :=
  ⟨x.val, x.property, (hσ x.val).symm⟩

theorem sectionTrivialization_value {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val)
    (V : Opens U)
    (s : ((TopCat.Sheaf.OpenRestriction.restriction (X := TopCat.of B) U).obj (associatedSheaf (M := M) p hp)).presheaf.obj (op V))
    (x : V) :
    TopCat.ConstantSheaf.sectionValue (X := TopCat.of U) (A := AddCommGrpCat.of M) V
      ((sectionTrivialization (M := M) p hp U σ hσ).hom.hom.app (op V) s) x =
        s.val ⟨σ x.val,section_mem_image p U σ hσ V x⟩ := by
  set Φ := constantSheafRestrictionIsoOfSection (M := M) p hp U σ hσ
  set c := (sectionTrivialization (M := M) p hp U σ hσ).hom.hom.app (op V) s
  have hs : Φ.hom.hom.app (op V) c = s :=
    congrArg (fun f => (f.hom.app (op V)) s) Φ.inv_hom_id
  rw [← hs]
  have hmem : (⟨p (σ x.val), (restrictedCoverSection p U σ hσ x.val).property⟩ : U) ∈ V := by
    have : (⟨p (σ x.val), (restrictedCoverSection p U σ hσ x.val).property⟩ : U) = x.val := Subtype.ext (hσ _)
    rw [this]; exact x.property
  have key : (Φ.hom.hom.app (op V) c).val ⟨σ x.val, section_mem_image p U σ hσ V x⟩ =
      localCoordinate p hp U σ hσ ⟨σ x.val, (restrictedCoverSection p U σ hσ x.val).property⟩ •
        TopCat.ConstantSheaf.sectionValue (X := TopCat.of U) (A := AddCommGrpCat.of M) V c
          ⟨⟨p (σ x.val), (restrictedCoverSection p U σ hσ x.val).property⟩, hmem⟩ := rfl
  rw [key, localCoordinate_section, one_smul]
  congr 1
  exact Subtype.ext (Subtype.ext (hσ _)).symm

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory Opposite TopologicalSpace

/-- A lift identifies the stalk of the local system with the coefficients. -/
def associatedStalkEvaluation {G : Type v} {E B M : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [DistribMulAction G M] (p : E → B) (hp : IsQuotientCoveringMap p G) (e : E) :
    (associatedSheaf (M := M) p hp).presheaf.stalk (p e) ≅ AddCommGrpCat.of M :=
  stalkIsoCoefficientAtLift p hp e

theorem associatedStalkEvaluation_germ {G : Type v} {E B M : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [DistribMulAction G M] (p : E → B) (hp : IsQuotientCoveringMap p G)
    (e : E) (U : Opens B) (he : p e ∈ U) (s : equivariantSections (M := M) p hp U) :
    (associatedStalkEvaluation (M := M) p hp e).hom
      ((associatedSheaf (M := M) p hp).presheaf.germ U (p e) he s) = s.val ⟨e,he⟩ :=
  stalkEvaluation_germ p hp e U he s

theorem germ_eqToHom {B : Type u} [TopologicalSpace B] (F : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of B))
    {x y : B} (h : x = y) (U : Opens B) (hx : x ∈ U) (s : F.obj (op U)) :
    (eqToHom (congrArg F.stalk h)) (F.germ U x hx s) = F.germ U y (h ▸ hx) s := by
  subst h; rfl

theorem associatedStalkEvaluation_translate {G : Type v} {E B M : Type u}
    [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    [AddCommGroup M] [DistribMulAction G M] (p : E → B) (hp : IsQuotientCoveringMap p G)
    (e : E) (g : G) (s : (associatedSheaf (M := M) p hp).presheaf.stalk (p (g • e))) :
    (associatedStalkEvaluation (M := M) p hp (g • e)).hom s =
      g • (associatedStalkEvaluation (M := M) p hp e).hom
        (eqToHom (congrArg ((associatedSheaf (M := M) p hp).presheaf.stalk) (hp.map_smul g)) s) := by
  obtain ⟨U, hU, t, rfl⟩ := (associatedSheaf (M := M) p hp).presheaf.exists_germ_eq s
  rw [germ_eqToHom _ (hp.map_smul g)]
  refine (associatedStalkEvaluation_germ p hp (g • e) U hU t).trans ?_
  refine Eq.trans ?_ (congrArg (g • ·) (associatedStalkEvaluation_germ p hp e U _ t)).symm
  exact t.property g ⟨e, _⟩

/-- The dual representation `λ ↦ λ ∘ ρ(g)⁻¹`. -/
def dualRepresentation {G : Type v} [Group G] {U : Type u} [AddCommGroup U]
    [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U)) : G →* (Module.Dual ℤ U ≃ₗ[ℤ] Module.Dual ℤ U) where
  toFun g := (ρ g).symm.dualMap
  map_one' := by
    ext l x
    simp only [map_one, LinearEquiv.dualMap_apply]
    rfl
  map_mul' g h := by
    ext l x
    simp only [map_mul, LinearEquiv.dualMap_apply]
    rfl

theorem dualRepresentation_apply {G : Type v} [Group G] {U : Type u} [AddCommGroup U]
    [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U)) (g : G) (l : Module.Dual ℤ U) (x : U) :
    dualRepresentation ρ g l x = l ((ρ g).symm x) := rfl

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- The deck action through a representation. -/
def representationAction {R M : Type} [Semiring R] [AddCommGroup M] [Module R M]
    (ρ : G →* (M ≃ₗ[R] M)) : DistribMulAction G M where
  smul g m := ρ g m
  one_smul m := by show ρ 1 m = m; rw [map_one]; rfl
  mul_smul g h m := by show ρ (g * h) m = ρ g (ρ h m); rw [map_mul]; rfl
  smul_zero g := map_zero (ρ g)
  smul_add g m m' := map_add (ρ g) m m'

/-- The local system of a representation. -/
def representationSheaf {R M : Type} [Semiring R] [AddCommGroup M] [Module R M]
    (ρ : G →* (M ≃ₗ[R] M)) : TopCat.Sheaf AddCommGrpCat (TopCat.of B) :=
  letI := representationAction ρ
  associatedSheaf (M := M) p hp

/-- The presheaf of tensor products of sections. -/
def tensorPresheaf (A D : TopCat.Sheaf AddCommGrpCat (TopCat.of B)) : TopCat.Presheaf AddCommGrpCat (TopCat.of B) where
  obj U := AddCommGrpCat.of (A.presheaf.obj U ⊗[ℤ] D.presheaf.obj U)
  map h := AddCommGrpCat.ofHom (TensorProduct.map (A.presheaf.map h).hom.toIntLinearMap (D.presheaf.map h).hom.toIntLinearMap).toAddMonoidHom
  map_id U := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a d => simp
    | add x y hx hy =>
      rw [AddCommGrpCat.hom_ofHom] at *
      simp only [map_add, hx, hy]
  map_comp f g := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a d => simp
    | add x y hx hy =>
      simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp] at *
      simp only [map_add, hx, hy]

/-- The sheaf of tensor products of sections. -/
def tensorSheaf (A D : TopCat.Sheaf AddCommGrpCat (TopCat.of B)) : TopCat.Sheaf AddCommGrpCat (TopCat.of B) :=
  TopCat.SheafificationLocal.sheaf (tensorPresheaf A D)

/-- The tensor product of two sections. -/
def tensorSection (A D : TopCat.Sheaf AddCommGrpCat (TopCat.of B)) (U : Opens B)
    (s : A.presheaf.obj (op U)) (t : D.presheaf.obj (op U)) : (tensorSheaf A D).presheaf.obj (op U) :=
  (TopCat.SheafificationLocal.unit (tensorPresheaf A D)).app (op U) (s ⊗ₜ[ℤ] t)

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- The right complexification. -/
abbrev RightComplex (U : Type) [AddCommGroup U] [Module ℤ U] := U ⊗[ℤ] ℂ

/-- The complex structure of the right complexification. -/
abbrev rightComplexModule (U : Type) [AddCommGroup U] [Module ℤ U] : Module ℂ (U ⊗[ℤ] ℂ) :=
  letI : Module ℤ (U ⊗[ℤ] ℂ) := TensorProduct.instModule
  letI : Module ℤ (ℂ ⊗[ℤ] U) := TensorProduct.instModule
  (TensorProduct.comm ℤ U ℂ).toAddEquiv.module ℂ

attribute [instance] rightComplexModule

/-- The complexified automorphism `u ⊗ z ↦ e u ⊗ z`. -/
def complexifiedEquiv {U : Type} [AddCommGroup U] [Module ℤ U] (f : U ≃ₗ[ℤ] U) :
    RightComplex U ≃ₗ[ℂ] RightComplex U :=
  (RightComplexification.toLeft U).trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) f).trans (RightComplexification.toLeft U).symm)

theorem complexifiedEquiv_tmul {U : Type} [AddCommGroup U] [Module ℤ U] (f : U ≃ₗ[ℤ] U) (u : U) (z : ℂ) :
    complexifiedEquiv f (u ⊗ₜ[ℤ] z) = f u ⊗ₜ[ℤ] z := rfl

theorem complexifiedEquiv_ext {U : Type} [AddCommGroup U] [Module ℤ U] {f g : RightComplex U ≃ₗ[ℂ] RightComplex U}
    (h : ∀ u z, f (u ⊗ₜ[ℤ] z) = g (u ⊗ₜ[ℤ] z)) : f = g := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u z => exact h u z
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The complexified representation. -/
def complexifiedRepresentation {U : Type} [AddCommGroup U] [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U)) :
    G →* (RightComplex U ≃ₗ[ℂ] RightComplex U) where
  toFun g := complexifiedEquiv (ρ g)
  map_one' := complexifiedEquiv_ext fun u z => by
    rw [complexifiedEquiv_tmul, map_one]; rfl
  map_mul' g h := complexifiedEquiv_ext fun u z => by
    rw [complexifiedEquiv_tmul, map_mul]; rfl

theorem complexifiedRepresentation_value {U : Type} [AddCommGroup U] [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U)) (g : G) (u : U) (z : ℂ) :
    complexifiedRepresentation ρ g (u ⊗ₜ[ℤ] z) = ρ g u ⊗ₜ[ℤ] z := rfl

/-- The complex dual representation `λ ↦ λ ∘ ρ(g)⁻¹`. -/
def complexDualRepresentation {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) :
    G →* (Module.Dual ℂ S ≃ₗ[ℂ] Module.Dual ℂ S) where
  toFun g := (ρ g).symm.dualMap
  map_one' := by
    ext l x
    simp only [map_one, LinearEquiv.dualMap_apply]
    rfl
  map_mul' g h := by
    ext l x
    simp only [map_mul, LinearEquiv.dualMap_apply]
    rfl

theorem complexDualRepresentation_value {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) (g : G)
    (l : Module.Dual ℂ S) (s : S) :
    complexDualRepresentation ρ g l s = l ((ρ g).symm s) := rfl

/-- The extension of integral duals to complex duals. -/
def extendedDualEquiv {U : Type} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U] :
    RightComplex (Module.Dual ℤ U) ≃ₗ[ℂ] Module.Dual ℂ (RightComplex U) := RightComplexification.dualExtension

theorem extendedDualEquiv_value {U : Type} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U]
    (l : Module.Dual ℤ U) (u : U) (z w : ℂ) : extendedDualEquiv (l ⊗ₜ[ℤ] z) (u ⊗ₜ[ℤ] w) = z*w*(l u : ℂ) :=
  RightComplexification.dualExtension_tmul l u z w

/-- The conjugation representation on endomorphisms. -/
def endRepresentation {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) :
    G →* (Module.End ℂ S ≃ₗ[ℂ] Module.End ℂ S) where
  toFun g := (ρ g).conj
  map_one' := by
    ext A x
    simp only [map_one, LinearEquiv.conj_apply]
    rfl
  map_mul' g h := by
    ext A x
    simp only [map_mul, LinearEquiv.conj_apply]
    rfl

theorem endRepresentation_value {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) (g : G) (A : Module.End ℂ S) :
    endRepresentation ρ g A = (ρ g).toLinearMap ∘ₗ A ∘ₗ (ρ g).symm.toLinearMap := rfl

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- Scalar multiplication of sections of a complex local system. -/
def representationSmul {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) (U : (Opens B)ᵒᵖ)
    (z : ℂ) (s : (representationSheaf p hp ρ).presheaf.obj U) : (representationSheaf p hp ρ).presheaf.obj U :=
  letI := representationAction ρ
  ⟨z • s.val, fun g e => by
    change z • s.val (liftedAction p hp (unop U) g e) = ρ g (z • s.val e)
    rw [map_smul]
    exact congrArg (z • ·) (s.property g e)⟩

/-- The complex structure on sections of a complex local system. -/
def representationSectionModule {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) (U : (Opens B)ᵒᵖ) :
    Module ℂ ((representationSheaf p hp ρ).presheaf.obj U) :=
  letI : SMul ℂ ((representationSheaf p hp ρ).presheaf.obj U) := ⟨representationSmul p hp ρ U⟩
  Function.Injective.module ℂ
    (⟨⟨fun s : (representationSheaf p hp ρ).presheaf.obj U =>
        (s.val : LocallyConstant (LiftedOpen p (unop U)) S), rfl⟩, fun _ _ => rfl⟩ :
      (representationSheaf p hp ρ).presheaf.obj U →+ LocallyConstant (LiftedOpen p (unop U)) S)
    (fun _ _ h => Subtype.ext h) (fun _ _ => rfl)

attribute [instance] representationSectionModule

theorem representationSectionModule_value {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) (U : Opens B)
    (z : ℂ) (s : (representationSheaf p hp ρ).presheaf.obj (op U)) (e : LiftedOpen p U) : (z • s).val e = z • s.val e := rfl

/-- Restriction of sections of a complex local system, as a complex linear map. -/
def representationRestriction {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S)) {U V : Opens B} (h : U ≤ V) :
    (representationSheaf p hp ρ).presheaf.obj (op V) →ₗ[ℂ] (representationSheaf p hp ρ).presheaf.obj (op U) :=
  { toFun := (representationSheaf p hp ρ).presheaf.map (homOfLE h).op, map_add' := fun _ _ => map_add _ _ _,
    map_smul' := fun _ _ => rfl }

/-- The presheaf of complex tensor products of sections. -/
def complexTensorPresheaf {S T : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (ρ : G →* (S ≃ₗ[ℂ] S)) (τ : G →* (T ≃ₗ[ℂ] T)) : TopCat.Presheaf AddCommGrpCat (TopCat.of B) where
  obj U := AddCommGrpCat.of ((representationSheaf p hp ρ).presheaf.obj U ⊗[ℂ] (representationSheaf p hp τ).presheaf.obj U)
  map h := AddCommGrpCat.ofHom (TensorProduct.map (representationRestriction p hp ρ (leOfHom h.unop))
    (representationRestriction p hp τ (leOfHom h.unop))).toAddMonoidHom
  map_id U := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a d => rfl
    | add x y hx hy =>
      simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id] at *
      simp only [map_add, hx, hy]
  map_comp f g := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a d => rfl
    | add x y hx hy =>
      simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp] at *
      simp only [map_add, hx, hy]

/-- The sheaf of complex tensor products of sections. -/
def complexTensorSheaf {S T : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (ρ : G →* (S ≃ₗ[ℂ] S)) (τ : G →* (T ≃ₗ[ℂ] T)) : TopCat.Sheaf AddCommGrpCat (TopCat.of B) :=
  TopCat.SheafificationLocal.sheaf (complexTensorPresheaf p hp ρ τ)

omit [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E] in
theorem fiber_eq {b : B} (e : p ⁻¹' {b}) : p e.val = b := e.property

/-- Evaluation at a lift in a given fibre identifies the stalk with the coefficients. -/
def evaluationAtFiberLift {M : Type} [AddCommGroup M] [DistribMulAction G M] {b : B} (e : p ⁻¹' {b}) :
    (associatedSheaf (M := M) p hp).presheaf.stalk b ≅ AddCommGrpCat.of M :=
  eqToIso (congrArg (associatedSheaf (M := M) p hp).presheaf.stalk (fiber_eq p e).symm) ≪≫
    stalkIsoCoefficientAtLift p hp e.val

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem fiberLift_mem {b : B} (e : p ⁻¹' {b}) (U : Opens B) (hb : b ∈ U) : p e.val ∈ U := by
  rw [show p e.val = b from e.property]; exact hb

theorem evaluationAtFiberLift_germ {M : Type} [AddCommGroup M] [DistribMulAction G M] {b : B} (e : p ⁻¹' {b})
    (U : Opens B) (hb : b ∈ U) (s : equivariantSections (M := M) p hp U) :
    (evaluationAtFiberLift p hp e).hom ((associatedSheaf (M := M) p hp).presheaf.germ U b hb s) =
      s.val ⟨e.val,fiberLift_mem p e U hb⟩ := by
  have h : (evaluationAtFiberLift p hp e).hom =
      eqToHom (congrArg (associatedSheaf (M := M) p hp).presheaf.stalk (fiber_eq p e).symm) ≫
        (stalkIsoCoefficientAtLift p hp e.val).hom := rfl
  rw [h, ConcreteCategory.comp_apply]
  exact (congrArg (stalkIsoCoefficientAtLift p hp e.val).hom
    (germ_eqToHom (associatedSheaf (M := M) p hp).presheaf (fiber_eq p e).symm U hb s)).trans
      (stalkEvaluation_germ p hp e.val U _ s)

/-- Transport of the stalk around a loop. -/
def associatedLoopTransport {M : Type} [AddCommGroup M] [DistribMulAction G M] {b : B} (e : p ⁻¹' {b})
    (δ : FundamentalGroup B b) :
    (associatedSheaf (M := M) p hp).presheaf.stalk b ≅ (associatedSheaf (M := M) p hp).presheaf.stalk b :=
  evaluationAtFiberLift p hp e ≪≫ (evaluationAtFiberLift p hp (hp.isCoveringMap.monodromy δ e)).symm

theorem evaluationAtFiberLift_smul {M : Type} [AddCommGroup M] [DistribMulAction G M] {b : B}
    (e : p ⁻¹' {b}) (g : G) (e' : p ⁻¹' {b}) (he' : e'.val = g • e.val)
    (s : (associatedSheaf (M := M) p hp).presheaf.stalk b) :
    (evaluationAtFiberLift p hp e').hom s = g • (evaluationAtFiberLift p hp e).hom s := by
  obtain ⟨U, hU, t, rfl⟩ := (associatedSheaf (M := M) p hp).presheaf.exists_germ_eq s
  refine (evaluationAtFiberLift_germ p hp e' U hU t).trans ?_
  refine Eq.trans ?_ (congrArg (g • ·) (evaluationAtFiberLift_germ p hp e U hU t)).symm
  have h : (⟨e'.val, fiberLift_mem p e' U hU⟩ : LiftedOpen p U) =
      liftedAction p hp U g ⟨e.val, fiberLift_mem p e U hU⟩ := Subtype.ext he'
  rw [h]
  exact t.property g _

theorem associatedLoopTransport_value {M : Type} [AddCommGroup M] [DistribMulAction G M] {b : B} (e : p ⁻¹' {b})
    (δ : FundamentalGroup B b) (m : M) :
    (evaluationAtFiberLift p hp e).hom ((associatedLoopTransport p hp e δ).hom ((evaluationAtFiberLift p hp e).inv m)) =
      deckMonodromyHom hp e δ • m := by
  set e' := hp.isCoveringMap.monodromy δ e
  set h := (hp.fundamentalGroupToMulOpposite e δ).unop
  have he' : e'.val = h • e.val := ((hp.fundamentalGroupToMulOpposite_apply_eq_Iff).1 rfl).symm
  set x := (evaluationAtFiberLift p hp e').inv m
  have hx : (evaluationAtFiberLift p hp e').hom x = m := by
    show ((evaluationAtFiberLift p hp e').inv ≫ (evaluationAtFiberLift p hp e').hom) m = m
    rw [Iso.inv_hom_id]; rfl
  have hT : (associatedLoopTransport p hp e δ).hom ((evaluationAtFiberLift p hp e).inv m) = x := by
    show (evaluationAtFiberLift p hp e').inv ((evaluationAtFiberLift p hp e).hom ((evaluationAtFiberLift p hp e).inv m)) = x
    congr 1
    show ((evaluationAtFiberLift p hp e).inv ≫ (evaluationAtFiberLift p hp e).hom) m = m
    rw [Iso.inv_hom_id]; rfl
  rw [hT]
  have h1 := evaluationAtFiberLift_smul p hp e h e' he' x
  rw [hx] at h1
  have h2 : (evaluationAtFiberLift p hp e).hom x = h⁻¹ • m := by
    rw [h1, inv_smul_smul]
  rw [h2]
  rfl

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- The inverse of the stalk map of the sheafification unit. -/
def unitStalkInv (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B)) (x : B) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).obj (TopCat.SheafificationLocal.sheaf P).presheaf ⟶
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).obj P :=
  @CategoryTheory.inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).map
    (TopCat.SheafificationLocal.unit P)) (TopCat.SheafificationLocal.unit_stalk_isIso (X := TopCat.of B) P x)

instance unitStalkInv_isIso (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B)) (x : B) :
    IsIso (unitStalkInv P x) :=
  @IsIso.inv_isIso _ _ _ _ _ (TopCat.SheafificationLocal.unit_stalk_isIso (X := TopCat.of B) P x)

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem unitStalkInv_germ (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B)) (x : B) (V : Opens B) (hV : x ∈ V)
    (t : P.obj (op V)) :
    unitStalkInv P x ((TopCat.SheafificationLocal.sheaf P).presheaf.germ V x hV
      ((TopCat.SheafificationLocal.unit P).app (op V) t)) = P.germ V x hV t := by
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact ConcreteCategory.congr_hom (@IsIso.hom_inv_id _ _ _ _ _
    (TopCat.SheafificationLocal.unit_stalk_isIso (X := TopCat.of B) P x)) _

/-- Comparison data for the sheafification of a presheaf, from germwise maps on the presheaf. -/
def sheafifiedComparison {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B))
    (φ : ∀ e : E, P.stalk (p e) ⟶ AddCommGrpCat.of M)
    (hLC : ∀ (U : Opens B) (t : P.obj (op U)),
      IsLocallyConstant fun e : LiftedOpen p U => φ e.1 (P.germ U (p e.1) e.2 t))
    (hEQ : ∀ (U : Opens B) (t : P.obj (op U)) (g : G) (e : LiftedOpen p U),
      φ (g • e.1) (P.germ U (p (g • e.1)) (by simpa only [hp.map_smul] using e.2) t) =
        g • φ e.1 (P.germ U (p e.1) e.2 t)) :
    StalkComparisonData (M := M) p hp (TopCat.SheafificationLocal.sheaf P) where
  stalkMap e := unitStalkInv P (p e) ≫ φ e
  section_isLocallyConstant U s := by
    rw [IsLocallyConstant.iff_exists_open]
    intro e₀
    obtain ⟨V, hVU, t, hV, ht⟩ := TopCat.SheafificationLocal.exists_local_representative P U s (p e₀.1) e₀.2
    have hg := hLC V t
    let e₀' : LiftedOpen p V := ⟨e₀.1, hV⟩
    let A : Set (LiftedOpen p V) := {e | φ e.1 (P.germ V (p e.1) e.2 t) = φ e₀'.1 (P.germ V (p e₀'.1) e₀'.2 t)}
    have hA : IsOpen A := hg.isOpen_fiber _
    have hA' : IsOpen (Subtype.val '' A) :=
      (V.isOpen.preimage hp.continuous).isOpenMap_subtype_val _ hA
    refine ⟨Subtype.val ⁻¹' (Subtype.val '' A), hA'.preimage continuous_subtype_val, ⟨e₀', rfl, rfl⟩, ?_⟩
    rintro e ⟨e', he', hee'⟩
    have hval : ∀ (x : LiftedOpen p U) (hx : p x.1 ∈ V),
        (unitStalkInv P (p x.1) ≫ φ x.1)
          ((TopCat.SheafificationLocal.sheaf P).presheaf.germ U (p x.1) x.2 s) = φ x.1 (P.germ V (p x.1) hx t) := by
      intro x hx
      refine (congrArg (φ x.1) ?_ : _)
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hVU) _ hx, ← ht]
      exact unitStalkInv_germ P (p x.1) V hx t
    change (unitStalkInv P (p e.1) ≫ φ e.1)
        ((TopCat.SheafificationLocal.sheaf P).presheaf.germ U (p e.1) e.2 s) =
      (unitStalkInv P (p e₀.1) ≫ φ e₀.1)
        ((TopCat.SheafificationLocal.sheaf P).presheaf.germ U (p e₀.1) e₀.2 s)
    have hev : p e.1 ∈ V := hee' ▸ e'.2
    rw [hval e hev, hval e₀ hV]
    have : (⟨e.1, hev⟩ : LiftedOpen p V) = e' := Subtype.ext hee'.symm
    have h2 := he'
    rw [← this] at h2
    exact h2
  section_equivariant U s g e := by
    obtain ⟨V, hVU, t, hV, ht⟩ := TopCat.SheafificationLocal.exists_local_representative P U s (p e.1) e.2
    have hV' : p (g • e.1) ∈ V := by rw [hp.map_smul]; exact hV
    have hval : ∀ (x : E) (hxU : p x ∈ U) (hx : p x ∈ V),
        (unitStalkInv P (p x) ≫ φ x)
          ((TopCat.SheafificationLocal.sheaf P).presheaf.germ U (p x) hxU s) = φ x (P.germ V (p x) hx t) := by
      intro x hxU hx
      refine (congrArg (φ x) ?_ : _)
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hVU) _ hx, ← ht]
      exact unitStalkInv_germ P (p x) V hx t
    refine (hval (g • e.1) _ hV').trans ?_
    refine Eq.trans ?_ (congrArg (g • ·) (hval e.1 e.2 hV)).symm
    exact hEQ V t g ⟨e.1, hV⟩

theorem sheafifiedComparison_unit {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B))
    (φ : ∀ e : E, P.stalk (p e) ⟶ AddCommGrpCat.of M) (hLC) (hEQ)
    (U : Opens B) (t : P.obj (op U)) (e : LiftedOpen p U) :
    (((sheafifiedComparison p hp P φ hLC hEQ).hom.hom.app (op U)
      ((TopCat.SheafificationLocal.unit P).app (op U) t)).val e) = φ e.1 (P.germ U (p e.1) e.2 t) := by
  show (unitStalkInv P (p e.1) ≫ φ e.1)
    ((TopCat.SheafificationLocal.sheaf P).presheaf.germ U (p e.1) e.2 ((TopCat.SheafificationLocal.unit P).app (op U) t)) = _
  exact congrArg (φ e.1) (unitStalkInv_germ P (p e.1) U e.2 t)

theorem sheafifiedComparison_isIso {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B))
    (φ : ∀ e : E, P.stalk (p e) ⟶ AddCommGrpCat.of M) (hLC) (hEQ)
    (hφ : ∀ e, Function.Bijective (φ e)) : IsIso (sheafifiedComparison p hp P φ hLC hEQ).hom := by
  have : ∀ e : E, IsIso ((sheafifiedComparison p hp P φ hLC hEQ).stalkMap e) := fun e => by
    have : IsIso (φ e) := (ConcreteCategory.isIso_iff_bijective _).2 (hφ e)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (unitStalkInv_isIso P (p e)) this
  exact (sheafifiedComparison p hp P φ hLC hEQ).hom_isIso

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

/-- A map out of a stalk from compatible maps out of the sections near the point. -/
def stalkDesc {B M : Type} [TopologicalSpace B] [AddCommGroup M] (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B)) (x : B)
    (f : ∀ (W : Opens B), x ∈ W → (P.obj (op W) →+ M))
    (hf : ∀ (W W' : Opens B) (h : W ≤ W') (hx : x ∈ W) (t : P.obj (op W')),
      f W hx (P.map (homOfLE h).op t) = f W' (h hx) t) : P.stalk x ⟶ AddCommGrpCat.of M :=
  colimit.desc ((OpenNhds.inclusion (X := TopCat.of B) x).op ⋙ P)
    { pt := AddCommGrpCat.of M
      ι := { app := fun W => AddCommGrpCat.ofHom (f (unop W).1 (unop W).2)
             naturality := fun W W' i => by
               ext t
               exact hf (unop W').1 (unop W).1 i.unop.le (unop W').2 t } }

theorem stalkDesc_germ {B M : Type} [TopologicalSpace B] [AddCommGroup M] (P : TopCat.Presheaf AddCommGrpCat (TopCat.of B))
    (x : B) (f : ∀ (W : Opens B), x ∈ W → (P.obj (op W) →+ M)) (hf) (W : Opens B) (hx : x ∈ W) (t : P.obj (op W)) :
    stalkDesc P x f hf (P.germ W x hx t) = f W hx t :=
  by exact colimit.ι_desc_apply _ _ _

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- Evaluation of sections of a local system at a lift. -/
def sectionEval {R M : Type} [Semiring R] [AddCommGroup M] [Module R M] (ρ : G →* (M ≃ₗ[R] M)) (e : E)
    (W : Opens B) (hx : p e ∈ W) : (representationSheaf p hp ρ).presheaf.obj (op W) →+ M where
  toFun s := s.val ⟨e, hx⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [TopologicalSpace E] [Group G] [MulAction G E] in
/-- Evaluation of sections of a constant sheaf at a point. -/
def constantEval (A : AddCommGrpCat) (x : B) (W : Opens B) (hx : x ∈ W) :
    (TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.obj (op W) →+ A :=
  (TopCat.ConstantSheaf.stalkEquiv (TopCat.of B) A x).toAddMonoidHom.comp
    ((TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.germ W x hx).hom

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem constantEval_apply (A : AddCommGrpCat) (x : B) (W : Opens B) (hx : x ∈ W)
    (z : (TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.obj (op W)) :
    constantEval A x W hx z = TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := A) W z ⟨x, hx⟩ := rfl

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem constantEval_restrict (A : AddCommGrpCat) (x : B) (W W' : Opens B) (h : W ≤ W') (hx : x ∈ W)
    (z : (TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.obj (op W')) :
    constantEval A x W hx ((TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.map (homOfLE h).op z) =
      constantEval A x W' (h hx) z := by
  rw [constantEval_apply, constantEval_apply]
  exact TopCat.ConstantSheaf.sectionValue_restrict (X := TopCat.of B) (A := A) (homOfLE h) z ⟨x, hx⟩

/-- An additive map between `ℤ`-modules is `ℤ`-linear. -/
def intLinear {M U : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup U] [Module ℤ U] (a : M →+ U) : M →ₗ[ℤ] U where
  toFun := a
  map_add' := map_add a
  map_smul' r m := map_intCast_smul a ℤ ℤ r m

/-- The tensor product of two additive maps into a tensor product over `ℤ`. -/
def tensorAddHom {M N U V : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    [AddCommGroup U] [Module ℤ U] [AddCommGroup V] [Module ℤ V] (a : M →+ U) (b : N →+ V) : M ⊗[ℤ] N →+ U ⊗[ℤ] V :=
  (TensorProduct.map (intLinear a) (intLinear b)).toAddMonoidHom

theorem tensorAddHom_tmul {M N U V : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    [AddCommGroup U] [Module ℤ U] [AddCommGroup V] [Module ℤ V] (a : M →+ U) (b : N →+ V) (m : M) (n : N) :
    tensorAddHom a b (m ⊗ₜ[ℤ] n) = a m ⊗ₜ[ℤ] b n := rfl

include hp in
theorem smul_mem_lifted {V : Opens B} (g : G) (e : LiftedOpen p V) : p (g • e.1) ∈ V := by
  rw [hp.map_smul]; exact e.2

include hp in
theorem exists_local_section (e : E) : ∃ (W₀ : Opens B) (σ : C(W₀, E)) (_ : ∀ x, p (σ x) = x.val)
    (he : p e ∈ W₀), σ ⟨p e, he⟩ = e := by
  obtain ⟨φ, heφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph e
  have he : p e ∈ φ.target := by rw [hφ]; exact φ.map_source heφ
  refine ⟨⟨φ.target, φ.open_target⟩, ⟨fun x => φ.symm x.val,
    φ.continuousOn_symm.comp_continuous continuous_subtype_val fun x => x.property⟩, fun x => ?_, he, ?_⟩
  · show p (φ.symm x.val) = x.val
    rw [hφ]; exact φ.right_inv x.property
  · show φ.symm (p e) = e
    rw [hφ]; exact φ.left_inv heφ

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem constantSection_ext (A : AddCommGrpCat) (W : Opens B)
    (s t : (TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.obj (op W))
    (h : ∀ x : W, TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := A) W s x =
      TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := A) W t x) : s = t := by
  apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf (TopCat.of B) A) W s t
  intro x hx
  apply (TopCat.ConstantSheaf.stalkEquiv (TopCat.of B) A x).injective
  exact h ⟨x, hx⟩

omit [TopologicalSpace E] [Group G] [MulAction G E] in
/-- A section of a constant sheaf is constant near any point. -/
theorem constantSection_local (A : AddCommGrpCat) (W : Opens B) (x : B) (hx : x ∈ W)
    (d : (TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.obj (op W)) :
    ∃ (W' : Opens B) (h : W' ≤ W), x ∈ W' ∧
      (TopCat.ConstantSheaf.sheaf (TopCat.of B) A).presheaf.map (homOfLE h).op d =
        (TopCat.ConstantSheaf.unit (TopCat.of B) A).app (op W')
          (TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := A) W d ⟨x, hx⟩) := by
  have hlc := TopCat.ConstantSheaf.sectionValue_isLocallyConstant (X := TopCat.of B) (A := A) W d
  let F : Set W := {y | TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := A) W d y =
    TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := A) W d ⟨x, hx⟩}
  have hF : IsOpen F := hlc.isOpen_fiber _
  let W' : Opens B := ⟨Subtype.val '' F, W.isOpen.isOpenMap_subtype_val F hF⟩
  have hW' : W' ≤ W := by rintro _ ⟨y, -, rfl⟩; exact y.property
  refine ⟨W', hW', ⟨⟨x, hx⟩, rfl, rfl⟩, constantSection_ext A W' _ _ fun y => ?_⟩
  rw [TopCat.ConstantSheaf.sectionValue_restrict (X := TopCat.of B) (A := A) (homOfLE hW') d y,
    TopCat.ConstantSheaf.sectionValue_unit]
  obtain ⟨y', hy', hyy'⟩ := y.property
  have : (⟨y.val, hW' y.property⟩ : W) = y' := Subtype.ext hyy'.symm
  rw [this]; exact hy'

section LocalConstants

variable {M : Type} [AddCommGroup M] [DistribMulAction G M]
variable (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val)

/-- The section with constant value `m` along the section `σ`. -/
def localConst (W : Opens B) (hW : W ≤ W₀) (m : M) : equivariantSections (M := M) p hp W :=
  (sectionTrivializationValues p hp W₀ σ hσ W hW).symm (LocallyConstant.const W m)

theorem localConst_add (W : Opens B) (hW : W ≤ W₀) (m m' : M) :
    localConst p hp W₀ σ hσ W hW (m + m') = localConst p hp W₀ σ hσ W hW m + localConst p hp W₀ σ hσ W hW m' := by
  unfold localConst
  rw [← map_add]
  rfl

theorem localConst_zero (W : Opens B) (hW : W ≤ W₀) :
    localConst (M := M) p hp W₀ σ hσ W hW 0 = 0 := by
  unfold localConst
  exact map_zero _

theorem localConst_values (W : Opens B) (hW : W ≤ W₀) (m : M) (x : W) :
    sectionTrivializationValues p hp W₀ σ hσ W hW (localConst p hp W₀ σ hσ W hW m) x = m := by
  unfold localConst
  rw [AddEquiv.apply_symm_apply]; rfl

theorem localConst_restrict (W W' : Opens B) (hW : W ≤ W₀) (h : W' ≤ W) (m : M) :
    restrict (M := M) p hp h (localConst p hp W₀ σ hσ W hW m) = localConst p hp W₀ σ hσ W' (h.trans hW) m := by
  apply (sectionTrivializationValues p hp W₀ σ hσ W' (h.trans hW)).injective
  refine LocallyConstant.ext fun x => ?_
  rw [localConst_values]
  show (localConst p hp W₀ σ hσ W hW m).val ⟨σ ⟨x.val, _⟩, _⟩ = m
  exact localConst_values p hp W₀ σ hσ W hW m ⟨x.val, h x.property⟩

theorem localConst_eval (W : Opens B) (hW : W ≤ W₀) (m : M) (e : E) (he : p e ∈ W)
    (hσe : σ ⟨p e, hW he⟩ = e) : (localConst p hp W₀ σ hσ W hW m).val ⟨e, he⟩ = m := by
  have h : (localConst p hp W₀ σ hσ W hW m).val ⟨σ ⟨p e, hW he⟩, section_mem_lifted p W₀ σ hσ W hW ⟨p e, he⟩⟩ = m :=
    localConst_values p hp W₀ σ hσ W hW m ⟨p e, he⟩
  have hq : (⟨e, he⟩ : LiftedOpen p W) = ⟨σ ⟨p e, hW he⟩, section_mem_lifted p W₀ σ hσ W hW ⟨p e, he⟩⟩ :=
    Subtype.ext hσe.symm
  rw [hq]; exact h

theorem local_eq_localConst (W : Opens B) (hW : W ≤ W₀) (a : equivariantSections (M := M) p hp W)
    (x₀ : B) (hx₀ : x₀ ∈ W) :
    ∃ (W' : Opens B) (h : W' ≤ W), x₀ ∈ W' ∧ restrict (M := M) p hp h a =
      localConst p hp W₀ σ hσ W' (h.trans hW) (sectionTrivializationValues p hp W₀ σ hσ W hW a ⟨x₀, hx₀⟩) := by
  set f := sectionTrivializationValues p hp W₀ σ hσ W hW a
  let F : Set W := {y | f y = f ⟨x₀, hx₀⟩}
  have hF : IsOpen F := f.isLocallyConstant.isOpen_fiber _
  let W' : Opens B := ⟨Subtype.val '' F, W.isOpen.isOpenMap_subtype_val F hF⟩
  have hW' : W' ≤ W := by rintro _ ⟨y, -, rfl⟩; exact y.property
  refine ⟨W', hW', ⟨⟨x₀, hx₀⟩, rfl, rfl⟩, ?_⟩
  apply (sectionTrivializationValues p hp W₀ σ hσ W' (hW'.trans hW)).injective
  refine LocallyConstant.ext fun y => ?_
  rw [localConst_values]
  obtain ⟨y', hy', hyy'⟩ := y.property
  show a.val ⟨σ ⟨y.val, _⟩, _⟩ = f ⟨x₀, hx₀⟩
  have : (⟨y.val, hW' y.property⟩ : W) = y' := Subtype.ext hyy'.symm
  rw [← hy', ← this]
  rfl

end LocalConstants

section Scalar

variable {U : Type} [AddCommGroup U] [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U))

/-- Tensors of sections of a local system with sections of the constant sheaf `ℂ`. -/
abbrev ScalarTensor (W : Opens B) :=
  (representationSheaf p hp ρ).presheaf.obj (op W) ⊗[ℤ]
    (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.obj (op W)

/-- The value at a lift of a tensor of a section with a constant section. -/
def scalarEval (e : E) (W : Opens B) (hx : p e ∈ W) : ScalarTensor p hp ρ W →+ RightComplex U :=
  tensorAddHom (sectionEval p hp ρ e W hx) (constantEval (AddCommGrpCat.of ℂ) (p e) W hx)

theorem scalarEval_tmul (e : E) (W : Opens B) (hx : p e ∈ W) (s : (representationSheaf p hp ρ).presheaf.obj (op W))
    (z : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.obj (op W)) :
    scalarEval p hp ρ e W hx (s ⊗ₜ[ℤ] z) = s.val ⟨e, hx⟩ ⊗ₜ[ℤ] constantEval (AddCommGrpCat.of ℂ) (p e) W hx z := rfl

/-- Restriction of tensors of sections. -/
def scalarRestrict (W W' : Opens B) (h : W ≤ W') : ScalarTensor p hp ρ W' →+ ScalarTensor p hp ρ W :=
  ((tensorPresheaf (representationSheaf p hp ρ)
      (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).map (homOfLE h).op).hom

theorem scalarRestrict_tmul (W W' : Opens B) (h : W ≤ W') (a : (representationSheaf p hp ρ).presheaf.obj (op W'))
    (d : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.obj (op W')) :
    scalarRestrict p hp ρ W W' h (a ⊗ₜ[ℤ] d) = (representationSheaf p hp ρ).presheaf.map (homOfLE h).op a ⊗ₜ[ℤ]
      (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.map (homOfLE h).op d := rfl

theorem scalarEval_restrict (e : E) (W W' : Opens B) (h : W ≤ W') (hx : p e ∈ W) (t : ScalarTensor p hp ρ W') :
    scalarEval p hp ρ e W hx (scalarRestrict p hp ρ W W' h t) = scalarEval p hp ρ e W' (h hx) t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a d =>
    rw [scalarRestrict_tmul, scalarEval_tmul, scalarEval_tmul, constantEval_restrict]
    rfl
  | add x y hx' hy' => rw [map_add, map_add, hx', hy', map_add]

/-- The value of the scalar extension at a lift, on stalks. -/
def scalarStalkMap (e : E) :
    (tensorPresheaf (representationSheaf p hp ρ) (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).stalk (p e)
      ⟶ AddCommGrpCat.of (RightComplex U) :=
  stalkDesc _ (p e) (fun W hx => scalarEval p hp ρ e W hx) (fun W W' h hx t => scalarEval_restrict p hp ρ e W W' h hx t)

theorem scalarStalkMap_germ (e : E) (W : Opens B) (hx : p e ∈ W) (t : ScalarTensor p hp ρ W) :
    scalarStalkMap p hp ρ e ((tensorPresheaf (representationSheaf p hp ρ)
      (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).germ W (p e) hx t) = scalarEval p hp ρ e W hx t := by
  unfold scalarStalkMap
  exact stalkDesc_germ (tensorPresheaf (representationSheaf p hp ρ)
    (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))) (p e) _ _ W hx t

theorem scalarEval_isLocallyConstant (V : Opens B) (t : ScalarTensor p hp ρ V) :
    IsLocallyConstant fun e : LiftedOpen p V => scalarEval p hp ρ e.1 V e.2 t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have : (fun e : LiftedOpen p V => scalarEval p hp ρ e.1 V e.2 0) = fun _ => 0 := funext fun _ => map_zero _
    rw [this]; exact IsLocallyConstant.const 0
  | tmul a d =>
    have h1 : IsLocallyConstant fun e : LiftedOpen p V => a.val e := a.val.isLocallyConstant
    have h2 : IsLocallyConstant fun e : LiftedOpen p V =>
        TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of ℂ) V d ⟨p e.1, e.2⟩ :=
      (TopCat.ConstantSheaf.sectionValue_isLocallyConstant (X := TopCat.of B) (A := AddCommGrpCat.of ℂ) V d).comp_continuous
        ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
    exact h1.comp₂ h2 (fun u z => u ⊗ₜ[ℤ] z)
  | add x y hx hy =>
    have : (fun e : LiftedOpen p V => scalarEval p hp ρ e.1 V e.2 (x + y)) =
        fun e => scalarEval p hp ρ e.1 V e.2 x + scalarEval p hp ρ e.1 V e.2 y := funext fun _ => map_add _ _ _
    rw [this]; exact hx.comp₂ hy (· + ·)

theorem scalarEval_equivariant (V : Opens B) (t : ScalarTensor p hp ρ V) (g : G) (e : LiftedOpen p V) :
    scalarEval p hp ρ (g • e.1) V (smul_mem_lifted p hp g e) t =
      complexifiedRepresentation ρ g (scalarEval p hp ρ e.1 V e.2 t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a d =>
    rw [scalarEval_tmul, scalarEval_tmul, complexifiedRepresentation_value]
    have h1 : a.val ⟨g • e.1, smul_mem_lifted p hp g e⟩ = ρ g (a.val ⟨e.1, e.2⟩) := a.property g e
    rw [h1, constantEval_apply, constantEval_apply]
    congr 2
    exact Subtype.ext (hp.map_smul g)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem scalarStalkMap_surjective (e : E) : Function.Surjective (scalarStalkMap p hp ρ e) := by
  let := representationAction ρ
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul u z =>
    obtain ⟨x, hx⟩ := stalkEvaluation_surjective (M := U) p hp e u
    obtain ⟨W, hW, a, rfl⟩ := (representationSheaf p hp ρ).presheaf.exists_germ_eq x
    have ha : a.val ⟨e, hW⟩ = u := (stalkEvaluation_germ p hp e W hW a).symm.trans hx
    refine ⟨(tensorPresheaf (representationSheaf p hp ρ) (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).germ
      W (p e) hW (a ⊗ₜ[ℤ] (TopCat.ConstantSheaf.unit (TopCat.of B) (AddCommGrpCat.of ℂ)).app (op W) z), ?_⟩
    rw [scalarStalkMap_germ, scalarEval_tmul, constantEval_apply, TopCat.ConstantSheaf.sectionValue_unit, ha]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- Constant tensors over a neighbourhood trivialized by a section of the cover. -/
def scalarTheta (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (W : Opens B) (hW : W ≤ W₀) :
    RightComplex U →+ ScalarTensor p hp ρ W :=
  letI := representationAction ρ
  tensorAddHom
    ({ toFun := fun u => localConst (M := U) p hp W₀ σ hσ W hW u
       map_zero' := localConst_zero (M := U) p hp W₀ σ hσ W hW
       map_add' := localConst_add p hp W₀ σ hσ W hW } : U →+ (representationSheaf p hp ρ).presheaf.obj (op W))
    ((TopCat.ConstantSheaf.unit (TopCat.of B) (AddCommGrpCat.of ℂ)).app (op W)).hom

theorem scalarTheta_tmul (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (W : Opens B) (hW : W ≤ W₀)
    (u : U) (z : ℂ) :
    letI := representationAction ρ
    scalarTheta p hp ρ W₀ σ hσ W hW (u ⊗ₜ[ℤ] z) =
      (localConst (M := U) p hp W₀ σ hσ W hW u : (representationSheaf p hp ρ).presheaf.obj (op W)) ⊗ₜ[ℤ]
        (TopCat.ConstantSheaf.unit (TopCat.of B) (AddCommGrpCat.of ℂ)).app (op W) z := rfl

theorem scalarTheta_restrict (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (W W' : Opens B)
    (hW : W ≤ W₀) (h : W' ≤ W) (y : RightComplex U) :
    scalarRestrict p hp ρ W' W h (scalarTheta p hp ρ W₀ σ hσ W hW y) = scalarTheta p hp ρ W₀ σ hσ W' (h.trans hW) y := by
  let := representationAction ρ
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul u z =>
    rw [scalarTheta_tmul, scalarTheta_tmul]
    refine (scalarRestrict_tmul p hp ρ W' W h _ _).trans (congrArg₂ (· ⊗ₜ[ℤ] ·) ?_ ?_)
    · exact localConst_restrict p hp W₀ σ hσ W W' hW h u
    · exact ConcreteCategory.congr_hom ((TopCat.ConstantSheaf.unit (TopCat.of B) (AddCommGrpCat.of ℂ)).naturality
        (homOfLE h).op).symm z
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem scalar_local_claim (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (e : E) (he₀ : p e ∈ W₀)
    (hσe : σ ⟨p e, he₀⟩ = e) (W : Opens B) (hW : W ≤ W₀) (he : p e ∈ W) (t : ScalarTensor p hp ρ W) :
    ∃ (W' : Opens B) (h : W' ≤ W) (_ : p e ∈ W'),
      scalarRestrict p hp ρ W' W h t = scalarTheta p hp ρ W₀ σ hσ W' (h.trans hW) (scalarEval p hp ρ e W he t) := by
  let := representationAction ρ
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨W, le_rfl, he, by rw [map_zero, map_zero, map_zero]⟩
  | tmul a d =>
    obtain ⟨W₁, h₁, he₁, ha⟩ := local_eq_localConst (M := U) p hp W₀ σ hσ W hW a (p e) he
    obtain ⟨W₂, h₂, he₂, hd⟩ := constantSection_local (AddCommGrpCat.of ℂ) W (p e) he d
    refine ⟨W₁ ⊓ W₂, inf_le_left.trans h₁, ⟨he₁, he₂⟩, ?_⟩
    have hval : sectionTrivializationValues p hp W₀ σ hσ W hW a ⟨p e, he⟩ = a.val ⟨e, he⟩ := by
      show a.val ⟨σ ⟨p e, hW he⟩, _⟩ = _
      rw [show (⟨σ ⟨p e, hW he⟩, section_mem_lifted p W₀ σ hσ W hW ⟨p e, he⟩⟩ : LiftedOpen p W) = ⟨e, he⟩ from
        Subtype.ext hσe]
    have hA : (representationSheaf p hp ρ).presheaf.map (homOfLE (inf_le_left.trans h₁ : W₁ ⊓ W₂ ≤ W)).op a =
        localConst (M := U) p hp W₀ σ hσ (W₁ ⊓ W₂) ((inf_le_left.trans h₁).trans hW) (a.val ⟨e, he⟩) := by
      have h1 := congrArg (restrict (M := U) p hp (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) ha
      rw [localConst_restrict, hval] at h1
      exact h1
    have hD : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.map
        (homOfLE (inf_le_left.trans h₁ : W₁ ⊓ W₂ ≤ W)).op d =
        (TopCat.ConstantSheaf.unit (TopCat.of B) (AddCommGrpCat.of ℂ)).app (op (W₁ ⊓ W₂))
          (TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of ℂ) W d ⟨p e, he⟩) := by
      have h2 := congrArg ((TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.map
        (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op) hd
      refine Eq.trans ?_ (h2.trans ?_)
      · exact (ConcreteCategory.congr_hom ((TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.map_comp
          (homOfLE h₂).op (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op) d)
      · exact (ConcreteCategory.congr_hom ((TopCat.ConstantSheaf.unit (TopCat.of B) (AddCommGrpCat.of ℂ)).naturality
          (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op) _).symm
    rw [scalarEval_tmul, scalarTheta_tmul, constantEval_apply]
    exact (scalarRestrict_tmul p hp ρ (W₁ ⊓ W₂) W _ a d).trans (congrArg₂ (· ⊗ₜ[ℤ] ·) hA hD)
  | add x y hx hy =>
    obtain ⟨W₁, h₁, he₁, hx'⟩ := hx
    obtain ⟨W₂, h₂, he₂, hy'⟩ := hy
    refine ⟨W₁ ⊓ W₂, inf_le_left.trans h₁, ⟨he₁, he₂⟩, ?_⟩
    have r1 : scalarRestrict p hp ρ (W₁ ⊓ W₂) W (inf_le_left.trans h₁) x =
        scalarRestrict p hp ρ (W₁ ⊓ W₂) W₁ inf_le_left (scalarRestrict p hp ρ W₁ W h₁ x) :=
      (ConcreteCategory.congr_hom ((tensorPresheaf (representationSheaf p hp ρ)
        (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).map_comp (homOfLE h₁).op
          (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op) x)
    have r2 : scalarRestrict p hp ρ (W₁ ⊓ W₂) W (inf_le_left.trans h₁) y =
        scalarRestrict p hp ρ (W₁ ⊓ W₂) W₂ inf_le_right (scalarRestrict p hp ρ W₂ W h₂ y) :=
      (ConcreteCategory.congr_hom ((tensorPresheaf (representationSheaf p hp ρ)
        (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).map_comp (homOfLE h₂).op
          (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op) y)
    rw [map_add, r1, r2, hx', hy', scalarTheta_restrict, scalarTheta_restrict, map_add, map_add]

theorem scalarStalkMap_injective (e : E) : Function.Injective (scalarStalkMap p hp ρ e) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨W₀, σ, hσ, he₀, hσe⟩ := exists_local_section p hp e
  obtain ⟨W'', hW'', t, rfl⟩ := (tensorPresheaf (representationSheaf p hp ρ)
    (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).exists_germ_eq x
  have hW : p e ∈ W'' ⊓ W₀ := ⟨hW'', he₀⟩
  obtain ⟨W', h, he', hrest⟩ := scalar_local_claim p hp ρ W₀ σ hσ e he₀ hσe (W'' ⊓ W₀) inf_le_right hW
    (scalarRestrict p hp ρ (W'' ⊓ W₀) W'' inf_le_left t)
  have hz : scalarEval p hp ρ e (W'' ⊓ W₀) hW (scalarRestrict p hp ρ (W'' ⊓ W₀) W'' inf_le_left t) = 0 :=
    (scalarEval_restrict p hp ρ e _ _ inf_le_left hW t).trans ((scalarStalkMap_germ p hp ρ e W'' hW'' t).symm.trans hx)
  rw [hz, map_zero] at hrest
  have h1 := TopCat.Presheaf.germ_res_apply (tensorPresheaf (representationSheaf p hp ρ)
    (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))) (homOfLE (h.trans inf_le_left)) (p e) he' t
  rw [← h1]
  have h2 : (tensorPresheaf (representationSheaf p hp ρ)
      (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).map (homOfLE (h.trans inf_le_left)).op t = 0 :=
    (ConcreteCategory.congr_hom ((tensorPresheaf (representationSheaf p hp ρ)
      (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).map_comp (homOfLE (inf_le_left : W'' ⊓ W₀ ≤ W'')).op
        (homOfLE h).op) t).trans hrest
  rw [h2, map_zero]

end Scalar

section ScalarIso

variable {U : Type} [AddCommGroup U] [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U))

/-- The comparison data of the scalar extension. -/
def scalarComparison :
    letI := representationAction (complexifiedRepresentation ρ)
    StalkComparisonData (M := RightComplex U) p hp
      (tensorSheaf (representationSheaf p hp ρ) (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))) :=
  letI := representationAction (complexifiedRepresentation ρ)
  sheafifiedComparison p hp _ (scalarStalkMap p hp ρ)
    (fun V t => by
      have hfun : (fun e : LiftedOpen p V => scalarStalkMap p hp ρ e.1 ((tensorPresheaf (representationSheaf p hp ρ)
          (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ))).germ V (p e.1) e.2 t)) =
          fun e => scalarEval p hp ρ e.1 V e.2 t := funext fun e => scalarStalkMap_germ p hp ρ e.1 V e.2 t
      rw [hfun]; exact scalarEval_isLocallyConstant p hp ρ V t)
    (fun V t g e =>
      (scalarStalkMap_germ p hp ρ (g • e.1) V _ t).trans ((scalarEval_equivariant p hp ρ V t g e).trans
        (congrArg (complexifiedRepresentation ρ g) (scalarStalkMap_germ p hp ρ e.1 V e.2 t).symm)))

/-- Tensoring a local system with the constant sheaf `ℂ` complexifies it. -/
def scalarSheafIso :
    tensorSheaf (representationSheaf p hp ρ) (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)) ≅
      representationSheaf p hp (complexifiedRepresentation ρ) :=
  letI := representationAction (complexifiedRepresentation ρ)
  @asIso _ _ _ _ (scalarComparison p hp ρ).hom
    (sheafifiedComparison_isIso p hp _ (scalarStalkMap p hp ρ) _ _
      fun e => ⟨scalarStalkMap_injective p hp ρ e, scalarStalkMap_surjective p hp ρ e⟩)

theorem scalarSheafIso_value
    (V : Opens B) (s : (representationSheaf p hp ρ).presheaf.obj (op V))
    (z : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.obj (op V)) (e : LiftedOpen p V) :
    (((scalarSheafIso p hp ρ).hom.hom.app (op V) (tensorSection _ _ V s z)).val e) =
      s.val e ⊗ₜ[ℤ] TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of ℂ) V z ⟨p e.val,e.property⟩ := by
  let := representationAction (complexifiedRepresentation ρ)
  show (((scalarComparison p hp ρ).hom.hom.app (op V) (tensorSection _ _ V s z)).val e) = _
  exact (sheafifiedComparison_unit p hp _ (scalarStalkMap p hp ρ) _ _ V (s ⊗ₜ[ℤ] z) e).trans
    (scalarStalkMap_germ p hp ρ e.1 V e.2 (s ⊗ₜ[ℤ] z))

end ScalarIso


end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- An equivariant additive isomorphism of coefficients gives an isomorphism of local systems. -/
def coefficientIso {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (a : M ≃+ N) (ha : ∀ g : G, ∀ m : M, a (g • m) = g • a m) :
    associatedSheaf (M := M) p hp ≅ associatedSheaf (M := N) p hp where
  hom := coefficientHom p hp a.toAddMonoidHom ha
  inv := coefficientHom p hp a.symm.toAddMonoidHom (fun g n => by
    apply a.injective
    rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, ha, AddEquiv.apply_symm_apply])
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    ext U s
    apply Subtype.ext
    exact LocallyConstant.ext fun e => a.symm_apply_apply _
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    ext U s
    apply Subtype.ext
    exact LocallyConstant.ext fun e => a.apply_symm_apply _

theorem coefficientIso_value {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M]
    [DistribMulAction G N] (a : M ≃+ N) (ha : ∀ g : G, ∀ m : M, a (g • m) = g • a m)
    (U : Opens B) (s : equivariantSections (M := M) p hp U) (e : LiftedOpen p U) :
    (((coefficientIso p hp a ha).hom.hom.app (op U) s).val e) = a (s.val e) := rfl

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

theorem complexifiedEquiv_symm_tmul {U : Type} [AddCommGroup U] [Module ℤ U] (f : U ≃ₗ[ℤ] U) (u : U) (z : ℂ) :
    (complexifiedEquiv f).symm (u ⊗ₜ[ℤ] z) = f.symm u ⊗ₜ[ℤ] z := by
  rw [LinearEquiv.symm_apply_eq, complexifiedEquiv_tmul, f.apply_symm_apply]

theorem extendedDual_equivariant {U : Type} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U]
    (ρ : G →* (U ≃ₗ[ℤ] U)) (g : G) (x : RightComplex (Module.Dual ℤ U)) :
    extendedDualEquiv (complexifiedRepresentation (dualRepresentation ρ) g x) =
      complexDualRepresentation (complexifiedRepresentation ρ) g (extendedDualEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul l z =>
    refine LinearMap.ext fun y => ?_
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul u w =>
      rw [complexifiedRepresentation_value, extendedDualEquiv_value, complexDualRepresentation_value]
      show _ = extendedDualEquiv (l ⊗ₜ[ℤ] z) ((complexifiedEquiv (ρ g)).symm (u ⊗ₜ[ℤ] w))
      rw [complexifiedEquiv_symm_tmul, extendedDualEquiv_value, dualRepresentation_apply]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The scalar extension of the dual local system is the dual of the complexification. -/
def dualScalarSheafIso {U : Type} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U)) :
    tensorSheaf (representationSheaf p hp (dualRepresentation ρ)) (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)) ≅
      representationSheaf p hp (complexDualRepresentation (complexifiedRepresentation ρ)) :=
  scalarSheafIso p hp (dualRepresentation ρ) ≪≫
    (letI := representationAction (complexifiedRepresentation (dualRepresentation ρ))
     letI := representationAction (complexDualRepresentation (complexifiedRepresentation ρ))
     coefficientIso p hp (extendedDualEquiv (U := U)).toAddEquiv (extendedDual_equivariant ρ))

theorem dualScalarSheafIso_value {U : Type} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U))
    (V : Opens B) (l : (representationSheaf p hp (dualRepresentation ρ)).presheaf.obj (op V))
    (z : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℂ)).presheaf.obj (op V)) (e : LiftedOpen p V) :
    (((dualScalarSheafIso p hp ρ).hom.hom.app (op V) (tensorSection _ _ V l z)).val e) =
      extendedDualEquiv (l.val e ⊗ₜ[ℤ] TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of ℂ) V z
        ⟨p e.val,e.property⟩) := by
  show extendedDualEquiv (((scalarSheafIso p hp (dualRepresentation ρ)).hom.hom.app (op V) (tensorSection _ _ V l z)).val e) = _
  rw [scalarSheafIso_value]

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

/-- The trivial deck action on coefficients. -/
def trivialAction (A : Type) [AddCommGroup A] : DistribMulAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

omit [TopologicalSpace E] [Group G] [MulAction G E] in
/-- Evaluation of germs of the constant sheaf. -/
def constantStalkMap (A : Type) [AddCommGroup A] (x : B) :
    (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf.stalk x ⟶ AddCommGrpCat.of A :=
  stalkDesc _ x (fun W hx => constantEval (AddCommGrpCat.of A) x W hx)
    (fun W W' h hx t => constantEval_restrict (AddCommGrpCat.of A) x W W' h hx t)

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem constantStalkMap_germ (A : Type) [AddCommGroup A] (x : B) (W : Opens B) (hx : x ∈ W)
    (a : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf.obj (op W)) :
    constantStalkMap A x ((TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf.germ W x hx a) =
      TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of A) W a ⟨x, hx⟩ := by
  unfold constantStalkMap
  exact stalkDesc_germ (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf x _ _ W hx a

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem constantStalkMap_bijective (A : Type) [AddCommGroup A] (x : B) : Function.Bijective (constantStalkMap A x) := by
  have h : ∀ y, constantStalkMap A x y = TopCat.ConstantSheaf.stalkEquiv (TopCat.of B) (AddCommGrpCat.of A) x y := by
    intro y
    obtain ⟨W, hW, a, rfl⟩ := (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf.exists_germ_eq y
    rw [constantStalkMap_germ]
    rfl
  have he : ⇑(constantStalkMap A x) = ⇑(TopCat.ConstantSheaf.stalkEquiv (TopCat.of B) (AddCommGrpCat.of A) x) := funext h
  rw [he]
  exact (TopCat.ConstantSheaf.stalkEquiv (TopCat.of B) (AddCommGrpCat.of A) x).bijective

/-- The constant sheaf as the local system with trivial action. -/
def constantTrivialComparison (A : Type) [AddCommGroup A] :
    letI := trivialAction (G := G) A
    StalkComparisonData (M := A) p hp (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)) :=
  letI := trivialAction (G := G) A
  { stalkMap := fun e => constantStalkMap A (p e)
    section_isLocallyConstant := fun U a => by
      have hfun : (fun e : LiftedOpen p U => constantStalkMap A (p e.1)
          ((TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf.germ U (p e.1) e.2 a)) =
          fun e => TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of A) U a ⟨p e.1, e.2⟩ :=
        funext fun e => constantStalkMap_germ A (p e.1) U e.2 a
      rw [hfun]
      exact (TopCat.ConstantSheaf.sectionValue_isLocallyConstant (X := TopCat.of B) (A := AddCommGrpCat.of A) U a).comp_continuous
        ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
    section_equivariant := fun U a g e =>
      (constantStalkMap_germ A (p (g • e.1)) U _ a).trans
        ((congrArg (TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of A) U a)
          (Subtype.ext (hp.map_smul g))).trans (constantStalkMap_germ A (p e.1) U e.2 a).symm) }

/-- The constant sheaf is the local system with trivial action. -/
def constantTrivialIso (A : Type) [AddCommGroup A] :
    letI := trivialAction (G := G) A
    TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A) ≅ associatedSheaf (M := A) p hp :=
  letI := trivialAction (G := G) A
  @asIso _ _ _ _ (constantTrivialComparison p hp A).hom (by
    have : ∀ e : E, IsIso ((constantTrivialComparison p hp A).stalkMap e) := fun e =>
      (ConcreteCategory.isIso_iff_bijective _).2 (constantStalkMap_bijective A (p e))
    exact (constantTrivialComparison p hp A).hom_isIso)

theorem constantTrivialIso_value (A : Type) [AddCommGroup A] (U : Opens B)
    (a : (TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of A)).presheaf.obj (op U)) (e : LiftedOpen p U) :
    letI := trivialAction (G := G) A
    (((constantTrivialIso p hp A).hom.hom.app (op U) a).val e) =
      TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of A) U a ⟨p e.1, e.2⟩ :=
  constantStalkMap_germ A (p e.1) U e.2 a

theorem constantTrivialIso_inv_value (A : Type) [AddCommGroup A] (U : Opens B)
    (y : (letI := trivialAction (G := G) A; associatedSheaf (M := A) p hp).presheaf.obj (op U)) (e : LiftedOpen p U) :
    TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of A) U
      ((constantTrivialIso p hp A).inv.hom.app (op U) y) ⟨p e.1, e.2⟩ = y.val e := by
  let := trivialAction (G := G) A
  rw [← constantTrivialIso_value p hp A U]
  have h : (constantTrivialIso p hp A).hom.hom.app (op U) ((constantTrivialIso p hp A).inv.hom.app (op U) y) = y :=
    congrArg (fun f => (f.hom.app (op U)) y) (constantTrivialIso p hp A).inv_hom_id
  rw [h]

section DualEvaluation

variable {U : Type} [AddCommGroup U] [Module ℤ U] (ρ : G →* (U ≃ₗ[ℤ] U))

/-- Tensors of sections of the dual local system with sections of the local system. -/
abbrev DualTensor (W : Opens B) :=
  (representationSheaf p hp (dualRepresentation ρ)).presheaf.obj (op W) ⊗[ℤ] (representationSheaf p hp ρ).presheaf.obj (op W)

/-- The evaluation pairing at a lift. -/
def dualEval (e : E) (W : Opens B) (hx : p e ∈ W) : DualTensor p hp ρ W →+ ℤ :=
  (contractLeft ℤ U).toAddMonoidHom.comp (tensorAddHom (sectionEval p hp (dualRepresentation ρ) e W hx) (sectionEval p hp ρ e W hx))

theorem dualEval_tmul (e : E) (W : Opens B) (hx : p e ∈ W)
    (l : (representationSheaf p hp (dualRepresentation ρ)).presheaf.obj (op W)) (s : (representationSheaf p hp ρ).presheaf.obj (op W)) :
    dualEval p hp ρ e W hx (l ⊗ₜ[ℤ] s) = l.val ⟨e, hx⟩ (s.val ⟨e, hx⟩) := rfl

/-- Restriction of tensors of dual sections with sections. -/
def dualRestrict (W W' : Opens B) (h : W ≤ W') : DualTensor p hp ρ W' →+ DualTensor p hp ρ W :=
  ((tensorPresheaf (representationSheaf p hp (dualRepresentation ρ)) (representationSheaf p hp ρ)).map (homOfLE h).op).hom

theorem dualRestrict_tmul (W W' : Opens B) (h : W ≤ W') (l : (representationSheaf p hp (dualRepresentation ρ)).presheaf.obj (op W'))
    (s : (representationSheaf p hp ρ).presheaf.obj (op W')) :
    dualRestrict p hp ρ W W' h (l ⊗ₜ[ℤ] s) = (representationSheaf p hp (dualRepresentation ρ)).presheaf.map (homOfLE h).op l ⊗ₜ[ℤ]
      (representationSheaf p hp ρ).presheaf.map (homOfLE h).op s := rfl

theorem dualEval_restrict (e : E) (W W' : Opens B) (h : W ≤ W') (hx : p e ∈ W) (t : DualTensor p hp ρ W') :
    dualEval p hp ρ e W hx (dualRestrict p hp ρ W W' h t) = dualEval p hp ρ e W' (h hx) t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a d => rw [dualRestrict_tmul, dualEval_tmul, dualEval_tmul]; rfl
  | add x y hx' hy' => rw [map_add, map_add, hx', hy', map_add]

/-- The evaluation pairing on stalks. -/
def dualStalkMap (e : E) :
    (tensorPresheaf (representationSheaf p hp (dualRepresentation ρ)) (representationSheaf p hp ρ)).stalk (p e) ⟶
      AddCommGrpCat.of ℤ :=
  stalkDesc _ (p e) (fun W hx => dualEval p hp ρ e W hx) (fun W W' h hx t => dualEval_restrict p hp ρ e W W' h hx t)

theorem dualStalkMap_germ (e : E) (W : Opens B) (hx : p e ∈ W) (t : DualTensor p hp ρ W) :
    dualStalkMap p hp ρ e ((tensorPresheaf (representationSheaf p hp (dualRepresentation ρ))
      (representationSheaf p hp ρ)).germ W (p e) hx t) = dualEval p hp ρ e W hx t := by
  unfold dualStalkMap
  exact stalkDesc_germ (tensorPresheaf (representationSheaf p hp (dualRepresentation ρ))
    (representationSheaf p hp ρ)) (p e) _ _ W hx t

theorem dualEval_isLocallyConstant (V : Opens B) (t : DualTensor p hp ρ V) :
    IsLocallyConstant fun e : LiftedOpen p V => dualEval p hp ρ e.1 V e.2 t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have hfun : (fun e : LiftedOpen p V => dualEval p hp ρ e.1 V e.2 0) = fun _ => 0 := funext fun _ => map_zero _
    rw [hfun]; exact IsLocallyConstant.const 0
  | tmul a d =>
    exact (a.val.isLocallyConstant).comp₂ (d.val.isLocallyConstant) (fun l u => l u)
  | add x y hx hy =>
    have hfun : (fun e : LiftedOpen p V => dualEval p hp ρ e.1 V e.2 (x + y)) =
        fun e => dualEval p hp ρ e.1 V e.2 x + dualEval p hp ρ e.1 V e.2 y := funext fun _ => map_add _ _ _
    rw [hfun]; exact hx.comp₂ hy (· + ·)

theorem dualEval_invariant (V : Opens B) (t : DualTensor p hp ρ V) (g : G) (e : LiftedOpen p V) :
    dualEval p hp ρ (g • e.1) V (smul_mem_lifted p hp g e) t = dualEval p hp ρ e.1 V e.2 t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a d =>
    rw [dualEval_tmul, dualEval_tmul]
    have h1 : a.val ⟨g • e.1, smul_mem_lifted p hp g e⟩ = dualRepresentation ρ g (a.val ⟨e.1, e.2⟩) := a.property g e
    have h2 : d.val ⟨g • e.1, smul_mem_lifted p hp g e⟩ = ρ g (d.val ⟨e.1, e.2⟩) := d.property g e
    rw [h1, h2, dualRepresentation_apply, LinearEquiv.symm_apply_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The evaluation pairing of the dual local system with the local system, into the trivial system. -/
def dualEvaluationComparison :
    letI := trivialAction (G := G) ℤ
    StalkComparisonData (M := ℤ) p hp
      (tensorSheaf (representationSheaf p hp (dualRepresentation ρ)) (representationSheaf p hp ρ)) :=
  letI := trivialAction (G := G) ℤ
  sheafifiedComparison p hp _ (dualStalkMap p hp ρ)
    (fun V t => by
      have hfun : (fun e : LiftedOpen p V => dualStalkMap p hp ρ e.1 ((tensorPresheaf
          (representationSheaf p hp (dualRepresentation ρ)) (representationSheaf p hp ρ)).germ V (p e.1) e.2 t)) =
          fun e => dualEval p hp ρ e.1 V e.2 t := funext fun e => dualStalkMap_germ p hp ρ e.1 V e.2 t
      rw [hfun]; exact dualEval_isLocallyConstant p hp ρ V t)
    (fun V t g e =>
      (dualStalkMap_germ p hp ρ (g • e.1) V _ t).trans ((dualEval_invariant p hp ρ V t g e).trans
        (dualStalkMap_germ p hp ρ e.1 V e.2 t).symm))

/-- The evaluation pairing of the dual local system with the local system. -/
def dualEvaluationHom :
    tensorSheaf (representationSheaf p hp (dualRepresentation ρ)) (representationSheaf p hp ρ) ⟶
      TopCat.ConstantSheaf.sheaf (TopCat.of B) (AddCommGrpCat.of ℤ) :=
  letI := trivialAction (G := G) ℤ
  (dualEvaluationComparison p hp ρ).hom ≫ (constantTrivialIso p hp ℤ).inv

theorem dualEvaluationHom_value
    (V : Opens B) (s : (representationSheaf p hp (dualRepresentation ρ)).presheaf.obj (op V))
    (t : (representationSheaf p hp ρ).presheaf.obj (op V)) (e : LiftedOpen p V) :
    TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of ℤ) V
      ((dualEvaluationHom p hp ρ).hom.app (op V) (tensorSection _ _ V s t)) ⟨p e.val,e.property⟩ = s.val e (t.val e) := by
  let := trivialAction (G := G) ℤ
  show TopCat.ConstantSheaf.sectionValue (X := TopCat.of B) (A := AddCommGrpCat.of ℤ) V
    ((constantTrivialIso p hp ℤ).inv.hom.app (op V) ((dualEvaluationComparison p hp ρ).hom.hom.app (op V)
      (tensorSection _ _ V s t))) ⟨p e.1, e.2⟩ = _
  rw [constantTrivialIso_inv_value]
  exact (sheafifiedComparison_unit p hp _ (dualStalkMap p hp ρ) _ _ V (s ⊗ₜ[ℤ] t) e).trans
    (dualStalkMap_germ p hp ρ e.1 V e.2 (s ⊗ₜ[ℤ] t))

end DualEvaluation

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

section Quotient

variable {M : Type} [AddCommGroup M] [DistribMulAction G M] (A : AddSubgroup M) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)

theorem subgroupInclusion_stalk (e : E) (y : (letI := subgroupAction A hA; associatedSheaf (M := A) p hp).presheaf.stalk (p e)) :
    letI := subgroupAction A hA
    stalkEvaluation (M := M) p hp e ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map (subgroupInclusion p hp A hA).hom y) =
      (stalkEvaluation (M := A) p hp e y).val := by
  let := subgroupAction A hA
  obtain ⟨W, hW, a, rfl⟩ := (associatedSheaf (M := A) p hp).presheaf.exists_germ_eq y
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, stalkEvaluation_germ, stalkEvaluation_germ]
  rfl

theorem quotient_zero_cond (e : E) :
    letI := subgroupAction A hA
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map (subgroupInclusion p hp A hA).hom ≫
      stalkEvaluation (M := M) p hp e ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' A) = 0 := by
  let := subgroupAction A hA
  ext y
  show QuotientAddGroup.mk (stalkEvaluation (M := M) p hp e
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map (subgroupInclusion p hp A hA).hom y)) = (0 : M ⧸ A)
  exact (congrArg (QuotientAddGroup.mk : M → M ⧸ A) (subgroupInclusion_stalk p hp A hA e y)).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (stalkEvaluation (M := A) p hp e y).property)

/-- The quotient map on stalks, read at a lift. -/
def quotientStalkCokernelMap (e : E) :
    letI := subgroupAction A hA
    cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map (subgroupInclusion p hp A hA).hom) ⟶
      AddCommGrpCat.of (M ⧸ A) :=
  letI := subgroupAction A hA
  cokernel.desc _ (stalkEvaluation (M := M) p hp e ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' A))
    (quotient_zero_cond p hp A hA e)

theorem quotientStalkCokernelMap_π (e : E) (y : (associatedSheaf (M := M) p hp).presheaf.stalk (p e)) :
    letI := subgroupAction A hA
    quotientStalkCokernelMap p hp A hA e (cokernel.π ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map
      (subgroupInclusion p hp A hA).hom) y) = QuotientAddGroup.mk (stalkEvaluation (M := M) p hp e y) := by
  let := subgroupAction A hA
  exact ConcreteCategory.congr_hom (cokernel.π_desc _ _ _) y

theorem quotientStalkCokernelMap_bijective (e : E) :
    letI := subgroupAction A hA
    Function.Bijective (quotientStalkCokernelMap p hp A hA e) := by
  let := subgroupAction A hA
  have hπ : Function.Surjective (cokernel.π ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map
      (subgroupInclusion p hp A hA).hom)) := (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := hπ z
    have hz' := (quotientStalkCokernelMap_π p hp A hA e y).symm.trans hz
    rw [QuotientAddGroup.eq_zero_iff] at hz'
    obtain ⟨a, ha⟩ := stalkEvaluation_surjective (M := A) p hp e ⟨_, hz'⟩
    have hy : (TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map (subgroupInclusion p hp A hA).hom a = y := by
      apply stalkEvaluation_injective (M := M) p hp e
      exact (subgroupInclusion_stalk p hp A hA e a).trans (congrArg Subtype.val ha)
    rw [← hy]
    exact (ConcreteCategory.congr_hom (cokernel.condition
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map (subgroupInclusion p hp A hA).hom)) a).trans rfl
  · intro m
    induction m using QuotientAddGroup.induction_on with
    | H m =>
      obtain ⟨y, hy⟩ := stalkEvaluation_surjective (M := M) p hp e m
      exact ⟨cokernel.π ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (p e)).map
        (subgroupInclusion p hp A hA).hom) y, (quotientStalkCokernelMap_π p hp A hA e y).trans (congrArg _ hy)⟩

omit [TopologicalSpace E] [Group G] [MulAction G E] in
/-- The stalk of a cokernel sheaf is the cokernel of the stalk map. -/
def cokernelStalkIso {F F' : TopCat.Sheaf AddCommGrpCat (TopCat.of B)} (f : F ⟶ F') (x : B) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).obj (cokernel f).obj ≅
      cokernel ((TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).map f.hom) :=
  PreservesCokernel.iso
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of B) ⋙ TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x) f

omit [TopologicalSpace E] [Group G] [MulAction G E] in
theorem cokernelStalkIso_π {F F' : TopCat.Sheaf AddCommGrpCat (TopCat.of B)} (f : F ⟶ F') (x : B) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).map (cokernel.π f).hom ≫ (cokernelStalkIso f x).hom =
      cokernel.π ((TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x).map f.hom) :=
  PreservesCokernel.π_iso_hom
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of B) ⋙ TopCat.Presheaf.stalkFunctor (X := TopCat.of B) AddCommGrpCat x) f

/-- The quotient map read at a lift on the stalks of the cokernel sheaf. -/
def cokernelStalkMap (e : E) :
    letI := subgroupAction A hA
    (cokernel (subgroupInclusion p hp A hA)).presheaf.stalk (p e) ⟶ AddCommGrpCat.of (M ⧸ A) :=
  letI := subgroupAction A hA
  (cokernelStalkIso (subgroupInclusion p hp A hA) (p e)).hom ≫ quotientStalkCokernelMap p hp A hA e

theorem cokernelStalkMap_germ (e : E) (V : Opens B) (hV : p e ∈ V) (s : equivariantSections (M := M) p hp V) :
    letI := subgroupAction A hA
    cokernelStalkMap p hp A hA e ((cokernel (subgroupInclusion p hp A hA)).presheaf.germ V (p e) hV
      ((cokernel.π (subgroupInclusion p hp A hA)).hom.app (op V) s)) = QuotientAddGroup.mk (s.val ⟨e, hV⟩) := by
  let := subgroupAction A hA
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply V (p e) hV (cokernel.π (subgroupInclusion p hp A hA)).hom s
  have h2 := ConcreteCategory.congr_hom (cokernelStalkIso_π (subgroupInclusion p hp A hA) (p e))
    ((associatedSheaf (M := M) p hp).presheaf.germ V (p e) hV s)
  refine (congrArg (cokernelStalkMap p hp A hA e) h1.symm).trans ?_
  refine (congrArg (quotientStalkCokernelMap p hp A hA e) h2).trans ?_
  exact (quotientStalkCokernelMap_π p hp A hA e _).trans (congrArg _ (stalkEvaluation_germ p hp e V hV s))

theorem cokernel_local (U : Opens B)
    (c : (letI := subgroupAction A hA; cokernel (subgroupInclusion p hp A hA)).presheaf.obj (op U)) (x : B) (hx : x ∈ U) :
    letI := subgroupAction A hA
    ∃ (W : Opens B) (h : W ≤ U) (_ : x ∈ W) (s : equivariantSections (M := M) p hp W),
      (cokernel (subgroupInclusion p hp A hA)).presheaf.map (homOfLE h).op c =
        (cokernel.π (subgroupInclusion p hp A hA)).hom.app (op W) s := by
  let := subgroupAction A hA
  let f := subgroupInclusion p hp A hA
  let y := (cokernel f).presheaf.germ U x hx c
  obtain ⟨w, hw⟩ := (AddCommGrpCat.epi_iff_surjective (cokernel.π ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.hom))).1
    inferInstance ((cokernelStalkIso f x).hom y)
  have hwy : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π f).hom w = y := by
    apply (ConcreteCategory.bijective_of_isIso (cokernelStalkIso f x).hom).1
    exact (ConcreteCategory.congr_hom (cokernelStalkIso_π f x) w).trans hw
  obtain ⟨V, hV, s, rfl⟩ := (associatedSheaf (M := M) p hp).presheaf.exists_germ_eq w
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV (cokernel.π f).hom s
  rw [h1] at hwy
  obtain ⟨W, hxW, iU, iV, hUV⟩ := (cokernel f).presheaf.germ_eq x hx hV c ((cokernel.π f).hom.app (op V) s) hwy.symm
  refine ⟨W, iU.le, hxW, (associatedSheaf (M := M) p hp).presheaf.map iV.op s, hUV.trans ?_⟩
  exact ConcreteCategory.congr_hom ((cokernel.π f).hom.naturality iV.op).symm s

include hp in
theorem lc_of_local {X : Type} (U : Opens B) (f : LiftedOpen p U → X)
    (h : ∀ e₀ : LiftedOpen p U, ∃ (W : Opens B) (hW : W ≤ U) (_ : p e₀.1 ∈ W) (g : LiftedOpen p W → X),
      IsLocallyConstant g ∧ ∀ e : LiftedOpen p W, f ⟨e.1, hW e.2⟩ = g e) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro e₀
  obtain ⟨W, hW, he₀, g, hg, hfg⟩ := h e₀
  let e₀' : LiftedOpen p W := ⟨e₀.1, he₀⟩
  let A' : Set (LiftedOpen p W) := {e | g e = g e₀'}
  have hA : IsOpen A' := hg.isOpen_fiber _
  have hA' : IsOpen (Subtype.val '' A') := (W.isOpen.preimage hp.continuous).isOpenMap_subtype_val _ hA
  refine ⟨Subtype.val ⁻¹' (Subtype.val '' A'), hA'.preimage continuous_subtype_val, ⟨e₀', rfl, rfl⟩, ?_⟩
  rintro e ⟨e', he', hee'⟩
  have h1 : f e = g e' := by
    rw [← hfg e']
    congr 1
    exact Subtype.ext hee'.symm
  rw [h1, he', ← hfg e₀']

theorem quotientCokernel_lc (U : Opens B)
    (c : (letI := subgroupAction A hA; cokernel (subgroupInclusion p hp A hA)).presheaf.obj (op U)) :
    letI := subgroupAction A hA
    IsLocallyConstant fun e : LiftedOpen p U =>
      cokernelStalkMap p hp A hA e.1 ((cokernel (subgroupInclusion p hp A hA)).presheaf.germ U (p e.1) e.2 c) := by
  let := subgroupAction A hA
  apply lc_of_local p hp U
  intro e₀
  obtain ⟨W, hW, he₀, s, hs⟩ := cokernel_local p hp A hA U c (p e₀.1) e₀.2
  refine ⟨W, hW, he₀, fun e => QuotientAddGroup.mk (s.val e), s.val.isLocallyConstant.comp_continuous continuous_id |>.comp
    (fun m => (QuotientAddGroup.mk m : M ⧸ A)) |> fun h => ?_, fun e => ?_⟩
  · exact (s.val.isLocallyConstant).comp _
  · have h1 := TopCat.Presheaf.germ_res_apply (cokernel (subgroupInclusion p hp A hA)).presheaf (homOfLE hW) (p e.1) e.2 c
    refine (congrArg (cokernelStalkMap p hp A hA e.1) h1.symm).trans ?_
    rw [hs]
    exact cokernelStalkMap_germ p hp A hA e.1 W e.2 s

theorem quotientCokernel_eq (U : Opens B)
    (c : (letI := subgroupAction A hA; cokernel (subgroupInclusion p hp A hA)).presheaf.obj (op U)) (g : G)
    (e : LiftedOpen p U) :
    letI := subgroupAction A hA
    letI := quotientAction A hA
    cokernelStalkMap p hp A hA (g • e.1) ((cokernel (subgroupInclusion p hp A hA)).presheaf.germ U (p (g • e.1))
      (smul_mem_lifted p hp g e) c) =
      g • cokernelStalkMap p hp A hA e.1 ((cokernel (subgroupInclusion p hp A hA)).presheaf.germ U (p e.1) e.2 c) := by
  let := subgroupAction A hA
  let := quotientAction A hA
  obtain ⟨W, hW, he, s, hs⟩ := cokernel_local p hp A hA U c (p e.1) e.2
  have hv : ∀ (x : E) (hxU : p x ∈ U) (hxW : p x ∈ W),
      cokernelStalkMap p hp A hA x ((cokernel (subgroupInclusion p hp A hA)).presheaf.germ U (p x) hxU c) =
        QuotientAddGroup.mk (s.val ⟨x, hxW⟩) := by
    intro x hxU hxW
    have h1 := TopCat.Presheaf.germ_res_apply (cokernel (subgroupInclusion p hp A hA)).presheaf (homOfLE hW) (p x) hxW c
    refine (congrArg (cokernelStalkMap p hp A hA x) h1.symm).trans ?_
    rw [hs]
    exact cokernelStalkMap_germ p hp A hA x W hxW s
  have hW' : p (g • e.1) ∈ W := by rw [hp.map_smul]; exact he
  rw [hv _ _ hW', hv _ _ he]
  have h2 : s.val ⟨g • e.1, hW'⟩ = g • s.val ⟨e.1, he⟩ := s.property g ⟨e.1, he⟩
  rw [h2]
  rfl

/-- The comparison data of the quotient of local systems. -/
def quotientComparison :
    letI := subgroupAction A hA
    letI := quotientAction A hA
    StalkComparisonData (M := M ⧸ A) p hp (cokernel (subgroupInclusion p hp A hA)) :=
  letI := subgroupAction A hA
  letI := quotientAction A hA
  { stalkMap := cokernelStalkMap p hp A hA
    section_isLocallyConstant := quotientCokernel_lc p hp A hA
    section_equivariant := quotientCokernel_eq p hp A hA }

/-- The cokernel of the inclusion of an invariant subgroup is the local system of the quotient. -/
def associatedQuotientIso :
    letI := quotientAction A hA
    cokernel (subgroupInclusion p hp A hA) ≅ associatedSheaf (M := M ⧸ A) p hp :=
  letI := subgroupAction A hA
  letI := quotientAction A hA
  @asIso _ _ _ _ (quotientComparison p hp A hA).hom (by
    have : ∀ e : E, IsIso ((quotientComparison p hp A hA).stalkMap e) := fun e => by
      have h2 : IsIso (quotientStalkCokernelMap p hp A hA e) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (quotientStalkCokernelMap_bijective p hp A hA e)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (cokernelStalkIso (subgroupInclusion p hp A hA) (p e))) h2
    exact (quotientComparison p hp A hA).hom_isIso)

theorem associatedQuotientIso_square :
    letI := quotientAction A hA
    cokernel.π (subgroupInclusion p hp A hA) ≫ (associatedQuotientIso p hp A hA).hom = quotientHom p hp A hA := by
  let := subgroupAction A hA
  let := quotientAction A hA
  apply ObjectProperty.hom_ext
  ext U s
  apply Subtype.ext
  refine LocallyConstant.ext fun e => ?_
  exact cokernelStalkMap_germ p hp A hA e.1 (unop U) e.2 s

end Quotient

end PrincipalCoverLocalSystem

namespace PrincipalCoverLocalSystem
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
variable (p : E → B) (hp : IsQuotientCoveringMap p G)

section EndTensor

variable {S : Type} [AddCommGroup S] [Module ℂ S] (ρ : G →* (S ≃ₗ[ℂ] S))

/-- Evaluation of sections of a complex local system at a lift, as a complex linear map. -/
def complexSectionEval {T : Type} [AddCommGroup T] [Module ℂ T] (τ : G →* (T ≃ₗ[ℂ] T)) (e : E) (W : Opens B)
    (hx : p e ∈ W) : (representationSheaf p hp τ).presheaf.obj (op W) →ₗ[ℂ] T where
  toFun s := s.val ⟨e, hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complex tensors of sections of a local system with sections of its dual. -/
abbrev EndTensor (W : Opens B) :=
  (representationSheaf p hp ρ).presheaf.obj (op W) ⊗[ℂ]
    (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.obj (op W)

/-- The values at a lift of complex tensors of sections. -/
def endPairEval (e : E) (W : Opens B) (hx : p e ∈ W) : EndTensor p hp ρ W →ₗ[ℂ] S ⊗[ℂ] Module.Dual ℂ S :=
  TensorProduct.map (complexSectionEval p hp ρ e W hx) (complexSectionEval p hp (complexDualRepresentation ρ) e W hx)

theorem endPairEval_tmul (e : E) (W : Opens B) (hx : p e ∈ W) (a : (representationSheaf p hp ρ).presheaf.obj (op W))
    (b : (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.obj (op W)) :
    endPairEval p hp ρ e W hx (a ⊗ₜ[ℂ] b) = a.val ⟨e, hx⟩ ⊗ₜ[ℂ] b.val ⟨e, hx⟩ := rfl

/-- Restriction of complex tensors of sections. -/
def endRestrict (W W' : Opens B) (h : W ≤ W') : EndTensor p hp ρ W' →+ EndTensor p hp ρ W :=
  ((complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).map (homOfLE h).op).hom

theorem endRestrict_tmul (W W' : Opens B) (h : W ≤ W') (a : (representationSheaf p hp ρ).presheaf.obj (op W'))
    (b : (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.obj (op W')) :
    endRestrict p hp ρ W W' h (a ⊗ₜ[ℂ] b) = (representationSheaf p hp ρ).presheaf.map (homOfLE h).op a ⊗ₜ[ℂ]
      (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.map (homOfLE h).op b := rfl

theorem endPairEval_restrict (e : E) (W W' : Opens B) (h : W ≤ W') (hx : p e ∈ W) (t : EndTensor p hp ρ W') :
    endPairEval p hp ρ e W hx (endRestrict p hp ρ W W' h t) = endPairEval p hp ρ e W' (h hx) t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b => rw [endRestrict_tmul, endPairEval_tmul, endPairEval_tmul]; rfl
  | add x y hx' hy' => rw [map_add, map_add, hx', hy', map_add]

variable [Module.Free ℂ S] [Module.Finite ℂ S]

/-- The endomorphism at a lift of a complex tensor of sections. -/
def endEval (e : E) (W : Opens B) (hx : p e ∈ W) : EndTensor p hp ρ W →+ Module.End ℂ S :=
  ((RightComplexification.tensorEvaluation (S := S)).toLinearMap ∘ₗ endPairEval p hp ρ e W hx).toAddMonoidHom

theorem endEval_eq (e : E) (W : Opens B) (hx : p e ∈ W) (t : EndTensor p hp ρ W) :
    endEval p hp ρ e W hx t = RightComplexification.tensorEvaluation (endPairEval p hp ρ e W hx t) := rfl

/-- The endomorphism at a lift, on stalks. -/
def endStalkMap (e : E) :
    (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).stalk (p e) ⟶ AddCommGrpCat.of (Module.End ℂ S) :=
  stalkDesc _ (p e) (fun W hx => endEval p hp ρ e W hx) (fun W W' h hx t =>
    congrArg RightComplexification.tensorEvaluation (endPairEval_restrict p hp ρ e W W' h hx t))

theorem endStalkMap_germ (e : E) (W : Opens B) (hx : p e ∈ W) (t : EndTensor p hp ρ W) :
    endStalkMap p hp ρ e ((complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).germ W (p e) hx t) =
      endEval p hp ρ e W hx t := by
  unfold endStalkMap
  exact stalkDesc_germ (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)) (p e) _ _ W hx t

theorem endEval_isLocallyConstant (V : Opens B) (t : EndTensor p hp ρ V) :
    IsLocallyConstant fun e : LiftedOpen p V => endEval p hp ρ e.1 V e.2 t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have hfun : (fun e : LiftedOpen p V => endEval p hp ρ e.1 V e.2 0) = fun _ => 0 := funext fun _ => map_zero _
    rw [hfun]; exact IsLocallyConstant.const 0
  | tmul a b =>
    exact (a.val.isLocallyConstant).comp₂ (b.val.isLocallyConstant)
      (fun u l => RightComplexification.tensorEvaluation (u ⊗ₜ[ℂ] l))
  | add x y hx hy =>
    have hfun : (fun e : LiftedOpen p V => endEval p hp ρ e.1 V e.2 (x + y)) =
        fun e => endEval p hp ρ e.1 V e.2 x + endEval p hp ρ e.1 V e.2 y := funext fun _ => map_add _ _ _
    rw [hfun]; exact hx.comp₂ hy (· + ·)

theorem endEval_equivariant (V : Opens B) (t : EndTensor p hp ρ V) (g : G) (e : LiftedOpen p V) :
    endEval p hp ρ (g • e.1) V (smul_mem_lifted p hp g e) t = endRepresentation ρ g (endEval p hp ρ e.1 V e.2 t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b =>
    rw [endEval_eq, endEval_eq, endPairEval_tmul, endPairEval_tmul]
    have h1 : a.val ⟨g • e.1, smul_mem_lifted p hp g e⟩ = ρ g (a.val ⟨e.1, e.2⟩) := a.property g e
    have h2 : b.val ⟨g • e.1, smul_mem_lifted p hp g e⟩ = complexDualRepresentation ρ g (b.val ⟨e.1, e.2⟩) :=
      b.property g e
    rw [h1, h2]
    refine LinearMap.ext fun v => ?_
    rw [RightComplexification.tensorEvaluation_value, endRepresentation_value, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, RightComplexification.tensorEvaluation_value,
      complexDualRepresentation_value, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

omit [Module.Free ℂ S] [Module.Finite ℂ S] in
/-- Constant sections of a complex local system, as a complex linear map. -/
def complexLocalConst {T : Type} [AddCommGroup T] [Module ℂ T] (τ : G →* (T ≃ₗ[ℂ] T))
    (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (W : Opens B) (hW : W ≤ W₀) :
    T →ₗ[ℂ] (representationSheaf p hp τ).presheaf.obj (op W) :=
  letI := representationAction τ
  { toFun := fun m => localConst (M := T) p hp W₀ σ hσ W hW m
    map_add' := localConst_add p hp W₀ σ hσ W hW
    map_smul' := fun z m => by
      apply (sectionTrivializationValues p hp W₀ σ hσ W hW).injective
      refine LocallyConstant.ext fun x => ?_
      rw [localConst_values]
      show z • m = z • (localConst (M := T) p hp W₀ σ hσ W hW m).val ⟨σ ⟨x.val, hW x.property⟩, _⟩
      rw [show (localConst (M := T) p hp W₀ σ hσ W hW m).val ⟨σ ⟨x.val, hW x.property⟩,
        section_mem_lifted p W₀ σ hσ W hW x⟩ = m from localConst_values p hp W₀ σ hσ W hW m x] }

omit [Module.Free ℂ S] [Module.Finite ℂ S] in
/-- Constant complex tensors over a neighbourhood trivialized by a section of the cover. -/
def endTheta (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (W : Opens B) (hW : W ≤ W₀) :
    S ⊗[ℂ] Module.Dual ℂ S →ₗ[ℂ] EndTensor p hp ρ W :=
  TensorProduct.map (complexLocalConst p hp ρ W₀ σ hσ W hW)
    (complexLocalConst p hp (complexDualRepresentation ρ) W₀ σ hσ W hW)

omit [Module.Free ℂ S] [Module.Finite ℂ S] in
theorem endTheta_restrict (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (W W' : Opens B)
    (hW : W ≤ W₀) (h : W' ≤ W) (y : S ⊗[ℂ] Module.Dual ℂ S) :
    endRestrict p hp ρ W' W h (endTheta p hp ρ W₀ σ hσ W hW y) = endTheta p hp ρ W₀ σ hσ W' (h.trans hW) y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul u l =>
    let := representationAction ρ
    let := representationAction (complexDualRepresentation ρ)
    exact (endRestrict_tmul p hp ρ W' W h _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·)
      (localConst_restrict (M := S) p hp W₀ σ hσ W W' hW h u)
      (localConst_restrict (M := Module.Dual ℂ S) p hp W₀ σ hσ W W' hW h l))
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

omit [Module.Free ℂ S] [Module.Finite ℂ S] in
theorem end_local_claim (W₀ : Opens B) (σ : C(W₀, E)) (hσ : ∀ x, p (σ x) = x.val) (e : E) (he₀ : p e ∈ W₀)
    (hσe : σ ⟨p e, he₀⟩ = e) (W : Opens B) (hW : W ≤ W₀) (he : p e ∈ W) (t : EndTensor p hp ρ W) :
    ∃ (W' : Opens B) (h : W' ≤ W) (_ : p e ∈ W'),
      endRestrict p hp ρ W' W h t = endTheta p hp ρ W₀ σ hσ W' (h.trans hW) (endPairEval p hp ρ e W he t) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨W, le_rfl, he, by rw [map_zero, map_zero, map_zero]⟩
  | tmul a b =>
    let := representationAction ρ
    let := representationAction (complexDualRepresentation ρ)
    obtain ⟨W₁, h₁, he₁, ha⟩ := local_eq_localConst (M := S) p hp W₀ σ hσ W hW a (p e) he
    obtain ⟨W₂, h₂, he₂, hb⟩ := local_eq_localConst (M := Module.Dual ℂ S) p hp W₀ σ hσ W hW b (p e) he
    refine ⟨W₁ ⊓ W₂, inf_le_left.trans h₁, ⟨he₁, he₂⟩, ?_⟩
    have hq : (⟨σ ⟨p e, hW he⟩, section_mem_lifted p W₀ σ hσ W hW ⟨p e, he⟩⟩ : LiftedOpen p W) = ⟨e, he⟩ :=
      Subtype.ext hσe
    have hvalA : sectionTrivializationValues (M := S) p hp W₀ σ hσ W hW a ⟨p e, he⟩ = a.val ⟨e, he⟩ := by
      show a.val ⟨σ ⟨p e, hW he⟩, _⟩ = _
      rw [hq]
    have hvalB : sectionTrivializationValues (M := Module.Dual ℂ S) p hp W₀ σ hσ W hW b ⟨p e, he⟩ = b.val ⟨e, he⟩ := by
      show b.val ⟨σ ⟨p e, hW he⟩, _⟩ = _
      rw [hq]
    have hA : (representationSheaf p hp ρ).presheaf.map (homOfLE (inf_le_left.trans h₁ : W₁ ⊓ W₂ ≤ W)).op a =
        localConst (M := S) p hp W₀ σ hσ (W₁ ⊓ W₂) ((inf_le_left.trans h₁).trans hW) (a.val ⟨e, he⟩) := by
      have h1 := congrArg (restrict (M := S) p hp (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) ha
      rw [localConst_restrict, hvalA] at h1
      exact h1
    have hB : (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.map
        (homOfLE (inf_le_left.trans h₁ : W₁ ⊓ W₂ ≤ W)).op b =
        localConst (M := Module.Dual ℂ S) p hp W₀ σ hσ (W₁ ⊓ W₂) ((inf_le_left.trans h₁).trans hW) (b.val ⟨e, he⟩) := by
      have h1 := congrArg (restrict (M := Module.Dual ℂ S) p hp (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) hb
      rw [localConst_restrict, hvalB] at h1
      exact h1
    rw [endPairEval_tmul]
    exact (endRestrict_tmul p hp ρ (W₁ ⊓ W₂) W _ a b).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) hA hB)
  | add x y hx hy =>
    obtain ⟨W₁, h₁, he₁, hx'⟩ := hx
    obtain ⟨W₂, h₂, he₂, hy'⟩ := hy
    refine ⟨W₁ ⊓ W₂, inf_le_left.trans h₁, ⟨he₁, he₂⟩, ?_⟩
    have r1 : endRestrict p hp ρ (W₁ ⊓ W₂) W (inf_le_left.trans h₁) x =
        endRestrict p hp ρ (W₁ ⊓ W₂) W₁ inf_le_left (endRestrict p hp ρ W₁ W h₁ x) :=
      (ConcreteCategory.congr_hom ((complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).map_comp (homOfLE h₁).op
          (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op) x)
    have r2 : endRestrict p hp ρ (W₁ ⊓ W₂) W (inf_le_left.trans h₁) y =
        endRestrict p hp ρ (W₁ ⊓ W₂) W₂ inf_le_right (endRestrict p hp ρ W₂ W h₂ y) :=
      (ConcreteCategory.congr_hom ((complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).map_comp (homOfLE h₂).op
          (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op) y)
    rw [map_add, r1, r2, hx', hy', endTheta_restrict, endTheta_restrict, map_add, map_add]

theorem endStalkMap_injective (e : E) : Function.Injective (endStalkMap p hp ρ e) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨W₀, σ, hσ, he₀, hσe⟩ := exists_local_section p hp e
  obtain ⟨W'', hW'', t, rfl⟩ := (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).exists_germ_eq x
  have hW : p e ∈ W'' ⊓ W₀ := ⟨hW'', he₀⟩
  obtain ⟨W', h, he', hrest⟩ := end_local_claim p hp ρ W₀ σ hσ e he₀ hσe (W'' ⊓ W₀) inf_le_right hW
    (endRestrict p hp ρ (W'' ⊓ W₀) W'' inf_le_left t)
  have hz0 : endEval p hp ρ e W'' hW'' t = 0 := (endStalkMap_germ p hp ρ e W'' hW'' t).symm.trans hx
  have hz : endPairEval p hp ρ e (W'' ⊓ W₀) hW (endRestrict p hp ρ (W'' ⊓ W₀) W'' inf_le_left t) = 0 :=
    (endPairEval_restrict p hp ρ e _ _ inf_le_left hW t).trans
      ((RightComplexification.tensorEvaluation (S := S)).injective (hz0.trans (map_zero _).symm))
  rw [hz, map_zero] at hrest
  have h1 := TopCat.Presheaf.germ_res_apply (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ))
    (homOfLE (h.trans inf_le_left)) (p e) he' t
  rw [← h1]
  have h2 : (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).map (homOfLE (h.trans inf_le_left)).op t = 0 :=
    (ConcreteCategory.congr_hom ((complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).map_comp
      (homOfLE (inf_le_left : W'' ⊓ W₀ ≤ W'')).op (homOfLE h).op) t).trans hrest
  rw [h2, map_zero]

theorem endStalkMap_surjective (e : E) : Function.Surjective (endStalkMap p hp ρ e) := by
  intro A
  obtain ⟨y, rfl⟩ := (RightComplexification.tensorEvaluation (S := S)).surjective A
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul u l =>
    let := representationAction ρ
    let := representationAction (complexDualRepresentation ρ)
    obtain ⟨x₁, hx₁⟩ := stalkEvaluation_surjective (M := S) p hp e u
    obtain ⟨W₁, hW₁, a, rfl⟩ := (representationSheaf p hp ρ).presheaf.exists_germ_eq x₁
    obtain ⟨x₂, hx₂⟩ := stalkEvaluation_surjective (M := Module.Dual ℂ S) p hp e l
    obtain ⟨W₂, hW₂, b, rfl⟩ := (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.exists_germ_eq x₂
    have ha : a.val ⟨e, hW₁⟩ = u := (stalkEvaluation_germ p hp e W₁ hW₁ a).symm.trans hx₁
    have hb : b.val ⟨e, hW₂⟩ = l := (stalkEvaluation_germ p hp e W₂ hW₂ b).symm.trans hx₂
    refine ⟨(complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).germ (W₁ ⊓ W₂) (p e) ⟨hW₁, hW₂⟩
      ((representationSheaf p hp ρ).presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op a ⊗ₜ[ℂ]
        (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op b), ?_⟩
    exact (endStalkMap_germ p hp ρ e _ _ _).trans
      (congrArg RightComplexification.tensorEvaluation (congrArg₂ (· ⊗ₜ[ℂ] ·) ha hb))
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

/-- The comparison data of the endomorphism local system. -/
def endComparison :
    letI := representationAction (endRepresentation ρ)
    StalkComparisonData (M := Module.End ℂ S) p hp (complexTensorSheaf p hp ρ (complexDualRepresentation ρ)) :=
  letI := representationAction (endRepresentation ρ)
  sheafifiedComparison p hp _ (endStalkMap p hp ρ)
    (fun V t => by
      have hfun : (fun e : LiftedOpen p V => endStalkMap p hp ρ e.1
          ((complexTensorPresheaf p hp ρ (complexDualRepresentation ρ)).germ V (p e.1) e.2 t)) =
          fun e => endEval p hp ρ e.1 V e.2 t := funext fun e => endStalkMap_germ p hp ρ e.1 V e.2 t
      rw [hfun]; exact endEval_isLocallyConstant p hp ρ V t)
    (fun V t g e =>
      (endStalkMap_germ p hp ρ (g • e.1) V _ t).trans ((endEval_equivariant p hp ρ V t g e).trans
        (congrArg (endRepresentation ρ g) (endStalkMap_germ p hp ρ e.1 V e.2 t).symm)))

end EndTensor

section EndTensorIso

variable {S : Type} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S]
  (ρ : G →* (S ≃ₗ[ℂ] S))

/-- The complex tensor product of a local system with its dual is the local system of endomorphisms. -/
def tensorEndSheafIso :
    complexTensorSheaf p hp ρ (complexDualRepresentation ρ) ≅ representationSheaf p hp (endRepresentation ρ) :=
  letI := representationAction (endRepresentation ρ)
  @asIso _ _ _ _ (endComparison p hp ρ).hom
    (sheafifiedComparison_isIso p hp _ (endStalkMap p hp ρ) _ _
      fun e => ⟨endStalkMap_injective p hp ρ e, endStalkMap_surjective p hp ρ e⟩)

theorem tensorEndSheafIso_value
    (U : Opens B) (s : (representationSheaf p hp ρ).presheaf.obj (op U))
    (l : (representationSheaf p hp (complexDualRepresentation ρ)).presheaf.obj (op U)) (e : LiftedOpen p U) (v : S) :
    (((tensorEndSheafIso p hp ρ).hom.hom.app (op U)
      ((TopCat.SheafificationLocal.unit (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ))).app (op U)
        (s ⊗ₜ[ℂ] l))).val e) v = l.val e v • s.val e := by
  let := representationAction (endRepresentation ρ)
  have h : ((endComparison p hp ρ).hom.hom.app (op U)
      ((TopCat.SheafificationLocal.unit (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ))).app (op U)
        (s ⊗ₜ[ℂ] l))).val e = endEval p hp ρ e.1 U e.2 (s ⊗ₜ[ℂ] l) :=
    (sheafifiedComparison_unit p hp _ (endStalkMap p hp ρ) _ _ U (s ⊗ₜ[ℂ] l) e).trans
      (endStalkMap_germ p hp ρ e.1 U e.2 (s ⊗ₜ[ℂ] l))
  show (((endComparison p hp ρ).hom.hom.app (op U)
      ((TopCat.SheafificationLocal.unit (complexTensorPresheaf p hp ρ (complexDualRepresentation ρ))).app (op U)
        (s ⊗ₜ[ℂ] l))).val e) v = _
  rw [h, endEval_eq, endPairEval_tmul, RightComplexification.tensorEvaluation_value]

end EndTensorIso

end PrincipalCoverLocalSystem
