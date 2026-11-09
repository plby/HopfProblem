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
  letI := restrictedMulAction p hp U
  exact congrArg Subtype.val (sectionCoordinate_smul_section (restrictedProjection p U)
    (restrictedProjection_isQuotientCoveringMap p hp U) (restrictedCoverSection p U σ hσ)
    (restrictedProjection_restrictedCoverSection p U σ hσ) e)

theorem localCoordinate_smul (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) (g : G) (e : LiftedOpen p U) :
    localCoordinate p hp U σ hσ (liftedAction p hp U g e) = g * localCoordinate p hp U σ hσ e := by
  letI := restrictedMulAction p hp U
  exact sectionCoordinate_smul (restrictedProjection p U)
    (restrictedProjection_isQuotientCoveringMap p hp U) (restrictedCoverSection p U σ hσ)
    (restrictedProjection_restrictedCoverSection p U σ hσ) g e

theorem localCoordinate_isLocallyConstant (U : Opens B) (σ : C(U,E)) (hσ : ∀ x, p (σ x) = x.val) :
    IsLocallyConstant (localCoordinate p hp U σ hσ) := by
  letI := restrictedMulAction p hp U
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

/-- The tensor product of two additive maps into a tensor product over `ℤ`. -/
def tensorAddHom {M N U V : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U] [Module ℤ U]
    [AddCommGroup V] [Module ℤ V] (a : M →+ U) (b : N →+ V) : M ⊗[ℤ] N →+ U ⊗[ℤ] V :=
  TensorProduct.liftAddHom
    { toFun := fun m => ((TensorProduct.mk ℤ U V (a m)).toAddMonoidHom).comp b
      map_zero' := by ext n; simp
      map_add' := fun m m' => by ext n; simp }
    (fun r m n => by
      change a (r • m) ⊗ₜ[ℤ] b n = a m ⊗ₜ[ℤ] b (r • n)
      rw [map_zsmul, map_zsmul]
      exact (map_zsmul (AddMonoidHom.mk' (fun u : U => u ⊗ₜ[ℤ] b n) fun u u' => TensorProduct.add_tmul u u' (b n)) r (a m)).trans
        (map_zsmul (AddMonoidHom.mk' (fun v : V => a m ⊗ₜ[ℤ] v) fun v v' => TensorProduct.tmul_add (a m) v v') r (b n)).symm)

theorem tensorAddHom_tmul {M N U V : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U] [Module ℤ U]
    [AddCommGroup V] [Module ℤ V] (a : M →+ U) (b : N →+ V) (m : M) (n : N) :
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
  letI := representationAction ρ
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

end Scalar

end PrincipalCoverLocalSystem
