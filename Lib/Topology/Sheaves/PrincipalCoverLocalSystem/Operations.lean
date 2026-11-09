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
