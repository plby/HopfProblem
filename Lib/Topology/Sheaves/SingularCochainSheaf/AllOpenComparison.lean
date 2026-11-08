/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.SingularCochainSheaf.ResolutionPositive
public import Lib.Topology.Sheaves.SingularCochainSheaf.BarycentricSmallChains
public import Lib.Topology.Sheaves.SingularCochainSheaf.GlobalUnitPositive
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Singular-cochain sheaves and their sections on every open

Let `𝒮^•_X` be the sheafification of the singular cochains of `X`.  When every open subspace of
the Hausdorff space `X` is paracompact, each `𝒮^n_X` is flasque, so the resolution of the
constant sheaf by `𝒮^•_X` on a locally contractible `X` is acyclic for global sections.
Moreover, on every open `U` the sheafification unit `S^•(U) → Γ(U, 𝒮^•_X)` is a
quasi-isomorphism, compatibly with restriction: restricting to the open subspace `U`
identifies `Γ(U, 𝒮^•_X)` with `Γ(U, 𝒮^•_U)`, where the global comparison applies.

## References

* [G. E. Bredon, *Sheaf theory*][bredon97], III.1.
* [F. W. Warner, *Foundations of differentiable manifolds and Lie groups*][warner83], 5.32.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace
universe u v w

namespace TopCat.SingularCochainSheaf

/-- The complex `Γ(U, 𝒮^•_X)` of sections over an open `U` of the singular-cochain sheaves. -/
abbrev sectionsComplexOnOpen (X : TopCat.{0}) (A : AddCommGrpCat.{0}) (U : Opens X) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  { X := fun n => (TopCat.SingularCochainSheaf.sheaf X A n).obj.obj (op U)
    d := fun i j => (TopCat.SingularCochainSheaf.sheafDifferential X A i j).hom.app (op U)
    shape := fun i j hij => by
      exact congrArg (fun f => f.hom.app (op U))
        ((TopCat.SingularCochainSheaf.complexSheaf X A).shape i j hij)
    d_comp_d' := fun i j k _ _ => by
      exact congrArg (fun f => f.hom.app (op U))
        ((TopCat.SingularCochainSheaf.complexSheaf X A).d_comp_d i j k) }

/-- The sheafification unit `S^•(U; A) → Γ(U, 𝒮^•_X)` as a map of cochain complexes. -/
def comparisonOnOpen (X : TopCat.{0}) (A : AddCommGrpCat.{0}) (U : Opens X) :
    AlgebraicTopology.SingularCochains.complex U A ⟶ sectionsComplexOnOpen X A U :=
  { f := fun n => (TopCat.SingularCochainSheaf.unit X A n).app (op U)
    comm' := fun i j _ =>
      NatTrans.congr_app (TopCat.SingularCochainSheaf.unit_d X A i j) (op U) }

/-- In each degree the comparison on `U` is the sheafification unit over `U`. -/
theorem comparisonOnOpen_f (X : TopCat.{0}) (A : AddCommGrpCat.{0}) (U : Opens X) (n : ℕ) :
    (comparisonOnOpen X A U).f n = (TopCat.SingularCochainSheaf.unit X A n).app (op U) :=
  rfl

/-- The comparisons on two opens commute with restriction. -/
theorem comparisonOnOpen_restrict (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    (TopCat.SingularCochainSheaf.presheaf X A n).map i.op ≫ (comparisonOnOpen X A U).f n =
      (comparisonOnOpen X A V).f n ≫ (TopCat.SingularCochainSheaf.sheaf X A n).obj.map i.op := by
  exact (TopCat.SingularCochainSheaf.unit X A n).naturality i.op

/-- A Hausdorff space all of whose open subspaces are paracompact has normal open subspaces. -/
theorem normalSpace_opens_of_hereditarily_paracompact (X : TopCat.{0}) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] (V : Opens X) : NormalSpace V :=
  inferInstance

/-- On a Hausdorff space all of whose open subspaces are paracompact, the singular-cochain
sheaves `𝒮^n_X` are flasque (Bredon, *Sheaf theory* III.1). -/
theorem isFlasque_of_hereditarily_paracompact (X : TopCat.{0}) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] (A : AddCommGrpCat.{0}) (n : ℕ) :
    (TopCat.SingularCochainSheaf.sheaf X A n).IsFlasque := by
  have := normalSpace_opens_of_hereditarily_paracompact X
  exact OpenRestriction.isFlasque_of_open_normal_paracompact A n

/-- On a locally contractible Hausdorff space all of whose open subspaces are paracompact, the
singular-cochain resolution of the constant sheaf is acyclic for global sections. -/
theorem resolution_isAcyclic_of_hereditarily_paracompact (X : TopCat.{0}) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] (hLC : LocallyContractibleSpace X)
    (A : AddCommGrpCat.{0}) :
    TopCat.SheafCohomology.AcyclicResolution.IsAcyclic
      (TopCat.SingularCochainSheaf.resolution X A hLC) := by
  intro i q hq
  have := isFlasque_of_hereditarily_paracompact X A i
  exact TopCat.SheafCohomology.subsingleton_h_of_isFlasque (sheaf X A i) q hq

section OpenSubspace

variable {X : TopCat.{0}} (A : AddCommGrpCat.{0}) (U : Opens X)

/-- Sections of `𝒮^n_X` over `U` are global sections of the singular-cochain sheaf `𝒮^n_U` of
the open subspace `U`. -/
def sectionsOnOpenIso (n : ℕ) :
    (sheaf X A n).obj.obj (op U) ≅ (sheaf (TopCat.of U) A n).obj.obj (op ⊤) :=
  (sheaf X A n).obj.mapIso
      (eqToIso (congrArg op (TopCat.Sheaf.OpenRestriction.openImage_top U).symm)) ≪≫
    ((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of U)).mapIso
      (OpenRestriction.sheafIso U A n)).app (op (⊤ : Opens U))

set_option backward.isDefEq.respectTransparency false in
/-- Under the identification of sections over `U` with global sections over the subspace `U`,
the sheafification unit over `U` becomes the global comparison of the subspace. -/
theorem sectionsOnOpenIso_unit (n : ℕ) (t : (presheaf X A n).obj (op U)) :
    (sectionsOnOpenIso A U n).hom ((unit X A n).app (op U) t) =
      globalCochainUnit (TopCat.of U) A n t := by
  let h : op U ⟶ op ((TopCat.Sheaf.OpenRestriction.openImage U).obj ⊤) :=
    eqToHom (congrArg op (TopCat.Sheaf.OpenRestriction.openImage_top U).symm)
  have hnat : (sheaf X A n).obj.map h ((unit X A n).app (op U) t) =
      (unit X A n).app _ ((presheaf X A n).map h t) :=
    (congrArg (fun q => q t) ((unit X A n).naturality h)).symm
  change (OpenRestriction.sheafIso U A n).hom.hom.app (op ⊤)
      ((sheaf X A n).obj.map h ((unit X A n).app (op U) t)) = _
  rw [hnat, OpenRestriction.unit_sheafIso_hom_app]
  change (unit (TopCat.of U) A n).app (op ⊤) _ =
    (unit (TopCat.of U) A n).app (op ⊤)
      ((AlgebraicTopology.SingularCochains.pullback A
        (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens (TopCat.of U)), TopCat.of U))).f n t)
  congr 1
  let a : C((TopCat.Sheaf.OpenRestriction.openImage U).obj ⊤, U) :=
    ((Opens.toTopCat X).map h.unop).hom
  have hcomp : a.comp (OpenRestriction.openImageMap U ⊤) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens (TopCat.of U)), TopCat.of U)) := by
    ext x
    rfl
  have hpb : (AlgebraicTopology.SingularCochains.pullback A
        (a.comp (OpenRestriction.openImageMap U ⊤))).f n t =
      (AlgebraicTopology.SingularCochains.pullback A (OpenRestriction.openImageMap U ⊤)).f n
        ((AlgebraicTopology.SingularCochains.pullback A a).f n t) := by
    rw [AlgebraicTopology.SingularCochains.pullback_comp]
    rfl
  rw [hcomp] at hpb
  exact hpb.symm

variable [NormalSpace U] [ParacompactSpace U]

/-- The identification `Γ(U, 𝒮^•_X) ≅ Γ(U, 𝒮^•_U)` as a map of cochain complexes. -/
def sectionsOnOpenMap :
    sectionsComplexOnOpen X A U ⟶ globalCochainComplex (TopCat.of U) A where
  f n := (sectionsOnOpenIso A U n).hom
  comm' i j _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    obtain ⟨t, rfl⟩ := OpenRestriction.unit_app_surjective U A i s
    have hd := congrArg (fun q => q t) (NatTrans.congr_app (unit_d X A i j) (op U))
    change (unit X A i ≫ (sheafDifferential X A i j).hom).app (op U) t =
      (differential X A i j ≫ unit X A j).app (op U) t at hd
    change (globalCochainComplex (TopCat.of U) A).d i j
        ((sectionsOnOpenIso A U i).hom ((unit X A i).app (op U) t)) =
      (sectionsOnOpenIso A U j).hom
        ((sheafDifferential X A i j).hom.app (op U) ((unit X A i).app (op U) t))
    have hd' : (sheafDifferential X A i j).hom.app (op U) ((unit X A i).app (op U) t) =
        (unit X A j).app (op U) ((differential X A i j).app (op U) t) := hd
    rw [hd', sectionsOnOpenIso_unit, sectionsOnOpenIso_unit]
    have hc := congrArg (fun q => q t) ((globalCochainComparison (TopCat.of U) A).comm i j)
    exact hc

instance sectionsOnOpenMap_isIso : IsIso (sectionsOnOpenMap A U) := by
  have : ∀ n, IsIso ((sectionsOnOpenMap A U).f n) := fun n => by
    change IsIso (sectionsOnOpenIso A U n).hom
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The comparison on `U` followed by the identification with the subspace is the global
comparison of the subspace `U`. -/
theorem comparisonOnOpen_comp_sectionsOnOpenMap :
    comparisonOnOpen X A U ≫ sectionsOnOpenMap A U =
      globalCochainComparison (TopCat.of U) A := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro t
  exact sectionsOnOpenIso_unit A U n t

end OpenSubspace

set_option linter.unusedVariables false in
/-- On a locally contractible Hausdorff space all of whose open subspaces are paracompact, the
sheafification unit `S^•(U; A) → Γ(U, 𝒮^•_X)` is a quasi-isomorphism on every open `U`. -/
theorem comparisonOnOpen_homology_isIso (X : TopCat.{0}) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] (hLC : LocallyContractibleSpace X)
    (A : AddCommGrpCat.{0}) (U : Opens X) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (comparisonOnOpen X A U) n) := by
  have : NormalSpace U := normalSpace_opens_of_hereditarily_paracompact X U
  have hglobal :
      IsIso (HomologicalComplex.homologyMap (globalCochainComparison (TopCat.of U) A) n) := by
    have : NormalSpace (TopCat.of U) := this
    have : ParacompactSpace (TopCat.of U) := inferInstanceAs (ParacompactSpace U)
    cases n with
    | zero =>
        exact globalCochainComparison_homology_isIso_zero (TopCat.of U) A
          (hasSmallChainEquivalences_barycentric (TopCat.of U))
    | succ n =>
        exact globalCochainComparison_homology_isIso_succ (TopCat.of U) A
          (hasSmallChainEquivalences_barycentric (TopCat.of U)) n
  rw [← comparisonOnOpen_comp_sectionsOnOpenMap A U,
    HomologicalComplex.homologyMap_comp] at hglobal
  exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap (sectionsOnOpenMap A U) n)

end TopCat.SingularCochainSheaf
