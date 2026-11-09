/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.AddCommGrpCat

/-!
# Local exactness of complexes of sheaves on sections

An exact short complex of sheaves of abelian groups on a topological space is locally exact on
sections: exactness holds on stalks, and germs lift to sections on small neighbourhoods. The
mapping cone of a quasi-isomorphism of cochain complexes is acyclic, hence for a
quasi-isomorphism `g : A ⟶ J` of complexes of sheaves every cocycle `(a, l)` of the cone
`cone(g)^q = A^{q+1} ⊕ J^q`, `d(a, l) = (-d a, g a + d l)`, is locally a coboundary.

## Main results

* `CochainComplex.mappingCone_acyclic`
* `TopCat.Sheaf.exists_local_lift_of_exact`
* `TopCat.Sheaf.exists_local_cone_primitive`
* `TopCat.Presheaf.exists_toSheafify_eq_map`, `TopCat.Presheaf.exists_map_eq_zero_of_toSheafify`:
  the unit of sheafification is locally surjective and locally injective on sections
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace CochainComplex

/-- The mapping cone of a quasi-isomorphism of cochain complexes in an abelian category is
acyclic. -/
theorem mappingCone_acyclic {C : Type*} [Category C] [Abelian C] {F G : CochainComplex C ℤ}
    (φ : F ⟶ G) [QuasiIso φ] : (mappingCone φ).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  have h : HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient _ _).map φ) := by
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact ‹QuasiIso φ›
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).mp h

end CochainComplex

namespace TopCat.Presheaf

/-- A section of the sheafification of a presheaf of abelian groups is, near every point, the
image of a section of the presheaf. -/
theorem exists_toSheafify_eq_map {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {V : Opens X} (t : (sheafify (Opens.grothendieckTopology X) P).obj (op V)) (x : X)
    (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ s : P.obj (op W),
      (toSheafify (Opens.grothendieckTopology X) P).app (op W) s =
        (sheafify (Opens.grothendieckTopology X) P).map (homOfLE hWV).op t := by
  have hmem := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) P) t
  rw [Opens.mem_grothendieckTopology] at hmem
  obtain ⟨W, i, ⟨s, hs⟩, hxW⟩ := hmem x hx
  exact ⟨W, leOfHom i, hxW, s, hs⟩

/-- A section of a presheaf of abelian groups killed by the unit of sheafification vanishes near
every point. -/
theorem exists_map_eq_zero_of_toSheafify {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {V : Opens X} (s : P.obj (op V))
    (hs : (toSheafify (Opens.grothendieckTopology X) P).app (op V) s = 0) (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ P.map (homOfLE hWV).op s = 0 := by
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) P) s 0 (by rw [hs, map_zero])
  rw [Opens.mem_grothendieckTopology] at hmem
  obtain ⟨W, i, hi, hxW⟩ := hmem x hx
  refine ⟨W, leOfHom i, hxW, ?_⟩
  have h : P.map i.op s = P.map i.op 0 := hi
  rw [map_zero] at h
  exact h

end TopCat.Presheaf

namespace TopCat.Sheaf

/-- In an exact short complex of sheaves of abelian groups every section of the middle term
killed by the second map is, near every point, the image of a section of the first term. -/
theorem exists_local_lift_of_exact {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.Exact) {V : Opens X}
    (s : S.X₂.obj.obj (op V)) (hs : S.g.hom.app (op V) s = 0) (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ t : S.X₁.obj.obj (op W), S.f.hom.app (op W) t = S.X₂.obj.map (homOfLE hWV).op s := by
  have hx' := ((exact_iff_stalkFunctor_map_exact S).mp hS x)
  rw [ShortComplex.ab_exact_iff] at hx'
  obtain ⟨t₀, ht₀⟩ := hx' (Presheaf.germ S.X₂.obj V x hx s) (by
    change (Presheaf.stalkFunctor _ x).map S.g.hom (Presheaf.germ S.X₂.obj V x hx s) = 0
    rw [Presheaf.stalkFunctor_map_germ_apply, hs, map_zero]; rfl)
  obtain ⟨U, hUV, hxU, t', ht'⟩ := Presheaf.exists_le_germ_eq S.X₁.obj t₀ hx
  have hgerm : Presheaf.germ S.X₂.obj U x hxU (S.f.hom.app (op U) t') =
      Presheaf.germ S.X₂.obj V x hx s := by
    rw [← Presheaf.stalkFunctor_map_germ_apply, ht']
    exact ht₀
  obtain ⟨W, hxW, iU, iV, hW⟩ := Presheaf.germ_eq _ x hxU hx _ _ hgerm
  refine ⟨W, leOfHom iV, hxW, S.X₁.obj.map iU.op t', ?_⟩
  rw [NatTrans.naturality_apply]
  exact hW

section Cone

variable {X : TopCat.{u}} {F G H : TopCat.Sheaf AddCommGrpCat.{u} X}

/-- Sections of a composite. -/
private theorem app_comp_apply (f : F ⟶ G) (h : G ⟶ H) (V : Opens X) (x : F.obj.obj (op V)) :
    (f ≫ h).hom.app (op V) x = h.hom.app (op V) (f.hom.app (op V) x) := rfl

/-- Sections of a sum. -/
private theorem app_add_apply (f h : F ⟶ G) (V : Opens X) (x : F.obj.obj (op V)) :
    (f + h).hom.app (op V) x = f.hom.app (op V) x + h.hom.app (op V) x := rfl

/-- Sections of a negative. -/
private theorem app_neg_apply (f : F ⟶ G) (V : Opens X) (x : F.obj.obj (op V)) :
    (-f).hom.app (op V) x = -f.hom.app (op V) x := rfl

/-- Sections of the identity. -/
private theorem app_id_apply (V : Opens X) (x : F.obj.obj (op V)) :
    (𝟙 F : F ⟶ F).hom.app (op V) x = x := rfl

/-- Sections of the zero morphism. -/
private theorem app_zero_apply (V : Opens X) (x : F.obj.obj (op V)) :
    (0 : F ⟶ G).hom.app (op V) x = 0 := rfl

/-- Equal morphisms agree on sections. -/
private theorem app_congr {f h : F ⟶ G} (e : f = h) (V : Opens X) (x : F.obj.obj (op V)) :
    f.hom.app (op V) x = h.hom.app (op V) x := by rw [e]

/-- A section of the mapping cone vanishes when both its components vanish. -/
private theorem cone_eq_zero {A J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ}
    (g : A ⟶ J) (n m : ℤ) (h : n + 1 = m) (V : Opens X)
    (w : ((CochainComplex.mappingCone g).X n).obj.obj (op V))
    (h1 : ((CochainComplex.mappingCone.fst g).1.v n m h).hom.app (op V) w = 0)
    (h2 : ((CochainComplex.mappingCone.snd g).v n n (add_zero n)).hom.app (op V) w = 0) :
    w = 0 := by
  have hid := app_congr (CochainComplex.mappingCone.id_X g n m h) V w
  rw [app_id_apply] at hid
  rw [← hid, app_add_apply, app_comp_apply, app_comp_apply, h1, h2, map_zero, map_zero, add_zero]

/-- Local exactness of the mapping cone of a quasi-isomorphism `g : A ⟶ J` of complexes of sheaves
of abelian groups: if `a ∈ A^{q+1}(V)` and `l ∈ J^q(V)` satisfy `d a = 0` and `g a + d l = 0`,
then near every point of `V` there are `a'` and `l'` with `a = -d a'` and `l = g a' + d l'`. -/
theorem exists_local_cone_primitive {A J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ}
    (g : A ⟶ J) [QuasiIso g] (q : ℤ) (V : Opens X) (a : (A.X (q + 1)).obj.obj (op V))
    (l : (J.X q).obj.obj (op V)) (ha : (A.d (q + 1) (q + 2)).hom.app (op V) a = 0)
    (hal : (g.f (q + 1)).hom.app (op V) a + (J.d q (q + 1)).hom.app (op V) l = 0)
    (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ (a' : (A.X q).obj.obj (op W)) (l' : (J.X (q - 1)).obj.obj (op W)),
        (A.X (q + 1)).obj.map (homOfLE hWV).op a = -((A.d q (q + 1)).hom.app (op W) a') ∧
        (J.X q).obj.map (homOfLE hWV).op l =
          (g.f q).hom.app (op W) a' + (J.d (q - 1) q).hom.app (op W) l' := by
  let C := CochainComplex.mappingCone g
  let z : (C.X q).obj.obj (op V) :=
    ((CochainComplex.mappingCone.inl g).v (q + 1) q (by omega)).hom.app (op V) a +
      ((CochainComplex.mappingCone.inr g).f q).hom.app (op V) l
  let fst₀ := ((CochainComplex.mappingCone.fst g).1.v q (q + 1) rfl)
  let snd₀ := ((CochainComplex.mappingCone.snd g).v q q (add_zero q))
  have hfz : fst₀.hom.app (op V) z = a := by
    change fst₀.hom.app (op V) (_ + _) = a
    rw [map_add, ← app_comp_apply, ← app_comp_apply,
      app_congr (CochainComplex.mappingCone.inl_v_fst_v g (q + 1) q rfl),
      app_congr (CochainComplex.mappingCone.inr_f_fst_v g q (q + 1) rfl), app_zero_apply,
      add_zero, app_id_apply]
  have hsz : snd₀.hom.app (op V) z = l := by
    change snd₀.hom.app (op V) (_ + _) = l
    rw [map_add, ← app_comp_apply, ← app_comp_apply,
      app_congr (CochainComplex.mappingCone.inl_v_snd_v g (q + 1) q (by omega)),
      app_congr (CochainComplex.mappingCone.inr_f_snd_v g q), app_zero_apply,
      zero_add, app_id_apply]
  have hf1 : ((CochainComplex.mappingCone.fst g).1.v (q + 1) (q + 2) (by omega)).hom.app (op V)
      ((C.d q (q + 1)).hom.app (op V) z) = -(A.d (q + 1) (q + 2)).hom.app (op V) a := by
    rw [← app_comp_apply,
      app_congr (CochainComplex.mappingCone.d_fst_v g q (q + 1) (q + 2) rfl (by omega)),
      app_neg_apply, app_comp_apply]
    exact congrArg (fun y => -(A.d (q + 1) (q + 2)).hom.app (op V) y) hfz
  have hs1 : ((CochainComplex.mappingCone.snd g).v (q + 1) (q + 1) (add_zero _)).hom.app (op V)
      ((C.d q (q + 1)).hom.app (op V) z) =
        (g.f (q + 1)).hom.app (op V) a + (J.d q (q + 1)).hom.app (op V) l := by
    rw [← app_comp_apply,
      app_congr (CochainComplex.mappingCone.d_snd_v g q (q + 1) rfl),
      app_add_apply, app_comp_apply, app_comp_apply]
    rw [hfz, hsz]
  have hdz : (C.d q (q + 1)).hom.app (op V) z = 0 :=
    cone_eq_zero g (q + 1) (q + 2) (by omega) V _ (by rw [hf1, ha, neg_zero]) (by rw [hs1, hal])
  have hC : C.ExactAt q := (CochainComplex.mappingCone_acyclic g) q
  rw [HomologicalComplex.exactAt_iff' C (q - 1) q (q + 1) (by simp) (by simp)] at hC
  obtain ⟨W, hWV, hxW, w, hw⟩ := exists_local_lift_of_exact hC z hdz x hx
  change (C.d (q - 1) q).hom.app (op W) w = (C.X q).obj.map (homOfLE hWV).op z at hw
  refine ⟨W, hWV, hxW,
    ((CochainComplex.mappingCone.fst g).1.v (q - 1) q (by omega)).hom.app (op W) w,
    ((CochainComplex.mappingCone.snd g).v (q - 1) (q - 1) (add_zero _)).hom.app (op W) w, ?_, ?_⟩
  · rw [← hfz, ← NatTrans.naturality_apply, ← hw]
    exact (app_comp_apply (C.d (q - 1) q) fst₀ W w).symm.trans
      (app_congr (CochainComplex.mappingCone.d_fst_v g (q - 1) q (q + 1) (by omega) rfl) W w)
  · rw [← hsz, ← NatTrans.naturality_apply, ← hw]
    exact (app_comp_apply (C.d (q - 1) q) snd₀ W w).symm.trans
      (app_congr (CochainComplex.mappingCone.d_snd_v g (q - 1) q (by omega)) W w)

end Cone

end TopCat.Sheaf
