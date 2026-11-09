/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Bilinear pairings of sheaves of abelian groups

A bilinear pairing `F × G ⟶ H` of sheaves of abelian groups is a family of bilinear maps on the
sections over every open, compatible with restriction.  Fixing a global section of one factor
yields a morphism of sheaves from the other factor to `H`.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- A bilinear pairing of sheaves of abelian groups: bilinear maps on the sections over every
open, compatible with the restriction maps. -/
def SheafBilinear {Y : TopCat.{u}}
    (F G H : TopCat.Sheaf AddCommGrpCat.{u} Y) : Type u :=
  { μ : ∀ U : Opens Y, F.obj.obj (op U) →ₗ[ℤ] G.obj.obj (op U) →ₗ[ℤ] H.obj.obj (op U) //
    ∀ (U V : Opens Y) (i : U ⟶ V) (x : F.obj.obj (op V)) (y : G.obj.obj (op V)),
      H.obj.map i.op (μ V x y) = μ U (F.obj.map i.op x) (G.obj.map i.op y) }

/-- Pairing with a fixed global section of the first factor is a morphism of sheaves from the
second factor to the target. -/
def leftSectionMorphism {Y : TopCat.{u}} (F G H : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (μ : SheafBilinear F G H) (x : F.obj.obj (op ⊤)) : G ⟶ H :=
  { hom :=
    { app := fun V => AddCommGrpCat.ofHom
        ((μ.val V.unop) (F.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op x)).toAddMonoidHom
      naturality := by
        intro V W i
        apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun y => ?_
        change μ.val W.unop (F.obj.map (homOfLE (show W.unop ≤ ⊤ from le_top)).op x) (G.obj.map i y) =
          H.obj.map i (μ.val V.unop (F.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op x) y)
        have h := μ.property W.unop V.unop i.unop
          (F.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op x) y
        rw [Quiver.Hom.op_unop] at h
        rw [h, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2 } }

/-- Pairing with a fixed global section of the second factor is a morphism of sheaves from the
first factor to the target. -/
def rightSectionMorphism {Y : TopCat.{u}} (F G H : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (μ : SheafBilinear F G H) (y : G.obj.obj (op ⊤)) : F ⟶ H :=
  { hom :=
    { app := fun V => AddCommGrpCat.ofHom
        ((μ.val V.unop).flip (G.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op y)).toAddMonoidHom
      naturality := by
        intro V W i
        apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun x => ?_
        change μ.val W.unop (F.obj.map i x) (G.obj.map (homOfLE (show W.unop ≤ ⊤ from le_top)).op y) =
          H.obj.map i (μ.val V.unop x (G.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op y))
        have h := μ.property W.unop V.unop i.unop x
          (G.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op y)
        rw [Quiver.Hom.op_unop] at h
        rw [h, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 3 } }

end CategoryTheory.Sheaf.Leray.SingularComparison
