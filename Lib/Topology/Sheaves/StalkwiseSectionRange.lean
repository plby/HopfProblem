/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalkwise range criterion for sections of a mono

For a monomorphism of sheaves of abelian groups, a section lies in the image over an open set
exactly when each of its germs lies in the image of the corresponding map of stalks (Hartshorne,
*Algebraic Geometry* II Ex. 1.2; cf. Iversen, *Cohomology of Sheaves*).  The reverse implication
chooses local representatives of the stalk preimages and glues them; monicity supplies
compatibility and uniqueness on overlaps.

## Main results

* `TopCat.Presheaf.app_exists_preimage_iff_stalkwise_exists_preimage`
* `TopCat.Sheaf.isZero_of_stalks`: a sheaf of abelian groups whose stalks all vanish is zero.
* `TopCat.Presheaf.globalSection_mem_range_iff_stalkwise`,
  `TopCat.Presheaf.globalSection_mem_range_iff_cokernel`: a global section lies in the image of
  a monomorphism exactly when its germs do, exactly when it is killed by the cokernel map.
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

universe u

variable {X : TopCat.{u}}
variable {F G : TopCat.Sheaf AddCommGrpCat.{u} X}

/-- A section of the target of a monomorphism of sheaves of abelian groups has a preimage over an
open set if and only if its germ at every point of that open set has a preimage under the map of
stalks. -/
theorem app_exists_preimage_iff_stalkwise_exists_preimage
    (f : F ⟶ G) [Mono f] (U : Opens X)
    (t : ToType (G.presheaf.obj (op U))) :
    (∃ s : ToType (F.presheaf.obj (op U)), f.hom.app (op U) s = t) ↔
      ∀ (x : X) (hx : x ∈ U),
        ∃ sx : ToType (F.presheaf.stalk x),
          ((stalkFunctor AddCommGrpCat x).map f.hom) sx =
            G.presheaf.germ U x hx t := by
  constructor
  · rintro ⟨s, rfl⟩ x hx
    refine ⟨F.presheaf.germ U x hx s, ?_⟩
    exact stalkFunctor_map_germ_apply U x hx f.hom s
  · intro h
    have hinj : ∀ (x : X) (_hx : x ∈ U),
        Function.Injective ((stalkFunctor AddCommGrpCat x).map f.hom) := by
      intro x _hx
      let _ : Mono ((stalkFunctor AddCommGrpCat x).map f.hom) :=
        stalk_mono_of_mono f x
      exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp
        inferInstance
    have hlocal : ∀ (x : X) (hx : x ∈ U),
        ∃ (V : Opens X) (_ : x ∈ V) (iVU : V ⟶ U)
          (s : ToType (F.presheaf.obj (op V))),
            f.hom.app (op V) s = G.presheaf.map iVU.op t := by
      intro x hx
      obtain ⟨sx, hsx⟩ := h x hx
      obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq sx
      rw [stalkFunctor_map_germ_apply] at hsx
      obtain ⟨W, hxW, iWV, iWU, heq⟩ :=
        G.presheaf.germ_eq x hxV hx _ _ hsx
      refine ⟨W, hxW, iWU, F.presheaf.map iWV.op s, ?_⟩
      rw [← ConcreteCategory.comp_apply, f.hom.naturality,
        ConcreteCategory.comp_apply]
      exact heq
    choose V mV iVU sf heq using fun x : U => hlocal x.1 x.2
    have V_cover : U ≤ iSup V := by
      intro x hxU
      simp only [Opens.mem_iSup]
      exact ⟨⟨x, hxU⟩, mV ⟨x, hxU⟩⟩
    suffices IsCompatible F.obj V sf by
      obtain ⟨s, s_spec, -⟩ :=
        F.existsUnique_gluing' V U iVU V_cover sf this
      refine ⟨s, ?_⟩
      apply G.eq_of_locally_eq' V U iVU V_cover
      intro x
      rw [← ConcreteCategory.comp_apply, ← f.hom.naturality,
        ConcreteCategory.comp_apply, s_spec, heq]
    intro x y
    apply section_ext F (V x ⊓ V y)
    intro z hz
    apply hinj z ((iVU x).le ((inf_le_left : V x ⊓ V y ≤ V x) hz))
    rw [stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply]
    simp_rw [← ConcreteCategory.comp_apply, f.hom.naturality,
      ConcreteCategory.comp_apply, heq, ← ConcreteCategory.comp_apply,
      ← G.1.map_comp]
    rfl

end TopCat.Presheaf

namespace TopCat.Sheaf

universe u

/-- A sheaf of abelian groups whose stalks all vanish is zero: every section has zero germ at each
point, hence agrees with the zero section by the uniqueness half of the sheaf axiom. -/
theorem isZero_of_stalks {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (h : ∀ x : X, IsZero (F.presheaf.stalk x)) : IsZero F := by
  refine IsZero.of_full_of_faithful_of_isZero (TopCat.Sheaf.forget AddCommGrpCat.{u} X) F ?_
  refine Functor.isZero _ fun U => ?_
  have hzero : ∀ (x : X) (g : ToType (F.presheaf.stalk x)), g = 0 := fun x g => by
    simpa using congrArg (fun φ : F.presheaf.stalk x ⟶ F.presheaf.stalk x => φ g)
      ((h x).eq_of_src (𝟙 _) 0)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext s
  exact TopCat.Presheaf.section_ext F (unop U) _ _ fun x _ => (hzero x _).trans (hzero x _).symm

end TopCat.Sheaf

namespace TopCat.Presheaf

universe u

/-- A global section of the target of a monomorphism of sheaves of abelian groups lies in the
image of the global sections of the source exactly when each of its germs lies in the image of
the corresponding map of stalks (the top-open case of
`app_exists_preimage_iff_stalkwise_exists_preimage`). -/
theorem globalSection_mem_range_iff_stalkwise {X : TopCat.{u}}
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) [Mono f]
    (t : G.presheaf.obj (op (⊤ : Opens X))) :
    (∃ s : F.presheaf.obj (op (⊤ : Opens X)), f.hom.app (op ⊤) s = t) ↔
      ∀ x : X, ∃ sx : F.presheaf.stalk x,
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) sx =
          G.presheaf.germ ⊤ x (by trivial) t := by
  rw [app_exists_preimage_iff_stalkwise_exists_preimage f ⊤ t]
  exact ⟨fun h x => h x _root_.trivial, fun h x _ => h x⟩

/-- A global section of the target of a monomorphism of sheaves of abelian groups lies in the
image of the global sections of the source exactly when the quotient map to the cokernel kills
it: the stalk functor is exact, so a germ killed by the cokernel map lies in the image of the
stalk map, and a section of a sheaf vanishes once all its germs do (Hartshorne, *Algebraic
Geometry*, II Ex. 1.2). -/
theorem globalSection_mem_range_iff_cokernel {X : TopCat.{u}}
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) [Mono f]
    (t : G.presheaf.obj (op (⊤ : Opens X))) :
    (∃ s : F.presheaf.obj (op (⊤ : Opens X)), f.hom.app (op ⊤) s = t) ↔
      (cokernel.π f).hom.app (op (⊤ : Opens X)) t = 0 := by
  rw [globalSection_mem_range_iff_stalkwise f t]
  let C : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hex : ∀ x : X, (C.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).Exact := fun x =>
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact C).mp (ShortComplex.exact_cokernel f) x
  constructor
  · intro h
    apply TopCat.Presheaf.section_ext (cokernel f) ⊤
    intro x hx
    obtain ⟨sx, hsx⟩ := h x
    have hz : ∀ a, (C.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).g
          ((C.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).f a) = 0 := fun a => by
      rw [← ConcreteCategory.comp_apply, ShortComplex.zero]
      rfl
    have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x hx (cokernel.π f).hom t
    rw [← hsx] at h1
    rw [map_zero, ← h1]
    exact hz sx
  · intro h x
    have hg : (C.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).g
          (G.presheaf.germ ⊤ x _root_.trivial t) = 0 := by
      have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x _root_.trivial (cokernel.π f).hom t
      rw [h, map_zero] at h1
      exact h1
    obtain ⟨sx, hsx⟩ := (ShortComplex.ab_exact_iff _).mp (hex x) _ hg
    exact ⟨sx, hsx⟩

end TopCat.Presheaf
