/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.FiniteSupport.SkyscraperGlobalSections
public import Lib.Topology.Sheaves.FiniteSupport.SkyscraperSupport
public import Lib.Topology.Sheaves.Cohomology.FlasqueAcyclic
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.ShortExactDegreeOne
public import Lib.Topology.Sheaves.CokernelStalk
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Cohomology of a sheaf supported on a finite set

On a Hausdorff space, a sheaf of abelian groups whose stalks vanish outside a finite set `s` is
the finite direct sum of the skyscraper sheaves of its stalks at the points of `s`: the germ maps
assemble into a comparison which is an isomorphism on every stalk, hence an isomorphism of sheaves
(Hartshorne, *Algebraic Geometry*, II Ex. 1.17 and II Prop. 1.1).  A skyscraper sheaf is flasque,
so it has zero cohomology in positive degrees, and a finite direct sum of such sheaves has the same
property (Hartshorne III Prop. 2.5).

Consequently a morphism of sheaves which is an isomorphism on stalks away from a finite set
induces an isomorphism on `H²`: factor it as an epimorphism onto its image followed by a
monomorphism and use the two long exact cohomology sequences, whose kernel and cokernel terms are
supported on the finite set and so have zero cohomology in degrees one, two and three.  In degree
one, a monomorphism whose cokernel is supported on a finite set and whose quotient map is onto on
global sections induces an isomorphism on `H¹`.

## Main results

* `finiteSkyscraperIso`: `F ≅ ⨁_{x ∈ s} skyscraper x (F_x)` for a sheaf supported on `s`.
* `cohomology_subsingleton`: such a sheaf has zero cohomology in every positive degree.
* `cohomologyTwo_map_bijective`: a stalkwise isomorphism off a finite set is bijective on `H²`.
* `cohomologyOne_map_bijective`: the degree-one statement for a monomorphism with finitely
  supported cokernel and surjective quotient map on global sections.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace

universe u v w

namespace TopCat.Sheaf.FiniteSupport

/-- A skyscraper sheaf of abelian groups is flasque (Hartshorne II Ex. 1.17). -/
instance skyscraperAt_isFlasque {X : TopCat.{u}} (p : X) (A : AddCommGrpCat.{u}) :
    (skyscraperAt p A).IsFlasque := by
  let _ : ∀ U : Opens X, Decidable (p ∈ U) := fun _ ↦ Classical.dec _
  exact isFlasque_skyscraperSheaf_of_hasZeroObject p A

/-- The stalk at a point, as a functor on sheaves of abelian groups. -/
private abbrev stalkAt {X : TopCat.{u}} (x : X) :
    TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

/-- A biproduct of zero objects is zero. -/
private theorem isZero_biproduct_of_isZero {C : Type v} [Category.{w} C] [HasZeroMorphisms C]
    {J : Type u} {f : J → C} [HasBiproduct f] (h : ∀ j, IsZero (f j)) : IsZero (⨁ f) := by
  rw [IsZero.iff_id_eq_zero]
  ext j
  exact (h j).eq_of_tgt _ _

/-- A morphism into a biproduct all of whose components but one land in zero objects, and whose
remaining component is an isomorphism, is an isomorphism. -/
private theorem isIso_biproduct_lift_of_isZero {C : Type v} [Category.{w} C] [HasZeroMorphisms C]
    {J : Type u} [DecidableEq J] {f : J → C} [HasBiproduct f] {W : C} (g : ∀ j, W ⟶ f j)
    (j₀ : J) (hiso : IsIso (g j₀)) (hz : ∀ j, j ≠ j₀ → IsZero (f j)) :
    IsIso (biproduct.lift g) := by
  refine ⟨⟨biproduct.π f j₀ ≫ inv (g j₀), ?_, ?_⟩⟩
  · simp
  · ext j
    by_cases hj : j = j₀
    · subst hj
      simp
    · exact (hz j hj).eq_of_tgt _ _

/-- An additive functor between preadditive categories preserves biproducts indexed by any
finite type: it preserves finite products, and in a preadditive category finite products are
biproducts. -/
private theorem preservesBiproductsOfShape_of_additive {C : Type*} [Category C] [Preadditive C]
    {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (J : Type u) [Finite J] : PreservesBiproductsOfShape J F := by
  have : PreservesFiniteProducts F :=
    ⟨fun n => preservesProductsOfShape_of_preservesBiproductsOfShape F⟩
  exact preservesBiproductsOfShape_of_preservesProductsOfShape F

/-- The comparison from a sheaf to the direct sum of the skyscraper sheaves of its stalks at the
points of a finite set: on each summand it is the morphism adjoint to the identity of the stalk
(Hartshorne II Ex. 1.17). -/
def toFiniteSkyscraper {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (s : Finset X) :
    letI := CategoryTheory.Abelian.hasFiniteBiproducts (C := TopCat.Sheaf AddCommGrpCat.{u} X)
    F ⟶ biproduct (fun x : {x : X // x ∈ s} =>
      TopCat.Sheaf.FiniteSupport.skyscraperAt x.val (F.presheaf.stalk x.val)) := by
  letI := CategoryTheory.Abelian.hasFiniteBiproducts (C := TopCat.Sheaf AddCommGrpCat.{u} X)
  exact biproduct.lift fun x => toSkyscraperAt x.val (F.presheaf.stalk x.val) (𝟙 _)

set_option backward.isDefEq.respectTransparency.types false in
/-- On a Hausdorff space, the comparison of a sheaf supported on a finite set with the direct sum
of its skyscrapers is an isomorphism on every stalk: at a point of `s` the only nonzero summand is
the stalk itself, and away from `s` both sides vanish. -/
theorem toFiniteSkyscraper_stalk_isIso {X : TopCat.{u}} [T2Space X]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (s : Finset X)
    (h : ∀ x : X, x ∉ s → IsZero (F.presheaf.stalk x)) (y : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (toFiniteSkyscraper F s).hom) := by
  classical
  let _ := CategoryTheory.Abelian.hasFiniteBiproducts (C := TopCat.Sheaf AddCommGrpCat.{u} X)
  let G : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} := stalkAt y
  have : PreservesBiproductsOfShape {x : X // x ∈ s} G :=
    preservesBiproductsOfShape_of_additive G _
  let sky : {x : X // x ∈ s} → TopCat.Sheaf AddCommGrpCat.{u} X :=
    fun x => skyscraperAt x.val (F.presheaf.stalk x.val)
  change IsIso (G.map (toFiniteSkyscraper F s))
  have hlift : G.map (toFiniteSkyscraper F s) ≫ (G.mapBiproduct sky).hom =
      biproduct.lift fun x : {x : X // x ∈ s} =>
        G.map (toSkyscraperAt x.val (F.presheaf.stalk x.val) (𝟙 _)) :=
    biproduct.map_lift_mapBiprod G sky _
  suffices IsIso (G.map (toFiniteSkyscraper F s) ≫ (G.mapBiproduct sky).hom) from
    IsIso.of_isIso_comp_right _ (G.mapBiproduct sky).hom
  rw [hlift]
  by_cases hy : y ∈ s
  · have hiso : IsIso (G.map (toSkyscraperAt y (F.presheaf.stalk y) (𝟙 _))) := by
      let e := stalkSkyscraperAtIso y (F.presheaf.stalk y)
      have hc : G.map (toSkyscraperAt y (F.presheaf.stalk y) (𝟙 _)) ≫ e.hom = 𝟙 _ :=
        stalkMap_toSkyscraperAt_comp_counit y (F.presheaf.stalk y) (𝟙 _)
      have hinv : G.map (toSkyscraperAt y (F.presheaf.stalk y) (𝟙 _)) = inv e.hom :=
        IsIso.eq_inv_of_inv_hom_id hc
      refine ⟨⟨e.hom, hc, ?_⟩⟩
      rw [hinv]
      exact IsIso.hom_inv_id e.hom
    exact isIso_biproduct_lift_of_isZero _ ⟨y, hy⟩ hiso fun x hx =>
      skyscraperAt_stalk_isZero_of_ne x.val y _ fun hxy => hx (Subtype.ext hxy)
  · have hsrc : IsZero (G.obj F) := h y hy
    have htgt : IsZero (⨁ G.obj ∘ sky) :=
      isZero_biproduct_of_isZero fun x =>
        skyscraperAt_stalk_isZero_of_ne x.val y _ fun hxy => hy (hxy ▸ x.property)
    exact hsrc.isIso htgt _

/-- On a Hausdorff space, a sheaf of abelian groups whose stalks vanish outside a finite set `s`
is the direct sum of the skyscraper sheaves of its stalks at the points of `s` (Hartshorne
II Ex. 1.17; the comparison is an isomorphism on stalks, hence an isomorphism, II Prop. 1.1). -/
def finiteSkyscraperIso {X : TopCat.{u}} [T2Space X]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (s : Finset X)
    (h : ∀ x : X, x ∉ s → IsZero (F.presheaf.stalk x)) :
    letI := CategoryTheory.Abelian.hasFiniteBiproducts (C := TopCat.Sheaf AddCommGrpCat.{u} X)
    F ≅ biproduct (fun x : {x : X // x ∈ s} =>
      TopCat.Sheaf.FiniteSupport.skyscraperAt x.val (F.presheaf.stalk x.val)) := by
  letI := CategoryTheory.Abelian.hasFiniteBiproducts (C := TopCat.Sheaf AddCommGrpCat.{u} X)
  have : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      (toFiniteSkyscraper F s).hom) := toFiniteSkyscraper_stalk_isIso F s h
  have : IsIso (toFiniteSkyscraper F s) :=
    TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (toFiniteSkyscraper F s)
  exact asIso (toFiniteSkyscraper F s)

set_option backward.isDefEq.respectTransparency.types false in
/-- On a Hausdorff space, a sheaf of abelian groups supported on a finite set has zero cohomology
in every positive degree: it is a finite direct sum of skyscraper sheaves, each of which is flasque
and hence acyclic, and cohomology is additive (Hartshorne III Prop. 2.5). -/
theorem cohomology_subsingleton {X : TopCat.{u}} [T2Space X]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (s : Finset X)
    (h : ∀ x : X, x ∉ s → IsZero (F.presheaf.stalk x))
    (n : ℕ) (hn : 0 < n) : Subsingleton (CategoryTheory.Sheaf.H.{u} F n) := by
  let _ := CategoryTheory.Abelian.hasFiniteBiproducts (C := TopCat.Sheaf AddCommGrpCat.{u} X)
  let Hn : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
    CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) n
  have : Hn.Additive :=
    inferInstanceAs (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) n).Additive
  have : PreservesBiproductsOfShape {x : X // x ∈ s} Hn :=
    preservesBiproductsOfShape_of_additive Hn _
  let sky : {x : X // x ∈ s} → TopCat.Sheaf AddCommGrpCat.{u} X :=
    fun x => skyscraperAt x.val (F.presheaf.stalk x.val)
  have hz : ∀ x, IsZero (Hn.obj (sky x)) := fun x => by
    have hsub := TopCat.SheafCohomology.subsingleton_h_of_isFlasque
      (skyscraperAt x.val (F.presheaf.stalk x.val)) n hn
    exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
  have htgt : IsZero (Hn.obj (⨁ sky)) :=
    (isZero_biproduct_of_isZero hz).of_iso (Hn.mapBiproduct sky)
  have hF : IsZero (Hn.obj F) := htgt.of_iso (Hn.mapIso (finiteSkyscraperIso F s h))
  exact AddCommGrpCat.subsingleton_of_isZero hF

/-- The degree-`n` window of the long exact cohomology sequence of a short exact sequence of
sheaves whose subobject has zero cohomology in degrees `n` and `n + 1`: the quotient map is
bijective in degree `n` (Hartshorne III.1.1A). -/
private theorem hMap_bijective_of_subsingleton_kernel {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) (n : ℕ)
    (hn : Subsingleton (CategoryTheory.Sheaf.H.{u} S.X₁ n))
    (hn' : Subsingleton (CategoryTheory.Sheaf.H.{u} S.X₁ (n + 1))) :
    Function.Bijective (CategoryTheory.Sheaf.H.map.{u} S.g n) := by
  let P : TopCat.Sheaf AddCommGrpCat.{u} X :=
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  change Function.Bijective ((Ext.mk₀ S.g).postcomp P (add_zero n))
  constructor
  · intro x y hxy
    change x.comp (Ext.mk₀ S.g) (add_zero n) = y.comp (Ext.mk₀ S.g) (add_zero n) at hxy
    have hzero : (x - y).comp (Ext.mk₀ S.g) (add_zero n) = 0 := by
      simp only [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, hxy, add_neg_cancel]
    obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ P hS (x - y) hzero
    have h₁ : x₁ = 0 := @Subsingleton.elim _ hn _ _
    rw [h₁, Ext.zero_comp] at hx₁
    exact sub_eq_zero.mp hx₁.symm
  · intro x₃
    have hzero : x₃.comp hS.extClass rfl = 0 := @Subsingleton.elim _ hn' _ _
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ P hS x₃ rfl hzero
    exact ⟨x₂, hx₂⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- On a Hausdorff space, a morphism of sheaves of abelian groups which is an isomorphism on
stalks away from a finite set induces a bijection on `H²`: factor it as an epimorphism onto its
image followed by a monomorphism; the kernel and cokernel are supported on the finite set, so
their cohomology vanishes in degrees one, two and three, and the two long exact sequences give the
claim (Hartshorne III.1.1A). -/
theorem cohomologyTwo_map_bijective {X : TopCat.{u}} [T2Space X]
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (s : Finset X)
    (h : ∀ x : X, x ∉ s →
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) :
    Function.Bijective (CategoryTheory.Sheaf.H.map f 2) := by
  obtain ⟨M, e, ι, he, hι, hfac⟩ : ∃ (M : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ M)
      (ι : M ⟶ G), Epi e ∧ Mono ι ∧ e ≫ ι = f :=
    ⟨Abelian.image f, Abelian.factorThruImage f, Abelian.image.ι f, inferInstance, inferInstance,
      Abelian.image.fac f⟩
  have hker : ∀ x : X, x ∉ s → IsZero ((kernel e).presheaf.stalk x) := by
    intro x hx
    have hf : IsIso ((stalkAt x).map f) := h x hx
    have hmono : Mono ((stalkAt x).map e) := by
      have : Mono ((stalkAt x).map e ≫ (stalkAt x).map ι) := by
        rw [← (stalkAt x).map_comp, hfac]
        infer_instance
      exact mono_of_mono ((stalkAt x).map e) ((stalkAt x).map ι)
    exact (isZero_kernel_of_mono ((stalkAt x).map e)).of_iso (PreservesKernel.iso (stalkAt x) e)
  have hcoker : ∀ x : X, x ∉ s → IsZero ((cokernel ι).presheaf.stalk x) := by
    intro x hx
    have hf : IsIso ((stalkAt x).map f) := h x hx
    have hepi : Epi ((stalkAt x).map ι) := by
      have : Epi ((stalkAt x).map e ≫ (stalkAt x).map ι) := by
        rw [← (stalkAt x).map_comp, hfac]
        infer_instance
      exact epi_of_epi ((stalkAt x).map e) ((stalkAt x).map ι)
    exact (isZero_cokernel_of_epi ((stalkAt x).map ι)).of_iso
      (PreservesCokernel.iso (stalkAt x) ι)
  have hS₁ : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact :=
    { exact := ShortComplex.exact_kernel e }
  have hS₂ : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    { exact := ShortComplex.exact_cokernel ι }
  have h₁ : Function.Bijective (CategoryTheory.Sheaf.H.map e 2) :=
    hMap_bijective_of_subsingleton_kernel hS₁ 2
      (cohomology_subsingleton (kernel e) s hker 2 (by norm_num))
      (cohomology_subsingleton (kernel e) s hker 3 (by norm_num))
  have h₂ : Function.Bijective (CategoryTheory.Sheaf.H.map ι 2) := by
    let P : TopCat.Sheaf AddCommGrpCat.{u} X :=
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))
    have i₁ : Subsingleton (Ext P (cokernel ι) 1) :=
      cohomology_subsingleton (cokernel ι) s hcoker 1 (by norm_num)
    have i₂ : Subsingleton (Ext P (cokernel ι) 2) :=
      cohomology_subsingleton (cokernel ι) s hcoker 2 (by norm_num)
    have key := Ext.postcomp_f_two_bijective_of_subsingleton_quotient P hS₂
    exact key
  have hcomp : (CategoryTheory.Sheaf.H.map f 2 : CategoryTheory.Sheaf.H.{u} F 2 → _) =
      CategoryTheory.Sheaf.H.map ι 2 ∘ CategoryTheory.Sheaf.H.map e 2 := by
    funext x
    rw [← hfac]
    exact CategoryTheory.Sheaf.H.map_comp_apply e ι x
  rw [hcomp]
  exact h₂.comp h₁

set_option backward.isDefEq.respectTransparency.types false in
/-- On a Hausdorff space, a monomorphism of sheaves of abelian groups whose cokernel is supported
on a finite set and whose quotient map is surjective on global sections induces a bijection on
`H¹`: the connecting map out of `H⁰` of the cokernel vanishes, and `H¹` of the cokernel is zero
(Hartshorne III.1.1A). -/
theorem cohomologyOne_map_bijective {X : TopCat.{u}} [T2Space X]
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) [Mono f] (s : Finset X)
    (h : ∀ x : X, x ∉ s → IsZero ((cokernel f).presheaf.stalk x))
    (hs : Function.Surjective (CategoryTheory.Sheaf.H.map (cokernel.π f) 0)) :
    Function.Bijective (CategoryTheory.Sheaf.H.map f 1) := by
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  let P : TopCat.Sheaf AddCommGrpCat.{u} X :=
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  have hcok : Subsingleton (CategoryTheory.Sheaf.H.{u} (cokernel f) 1) :=
    cohomology_subsingleton _ s h 1 one_pos
  change Function.Bijective ((Ext.mk₀ S.f).postcomp P (add_zero 1))
  constructor
  · intro x y hxy
    change x.comp (Ext.mk₀ S.f) (add_zero 1) = y.comp (Ext.mk₀ S.f) (add_zero 1) at hxy
    have hzero : (x - y).comp (Ext.mk₀ S.f) (add_zero 1) = 0 := by
      simp only [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, hxy, add_neg_cancel]
    obtain ⟨q, hq⟩ := Ext.covariant_sequence_exact₁ P hS (x - y) hzero (n₀ := 0) rfl
    obtain ⟨g₀, hg₀⟩ := hs q
    have hmem : q ∈ ((Ext.mk₀ S.g).postcomp P (add_zero 0)).range := ⟨g₀, hg₀⟩
    rw [Ext.range_postcomp_g_zero_eq_ker_connecting P hS, AddMonoidHom.mem_ker] at hmem
    change q.comp hS.extClass rfl = 0 at hmem
    rw [hmem] at hq
    exact sub_eq_zero.mp hq.symm
  · intro x
    have hzero : x.comp (Ext.mk₀ S.g) (add_zero 1) = 0 := @Subsingleton.elim _ hcok _ _
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ P hS x hzero
    exact ⟨y, hy⟩

end TopCat.Sheaf.FiniteSupport
