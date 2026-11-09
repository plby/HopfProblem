/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lean.Elab.Tactic.Omega
public import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
public import Lib.AlgebraicTopology.SingularCochains.Generators
public import Lib.CategoryTheory.Sites.Leray.SingularComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The signed Čech–singular cup product

Let `f : X → Y` be continuous and `U` an indexed family of opens of `Y`.  On the full Čech
double complex `C^{a,b}(U) = ∏_{i₀,…,iₐ} C^b(f⁻¹(U_{i₀} ∩ ⋯ ∩ U_{iₐ}); ℤ)` the product of
`u ∈ C^{a,b}` and `v ∈ C^{c,d}` is

`(u ⋆ v)_{i₀…i_{a+c}} = (-1)^{bc} u_{i₀…iₐ} ⌣ v_{iₐ…i_{a+c}}`,

both factors restricted to `f⁻¹(U_{i₀} ∩ ⋯ ∩ U_{i_{a+c}})`, with the Alexander–Whitney cup
product of singular cochains.  It is bilinear and commutes with pullback along every refinement
(Bott–Tu, *Differential forms in algebraic topology*, §14).
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The front face `(i₀, …, iₐ)` of an index tuple `(i₀, …, i_{a+c})`. -/
def frontIndex {ι : Type} (a c : ℕ) (i : Fin (a + c + 1) → ι) : Fin (a + 1) → ι :=
  fun k => i ⟨k.val, by omega⟩

/-- The inclusion of a tuple intersection into the intersection of its front face. -/
def frontIntersectionHom {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    (a c : ℕ) (i : Fin (a + c + 1) → ι) :
    TopologicalSpace.OpenCover.IndexTuple.intersection U i ⟶ TopologicalSpace.OpenCover.IndexTuple.intersection U (frontIndex a c i) :=
  homOfLE (by
    apply le_iInf
    intro j
    exact iInf_le _ _)

/-- The back face `(iₐ, …, i_{a+c})` of an index tuple `(i₀, …, i_{a+c})`. -/
def backIndex {ι : Type} (a c : ℕ) (i : Fin (a + c + 1) → ι) : Fin (c + 1) → ι :=
  fun k => i ⟨a + k.val, by omega⟩

/-- The inclusion of a tuple intersection into the intersection of its back face. -/
def backIntersectionHom {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    (a c : ℕ) (i : Fin (a + c + 1) → ι) :
    TopologicalSpace.OpenCover.IndexTuple.intersection U i ⟶ TopologicalSpace.OpenCover.IndexTuple.intersection U (backIndex a c i) :=
  homOfLE (by
    apply le_iInf
    intro j
    exact iInf_le _ _)

section CupAlgebra

variable {Z : Type} [TopologicalSpace Z] (b d : ℕ)

/-- The cup product of cochains is additive in the first factor. -/
private theorem cup_add_left
    (u u' : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) b)
    (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) d) :
    AlgebraicTopology.SingularCochains.cup b d (u + u') v =
      AlgebraicTopology.SingularCochains.cup b d u v +
        AlgebraicTopology.SingularCochains.cup b d u' v := by
  refine AlgebraicTopology.SingularCochains.cochain_ext _ (b + d) fun σ => ?_
  change _ = AlgebraicTopology.SingularCochains.cup b d u v _ +
    AlgebraicTopology.SingularCochains.cup b d u' v _
  rw [AlgebraicTopology.SingularCochains.cup_simplex, AlgebraicTopology.SingularCochains.cup_simplex,
    AlgebraicTopology.SingularCochains.cup_simplex]
  exact add_mul _ _ _

/-- The cup product of cochains is additive in the second factor. -/
private theorem cup_add_right
    (u : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) b)
    (v v' : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) d) :
    AlgebraicTopology.SingularCochains.cup b d u (v + v') =
      AlgebraicTopology.SingularCochains.cup b d u v +
        AlgebraicTopology.SingularCochains.cup b d u v' := by
  refine AlgebraicTopology.SingularCochains.cochain_ext _ (b + d) fun σ => ?_
  change _ = AlgebraicTopology.SingularCochains.cup b d u v _ +
    AlgebraicTopology.SingularCochains.cup b d u v' _
  rw [AlgebraicTopology.SingularCochains.cup_simplex, AlgebraicTopology.SingularCochains.cup_simplex,
    AlgebraicTopology.SingularCochains.cup_simplex]
  exact mul_add _ _ _

/-- The cup product of cochains commutes with integer multiples in the first factor. -/
private theorem cup_smul_left (n : ℤ)
    (u : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) b)
    (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) d) :
    AlgebraicTopology.SingularCochains.cup b d (n • u) v =
      n • AlgebraicTopology.SingularCochains.cup b d u v := by
  refine AlgebraicTopology.SingularCochains.cochain_ext _ (b + d) fun σ => ?_
  change _ = n • AlgebraicTopology.SingularCochains.cup b d u v _
  rw [AlgebraicTopology.SingularCochains.cup_simplex, AlgebraicTopology.SingularCochains.cup_simplex]
  rw [AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The cup product of cochains commutes with integer multiples in the second factor. -/
private theorem cup_smul_right (n : ℤ)
    (u : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) b)
    (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) d) :
    AlgebraicTopology.SingularCochains.cup b d u (n • v) =
      n • AlgebraicTopology.SingularCochains.cup b d u v := by
  refine AlgebraicTopology.SingularCochains.cochain_ext _ (b + d) fun σ => ?_
  change _ = n • AlgebraicTopology.SingularCochains.cup b d u v _
  rw [AlgebraicTopology.SingularCochains.cup_simplex, AlgebraicTopology.SingularCochains.cup_simplex]
  rw [AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

end CupAlgebra

/-- Restriction of singular cochains between inverse images commutes with the cup product. -/
private theorem restrict_cup {X Y : TopCat.{0}} (f : X ⟶ Y) {W W' : Opens Y} (h : W' ⟶ W)
    (b d : ℕ) (x : ((singularPresheafComplex f).X b).obj (op W))
    (y : ((singularPresheafComplex f).X d).obj (op W)) :
    ((singularPresheafComplex f).X (b + d)).map h.op
        (AlgebraicTopology.SingularCochains.cup b d x y) =
      AlgebraicTopology.SingularCochains.cup b d (((singularPresheafComplex f).X b).map h.op x)
        (((singularPresheafComplex f).X d).map h.op y) :=
  AlgebraicTopology.SingularCochains.cup_pullback _ b d x y

/-- Restriction of singular cochains between inverse images commutes with a signed cup
product. -/
private theorem restrict_smul_cup {X Y : TopCat.{0}} (f : X ⟶ Y) {W W' : Opens Y} (h : W' ⟶ W)
    (b d : ℕ) (n : ℤ) (x : ((singularPresheafComplex f).X b).obj (op W))
    (y : ((singularPresheafComplex f).X d).obj (op W)) :
    ((singularPresheafComplex f).X (b + d)).map h.op
        (n • AlgebraicTopology.SingularCochains.cup b d x y) =
      n • AlgebraicTopology.SingularCochains.cup b d (((singularPresheafComplex f).X b).map h.op x)
        (((singularPresheafComplex f).X d).map h.op y) :=
  (map_zsmul (ConcreteCategory.hom (((singularPresheafComplex f).X (b + d)).map h.op)) n
    (AlgebraicTopology.SingularCochains.cup b d x y)).trans
      (congrArg (n • ·) (restrict_cup f h b d x y))

/-- Two restrictions of a presheaf with the same source and target open agree, and successive
restrictions compose. -/
private theorem map_map_eq {Y : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} Y)
    {A B C : Opens Y} (g : A ⟶ B) (h : B ⟶ C) (k : A ⟶ C) (x : P.obj (op C)) :
    P.map g.op (P.map h.op x) = P.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, Subsingleton.elim (g ≫ h) k]

/-- The signed Čech–singular cup product
`(u ⋆ v)_{i₀…i_{a+c}} = (-1)^{bc} u_{i₀…iₐ} ⌣ v_{iₐ…i_{a+c}}` on full Čech cochains with values in
singular cochains of inverse images. -/
def cechCup {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ) :
    _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a) →ₗ[ℤ] _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c) →ₗ[ℤ] _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b + d)) (a + c) :=
  LinearMap.mk₂ ℤ
    (fun u v i => (-1 : ℤ) ^ (b * c) •
      AlgebraicTopology.SingularCochains.cup b d
        (((singularPresheafComplex f).X b).map (frontIntersectionHom U a c i).op
          (u (frontIndex a c i)))
        (((singularPresheafComplex f).X d).map (backIntersectionHom U a c i).op
          (v (backIndex a c i))))
    (fun u u' v => funext fun i => by
      dsimp only [Pi.add_apply]
      rw [map_add]
      exact (congrArg ((-1 : ℤ) ^ (b * c) • ·) (cup_add_left b d _ _ _)).trans (smul_add _ _ _))
    (fun n u v => funext fun i => by
      dsimp only [Pi.smul_apply]
      rw [map_zsmul]
      exact (congrArg ((-1 : ℤ) ^ (b * c) • ·) (cup_smul_left b d n _ _)).trans (smul_comm _ _ _))
    (fun u v v' => funext fun i => by
      dsimp only [Pi.add_apply]
      rw [map_add]
      exact (congrArg ((-1 : ℤ) ^ (b * c) • ·) (cup_add_right b d _ _ _)).trans (smul_add _ _ _))
    (fun n u v => funext fun i => by
      dsimp only [Pi.smul_apply]
      rw [map_zsmul]
      exact (congrArg ((-1 : ℤ) ^ (b * c) • ·) (cup_smul_right b d n _ _)).trans (smul_comm _ _ _))

/-- The components of the signed Čech–singular cup product. -/
theorem cechCup_apply {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (u : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) (i : Fin (a + c + 1) → ι) :
    cechCup f U a b c d u v i = (-1 : ℤ) ^ (b * c) •
      _root_.AlgebraicTopology.SingularCochains.cup b d
        (((singularPresheafComplex f).X b).map (frontIntersectionHom U a c i).op
          (u (frontIndex a c i)))
        (((singularPresheafComplex f).X d).map (backIntersectionHom U a c i).op
          (v (backIndex a c i))) :=
  rfl

/-- The signed Čech–singular cup product commutes with pullback along a refinement. -/
theorem cechCup_refine {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) {κ : Type} (V : κ → Opens Y)
    (r : TopologicalSpace.OpenCover.Refinement V U) (a b c d : ℕ)
    (u : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) :
    _root_.TopologicalSpace.OpenCover.FullCech.refine r ((singularPresheafComplex f).X (b + d)) (a + c)
      (cechCup f U a b c d u v) =
    cechCup f V a b c d
      (_root_.TopologicalSpace.OpenCover.FullCech.refine r ((singularPresheafComplex f).X b) a u)
      (_root_.TopologicalSpace.OpenCover.FullCech.refine r ((singularPresheafComplex f).X d) c v) := by
  funext i
  change ((singularPresheafComplex f).X (b + d)).map (r.intersectionHom i).op
      (cechCup f U a b c d u v (r.index ∘ i)) = cechCup f V a b c d _ _ i
  rw [cechCup_apply, cechCup_apply]
  refine (restrict_smul_cup f _ b d _ _ _).trans ?_
  congr 2
  · exact (map_map_eq _ _ _ (frontIntersectionHom V a c i ≫
      r.intersectionHom (frontIndex a c i)) _).trans (map_map_eq _ _ _ _ _).symm
  · exact (map_map_eq _ _ _ (backIntersectionHom V a c i ≫
      r.intersectionHom (backIndex a c i)) _).trans (map_map_eq _ _ _ _ _).symm

end CategoryTheory.Sheaf.Leray.SingularComparison
