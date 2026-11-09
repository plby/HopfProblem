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
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.AlgebraicTopology.SingularCochains
public import Lib.CategoryTheory.Sites.Leray.ResolutionCohomologyPresheaf
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible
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

On sections, the cup products `Hᵇ(f⁻¹U; ℤ) × Hᵈ(f⁻¹U; ℤ) → Hᵇ⁺ᵈ(f⁻¹U; ℤ)` commute with
restriction.  A restriction-compatible pairing of presheaves with values in a sheaf descends
uniquely along locally bijective morphisms to sheaves: local lifts exist near every point, and
their products agree on overlaps.  Applied to the cohomology units this gives the unique pairing
`μ : Rᵇf_*ℤ × Rᵈf_*ℤ → Rᵇ⁺ᵈf_*ℤ` with `μ(α_b x, α_d y) = α_{b+d}(x ⌣ y)` on every open.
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

/-! ## The Leibniz rules -/

section Leibniz

variable {Z : Type} [TopologicalSpace Z]

/-- Transport of a chain-level cup product along an equality of its total degree. -/
private theorem ofCochain_cupChain_cast (k l m m' : ℕ) (hm : k + l = m) (hm' : k + l = m')
    (H : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) m =
      AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) m')
    (φ : SingularCapProduct.Cochain Z k) (ψ : SingularCapProduct.Cochain Z l) :
    cast H (SingularCapProduct.ofCochain m (SingularCapProduct.cupChain k l m hm φ ψ)) =
      SingularCapProduct.ofCochain m' (SingularCapProduct.cupChain k l m' hm' φ ψ) := by
  subst hm; subst hm'; rfl

/-- The Leibniz rule `d(x ⌣ y) = dx ⌣ y + (-1)^b x ⌣ dy` for the cup product of singular
cochains. -/
private theorem d_cup (b d : ℕ)
    (x : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) b)
    (y : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) d)
    (H : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + 1 + d) =
      AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + d + 1)) :
    (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d (b + d) (b + d + 1)
        (AlgebraicTopology.SingularCochains.cup b d x y) =
      cast H (AlgebraicTopology.SingularCochains.cup (b + 1) d
        ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d b (b + 1) x) y) +
      (-1 : ℤ) ^ b • AlgebraicTopology.SingularCochains.cup b (d + 1) x
        ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d d (d + 1) y) := by
  have e1 := AlgebraicTopology.SingularCochains.cup_eq_library b d x y
  have e2 := AlgebraicTopology.SingularCochains.cup_eq_library (b + 1) d
    ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d b (b + 1) x) y
  have e3 := AlgebraicTopology.SingularCochains.cup_eq_library b (d + 1) x
    ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d d (d + 1) y)
  have t2 : SingularCapProduct.toCochain (b + 1)
      ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d b (b + 1) x) =
      SingularCapProduct.coboundary b (SingularCapProduct.toCochain b x) :=
    SingularCapProduct.toCochain_d b x
  have t3 : SingularCapProduct.toCochain (d + 1)
      ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d d (d + 1) y) =
      SingularCapProduct.coboundary d (SingularCapProduct.toCochain d y) :=
    SingularCapProduct.toCochain_d d y
  rw [t2] at e2
  rw [t3] at e3
  have e4 := SingularCapProduct.coboundary_cupChain b d (SingularCapProduct.toCochain b x)
    (SingularCapProduct.toCochain d y)
  have e5 := SingularCapProduct.d_ofCochain (b + d) (SingularCapProduct.cupChain b d (b + d) rfl
    (SingularCapProduct.toCochain b x) (SingularCapProduct.toCochain d y))
  rw [e4, SingularCapProduct.ofCochain_add, SingularCapProduct.ofCochain_zsmul,
    ← ofCochain_cupChain_cast (Z := Z) (b + 1) d (b + 1 + d) (b + d + 1) rfl (by omega) H] at e5
  refine (congrArg _ e1).trans (e5.trans ?_)
  congr 1
  · exact congrArg (cast H) e2.symm
  · exact congrArg _ e3.symm


/-- A cast of singular cochains along an equality of degrees commutes with integer multiples. -/
private theorem cochains_cast_zsmul {m m' : ℕ} (h : m = m')
    (H : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) m =
      AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) m') (n : ℤ)
    (x : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) m) :
    cast H (n • x) = n • cast H x := by
  subst h; rfl

/-- The sign identity behind the vertical Leibniz rule. -/
private theorem vertical_signs {M : Type} [AddCommGroup M] (a b c : ℕ) (p q : M) :
    (-1 : ℤ) ^ (a + c) • ((-1 : ℤ) ^ (b * c) • (p + (-1 : ℤ) ^ b • q)) =
      (-1 : ℤ) ^ a • ((-1 : ℤ) ^ ((b + 1) * c) • p) +
        (-1 : ℤ) ^ (a + b + c) • ((-1 : ℤ) ^ (b * c) • q) := by
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2
  · ring
  · ring

/-- The sign bookkeeping of the vertical Leibniz rule on one intersection. -/
private theorem vertical_core (a b c d : ℕ)
    (x : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) b)
    (y : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) d)
    (x' : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + 1))
    (y' : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (d + 1))
    (hx : x' = (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d b (b + 1) x)
    (hy : y' = (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d d (d + 1) y)
    (H1 : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + 1 + d) =
      AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + d + 1))
    (H2 : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + (d + 1)) =
      AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) (b + d + 1)) :
    (-1 : ℤ) ^ (a + c) •
      (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d (b + d) (b + d + 1)
        ((-1 : ℤ) ^ (b * c) • AlgebraicTopology.SingularCochains.cup b d x y) =
    (-1 : ℤ) ^ a • cast H1 ((-1 : ℤ) ^ ((b + 1) * c) •
        AlgebraicTopology.SingularCochains.cup (b + 1) d x' y) +
      (-1 : ℤ) ^ (a + b + c) • cast H2 ((-1 : ℤ) ^ (b * c) •
        AlgebraicTopology.SingularCochains.cup b (d + 1) x y') := by
  subst hx hy
  have e2 : cast H2 ((-1 : ℤ) ^ (b * c) • AlgebraicTopology.SingularCochains.cup b (d + 1) x
      ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d d (d + 1) y)) =
      (-1 : ℤ) ^ (b * c) • AlgebraicTopology.SingularCochains.cup b (d + 1) x
      ((AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)).d d (d + 1) y) := rfl
  erw [map_zsmul, d_cup b d x y H1]
  rw [e2, cochains_cast_zsmul (by omega) H1]
  exact vertical_signs a b c _ _

end Leibniz

/-- A cast of full Čech cochains along an equality of singular degrees acts componentwise. -/
private theorem cochains_cast_degree_apply {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)
    {n m : ℕ} (h : n = m) (a : ℕ)
    (H : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X m) a)
    (z : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a)
    (i : Fin (a + 1) → ι) :
    cast H z i = cast (congrArg (fun k => ((((singularPresheafComplex f).X k).obj
      (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)) : AddCommGrpCat) : Type)) h)
        (z i) := by
  subst h; rfl

/-- Components of a change of coefficients of full Čech cochains. -/
private theorem coefficientMap_apply' {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    {P Q : TopCat.Presheaf AddCommGrpCat.{0} Y} (η : P ⟶ Q) (a : ℕ)
    (z : _root_.TopologicalSpace.OpenCover.FullCech.cochains U P a) (i : Fin (a + 1) → ι) :
    _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U η a z i =
      η.app (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)) (z i) :=
  rfl

/-- The cup product on the sections of the singular cochain presheaves over one open. -/
private def cupP {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) (b d : ℕ) :
    ((singularPresheafComplex f).X b).obj (op W) →+
      ((singularPresheafComplex f).X d).obj (op W) →+
        ((singularPresheafComplex f).X (b + d)).obj (op W) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => AlgebraicTopology.SingularCochains.cup b d x y)
      (fun y y' => cup_add_right b d x y y'))
    (fun x x' => AddMonoidHom.ext fun y => cup_add_left b d x x' y)

/-- The components of the signed cup product, written with the sectionwise cup product. -/
private theorem cechCup_apply' {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (u : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) (i : Fin (a + c + 1) → ι) :
    cechCup f U a b c d u v i = (-1 : ℤ) ^ (b * c) •
      cupP f _ b d
        (((singularPresheafComplex f).X b).map (frontIntersectionHom U a c i).op
          (u (frontIndex a c i)))
        (((singularPresheafComplex f).X d).map (backIntersectionHom U a c i).op
          (v (backIndex a c i))) :=
  rfl

/-- Restriction commutes with the sectionwise cup product. -/
private theorem restrict_cupP {X Y : TopCat.{0}} (f : X ⟶ Y) {W W' : Opens Y} (h : W' ⟶ W)
    (b d : ℕ) (x : ((singularPresheafComplex f).X b).obj (op W))
    (y : ((singularPresheafComplex f).X d).obj (op W)) :
    ((singularPresheafComplex f).X (b + d)).map h.op (cupP f W b d x y) =
      cupP f W' b d (((singularPresheafComplex f).X b).map h.op x)
        (((singularPresheafComplex f).X d).map h.op y) :=
  restrict_cup f h b d x y

/-- Successive restrictions of a presheaf compose. -/
private theorem map_map' {Y : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} Y)
    {A B C : Opens Y} (g : A ⟶ B) (h : B ⟶ C) (x : P.obj (op C)) :
    P.map g.op (P.map h.op x) = P.map (g ≫ h).op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]

/-- Restrictions of the value of a Čech cochain depend only on the index tuple. -/
private theorem map_tuple_congr {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    (P : TopCat.Presheaf AddCommGrpCat.{0} Y) {a : ℕ}
    (z : _root_.TopologicalSpace.OpenCover.FullCech.cochains U P a) {A : Opens Y}
    {τ τ' : Fin (a + 1) → ι} (h : τ = τ')
    (g : A ⟶ TopologicalSpace.OpenCover.IndexTuple.intersection U τ)
    (g' : A ⟶ TopologicalSpace.OpenCover.IndexTuple.intersection U τ') :
    P.map g.op (z τ) = P.map g'.op (z τ') := by
  subst h
  rw [Subsingleton.elim g g']

/-- A cast of full Čech cochains along an equality of Čech degrees acts by reindexing and
restriction. -/
private theorem cochains_cast_cech_apply {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    (P : TopCat.Presheaf AddCommGrpCat.{0} Y) {n m : ℕ} (h : n = m)
    (H : _root_.TopologicalSpace.OpenCover.FullCech.cochains U P n =
      _root_.TopologicalSpace.OpenCover.FullCech.cochains U P m)
    (z : _root_.TopologicalSpace.OpenCover.FullCech.cochains U P n) (i : Fin (m + 1) → ι) :
    cast H z i = P.map (homOfLE (show TopologicalSpace.OpenCover.IndexTuple.intersection U i ≤
        TopologicalSpace.OpenCover.IndexTuple.intersection U (fun k => i (Fin.cast (by omega) k)) from
          le_iInf fun k => iInf_le _ _)).op (z (fun k => i (Fin.cast (by omega) k))) := by
  subst h
  rw [cast_eq, Subsingleton.elim (homOfLE _).op (𝟙 _), P.map_id]
  rfl

section Faces

open TopologicalSpace.OpenCover.IndexTuple

variable {ι : Type} {n : ℕ}


/-- Splitting a sum over `Fin (a + c + 2)` at position `a + 1`. -/
private theorem sum_fin_split {M : Type} [AddCommMonoid M] (a c : ℕ) (F : Fin (a + c + 1 + 1) → M) :
    ∑ x, F x = ∑ k : Fin (a + 1), F ⟨k, by omega⟩ + ∑ k : Fin (c + 1), F ⟨a + 1 + k, by omega⟩ := by
  rw [← Fin.sum_congr' F (show a + 1 + (c + 1) = a + c + 1 + 1 by omega), Fin.sum_univ_add]
  rfl

/-- The value of `Fin.succAbove`. -/
private theorem val_succAbove (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j).val = if j.val < p.val then j.val else j.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

/-- Deleting an index of the front face. -/
private theorem front_face_low (a c : ℕ) (i : Fin (a + c + 1 + 1) → ι) (k : Fin (a + 1)) :
    frontIndex a c (face i ⟨k, by omega⟩) =
      face (frontIndex (a + 1) c fun j => i (Fin.cast (by omega) j)) k.castSucc := by
  funext j
  simp only [frontIndex, face, Function.comp_apply]
  congr 1
  ext
  simp only [val_succAbove, Fin.val_castSucc, Fin.val_cast]

/-- Deleting an index of the front face leaves the back face. -/
private theorem back_face_low (a c : ℕ) (i : Fin (a + c + 1 + 1) → ι) (k : Fin (a + 1)) :
    backIndex a c (face i ⟨k, by omega⟩) =
      backIndex (a + 1) c fun j => i (Fin.cast (by omega) j) := by
  funext j
  simp only [backIndex, face, Function.comp_apply]
  congr 1
  ext
  simp only [val_succAbove, Fin.val_cast]
  split_ifs <;> omega

/-- Deleting an index of the back face leaves the front face. -/
private theorem front_face_high (a c : ℕ) (i : Fin (a + c + 1 + 1) → ι) (k : Fin (c + 1)) :
    frontIndex a c (face i ⟨a + 1 + k, by omega⟩) =
      frontIndex a (c + 1) fun j => i (Fin.cast (by omega) j) := by
  funext j
  simp only [frontIndex, face, Function.comp_apply]
  congr 1
  ext
  simp only [val_succAbove, Fin.val_cast]
  split_ifs <;> omega

/-- Deleting an index of the back face. -/
private theorem back_face_high (a c : ℕ) (i : Fin (a + c + 1 + 1) → ι) (k : Fin (c + 1)) :
    backIndex a c (face i ⟨a + 1 + k, by omega⟩) =
      face (backIndex a (c + 1) fun j => i (Fin.cast (by omega) j)) k.succ := by
  funext j
  simp only [backIndex, face, Function.comp_apply]
  congr 1
  ext
  simp only [val_succAbove, Fin.val_cast, Fin.val_succ]
  split_ifs <;> omega

/-- The front face of the last face. -/
private theorem front_last (a c : ℕ) (i : Fin (a + c + 1 + 1) → ι) :
    face (frontIndex (a + 1) c fun j => i (Fin.cast (by omega) j)) (Fin.last (a + 1)) =
      frontIndex a (c + 1) fun j => i (Fin.cast (by omega) j) := by
  funext j
  simp only [frontIndex, face, Function.comp_apply]
  congr 1
  ext
  simp only [val_succAbove, Fin.val_cast, Fin.val_last]
  split_ifs <;> omega

/-- The back face of the zeroth face. -/
private theorem back_zero (a c : ℕ) (i : Fin (a + c + 1 + 1) → ι) :
    (backIndex (a + 1) c fun j => i (Fin.cast (by omega) j)) =
      face (backIndex a (c + 1) fun j => i (Fin.cast (by omega) j)) 0 := by
  funext j
  simp only [backIndex, face, Function.comp_apply]
  congr 1
  ext
  simp
  omega


/-- Powers of `-1` depend only on the parity of the exponent. -/
private theorem neg_one_pow_congr {m n : ℕ} (h : m % 2 = n % 2) : (-1 : ℤ) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- Congruence of integer multiples. -/
private theorem smul_congr_both {M : Type} [AddCommGroup M] {s s' : ℤ} {p p' : M} (hs : s = s')
    (hp : p = p') : s • p = s' • p' := by
  rw [hs, hp]

/-- Two multiples of one element with opposite coefficients cancel. -/
private theorem smul_add_smul_eq_zero {M : Type} [AddCommGroup M] {s s' : ℤ} {p p' : M}
    (hs : s + s' = 0) (hp : p = p') : s • p + s' • p' = 0 := by
  rw [hp, ← add_smul, hs, zero_smul]
end Faces

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The Čech Leibniz rule `δ(u ⋆ v) = δu ⋆ v + (-1)^{a+b} u ⋆ δv` for the signed cup product. -/
theorem cechCup_horizontal_differential {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (u : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) :
    _root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (b + d)) (a + c)
      (cechCup f U a b c d u v) =
    cast (by congr 1 <;> omega)
      (cechCup f U (a + 1) b c d (_root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X b) a u) v) +
    (-1 : ℤ) ^ (a + b) • cast (by congr 1 <;> omega)
      (cechCup f U a b (c + 1) d u (_root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X d) c v)) := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply,
    cochains_cast_cech_apply U _ (by omega : a + 1 + c = a + c + 1),
    cochains_cast_cech_apply U _ (by omega : a + (c + 1) = a + c + 1),
    _root_.TopologicalSpace.OpenCover.FullCech.differential_apply, cechCup_apply', cechCup_apply',
    _root_.TopologicalSpace.OpenCover.FullCech.differential_apply,
    _root_.TopologicalSpace.OpenCover.FullCech.differential_apply]
  simp only [cechCup_apply', map_zsmul, restrict_cupP, map_sum, map_map',
    AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, Finset.smul_sum, smul_smul]
  rw [sum_fin_split a c, Fin.sum_univ_castSucc (n := a + 1), Fin.sum_univ_succ (n := c + 1)]
  have hsum : ∀ {M : Type} [AddCommGroup M] (p q r s : M), p + q + (r + s) = p + s + (q + r) :=
    fun _ _ _ _ => by abel
  rw [hsum]
  refine Eq.trans (add_zero _).symm (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · refine Finset.sum_congr rfl fun k _ => smul_congr_both ?_
        (congrArg₂ (fun x y => cupP f _ b d x y) (map_tuple_congr U _ u (front_face_low a c i k) _ _)
          (map_tuple_congr U _ v (back_face_low a c i k) _ _))
    simp only [Fin.val_castSucc]
    ring
  · refine Finset.sum_congr rfl fun k _ => smul_congr_both ?_
        (congrArg₂ (fun x y => cupP f _ b d x y) (map_tuple_congr U _ u (front_face_high a c i k) _ _)
          (map_tuple_congr U _ v (back_face_high a c i k) _ _))
    simp only [Fin.val_succ]
    rw [← pow_add, ← pow_add, ← pow_add]
    apply neg_one_pow_congr
    rw [mul_add, mul_one]
    generalize b * c = t
    omega
  · refine (smul_add_smul_eq_zero ?_
      (congrArg₂ (fun x y => cupP f _ b d x y) (map_tuple_congr U _ u (front_last a c i) _ _)
        (map_tuple_congr U _ v (back_zero a c i) _ _))).symm
    simp only [Fin.val_last, Fin.val_zero, pow_zero, mul_one]
    rw [← pow_add, ← pow_add, mul_add, mul_one]
    have : (-1 : ℤ) ^ (a + b + (b * c + b)) = (-1) ^ (b * c + a) := by
      apply neg_one_pow_congr
      generalize b * c = t
      omega
    rw [this, ← add_assoc, pow_succ]
    ring

/-- The singular Leibniz rule for the signed cup product, in the sign convention
`D = δ + (-1)^a d` of the total complex. -/
theorem cechCup_vertical_differential {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (u : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) :
    (-1 : ℤ) ^ (a + c) • _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
      ((singularPresheafComplex f).d (b + d) (b + d + 1)) (a + c)
      (cechCup f U a b c d u v) =
    (-1 : ℤ) ^ a • cast (congrArg (fun n : ℕ => _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) (a + c)) (by omega))
      (cechCup f U a (b + 1) c d
        (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a u) v) +
    (-1 : ℤ) ^ (a + b + c) • cast (congrArg (fun n : ℕ => _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) (a + c)) (by omega))
      (cechCup f U a b c (d + 1) u
        (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d d (d + 1)) c v)) := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    cochains_cast_degree_apply f U (by omega : b + 1 + d = b + d + 1),
    cochains_cast_degree_apply f U (by omega : b + (d + 1) = b + d + 1)]
  rw [coefficientMap_apply', cechCup_apply, cechCup_apply, cechCup_apply]
  exact vertical_core a b c d _ _ _ _
    (NatTrans.naturality_apply ((singularPresheafComplex f).d b (b + 1))
      (frontIntersectionHom U a c i).op (u (frontIndex a c i))).symm
    (NatTrans.naturality_apply ((singularPresheafComplex f).d d (d + 1))
      (backIntersectionHom U a c i).op (v (backIndex a c i))).symm _ _



/-! ## The cup product of higher direct images -/

/-- The sections of the singular cohomology presheaf over `U` are the singular cohomology
`Hᵇ(f⁻¹U; ℤ)`: evaluation at `U` commutes with cohomology. -/
def singularEvaluation {X Y : TopCat.{0}} (f : X ⟶ Y) (U : Opens Y) (b : ℕ) :
    (preCohomology f b).obj (op U) ≃+ AlgebraicTopology.SingularCochains.integralCohomology ((Opens.map f).obj U) b := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive U
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits U
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits U
  exact (_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso (singularPresheafComplex f)
    (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation U) b).symm.addCommGroupIsoToAddEquiv

/-- The cup product `Hᵇ(f⁻¹U; ℤ) × Hᵈ(f⁻¹U; ℤ) → Hᵇ⁺ᵈ(f⁻¹U; ℤ)` on the sections of the
singular cohomology presheaves. -/
def preCohomologyCup {X Y : TopCat.{0}} (f : X ⟶ Y) (b d : ℕ) (U : Opens Y) :
    (preCohomology f b).obj (op U) →ₗ[ℤ]
      (preCohomology f d).obj (op U) →ₗ[ℤ] (preCohomology f (b + d)).obj (op U) :=
  ((AlgebraicTopology.SingularCochains.cohomologyCup ((Opens.map f).obj U) b d).compl₁₂
      (singularEvaluation f U b).toAddMonoidHom.toIntLinearMap
      (singularEvaluation f U d).toAddMonoidHom.toIntLinearMap).compr₂
    (singularEvaluation f U (b + d)).symm.toAddMonoidHom.toIntLinearMap

/-- Under the identification with singular cohomology, the sectionwise product is the cup
product. -/
theorem preCohomologyCup_evaluation {X Y : TopCat.{0}} (f : X ⟶ Y) (b d : ℕ) (U : Opens Y)
    (x : (preCohomology f b).obj (op U)) (y : (preCohomology f d).obj (op U)) :
    singularEvaluation f U (b + d) (preCohomologyCup f b d U x y) =
      AlgebraicTopology.SingularCochains.cohomologyCup
        ((Opens.map f).obj U) b d (singularEvaluation f U b x) (singularEvaluation f U d y) :=
  (singularEvaluation f U (b + d)).apply_symm_apply _

open CochainCocycle in
/-- The cup product of singular cohomology is natural under pullback. -/
private theorem cohomologyCup_pullback {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z', Z)) (b d : ℕ) (x : AlgebraicTopology.SingularCochains.integralCohomology Z b)
    (y : AlgebraicTopology.SingularCochains.integralCohomology Z d) :
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) (b + d)
        (AlgebraicTopology.SingularCochains.cohomologyCup Z b d x y) =
      AlgebraicTopology.SingularCochains.cohomologyCup Z' b d
        (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) b x)
        (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) d y) := by
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ b x
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ d y
  have hm : ∀ (n : ℕ) (z : Cocycle (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)) n),
      HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) n
        (cocycleClass _ n z) =
      cocycleClass _ n (mapCocycle n (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) z) :=
    fun n z => cohomologyHom_cocycleClass n _ z
  rw [hm, hm, AlgebraicTopology.SingularCochains.cohomologyCup_eq_library,
    AlgebraicTopology.SingularCochains.cohomologyCup_eq_library, SingularCapProduct.cupProduct_cocycleClass,
    SingularCapProduct.cupProduct_cocycleClass, hm]
  congr 1
  apply Subtype.ext
  rw [mapCocycle_val, SingularCapProduct.cupCocycle_val, SingularCapProduct.cupCocycle_val, mapCocycle_val,
    mapCocycle_val, ← AlgebraicTopology.SingularCochains.cup_eq_library,
    ← AlgebraicTopology.SingularCochains.cup_eq_library]
  exact AlgebraicTopology.SingularCochains.cup_pullback g b d φ.1 ψ.1


/-- The inclusion `f⁻¹V → f⁻¹U` of inverse images of opens `V ⊆ U`. -/
private def inverseImageInclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {U V : Opens Y} (i : V ⟶ U) :
    C(↥((Opens.map f).obj V), ↥((Opens.map f).obj U)) :=
  ⟨fun p => ⟨p.1, ((Opens.map f).map i).le p.2⟩, by fun_prop⟩

/-- Restriction of the singular cohomology presheaf is pullback along the inclusion of inverse
images. -/
private theorem singularEvaluation_map {X Y : TopCat.{0}} (f : X ⟶ Y) {U V : Opens Y} (i : V ⟶ U) (b : ℕ)
    (x : (preCohomology f b).obj (op U)) :
    singularEvaluation f V b ((preCohomology f b).map i.op x) =
      HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
        (inverseImageInclusion f i)) b (singularEvaluation f U b x) := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive U
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits U
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits U
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive V
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits V
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits V
  let τ : _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) U ⟶
      _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation V :=
    (evaluation (Opens Y)ᵒᵖ AddCommGrpCat).map i.op
  have e : (((singularPresheafComplex f).sc b).mapHomologyIso
        (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation U)).inv ≫
      ShortComplex.homologyMap (((singularPresheafComplex f).sc b).mapNatTrans τ) =
      τ.app _ ≫ (((singularPresheafComplex f).sc b).mapHomologyIso
        (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation V)).inv := by
    rw [ShortComplex.homologyMap_mapNatTrans, Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom e x).symm

section Descent

variable {Y : TopCat.{u}} {P Q : TopCat.Presheaf AddCommGrpCat.{u} Y}
  {F G H : TopCat.Sheaf AddCommGrpCat.{u} Y}

/-- Sections of a sheaf agreeing near every point agree. -/
private theorem sheaf_eq_of_locally (H : TopCat.Sheaf AddCommGrpCat.{u} Y) {W : Opens Y}
    (h h' : H.obj.obj (op W))
    (hloc : ∀ p ∈ W, ∃ (V : Opens Y) (i : V ⟶ W), p ∈ V ∧ H.obj.map i.op h = H.obj.map i.op h') :
    h = h' := by
  choose V i hp hV using hloc
  refine H.eq_of_locally_eq' (fun p : W => V p.1 p.2) W (fun p => i p.1 p.2) ?_ h h'
    (fun p => hV p.1 p.2)
  intro p hpW
  exact Opens.mem_iSup.2 ⟨⟨p, hpW⟩, hp p hpW⟩

/-- A section of the target of a locally surjective morphism lifts near every point. -/
private theorem exists_lift (α : P ⟶ F.obj) [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) α]
    {U : Opens Y} (s : F.obj.obj (op U)) {p : Y} (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ⟶ U) (x : P.obj (op V)), p ∈ V ∧ α.app (op V) x = F.obj.map i.op s := by
  obtain ⟨V, hVU, ⟨x, hx⟩, hpV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff α).1
      (show Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) α from inferInstance) U s p hp
  exact ⟨V, homOfLE hVU, x, hpV, hx⟩

/-- Two sections of the targets of two locally surjective morphisms lift simultaneously near
every point. -/
private theorem exists_lift₂ (α : P ⟶ F.obj) (β : Q ⟶ G.obj)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) β]
    {U : Opens Y} (s : F.obj.obj (op U)) (t : G.obj.obj (op U)) {p : Y} (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ⟶ U) (x : P.obj (op V)) (y : Q.obj (op V)), p ∈ V ∧
      α.app (op V) x = F.obj.map i.op s ∧ β.app (op V) y = G.obj.map i.op t := by
  obtain ⟨V₁, i₁, x, hp₁, hx⟩ := exists_lift α s hp
  obtain ⟨V₂, i₂, y, hp₂, hy⟩ := exists_lift β t hp
  refine ⟨V₁ ⊓ V₂, homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫ i₁, P.map (homOfLE inf_le_left).op x,
    Q.map (homOfLE inf_le_right).op y, ⟨hp₁, hp₂⟩, ?_, ?_⟩
  · rw [NatTrans.naturality_apply, hx, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  · rw [NatTrans.naturality_apply, hy, Subsingleton.elim (homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫ i₁)
      (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫ i₂), op_comp, Functor.map_comp, ConcreteCategory.comp_apply]


/-- Restricting a lift restricts the lifted section. -/
private theorem lift_restrict (α : P ⟶ F.obj) {U V W : Opens Y} (i : V ⟶ U) (g : W ⟶ V)
    {s : F.obj.obj (op U)} {x : P.obj (op V)} (hx : α.app (op V) x = F.obj.map i.op s) :
    α.app (op W) (P.map g.op x) = F.obj.map (g ≫ i).op s := by
  rw [NatTrans.naturality_apply, hx, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

variable (α : P ⟶ F.obj) (β : Q ⟶ G.obj)
  (κ : ∀ U : Opens Y, P.obj (op U) →ₗ[ℤ] Q.obj (op U) →ₗ[ℤ] H.obj.obj (op U))
  (hκ : ∀ {U V : Opens Y} (i : V ⟶ U) (x : P.obj (op U)) (y : Q.obj (op U)),
    H.obj.map i.op (κ U x y) = κ V (P.map i.op x) (Q.map i.op y))
include hκ

/-- A restriction-compatible pairing of presheaves only depends on the images of its arguments
under locally injective morphisms to sheaves, since its target is a sheaf. -/
private theorem pairing_congr [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) α]
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) β] {V : Opens Y}
    {x x' : P.obj (op V)} {y y' : Q.obj (op V)} (hx : α.app (op V) x = α.app (op V) x')
    (hy : β.app (op V) y = β.app (op V) y') : κ V x y = κ V x' y' := by
  have hSx := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology Y) α x x' hx
  have hSy := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology Y) β y y' hy
  refine sheaf_eq_of_locally H _ _ fun p hp => ?_
  obtain ⟨W₁, i₁, h₁, hp₁⟩ := (Opens.mem_grothendieckTopology Y).1 hSx p hp
  obtain ⟨W₂, i₂, h₂, hp₂⟩ := (Opens.mem_grothendieckTopology Y).1 hSy p hp
  refine ⟨W₁ ⊓ W₂, homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ i₁, ⟨hp₁, hp₂⟩, ?_⟩
  have e₁ : P.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ i₁).op x = P.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ i₁).op x' := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg _ h₁
  have e₂ : Q.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ i₁).op y = Q.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ i₁).op y' := by
    rw [Subsingleton.elim (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ i₁) (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ≫ i₂), op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg _ h₂
  rw [hκ, hκ, e₁, e₂]

variable [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) β]
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) α]
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) β]

/-- Over every open, the pairing descends: there is a section of the target restricting to the
pairing of any local lifts of two given sections. -/
private theorem exists_descended_pairing (U : Opens Y) (s : F.obj.obj (op U)) (t : G.obj.obj (op U)) :
    ∃ h : H.obj.obj (op U), ∀ (V : Opens Y) (i : V ⟶ U) (x : P.obj (op V)) (y : Q.obj (op V)),
      α.app (op V) x = F.obj.map i.op s → β.app (op V) y = G.obj.map i.op t →
        H.obj.map i.op h = κ V x y := by
  choose V i x y hp hx hy using fun p : U => exists_lift₂ α β s t p.2
  have hcompat : TopCat.Presheaf.IsCompatible H.obj (fun p => V p)
      (fun p => κ (V p) (x p) (y p)) := by
    intro p q
    rw [hκ, hκ]
    refine pairing_congr α β κ hκ ?_ ?_
    · rw [lift_restrict α _ _ (hx p), lift_restrict α _ _ (hx q),
        Subsingleton.elim (Opens.infLELeft (V p) (V q) ≫ i p) (Opens.infLERight (V p) (V q) ≫ i q)]
    · rw [lift_restrict β _ _ (hy p), lift_restrict β _ _ (hy q),
        Subsingleton.elim (Opens.infLELeft (V p) (V q) ≫ i p) (Opens.infLERight (V p) (V q) ≫ i q)]
  obtain ⟨h, hh, -⟩ := H.existsUnique_gluing' (fun p => V p) U i
    (fun p hpU => Opens.mem_iSup.2 ⟨⟨p, hpU⟩, hp ⟨p, hpU⟩⟩) _ hcompat
  refine ⟨h, fun W j x' y' hx' hy' => sheaf_eq_of_locally H _ _ fun p hpW => ?_⟩
  let q : U := ⟨p, j.le hpW⟩
  refine ⟨W ⊓ V q, homOfLE inf_le_left, ⟨hpW, hp q⟩, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    Subsingleton.elim (homOfLE (inf_le_left : W ⊓ V q ≤ W) ≫ j)
      (homOfLE (inf_le_right : W ⊓ V q ≤ V q) ≫ i q), op_comp, Functor.map_comp,
    ConcreteCategory.comp_apply, hh q, hκ, hκ]
  refine pairing_congr α β κ hκ ?_ ?_
  · rw [lift_restrict α _ _ (hx q), lift_restrict α _ _ hx',
      Subsingleton.elim (homOfLE (inf_le_left : W ⊓ V q ≤ W) ≫ j)
        (homOfLE (inf_le_right : W ⊓ V q ≤ V q) ≫ i q)]
  · rw [lift_restrict β _ _ (hy q), lift_restrict β _ _ hy',
      Subsingleton.elim (homOfLE (inf_le_left : W ⊓ V q ≤ W) ≫ j)
        (homOfLE (inf_le_right : W ⊓ V q ≤ V q) ≫ i q)]

/-- The descended pairing of two sections. -/
private def descendedPairing (U : Opens Y) (s : F.obj.obj (op U)) (t : G.obj.obj (op U)) :
    H.obj.obj (op U) :=
  Classical.choose (exists_descended_pairing α β κ hκ U s t)

/-- The descended pairing restricts to the pairing of any local lifts. -/
private theorem descendedPairing_spec {U V : Opens Y} (i : V ⟶ U) {s : F.obj.obj (op U)}
    {t : G.obj.obj (op U)} {x : P.obj (op V)} {y : Q.obj (op V)}
    (hx : α.app (op V) x = F.obj.map i.op s) (hy : β.app (op V) y = G.obj.map i.op t) :
    H.obj.map i.op (descendedPairing α β κ hκ U s t) = κ V x y :=
  Classical.choose_spec (exists_descended_pairing α β κ hκ U s t) V i x y hx hy

/-- The descended pairing commutes with restriction. -/
private theorem descendedPairing_map {U V : Opens Y} (j : V ⟶ U) (s : F.obj.obj (op U))
    (t : G.obj.obj (op U)) :
    H.obj.map j.op (descendedPairing α β κ hκ U s t) =
      descendedPairing α β κ hκ V (F.obj.map j.op s) (G.obj.map j.op t) := by
  refine sheaf_eq_of_locally H _ _ fun p hp => ?_
  obtain ⟨W, i, x, y, hpW, hx, hy⟩ := exists_lift₂ α β (F.obj.map j.op s) (G.obj.map j.op t) hp
  refine ⟨W, i, hpW, ?_⟩
  rw [descendedPairing_spec α β κ hκ i hx hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp]
  refine descendedPairing_spec α β κ hκ (i ≫ j) ?_ ?_
  · rw [hx, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  · rw [hy, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- The descended pairing is additive in the first argument. -/
private theorem descendedPairing_add_left (U : Opens Y) (s s' : F.obj.obj (op U))
    (t : G.obj.obj (op U)) :
    descendedPairing α β κ hκ U (s + s') t =
      descendedPairing α β κ hκ U s t + descendedPairing α β κ hκ U s' t := by
  refine sheaf_eq_of_locally H _ _ fun p hp => ?_
  obtain ⟨W, i, x, y, hpW, hx, hy⟩ := exists_lift₂ α β s t hp
  obtain ⟨W', i', x', hpW', hx'⟩ := exists_lift α (F.obj.map i.op s') hpW
  refine ⟨W', i' ≫ i, hpW', ?_⟩
  have hx₁ := lift_restrict α i i' hx
  have hy₁ := lift_restrict β i i' hy
  have hx'₁ : α.app (op W') x' = F.obj.map (i' ≫ i).op s' := by
    rw [hx', op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rw [map_add, descendedPairing_spec α β κ hκ (i' ≫ i) hx₁ hy₁,
    descendedPairing_spec α β κ hκ (i' ≫ i) hx'₁ hy₁,
    descendedPairing_spec α β κ hκ (i' ≫ i) (x := P.map i'.op x + x') (by
      rw [map_add, hx₁, hx'₁, map_add]) hy₁, map_add, LinearMap.add_apply]

/-- The descended pairing is additive in the second argument. -/
private theorem descendedPairing_add_right (U : Opens Y) (s : F.obj.obj (op U))
    (t t' : G.obj.obj (op U)) :
    descendedPairing α β κ hκ U s (t + t') =
      descendedPairing α β κ hκ U s t + descendedPairing α β κ hκ U s t' := by
  refine sheaf_eq_of_locally H _ _ fun p hp => ?_
  obtain ⟨W, i, x, y, hpW, hx, hy⟩ := exists_lift₂ α β s t hp
  obtain ⟨W', i', y', hpW', hy'⟩ := exists_lift β (G.obj.map i.op t') hpW
  refine ⟨W', i' ≫ i, hpW', ?_⟩
  have hx₁ := lift_restrict α i i' hx
  have hy₁ := lift_restrict β i i' hy
  have hy'₁ : β.app (op W') y' = G.obj.map (i' ≫ i).op t' := by
    rw [hy', op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rw [map_add, descendedPairing_spec α β κ hκ (i' ≫ i) hx₁ hy₁,
    descendedPairing_spec α β κ hκ (i' ≫ i) hx₁ hy'₁,
    descendedPairing_spec α β κ hκ (i' ≫ i) (y := Q.map i'.op y + y') hx₁ (by
      rw [map_add, hy₁, hy'₁, map_add]), map_add]

/-- The descended pairing is `ℤ`-linear in the first argument. -/
private theorem descendedPairing_smul_left (U : Opens Y) (n : ℤ) (s : F.obj.obj (op U))
    (t : G.obj.obj (op U)) :
    descendedPairing α β κ hκ U (n • s) t = n • descendedPairing α β κ hκ U s t :=
  map_zsmul (AddMonoidHom.mk' (fun s => descendedPairing α β κ hκ U s t)
    fun s s' => descendedPairing_add_left α β κ hκ U s s' t) n s

/-- The descended pairing is `ℤ`-linear in the second argument. -/
private theorem descendedPairing_smul_right (U : Opens Y) (n : ℤ) (s : F.obj.obj (op U))
    (t : G.obj.obj (op U)) :
    descendedPairing α β κ hκ U s (n • t) = n • descendedPairing α β κ hκ U s t :=
  map_zsmul (AddMonoidHom.mk' (fun t => descendedPairing α β κ hκ U s t)
    fun t t' => descendedPairing_add_right α β κ hκ U s t t') n t

/-- The descended pairing as a bilinear pairing of sheaves. -/
private def descendedBilinear : SheafBilinear F G H :=
  ⟨fun U => LinearMap.mk₂ ℤ (descendedPairing α β κ hκ U)
      (descendedPairing_add_left α β κ hκ U) (descendedPairing_smul_left α β κ hκ U)
      (descendedPairing_add_right α β κ hκ U) (descendedPairing_smul_right α β κ hκ U),
    fun _ _ i s t => descendedPairing_map α β κ hκ i s t⟩

end Descent

/-- A restriction-compatible bilinear pairing `κ` of presheaves `P × Q → H` with values in a sheaf
descends uniquely along locally surjective and locally injective morphisms `α : P → F`,
`β : Q → G` to sheaves: there is exactly one bilinear pairing of sheaves `μ : F × G → H` with
`μ(α x, β y) = κ(x, y)` on every open.  Local lifts exist near every point, and their pairings
agree on overlaps because `α` and `β` are locally injective. -/
private theorem existsUnique_sheafBilinear {Y : TopCat.{u}} {P Q : TopCat.Presheaf AddCommGrpCat.{u} Y}
    {F G H : TopCat.Sheaf AddCommGrpCat.{u} Y} (α : P ⟶ F.obj) (β : Q ⟶ G.obj)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) β]
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) α]
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) β]
    (κ : ∀ U : Opens Y, P.obj (op U) →ₗ[ℤ] Q.obj (op U) →ₗ[ℤ] H.obj.obj (op U))
    (hκ : ∀ {U V : Opens Y} (i : V ⟶ U) (x : P.obj (op U)) (y : Q.obj (op U)),
      H.obj.map i.op (κ U x y) = κ V (P.map i.op x) (Q.map i.op y)) :
    ∃! μ : SheafBilinear F G H, ∀ (U : Opens Y) (x : P.obj (op U)) (y : Q.obj (op U)),
      μ.val U (α.app (op U) x) (β.app (op U) y) = κ U x y := by
  refine ⟨descendedBilinear α β κ hκ, fun U x y => ?_, fun μ hμ => ?_⟩
  · have h := descendedPairing_spec α β κ hκ (𝟙 U) (s := α.app (op U) x) (t := β.app (op U) y)
      (x := x) (y := y) (by rw [op_id, F.obj.map_id]; rfl) (by rw [op_id, G.obj.map_id]; rfl)
    rw [op_id, H.obj.map_id] at h
    exact h
  · apply Subtype.ext
    funext U
    refine LinearMap.ext fun s => LinearMap.ext fun t => ?_
    refine sheaf_eq_of_locally H _ _ fun p hp => ?_
    obtain ⟨W, i, x, y, hpW, hx, hy⟩ := exists_lift₂ α β s t hp
    refine ⟨W, i, hpW, ?_⟩
    rw [μ.property, ← hx, ← hy, hμ]
    exact (descendedPairing_spec α β κ hκ i hx hy).symm


/-- The sectionwise cup product commutes with restriction. -/
private theorem preCohomologyCup_map {X Y : TopCat.{0}} (f : X ⟶ Y) (b d : ℕ) {U V : Opens Y} (i : V ⟶ U)
    (x : (preCohomology f b).obj (op U)) (y : (preCohomology f d).obj (op U)) :
    (preCohomology f (b + d)).map i.op (preCohomologyCup f b d U x y) =
      preCohomologyCup f b d V ((preCohomology f b).map i.op x) ((preCohomology f d).map i.op y) := by
  apply (singularEvaluation f V (b + d)).injective
  rw [singularEvaluation_map, preCohomologyCup_evaluation, preCohomologyCup_evaluation,
    singularEvaluation_map, singularEvaluation_map]
  exact cohomologyCup_pullback _ b d _ _

/-- The cup product pairing of the higher direct images: there is exactly one bilinear pairing
`μ : Rᵇf_*ℤ × Rᵈf_*ℤ → Rᵇ⁺ᵈf_*ℤ` with `μ(α_b x, α_d y) = α_{b+d}(x ⌣ y)` on every open, where
`α` is the cohomology unit (equation (U)). -/
theorem sheafCup_existsUnique {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V] (b d : ℕ) :
    ∃! μ : SheafBilinear (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (d)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b + d)),
      ∀ (U : Opens Y) (x : (preCohomology f b).obj (op U)) (y : (preCohomology f d).obj (op U)),
        μ.val U ((cohomologyUnit f hLC I b).app (op U) x) ((cohomologyUnit f hLC I d).app (op U) y) =
          (cohomologyUnit f hLC I (b + d)).app (op U) (preCohomologyCup f b d U x y) := by
  have hW : ∀ n, (Opens.grothendieckTopology Y).W (cohomologyUnit f hLC I n) := fun n =>
    ((Opens.grothendieckTopology Y).W_iff _).2 (cohomologyUnit_sheafification_isIso f hLC I n)
  have := (hW b).isLocallySurjective
  have := (hW d).isLocallySurjective
  have := (hW b).isLocallyInjective
  have := (hW d).isLocallyInjective
  exact existsUnique_sheafBilinear (cohomologyUnit f hLC I b) (cohomologyUnit f hLC I d)
    (fun U => (preCohomologyCup f b d U).compr₂
      ((cohomologyUnit f hLC I (b + d)).app (op U)).hom.toIntLinearMap)
    (fun i x y => (NatTrans.naturality_apply (cohomologyUnit f hLC I (b + d)) i.op _).symm.trans
      (congrArg _ (preCohomologyCup_map f b d i x y)))

/-- The cup product pairing `Rᵇf_*ℤ × Rᵈf_*ℤ → Rᵇ⁺ᵈf_*ℤ` of higher direct images, the
sheafification of the sectionwise cup products. -/
def sheafCup {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] (b d : ℕ) :
    SheafBilinear (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (d)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b + d)) :=
  Classical.choose (sheafCup_existsUnique f hLC I b d).exists

/-- Equation (U): `μ(α_b x, α_d y) = α_{b+d}(x ⌣ y)` on every open. -/
theorem sheafCup_cohomologyUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (b d : ℕ) (U : Opens Y)
    (x : (preCohomology f b).obj (op U)) (y : (preCohomology f d).obj (op U)) :
    (sheafCup f hLC I b d).val U
      ((cohomologyUnit f hLC I b).app (op U) x)
      ((cohomologyUnit f hLC I d).app (op U) y) =
    (cohomologyUnit f hLC I (b + d)).app (op U) (preCohomologyCup f b d U x y) :=
  Classical.choose_spec (sheafCup_existsUnique f hLC I b d).exists U x y

/-- The cup product pairing of higher direct images is the only pairing satisfying (U). -/
theorem sheafCup_unique {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (b d : ℕ) (μ : SheafBilinear (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (d)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b + d)))
    (hμ : ∀ (U : Opens Y) (x : (preCohomology f b).obj (op U))
      (y : (preCohomology f d).obj (op U)),
      μ.val U ((cohomologyUnit f hLC I b).app (op U) x)
        ((cohomologyUnit f hLC I d).app (op U) y) =
      (cohomologyUnit f hLC I (b + d)).app (op U) (preCohomologyCup f b d U x y)) :
    μ = sheafCup f hLC I b d :=
  (sheafCup_existsUnique f hLC I b d).unique hμ
    (Classical.choose_spec (sheafCup_existsUnique f hLC I b d).exists)

end CategoryTheory.Sheaf.Leray.SingularComparison
