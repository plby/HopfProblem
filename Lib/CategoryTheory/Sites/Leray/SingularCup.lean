/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SingularCechCup
public import Lib.CategoryTheory.Sites.Leray.SingularComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian
public import Lib.CategoryTheory.Sites.Leray.ResolutionTransgression
public import Lib.Topology.Sheaves.Sheafification
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Tactic.Ext
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# The total singular Čech complex and its cup product

For `f : X → Y` and an indexed family `U` of opens of `Y`, the total singular Čech cochains are
the direct sum over all bidegrees `(a, b)` of the full Čech cochains
`C^{a,b}(U) = ∏ C^b(f⁻¹(U_{i₀} ∩ ⋯ ∩ U_{iₐ}); ℤ)`, with the total differential
`D = δ + (-1)^a d`.  The signed Čech–singular cup product extends bilinearly to the total
cochains; `D² = 0`, and on homogeneous elements of total degrees `n` and `m`

`D(u ⋆ v) = Du ⋆ v + (-1)^n u ⋆ Dv`.

Bilinear pairings `F × G → H` of sheaves of abelian groups correspond to morphisms out of the
tensor product `F ⊗ G`, the sheafification of the sectionwise tensor product; in particular the
cup product pairing of higher direct images is a morphism `Rᵇf_*ℤ ⊗ Rᵈf_*ℤ → Rᵇ⁺ᵈf_*ℤ`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The total singular Čech cochains: the direct sum over all bidegrees `(a, b)` of the full Čech
`a`-cochains with values in singular `b`-cochains of inverse images. -/
abbrev totalCochains {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) : Type :=
  ⨁ ab : ℕ × ℕ, _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (ab.2)) (ab.1)

/-- The inclusion of the cochains of bidegree `(a, b)` into the total cochains. -/
def totalCochainInclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b : ℕ) : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a) →ₗ[ℤ] totalCochains f U :=
  DirectSum.lof ℤ (ℕ × ℕ) (fun ab : ℕ × ℕ => _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (ab.2)) (ab.1)) (a, b)

/-- The total differential `D = δ + (-1)^a d` on the total singular Čech cochains. -/
def totalCochainDifferential {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) : totalCochains f U →ₗ[ℤ] totalCochains f U :=
  DirectSum.toModule ℤ (ℕ × ℕ) (totalCochains f U) (fun ab =>
    (totalCochainInclusion f U (ab.1 + 1) ab.2).comp
      (_root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X ab.2) ab.1).toIntLinearMap +
    (-1 : ℤ) ^ ab.1 • (totalCochainInclusion f U ab.1 (ab.2 + 1)).comp
      (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d ab.2 (ab.2 + 1)) ab.1).toIntLinearMap)

/-- The bilinear extension of the signed Čech–singular cup product to the total cochains. -/
def totalCochainCup {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) : totalCochains f U →ₗ[ℤ] totalCochains f U →ₗ[ℤ] totalCochains f U :=
  DirectSum.toModule ℤ (ℕ × ℕ) (totalCochains f U →ₗ[ℤ] totalCochains f U) (fun ab =>
    (DirectSum.toModule ℤ (ℕ × ℕ) (_root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (ab.2)) (ab.1) →ₗ[ℤ] totalCochains f U) (fun cd =>
      ((cechCup f U ab.1 ab.2 cd.1 cd.2).compr₂
        (totalCochainInclusion f U (ab.1 + cd.1) (ab.2 + cd.2))).flip)).flip)

/-- On homogeneous components the total cup product is the signed cup product. -/
theorem totalCochainCup_components {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (u : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) :
    totalCochainCup f U (totalCochainInclusion f U a b u) (totalCochainInclusion f U c d v) =
    totalCochainInclusion f U (a + c) (b + d) (cechCup f U a b c d u v) := by
  simp only [totalCochainCup, totalCochainInclusion, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply]

/-- The total differential on a homogeneous component. -/
private theorem totalCochainDifferential_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type}
    (U : ι → Opens Y) (a b : ℕ)
    (x : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a) :
    totalCochainDifferential f U (totalCochainInclusion f U a b x) =
      totalCochainInclusion f U (a + 1) b
          (_root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X b) a x) +
        (-1 : ℤ) ^ a • totalCochainInclusion f U a (b + 1)
          (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
            ((singularPresheafComplex f).d b (b + 1)) a x) := by
  simp only [totalCochainDifferential, totalCochainInclusion, DirectSum.toModule_lof]
  rfl

/-- Inclusions in equal bidegrees agree after transport. -/
private theorem totalCochainInclusion_cast {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type}
    (U : ι → Opens Y) {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (H : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a =
      _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b') a')
    (x : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a) :
    totalCochainInclusion f U a' b' (cast H x) = totalCochainInclusion f U a b x := by
  subst ha hb
  rfl

/-- The square of the total differential vanishes. -/
theorem totalCochainDifferential_square {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (z : totalCochains f U) :
    totalCochainDifferential f U (totalCochainDifferential f U z) = 0 := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  | of ab x =>
    obtain ⟨a, b⟩ := ab
    change totalCochainDifferential f U (totalCochainDifferential f U
      (totalCochainInclusion f U a b x)) = 0
    rw [totalCochainDifferential_inclusion, map_add, map_zsmul, totalCochainDifferential_inclusion,
      totalCochainDifferential_inclusion]
    have e1 := TopologicalSpace.OpenCover.FullCech.differential_differential U
      ((singularPresheafComplex f).X b) a x
    have e2 : _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (b + 1) (b + 1 + 1)) a
          (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
            ((singularPresheafComplex f).d b (b + 1)) a x) = 0 := by
      rw [← TopologicalSpace.OpenCover.FullCech.coefficientMap_comp, HomologicalComplex.d_comp_d,
        TopologicalSpace.OpenCover.FullCech.coefficientMap_zero]
    have e3 := TopologicalSpace.OpenCover.FullCech.coefficientMap_differential U
      ((singularPresheafComplex f).d b (b + 1)) a x
    rw [e1, e3, e2, map_zero, map_zero, smul_zero, add_zero, zero_add, pow_succ, mul_neg_one,
      neg_smul, neg_add_cancel]

/-- The Leibniz rule of the total cup product on bihomogeneous elements. -/
private theorem totalCochainCup_leibniz_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type}
    (U : ι → Opens Y) (a b c d : ℕ)
    (x : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (y : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c) :
    totalCochainDifferential f U (totalCochainCup f U (totalCochainInclusion f U a b x)
        (totalCochainInclusion f U c d y)) =
      totalCochainCup f U (totalCochainDifferential f U (totalCochainInclusion f U a b x))
          (totalCochainInclusion f U c d y) +
        (-1 : ℤ) ^ (a + b) • totalCochainCup f U (totalCochainInclusion f U a b x)
          (totalCochainDifferential f U (totalCochainInclusion f U c d y)) := by
  rw [totalCochainCup_components, totalCochainDifferential_inclusion,
    totalCochainDifferential_inclusion, totalCochainDifferential_inclusion, map_add, map_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul, totalCochainCup_components,
    totalCochainCup_components, totalCochainCup_components, totalCochainCup_components,
    cechCup_horizontal_differential, map_add, map_zsmul,
    totalCochainInclusion_cast f U (show a + 1 + c = a + c + 1 by omega) rfl,
    totalCochainInclusion_cast f U (show a + (c + 1) = a + c + 1 by omega) rfl,
    ← map_zsmul (totalCochainInclusion f U (a + c) (b + d + 1)) ((-1 : ℤ) ^ (a + c)),
    cechCup_vertical_differential, map_add, map_zsmul, map_zsmul,
    totalCochainInclusion_cast f U rfl (show b + 1 + d = b + d + 1 by omega),
    totalCochainInclusion_cast f U rfl (show b + (d + 1) = b + d + 1 by omega),
    smul_add, smul_smul, ← pow_add]
  abel

set_option linter.unusedVariables false in
/-- The Leibniz rule of the total cup product on homogeneous elements: for `u` of total degree
`n`, `D(u ⋆ v) = Du ⋆ v + (-1)^n u ⋆ Dv`. -/
theorem totalCochainCup_leibniz {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (n m : ℕ) (u v : totalCochains f U)
    (hu : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≠ n → u ab = 0)
    (hv : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≠ m → v ab = 0) :
    totalCochainDifferential f U (totalCochainCup f U u v) =
      totalCochainCup f U (totalCochainDifferential f U u) v +
      (-1 : ℤ) ^ n • totalCochainCup f U u (totalCochainDifferential f U v) := by
  classical
  rw [← DirectSum.sum_support_of u, ← DirectSum.sum_support_of v]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p hp => ?_
  have hpn : p.1 + p.2 = n := by
    by_contra h
    exact (DFinsupp.mem_support_iff.1 hp) (hu p h)
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  subst hpn
  exact totalCochainCup_leibniz_inclusion f U a b c d (u (a, b)) (v (c, d))

/-! ## Tensor products of sheaves and bilinear pairings -/

/-- The sectionwise tensor product `U ↦ F(U) ⊗ G(U)` of two sheaves of abelian groups. -/
def tensorPresheaf {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) : TopCat.Presheaf AddCommGrpCat.{u} Y :=
  { obj := fun U => AddCommGrpCat.of (TensorProduct ℤ (F.obj.obj U) (G.obj.obj U))
    map := fun i => AddCommGrpCat.ofHom
      (TensorProduct.map (F.obj.map i).hom.toIntLinearMap
        (G.obj.map i).hom.toIntLinearMap).toAddMonoidHom
    map_id := by
      intro U
      apply AddCommGrpCat.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    map_comp := by
      intro U V W i j
      apply AddCommGrpCat.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy }

/-- The tensor product `F ⊗ G` of sheaves: the sheafification of the sectionwise tensor
product. -/
def sheafTensor {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) : TopCat.Sheaf AddCommGrpCat.{u} Y :=
  (TopCat.Sheaf.sheafification Y).obj (tensorPresheaf F G)

/-- The sheafification unit of the sectionwise tensor product. -/
def tensorUnit {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) : tensorPresheaf F G ⟶ (sheafTensor F G).obj :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (tensorPresheaf F G)

/-- A bilinear pairing of sheaves as a morphism out of the sectionwise tensor product. -/
def bilinearTensorPresheafHom {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (H : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (μ : SheafBilinear F G H) : tensorPresheaf F G ⟶ H.obj :=
  { app := fun U => AddCommGrpCat.ofHom (TensorProduct.lift (μ.val U.unop)).toAddMonoidHom
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro x
      change (TensorProduct.lift (μ.val V.unop))
        (TensorProduct.map (F.obj.map i).hom.toIntLinearMap (G.obj.map i).hom.toIntLinearMap x) =
        (H.obj.map i).hom ((TensorProduct.lift (μ.val U.unop)) x)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact (μ.property V.unop U.unop i.unop x y).symm
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy }

/-- A bilinear pairing of sheaves as a morphism out of their tensor product. -/
def sheafBilinearToHom {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (H : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (μ : SheafBilinear F G H) : sheafTensor F G ⟶ H :=
  ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).homEquiv
    (tensorPresheaf F G) H).symm (bilinearTensorPresheafHom F G H μ)

/-- Every morphism out of the sectionwise tensor product comes from exactly one bilinear
pairing. -/
private theorem bilinearTensorPresheafHom_bijective {Y : TopCat.{u}}
    (F G H : TopCat.Sheaf AddCommGrpCat.{u} Y) :
    Function.Bijective (bilinearTensorPresheafHom F G H) := by
  constructor
  · intro μ μ' h
    apply Subtype.ext
    funext U
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) (TensorProduct.tmul ℤ x y)
    exact this
  · intro φ
    refine ⟨⟨fun U => (TensorProduct.mk ℤ (F.obj.obj (op U)) (G.obj.obj (op U))).compr₂
        (φ.app (op U)).hom.toIntLinearMap, fun U V i x y => ?_⟩, ?_⟩
    · have := (NatTrans.naturality_apply φ i.op (TensorProduct.tmul ℤ x y)).symm
      exact this
    · apply NatTrans.ext
      funext U
      apply AddCommGrpCat.ext
      intro x
      change (TensorProduct.lift _) x = φ.app U x
      induction x using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | tmul x y => exact TensorProduct.lift.tmul _ _
      | add x y hx hy =>
        exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add _ x y).symm

/-- Bilinear pairings of sheaves correspond bijectively to morphisms out of the tensor
product. -/
theorem sheafBilinearToHom_bijective {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (H : TopCat.Sheaf AddCommGrpCat.{u} Y) :
    Function.Bijective (sheafBilinearToHom F G H) :=
  ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).homEquiv
    (tensorPresheaf F G) H).symm.bijective.comp (bilinearTensorPresheafHom_bijective F G H)

/-- Morphisms out of the tensor product of sheaves are bilinear pairings. -/
def sheafTensorHomEquiv {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (H : TopCat.Sheaf AddCommGrpCat.{u} Y) :
    (sheafTensor F G ⟶ H) ≃ SheafBilinear F G H :=
  (Equiv.ofBijective (sheafBilinearToHom F G H) (sheafBilinearToHom_bijective F G H)).symm

/-- The morphism of a bilinear pairing sends `x ⊗ y` to the pairing of `x` and `y`. -/
theorem sheafBilinearToHom_tmul {Y : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (H : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (μ : SheafBilinear F G H) (U : Opens Y)
    (x : F.obj.obj (op U)) (y : G.obj.obj (op U)) :
    (sheafBilinearToHom F G H μ).hom.app (op U)
      ((tensorUnit F G).app (op U) (TensorProduct.tmul ℤ x y)) = μ.val U x y := by
  have h : tensorUnit F G ≫ (sheafBilinearToHom F G H μ).hom = bilinearTensorPresheafHom F G H μ :=
    toSheafify_sheafifyLift (Opens.grothendieckTopology Y) (bilinearTensorPresheafHom F G H μ)
      H.property
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) (TensorProduct.tmul ℤ x y)).trans
    (TensorProduct.lift.tmul _ _)

/-- The cup product pairing of higher direct images as a morphism out of the tensor product
`Rᵇf_*ℤ ⊗ Rᵈf_*ℤ`. -/
def sheafCupMorphism {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (b d : ℕ) :
    sheafTensor (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (d)) ⟶ (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b + d)) :=
  sheafBilinearToHom _ _ _ (sheafCup f hLC I b d)

/-- Equation (U) for the cup product morphism. -/
theorem sheafCupMorphism_cohomologyUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (b d : ℕ)
    (U : Opens Y) (x : (preCohomology f b).obj (op U))
    (y : (preCohomology f d).obj (op U)) :
    (sheafCupMorphism f hLC I b d).hom.app (op U)
      ((tensorUnit (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (b)) (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (d))).app (op U)
        (TensorProduct.tmul ℤ ((cohomologyUnit f hLC I b).app (op U) x)
          ((cohomologyUnit f hLC I d).app (op U) y))) =
    (cohomologyUnit f hLC I (b + d)).app (op U) (preCohomologyCup f b d U x y) := by
  change (sheafBilinearToHom _ _ _ (sheafCup f hLC I b d)).hom.app _ _ = _
  rw [sheafBilinearToHom_tmul]
  exact sheafCup_cohomologyUnit f hLC I b d U x y

end CategoryTheory.Sheaf.Leray.SingularComparison
