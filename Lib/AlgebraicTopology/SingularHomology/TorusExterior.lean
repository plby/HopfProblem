/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.AlgebraicTopology.SingularHomology.TorusCoordinates
import Lib.AlgebraicTopology.SingularHomology.Pontryagin
import Lib.AlgebraicTopology.SingularHomology.PathClass
import Lib.LinearAlgebra.ExteriorPower.MinorCoordinates

/-!
# The homology of the four-torus as an exterior algebra, functorially in the lattice map

For the product torus `(S¹)^4 = ProductTorus 4` (`Lib/AlgebraicTopology/SingularHomology/Torus.lean`):

* the coordinate period loops give `coordinateH1 n : ℤⁿ ≃ H₁((S¹)ⁿ)` (`coordinateH1_bijective`),
  with `coordinateH1 n v = [coordinatePeriodLoop n v]` for every `v` (`coordinateH1_apply`: the
  period loop of a sum is homotopic to the concatenation, since `ℝⁿ` is simply connected), and
  `H₁(torusMatrixMap A)` is `v ↦ A v` in these coordinates (`coordinateH1_matrix_natural`);
* the Pontryagin product makes `⋀²ℤ⁴ → H₂((S¹)⁴)` and `⋀³ℤ⁴ → H₃((S¹)⁴)` isomorphisms
  (`coordinateTorusWedgeTwoEquiv`, `coordinateTorusWedgeThreeEquiv`; surjective because the
  coordinate sub-tori are products of coordinate circles, bijective by rank), natural in an
  integer matrix `A`: `H_b(torusMatrixMap A)` is `⋀ᵇ A` (`coordinateTorusH2ExteriorEquiv_matrix`,
  `coordinateTorusH3ExteriorEquiv_matrix`), and in the bases `eᵢ ∧ eⱼ` (`i < j`) and
  `eᵢ ∧ eⱼ ∧ eₖ` the matrices of `⋀²A`, `⋀³A` are the `2 × 2` and `3 × 3` minors
  (`LocalSystemMatrices.exteriorSquare`, `exteriorCube`; `coordinateTorusH2Coordinates_matrix`,
  `coordinateTorusH3Coordinates_matrix`).

Hatcher, *Algebraic Topology*, §3.B (the homology of a torus as an exterior algebra) and §3.C
(Pontryagin products).

The declarations of the sections "Verbatim" were moved verbatim from `Hopf/Proof/LCP/Specialization.lean`
and `Hopf/Proof/FiniteCore.lean` (2026-10-14, `Lib/reports/center-promotions/RECEIPT-2.md`); their
only change is the removal of the shim layer `Shared/Proof/LibShims.lean` (`SingularChains.*` is
`SingularChains.*`, `PeriodTorusHigherHomology.integerLinearMapModule` is
`SingularHomology.integerLinearMapModule`).  The old proof stated `coordinateH1_four_bijective`,
`coordinateH1_matrix_natural`, `coordinateTorusWedgeTwo_matrix`, `coordinateTorusWedgeThree_matrix`,
`coordinateTorusWedgeTwo_apply_ιMulti_periodLoops`, `coordinateTorusWedgeThree_apply_ιMulti_periodLoops`
and `coordinateH1_four_surjective` through a period domain of its analytic construction (the
argument `p : PeriodDomain`); here they are proved for every rank from the coordinate loops alone
(section "The degree-one coordinates"), under the same names without that argument.
-/

set_option maxSynthPendingDepth 3
open Set Function Filter Topology
open scoped BigOperators Matrix Pointwise TensorProduct

noncomputable section

open PeriodTorusHigherHomology SingularHomology

/-! ## Verbatim from `Hopf/Proof/FiniteCore.lean` -/

abbrev PeriodLattice :=
  Fin 4 → ℤ

abbrev LatticeMatrix :=
  Matrix (Fin 4) (Fin 4) ℤ


def LocalSystemMatrices.pairIndices : Fin 6 → Fin 2 → Fin 4 :=
  ![![0, 1], ![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 3] ]

def LocalSystemMatrices.exteriorSquare (T : LatticeMatrix) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => (T.submatrix (pairIndices i) (pairIndices j)).det

def LocalSystemMatrices.tripleIndices : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3] ]

def LocalSystemMatrices.exteriorCube (T : LatticeMatrix) : LatticeMatrix := fun i j =>
  (T.submatrix (tripleIndices i) (tripleIndices j)).det

/-! ## Verbatim from `Hopf/Proof/LCP/Specialization.lean`: matrices and period loops -/

theorem PeriodTorusHigherHomology.torusMatrixMap_coordinateProjection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℝ) :
    torusMatrixMap A (coordinateProjection n x) =
      coordinateProjection m (A.map (Int.castRingHom ℝ) *ᵥ x) := by
  ext i
  change
    (∑ j, A i j • (x j : AddCircle (1 : ℝ))) = ((∑ j, (A i j : ℝ) * x j : ℝ) : AddCircle (1 : ℝ))
  have h :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (fun j : Fin n => A i j • x j)
      Finset.univ
  calc
    _ = ((∑ j, A i j • x j : ℝ) : AddCircle (1 : ℝ)) := h.symm
    _ = _ := congrArg (fun y : ℝ => (y : AddCircle (1 : ℝ))) (by simp only [zsmul_eq_mul])


theorem PeriodTorusHigherHomology.coordinateCircleMap_positiveLoop_apply {n : ℕ} (v : Fin n → ℤ)
    (t : unitInterval) :
    coordinateCircleMap v (CirclePaths.positiveLoop t) = coordinatePeriodLoop n v t := by
  ext i
  rw [coordinateCircleMap_apply, CirclePaths.positiveLoop_apply, coordinatePeriodLoop_apply]
  change
    ((v i • (t : ℝ) : ℝ) : (SingularHomology.CircleTopology.Circle)) =
      (((t : ℝ) * (v i : ℝ) : ℝ) : (SingularHomology.CircleTopology.Circle))
  congr 1
  simp only [zsmul_eq_mul, mul_comm]

theorem PeriodTorusHigherHomology.coordinateCircleMap_positiveLoop {n : ℕ} (v : Fin n → ℤ) :
    CirclePaths.positiveLoop.map (coordinateCircleMap v).continuous =
      (coordinatePeriodLoop n v).cast (coordinateCircleMap_zero v) (coordinateCircleMap_zero v) :=
  by
  apply Path.ext
  funext t
  exact coordinateCircleMap_positiveLoop_apply v t

theorem PeriodTorusHigherHomology.coordinateCircleMap_positiveHomology {n : ℕ} (v : Fin n → ℤ) :
    SingularChains.inducedHomology (coordinateCircleMap v)
        (SingularChains.loopHomologyClass CirclePaths.positiveLoop) =
      SingularChains.loopHomologyClass (coordinatePeriodLoop n v) := by
  rw [SingularChains.inducedHomology_loopHomologyClass, coordinateCircleMap_positiveLoop]
  rfl


theorem PeriodTorusHigherHomology.torusMatrixMap_coordinatePeriodLoop_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) (t : unitInterval) :
    torusMatrixMap A (coordinatePeriodLoop n v t) = coordinatePeriodLoop m (A *ᵥ v) t := by
  rw [coordinatePeriodLoop_eq_projection, torusMatrixMap_coordinateProjection,
    coordinatePeriodLoop_eq_projection, Matrix.mulVec_smul]
  congr 2
  ext i
  exact ((Int.castRingHom ℝ).map_mulVec A v i).symm

theorem PeriodTorusHigherHomology.torusMatrixMap_coordinatePeriodLoop {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    (coordinatePeriodLoop n v).map (torusMatrixMap A).continuous =
      (coordinatePeriodLoop m (A *ᵥ v)).cast (torusMatrixMap_zero A) (torusMatrixMap_zero A) := by
  apply Path.ext
  funext t
  exact torusMatrixMap_coordinatePeriodLoop_apply A v t

theorem PeriodTorusHigherHomology.torusMatrixMap_coordinatePeriodHomology {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    SingularChains.inducedHomology (torusMatrixMap A)
        (SingularChains.loopHomologyClass (coordinatePeriodLoop n v)) =
      SingularChains.loopHomologyClass (coordinatePeriodLoop m (A *ᵥ v)) := by
  rw [SingularChains.inducedHomology_loopHomologyClass, torusMatrixMap_coordinatePeriodLoop]
  rfl


theorem PeriodTorusHigherHomology.productTorusSucc_inverse_eq_add (n : ℕ) :
    ((productTorusSuccHomeomorph n).symm :
        C((SingularHomology.CircleTopology.Circle) × ProductTorus n,
          ProductTorus (n + 1))) =
      (PeriodTorusHigherHomologyPontryagin.additionMap (ProductTorus (n + 1))).comp
        ((torusHeadCircleMap n).prodMap (torusTailMap n)) := by
  apply ContinuousMap.ext
  rintro ⟨z, x⟩
  change Fin.cons z x = torusHeadCircleMap n z + torusTailMap n x
  rw [torusHeadCircleMap_apply, torusTailMap_apply]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem PeriodTorusHigherHomology.torusSplit_positiveCircleCross (r n : ℕ)
    (b : SingularMayerVietoris.SingularHomology (ProductTorus r) n) :
    SingularMayerVietoris.singularHomologyMap ((productTorusSuccHomeomorph r).symm : C(_, _))
        (n + 1) (positiveCircleCross (ProductTorus r) n b) =
      PeriodTorusHigherHomologyPontryagin.product (ProductTorus (r + 1)) n
        (SingularMayerVietoris.singularHomologyMap (torusHeadCircleMap r) 1
          (SingularChains.loopHomologyClass CirclePaths.positiveLoop))
        (SingularMayerVietoris.singularHomologyMap (torusTailMap r) n b) := by
  rw [PeriodTorusHigherHomologyPontryagin.product_apply]
  have h :=
    SingularHomology.crossProductHomology_natural (torusHeadCircleMap r) (torusTailMap r) n
      (SingularChains.loopHomologyClass CirclePaths.positiveLoop) b
  rw [← h]
  rw [productTorusSucc_inverse_eq_add, singularHomologyMap_comp]
  rfl

theorem PeriodTorusHigherHomology.torusHeadCircleMap_positiveHomology (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap (torusHeadCircleMap n) 1
        (SingularChains.loopHomologyClass CirclePaths.positiveLoop) =
      SingularChains.loopHomologyClass (coordinatePeriodLoop (n + 1) (Pi.single 0 1)) :=
  coordinateCircleMap_positiveHomology (Pi.single (0 : Fin (n + 1)) 1)

theorem PeriodTorusHigherHomology.productTorusTopClass_succ_product (n : ℕ) :
    productTorusTopClass (n + 1) =
      PeriodTorusHigherHomologyPontryagin.product (ProductTorus (n + 1)) n
        (SingularChains.loopHomologyClass (coordinatePeriodLoop (n + 1) (Pi.single 0 1)))
        (SingularMayerVietoris.singularHomologyMap (torusTailMap n) n (productTorusTopClass n)) :=
  by
  rw [productTorusTopClass_succ_cross, torusSplit_positiveCircleCross,
    torusHeadCircleMap_positiveHomology]

theorem PeriodTorusHigherHomology.productTorusTopClass_one :
    productTorusTopClass 1 =
      SingularChains.loopHomologyClass (coordinatePeriodLoop 1 (Pi.single 0 1)) := by
  rw [productTorusTopClass_succ_cross, productTorusTopClass_zero, positiveCircleCross,
    crossProductHomology_pointClass_right]
  have hmap :
    ((productTorusSuccHomeomorph 0).symm :
            C((SingularHomology.CircleTopology.Circle) × ProductTorus 0,
              ProductTorus 1)).comp
        (crossInsertRight (0 : ProductTorus 0)) =
      torusHeadCircleMap 0 := by
    apply ContinuousMap.ext
    intro z
    rw [torusHeadCircleMap_apply]
    rfl
  rw [← LinearMap.comp_apply, ← singularHomologyMap_comp, hmap]
  exact torusHeadCircleMap_positiveHomology 0

theorem PeriodTorusHigherHomology.productTorusTopClass_two :
    productTorusTopClass 2 =
      PeriodTorusHigherHomologyPontryagin.product (ProductTorus 2) 1
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 2 (Pi.single 0 1)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 2 (Pi.single 1 1))) := by
  rw [productTorusTopClass_succ_product, productTorusTopClass_one,
    torusTailMap_coordinatePeriodHomology]
  congr 3
  decide

theorem PeriodTorusHigherHomology.productTorusTopClass_three :
    productTorusTopClass 3 =
      PeriodTorusHigherHomologyPontryagin.tripleProduct (ProductTorus 3)
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 3 (Pi.single 0 1)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 3 (Pi.single 1 1)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 3 (Pi.single 2 1))) := by
  rw [productTorusTopClass_succ_product, productTorusTopClass_two,
    PeriodTorusHigherHomologyPontryagin.product_natural (torusTailMap 2) (torusTailMap_add 2),
    torusTailMap_coordinatePeriodHomology, torusTailMap_coordinatePeriodHomology]
  have h₁ : Fin.cons 0 (Pi.single 0 1 : Fin 2 → ℤ) = (Pi.single 1 1 : Fin 3 → ℤ) := by decide
  have h₂ : Fin.cons 0 (Pi.single 1 1 : Fin 2 → ℤ) = (Pi.single 2 1 : Fin 3 → ℤ) := by decide
  rw [h₁, h₂]
  rfl


attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
def PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo (G : Type) [TopologicalSpace G]
    [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) :
    (⋀[ℤ]^2 PeriodLattice) →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 2 :=
  (homologyWedgeTwo G).comp (exteriorPower.map 2 c)

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
@[simp]
theorem PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo_apply_ιMulti (G : Type)
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (v : Fin 2 → PeriodLattice) :
    latticeWedgeTwo G c (exteriorPower.ιMulti ℤ 2 v) = product11 G (c (v 0)) (c (v 1)) := by
  change homologyWedgeTwo G (exteriorPower.map 2 c (exteriorPower.ιMulti ℤ 2 v)) = _
  rw [exteriorPower.map_apply_ιMulti, homologyWedgeTwo_apply_ιMulti]
  rfl

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
theorem PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo_natural {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)] {H : Type}
    [TopologicalSpace H] [AddCommGroup H] [IsTopologicalAddGroup H]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology H 2)] (f : C(G, H))
    (hf : ∀ x y, f (x + y) = f x + f y)
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1)
    (d : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology H 1) (A : PeriodLattice →ₗ[ℤ] PeriodLattice)
    (hmark : ∀ v, SingularMayerVietoris.singularHomologyMap f 1 (c v) = d (A v)) :
    (SingularMayerVietoris.singularHomologyMap f 2).comp (latticeWedgeTwo G c) =
      (latticeWedgeTwo H d).comp (exteriorPower.map 2 A) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change
    SingularMayerVietoris.singularHomologyMap f 2
        (latticeWedgeTwo G c (exteriorPower.ιMulti ℤ 2 v)) =
      latticeWedgeTwo H d (exteriorPower.map 2 A (exteriorPower.ιMulti ℤ 2 v))
  rw [exteriorPower.map_apply_ιMulti, latticeWedgeTwo_apply_ιMulti, latticeWedgeTwo_apply_ιMulti]
  rw [product_natural f hf 1, hmark, hmark]
  rfl


attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
def PeriodTorusHigherHomologyPontryagin.latticeWedgeThree (G : Type) [TopologicalSpace G]
    [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) :
    (⋀[ℤ]^3 PeriodLattice) →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 3 :=
  (homologyWedgeThree G).comp (exteriorPower.map 3 c)

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
@[simp]
theorem PeriodTorusHigherHomologyPontryagin.latticeWedgeThree_apply_ιMulti (G : Type)
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (v : Fin 3 → PeriodLattice) :
    latticeWedgeThree G c (exteriorPower.ιMulti ℤ 3 v) =
      tripleProduct G (c (v 0)) (c (v 1)) (c (v 2)) := by
  change homologyWedgeThree G (exteriorPower.map 3 c (exteriorPower.ιMulti ℤ 3 v)) = _
  rw [exteriorPower.map_apply_ιMulti, homologyWedgeThree_apply_ιMulti]
  rfl

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
theorem PeriodTorusHigherHomologyPontryagin.latticeWedgeThree_natural {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)] {H : Type}
    [TopologicalSpace H] [AddCommGroup H] [IsTopologicalAddGroup H]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology H 2)] (f : C(G, H))
    (hf : ∀ x y, f (x + y) = f x + f y)
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1)
    (d : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology H 1) (A : PeriodLattice →ₗ[ℤ] PeriodLattice)
    (hmark : ∀ v, SingularMayerVietoris.singularHomologyMap f 1 (c v) = d (A v)) :
    (SingularMayerVietoris.singularHomologyMap f 3).comp (latticeWedgeThree G c) =
      (latticeWedgeThree H d).comp (exteriorPower.map 3 A) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change
    SingularMayerVietoris.singularHomologyMap f 3
        (latticeWedgeThree G c (exteriorPower.ιMulti ℤ 3 v)) =
      latticeWedgeThree H d (exteriorPower.map 3 A (exteriorPower.ιMulti ℤ 3 v))
  rw [exteriorPower.map_apply_ιMulti, latticeWedgeThree_apply_ιMulti,
    latticeWedgeThree_apply_ιMulti]
  rw [tripleProduct_natural f hf, hmark, hmark, hmark]
  rfl

theorem PeriodTorusHigherHomologyPontryagin.product11_mem_range_latticeWedgeTwo (G : Type)
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c)
    (a b : SingularMayerVietoris.SingularHomology G 1) :
    product11 G a b ∈ LinearMap.range (latticeWedgeTwo G c) := by
  obtain ⟨v, rfl⟩ := hc a
  obtain ⟨w, rfl⟩ := hc b
  refine ⟨exteriorPower.ιMulti ℤ 2 ![v, w], ?_⟩
  simp

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
theorem PeriodTorusHigherHomologyPontryagin.tripleProduct_mem_range_latticeWedgeThree (G : Type)
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c)
    (a b d : SingularMayerVietoris.SingularHomology G 1) :
    tripleProduct G a b d ∈ LinearMap.range (latticeWedgeThree G c) := by
  obtain ⟨v, rfl⟩ := hc a
  obtain ⟨w, rfl⟩ := hc b
  obtain ⟨u, rfl⟩ := hc d
  refine ⟨exteriorPower.ιMulti ℤ 3 ![v, w, u], ?_⟩
  simp

theorem PeriodTorusHigherHomology.productTorusTopClass_two_is_product :
    ∃ a b : SingularMayerVietoris.SingularHomology (ProductTorus 2) 1,
      productTorusTopClass 2 =
        PeriodTorusHigherHomologyPontryagin.product11 (ProductTorus 2) a b := by
  refine
    ⟨SingularChains.loopHomologyClass (coordinatePeriodLoop 2 (Pi.single 0 1)),
      SingularMayerVietoris.singularHomologyMap (torusTailMap 1) 1 (productTorusTopClass 1), ?_⟩
  exact productTorusTopClass_succ_product 1

theorem PeriodTorusHigherHomology.productTorusTopClass_three_is_tripleProduct :
    ∃ a b c : SingularMayerVietoris.SingularHomology (ProductTorus 3) 1,
      productTorusTopClass 3 =
        PeriodTorusHigherHomologyPontryagin.tripleProduct (ProductTorus 3) a b c := by
  obtain ⟨a, b, hab⟩ := productTorusTopClass_two_is_product
  refine
    ⟨SingularChains.loopHomologyClass (coordinatePeriodLoop 3 (Pi.single 0 1)),
      SingularMayerVietoris.singularHomologyMap (torusTailMap 2) 1 a,
      SingularMayerVietoris.singularHomologyMap (torusTailMap 2) 1 b, ?_⟩
  rw [PeriodTorusHigherHomologyPontryagin.tripleProduct_apply,
    productTorusTopClass_succ_product 2, hab,
    PeriodTorusHigherHomologyPontryagin.product_natural (torusTailMap 2) (torusTailMap_add 2) 1]

theorem PeriodTorusHigherHomology.map_topClass_two_mem_range_latticeWedgeTwo {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c)
    (f : C(ProductTorus 2, G)) (hf : ∀ x y, f (x + y) = f x + f y) :
    SingularMayerVietoris.singularHomologyMap f 2 (productTorusTopClass 2) ∈
      LinearMap.range (PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo G c) := by
  obtain ⟨a, b, hab⟩ := productTorusTopClass_two_is_product
  rw [hab, PeriodTorusHigherHomologyPontryagin.product_natural f hf 1]
  exact PeriodTorusHigherHomologyPontryagin.product11_mem_range_latticeWedgeTwo G c hc _ _

theorem PeriodTorusHigherHomology.map_topClass_three_mem_range_latticeWedgeThree {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)]
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c)
    (f : C(ProductTorus 3, G)) (hf : ∀ x y, f (x + y) = f x + f y) :
    SingularMayerVietoris.singularHomologyMap f 3 (productTorusTopClass 3) ∈
      LinearMap.range (PeriodTorusHigherHomologyPontryagin.latticeWedgeThree G c) := by
  obtain ⟨a, b, d, habd⟩ := productTorusTopClass_three_is_tripleProduct
  rw [habd, PeriodTorusHigherHomologyPontryagin.tripleProduct_natural f hf]
  exact PeriodTorusHigherHomologyPontryagin.tripleProduct_mem_range_latticeWedgeThree G c hc _ _ _


theorem PeriodTorusHigherHomology.torusMatrixMap_omitHeadMatrix {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℤ) (x : ProductTorus n) :
    torusMatrixMap (omitHeadMatrix A) x = Fin.cons 0 (torusMatrixMap A x) := by
  have hzero (j : Fin n) : omitHeadMatrix A 0 j = 0 := rfl
  have hsucc (i : Fin r) (j : Fin n) : omitHeadMatrix A i.succ j = A i j := rfl
  funext i
  change (∑ j, omitHeadMatrix A i j • x j) = _
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [hzero]
  · simp [hsucc]

theorem PeriodTorusHigherHomology.torusMatrixMap_takeHeadMatrix {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℤ) (x : ProductTorus (n + 1)) :
    torusMatrixMap (takeHeadMatrix A) x = Fin.cons (x 0) (torusMatrixMap A (fun k => x k.succ)) :=
  by
  funext i
  change (∑ j, takeHeadMatrix A i j • x j) = _
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [takeHeadMatrix, Fin.sum_univ_succ]
  · simp [takeHeadMatrix, Fin.sum_univ_succ]


theorem PeriodTorusHigherHomology.coordinateTorusMap_eq_torusMatrixMap (r n : ℕ)
    (i : Fin (r.choose n)) :
    coordinateTorusMap r n i = torusMatrixMap (coordinateTorusMatrix r n i) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => rw [coordinateTorusMap_degree_zero, torusMatrixMap_zero_source]
    | succ n => exact Fin.elim0 i
  | succ r ih =>
    cases n with
    | zero => rw [coordinateTorusMap_degree_zero, torusMatrixMap_zero_source]
    | succ n =>
      obtain ⟨j, rfl⟩ := (binomialPascalIndexEquiv r n).symm.surjective i
      cases j with
      | inl j =>
        apply ContinuousMap.ext
        intro x
        rw [coordinateTorusMap_omit_apply, coordinateTorusMatrix_omit,
          torusMatrixMap_omitHeadMatrix, ih (n + 1) j]
      | inr j =>
        apply ContinuousMap.ext
        intro x
        rw [coordinateTorusMap_take_apply, coordinateTorusMatrix_take,
          torusMatrixMap_takeHeadMatrix, ih n j]



@[simp]
theorem PeriodTorusHigherHomology.coordinateTorusMap_add (r n : ℕ) (i : Fin (r.choose n))
    (x y : ProductTorus n) :
    coordinateTorusMap r n i (x + y) = coordinateTorusMap r n i x + coordinateTorusMap r n i y := by
  simpa only [coordinateTorusMap_eq_torusMatrixMap] using
    torusMatrixMap_add (coordinateTorusMatrix r n i) x y


theorem PeriodTorusHigherHomology.coordinateTorusMapAlong_add {X : Type} [TopologicalSpace X]
    [Add X] {r : ℕ} (e : X ≃ₜ ProductTorus r) (he : ∀ x y, e (x + y) = e x + e y) (n : ℕ)
    (i : Fin (r.choose n)) (x y : ProductTorus n) :
    coordinateTorusMapAlong e n i (x + y) =
      coordinateTorusMapAlong e n i x + coordinateTorusMapAlong e n i y := by
  change
    e.symm (coordinateTorusMap r n i (x + y)) =
      e.symm (coordinateTorusMap r n i x) + e.symm (coordinateTorusMap r n i y)
  rw [coordinateTorusMap_add]
  exact homeomorph_symm_add_of_add e he _ _

abbrev PeriodTorusHigherHomologyExterior.latticeExterior (n : ℕ) :=
  ⋀[ℤ]^n PeriodLattice

def PeriodTorusHigherHomologyExterior.latticeBasis : Module.Basis (Fin 4) ℤ PeriodLattice :=
  Pi.basisFun ℤ (Fin 4)

def PeriodTorusHigherHomologyExterior.latticeExteriorBasis (n : ℕ) :
    Module.Basis (Set.powersetCard (Fin 4) n) ℤ (latticeExterior n) :=
  standardExteriorBasis 4 n

theorem PeriodTorusHigherHomologyExterior.pairIndices_strictMono (i : Fin 6) :
    StrictMono (LocalSystemMatrices.pairIndices i) := by fin_cases i <;> decide

theorem PeriodTorusHigherHomologyExterior.tripleIndices_strictMono (i : Fin 4) :
    StrictMono (LocalSystemMatrices.tripleIndices i) := by fin_cases i <;> decide

theorem PeriodTorusHigherHomologyExterior.pairIndices_injective :
    Function.Injective LocalSystemMatrices.pairIndices := by decide

theorem PeriodTorusHigherHomologyExterior.tripleIndices_injective :
    Function.Injective LocalSystemMatrices.tripleIndices := by decide

def PeriodTorusHigherHomologyExterior.pairEmbedding (i : Fin 6) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (LocalSystemMatrices.pairIndices i) (pairIndices_strictMono i)

def PeriodTorusHigherHomologyExterior.tripleEmbedding (i : Fin 4) : Fin 3 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (LocalSystemMatrices.tripleIndices i) (tripleIndices_strictMono i)

def PeriodTorusHigherHomologyExterior.pairSubset (i : Fin 6) : Set.powersetCard (Fin 4) 2 :=
  Set.powersetCard.ofFinEmbEquiv (pairEmbedding i)

def PeriodTorusHigherHomologyExterior.tripleSubset (i : Fin 4) : Set.powersetCard (Fin 4) 3 :=
  Set.powersetCard.ofFinEmbEquiv (tripleEmbedding i)

@[simp]
theorem PeriodTorusHigherHomologyExterior.pairSubset_ordered (i : Fin 6) :
    (Set.powersetCard.ofFinEmbEquiv.symm (pairSubset i) : Fin 2 → Fin 4) =
      LocalSystemMatrices.pairIndices i := by
  rw [pairSubset, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem PeriodTorusHigherHomologyExterior.tripleSubset_ordered (i : Fin 4) :
    (Set.powersetCard.ofFinEmbEquiv.symm (tripleSubset i) : Fin 3 → Fin 4) =
      LocalSystemMatrices.tripleIndices i := by
  rw [tripleSubset, Equiv.symm_apply_apply]
  rfl

theorem PeriodTorusHigherHomologyExterior.pairSubset_injective : Function.Injective pairSubset := by
  intro i j hij
  apply pairIndices_injective
  simpa only [pairSubset_ordered] using
    congrArg (fun s => (Set.powersetCard.ofFinEmbEquiv.symm s : Fin 2 → Fin 4)) hij

theorem PeriodTorusHigherHomologyExterior.tripleSubset_injective :
    Function.Injective tripleSubset := by
  intro i j hij
  apply tripleIndices_injective
  simpa only [tripleSubset_ordered] using
    congrArg (fun s => (Set.powersetCard.ofFinEmbEquiv.symm s : Fin 3 → Fin 4)) hij

theorem PeriodTorusHigherHomologyExterior.pairSubset_bijective : Function.Bijective pairSubset := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨pairSubset_injective, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, show Nat.choose 4 2 = 6 by decide] using
    (Set.powersetCard.card (Fin 4) 2).symm

theorem PeriodTorusHigherHomologyExterior.tripleSubset_bijective :
    Function.Bijective tripleSubset := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨tripleSubset_injective, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, show Nat.choose 4 3 = 4 by decide] using
    (Set.powersetCard.card (Fin 4) 3).symm

def PeriodTorusHigherHomologyExterior.pairSubsetEquiv : Fin 6 ≃ Set.powersetCard (Fin 4) 2 :=
  Equiv.ofBijective pairSubset pairSubset_bijective

def PeriodTorusHigherHomologyExterior.tripleSubsetEquiv : Fin 4 ≃ Set.powersetCard (Fin 4) 3 :=
  Equiv.ofBijective tripleSubset tripleSubset_bijective

def PeriodTorusHigherHomologyExterior.squareBasis : Module.Basis (Fin 6) ℤ (latticeExterior 2) :=
  (latticeExteriorBasis 2).reindex pairSubsetEquiv.symm

def PeriodTorusHigherHomologyExterior.cubeBasis : Module.Basis (Fin 4) ℤ (latticeExterior 3) :=
  (latticeExteriorBasis 3).reindex tripleSubsetEquiv.symm

theorem PeriodTorusHigherHomologyExterior.squareBasis_apply (i : Fin 6) :
    squareBasis i = exteriorPower.ιMulti ℤ 2 (latticeBasis ∘ LocalSystemMatrices.pairIndices i) :=
  by
  rw [squareBasis, Module.Basis.reindex_apply]
  change (Pi.basisFun ℤ (Fin 4)).exteriorPower 2 (pairSubset i) = _
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, pairSubset_ordered]
  rfl

theorem PeriodTorusHigherHomologyExterior.cubeBasis_apply (i : Fin 4) :
    cubeBasis i = exteriorPower.ιMulti ℤ 3 (latticeBasis ∘ LocalSystemMatrices.tripleIndices i) :=
  by
  rw [cubeBasis, Module.Basis.reindex_apply]
  change (Pi.basisFun ℤ (Fin 4)).exteriorPower 3 (tripleSubset i) = _
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, tripleSubset_ordered]
  rfl

def PeriodTorusHigherHomologyExterior.squareCoordinates : latticeExterior 2 ≃ₗ[ℤ] (Fin 6 → ℤ) :=
  squareBasis.equivFun

def PeriodTorusHigherHomologyExterior.cubeCoordinates : latticeExterior 3 ≃ₗ[ℤ] (Fin 4 → ℤ) :=
  cubeBasis.equivFun

@[simp]
theorem PeriodTorusHigherHomologyExterior.squareCoordinates_apply (x : latticeExterior 2)
    (i : Fin 6) : squareCoordinates x i = squareBasis.repr x i :=
  congrFun (squareBasis.equivFun_apply x) i

@[simp]
theorem PeriodTorusHigherHomologyExterior.cubeCoordinates_apply (x : latticeExterior 3)
    (i : Fin 4) : cubeCoordinates x i = cubeBasis.repr x i :=
  congrFun (cubeBasis.equivFun_apply x) i

theorem PeriodTorusHigherHomologyExterior.latticeExterior_finrank (n : ℕ) :
    Module.finrank ℤ (latticeExterior n) = Nat.choose 4 n := by
  rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis latticeBasis, Fintype.card_fin]

theorem PeriodTorusHigherHomology.coordinateTorusClassAlong_mem_range_latticeWedgeTwo {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)] {r : ℕ}
    (e : G ≃ₜ ProductTorus r) (he : ∀ x y, e (x + y) = e x + e y)
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c)
    (i : Fin (r.choose 2)) :
    coordinateTorusClassAlong e 2 i ∈
      LinearMap.range (PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo G c) :=
  map_topClass_two_mem_range_latticeWedgeTwo c hc (coordinateTorusMapAlong e 2 i)
    (coordinateTorusMapAlong_add e he 2 i)

theorem PeriodTorusHigherHomology.coordinateTorusClassAlong_mem_range_latticeWedgeThree {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)] {r : ℕ}
    (e : G ≃ₜ ProductTorus r) (he : ∀ x y, e (x + y) = e x + e y)
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c)
    (i : Fin (r.choose 3)) :
    coordinateTorusClassAlong e 3 i ∈
      LinearMap.range (PeriodTorusHigherHomologyPontryagin.latticeWedgeThree G c) :=
  map_topClass_three_mem_range_latticeWedgeThree c hc (coordinateTorusMapAlong e 3 i)
    (coordinateTorusMapAlong_add e he 3 i)

theorem PeriodTorusHigherHomology.latticeWedgeTwo_surjective_of_torusHomeomorph {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)] {r : ℕ}
    (e : G ≃ₜ ProductTorus r) (he : ∀ x y, e (x + y) = e x + e y)
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c) :
    Function.Surjective (PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo G c) :=
  surjective_of_coordinateTorusClassAlong_mem_range e 2
    (PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo G c)
    (coordinateTorusClassAlong_mem_range_latticeWedgeTwo e he c hc)

theorem PeriodTorusHigherHomology.latticeWedgeThree_surjective_of_torusHomeomorph {G : Type}
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [Module.IsTorsionFree ℤ (SingularMayerVietoris.SingularHomology G 2)] {r : ℕ}
    (e : G ≃ₜ ProductTorus r) (he : ∀ x y, e (x + y) = e x + e y)
    (c : PeriodLattice →ₗ[ℤ] SingularMayerVietoris.SingularHomology G 1) (hc : Function.Surjective c) :
    Function.Surjective (PeriodTorusHigherHomologyPontryagin.latticeWedgeThree G c) :=
  surjective_of_coordinateTorusClassAlong_mem_range e 3
    (PeriodTorusHigherHomologyPontryagin.latticeWedgeThree G c)
    (coordinateTorusClassAlong_mem_range_latticeWedgeThree e he c hc)

def PeriodTorusHigherHomologyExterior.exteriorMap (n : ℕ) (T : LatticeMatrix) :
    latticeExterior n →ₗ[ℤ] latticeExterior n :=
  exteriorPower.map n T.mulVecLin

theorem PeriodTorusHigherHomologyExterior.squareMap_coefficient (T : LatticeMatrix)
    (i j : Fin 6) :
    squareBasis.repr (exteriorMap 2 T (squareBasis j)) i =
      LocalSystemMatrices.exteriorSquare T i j := by
  rw [squareBasis, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  change
    (standardExteriorBasis 4 2).repr
        (exteriorPower.map 2 T.mulVecLin (standardExteriorBasis 4 2 (pairSubset j)))
        (pairSubset i) =
      _
  rw [standardExterior_map_coefficient, pairSubset_ordered, pairSubset_ordered]
  rfl

theorem PeriodTorusHigherHomologyExterior.cubeMap_coefficient (T : LatticeMatrix) (i j : Fin 4) :
    cubeBasis.repr (exteriorMap 3 T (cubeBasis j)) i = LocalSystemMatrices.exteriorCube T i j := by
  rw [cubeBasis, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  change
    (standardExteriorBasis 4 3).repr
        (exteriorPower.map 3 T.mulVecLin (standardExteriorBasis 4 3 (tripleSubset j)))
        (tripleSubset i) =
      _
  rw [standardExterior_map_coefficient, tripleSubset_ordered, tripleSubset_ordered]
  rfl

theorem PeriodTorusHigherHomologyExterior.squareMap_toMatrix (T : LatticeMatrix) :
    LinearMap.toMatrix squareBasis squareBasis (exteriorMap 2 T) =
      LocalSystemMatrices.exteriorSquare T := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact squareMap_coefficient T i j

theorem PeriodTorusHigherHomologyExterior.cubeMap_toMatrix (T : LatticeMatrix) :
    LinearMap.toMatrix cubeBasis cubeBasis (exteriorMap 3 T) =
      LocalSystemMatrices.exteriorCube T := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact cubeMap_coefficient T i j

theorem PeriodTorusHigherHomologyExterior.squareCoordinates_map (T : LatticeMatrix)
    (x : latticeExterior 2) :
    squareCoordinates (exteriorMap 2 T x) =
      LocalSystemMatrices.exteriorSquare T *ᵥ squareCoordinates x := by
  have h := LinearMap.toMatrix_mulVec_repr squareBasis squareBasis (exteriorMap 2 T) x
  rw [squareMap_toMatrix] at h
  simpa only [squareCoordinates, Module.Basis.equivFun_apply] using h.symm

theorem PeriodTorusHigherHomologyExterior.cubeCoordinates_map (T : LatticeMatrix)
    (x : latticeExterior 3) :
    cubeCoordinates (exteriorMap 3 T x) =
      LocalSystemMatrices.exteriorCube T *ᵥ cubeCoordinates x := by
  have h := LinearMap.toMatrix_mulVec_repr cubeBasis cubeBasis (exteriorMap 3 T) x
  rw [cubeMap_toMatrix] at h
  simpa only [cubeCoordinates, Module.Basis.equivFun_apply] using h.symm



/-! ## The degree-one coordinates, for every rank -/

/-- The projected segment from `0` to `a + b` is, at the level of chain-level path classes, the
projected segment to `a` followed by the projected segment from `a` to `a + b`: the two paths
are homotopic in the simply connected `ℝⁿ`. -/
theorem PeriodTorusHigherHomology.pathClass_segment_map_add (n : ℕ) (a b : Fin n → ℝ) :
    SingularChains.pathClass
        ((Path.segment (0 : Fin n → ℝ) (a + b)).map (coordinateProjection_continuous n)) =
      SingularChains.pathClass ((Path.segment 0 a).map (coordinateProjection_continuous n)) +
        SingularChains.pathClass
          ((Path.segment a (a + b)).map (coordinateProjection_continuous n)) := by
  rw [← SingularChains.pathClass_trans, ← Path.map_trans]
  exact SingularChains.pathClass_homotopic
    ((SimplyConnectedSpace.paths_homotopic (Path.segment 0 (a + b))
      ((Path.segment 0 a).trans (Path.segment a (a + b)))).map
      ⟨coordinateProjection n, coordinateProjection_continuous n⟩)

/-- Translating a segment by a vector in the kernel of the projection does not change the
projected path class. -/
theorem PeriodTorusHigherHomology.pathClass_segment_map_translate (n : ℕ) (a b : Fin n → ℝ)
    (ha : coordinateProjection n a = 0) :
    SingularChains.pathClass ((Path.segment a (a + b)).map (coordinateProjection_continuous n)) =
      SingularChains.pathClass ((Path.segment 0 b).map (coordinateProjection_continuous n)) := by
  have h0 : coordinateProjection n a = coordinateProjection n (0 : Fin n → ℝ) := by
    rw [map_zero, ha]
  have h1 : coordinateProjection n (a + b) = coordinateProjection n b := by
    rw [map_add, ha, zero_add]
  rw [← SingularChains.pathClass_cast
    ((Path.segment 0 b).map (coordinateProjection_continuous n)) h0 h1]
  congr 1
  apply Path.ext
  funext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.segment_apply,
    AffineMap.lineMap_apply_module', add_sub_cancel_left, sub_zero, add_zero, map_add, ha]

/-- The class of the period loop of a sum is the sum of the classes. -/
theorem PeriodTorusHigherHomology.loopHomologyClass_coordinatePeriodLoop_add (n : ℕ)
    (v w : Fin n → ℤ) :
    SingularChains.loopHomologyClass (coordinatePeriodLoop n (v + w)) =
      SingularChains.loopHomologyClass (coordinatePeriodLoop n v) +
        SingularChains.loopHomologyClass (coordinatePeriodLoop n w) := by
  apply SingularChains.homologyToChainClass_injective (ProductTorus n)
  rw [map_add, SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.homologyToChainClass_loopHomologyClass]
  unfold coordinatePeriodLoop
  simp only [SingularChains.pathClass_cast]
  have key : ∀ x : Fin n → ℝ, x = (fun i => (v i : ℝ)) + (fun i => (w i : ℝ)) →
      SingularChains.pathClass ((Path.segment 0 x).map (coordinateProjection_continuous n)) =
        SingularChains.pathClass
            ((Path.segment 0 fun i => (v i : ℝ)).map (coordinateProjection_continuous n)) +
          SingularChains.pathClass
            ((Path.segment 0 fun i => (w i : ℝ)).map (coordinateProjection_continuous n)) := by
    rintro x rfl
    rw [pathClass_segment_map_add, pathClass_segment_map_translate n _ _
      ((coordinateProjection_eq_zero_iff n _).mpr ⟨v, rfl⟩)]
  exact key _ (funext fun i => by simp)

/-- `v ↦ [coordinatePeriodLoop n v]` as a linear map `ℤⁿ → H₁((S¹)ⁿ)`. -/
def PeriodTorusHigherHomology.coordinatePeriodLoopLinear (n : ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] SingularChains.SingularH1 (ProductTorus n) where
  toFun v := SingularChains.loopHomologyClass (coordinatePeriodLoop n v)
  map_add' := loopHomologyClass_coordinatePeriodLoop_add n
  map_smul' r v := by
    convert! (AddMonoidHom.mk' (fun v => SingularChains.loopHomologyClass (coordinatePeriodLoop n v))
      (loopHomologyClass_coordinatePeriodLoop_add n)).map_zsmul r v using 1
    exact int_smul_eq_zsmul ..

/-- `coordinateH1 n v` is the class of the period loop of `v`, for every `v` (not only the basis
vectors). -/
theorem PeriodTorusHigherHomology.coordinateH1_apply (n : ℕ) (v : Fin n → ℤ) :
    coordinateH1 n v = SingularChains.loopHomologyClass (coordinatePeriodLoop n v) := by
  have h : coordinateH1 n = coordinatePeriodLoopLinear n := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro i
    rw [coordinateH1_basis, Pi.basisFun_apply]
    rfl
  rw [h]
  rfl

/-- `H₁(torusMatrixMap A)` is `v ↦ A v` in the coordinates of the period loops. -/
theorem PeriodTorusHigherHomology.coordinateH1_matrix_natural {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    SingularChains.inducedHomology (torusMatrixMap A) (coordinateH1 n v) =
      coordinateH1 m (A *ᵥ v) := by
  rw [coordinateH1_apply, coordinateH1_apply, torusMatrixMap_coordinatePeriodHomology]

/-- The coordinate classes of the coordinate circles are period-loop classes, so `coordinateH1`
is onto. -/
theorem PeriodTorusHigherHomology.coordinateH1_surjective (n : ℕ) :
    Function.Surjective (coordinateH1 n) := by
  refine surjective_of_coordinateTorusClassAlong_mem_range (Homeomorph.refl (ProductTorus n)) 1
    (coordinateH1 n) fun i => ⟨coordinateTorusMatrix n 1 i *ᵥ Pi.single 0 1, ?_⟩
  rw [coordinateH1_apply, ← torusMatrixMap_coordinatePeriodHomology, ← productTorusTopClass_one,
    ← SingularMayerVietoris.singularHomologyMap_one, ← coordinateTorusMap_eq_torusMatrixMap]
  change _ = SingularMayerVietoris.singularHomologyMap
    ((((Homeomorph.refl (ProductTorus n)).symm : ProductTorus n ≃ₜ ProductTorus n) :
      C(ProductTorus n, ProductTorus n)).comp (coordinateTorusMap n 1 i)) 1 (productTorusTopClass 1)
  congr 2

theorem PeriodTorusHigherHomology.coordinateH1_bijective (n : ℕ) :
    Function.Bijective (coordinateH1 n) := by
  let := productTorus_homology_free n 1
  let := productTorus_homology_finite n 1
  apply OrzechProperty.bijective_of_surjective_of_finrank_le (coordinateH1 n)
    (coordinateH1_surjective n)
  rw [Module.finrank_fin_fun, productTorus_homology_finrank, Nat.choose_one_right]

/-- `ℤⁿ ≃ H₁((S¹)ⁿ)` by the period loops. -/
def PeriodTorusHigherHomology.coordinateH1Equiv (n : ℕ) :
    (Fin n → ℤ) ≃ₗ[ℤ] SingularChains.SingularH1 (ProductTorus n) :=
  LinearEquiv.ofBijective (coordinateH1 n) (coordinateH1_bijective n)

/-- The rank-four case under the old proof's name. -/
theorem PeriodTorusHigherHomology.coordinateH1_four_surjective :
    Function.Surjective (coordinateH1 4) :=
  coordinateH1_surjective 4

/-! ## Verbatim: the exterior equivalences -/

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
def PeriodTorusHigherHomology.coordinateTorusWedgeTwo :
    (⋀[ℤ]^2 PeriodLattice) →ₗ[ℤ] SingularMayerVietoris.SingularHomology (ProductTorus 4) 2 := by
  letI := productTorus_homology_torsionFree 4 2
  exact PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo (ProductTorus 4) (coordinateH1 4)

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
def PeriodTorusHigherHomology.coordinateTorusWedgeThree :
    (⋀[ℤ]^3 PeriodLattice) →ₗ[ℤ] SingularMayerVietoris.SingularHomology (ProductTorus 4) 3 := by
  letI := productTorus_homology_torsionFree 4 2
  exact PeriodTorusHigherHomologyPontryagin.latticeWedgeThree (ProductTorus 4) (coordinateH1 4)

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
@[simp]
theorem PeriodTorusHigherHomology.coordinateTorusWedgeTwo_apply_ιMulti (v : Fin 2 → PeriodLattice) :
    coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2 v) =
      PeriodTorusHigherHomologyPontryagin.product11 (ProductTorus 4) (coordinateH1 4 (v 0))
        (coordinateH1 4 (v 1)) := by
  let := productTorus_homology_torsionFree 4 2
  exact
    PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo_apply_ιMulti (ProductTorus 4)
      (coordinateH1 4) v

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
@[simp]
theorem PeriodTorusHigherHomology.coordinateTorusWedgeThree_apply_ιMulti (v : Fin 3 → PeriodLattice) :
    coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3 v) =
      PeriodTorusHigherHomologyPontryagin.tripleProduct (ProductTorus 4) (coordinateH1 4 (v 0))
        (coordinateH1 4 (v 1)) (coordinateH1 4 (v 2)) := by
  let := productTorus_homology_torsionFree 4 2
  exact
    PeriodTorusHigherHomologyPontryagin.latticeWedgeThree_apply_ιMulti (ProductTorus 4)
      (coordinateH1 4) v


attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
theorem PeriodTorusHigherHomology.coordinateTorusWedgeTwo_apply_ιMulti_periodLoops
    (v : Fin 2 → PeriodLattice) :
    coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2 v) =
      PeriodTorusHigherHomologyPontryagin.product11 (ProductTorus 4)
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 0)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 1))) := by
  rw [coordinateTorusWedgeTwo_apply_ιMulti, coordinateH1_apply, coordinateH1_apply]

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
theorem PeriodTorusHigherHomology.coordinateTorusWedgeThree_apply_ιMulti_periodLoops
    (v : Fin 3 → PeriodLattice) :
    coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3 v) =
      PeriodTorusHigherHomologyPontryagin.tripleProduct (ProductTorus 4)
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 0)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 1)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 2))) := by
  rw [coordinateTorusWedgeThree_apply_ιMulti, coordinateH1_apply, coordinateH1_apply,
    coordinateH1_apply]

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
/-- `H₂(torusMatrixMap A)` corresponds to `⋀² A` under the Pontryagin map. -/
theorem PeriodTorusHigherHomology.coordinateTorusWedgeTwo_matrix (A : LatticeMatrix) :
    (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 2).comp
        coordinateTorusWedgeTwo =
      coordinateTorusWedgeTwo.comp (exteriorPower.map 2 A.mulVecLin) := by
  let := productTorus_homology_torsionFree 4 2
  exact
    PeriodTorusHigherHomologyPontryagin.latticeWedgeTwo_natural (torusMatrixMap A)
      (fun x y => (torusMatrixLinearMap A).map_add x y) (coordinateH1 4) (coordinateH1 4)
      A.mulVecLin (coordinateH1_matrix_natural A)

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
/-- `H₃(torusMatrixMap A)` corresponds to `⋀³ A` under the Pontryagin map. -/
theorem PeriodTorusHigherHomology.coordinateTorusWedgeThree_matrix (A : LatticeMatrix) :
    (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 3).comp
        coordinateTorusWedgeThree =
      coordinateTorusWedgeThree.comp (exteriorPower.map 3 A.mulVecLin) := by
  let := productTorus_homology_torsionFree 4 2
  exact
    PeriodTorusHigherHomologyPontryagin.latticeWedgeThree_natural (torusMatrixMap A)
      (fun x y => (torusMatrixLinearMap A).map_add x y) (coordinateH1 4) (coordinateH1 4)
      A.mulVecLin (coordinateH1_matrix_natural A)

theorem PeriodTorusHigherHomology.coordinateTorusWedgeTwo_surjective :
    Function.Surjective coordinateTorusWedgeTwo := by
  let := productTorus_homology_torsionFree 4 2
  exact
    latticeWedgeTwo_surjective_of_torusHomeomorph (Homeomorph.refl (ProductTorus 4))
      (fun _ _ => rfl) (coordinateH1 4) coordinateH1_four_surjective

theorem PeriodTorusHigherHomology.coordinateTorusWedgeThree_surjective :
    Function.Surjective coordinateTorusWedgeThree := by
  let := productTorus_homology_torsionFree 4 2
  exact
    latticeWedgeThree_surjective_of_torusHomeomorph (Homeomorph.refl (ProductTorus 4))
      (fun _ _ => rfl) (coordinateH1 4) coordinateH1_four_surjective

theorem PeriodTorusHigherHomology.coordinateTorusWedgeTwo_bijective :
    Function.Bijective coordinateTorusWedgeTwo := by
  let := productTorus_homology_free 4 2
  let := productTorus_homology_finite 4 2
  apply
    OrzechProperty.bijective_of_surjective_of_finrank_le coordinateTorusWedgeTwo
      coordinateTorusWedgeTwo_surjective
  rw [PeriodTorusHigherHomologyExterior.latticeExterior_finrank, productTorus_homology_finrank]

theorem PeriodTorusHigherHomology.coordinateTorusWedgeThree_bijective :
    Function.Bijective coordinateTorusWedgeThree := by
  let := productTorus_homology_free 4 3
  let := productTorus_homology_finite 4 3
  apply
    OrzechProperty.bijective_of_surjective_of_finrank_le coordinateTorusWedgeThree
      coordinateTorusWedgeThree_surjective
  rw [PeriodTorusHigherHomologyExterior.latticeExterior_finrank, productTorus_homology_finrank]

def PeriodTorusHigherHomology.coordinateTorusWedgeTwoEquiv :
    PeriodTorusHigherHomologyExterior.latticeExterior 2 ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology (ProductTorus 4) 2 :=
  LinearEquiv.ofBijective coordinateTorusWedgeTwo coordinateTorusWedgeTwo_bijective

def PeriodTorusHigherHomology.coordinateTorusWedgeThreeEquiv :
    PeriodTorusHigherHomologyExterior.latticeExterior 3 ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology (ProductTorus 4) 3 :=
  LinearEquiv.ofBijective coordinateTorusWedgeThree coordinateTorusWedgeThree_bijective

def PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv :
    SingularMayerVietoris.SingularHomology (ProductTorus 4) 2 ≃ₗ[ℤ]
      PeriodTorusHigherHomologyExterior.latticeExterior 2 :=
  coordinateTorusWedgeTwoEquiv.symm

def PeriodTorusHigherHomology.coordinateTorusH3ExteriorEquiv :
    SingularMayerVietoris.SingularHomology (ProductTorus 4) 3 ≃ₗ[ℤ]
      PeriodTorusHigherHomologyExterior.latticeExterior 3 :=
  coordinateTorusWedgeThreeEquiv.symm

@[simp]
theorem PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv_wedge
    (v : PeriodTorusHigherHomologyExterior.latticeExterior 2) :
    coordinateTorusH2ExteriorEquiv (coordinateTorusWedgeTwo v) = v :=
  coordinateTorusWedgeTwoEquiv.symm_apply_apply v

@[simp]
theorem PeriodTorusHigherHomology.coordinateTorusH3ExteriorEquiv_wedge
    (v : PeriodTorusHigherHomologyExterior.latticeExterior 3) :
    coordinateTorusH3ExteriorEquiv (coordinateTorusWedgeThree v) = v :=
  coordinateTorusWedgeThreeEquiv.symm_apply_apply v


theorem PeriodTorusHigherHomology.coordinateTorusH3ExteriorEquiv_symm_ιMulti
    (v : Fin 3 → PeriodLattice) :
    coordinateTorusH3ExteriorEquiv.symm (exteriorPower.ιMulti ℤ 3 v) =
      PeriodTorusHigherHomologyPontryagin.tripleProduct (ProductTorus 4)
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 0)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 1)))
        (SingularChains.loopHomologyClass (coordinatePeriodLoop 4 (v 2))) :=
  coordinateTorusWedgeThree_apply_ιMulti_periodLoops v

/-- **Functoriality of `H₂((S¹)⁴) ≅ ⋀²ℤ⁴`**: a linear torus map acts by the exterior square of
its matrix. -/
theorem PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv_matrix (A : LatticeMatrix)
    (a : SingularMayerVietoris.SingularHomology (ProductTorus 4) 2) :
    coordinateTorusH2ExteriorEquiv
        (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 2 a) =
      exteriorPower.map 2 A.mulVecLin (coordinateTorusH2ExteriorEquiv a) := by
  obtain ⟨v, rfl⟩ := coordinateTorusWedgeTwo_surjective a
  have h := LinearMap.congr_fun (coordinateTorusWedgeTwo_matrix A) v
  change
    SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 2 (coordinateTorusWedgeTwo v) =
      coordinateTorusWedgeTwo (exteriorPower.map 2 A.mulVecLin v) at h
  rw [h, coordinateTorusH2ExteriorEquiv_wedge, coordinateTorusH2ExteriorEquiv_wedge]

/-- **Functoriality of `H₃((S¹)⁴) ≅ ⋀³ℤ⁴`**: a linear torus map acts by the exterior cube of
its matrix. -/
theorem PeriodTorusHigherHomology.coordinateTorusH3ExteriorEquiv_matrix (A : LatticeMatrix)
    (a : SingularMayerVietoris.SingularHomology (ProductTorus 4) 3) :
    coordinateTorusH3ExteriorEquiv
        (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 3 a) =
      exteriorPower.map 3 A.mulVecLin (coordinateTorusH3ExteriorEquiv a) := by
  obtain ⟨v, rfl⟩ := coordinateTorusWedgeThree_surjective a
  have h := LinearMap.congr_fun (coordinateTorusWedgeThree_matrix A) v
  change
    SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 3 (coordinateTorusWedgeThree v) =
      coordinateTorusWedgeThree (exteriorPower.map 3 A.mulVecLin v) at h
  rw [h, coordinateTorusH3ExteriorEquiv_wedge, coordinateTorusH3ExteriorEquiv_wedge]

def PeriodTorusHigherHomology.coordinateTorusH2Coordinates :
    SingularMayerVietoris.SingularHomology (ProductTorus 4) 2 ≃ₗ[ℤ] (Fin 6 → ℤ) :=
  coordinateTorusH2ExteriorEquiv.trans PeriodTorusHigherHomologyExterior.squareCoordinates

def PeriodTorusHigherHomology.coordinateTorusH3Coordinates :
    SingularMayerVietoris.SingularHomology (ProductTorus 4) 3 ≃ₗ[ℤ] (Fin 4 → ℤ) :=
  coordinateTorusH3ExteriorEquiv.trans PeriodTorusHigherHomologyExterior.cubeCoordinates

theorem PeriodTorusHigherHomology.coordinateTorusH2Coordinates_matrix (A : LatticeMatrix)
    (a : SingularMayerVietoris.SingularHomology (ProductTorus 4) 2) :
    coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 2 a) =
      LocalSystemMatrices.exteriorSquare A *ᵥ coordinateTorusH2Coordinates a := by
  change
    PeriodTorusHigherHomologyExterior.squareCoordinates
        (coordinateTorusH2ExteriorEquiv
          (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 2 a)) =
      _
  rw [coordinateTorusH2ExteriorEquiv_matrix]
  exact
    PeriodTorusHigherHomologyExterior.squareCoordinates_map A (coordinateTorusH2ExteriorEquiv a)

theorem PeriodTorusHigherHomology.coordinateTorusH3Coordinates_matrix (A : LatticeMatrix)
    (a : SingularMayerVietoris.SingularHomology (ProductTorus 4) 3) :
    coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 3 a) =
      LocalSystemMatrices.exteriorCube A *ᵥ coordinateTorusH3Coordinates a := by
  change
    PeriodTorusHigherHomologyExterior.cubeCoordinates
        (coordinateTorusH3ExteriorEquiv
          (SingularMayerVietoris.singularHomologyMap (torusMatrixMap A) 3 a)) =
      _
  rw [coordinateTorusH3ExteriorEquiv_matrix]
  exact PeriodTorusHigherHomologyExterior.cubeCoordinates_map A (coordinateTorusH3ExteriorEquiv a)

