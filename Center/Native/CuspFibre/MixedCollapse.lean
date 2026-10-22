/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.MixedCycles
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Center.Native.CuspFibre.CollapseCoordinates
import Center.Native.CuspFibre.CollapseEdges
import Center.Native.CuspFibre.CollapsePeriods
import Center.Native.CuspFibre.CollapseSeparation
import Lib.AlgebraicTopology.SingularHomology.GraphCylinder
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder
import Lib.AlgebraicTopology.SingularHomology.Relative.Disconnected

/-!
# The mixed collapse

The collapse `c : F = T_B × T_f → W` sends the mixed cycle `β × v` to

  `c_*(β × v) = ∑_k θ_k(B₀ β) θ_k(v) [D_k]`   (`mixedCycle_collapse`).

The base class `β` is represented by the graph cycle of the theta graph, the cross product is
natural in the base, and over the theta graph the collapse is a graph cylinder whose edges are
collapsed cylinders onto the double spheres `D_k` with angular characters `θ_k`; the graph
cylinder formula then computes the class.  The source coordinates are the geometric ones: in the
coordinates of `H₂(F) ≅ ⋀²ℤ⁴`, `β × v ↦ (0, β₀v₀, β₀v₁, β₁v₀, β₁v₁, 0)`, and the base and angular
subtori have coordinates `(1, 0, 0, 0, 0, 0)` and `(0, 0, 0, 0, 0, 1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology
open SingularHomology.ProjectiveLineCylinder

theorem projectiveLineClass_eq_positiveClass : projectiveLineClass = positiveClass := rfl

theorem doubleClass_eq_sphere [ModelHypotheses] (k : Fin 3) :
  doubleClass k = Hmap (inclusion doubleLocus) 2 (Hmap (doubleSphere k) 2 positiveClass) := by
  apply (fibreHomologyCoordinates 2).injective
  rw [doubleClass, LinearEquiv.apply_symm_apply, ← projectiveLineClass_eq_positiveClass,
    fibreHomologyCoordinates_double]
  rfl

/-- The collapsed cylinder `D_k ∘ Φ_{θ_k(v)}` of the `k`-th edge. -/
def collapseStrip [ModelHypotheses] (k : Fin 3) (v : L) : C(unitInterval × AddCircle (1 : ℝ),D) :=
  (doubleSphere k).comp (polarMap (thetaCharacter k v))

theorem doubleSphere_poles [ModelHypotheses] (k : Fin 3) :
    Set.MapsTo (doubleSphere k) poles ({tripleP,tripleQ} : Set D) := by
  rintro p (hp | hp)
  · rw [hp]; exact Or.inl (doubleSphere_endpoints k).1
  · rw [Set.mem_singleton_iff] at hp
    rw [hp]; exact Or.inr (doubleSphere_endpoints k).2

theorem collapseStrip_boundary [ModelHypotheses] (k : Fin 3) (v : L) :
  Set.MapsTo (collapseStrip k v) cylinderBoundary ({tripleP,tripleQ} : Set D) :=
  (doubleSphere_poles k).comp (polarMap_boundary _)

theorem collapseStrip_relative [ModelHypotheses] (k : Fin 3) (v : L) :
  relativeHomologyMap (collapseStrip k v) (collapseStrip_boundary k v) 2 cylinderClass =
    thetaCharacter k v • relativeProjectionHomologyMap ({tripleP,tripleQ} : Set D) 2
      (Hmap (doubleSphere k) 2 positiveClass) := by
  have e := relativeHomologyMap_comp_apply (polarMap (thetaCharacter k v)) (doubleSphere k)
    (polarMap_boundary _) (doubleSphere_poles k) (collapseStrip_boundary k v) 2 cylinderClass
  refine e.symm.trans ?_
  rw [polarMap_degree, map_zsmul]
  congr 1
  exact LinearMap.congr_fun
    (relativeHomologyMap_relativeProjectionHomologyMap (doubleSphere k) (doubleSphere_poles k) 2)
    positiveClass

/-! ### The exterior coordinates of the source -/

/-- The exterior coordinates of the Pontryagin product of two coordinate period classes. -/
theorem coordinates_product11_basis (k : Fin 6) :
    _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
      (_root_.PeriodTorusHigherHomologyPontryagin.product11 F
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single (LocalSystemMatrices.pairIndices k 0) 1))
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single (LocalSystemMatrices.pairIndices k 1) 1))) =
      Pi.single k 1 := by
  have h := _root_.PeriodTorusHigherHomology.coordinateTorusWedgeTwo_apply_ιMulti
    (PeriodTorusHigherHomologyExterior.latticeBasis ∘ LocalSystemMatrices.pairIndices k)
  rw [← PeriodTorusHigherHomologyExterior.squareBasis_apply] at h
  simp only [Function.comp_apply, PeriodTorusHigherHomologyExterior.latticeBasis,
    Pi.basisFun_apply] at h
  rw [← h]
  change PeriodTorusHigherHomologyExterior.squareCoordinates
    (_root_.PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv
      (_root_.PeriodTorusHigherHomology.coordinateTorusWedgeTwo _)) = _
  rw [_root_.PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv_wedge]
  funext j
  rw [PeriodTorusHigherHomologyExterior.squareCoordinates_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  by_cases h : j = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- The base factor `T_B → F`, `z ↦ (z, 0)`, as a lattice matrix map. -/
def baseMatrix : Matrix (Fin 4) (Fin 2) ℤ := !![1,0;0,1;0,0;0,0]

/-- The angular factor `T_f → F`, `y ↦ (0, y)`, as a lattice matrix map. -/
def angularMatrix : Matrix (Fin 4) (Fin 2) ℤ := !![0,0;0,0;1,0;0,1]

theorem baseIncl_eq_torusMatrixMap :
    baseIncl = _root_.PeriodTorusHigherHomology.torusMatrixMap baseMatrix := by
  ext z i
  fin_cases i <;> simp [baseIncl, baseMatrix, Fin.sum_univ_two]

theorem angularIncl_eq_torusMatrixMap :
    angularIncl = _root_.PeriodTorusHigherHomology.torusMatrixMap angularMatrix := by
  ext z i
  fin_cases i <;> simp [angularIncl, angularMatrix, Fin.sum_univ_two]

theorem productF_eq_addition :
    (productF : C(TB × Tf, F)) =
      (_root_.PeriodTorusHigherHomologyPontryagin.additionMap F).comp (baseIncl.prodMap angularIncl) := by
  ext ⟨z, y⟩ i
  fin_cases i <;> simp [productF_apply, baseIncl, angularIncl,
    _root_.PeriodTorusHigherHomologyPontryagin.additionMap]

theorem torusMatrixMap_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (x y : _root_.PeriodTorusHigherHomology.ProductTorus n) :
    _root_.PeriodTorusHigherHomology.torusMatrixMap A (x + y) =
      _root_.PeriodTorusHigherHomology.torusMatrixMap A x +
        _root_.PeriodTorusHigherHomology.torusMatrixMap A y := by
  ext i
  simp [Finset.sum_add_distrib, smul_add]

theorem singularHomologyMap_torusMatrixMap_coordinateH1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : Fin n → ℤ) :
    singularHomologyMap (_root_.PeriodTorusHigherHomology.torusMatrixMap A) 1
        (_root_.PeriodTorusHigherHomology.coordinateH1 n v) =
      _root_.PeriodTorusHigherHomology.coordinateH1 m (A *ᵥ v) :=
  _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural A v

/-- The cross product `β × v` is the Pontryagin product of the base and angular period classes. -/
theorem productF_crossProduct (β v : L) :
    Hmap (productF : C(TB × Tf,F)) 2
      (_root_.SingularHomology.crossProductHomology TB Tf 1
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)) =
      _root_.PeriodTorusHigherHomologyPontryagin.product11 F
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (baseMatrix *ᵥ β))
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (angularMatrix *ᵥ v)) := by
  rw [productF_eq_addition]
  change singularHomologyMap _ 2 _ = singularHomologyMap _ 2 _
  rw [← singularHomologyMap_comp_apply']
  congr 1
  have hn := _root_.SingularHomology.crossProductHomology_natural baseIncl angularIncl 1
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)
  refine hn.trans ?_
  change _root_.SingularHomology.crossProductHomology F F 1
    (singularHomologyMap baseIncl 1 (_root_.PeriodTorusHigherHomology.coordinateH1 2 β))
    (singularHomologyMap angularIncl 1 (_root_.PeriodTorusHigherHomology.coordinateH1 2 v)) = _
  rw [baseIncl_eq_torusMatrixMap, angularIncl_eq_torusMatrixMap,
    singularHomologyMap_torusMatrixMap_coordinateH1, singularHomologyMap_torusMatrixMap_coordinateH1]

/-- The Pontryagin product of two period classes, in exterior coordinates: the minors of the pair
for the pair of coordinate indices `(0, 2)`. -/
theorem coordinates_product11 (a b : Fin 4 → ℤ) :
    _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
      (_root_.PeriodTorusHigherHomologyPontryagin.product11 F
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 a)
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 b)) =
      LocalSystemMatrices.exteriorSquare (Matrix.of fun i j => (![a i, 0, b i, 0] : Fin 4 → ℤ) j) *ᵥ
        Pi.single 1 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (![a i, 0, b i, 0] : Fin 4 → ℤ) j
  have ha : M *ᵥ Pi.single 0 1 = a := by
    funext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hb : M *ᵥ Pi.single 2 1 = b := by
    funext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hbasis := coordinates_product11_basis 1
  change _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (_root_.PeriodTorusHigherHomologyPontryagin.product11 F
      (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 0 1))
      (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 2 1))) = _ at hbasis
  conv_lhs => rw [← ha, ← hb]
  rw [← singularHomologyMap_torusMatrixMap_coordinateH1,
    ← singularHomologyMap_torusMatrixMap_coordinateH1,
    ← _root_.PeriodTorusHigherHomologyPontryagin.product_natural _ (torusMatrixMap_add M),
    _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates_matrix]
  rw [hbasis]

theorem productF_crossProduct_mixedCycle (β v : L) :
  Hmap (productF : C(TB × Tf,F)) 2
    (_root_.SingularHomology.crossProductHomology TB Tf 1
      (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
      (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)) = mixedCycle β v := by
  apply _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates.injective
  rw [productF_crossProduct, mixedCycle, LinearEquiv.apply_symm_apply, coordinates_product11]
  rw [Matrix.mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, LocalSystemMatrices.exteriorSquare, Matrix.det_fin_two,
    Matrix.submatrix_apply, Matrix.of_apply]
  fin_cases i <;>
    simp [LocalSystemMatrices.pairIndices, Matrix.mulVec, dotProduct, baseMatrix, angularMatrix,
      Fin.sum_univ_two]

/-! ### The collapse over the theta graph -/

/-- The collapse restricted to the theta graph times the angular torus. -/
def collapseGraphCollapse [ModelHypotheses] : C(collapseGraph × Tf,W) :=
  collapse.comp ((productF : C(TB × Tf,F)).comp
    ((inclusion collapseGraph).prodMap (ContinuousMap.id Tf)))

theorem collapseGraphCollapse_edge [ModelHypotheses] (k : Fin 3)
    (t : unitInterval) (y : Tf) :
  collapseGraphCollapse (collapseGraphEdge k t,y) =
    ((inclusion doubleLocus).comp (doubleSphere k))
      (polarMap 1 (t,torusCharacter 2 (collapseCharacterRow k) y)) :=
  collapse_edge_character k t y

theorem collapseGraphCollapse_vertex [ModelHypotheses] (j : Fin 2) :
  ∃ p : (↥({(tripleP : D).1,(tripleQ : D).1} : Set W)),
    ∀ y : Tf, collapseGraphCollapse (collapseGraphVertex j,y) = p.val := by
  fin_cases j
  · refine ⟨⟨(tripleP : D).1, Or.inl rfl⟩, fun y => ?_⟩
    change collapseGraphCollapse (collapseGraphEdge 0 0, y) = _
    rw [collapseGraphCollapse_edge, polarMap_zero_left]
    exact congrArg Subtype.val (doubleSphere_endpoints 0).1
  · refine ⟨⟨(tripleQ : D).1, Or.inr rfl⟩, fun y => ?_⟩
    change collapseGraphCollapse (collapseGraphEdge 0 1, y) = _
    rw [collapseGraphCollapse_edge, polarMap_one_left]
    exact congrArg Subtype.val (doubleSphere_endpoints 0).2

theorem mixedCycle_collapse [ModelHypotheses] (β v : L) :
  Hmap collapse 2 (mixedCycle β v) =
    ∑ k, (thetaCharacter k (B0 *ᵥ β) * thetaCharacter k v) • doubleClass k := by
  have hmix : Hmap collapseGraphCollapse 2
      (_root_.SingularHomology.crossProductHomology collapseGraph Tf 1
        (ModuleHomology.cycleClass (singularComplex collapseGraph) 1
          (ModuleHomology.mkCycle (singularComplex collapseGraph) 1
            (collapseGraphChain β) (collapseGraphChain_cycle β)))
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)) =
      ∑ k : Fin 3, (thetaCharacter k (B0 *ᵥ β) * ∑ i, collapseCharacterRow k i * v i) •
        Hmap ((inclusion doubleLocus).comp (doubleSphere k)) 2 positiveClass := by
    let := fibreEndpoints_discrete
    exact SingularHomology.GraphCylinder.mixed_cycle 2
      ({(tripleP : D).1,(tripleQ : D).1} : Set W)
      2 collapseGraphVertex (fun _ => 0) (fun _ => 1) collapseGraphEdge
      collapseGraph_isFiniteGraph (fun k => thetaCharacter k (B0 *ᵥ β))
      (collapseGraphChain_cycle β) collapseGraphCollapse collapseGraphCollapse_vertex
      (fun k => (inclusion doubleLocus).comp (doubleSphere k))
      doubleSphere_inclusion_embedding doubleSphere_inclusion_poles_ne collapseCharacterRow
      (by
        intro k
        have h := congrArg Subtype.val (doubleSphere_endpoints k).1
        change ((doubleSphere k zeroPole : D) : W) ∈ ({(tripleP : D).1,(tripleQ : D).1} : Set W)
        rw [show ((doubleSphere k zeroPole : D) : W) = (tripleP : D).1 from h]
        exact Set.mem_insert _ _)
      (by
        intro k
        have h := congrArg Subtype.val (doubleSphere_endpoints k).2
        change ((doubleSphere k infinityPole : D) : W) ∈ ({(tripleP : D).1,(tripleQ : D).1} : Set W)
        rw [show ((doubleSphere k infinityPole : D) : W) = (tripleQ : D).1 from h]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      collapseGraphCollapse_edge v
  have hbase := SingularHomology.GraphCylinder.replace_base_cycle (inclusion collapseGraph)
    (collapse.comp (productF : C(TB × Tf, F)))
    (ModuleHomology.cycleClass (singularComplex collapseGraph) 1
      (ModuleHomology.mkCycle (singularComplex collapseGraph) 1
        (collapseGraphChain β) (collapseGraphChain_cycle β)))
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v) (collapseGraphChain_class β)
  rw [← productF_crossProduct_mixedCycle, singularHomologyMap_comp_apply', hbase]
  refine hmix.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [collapseCharacter_row, doubleClass_eq_sphere, ← singularHomologyMap_comp_apply']

theorem baseIncl_topClass_coordinates :
  _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (Hmap baseIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) = ![1,0,0,0,0,0] := by
  rw [_root_.PeriodTorusHigherHomology.productTorusTopClass_two,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single]
  change _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (singularHomologyMap baseIncl 2 (_root_.PeriodTorusHigherHomologyPontryagin.product11 _
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 0 1))
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 1 1)))) = _
  rw [_root_.PeriodTorusHigherHomologyPontryagin.product_natural baseIncl
    (by rw [baseIncl_eq_torusMatrixMap]; exact torusMatrixMap_add _), baseIncl_eq_torusMatrixMap,
    singularHomologyMap_torusMatrixMap_coordinateH1, singularHomologyMap_torusMatrixMap_coordinateH1]
  have h := coordinates_product11_basis 0
  have e0 : baseMatrix *ᵥ Pi.single 0 1 = (Pi.single 0 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [baseMatrix]
  have e1 : baseMatrix *ᵥ Pi.single 1 1 = (Pi.single 1 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [baseMatrix]
  rw [e0, e1]
  exact h.trans (by funext i; fin_cases i <;> rfl)

theorem angularIncl_topClass_coordinates :
  _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (Hmap angularIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) = ![0,0,0,0,0,1] := by
  rw [_root_.PeriodTorusHigherHomology.productTorusTopClass_two,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single]
  change _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (singularHomologyMap angularIncl 2 (_root_.PeriodTorusHigherHomologyPontryagin.product11 _
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 0 1))
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 1 1)))) = _
  rw [_root_.PeriodTorusHigherHomologyPontryagin.product_natural angularIncl
    (by rw [angularIncl_eq_torusMatrixMap]; exact torusMatrixMap_add _), angularIncl_eq_torusMatrixMap,
    singularHomologyMap_torusMatrixMap_coordinateH1, singularHomologyMap_torusMatrixMap_coordinateH1]
  have h := coordinates_product11_basis 5
  have e0 : angularMatrix *ᵥ Pi.single 0 1 = (Pi.single 2 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [angularMatrix]
  have e1 : angularMatrix *ᵥ Pi.single 1 1 = (Pi.single 3 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [angularMatrix]
  rw [e0, e1]
  exact h.trans (by funext i; fin_cases i <;> rfl)

end Geometry.Toric.A2
