/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ForwardStalks
import Center.Native.ForwardSections
import Center.Native.ForwardTorusMarking
import Center.Native.LatticeTableHigher
import Center.Native.RegularLocalSystem
import Center.Native.HomologyApplication
import Lib.Topology.Sheaves.Cohomology.CutTop
import Lib.Topology.Sheaves.FiniteSupport.Cohomology
import Lib.Topology.Sheaves.OpenRestriction.StalkCriterion

/-!
# The common target maps of the forward page

For the degrees `b = 0, 1, 2, 4` the top cohomology `H²(B, F_b)` of the higher direct images is
compared with the coinvariants of the fibre cohomology.  The restriction unit
`ρ_b : F_b ⟶ j_* j^* F_b` to the regular locus is a stalkwise isomorphism away from the three
singular points, hence bijective on `H²`.  Over the regular locus `F_b` is the local system of
the principal cover `ℍ° → B°` with coefficients `Hᵇ(T⁴; ℤ)`; in degree zero it is the constant
sheaf `ℤ`, on which `Γ` acts trivially.  For a fixed three-puncture cut of the base and paths to
its face centres, the top comparison of the cut identifies `H²(B°, F_b)` with the coinvariants
`Hᵇ(T⁴; ℤ)_Γ`, and the lattice tables identify these with `ℤ`, `V_G`, `(∧² V)_G` and the volume
line.  Composing gives the integral target coordinate of `H²(B, F_b)`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Center.Native.ForwardPage

open Center.Native PeriodTorusHigherHomology SingularMayerVietoris

/-! ## The four targets -/

/-- The top cohomology `H²(B, j_* j^* F_b)` of the nearby sections of `F_b`. -/
def nearbyTargetCohomology (ℓ : ℤ) (b : ℕ) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
  (CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.OpenRestriction.nearbyExtension (X := CompactBaseCat) regularOpen).obj (directImage ℓ b)) 2)
  (CategoryTheory.Sheaf.instAddCommGroupH (X := CompactBaseCat)
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension (X := CompactBaseCat) regularOpen).obj (directImage ℓ b)) 2)

/-- The four target degrees `0, 1, 2, 4`. -/
def targetDegree (i : Fin 4) : ℕ :=
  (![0, 1, 2, 4] : Fin 4 → ℕ) i

/-- The four coinvariant lattices: `ℤ`, `V_G`, `(∧² V)_G` and the volume line. -/
def targetCoinvariant (i : Fin 4) : AddCommGrpCat.{0} :=
  (![AddCommGrpCat.of ℤ,
  AddCommGrpCat.of ((Fin 4 → ℤ) ⧸ Center.Native.ForwardLattice.oneCoinvariantRelations),
  AddCommGrpCat.of ((Fin 6 → ℤ) ⧸ Center.Native.ForwardLattice.twoCoinvariantRelations),
  AddCommGrpCat.of (ℤ ⧸ Center.Native.ForwardLattice.volumeRelations)] : Fin 4 → AddCommGrpCat.{0}) i

/-- The integral coordinates of the four coinvariant lattices. -/
def targetLatticeCoordinate (i : Fin 4) : targetCoinvariant i ≃+ ℤ :=
  Fin.cases (AddEquiv.refl ℤ)
  (Fin.cases Center.Native.ForwardLattice.oneCoinvariantEquiv
    (Fin.cases Center.Native.ForwardLattice.twoCoinvariantEquiv
      (Fin.cases Center.Native.ForwardLattice.volumeCoinvariantEquiv (fun j => Fin.elim0 j)))) i

/-- The target comparison `H²(B, F_b) → H²(B, j_* j^* F_b) → T`, for an identification `T` of the
nearby top cohomology with the coinvariant lattice. -/
def targetComparison (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) :
    CategoryTheory.Sheaf.H.{0} (directImage ℓ (targetDegree i)) 2 →+ targetCoinvariant i :=
  T.toAddMonoidHom.comp (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)

/-- The target comparison is bijective when the restriction unit is bijective on `H²`. -/
theorem targetComparison_bijective (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) :
    Function.Bijective (targetComparison ℓ i T) :=
  T.bijective.comp hρ

/-- The integral target coordinate of `H²(B, F_b)`. -/
def targetCoordinate (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) :
    CategoryTheory.Sheaf.H.{0} (directImage ℓ (targetDegree i)) 2 ≃ₗ[ℤ] ℤ :=
  ((AddEquiv.ofBijective (targetComparison ℓ i T) (targetComparison_bijective ℓ i T hρ)).trans
  (targetLatticeCoordinate i)).toIntLinearEquiv

/-! ## The singular points and the restriction unit -/

/-- The cusp and the two cone points of the base. -/
def singularPointFinset : Finset CompactBase := by
  classical
  exact {cuspPoint, finiteBasePoint 0, finiteBasePoint 1}

/-- The regular open is the complement of the three singular points. -/
theorem regularOpen_complement_finset (y : CompactBase) : y ∈ regularOpen ↔ y ∉ singularPointFinset := by
  classical
  have hfin : ∀ j : Fin 2, finiteBasePoint j = FinitePoint.Charts.basePoint j := by
    intro j
    fin_cases j <;> rfl
  have h := Center.Native.Homology.nativePuncturedBaseData.property.2 y
  have hmem : y ∈ singularPointFinset ↔ ∃ i : Fin 3,
      y = (![cuspPoint, FinitePoint.Charts.basePoint 0,
        FinitePoint.Charts.basePoint 1] : Fin 3 → CompactBase) i := by
    unfold singularPointFinset
    rw [hfin 0, hfin 1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero]
    simp
  rw [hmem, ← h, not_not]

/-- The restriction unit `F_b ⟶ j_* j^* F_b` is bijective on `H²`: it is a stalkwise isomorphism
away from the three singular points. -/
theorem restrictionUnitH2_bijective (ℓ : ℤ) (b : ℕ) :
    Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ b) 2) :=
  TopCat.Sheaf.FiniteSupport.cohomologyTwo_map_bijective
    (restrictionUnit ℓ b) singularPointFinset
    (fun y hy => TopCat.Sheaf.OpenRestriction.nearbyStalkUnit_isIso_of_mem regularOpen (directImage ℓ b)
      y ((regularOpen_complement_finset y).mpr hy))

/-! ## The degree-zero coordinate of the fibre torus -/

/-- The evaluation of the zero-dimensional coordinate subtorus is bijective. -/
private theorem subtorusEvaluation_zero_bijective :
    Function.Bijective (PeriodTorusHigherHomology.subtorusEvaluation 4 0) := by
  have h : ⇑(PeriodTorusHigherHomology.subtorusEvaluation 4 0) =
      ⇑(PeriodTorusHigherHomology.determinantCoordinate 4 0) ∘
        ⇑(PeriodTorusHigherHomology.exteriorCohomology 4 0).symm := by
    funext y
    conv_lhs => rw [← (PeriodTorusHigherHomology.exteriorCohomology 4 0).apply_symm_apply y]
    exact PeriodTorusHigherHomology.subtorusEvaluation_exteriorCohomology 4 0 _
  rw [h]
  exact (PeriodTorusHigherHomology.determinantCoordinate 4 0).bijective.comp
    (PeriodTorusHigherHomology.exteriorCohomology 4 0).symm.bijective

/-- The unique zero-dimensional coordinate subtorus. -/
private def zeroSubtorusIndex : Fin ((4 : ℕ).choose 0) := ⟨0, by decide⟩

/-- A vector indexed by the unique zero-dimensional coordinate subtorus is its value. -/
private def zeroSubtorusVector : (Fin ((4 : ℕ).choose 0) → ℤ) ≃+ ℤ where
  toFun v := v zeroSubtorusIndex
  invFun n := fun _ => n
  left_inv v := by
    funext i
    have hi : i = zeroSubtorusIndex := by
      have h1 : (4 : ℕ).choose 0 = 1 := rfl
      have := i.isLt
      exact Fin.ext (by change i.val = 0; omega)
    rw [hi]
  right_inv n := rfl
  map_add' v w := rfl

/-- The degree-zero coordinate `H⁰(T⁴; ℤ) ≃ ℤ`: the value of a representing cocycle at the base
point. -/
def torusZeroCoordinate : TorusCohomology 0 ≃+ ℤ :=
  ((torusCoefficientEquiv 0).toAddEquiv.trans
    (AddEquiv.ofBijective (PeriodTorusHigherHomology.subtorusEvaluation 4 0).toAddMonoidHom
      subtorusEvaluation_zero_bijective)).trans zeroSubtorusVector

/-- A degree-zero cocycle with the constant value `n` on every point has coordinate `n`. -/
theorem torusZeroCoordinate_constant (n : ℤ)
    (z : CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex (Torus 4) IntCoeff) 0)
    (hz : ∀ σ : TopCat.of (stdSimplex ℝ (Fin 1)) ⟶ TopCat.of (Torus 4), (show AlgebraicTopology.SingularCochains.Cochains (Torus 4) IntCoeff 0 from z.val) (TopCat.SingularSmallChains.simplexChain (Torus 4) 0 σ.hom) = ULift.up n) :
    torusZeroCoordinate (CochainCocycle.cocycleClass (AlgebraicTopology.SingularCochains.complex (Torus 4) IntCoeff) 0 z) = n := by
  let K' := AlgebraicTopology.SingularCochains.complex
    (PeriodTorusHigherHomology.ProductTorus 4) (AddCommGrpCat.of ℤ)
  let φ := (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
    (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom
  let w := CochainCocycle.mapCocycle 0 φ z
  have h1 : torusCoefficientEquiv 0
      (CochainCocycle.cocycleClass (AlgebraicTopology.SingularCochains.complex (Torus 4) IntCoeff) 0 z) =
      CochainCocycle.cocycleClass K' 0 w :=
    CochainCocycle.cohomologyHom_cocycleClass 0 φ z
  change PeriodTorusHigherHomology.subtorusEvaluation 4 0 (torusCoefficientEquiv 0 _) zeroSubtorusIndex = n
  rw [h1]
  have h2 : CochainCocycle.cocycleClass K' 0 w =
      K'.homologyπ 0 ((K'.sc 0).abCyclesIso.inv (CochainCocycle.ofCocycle K' 0 w)) := rfl
  rw [h2]
  refine (PeriodTorusHigherHomology.subtorusEvaluation_zero 4
    ((K'.sc 0).abCyclesIso.inv (CochainCocycle.ofCocycle K' 0 w)) zeroSubtorusIndex).trans ?_
  have h3 := (K'.sc 0).abCyclesIso_inv_apply_iCycles (CochainCocycle.ofCocycle K' 0 w)
  refine (congrArg (fun c => AlgebraicTopology.SingularCochains.DualEvaluation.cochainAddHom
      (AddCommGrpCat.of ℤ) (AlgebraicTopology.SingularCochains.chains
        (PeriodTorusHigherHomology.ProductTorus 4)) 0 c
      (TopCat.SingularSmallChains.simplexChain (PeriodTorusHigherHomology.ProductTorus 4) 0
        (ContinuousMap.const _ 0))) h3).trans ?_
  have h4 := hz (TopCat.ofHom (ContinuousMap.const _ 0))
  exact congrArg ULift.down h4

/-- The degree-zero cochain with the constant value `n`. -/
private def constantCochain (n : ℤ) :
    AlgebraicTopology.SingularCochains.Cochains (Torus 4) IntCoeff 0 :=
  AlgebraicTopology.SingularCochains.cochainFromValues IntCoeff 0 (fun _ => ULift.up n)

private theorem constantCochain_closed (n : ℤ) :
    (AlgebraicTopology.SingularCochains.complex (Torus 4) IntCoeff).d 0 1 (constantCochain n) = 0 := by
  refine AlgebraicTopology.SingularCochains.cochain_ext IntCoeff 1 fun σ => ?_
  change constantCochain n (((AlgebraicTopology.SingularCochains.chains (Torus 4)).d 1 0).hom
    (TopCat.SingularSmallChains.simplexChain (Torus 4) 1 σ)) = 0
  have hb := TopCat.SingularSmallChains.boundary_simplex (Torus 4) 0 σ
  erw [hb, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul]
  erw [AlgebraicTopology.SingularCochains.cochainFromValues_simplex,
    AlgebraicTopology.SingularCochains.cochainFromValues_simplex]
  simp

/-- The degree-zero cocycle with the constant value `n`. -/
private def constantCocycle (n : ℤ) :
    CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex (Torus 4) IntCoeff) 0 :=
  CochainCocycle.mkCocycle _ 0 (constantCochain n) (constantCochain_closed n)

private theorem constantCocycle_coordinate (n : ℤ) :
    torusZeroCoordinate (CochainCocycle.cocycleClass _ 0 (constantCocycle n)) = n :=
  torusZeroCoordinate_constant n (constantCocycle n) fun σ =>
    AlgebraicTopology.SingularCochains.cochainFromValues_simplex IntCoeff 0 _ σ.hom

/-- Every degree-zero class is the class of the constant cocycle of its coordinate. -/
private theorem eq_constantCocycle (x : TorusCohomology 0) :
    x = CochainCocycle.cocycleClass _ 0 (constantCocycle (torusZeroCoordinate x)) :=
  torusZeroCoordinate.injective (constantCocycle_coordinate _).symm

/-- `Γ` acts trivially on `H⁰(T⁴; ℤ)`: the pullback of a constant cocycle is constant. -/
theorem torusZero_smul (g : Γ) (x : TorusCohomology 0) : g • x = x := by
  rw [eq_constantCocycle x]
  set n := torusZeroCoordinate x
  apply torusZeroCoordinate.injective
  rw [constantCocycle_coordinate]
  change torusZeroCoordinate (CohomologyLongExact.cohomologyHom
    (AlgebraicTopology.SingularCochains.pullback IntCoeff (torusActionMap g⁻¹)) 0
      (CochainCocycle.cocycleClass _ 0 (constantCocycle n))) = n
  rw [CochainCocycle.cohomologyHom_cocycleClass]
  refine torusZeroCoordinate_constant n _ fun σ => ?_
  refine (AlgebraicTopology.SingularCochains.pullback_simplex IntCoeff (torusActionMap g⁻¹) 0
    (constantCochain n) σ.hom).trans ?_
  exact AlgebraicTopology.SingularCochains.cochainFromValues_simplex IntCoeff 0 _ _

/-! ## The degree-zero local system -/

/-- The coefficient identification `ℤ ≅ H⁰(T⁴; ℤ)`, inverse to the degree-zero coordinate. -/
private def zeroCoefficient :
    AddCommGrpCat.of (ULift.{0} ℤ) ≅ AddCommGrpCat.of (TorusCohomology 0) :=
  (AddEquiv.ulift.trans torusZeroCoordinate.symm).toAddCommGrpIso

/-- The stalk of the restricted constant sheaf at the image of a point of `ℍ°`, read in
`H⁰(T⁴; ℤ)`. -/
private def zeroStalkIso (e : regularLocus) :
    ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf).presheaf.stalk
        (regularMkOpen e) ≅ AddCommGrpCat.of (TorusCohomology 0) :=
  (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen baseUnitSheaf (regularMkOpen e)).symm ≪≫
    TopCat.ConstantSheaf.stalkIso CompactBaseCat (AddCommGrpCat.of (ULift.{0} ℤ))
      (regularMkOpen e).val ≪≫ zeroCoefficient

private theorem zeroStalkMap_germ (V : Opens regularOpen) (e : regularLocus)
    (he : regularMkOpen e ∈ V)
    (s : ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf).obj.obj (op V)) :
    (zeroStalkIso e).hom
        (((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf).presheaf.germ
          V (regularMkOpen e) he s) =
      zeroCoefficient.hom (TopCat.ConstantSheaf.sectionValue
        ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V) s
        ⟨(regularMkOpen e).val,
          TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V _ he⟩) := by
  change zeroCoefficient.hom ((TopCat.ConstantSheaf.stalkIso CompactBaseCat
      (AddCommGrpCat.of (ULift.{0} ℤ)) (regularMkOpen e).val).hom
    ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen baseUnitSheaf (regularMkOpen e)).inv
      (((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf).presheaf.germ
        V (regularMkOpen e) he s))) = _
  exact congrArg (fun t => zeroCoefficient.hom ((TopCat.ConstantSheaf.stalkIso CompactBaseCat
      (AddCommGrpCat.of (ULift.{0} ℤ)) (regularMkOpen e).val).hom t))
    (TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ regularOpen baseUnitSheaf V (regularMkOpen e) he s)

/-- The degree-zero comparison data: the constant integral sheaf on `B°` and the local system of
`ℍ° → B°` with coefficients `H⁰(T⁴; ℤ)`, on which `Γ` acts trivially. -/
private def zeroComparisonData :
    PrincipalCoverLocalSystem.StalkComparisonData (M := TorusCohomology 0) regularMkOpen
      isQuotientCoveringMap_regularMkOpen
      ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf) where
  stalkMap e := (zeroStalkIso e).hom
  section_isLocallyConstant V s := by
    have h : (fun e : PrincipalCoverLocalSystem.LiftedOpen regularMkOpen V =>
        (zeroStalkIso e.1).hom
          (((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf).presheaf.germ
            V (regularMkOpen e.1) e.2 s)) =
        fun e => zeroCoefficient.hom (TopCat.ConstantSheaf.sectionValue
          ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V) s
          ⟨(regularMkOpen e.1).val,
            TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V _ e.2⟩) :=
      funext fun e => zeroStalkMap_germ V e.1 e.2 s
    rw [h]
    refine IsLocallyConstant.comp ?_ _
    refine (TopCat.ConstantSheaf.sectionValue_isLocallyConstant _ s).comp_continuous ?_
    exact ((continuous_subtype_val.comp isQuotientCoveringMap_regularMkOpen.continuous).comp
      continuous_subtype_val).subtype_mk _
  section_equivariant V s g e := by
    rw [zeroStalkMap_germ, zeroStalkMap_germ, torusZero_smul]
    congr 3
    exact congrArg Subtype.val (regularMkOpen_smul g e.1)

private instance zeroComparisonData_stalkMap_isIso (e : regularLocus) :
    IsIso (zeroComparisonData.stalkMap e) := by
  change IsIso (zeroStalkIso e).hom
  infer_instance

/-- Over the regular locus, `F_0` is the local system of `ℍ° → B°` with coefficients
`H⁰(T⁴; ℤ)`: under the topological input C1, `F_0` is the constant sheaf `ℤ`, and `Γ` acts
trivially on `H⁰(T⁴; ℤ)`. -/
def zeroRegularMarkedIso (ℓ : ℤ) (C1 : ProjectionTopology ℓ) :
    (TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ 0) ≅
      PrincipalCoverLocalSystem.sheaf (M := TorusCohomology 0) regularMkOpen isQuotientCoveringMap_regularMkOpen := by
  letI := degreeZeroUnit_isIso ℓ C1
  letI := zeroComparisonData.hom_isIso
  exact ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).mapIso
    (asIso (degreeZeroUnit ℓ))).symm ≪≫ asIso zeroComparisonData.hom

/-- Over the regular locus, `F_b` is the local system of `ℍ° → B°` with coefficients
`Hᵇ(T⁴; ℤ)`, in every degree. -/
def regularMarkedIso (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (b : ℕ) :
    (TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ b) ≅
      PrincipalCoverLocalSystem.sheaf (M := TorusCohomology b) regularMkOpen isQuotientCoveringMap_regularMkOpen :=
  match b with
| 0 => zeroRegularMarkedIso ℓ C1
| n + 1 => regularSheafIso ℓ n

/-! ## The volume degree -/

/-- The marked evaluation inverts the marked exterior cohomology. -/
private theorem markedTorusEvaluation_eq (b : ℕ) (z : TorusCohomology b) :
    markedTorusEvaluation b z = (markedExteriorCohomology b).symm z := by
  conv_lhs => rw [← (markedExteriorCohomology b).apply_symm_apply z]
  exact markedTorusEvaluation_cup b _

/-- The coefficient isomorphism commutes with pullback along a self-map of the torus. -/
private theorem torusCoefficientEquiv_pullback (b : ℕ) (φ : C(Torus 4, Torus 4))
    (z : TorusCohomology b) :
    torusCoefficientEquiv b
        ((HomologicalComplex.homologyMap
          (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) b) z) =
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) φ) b)
          (torusCoefficientEquiv b z) := by
  have h : AlgebraicTopology.SingularCochains.pullback IntCoeff φ ≫
      (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
        (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom =
      (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
        (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom ≫
      AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) φ := by
    ext n c
    rfl
  have h2 := congrArg (fun f => HomologicalComplex.homologyMap f b) h
  simp only [HomologicalComplex.homologyMap_comp] at h2
  exact ConcreteCategory.congr_hom h2 z

/-- Pullback along a torus map of determinant one is the identity on `H⁴(T⁴; ℤ)`. -/
private theorem torusTop_pullback (A : Matrix (Fin 4) (Fin 4) ℤ) (hA : A.det = 1)
    (z : TorusCohomology 4) :
    (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff
      (PeriodTorusHigherHomology.torusMatrixMap A)) 4) z = z := by
  obtain ⟨x, rfl⟩ := (markedExteriorCohomology 4).surjective z
  apply (torusCoefficientEquiv 4).injective
  rw [torusCoefficientEquiv_pullback]
  change (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback
      (AddCommGrpCat.of ℤ) (PeriodTorusHigherHomology.torusMatrixMap A)) 4)
      (torusCoefficientEquiv 4 ((torusCoefficientEquiv 4).symm
        (PeriodTorusHigherHomology.exteriorCohomology 4 4 x))) =
    torusCoefficientEquiv 4 ((torusCoefficientEquiv 4).symm
        (PeriodTorusHigherHomology.exteriorCohomology 4 4 x))
  rw [LinearEquiv.apply_symm_apply]
  refine (PeriodTorusHigherHomology.exteriorCohomology_natural 4 4 4 A x).trans ?_
  congr 1
  rw [MarkedLatticeExtension.map_top_eq_det_smul (Pi.basisFun ℤ (Fin 4)).dualBasis,
    LinearMap.det_dualMap]
  have hdet : LinearMap.det A.mulVecLin = 1 := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin', hA]
  rw [hdet, one_smul]

/-- `Γ` acts trivially on `H⁴(T⁴; ℤ)`: both monodromies have determinant one. -/
theorem torusTop_smul (g : Γ) (z : TorusCohomology 4) : g • z = z := by
  revert z
  induction g using gamma_induction with
  | h1 => exact fun z => one_smul Γ z
  | ha₁ =>
    intro z
    apply (torusCohomologyDual 3).injective
    rw [torusCohomologyDual_smul, singularHomologyMap_torusActionMap, linRep_a₁_inv,
      ← torusCohomologyDual_pullback, torusTop_pullback _ (by decide)]
  | ha₂ =>
    intro z
    apply (torusCohomologyDual 3).injective
    rw [torusCohomologyDual_smul, singularHomologyMap_torusActionMap, linRep_a₂_inv,
      ← torusCohomologyDual_pullback, torusTop_pullback _ (by decide)]
  | hmul x y hx hy => exact fun z => by rw [mul_smul, hy, hx]

/-! ## The coefficient classes -/

/-- In dual coordinates, precomposition with a map of matrix `E` is the transpose of `E`. -/
private theorem dualCoords_comp {r b : ℕ} (coords : TorusHomology b ≃ₗ[ℤ] (Fin r → ℤ))
    (f : TorusHomology b →ₗ[ℤ] TorusHomology b) (E : Matrix (Fin r) (Fin r) ℤ)
    (hE : ∀ a, coords (f a) = E *ᵥ coords a) (φ : Module.Dual ℤ (TorusHomology b)) :
    dualCoords coords (φ.comp f) = Eᵀ *ᵥ dualCoords coords φ := by
  set z := dualCoords coords φ with hz
  have hφ : φ = (dualCoords coords).symm z := by rw [hz, LinearEquiv.symm_apply_apply]
  have hcomp : φ.comp f = (dualCoords coords).symm (z ᵥ* E) := by
    ext a
    rw [LinearMap.comp_apply, hφ, dualCoords_symm_apply, dualCoords_symm_apply, hE,
      Matrix.dotProduct_mulVec]
  rw [hcomp, LinearEquiv.apply_symm_apply, Matrix.mulVec_transpose]

/-- The action of `g` in dual coordinates, for a coordinate system in which the torus map of a
matrix `A` acts by `E A`. -/
private theorem dualCoords_smul {r n : ℕ} (coords : TorusHomology (n + 1) ≃ₗ[ℤ] (Fin r → ℤ))
    (E : Matrix (Fin 4) (Fin 4) ℤ → Matrix (Fin r) (Fin r) ℤ)
    (hE : ∀ A a, coords (singularHomologyMap (torusMatrixMap A) (n + 1) a) = E A *ᵥ coords a)
    (g : Γ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hM : (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) = M) (m : TorusCohomology (n + 1)) :
    dualCoords coords (torusCohomologyDual n (g • m)) =
      (E M)ᵀ *ᵥ dualCoords coords (torusCohomologyDual n m) := by
  rw [torusCohomologyDual_smul, singularHomologyMap_torusActionMap, hM]
  exact dualCoords_comp coords _ (E M) (hE M) _

/-- An additive map invariant under the two generators is invariant under `Γ`. -/
private theorem invariant_of_generators {n : ℕ} {N : Type} [AddCommGroup N]
    (f : TorusCohomology n →+ N) (h₁ : ∀ z, f (a₁ • z) = f z) (h₂ : ∀ z, f (a₂ • z) = f z)
    (g : Γ) (z : TorusCohomology n) : f (g • z) = f z := by
  revert z
  induction g using gamma_induction with
  | h1 => exact fun z => by rw [one_smul]
  | ha₁ => exact h₁
  | ha₂ => exact h₂
  | hmul x y hx hy => exact fun z => by rw [mul_smul, hx, hy]

/-- The degree-one dual coordinates. -/
private def oneCoords : TorusCohomology 1 ≃+ (Fin 4 → ℤ) :=
  (torusCohomologyDual 0).trans
    (dualCoords (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 4).symm).toAddEquiv

private theorem oneCoords_smul (g : Γ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hM : (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) = M) (m : TorusCohomology 1) :
    oneCoords (g • m) = Mᵀ *ᵥ oneCoords m :=
  dualCoords_smul (n := 0) (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 4).symm (fun A => A)
    (fun A a => by
      obtain ⟨v, rfl⟩ := (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 4).surjective a
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, singularHomologyMap_one]
      exact coordinateH1_matrix_natural A v) g M hM m

/-- The degree-two dual coordinates. -/
private def twoCoords : TorusCohomology 2 ≃+ (Fin 6 → ℤ) :=
  (torusCohomologyDual 1).trans
    (dualCoords _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates).toAddEquiv

private theorem twoCoords_smul (g : Γ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hM : (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) = M) (m : TorusCohomology 2) :
    twoCoords (g • m) = (LocalSystemMatrices.exteriorSquare M)ᵀ *ᵥ twoCoords m :=
  dualCoords_smul (n := 1) _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    LocalSystemMatrices.exteriorSquare
    (fun A a => coordinateTorusH2Coordinates_matrix A a) g M hM m

private theorem oneCoords_a₁ (m : TorusCohomology 1) : oneCoords (a₁ • m) = T₁ *ᵥ oneCoords m := by
  rw [oneCoords_smul a₁ _ linRep_a₁_inv, ← T₁_eq]

private theorem oneCoords_a₂ (m : TorusCohomology 1) : oneCoords (a₂ • m) = T₂ *ᵥ oneCoords m := by
  rw [oneCoords_smul a₂ _ linRep_a₂_inv, ← T₂_eq]

private theorem twoCoords_a₁ (m : TorusCohomology 2) :
    twoCoords (a₁ • m) = wedge2 T₁ *ᵥ twoCoords m := by
  rw [twoCoords_smul a₁ _ linRep_a₁_inv, exteriorSquare_transpose, ← T₁_eq,
    ← wedge2_eq_exteriorSquare]

private theorem twoCoords_a₂ (m : TorusCohomology 2) :
    twoCoords (a₂ • m) = wedge2 T₂ *ᵥ twoCoords m := by
  rw [twoCoords_smul a₂ _ linRep_a₂_inv, exteriorSquare_transpose, ← T₂_eq,
    ← wedge2_eq_exteriorSquare]

/-- The coefficient class of a fibre class: its degree-zero coordinate, its coinvariant class
in `V_G` or `(∧² V)_G` in dual coordinates, or its value on the fundamental class of `T⁴`. -/
def nativeCoefficientClass (i : Fin 4) : TorusCohomology (targetDegree i) →+ targetCoinvariant i := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i
  · exact torusZeroCoordinate.toAddMonoidHom
  · exact (QuotientAddGroup.mk' Center.Native.ForwardLattice.oneCoinvariantRelations).comp
      ((dualCoords (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 4).symm).toAddMonoidHom.comp
        (torusCohomologyDual 0).toAddMonoidHom)
  · exact (QuotientAddGroup.mk' Center.Native.ForwardLattice.twoCoinvariantRelations).comp
      ((dualCoords _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates).toAddMonoidHom.comp
        (torusCohomologyDual 1).toAddMonoidHom)
  · change TorusCohomology 4 →+ (ℤ ⧸ Center.Native.ForwardLattice.volumeRelations)
    exact (QuotientAddGroup.mk' Center.Native.ForwardLattice.volumeRelations).comp
      { toFun := fun z => torusCohomologyDual 3 z (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 4 ⟨0, by decide⟩)
        map_zero' := by rw [map_zero]; rfl
        map_add' := by intros; rw [map_add]; rfl }

/-- The coefficient classes are invariant under the monodromy. -/
theorem nativeCoefficientClass_monodromy (i : Fin 4) (g : Γ) (z : TorusCohomology (targetDegree i)) :
    nativeCoefficientClass i (g • z) = nativeCoefficientClass i z := by
  fin_cases i
  · exact congrArg torusZeroCoordinate (torusZero_smul g z)
  · refine invariant_of_generators (n := 1) (nativeCoefficientClass 1) (fun m => ?_) (fun m => ?_) g z
    · change (QuotientAddGroup.mk (oneCoords (a₁ • m)) : _ ⧸ _) = QuotientAddGroup.mk (oneCoords m)
      rw [oneCoords_a₁, QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨oneCoords m, 0, by simp [Matrix.sub_mulVec]⟩
    · change (QuotientAddGroup.mk (oneCoords (a₂ • m)) : _ ⧸ _) = QuotientAddGroup.mk (oneCoords m)
      rw [oneCoords_a₂, QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨0, oneCoords m, by simp [Matrix.sub_mulVec]⟩
  · refine invariant_of_generators (n := 2) (nativeCoefficientClass 2) (fun m => ?_) (fun m => ?_) g z
    · change (QuotientAddGroup.mk (twoCoords (a₁ • m)) : _ ⧸ _) = QuotientAddGroup.mk (twoCoords m)
      rw [twoCoords_a₁, QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨twoCoords m, 0, by simp [Matrix.sub_mulVec]⟩
    · change (QuotientAddGroup.mk (twoCoords (a₂ • m)) : _ ⧸ _) = QuotientAddGroup.mk (twoCoords m)
      rw [twoCoords_a₂, QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨0, twoCoords m, by simp [Matrix.sub_mulVec]⟩
  · exact congrArg (nativeCoefficientClass 3) (torusTop_smul g z)

/-! ## The coinvariant markings -/

/-- The unique four-dimensional coordinate subtorus. -/
private def topSubtorusIndex : Fin ((4 : ℕ).choose 4) := ⟨0, by decide⟩

/-- The value on the fundamental class of `T⁴`. -/
private def topValue : TorusCohomology 4 →+ ℤ where
  toFun z := torusCohomologyDual 3 z (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 4 topSubtorusIndex)
  map_zero' := by rw [map_zero]; rfl
  map_add' := by intros; rw [map_add]; rfl

private theorem topValue_eq (z : TorusCohomology 4) :
    topValue z = PeriodTorusHigherHomology.determinantCoordinate 4 4
      ((markedExteriorCohomology 4).symm z) topSubtorusIndex := by
  rw [← markedTorusEvaluation_eq]
  change torusCohomologyDual 3 z (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 4 topSubtorusIndex) = _
  have h := markedTorusEvaluation_subtorus 3 z topSubtorusIndex
  simpa using h.symm

private theorem topValue_bijective : Function.Bijective topValue := by
  have h : ⇑topValue = (fun v : Fin ((4 : ℕ).choose 4) → ℤ => v topSubtorusIndex) ∘
      ⇑(PeriodTorusHigherHomology.determinantCoordinate 4 4) ∘ ⇑(markedExteriorCohomology 4).symm :=
    funext topValue_eq
  have hev : Function.Bijective (fun v : Fin ((4 : ℕ).choose 4) → ℤ => v topSubtorusIndex) := by
    refine ⟨fun v w hvw => funext fun i => ?_, fun n => ⟨fun _ => n, rfl⟩⟩
    have hi : i = topSubtorusIndex := by
      have h1 : (4 : ℕ).choose 4 = 1 := by decide
      have := i.isLt
      exact Fin.ext (by change i.val = 0; omega)
    rw [hi]
    exact hvw
  rw [h]
  exact hev.comp ((PeriodTorusHigherHomology.determinantCoordinate 4 4).bijective.comp
    (markedExteriorCohomology 4).symm.bijective)

private theorem nativeCoefficientClass_surjective (i : Fin 4) :
    Function.Surjective (nativeCoefficientClass i) := by
  fin_cases i
  · exact torusZeroCoordinate.surjective
  · intro y
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨oneCoords.symm v, by
      change (QuotientAddGroup.mk (oneCoords (oneCoords.symm v)) : _ ⧸ _) = _
      rw [AddEquiv.apply_symm_apply]⟩
  · intro y
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨twoCoords.symm v, by
      change (QuotientAddGroup.mk (twoCoords (twoCoords.symm v)) : _ ⧸ _) = _
      rw [AddEquiv.apply_symm_apply]⟩
  · intro y
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨w, hw⟩ := topValue_bijective.2 v
    exact ⟨w, by
      change (QuotientAddGroup.mk (topValue w) : _ ⧸ _) = _
      rw [hw]⟩

private theorem mem_monodromyRelations_of_class (i : Fin 4) (w : TorusCohomology (targetDegree i))
    (hw : nativeCoefficientClass i w = 0) :
    w ∈ TopCat.Sheaf.OrientedSurface.monodromyRelations
      (DistribMulAction.toAddAut Γ (TorusCohomology (targetDegree i))) := by
  fin_cases i
  · have : w = 0 := torusZeroCoordinate.injective (hw.trans (map_zero _).symm)
    rw [this]
    exact zero_mem _
  · change (QuotientAddGroup.mk (oneCoords w) : _ ⧸ _) = 0 at hw
    rw [QuotientAddGroup.eq_zero_iff] at hw
    obtain ⟨y₁, y₂, hy⟩ := hw
    have hsum : w = (a₁ • oneCoords.symm y₁ - oneCoords.symm y₁) +
        (a₂ • oneCoords.symm y₂ - oneCoords.symm y₂) := by
      apply oneCoords.injective
      rw [map_add, map_sub, map_sub, oneCoords_a₁, oneCoords_a₂, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, ← hy, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec]
    rw [hsum]
    exact add_mem (AddSubgroup.subset_closure ⟨a₁, _, rfl⟩)
      (AddSubgroup.subset_closure ⟨a₂, _, rfl⟩)
  · change (QuotientAddGroup.mk (twoCoords w) : _ ⧸ _) = 0 at hw
    rw [QuotientAddGroup.eq_zero_iff] at hw
    obtain ⟨y₁, y₂, hy⟩ := hw
    have hsum : w = (a₁ • twoCoords.symm y₁ - twoCoords.symm y₁) +
        (a₂ • twoCoords.symm y₂ - twoCoords.symm y₂) := by
      apply twoCoords.injective
      rw [map_add, map_sub, map_sub, twoCoords_a₁, twoCoords_a₂, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, ← hy, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec]
    rw [hsum]
    exact add_mem (AddSubgroup.subset_closure ⟨a₁, _, rfl⟩)
      (AddSubgroup.subset_closure ⟨a₂, _, rfl⟩)
  · change (QuotientAddGroup.mk (topValue w) : _ ⧸ _) = 0 at hw
    rw [QuotientAddGroup.eq_zero_iff, ForwardLattice.volumeRelations_eq_bot, AddSubgroup.mem_bot] at hw
    have : w = 0 := topValue_bijective.1 (hw.trans (map_zero _).symm)
    rw [this]
    exact zero_mem _

/-- The map from the coinvariants of the fibre cohomology to the coinvariant lattice. -/
def nativeCoinvariantMap (i : Fin 4) :
    TopCat.Sheaf.OrientedSurface.coinvariants
      (DistribMulAction.toAddAut Γ (TorusCohomology (targetDegree i))) →+ targetCoinvariant i :=
  QuotientAddGroup.lift _ (nativeCoefficientClass i) (by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g, z, rfl⟩
  change nativeCoefficientClass i (g • z - z) = 0
  rw [map_sub, nativeCoefficientClass_monodromy, sub_self])

/-- The coinvariants of the fibre cohomology are the coinvariant lattices. -/
theorem nativeCoinvariantMap_bijective (i : Fin 4) : Function.Bijective (nativeCoinvariantMap i) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff w).mpr (mem_monodromyRelations_of_class i w hx)
  · obtain ⟨w, rfl⟩ := nativeCoefficientClass_surjective i y
    exact ⟨QuotientAddGroup.mk w, rfl⟩

/-- The marking of the coinvariants of the fibre cohomology by the coinvariant lattices. -/
def nativeCoinvariantMarking (i : Fin 4) :
    TopCat.Sheaf.OrientedSurface.coinvariants
      (DistribMulAction.toAddAut Γ (TorusCohomology (targetDegree i))) ≃+ targetCoinvariant i :=
  AddEquiv.ofBijective (nativeCoinvariantMap i) (nativeCoinvariantMap_bijective i)

/-- The marking sends the class of a fibre class to its coefficient class. -/
theorem nativeCoinvariantMarking_mk (i : Fin 4) (z : TorusCohomology (targetDegree i)) :
    nativeCoinvariantMarking i (QuotientAddGroup.mk z) = nativeCoefficientClass i z :=
  rfl

/-! ## The native top comparison over a fixed cut -/

/-- The top comparison of the native family over a fixed three-puncture cut of the base and
paths to its face centres: `H²(B°, F_b) ≅ Hᵇ(T⁴; ℤ)_Γ ≅` the coinvariant lattice. -/
def nativeTopComparison (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i)) (i : Fin 4) :
    nearbyTargetCohomology ℓ (targetDegree i) ≃+ targetCoinvariant i := by
  letI := CategoryTheory.Sheaf.instAddCommGroupH
    ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).obj
      ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ (targetDegree i)))) 2
  exact (TopCat.Sheaf.OrientedSurface.cutTopComparison regularOpen C
    regularMkOpen isQuotientCoveringMap_regularMkOpen e₀
    ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ (targetDegree i)))
    (regularMarkedIso ℓ C1 (targetDegree i)) paths).trans
      (nativeCoinvariantMarking i)

/-- The integral target coordinate of `H²(B, F_b)` over a fixed cut. -/
def nativeTargetCoordinate (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i)) (i : Fin 4) :
    CategoryTheory.Sheaf.H.{0} (directImage ℓ (targetDegree i)) 2 ≃ₗ[ℤ] ℤ :=
  targetCoordinate ℓ i (nativeTopComparison ℓ C1 C e₀ paths i) (restrictionUnitH2_bijective ℓ (targetDegree i))

set_option linter.defProp false in
/-- The restriction units of the four target degrees are bijective on `H²`. -/
def nativeH2Family (ℓ : ℤ) :
    ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2) :=
  fun i => restrictionUnitH2_bijective ℓ (targetDegree i)

/-! ## The target classes -/

/-- The target class of `H²(B, F_b)`: the element of target coordinate `1`. -/
def targetClass (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) :
    CategoryTheory.Sheaf.H.{0} (directImage ℓ (targetDegree i)) 2 :=
  (targetCoordinate ℓ i T hρ).symm 1

/-- The target class has target coordinate `1`. -/
theorem targetClass_coordinate (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) :
    targetCoordinate ℓ i T hρ (targetClass ℓ i T hρ) = 1 :=
  (targetCoordinate ℓ i T hρ).apply_symm_apply 1

/-- The inverse of the target coordinate is `n ↦ n • targetClass`. -/
theorem targetCoordinate_symm (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) (n : ℤ) :
    (targetCoordinate ℓ i T hρ).symm n = n • targetClass ℓ i T hρ := by
  rw [targetClass, ← LinearEquiv.map_smul, smul_eq_mul, mul_one]

/-- The target class as an element of the page-two group `E₂^{2,b}` of the Leray spectral
sequence of `X_ℓ → ℍ/Γ ∪ {cusp}`. -/
def targetPageClass (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) :
    ((toricCuspCap.spectralSequence ℓ).page 2).X (2, targetDegree i) :=
  (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv
    (toricCuspCap.projectionHom ℓ) (toricCuspCap.Resolution ℓ) 2 (targetDegree i)).symm (targetClass ℓ i T hρ)

/-- The target coordinates of the three lower targets `E₂^{2,b}`, `b = 0, 1, 2`, on the literal
Leray terms. -/
def lowerTargetCoordinate (ℓ : ℤ)
    (T : ∀ i : Fin 4, nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i)
    (hρ : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) (i : Fin 3) : toricCuspCap.E₂ ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ :=
  Fin.cases (targetCoordinate ℓ 0 (T 0) (hρ 0))
    (Fin.cases (targetCoordinate ℓ 1 (T 1) (hρ 1))
      (Fin.cases (targetCoordinate ℓ 2 (T 2) (hρ 2)) (fun j => Fin.elim0 j))) i

end Center.Native.ForwardPage
