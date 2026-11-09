/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.ConifoldEdge
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.RegularLocalSystem
import Lib.LinearAlgebra.TensorProduct.RightComplexification
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Operations
import Lib.Geometry.Complex.Conifold.Transport

/-!
# The native core at the conifold center

On the quotient `U_V = V₀/ℤγ` with its basis `ū, w̄` the generators of the triangle group act by
`g₃ = [[-1,1],[-1,0]]`, `g₄ = [[0,-1],[1,0]]` and `g_∞ = [[1,-1],[0,1]]`. The selected projector
`P = [[1,0],[0,0]]`, exchange `F = [[0,1],[1,0]]` and nilpotent `n = [[0,1],[0,0]]` satisfy
`n² = 0`, `P² = P`, `F² = 1`, `FPF = 1 - P` and `g_∞ = 1 - n`. The orientation sign of the
pair is positive.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.ProjectorExchangeCore

theorem nativeCore_matrices :
    LinearMap.toMatrix basisV basisV g3 = !![-1,1;-1,0] ∧
    LinearMap.toMatrix basisV basisV g4 = !![0,-1;1,0] ∧
    LinearMap.toMatrix basisV basisV gInf = !![1,-1;0,1] :=
  native_matrices

theorem nativeCore_operators :
    LinearMap.toMatrix basisV basisV P = !![1,0;0,0] ∧
    LinearMap.toMatrix basisV basisV F = !![0,1;1,0] ∧
    LinearMap.toMatrix basisV basisV n = !![0,1;0,0] ∧
    n^2=0 ∧ P^2=P ∧ F^2=1 ∧ F*P*F=1-P ∧ gInf=1-n := by
  have hn : n ^ 2 = 0 := (LinearMap.toMatrixAlgEquiv basisV).injective (by
    rw [map_pow, map_zero]
    have h : LinearMap.toMatrixAlgEquiv basisV n = !![0,1;0,0] := native_pair_matrices.2.2
    rw [h]; decide)
  exact ⟨native_pair_matrices.1, native_pair_matrices.2.1, native_pair_matrices.2.2, hn, nativePair.P_sq,
    nativePair.F_sq, nativePair.exchange, native_peripheral_sign.1⟩

theorem nativeCore_orientation :
    _root_.ProjectorExchange.orientationSign orientationV nativePair rangeBasisV = 1 :=
  orientationV_sign

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold _root_.Center.Native.ProjectorExchangeCore

/-- The complexified core `U_V ⊗_ℤ ℂ`. -/
abbrev CoreSpinor := U_V ⊗[ℤ] ℂ

/-- The complex structure of the core through the right factor. -/
abbrev coreComplexModule : Module ℂ CoreSpinor := RightComplexification.complexModule U_V

attribute [instance] coreComplexModule

/-- The coordinates of the core in the extended basis. -/
def coreCoordinates : CoreSpinor ≃ₗ[ℂ] (Fin 2 → ℂ) := RightComplexification.coordinates basisV

/-- The extended basis of the core. -/
def coreBasis : Module.Basis (Fin 2) ℂ CoreSpinor := Module.Basis.ofEquivFun coreCoordinates

theorem coreCoordinates_tmul (v : U_V) (z : ℂ) (i : Fin 2) : coreCoordinates (v ⊗ₜ[ℤ] z) i = (basisV.repr v i : ℂ)*z :=
  RightComplexification.coordinates_tmul basisV v z i

theorem coreCoordinates_inverse (z : Fin 2 → ℂ) : coreCoordinates.symm z = basisV 0 ⊗ₜ[ℤ] z 0 + basisV 1 ⊗ₜ[ℤ] z 1 :=
  RightComplexification.coordinates_inverse_finTwo basisV z

theorem coreBasis_tmul (i : Fin 2) : coreBasis i = basisV i ⊗ₜ[ℤ] (1:ℂ) := RightComplexification.basis_tmul basisV i

theorem coreScalar_tmul (a z : ℂ) (v : U_V) : a • (v ⊗ₜ[ℤ] z : CoreSpinor) = v ⊗ₜ[ℤ] (a*z) :=
  RightComplexification.scalar_tmul a z v

/-- The core as the Hermitian plane. -/
def coreEuclidean : CoreSpinor ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  coreCoordinates.trans (EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearEquiv

/-- The Hermitian norm of the core. -/
abbrev coreNormedGroup : NormedAddCommGroup CoreSpinor :=
  NormedAddCommGroup.induced _ _ coreEuclidean.toAddEquiv coreEuclidean.injective

attribute [instance] coreNormedGroup

/-- The core as a normed complex space. -/
abbrev coreNormedSpace : NormedSpace ℂ CoreSpinor := NormedSpace.induced ℂ _ _ coreEuclidean.toLinearMap

attribute [instance] coreNormedSpace

set_option linter.defProp false in
set_option warn.classDefReducibility false in
/-- The core is finite dimensional. -/
def coreFiniteDimensional : FiniteDimensional ℂ CoreSpinor := Module.Finite.of_basis coreBasis

set_option warn.classDefReducibility false in
attribute [instance] coreFiniteDimensional

theorem coreComplexModule_transfer : coreComplexModule = (TensorProduct.comm ℤ U_V ℂ).toAddEquiv.module ℂ := rfl

theorem coreBasis_specialization : coreBasis = RightComplexification.basis basisV := rfl

/-- The integral dual of the core. -/
abbrev CoreIntegralDual := Module.Dual ℤ U_V

/-- The extended dual of the core. -/
abbrev CoreExtendedDual := CoreIntegralDual ⊗[ℤ] ℂ

/-- The complex structure of the extended dual. -/
abbrev coreExtendedDualModule : Module ℂ CoreExtendedDual := RightComplexification.complexModule CoreIntegralDual

attribute [instance] coreExtendedDualModule

/-- The extended dual is the complex dual. -/
def coreDualExtension : CoreExtendedDual ≃ₗ[ℂ] Module.Dual ℂ CoreSpinor := RightComplexification.dualExtension

theorem coreDualExtension_tmul (lam : CoreIntegralDual) (z w : ℂ) (v : U_V) :
    coreDualExtension (lam ⊗ₜ[ℤ] z) (v ⊗ₜ[ℤ] w) = z*w*(lam v : ℂ) := RightComplexification.dualExtension_tmul lam v z w

theorem coreDualExtension_basis (i : Fin 2) :
    coreDualExtension (basisV.dualBasis i ⊗ₜ[ℤ] (1:ℂ)) = coreBasis.dualBasis i :=
  RightComplexification.dualExtension_basis basisV i

theorem coreExtendedDualModule_transfer :
    coreExtendedDualModule = (TensorProduct.comm ℤ CoreIntegralDual ℂ).toAddEquiv.module ℂ := rfl

/-- The evaluation of the core tensor its dual. -/
def coreTensorEvaluation : (CoreSpinor ⊗[ℂ] Module.Dual ℂ CoreSpinor) ≃ₗ[ℂ] Module.End ℂ CoreSpinor :=
  RightComplexification.tensorEvaluation

/-- The matrix of an endomorphism of the core. -/
def coreMatrix : Module.End ℂ CoreSpinor ≃ₗ[ℂ] Mat := LinearMap.toMatrix coreBasis coreBasis

theorem coreTensorEvaluation_tmul (s : CoreSpinor) (lam : Module.Dual ℂ CoreSpinor) (v : CoreSpinor) :
    coreTensorEvaluation (s ⊗ₜ[ℂ] lam) v = lam v • s := RightComplexification.tensorEvaluation_value s v lam

theorem coreMatrix_basis (i j : Fin 2) :
    coreMatrix (coreTensorEvaluation (coreBasis i ⊗ₜ[ℂ] coreBasis.dualBasis j)) = Matrix.single i j 1 :=
  RightComplexification.tensorEvaluation_matrixUnit coreBasis i j

theorem coreMatrix_conjugation (A : Module.End ℂ CoreSpinor) :
    Matrix.toLin' (coreMatrix A) = coreCoordinates.toLinearMap ∘ₗ A ∘ₗ coreCoordinates.symm.toLinearMap :=
  RightComplexification.matrix_coordinates coreBasis A

theorem coreTensor_north (z a b : ℂ) :
    coreMatrix (coreTensorEvaluation ((coreBasis 0 + z • coreBasis 1) ⊗ₜ[ℂ]
      (a • coreBasis.dualBasis 0 + b • coreBasis.dualBasis 1))) = !![a,b;z*a,z*b] := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_add, map_smul, coreMatrix_basis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

theorem coreTensor_south (w c d : ℂ) :
    coreMatrix (coreTensorEvaluation ((w • coreBasis 0 + coreBasis 1) ⊗ₜ[ℂ]
      (c • coreBasis.dualBasis 0 + d • coreBasis.dualBasis 1))) = !![w*c,w*d;c,d] := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_add, map_smul, coreMatrix_basis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The norm of endomorphisms of the core through their matrices. -/
abbrev coreEndNormedGroup : NormedAddCommGroup (Module.End ℂ CoreSpinor) :=
  NormedAddCommGroup.induced _ _ coreMatrix.toAddEquiv coreMatrix.injective

attribute [instance] coreEndNormedGroup

/-- The endomorphisms of the core as a normed complex space. -/
abbrev coreEndNormedSpace : NormedSpace ℂ (Module.End ℂ CoreSpinor) := NormedSpace.induced ℂ _ _ coreMatrix.toLinearMap

attribute [instance] coreEndNormedSpace

/-- The node of the core. -/
abbrev CoreNode := {A : Module.End ℂ CoreSpinor // LinearMap.det A = 0}

/-- The projective line of the core. -/
abbrev CoreLine := Projectivization ℂ CoreSpinor

set_option warn.classDefReducibility false in
/-- The quotient topology of the projective line of the core. -/
def coreLineTopology : TopologicalSpace CoreLine := TopologicalSpace.coinduced
  (fun v : {v : CoreSpinor // v ≠ 0} => Projectivization.mk ℂ v.val v.property) inferInstance

set_option warn.classDefReducibility false in
attribute [instance] coreLineTopology

/-- The column resolution of the core node. -/
abbrev CoreColumn := {p : CoreNode × CoreLine // LinearMap.range p.1.val ≤ p.2.submodule}

/-- The projective line of the core in coordinates. -/
def coreLineMap : CoreLine → Line := Projectivization.map coreCoordinates.toLinearMap coreCoordinates.injective

theorem coreMatrix_det (A : Module.End ℂ CoreSpinor) : (coreMatrix A).det = LinearMap.det A :=
  LinearMap.det_toMatrix coreBasis A

/-- The core node in coordinates. -/
def coreNodeMap (A : CoreNode) : Node := ⟨coreMatrix A.val,by
  show (coreMatrix A.val).det = 0
  rw [coreMatrix_det]; exact A.property⟩

theorem coreLineMap_submodule (l : CoreLine) :
    (coreLineMap l).submodule = l.submodule.map coreCoordinates.toLinearMap := by
  induction l using Projectivization.ind with
  | h v hv =>
    rw [coreLineMap, Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton]

theorem coreRange (A : Module.End ℂ CoreSpinor) :
    LinearMap.range (Matrix.toLin' (coreMatrix A)) = (LinearMap.range A).map coreCoordinates.toLinearMap := by
  rw [coreMatrix_conjugation, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range coreCoordinates.symm)]

theorem coreRange_iff (A : Module.End ℂ CoreSpinor) (l : CoreLine) :
    LinearMap.range (Matrix.toLin' (coreMatrix A)) ≤ (coreLineMap l).submodule ↔ LinearMap.range A ≤ l.submodule := by
  rw [coreRange, coreLineMap_submodule]
  exact Submodule.map_le_map_iff_of_injective coreCoordinates.injective _ _

/-- The column resolution of the core in coordinates. -/
def coreIncidenceMap (x : CoreColumn) : ColumnIncidence :=
  ⟨(coreNodeMap x.val.1,coreLineMap x.val.2),(coreRange_iff x.val.1.val x.val.2).2 x.property⟩

theorem continuous_coreMatrix : Continuous coreMatrix :=
  (AddMonoidHomClass.isometry_of_norm coreMatrix.toAddEquiv fun _ => rfl).continuous

theorem continuous_coreMatrix_symm : Continuous coreMatrix.symm :=
  (AddMonoidHomClass.isometry_of_norm coreMatrix.symm.toAddEquiv fun M => by
    show ‖coreMatrix (coreMatrix.symm M)‖ = ‖M‖
    rw [LinearEquiv.apply_symm_apply]).continuous

theorem continuous_coreCoordinates : Continuous coreCoordinates := by
  have h : Continuous coreEuclidean :=
    (AddMonoidHomClass.isometry_of_norm coreEuclidean.toAddEquiv fun _ => rfl).continuous
  exact (EuclideanSpace.equiv (Fin 2) ℂ).continuous.comp h

theorem continuous_coreCoordinates_symm : Continuous coreCoordinates.symm := by
  have h : Continuous coreEuclidean.symm :=
    (AddMonoidHomClass.isometry_of_norm coreEuclidean.symm.toAddEquiv fun M => by
      show ‖coreEuclidean (coreEuclidean.symm M)‖ = ‖M‖
      rw [LinearEquiv.apply_symm_apply]).continuous
  exact h.comp (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous

theorem coreNode_symm_mem (M : Node) : LinearMap.det (coreMatrix.symm M.val) = 0 := by
  rw [← coreMatrix_det, LinearEquiv.apply_symm_apply]; exact M.property

/-- The core node is the node. -/
def coreNodeHomeo : CoreNode ≃ₜ Node where
  toFun := coreNodeMap
  invFun M := ⟨coreMatrix.symm M.val, coreNode_symm_mem M⟩
  left_inv A := Subtype.ext (coreMatrix.symm_apply_apply A.val)
  right_inv M := Subtype.ext (coreMatrix.apply_symm_apply M.val)
  continuous_toFun := (continuous_coreMatrix.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_coreMatrix_symm.comp continuous_subtype_val).subtype_mk coreNode_symm_mem

/-- The projective line of the core is the projective line. -/
def coreLineHomeo : CoreLine ≃ₜ Line where
  toFun := coreLineMap
  invFun := Projectivization.map coreCoordinates.symm.toLinearMap coreCoordinates.symm.injective
  left_inv l := by
    induction l using Projectivization.ind with
    | h v hv =>
      rw [coreLineMap, Projectivization.map_mk, Projectivization.map_mk]
      congr 1
      exact coreCoordinates.symm_apply_apply v
  right_inv l := by
    induction l using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, coreLineMap, Projectivization.map_mk]
      congr 1
      exact coreCoordinates.apply_symm_apply v
  continuous_toFun := by
    refine continuous_coinduced_dom.2 ?_
    have : (coreLineMap ∘ fun v : {v : CoreSpinor // v ≠ 0} => Projectivization.mk ℂ v.val v.property) =
        Projectivization.mk' ℂ ∘ fun v => ⟨coreCoordinates v.val, coreCoordinates.map_ne_zero_iff.2 v.property⟩ := by
      funext v; exact Projectivization.map_mk coreCoordinates.toLinearMap coreCoordinates.injective v.val v.property
    rw [this]
    exact continuous_coinduced_rng.comp ((continuous_coreCoordinates.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine continuous_coinduced_dom.2 ?_
    have : (Projectivization.map coreCoordinates.symm.toLinearMap coreCoordinates.symm.injective ∘
        Projectivization.mk' ℂ) = (fun v : {v : CoreSpinor // v ≠ 0} => Projectivization.mk ℂ v.val v.property) ∘
          fun v => ⟨coreCoordinates.symm v.val, coreCoordinates.symm.map_ne_zero_iff.2 v.property⟩ := by
      funext v
      exact Projectivization.map_mk coreCoordinates.symm.toLinearMap coreCoordinates.symm.injective v.val v.property
    rw [this]
    exact continuous_coinduced_rng.comp ((continuous_coreCoordinates_symm.comp continuous_subtype_val).subtype_mk _)

/-- The column resolution of the core is the column resolution. -/
def coreColumnHomeo : CoreColumn ≃ₜ ColumnIncidence where
  toFun := coreIncidenceMap
  invFun y := ⟨(coreNodeHomeo.symm y.val.1, coreLineHomeo.symm y.val.2), (coreRange_iff _ _).1 (by
    have h1 : coreNodeMap (coreNodeHomeo.symm y.val.1) = y.val.1 := coreNodeHomeo.apply_symm_apply _
    have h2 : coreLineMap (coreLineHomeo.symm y.val.2) = y.val.2 := coreLineHomeo.apply_symm_apply _
    show LinearMap.range (Matrix.toLin' (coreNodeMap (coreNodeHomeo.symm y.val.1)).val) ≤
      (coreLineMap (coreLineHomeo.symm y.val.2)).submodule
    rw [h1, h2]; exact y.property)⟩
  left_inv x := Subtype.ext (Prod.ext (coreNodeHomeo.symm_apply_apply x.val.1) (coreLineHomeo.symm_apply_apply x.val.2))
  right_inv y := Subtype.ext (Prod.ext (coreNodeHomeo.apply_symm_apply y.val.1) (coreLineHomeo.apply_symm_apply y.val.2))
  continuous_toFun := ((coreNodeHomeo.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (coreLineHomeo.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((coreNodeHomeo.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (coreLineHomeo.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The complex structure of the column resolution of the core. -/
def coreColumnAtlas : Atlas (Fin 3 → ℂ) CoreColumn := CuspFilling.pullbackAtlas columnAtlas coreColumnHomeo

/-- The column resolution of the core is biholomorphic to the column resolution. -/
def coreIncidenceIso : {e : CoreColumn ≃ₜ ColumnIncidence // Bihol coreColumnAtlas.charts columnAtlas.charts e ∧
    ∀ x, e x = coreIncidenceMap x} := by
  refine ⟨coreColumnHomeo, ?_, fun _ => rfl⟩
  let H := coreColumnHomeo
  let _ := columnAtlas.charts
  have := columnAtlas.manifold
  change Bihol (ManifoldAtlasTransport.chartedSpace (H := Fin 3 → ℂ) H.symm) columnAtlas.charts H
  let _ := ManifoldAtlasTransport.chartedSpace (H := Fin 3 → ℂ) H.symm
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := Fin 3 → ℂ) H.symm
  exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm, he, Homeomorph.symm_symm] using e.symm.contMDiff,
    by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph, he] using e.contMDiff⟩

/-- The disc bundle of the core. -/
def coreDisc (r : ℝ) : TopologicalSpace.Opens CoreColumn :=
  ⟨{x | ‖x.val.1.val‖ < r},
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
      continuous_const⟩

/-- The decorated neighbourhood map from the disc bundle of the core. -/
def decoratedNeighborhoodMap (x : coreDisc nativeNeighborhood.radius) : _root_.Center.Native.closedCenter.Space 0 :=
  nativeNeighborhood.j ⟨coreIncidenceMap x.val,x.property⟩

theorem decoratedNeighborhoodMap_spec : IsOpenEmbedding decoratedNeighborhoodMap ∧
    Hol (restrictComplexAtlas coreColumnAtlas (coreDisc nativeNeighborhood.radius)).charts nativeNeighborhood.atlas.charts
      decoratedNeighborhoodMap := by
  let g : coreDisc nativeNeighborhood.radius → openDisc false nativeNeighborhood.radius :=
    fun x => ⟨coreIncidenceMap x.val, x.property⟩
  have hg : IsOpenEmbedding g :=
    Topology.IsOpenEmbedding.of_comp _ (openDisc false nativeNeighborhood.radius).isOpen.isOpenEmbedding_subtypeVal
      (coreColumnHomeo.isOpenEmbedding.comp (coreDisc nativeNeighborhood.radius).isOpen.isOpenEmbedding_subtypeVal)
  have hgh : Hol (restrictComplexAtlas coreColumnAtlas (coreDisc nativeNeighborhood.radius)).charts
      (openDiscAtlas false nativeNeighborhood.radius).charts g := by
    let := coreColumnAtlas.charts
    have := coreColumnAtlas.manifold
    let := columnAtlas.charts
    have := columnAtlas.manifold
    exact (ComplexManifold.holomorphic_into_open_iff _ _).2
      ((coreIncidenceIso.property.1.1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 coreIncidenceIso.val).comp
        contMDiff_subtype_val)
  exact ⟨nativeNeighborhood.embedding.comp hg, hol_comp _ _ _ (g := nativeNeighborhood.j) hgh nativeNeighborhood.holomorphic⟩

theorem coreHilbertSchmidt_norm (A : Module.End ℂ CoreSpinor) :
    ‖A‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (coreMatrix A i j) := by
  show ‖coreMatrix A‖ ^ 2 = _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Complex.sq_norm]

theorem coreNode_norm (A : CoreNode) : ‖(coreNodeMap A).val‖ = ‖A.val‖ := rfl

/-- The height of the core node. -/
def coreHeight (A : CoreNode) : ℂ := coreMatrix A.val 0 0 * coreMatrix A.val 1 1

theorem decoratedHeight_square (x : coreDisc nativeNeighborhood.radius) :
    markedCuspCoordinate (FixedCarrier.selectedAnalyticCenterData.centerProjection (decoratedNeighborhoodMap x)) =
      coreHeight x.val.val.1 :=
  ((nativeChartRadius selectedComparison selectedSheet selectedCapRadius.val selectedCapRadius.property.1
    selectedCapRadius.property.2).property.2.2.1 ⟨coreIncidenceMap x.val, openDisc_sub_capSheet selectedComparison
      selectedSheet selectedRadius.val selectedRadius.property.2 ⟨coreIncidenceMap x.val, x.property⟩⟩
      (le_of_lt x.property)).2

/-- The annulus of the core node. -/
def coreAnnulus : TopologicalSpace.Opens CoreNode := ⟨{A | nativeRadii.a < ‖A.val‖ ∧ ‖A.val‖ < nativeRadii.b},
  (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).inter
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)⟩

/-- The decorated attaching map of the core annulus. -/
def decoratedAttachingMap (A : coreAnnulus) : _root_.Center.Native.closedCenter.Space 0 :=
  attachingMap nativeNeighborhood nativeRadii ⟨coreNodeMap A.val,A.property⟩

theorem decoratedAnnulus_square (A : coreAnnulus) :
    decoratedAttachingMap A = attachingMap nativeNeighborhood nativeRadii ⟨coreNodeMap A.val,A.property⟩ := rfl

/-- The integral core inside its complexification. -/
def integralCoreEmbedding : U_V →ₗ[ℤ] CoreSpinor :=
  { toFun := fun v => v ⊗ₜ[ℤ] (1:ℂ),
    map_add' := fun v w => TensorProduct.add_tmul v w 1,
    map_smul' := fun m v => (TensorProduct.smul_tmul' m v 1).symm }

/-- The integer lattice of the core: integral coordinates. -/
def coreIntegerLattice : Submodule ℤ CoreSpinor where
  carrier := {s | ∃ z : Fin 2 → ℤ, coreCoordinates s = fun i => (z i : ℂ)}
  zero_mem' := ⟨0, by rw [map_zero]; funext i; simp⟩
  add_mem' := by
    rintro a b ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z + w, by rw [map_add, hz, hw]; funext i; simp⟩
  smul_mem' := by
    rintro m a ⟨z, hz⟩
    refine ⟨m • z, ?_⟩
    rw [map_zsmul, hz]; funext i; simp

theorem integralCore_coordinates (v : U_V) : coreCoordinates (integralCoreEmbedding v) = fun i => ((basisV.repr v i : ℤ) : ℂ) := by
  funext i
  show coreCoordinates (v ⊗ₜ[ℤ] (1:ℂ)) i = _
  rw [coreCoordinates_tmul, mul_one]

/-- The integral core in the integer lattice. -/
def coreIntegralMap : U_V →ₗ[ℤ] coreIntegerLattice where
  toFun v := ⟨integralCoreEmbedding v, ⟨fun i => basisV.repr v i, integralCore_coordinates v⟩⟩
  map_add' v w := Subtype.ext (map_add integralCoreEmbedding v w)
  map_smul' m v := Subtype.ext (map_smul integralCoreEmbedding m v)

theorem coreIntegralMap_val (v : U_V) : (coreIntegralMap v).val = integralCoreEmbedding v := rfl

theorem coreIntegralMap_bijective : Function.Bijective coreIntegralMap := by
  constructor
  · intro v w h
    have h1 : coreCoordinates (integralCoreEmbedding v) = coreCoordinates (integralCoreEmbedding w) := by
      rw [← coreIntegralMap_val, ← coreIntegralMap_val, h]
    rw [integralCore_coordinates, integralCore_coordinates] at h1
    apply basisV.repr.injective
    ext i
    exact_mod_cast congrFun h1 i
  · intro s
    obtain ⟨z, hz⟩ := s.property
    refine ⟨basisV.equivFun.symm z, Subtype.ext (coreCoordinates.injective ?_)⟩
    rw [coreIntegralMap_val, integralCore_coordinates, hz]
    funext i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The integral core is the integer lattice. -/
def coreIntegralIso : U_V ≃ₗ[ℤ] coreIntegerLattice := LinearEquiv.ofBijective coreIntegralMap coreIntegralMap_bijective

theorem coreIntegralIso_value (v : U_V) : (coreIntegralIso v).val = integralCoreEmbedding v := rfl

theorem coreIntegralIso_basis (i : Fin 2) : (coreIntegralIso (basisV i)).val = coreBasis i := by
  rw [coreIntegralIso_value, coreBasis_tmul]; rfl

/-- The real structure of the core. -/
abbrev coreRealModule : Module ℝ CoreSpinor := Module.compHom CoreSpinor (algebraMap ℝ ℂ)

attribute [instance] coreRealModule

theorem coreReal_smul (r : ℝ) (s : CoreSpinor) : r • s = (r : ℂ) • s := rfl

/-- The real plane of the core: real coordinates. -/
def coreRealPlane : Submodule ℝ CoreSpinor where
  carrier := {s | ∀ i, (coreCoordinates s i).im = 0}
  zero_mem' := fun i => by simp
  add_mem' := fun ha hb i => by simp [ha i, hb i]
  smul_mem' := fun r s hs i => by
    rw [coreReal_smul, map_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, hs i]
    simp

/-- The integral core in the real plane. -/
def integralRealEmbedding (v : U_V) : coreRealPlane :=
  ⟨integralCoreEmbedding v,fun i => by simp [integralCore_coordinates]⟩

theorem coreIntegral_discrete : DiscreteTopology (range integralRealEmbedding) ∧
    Submodule.span ℝ (range integralCoreEmbedding) = coreRealPlane := by
  refine ⟨?_, ?_⟩
  · refine DiscreteTopology.of_forall_le_dist one_pos fun x y hxy => ?_
    obtain ⟨_, ⟨v, rfl⟩⟩ := x
    obtain ⟨_, ⟨w, rfl⟩⟩ := y
    have hvw : v ≠ w := fun h => hxy (by subst h; rfl)
    obtain ⟨i, hi⟩ : ∃ i, basisV.repr v i ≠ basisV.repr w i := by
      by_contra hc; push Not at hc
      exact hvw (basisV.repr.injective (Finsupp.ext hc))
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm]
    show (1:ℝ) ≤ ‖integralCoreEmbedding v - integralCoreEmbedding w‖
    have hn : ‖integralCoreEmbedding v - integralCoreEmbedding w‖ =
        ‖coreEuclidean (integralCoreEmbedding v - integralCoreEmbedding w)‖ := rfl
    rw [hn]
    have hc : ‖(coreEuclidean (integralCoreEmbedding v - integralCoreEmbedding w)) i‖ ≤
        ‖coreEuclidean (integralCoreEmbedding v - integralCoreEmbedding w)‖ := PiLp.norm_apply_le _ i
    refine le_trans ?_ hc
    have he : (coreEuclidean (integralCoreEmbedding v - integralCoreEmbedding w)) i =
        ((basisV.repr v i - basisV.repr w i : ℤ) : ℂ) := by
      show coreCoordinates (integralCoreEmbedding v - integralCoreEmbedding w) i = _
      rw [map_sub, Pi.sub_apply, integralCore_coordinates, integralCore_coordinates]
      push_cast; ring
    rw [he, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact (integralRealEmbedding v).property
    · intro s hs
      have hsum : s = ∑ i, ((coreCoordinates s i).re : ℝ) • integralCoreEmbedding (basisV i) := by
        apply coreCoordinates.injective
        funext j
        rw [map_sum, Finset.sum_apply]
        simp only [coreReal_smul, map_smul, Pi.smul_apply, integralCore_coordinates, Module.Basis.repr_self,
          Finsupp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Int.cast_one, mul_one]
          exact Complex.ext (by simp) (by simp [hs j])
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨basisV i, rfl⟩)

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge

section NativeLocalSystems

set_option warn.classDefReducibility false

open _root_.ComplexGeometry ComplexGeometry.Conifold _root_.Center.Native _root_.Center.Native.ProjectorExchangeCore
open _root_.PrincipalCoverLocalSystem CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

/-- The action of the triangle group on the core `U_V` as linear automorphisms. -/
def nativeCoreRepresentation : _root_.Center.Native.Γ →* (U_V ≃ₗ[ℤ] U_V) where
  toFun g := LinearMap.GeneralLinearGroup.toLinearEquiv (actionV g)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- The action of the triangle group on the core `U_V`. -/
abbrev nativeCoreAction : DistribMulAction _root_.Center.Native.Γ U_V := representationAction nativeCoreRepresentation
attribute [instance] nativeCoreAction

/-- The action of the triangle group on the hyperplane `V₀`. -/
def nativeV0Action : DistribMulAction _root_.Center.Native.Γ V0 where
  smul g x := ⟨(_root_.Center.Native.cohomologyRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec x.val,V0_invariant g x.val x.property⟩
  one_smul x := Subtype.ext (show (_root_.Center.Native.cohomologyRep 1 : Matrix (Fin 4) (Fin 4) ℤ).mulVec x.val = x.val by simp)
  mul_smul g h x := Subtype.ext (show (_root_.Center.Native.cohomologyRep (g * h) : Matrix (Fin 4) (Fin 4) ℤ).mulVec x.val =
    (_root_.Center.Native.cohomologyRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec ((_root_.Center.Native.cohomologyRep h : Matrix (Fin 4) (Fin 4) ℤ).mulVec x.val) by simp [Matrix.mulVec_mulVec])
  smul_zero g := Subtype.ext (show (_root_.Center.Native.cohomologyRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec 0 = 0 by simp)
  smul_add g x y := Subtype.ext (show (_root_.Center.Native.cohomologyRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec (x.val + y.val) =
    (_root_.Center.Native.cohomologyRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec x.val + (_root_.Center.Native.cohomologyRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec y.val by simp [Matrix.mulVec_add])
attribute [instance] nativeV0Action

theorem nativeGammaInvariant : ∀ g : _root_.Center.Native.Γ, ∀ x ∈ gammaInV0.toAddSubgroup, g • x ∈ gammaInV0.toAddSubgroup :=
  fun g x hx => gammaLine_invariant g x.val hx

/-- The action of the triangle group on the line `ℤγ` inside `V₀`. -/
abbrev nativeGammaAction : DistribMulAction _root_.Center.Native.Γ gammaInV0 := subgroupAction gammaInV0.toAddSubgroup nativeGammaInvariant
attribute [instance] nativeGammaAction

/-- The inclusion of the local system of `ℤγ` into that of `V₀`. -/
def nativeFlagInclusion : associatedSheaf (M := gammaInV0) regularMkOpen isQuotientCoveringMap_regularMkOpen ⟶
    associatedSheaf (M := V0) regularMkOpen isQuotientCoveringMap_regularMkOpen :=
  subgroupInclusion regularMkOpen isQuotientCoveringMap_regularMkOpen gammaInV0.toAddSubgroup nativeGammaInvariant

theorem nativeFlagInclusion_value (U : Opens regularOpen)
    (s : equivariantSections (M := gammaInV0) regularMkOpen isQuotientCoveringMap_regularMkOpen U)
    (e : LiftedOpen regularMkOpen U) : ((nativeFlagInclusion.hom.app (op U) s).val e) = (s.val e).val :=
  subgroupInclusion_value regularMkOpen isQuotientCoveringMap_regularMkOpen gammaInV0.toAddSubgroup
    nativeGammaInvariant U s e

set_option linter.defProp false in
/-- The core `U_V` is free. -/
def nativeCoreFree : Module.Free ℤ U_V := Module.Free.of_basis basisV
set_option linter.defProp false in
/-- The core `U_V` is finite. -/
def nativeCoreFinite : Module.Finite ℤ U_V := Module.Finite.of_basis basisV
attribute [instance] nativeCoreFree nativeCoreFinite

/-- The local system of the core `U_V`. -/
abbrev nativeCoreSheaf := representationSheaf regularMkOpen isQuotientCoveringMap_regularMkOpen nativeCoreRepresentation

theorem qV_equivariant (g : _root_.Center.Native.Γ) (x : V0) : qV.toAddMonoidHom (g • x) = g • qV.toAddMonoidHom x :=
  (actionV_quotient g x).symm

/-- The quotient map from the local system of `V₀` to the core local system. -/
def nativeQuotientHom : associatedSheaf (M := V0) regularMkOpen isQuotientCoveringMap_regularMkOpen ⟶ nativeCoreSheaf :=
  coefficientHom regularMkOpen isQuotientCoveringMap_regularMkOpen qV.toAddMonoidHom (qV_equivariant)

/-- The identification of the quotient `V₀/ℤγ` of groups with the core `U_V`. -/
def quotientCoreEquiv : V0 ⧸ gammaInV0.toAddSubgroup ≃+ U_V := AddEquiv.refl _

theorem quotientCoreEquiv_equivariant :
    letI := quotientAction gammaInV0.toAddSubgroup nativeGammaInvariant
    ∀ g : _root_.Center.Native.Γ, ∀ m : V0 ⧸ gammaInV0.toAddSubgroup,
      quotientCoreEquiv (g • m) = g • quotientCoreEquiv m := by
  let := quotientAction gammaInV0.toAddSubgroup nativeGammaInvariant
  intro g m
  induction m using QuotientAddGroup.induction_on with
  | H x => exact qV_equivariant g x

/-- The cokernel of the flag inclusion is the core local system. -/
def nativeQuotientIso : cokernel nativeFlagInclusion ≅ nativeCoreSheaf :=
  letI := quotientAction gammaInV0.toAddSubgroup nativeGammaInvariant
  associatedQuotientIso regularMkOpen isQuotientCoveringMap_regularMkOpen gammaInV0.toAddSubgroup nativeGammaInvariant ≪≫
    coefficientIso regularMkOpen isQuotientCoveringMap_regularMkOpen quotientCoreEquiv quotientCoreEquiv_equivariant

theorem nativeQuotientHom_value (U : Opens regularOpen)
    (s : equivariantSections (M := V0) regularMkOpen isQuotientCoveringMap_regularMkOpen U)
    (e : LiftedOpen regularMkOpen U) : ((nativeQuotientHom.hom.app (op U) s).val e) = qV (s.val e) :=
  coefficientHom_apply regularMkOpen isQuotientCoveringMap_regularMkOpen qV.toAddMonoidHom qV_equivariant U s e

theorem nativeQuotientIso_square : cokernel.π nativeFlagInclusion ≫ nativeQuotientIso.hom = nativeQuotientHom := by
  let := quotientAction gammaInV0.toAddSubgroup nativeGammaInvariant
  have h := associatedQuotientIso_square regularMkOpen isQuotientCoveringMap_regularMkOpen gammaInV0.toAddSubgroup
    nativeGammaInvariant
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun f => f ≫ (coefficientIso regularMkOpen isQuotientCoveringMap_regularMkOpen quotientCoreEquiv
    quotientCoreEquiv_equivariant).hom) h).trans ?_
  apply ObjectProperty.hom_ext
  ext U s
  apply Subtype.ext
  refine LocallyConstant.ext fun e => ?_
  exact (nativeQuotientHom_value (unop U) s e).symm

/-- The reference identification of a stalk of the core local system at a lift. -/
def nativeReference {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) : nativeCoreSheaf.presheaf.stalk b ≅ AddCommGrpCat.of U_V :=
  evaluationAtFiberLift regularMkOpen isQuotientCoveringMap_regularMkOpen e

theorem nativeReference_quotientGerm {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) (U : Opens regularOpen) (hb : b ∈ U)
    (s : equivariantSections (M := V0) regularMkOpen isQuotientCoveringMap_regularMkOpen U) :
    (nativeReference e).hom (nativeCoreSheaf.presheaf.germ U b hb (nativeQuotientHom.hom.app (op U) s)) =
      qV (s.val ⟨e.val,fiberLift_mem regularMkOpen e U hb⟩) :=
  (evaluationAtFiberLift_germ regularMkOpen isQuotientCoveringMap_regularMkOpen e U hb _).trans
    (nativeQuotientHom_value U s _)

/-- The monodromy of the core local system along a loop. -/
def nativeTransport {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) (δ : FundamentalGroup regularOpen b) :
    nativeCoreSheaf.presheaf.stalk b ≅ nativeCoreSheaf.presheaf.stalk b :=
  associatedLoopTransport regularMkOpen isQuotientCoveringMap_regularMkOpen e δ

theorem nativeTransport_value {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) (δ : FundamentalGroup regularOpen b) (v : U_V) :
    (nativeReference e).hom ((nativeTransport e δ).hom ((nativeReference e).inv v)) =
      (actionV (deckMonodromyHom isQuotientCoveringMap_regularMkOpen e δ) : Module.End ℤ U_V) v :=
  associatedLoopTransport_value regularMkOpen isQuotientCoveringMap_regularMkOpen e δ v

theorem core_g3_u : g3 (basisV 0) = -basisV 0-basisV 1 := by
  apply basisV.repr.injective
  ext i
  have h := congrFun₂ native_matrices.1 i 0
  rw [LinearMap.toMatrix_apply] at h
  rw [h]
  fin_cases i <;> simp

theorem core_g3_w : g3 (basisV 1) = basisV 0 := by
  apply basisV.repr.injective
  ext i
  have h := congrFun₂ native_matrices.1 i 1
  rw [LinearMap.toMatrix_apply] at h
  rw [h]
  fin_cases i <;> simp

theorem core_g4_u : g4 (basisV 0) = basisV 1 := by
  apply basisV.repr.injective
  ext i
  have h := congrFun₂ native_matrices.2.1 i 0
  rw [LinearMap.toMatrix_apply] at h
  rw [h]
  fin_cases i <;> simp

theorem core_g4_w : g4 (basisV 1) = -basisV 0 := by
  apply basisV.repr.injective
  ext i
  have h := congrFun₂ native_matrices.2.1 i 1
  rw [LinearMap.toMatrix_apply] at h
  rw [h]
  fin_cases i <;> simp

/-- The local system of integral rows (the dual of the core). -/
abbrev nativeRowSheaf := representationSheaf regularMkOpen isQuotientCoveringMap_regularMkOpen (dualRepresentation nativeCoreRepresentation)
/-- The local system of complex rows. -/
abbrev nativeComplexRowSheaf := representationSheaf regularMkOpen isQuotientCoveringMap_regularMkOpen
  (complexDualRepresentation (complexifiedRepresentation nativeCoreRepresentation))

/-- Extension of scalars of integral rows to complex rows. -/
def nativeRowExtension : tensorSheaf nativeRowSheaf (TopCat.ConstantSheaf.sheaf (TopCat.of regularOpen) (AddCommGrpCat.of ℂ)) ≅ nativeComplexRowSheaf :=
  dualScalarSheafIso regularMkOpen isQuotientCoveringMap_regularMkOpen nativeCoreRepresentation

theorem nativeRowExtension_value (U : Opens regularOpen) (l : nativeRowSheaf.presheaf.obj (op U))
    (z : (TopCat.ConstantSheaf.sheaf (TopCat.of regularOpen) (AddCommGrpCat.of ℂ)).presheaf.obj (op U)) (e : LiftedOpen regularMkOpen U) :
    (((nativeRowExtension.hom.hom.app (op U) (tensorSection _ _ U l z)).val e)) =
      coreDualExtension (l.val e ⊗ₜ[ℤ] TopCat.ConstantSheaf.sectionValue (X := TopCat.of regularOpen) (A := AddCommGrpCat.of ℂ) U z ⟨regularMkOpen e.val,e.property⟩) :=
  dualScalarSheafIso_value regularMkOpen isQuotientCoveringMap_regularMkOpen nativeCoreRepresentation U l z e

theorem nativeRowTransport_value {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) (δ : FundamentalGroup regularOpen b)
    (l : Module.Dual ℂ CoreSpinor) (s : CoreSpinor) :
    complexDualRepresentation (complexifiedRepresentation nativeCoreRepresentation)
      (deckMonodromyHom isQuotientCoveringMap_regularMkOpen e δ) l s =
      l ((complexifiedRepresentation nativeCoreRepresentation (deckMonodromyHom isQuotientCoveringMap_regularMkOpen e δ)).symm s) :=
  complexDualRepresentation_value _ _ l s

end NativeLocalSystems

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold _root_.Center.Native _root_.Center.Native.ProjectorExchangeCore
open _root_.PrincipalCoverLocalSystem CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

section NativeComparisons

set_option warn.classDefReducibility false

/-- The comparison of the integral core local system with itself. -/
def nativeIntegralComparison : nativeCoreSheaf ≅ nativeCoreSheaf := Iso.refl _

theorem nativeIntegralComparison_value (U : Opens regularOpen) (s : nativeCoreSheaf.presheaf.obj (op U)) :
    nativeIntegralComparison.hom.hom.app (op U) s = s := rfl

/-- The local system of the complexified core. -/
abbrev nativeComplexSheaf := representationSheaf regularMkOpen isQuotientCoveringMap_regularMkOpen (complexifiedRepresentation nativeCoreRepresentation)

/-- The comparison of the complexified core local system with itself. -/
def nativeComplexComparison : nativeComplexSheaf ≅ nativeComplexSheaf := Iso.refl _

/-- The reference comparison of the complexified core. -/
def nativeReferenceComplexComparison : CoreSpinor ≃ₗ[ℂ] CoreSpinor := LinearEquiv.refl ℂ _

theorem nativeComplexComparison_value (U : Opens regularOpen) (s : nativeComplexSheaf.presheaf.obj (op U)) :
    nativeComplexComparison.hom.hom.app (op U) s = s := rfl

theorem nativeComplexComparison_basis (i : Fin 2) : nativeReferenceComplexComparison (coreBasis i) = coreBasis i := rfl

/-- The comparison of the complex row local system with itself. -/
def nativeDualComparison : nativeComplexRowSheaf ≅ nativeComplexRowSheaf := Iso.refl _

/-- The reference comparison of complex rows. -/
def nativeReferenceDualComparison : Module.Dual ℂ CoreSpinor ≃ₗ[ℂ] Module.Dual ℂ CoreSpinor := LinearEquiv.refl ℂ _

theorem nativeDualComparison_value (U : Opens regularOpen) (s : nativeComplexRowSheaf.presheaf.obj (op U)) :
    nativeDualComparison.hom.hom.app (op U) s = s := rfl

theorem nativeDualComparison_basis (i : Fin 2) : nativeReferenceDualComparison (coreBasis.dualBasis i) = coreBasis.dualBasis i := rfl

/-- The reference comparison of the integral core. -/
def nativeReferenceComparison : U_V ≃ₗ[ℤ] U_V := LinearEquiv.refl ℤ _

theorem nativeIntegralComparison_stalk {b : regularOpen} :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat b).map nativeIntegralComparison.hom.hom = 𝟙 _ :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat b).map_id nativeCoreSheaf.presheaf

theorem nativeReferenceComparison_square {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) (s : nativeCoreSheaf.presheaf.stalk b) :
    (nativeReference e).hom (((TopCat.Presheaf.stalkFunctor AddCommGrpCat b).map nativeIntegralComparison.hom.hom) s) =
      nativeReferenceComparison ((nativeReference e).hom s) := by
  rw [nativeIntegralComparison_stalk]
  rfl

theorem nativeComparison_transport {b : regularOpen} (e : regularMkOpen ⁻¹' {b}) (δ : FundamentalGroup regularOpen b) :
    nativeIntegralComparison.hom.hom ≫ nativeIntegralComparison.hom.hom = nativeIntegralComparison.hom.hom ∧
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat b).map nativeIntegralComparison.hom.hom) ≫ (nativeTransport e δ).hom =
      (nativeTransport e δ).hom ≫ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat b).map nativeIntegralComparison.hom.hom) := by
  refine ⟨Category.comp_id _, ?_⟩
  rw [nativeIntegralComparison_stalk]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem core_apply_basis (f : Module.End ℤ U_V) (j : Fin 2) :
    f (basisV j) = ∑ i, LinearMap.toMatrix basisV basisV f i j • basisV i := by
  conv_lhs => rw [← Matrix.toLin_toMatrix basisV basisV f]
  rw [Matrix.toLin_self]

theorem core_P_basis : P (basisV 0) = basisV 0 ∧ P (basisV 1) = 0 := by
  constructor <;> rw [core_apply_basis, Fin.sum_univ_two, native_pair_matrices.1] <;> simp

theorem core_n_basis : n (basisV 0) = 0 ∧ n (basisV 1) = basisV 0 := by
  constructor <;> rw [core_apply_basis, Fin.sum_univ_two, native_pair_matrices.2.2] <;> simp

theorem core_decompose (x : U_V) : x = basisV.repr x 0 • basisV 0 + basisV.repr x 1 • basisV 1 := by
  conv_lhs => rw [← basisV.sum_repr x]
  rw [Fin.sum_univ_two]

theorem core_P_apply (x : U_V) : P x = basisV.repr x 0 • basisV 0 := by
  conv_lhs => rw [core_decompose x]
  rw [map_add, map_smul, map_smul, core_P_basis.1, core_P_basis.2, smul_zero, add_zero]

theorem core_n_apply (x : U_V) : n x = basisV.repr x 1 • basisV 0 := by
  conv_lhs => rw [core_decompose x]
  rw [map_add, map_smul, map_smul, core_n_basis.1, core_n_basis.2, smul_zero, zero_add]

theorem core_smul_basis_eq_zero (i : Fin 2) (a : ℤ) (h : a • basisV i = 0) : a = 0 := by
  have := congrArg (fun x => basisV.repr x i) h
  simpa using this

theorem core_mem_span (i j : Fin 2) (hij : i ≠ j) (x : U_V) (hx : basisV.repr x i = 0) :
    x ∈ Submodule.span ℤ {basisV j} := by
  have h := core_decompose x
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.isValue] at hx
    rw [h, hx, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · simp only [Fin.mk_one, Fin.isValue] at hx
    rw [h, hx, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact absurd rfl hij

theorem core_repr_span (i j : Fin 2) (hij : i ≠ j) (x : U_V) (hx : x ∈ Submodule.span ℤ {basisV j}) :
    basisV.repr x i = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp [hij.symm]

theorem core_quotient_primitive (i j : Fin 2) (hij : i ≠ j) :
    NoZeroSMulDivisors ℤ (U_V ⧸ Submodule.span ℤ {basisV j}) := by
  let f : U_V →ₗ[ℤ] ℤ := basisV.coord i
  have hker : LinearMap.ker f = Submodule.span ℤ {basisV j} := by
    ext x
    exact ⟨fun hx => core_mem_span i j hij x hx, fun hx => core_repr_span i j hij x hx⟩
  rw [← hker]
  let g := (LinearMap.ker f).liftQ f le_rfl
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  exact Function.Injective.noZeroSMulDivisors g hg (map_zero g) (map_smul g)

theorem nativePrimitiveLines_preserved :
    (LinearMap.range P).map nativeReferenceComparison.toLinearMap = LinearMap.range P ∧
    (LinearMap.ker P).map nativeReferenceComparison.toLinearMap = LinearMap.ker P ∧
    (LinearMap.range n).map nativeReferenceComparison.toLinearMap = LinearMap.range n ∧
    (LinearMap.ker n).map nativeReferenceComparison.toLinearMap = LinearMap.ker n ∧
    LinearMap.range P = Submodule.span ℤ {basisV 0} ∧
    LinearMap.ker P = Submodule.span ℤ {basisV 1} ∧
    LinearMap.range n = Submodule.span ℤ {basisV 0} ∧
    LinearMap.ker n = Submodule.span ℤ {basisV 0} ∧
    IsCompl (Submodule.span ℤ {basisV 0}) (Submodule.span ℤ {basisV 1}) ∧
    NoZeroSMulDivisors ℤ (U_V ⧸ Submodule.span ℤ {basisV 0}) ∧ NoZeroSMulDivisors ℤ (U_V ⧸ Submodule.span ℤ {basisV 1}) := by
  have hid : nativeReferenceComparison.toLinearMap = LinearMap.id := rfl
  refine ⟨by rw [hid, Submodule.map_id], by rw [hid, Submodule.map_id], by rw [hid, Submodule.map_id],
    by rw [hid, Submodule.map_id], ?_, ?_, ?_, ?_, _root_.ProjectorExchange.isCompl_span_basis_fin_two basisV,
    core_quotient_primitive 1 0 (by decide), core_quotient_primitive 0 1 (by decide)⟩
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [core_P_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨basisV 0, core_P_basis.1⟩
  · ext x
    rw [LinearMap.mem_ker, core_P_apply]
    constructor
    · intro h
      exact core_mem_span 0 1 (by decide) x (core_smul_basis_eq_zero 0 _ h)
    · intro h
      rw [core_repr_span 0 1 (by decide) x h, zero_smul]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [core_n_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨basisV 1, core_n_basis.2⟩
  · ext x
    rw [LinearMap.mem_ker, core_n_apply]
    constructor
    · intro h
      exact core_mem_span 1 0 (by decide) x (core_smul_basis_eq_zero 0 _ h)
    · intro h
      rw [core_repr_span 1 0 (by decide) x h, zero_smul]

/-- The orientation pairing in the basis `ū, w̄`. -/
def nativeOrientationValue (u v : U_V) : ℤ := basisV.repr u 0 * basisV.repr v 1 - basisV.repr u 1 * basisV.repr v 0

theorem nativeOrientation_preserved :
    (nativeReferenceComparison (basisV 0),nativeReferenceComparison (basisV 1),
      nativeOrientationValue (nativeReferenceComparison (basisV 0)) (nativeReferenceComparison (basisV 1))) =
      (basisV 0,basisV 1,nativeOrientationValue (basisV 0) (basisV 1)) := rfl

theorem nativeSelectedOperators_square (T : Module.End ℤ U_V) (_hT : T ∈ ({P,F,n} : Set (Module.End ℤ U_V))) :
    nativeReferenceComparison.toLinearMap ∘ₗ T = T ∘ₗ nativeReferenceComparison.toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- The complexification of an integral endomorphism of the core. -/
def coreEndComplexification (A : Module.End ℤ U_V) : Module.End ℂ CoreSpinor :=
  coreMatrix.symm ((LinearMap.toMatrix basisV basisV A).map (Int.castRingHom ℂ))

/-- The coordinates `(a, b, c, d) ↦ [[a+b, c-d], [c+d, a-b]]` of `2 × 2` matrices. -/
def idDiagonalExchangeEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := idDiagonalExchange ℂ (q 0) (q 1) (q 2) (q 3)
  invFun A := ![(A 0 0+A 1 1)/2,(A 0 0-A 1 1)/2,(A 0 1+A 1 0)/2,(A 1 0-A 0 1)/2]
  map_add' q r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange] <;> ring
  map_smul' z q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange] <;> ring
  left_inv q := by
    funext i
    fin_cases i <;> simp [idDiagonalExchange]
  right_inv A := (idDiagonalExchange_coordinates ℂ two_ne_zero A).1

/-- The coordinates of complex endomorphisms of the core. -/
def coreCoordinateMap : (Fin 4 → ℂ) ≃ₗ[ℂ] Module.End ℂ CoreSpinor := idDiagonalExchangeEquiv.trans coreMatrix.symm

theorem coreMatrix_complexification (A : Module.End ℤ U_V) :
    coreMatrix (coreEndComplexification A) = (LinearMap.toMatrix basisV basisV A).map (Int.castRingHom ℂ) :=
  coreMatrix.apply_symm_apply _

theorem coreMatrix_mul (A B : Module.End ℂ CoreSpinor) : coreMatrix (A * B) = coreMatrix A * coreMatrix B :=
  LinearMap.toMatrix_mul coreBasis A B

theorem coreMatrix_one : coreMatrix (1 : Module.End ℂ CoreSpinor) = 1 := LinearMap.toMatrix_one coreBasis

theorem coreCoordinateMap_formula (q : Fin 4 → ℂ) :
    coreCoordinateMap q = q 0 • (1 : Module.End ℂ CoreSpinor) +
      q 1 • (2*coreEndComplexification P-1) + q 2 • coreEndComplexification F +
      q 3 • (coreEndComplexification F * (2*coreEndComplexification P-1)) ∧
    coreMatrix (coreCoordinateMap q) = idDiagonalExchange ℂ (q 0) (q 1) (q 2) (q 3) ∧
    LinearMap.det (coreCoordinateMap q) = q 0^2-q 1^2-q 2^2+q 3^2 := by
  have hm : coreMatrix (coreCoordinateMap q) = idDiagonalExchange ℂ (q 0) (q 1) (q 2) (q 3) :=
    coreMatrix.apply_symm_apply _
  refine ⟨?_, hm, ?_⟩
  · apply coreMatrix.injective
    have h2 : coreMatrix (2 : Module.End ℂ CoreSpinor) = 1 + 1 := by
      rw [show (2 : Module.End ℂ CoreSpinor) = 1 + 1 from one_add_one_eq_two.symm, map_add, coreMatrix_one]
    rw [hm]
    simp only [map_add, map_smul, map_sub, coreMatrix_mul, coreMatrix_one, h2, coreMatrix_complexification,
      native_pair_matrices.1, native_pair_matrices.2.1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [← coreMatrix_det, hm, det_idDiagonalExchange]

theorem coreCoordinateMap_inverse (A : Module.End ℂ CoreSpinor) :
    coreCoordinateMap.symm A = ![(coreMatrix A 0 0+coreMatrix A 1 1)/2,
      (coreMatrix A 0 0-coreMatrix A 1 1)/2,(coreMatrix A 0 1+coreMatrix A 1 0)/2,(coreMatrix A 1 0-coreMatrix A 0 1)/2] :=
  rfl

theorem nativeDeterminantCoordinates_preserved (q : Fin 4 → ℂ) :
    nativeReferenceComplexComparison.toLinearMap ∘ₗ coreCoordinateMap q ∘ₗ nativeReferenceComplexComparison.symm.toLinearMap = coreCoordinateMap q :=
  LinearMap.ext fun _ => rfl

theorem coreComparison_equivariant (g : _root_.Center.Native.Γ) (v : U_V) :
    (LinearEquiv.refl ℤ U_V) ((actionV g : Module.End ℤ U_V) v) =
      (actionV g : Module.End ℤ U_V) ((LinearEquiv.refl ℤ U_V) v) := rfl

/-- The reference comparison of integral rows. -/
def nativeIntegralRowComparison : Module.Dual ℤ U_V ≃ₗ[ℤ] Module.Dual ℤ U_V := LinearEquiv.refl ℤ _

/-- The comparison of `U_Λ` transported from the integral rows. -/
def nativeLambdaComparison : U_Lambda ≃ₗ[ℤ] U_Lambda :=
  evaluationRightEquiv.trans (nativeIntegralRowComparison.trans evaluationRightEquiv.symm)

theorem nativePairing_square (u : U_V) (v : U_Lambda) :
    evaluation (nativeReferenceComparison u) (nativeLambdaComparison v) = evaluation u v := by
  have h : nativeLambdaComparison v = v := evaluationRightEquiv.symm_apply_apply v
  rw [h]
  rfl

end NativeComparisons

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry ComplexGeometry.Conifold _root_.Center.Native _root_.Center.Native.ProjectorExchangeCore
open _root_.PrincipalCoverLocalSystem PrincipalCoverLocalSystem CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace FixedCarrier
/-- The data certifying the native conifold edge of the fixed carrier. -/
structure NativeConifoldCertificate (D : AnalyticCenterData) (b₀ : regularOpen) (e_ref : regularMkOpen ⁻¹' {b₀}) where
  selected_data : D = selectedAnalyticCenterData
  radius_positive : 0 < nativeNeighborhood.radius
  neighborhood_embedding : IsOpenEmbedding nativeNeighborhood.j
  neighborhood_holomorphic : Hol (openDiscAtlas false nativeNeighborhood.radius).charts D.atlas nativeNeighborhood.j
  selected_neighborhood (x : openDisc false nativeNeighborhood.radius) :
    nativeNeighborhood.j x = selectedAnalyticCenterData.beta (capNeighborhoodMap selectedComparison selectedSheet selectedRadius.val selectedRadius.property.1 selectedRadius.property.2 x)
  curve_embedding : IsEmbedding nativeCurve
  curve_holomorphic : Hol (inferInstance : ChartedSpace ℂ Line) D.atlas nativeCurve
  curve_value (l : Line) : nativeCurve l = nativeNeighborhood.j ⟨columnZero l,columnZero_mem_openDisc nativeNeighborhood.positive l⟩
  curve_compact : IsCompact (range nativeCurve)
  normal_section : transportedSection nativeNormalDomain nativeNormalMap nativeNormal_zero = nativeCurve
  normal_holomorphic : Bihol
    (transportedNormalAtlas nativeNeighborhood.atlas nativeNeighborhood.dimension nativeNormalDomain nativeNormalMap nativeNormal_embedding nativeNormal_hol nativeNormal_zero).charts
    tautologicalSumAtlas.charts nativeNormalIso.val
  normal_derivative (l : Line) (v : Fin 3 → ℂ) :
    letI := (restrictComplexAtlas twoChartAtlas nativeNormalDomain).charts
    letI := nativeNeighborhood.atlas.charts
    transportedNormalMap nativeNeighborhood.atlas nativeNeighborhood.dimension nativeNormalDomain nativeNormalMap nativeNormal_embedding nativeNormal_hol nativeNormal_zero l
      (Submodule.Quotient.mk (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E₃) nativeNormalMap ⟨zeroSection l,nativeNormal_zero ⟨l,rfl⟩⟩ v)) =
      normalQuotientMap l (Submodule.Quotient.mk v)
  collapse_equivalence (x y : closedCenter.Space 0) : nativeCollapse x = nativeCollapse y ↔ x = y ∨ x ∈ range nativeCurve ∧ y ∈ range nativeCurve
  node_chart (x : openDisc false nativeNeighborhood.radius) :
    (collapseNodeChart nativeNeighborhood ⟨nativeCollapse (nativeNeighborhood.j x),nativeNeighborhood.j x,⟨x,rfl⟩,rfl⟩).val = columnProjection x.val
  sheaf_representation : nativeCollapseEvaluated.ringed.presheaf = collapsePresheaf nativeNeighborhood
  analytic : ReducedAnalytic.IsReducedAnalytic nativeCollapseEvaluated
  contraction_value (x : closedCenter.Space 0) : nativeCollapseHolomorphic.map.base x = nativeCollapse x
  contraction_surjective : Surjective nativeCollapse
  contraction_proper : IsProperMap nativeCollapse
  singular : ReducedAnalytic.singularLocus nativeCollapseEvaluated = {collapsedPoint nativeNeighborhood}
  ordinary_node : ReducedAnalytic.PointedGermIso nativeCollapseEvaluated (ReducedAnalytic.evaluatedSubset quadraticHypersurface)
    (collapsedPoint nativeNeighborhood) ⟨0,by simp [quadraticHypersurface]⟩
  radii : 0 < nativeRadii.a ∧ nativeRadii.a < nativeRadii.r ∧ nativeRadii.r < nativeRadii.b ∧ nativeRadii.b < nativeNeighborhood.radius
  exterior_compact : IsCompact (compactExterior nativeNeighborhood nativeRadii)
  exterior_manifold : letI := compactExteriorCharts nativeNeighborhood nativeRadii
    IsManifold (𝓡∂ 6) ∞ (compactExterior nativeNeighborhood nativeRadii)
  exterior_boundary : letI := compactExteriorCharts nativeNeighborhood nativeRadii
    ∀ x : compactExterior nativeNeighborhood nativeRadii, (chartAt (EuclideanHalfSpace 6) x x).val 0 = 0 ↔
      ∃ y : openDisc false nativeNeighborhood.radius, incidenceNorm false y.val = nativeRadii.r ∧ nativeNeighborhood.j y = x.val
  collar (δ : ℝ) (hδ : 0 < δ) (hδR : δ < min (nativeRadii.r-nativeRadii.a) (nativeRadii.b-nativeRadii.r)) :
    letI := exteriorCollarCharts nativeNeighborhood nativeRadii δ hδ
    letI := compactExteriorCharts nativeNeighborhood nativeRadii
    IsOpenEmbedding (exteriorCollar nativeNeighborhood nativeRadii δ hδ hδR) ∧
    ContMDiff (𝓘(ℝ,RModel 5).prod (𝓡∂ 1)) (𝓡∂ 6) ∞ (exteriorCollar nativeNeighborhood nativeRadii δ hδ hδR)
  attaching (A : nodeAnnulus nativeRadii.a nativeRadii.b) :
    ((attachingIso nativeNeighborhood nativeRadii).iso.hom.base A).val = nativeNeighborhood.j ⟨incidenceInverse false A.val (nodeAnnulus_ne_zero nativeRadii.positive A),
      attaching_mem_disc nativeNeighborhood nativeRadii A⟩
  original_reconstruction : Bihol (originalAnnularAtlas nativeNeighborhood nativeRadii).charts D.atlas nativeOriginalReconstruction
  original_exterior (x : annularExterior nativeNeighborhood nativeRadii) : nativeOriginalReconstruction (annularInl false nativeNeighborhood nativeRadii x) = x.val
  original_incidence (y : openDisc false nativeRadii.b) : nativeOriginalReconstruction (annularInr false nativeNeighborhood nativeRadii y) = nativeNeighborhood.j ⟨y.val,openDisc_b_le nativeNeighborhood nativeRadii y.property⟩
  target_exterior (x : annularExterior nativeNeighborhood nativeRadii) : nativeTargetReconstruction.iso.hom.base (annularNodeInl nativeNeighborhood nativeRadii x) = nativeCollapse x.val
  target_node (A : nodeBall nativeRadii.b) : nativeTargetReconstruction.iso.hom.base (annularNodeInr nativeNeighborhood nativeRadii A) = ((collapseNodeChart nativeNeighborhood).symm ⟨A.val,nodeBall_b_le nativeNeighborhood nativeRadii A.property⟩).val
  collapse_square : nodeReconstruction nativeNeighborhood nativeRadii ∘ annularCollapse nativeNeighborhood nativeRadii = nativeCollapse ∘ nativeOriginalReconstruction
  opposite_compact : CompactSpace NativeOpposite
  opposite_hausdorff : T2Space NativeOpposite
  opposite_secondCountable : SecondCountableTopology NativeOpposite
  opposite_reconstruction : Bihol (oppositeAnnularAtlas nativeNeighborhood nativeRadii).charts (oppositeAtlas nativeNeighborhood).charts (oppositeReconstruction nativeNeighborhood nativeRadii)
  opposite_proper : IsProperMap nativeOppositeCollapse
  opposite_holomorphic (x : NativeOpposite) : nativeOppositeHolomorphic.map.base x = nativeOppositeCollapse x
  opposite_exterior (x : annularExterior nativeNeighborhood nativeRadii) : nativeOppositeCollapse (annularInl true nativeNeighborhood nativeRadii x) = nativeCollapse x.val
  opposite_incidence (y : openDisc true nativeRadii.b) : nativeOppositeCollapse (annularInr true nativeNeighborhood nativeRadii y) = ((collapseNodeChart nativeNeighborhood).symm ⟨rowProjection y.val,
      show incidenceNorm true y.val < nativeNeighborhood.radius from lt_trans y.property nativeRadii.b_ε⟩).val
  base : nativeCollapsedBase.map.base ∘ nativeCollapse = D.centerProjection
  opposite_base : nativeOppositeBase = nativeCollapsedBase.map.base ∘ nativeOppositeCollapse
  link : letI := spinorQuotientAtlas.charts; letI := linkAtlas.charts; letI := sphereProductAtlas.charts
    ∀ x : Link, linkSphereProduct.val x = quaternionLink (linkFactorization.val.symm x)
  boundary_link (row : Bool) (r : ℝ) (hr : 0 < r) :
    letI := (discBoundaryAtlas row r hr).charts; letI := linkAtlas.charts
    ∀ x : discBoundary row r, ((boundaryLink row r hr).val x).val.val = (r⁻¹ : ℂ) • (incidenceProjection row x.val).val
  spinor_basis (v : U_V) (z : ℂ) (i : Fin 2) : coreCoordinates (v ⊗ₜ[ℤ] z) i = (basisV.repr v i : ℂ)*z
  integral_embedding (v : U_V) : (coreIntegralIso v).val = v ⊗ₜ[ℤ] (1:ℂ)
  integral_discrete : DiscreteTopology (range integralRealEmbedding)
  dual (l : CoreIntegralDual) (v : U_V) (z w : ℂ) : coreDualExtension (l ⊗ₜ[ℤ] z) (v ⊗ₜ[ℤ] w) = z*w*(l v : ℂ)
  tensor (s v : CoreSpinor) (l : Module.Dual ℂ CoreSpinor) : coreTensorEvaluation (s ⊗ₜ[ℂ] l) v = l v • s
  incidence (x : coreDisc nativeNeighborhood.radius) : decoratedNeighborhoodMap x = nativeNeighborhood.j ⟨coreIncidenceMap x.val,x.property⟩
  norm_square (A : Module.End ℂ CoreSpinor) : ‖A‖^2 = ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (coreMatrix A i j)
  height_square (x : coreDisc nativeNeighborhood.radius) : markedCuspCoordinate (D.centerProjection (decoratedNeighborhoodMap x)) = coreHeight x.val.val.1
  annulus_square (A : coreAnnulus) : decoratedAttachingMap A = attachingMap nativeNeighborhood nativeRadii ⟨coreNodeMap A.val,A.property⟩
  integral_system : cokernel.π nativeFlagInclusion ≫ nativeQuotientIso.hom = nativeQuotientHom
  reference (U : Opens regularOpen) (hb : b₀ ∈ U) (s : equivariantSections (M := V0) regularMkOpen isQuotientCoveringMap_regularMkOpen U) :
    (nativeReference e_ref).hom (nativeCoreSheaf.presheaf.germ U b₀ hb (nativeQuotientHom.hom.app (op U) s)) = qV (s.val ⟨e_ref.val,fiberLift_mem regularMkOpen e_ref U hb⟩)
  transport (δ : FundamentalGroup regularOpen b₀) (v : U_V) :
    (nativeReference e_ref).hom ((nativeTransport e_ref δ).hom ((nativeReference e_ref).inv v)) =
      (actionV (deckMonodromyHom isQuotientCoveringMap_regularMkOpen e_ref δ) : Module.End ℤ U_V) v
  generators : g3 (basisV 0) = -basisV 0-basisV 1 ∧ g3 (basisV 1) = basisV 0 ∧ g4 (basisV 0) = basisV 1 ∧ g4 (basisV 1) = -basisV 0
  row (δ : FundamentalGroup regularOpen b₀) (l : Module.Dual ℂ CoreSpinor) (s : CoreSpinor) :
    complexDualRepresentation (complexifiedRepresentation nativeCoreRepresentation) (deckMonodromyHom isQuotientCoveringMap_regularMkOpen e_ref δ) l s =
      l ((complexifiedRepresentation nativeCoreRepresentation (deckMonodromyHom isQuotientCoveringMap_regularMkOpen e_ref δ)).symm s)
  comparison (U : Opens regularOpen) (s : nativeCoreSheaf.presheaf.obj (op U)) : nativeIntegralComparison.hom.hom.app (op U) s = s
  scalar_comparison (U : Opens regularOpen) (s : nativeComplexSheaf.presheaf.obj (op U)) : nativeComplexComparison.hom.hom.app (op U) s = s
  dual_comparison (U : Opens regularOpen) (s : nativeComplexRowSheaf.presheaf.obj (op U)) : nativeDualComparison.hom.hom.app (op U) s = s
  reference_marking : nativeReferenceComparison (basisV 0) = basisV 0 ∧ nativeReferenceComparison (basisV 1) = basisV 1 ∧
    nativeOrientationValue (nativeReferenceComparison (basisV 0)) (nativeReferenceComparison (basisV 1)) = nativeOrientationValue (basisV 0) (basisV 1)
  primitive_lines : (LinearMap.range P).map nativeReferenceComparison.toLinearMap = LinearMap.range P ∧
    (LinearMap.ker P).map nativeReferenceComparison.toLinearMap = LinearMap.ker P ∧
    (LinearMap.range n).map nativeReferenceComparison.toLinearMap = LinearMap.range n ∧
    (LinearMap.ker n).map nativeReferenceComparison.toLinearMap = LinearMap.ker n
  reference_operators (T : Module.End ℤ U_V) (hT : T ∈ ({P,F,n} : Set (Module.End ℤ U_V))) : nativeReferenceComparison.toLinearMap ∘ₗ T = T ∘ₗ nativeReferenceComparison.toLinearMap
  pairing_square (u : U_V) (v : U_Lambda) : evaluation (nativeReferenceComparison u) (nativeLambdaComparison v) = evaluation u v
  operators : n^2=0 ∧ P^2=P ∧ F^2=1 ∧ F*P*F=1-P ∧ gInf=1-n
  determinant (q : Fin 4 → ℂ) : coreMatrix (coreCoordinateMap q) = idDiagonalExchange ℂ (q 0) (q 1) (q 2) (q 3) ∧ LinearMap.det (coreCoordinateMap q) = q 0^2-q 1^2-q 2^2+q 3^2
  determinant_inverse (A : Module.End ℂ CoreSpinor) : coreCoordinateMap.symm A = ![(coreMatrix A 0 0+coreMatrix A 1 1)/2,(coreMatrix A 0 0-coreMatrix A 1 1)/2,(coreMatrix A 0 1+coreMatrix A 1 0)/2,(coreMatrix A 1 0-coreMatrix A 0 1)/2]
end Center.Native.Complex.ConifoldEdge
namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry ComplexGeometry.Conifold _root_.Center.Native _root_.Center.Native.ProjectorExchangeCore
open _root_.PrincipalCoverLocalSystem CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace FixedCarrier
set_option linter.defProp false in
/-- The certificate of the native conifold edge at a reference lift. -/
def nativeConifoldCertificate (b₀ : regularOpen) (e_ref : regularMkOpen ⁻¹' {b₀}) : NativeConifoldCertificate selectedAnalyticCenterData b₀ e_ref where
  selected_data := rfl
  radius_positive := nativeNeighborhood.positive
  neighborhood_embedding := nativeNeighborhood.embedding
  neighborhood_holomorphic := nativeNeighborhood.holomorphic
  selected_neighborhood _ := rfl
  curve_embedding := nativeCurve_spec.1
  curve_holomorphic := nativeCurve_spec.2.2.1
  curve_value := nativeCurve_spec.2.2.2
  curve_compact := nativeCurve_spec.2.1
  normal_section := nativeNormalSection
  normal_holomorphic := nativeNormalIso.property.1
  normal_derivative l v := transportedNormalMap_derivative nativeNeighborhood.atlas nativeNeighborhood.dimension
    nativeNormalDomain nativeNormalMap nativeNormal_embedding nativeNormal_hol nativeNormal_zero l v
  collapse_equivalence x y := (collapse_equations nativeNeighborhood x y).1
  node_chart := nativeCollapse_spec.2.2.2.2.2
  sheaf_representation := rfl
  analytic := nativeCollapse_spec.2.2.1
  contraction_value := nativeCollapse_spec.2.2.2.2.1
  contraction_surjective := nativeCollapse_spec.2.1
  contraction_proper := nativeCollapse_spec.1
  singular := nativeCollapse_spec.2.2.2.1
  ordinary_node := collapse_ordinaryNode nativeNeighborhood
  radii := ⟨nativeRadii.positive, nativeRadii.a_r, nativeRadii.r_b, nativeRadii.b_ε⟩
  exterior_compact := compactExterior_compact nativeNeighborhood nativeRadii
  exterior_manifold := (compactExterior_manifold nativeNeighborhood nativeRadii).1
  exterior_boundary := (compactExterior_manifold nativeNeighborhood nativeRadii).2.2.2
  collar δ hδ hδR := ⟨(exteriorCollar_spec nativeNeighborhood nativeRadii δ hδ hδR).1,
    (exteriorCollar_spec nativeNeighborhood nativeRadii δ hδ hδR).2.1⟩
  attaching A := attachingIso_base nativeNeighborhood nativeRadii A
  original_reconstruction := nativeOriginalReconstruction_spec.1
  original_exterior := nativeOriginalReconstruction_spec.2.1
  original_incidence := nativeOriginalReconstruction_spec.2.2
  target_exterior := nativeTargetReconstruction_spec.1
  target_node := nativeTargetReconstruction_spec.2
  collapse_square := (annularCollapse_square nativeNeighborhood nativeRadii).1
  opposite_compact := nativeOpposite_spec.1
  opposite_hausdorff := (oppositeReconstruction_spec nativeNeighborhood nativeRadii).2.2.2.1
  opposite_secondCountable := (oppositeReconstruction_spec nativeNeighborhood nativeRadii).2.2.2.2.1
  opposite_reconstruction := (oppositeReconstruction_spec nativeNeighborhood nativeRadii).1
  opposite_proper := nativeOpposite_spec.2.1
  opposite_holomorphic := nativeOpposite_spec.2.2.1
  opposite_exterior := nativeOpposite_spec.2.2.2.1
  opposite_incidence := nativeOpposite_spec.2.2.2.2
  base := nativeBase_square.1
  opposite_base := nativeBase_square.2.1
  link := linkSphereProduct.property.1
  boundary_link row r hr := (boundaryLink row r hr).property.1
  spinor_basis := coreCoordinates_tmul
  integral_embedding := coreIntegralIso_value
  integral_discrete := coreIntegral_discrete.1
  dual l v z w := coreDualExtension_tmul l z w v
  tensor s v l := coreTensorEvaluation_tmul s l v
  incidence _ := rfl
  norm_square := coreHilbertSchmidt_norm
  height_square := decoratedHeight_square
  annulus_square := decoratedAnnulus_square
  integral_system := nativeQuotientIso_square
  reference U hb s := nativeReference_quotientGerm e_ref U hb s
  transport δ v := nativeTransport_value e_ref δ v
  generators := ⟨core_g3_u, core_g3_w, core_g4_u, core_g4_w⟩
  row δ l s := nativeRowTransport_value e_ref δ l s
  comparison := nativeIntegralComparison_value
  scalar_comparison := nativeComplexComparison_value
  dual_comparison := nativeDualComparison_value
  reference_marking := ⟨rfl, rfl, rfl⟩
  primitive_lines := ⟨nativePrimitiveLines_preserved.1, nativePrimitiveLines_preserved.2.1,
    nativePrimitiveLines_preserved.2.2.1, nativePrimitiveLines_preserved.2.2.2.1⟩
  reference_operators := nativeSelectedOperators_square
  pairing_square := nativePairing_square
  operators := nativeCore_operators.2.2.2
  determinant q := (coreCoordinateMap_formula q).2
  determinant_inverse := coreCoordinateMap_inverse
end Center.Native.Complex.ConifoldEdge
