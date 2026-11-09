/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.ConifoldEdge
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.RegularLocalSystem
import Lib.LinearAlgebra.TensorProduct.RightComplexification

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

end Center.Native.Complex.ConifoldEdge
