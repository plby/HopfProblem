/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.PeriodPlane.MarkedCusp
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

private def nativeLinearRepresentation : Center.Native.Γ →* (Center.Native.E 4 ≃L[ℝ] Center.Native.E 4) where
  toFun := nativeLinearEquiv
  map_one' := by
    ext x i
    change (Center.Native.paperData.linRepReal 1).mulVec x i=x i
    rw [Center.Native.paperData.linRepReal_one,Matrix.one_mulVec]
  map_mul' := by
    intro g h
    ext x i
    change (Center.Native.paperData.linRepReal (g*h)).mulVec x i=
      (Center.Native.paperData.linRepReal g).mulVec ((Center.Native.paperData.linRepReal h).mulVec x) i
    rw [Center.Native.paperData.linRepReal_mul,Matrix.mulVec_mulVec]

private theorem nativeLinearRepresentation_lattice (g : Center.Native.Γ) (x : Center.Native.E 4) :
    x ∈ nativeFullLattice ↔ nativeLinearRepresentation g x ∈ nativeFullLattice := by
  have hforward (g : Center.Native.Γ) (x : Center.Native.E 4) (hx : x ∈ nativeFullLattice) :
      nativeLinearRepresentation g x ∈ nativeFullLattice := by
    obtain ⟨v,rfl⟩ := nativeFullLattice_mem x |>.mp hx
    apply (nativeFullLattice_mem _).mpr
    exact ⟨(Center.Native.paperData.linRep g : Matrix (Fin 4) (Fin 4) ℤ).mulVec v,
      (Center.Native.realMat_mulVec_realVec _ _).symm⟩
  constructor
  · exact hforward g x
  · intro hx
    have h := hforward g⁻¹ (nativeLinearRepresentation g x) hx
    rw [map_inv] at h
    change (nativeLinearRepresentation g).symm (nativeLinearRepresentation g x) ∈ nativeFullLattice at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

def nativeEquivariantPeriodPlane (c : ℂ) (hc : AdmissibleConstant c) :
    EquivariantPeriodPlane 2 baseAtlas realForm nativeFullLattice Center.Native.Γ := {
  family := (constructedPeriodInput c hc).periods
  representation := nativeLinearRepresentation
  lattice := nativeLinearRepresentation_lattice
  covariance := (constructedPeriodInput c hc).covariance
  proper := native_geometric_inputs.2.1
  holomorphic := gamma_holomorphic }

theorem nativeEquivariantPeriodPlane_family (c : ℂ) (hc : AdmissibleConstant c) :
    (nativeEquivariantPeriodPlane c hc).family=(constructedPeriodInput c hc).periods ∧
    ∀ g, ((nativeEquivariantPeriodPlane c hc).representation g).toContinuousLinearMap=monodromy g :=
  ⟨rfl,fun _ => rfl⟩

private def nativeMarkedRealBasis : GraphReal 2 ≃L[ℝ] Center.Native.E 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => ![v.1 0,v.1 1,v.2 0,v.2 1]
    invFun := fun v => (![v 0,v 1],![v 2,v 3])
    left_inv := by intro v; apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    right_inv := by intro v; funext i; fin_cases i <;> rfl
    map_add' := by intro v w; funext i; fin_cases i <;> rfl
    map_smul' := by intro a v; funext i; fin_cases i <;> rfl }

private def nativeMarkedComplexBasis : GraphComplex 2 ≃L[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => ![v.1 0,v.1 1,v.2 0,v.2 1]
    invFun := fun v => (![v 0,v 1],![v 2,v 3])
    left_inv := by intro v; apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    right_inv := by intro v; funext i; fin_cases i <;> rfl
    map_add' := by intro v w; funext i; fin_cases i <;> rfl
    map_smul' := by intro a v; funext i; fin_cases i <;> rfl }

private def nativeMarkedIntegralMap : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) →ₗ[ℤ] nativeFullLattice where
  toFun v := ⟨Center.Native.realVec ![v.1 0,v.1 1,v.2 0,v.2 1],
    (nativeFullLattice_mem _).mpr ⟨_,rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Center.Native.realVec]
  map_smul' a v := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Center.Native.realVec]

private theorem nativeMarkedIntegralMap_bijective : Bijective nativeMarkedIntegralMap := by
  constructor
  · intro v w he
    have hi (i : Fin 4) := congrArg (fun x : nativeFullLattice => x.val i) he
    dsimp [nativeMarkedIntegralMap,Center.Native.realVec] at hi
    apply Prod.ext <;> funext i <;> fin_cases i
    · exact_mod_cast hi 0
    · exact_mod_cast hi 1
    · exact_mod_cast hi 2
    · exact_mod_cast hi 3
  · intro v
    obtain ⟨w,hw⟩ := (nativeFullLattice_mem v.val).mp v.property
    refine ⟨(![w 0,w 1],![w 2,w 3]),?_⟩
    apply Subtype.ext
    change Center.Native.realVec ![w 0,w 1,w 2,w 3]=v.val
    have he : ![w 0,w 1,w 2,w 3]=w := by funext i; fin_cases i <;> rfl
    rw [he,hw]

private def nativeMarkedIntegralBasis : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃ₗ[ℤ] nativeFullLattice :=
  LinearEquiv.ofBijective nativeMarkedIntegralMap nativeMarkedIntegralMap_bijective

private def nativeMarkedCuspHeight (c : ℂ) : ℝ := -Real.log (nativeCuspData c).radius/(2*Real.pi)

private theorem nativeMarkedCuspHeight_pos (c : ℂ) : 0 < nativeMarkedCuspHeight c :=
  div_pos (neg_pos.mpr (Real.log_neg (nativeCuspData c).positive (nativeCuspData c).less_one)) (by positivity)

private theorem nativeMarkedCusp_inverse (s : ℂ) (hs : 0 < s.im) :
    cuspParameter (nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s))=s := by
  change (nativeCuspHomeomorph (nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s)) : ℂ)=s
  rw [nativeCuspHomeomorph.apply_symm_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hs]

private def nativeMarkedCuspCoordinate (c : ℂ) : OpenPartialHomeomorph UpperHalfPlane ℂ where
  toFun := cuspParameter
  invFun := fun s => nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s)
  source := {z | nativeMarkedCuspHeight c < (cuspParameter z).im}
  target := {s | nativeMarkedCuspHeight c < s.im}
  map_source' := fun _ h => h
  map_target' := by
    intro s hs
    change nativeMarkedCuspHeight c < (cuspParameter (nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s))).im
    rw [nativeMarkedCusp_inverse s ((nativeMarkedCuspHeight_pos c).trans hs)]
    exact hs
  left_inv' := by
    intro z _
    change nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex (nativeCuspHomeomorph z : ℂ))=z
    rw [UpperHalfPlane.ofComplex_apply,nativeCuspHomeomorph.symm_apply_apply]
  right_inv' := fun s hs => nativeMarkedCusp_inverse s ((nativeMarkedCuspHeight_pos c).trans hs)
  open_source := isOpen_lt continuous_const (Complex.continuous_im.comp cuspParameter_holomorphic.continuous)
  open_target := isOpen_lt continuous_const Complex.continuous_im
  continuousOn_toFun := cuspParameter_holomorphic.continuous.continuousOn
  continuousOn_invFun := by
    intro s hs
    exact (nativeCuspHomeomorph.symm.continuous.continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : WithTop ℕ∞)) ((nativeMarkedCuspHeight_pos c).trans hs)).continuousAt).continuousWithinAt

private theorem nativeMarkedCuspCoordinate_holomorphic (c : ℂ) :
    HolOn baseAtlas.charts complexCharts (nativeMarkedCuspCoordinate c) (nativeMarkedCuspCoordinate c).source :=
  cuspParameter_holomorphic.contMDiffOn

private theorem nativeMarkedCuspCoordinate_inverse_holomorphic (c : ℂ) :
    HolOn complexCharts baseAtlas.charts (nativeMarkedCuspCoordinate c).symm (nativeMarkedCuspCoordinate c).target := by
  intro s hs
  exact ((nativeCuspHomeomorph_biholomorphic.2 _) |>.comp s
    (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : WithTop ℕ∞)) ((nativeMarkedCuspHeight_pos c).trans hs))).contMDiffWithinAt

private theorem nativeMarkedCuspCoordinate_primitive (c : ℂ) (t : ℝ) :
    (∃ g : Center.Native.Γ, ∀ z ∈ (nativeMarkedCuspCoordinate c).source,
      g • z ∈ (nativeMarkedCuspCoordinate c).source ∧
      nativeMarkedCuspCoordinate c (g • z)=nativeMarkedCuspCoordinate c z+t) ↔ ∃ n : ℤ,t=n := by
  constructor
  · rintro ⟨g,hg⟩
    let Y := max 2 (nativeMarkedCuspHeight c)+1
    have hY2 : 2 < Y := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    have hYH : nativeMarkedCuspHeight c < Y := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    let s : UpperHalfPlane := ⟨Y*Complex.I,by simpa using lt_trans (by norm_num : (0:ℝ)<2) hY2⟩
    let z := nativeCuspHomeomorph.symm s
    have hzval : cuspParameter z=Y*Complex.I :=
      congrArg (fun w : UpperHalfPlane => (w : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
    have hzim : (cuspParameter z).im=Y := by rw [hzval]; simp
    have hz : z ∈ (nativeMarkedCuspCoordinate c).source := by
      change nativeMarkedCuspHeight c < (cuspParameter z).im
      rwa [hzim]
    have he : cuspParameter (g • z)=cuspParameter z+t := (hg z hz).2
    have hgzim : (cuspParameter (g • z)).im=Y := by rw [he]; simpa using hzim
    have hgpow := nativeTriangleCusp_precisely_invariant g ⟨z,by
      change 2 < (cuspParameter z).im
      rwa [hzim],by
      change 2 < (cuspParameter (g • z)).im
      rwa [hgzim]⟩
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hgpow
    change Center.Native.a₀^n=g at hn
    refine ⟨n,?_⟩
    rw [← hn,cuspParameter_zpow] at he
    have ht := congrArg Complex.re (add_left_cancel he)
    simpa using ht.symm
  · rintro ⟨n,rfl⟩
    refine ⟨Center.Native.a₀^n,?_⟩
    intro z hz
    refine ⟨?_,?_⟩
    · change nativeMarkedCuspHeight c < (cuspParameter (Center.Native.a₀^n • z)).im
      rw [cuspParameter_zpow]
      simpa only [Complex.add_im,Complex.intCast_im,add_zero] using (show nativeMarkedCuspHeight c < (cuspParameter z).im from hz)
    · change cuspParameter (Center.Native.a₀^n • z)=cuspParameter z+(n:ℝ)
      simpa using cuspParameter_zpow n z

private def nativeMarkedCusp (c : ℂ) (hc : AdmissibleConstant c) :
    ToricPeriodCuspMark (nativeEquivariantPeriodPlane c hc) where
  peripheral := Center.Native.a₀
  radius := (nativeCuspData c).radius
  positive := (nativeCuspData c).positive
  less_one := (nativeCuspData c).less_one
  coordinate := nativeMarkedCuspCoordinate c
  target := rfl
  holomorphic := nativeMarkedCuspCoordinate_holomorphic c
  inverse_holomorphic := nativeMarkedCuspCoordinate_inverse_holomorphic c
  shift := by
    intro z hz
    refine ⟨?_,cuspParameter_shift z⟩
    change nativeMarkedCuspHeight c < (cuspParameter (Center.Native.a₀ • z)).im
    rw [cuspParameter_shift]
    simpa only [Complex.add_im,Complex.one_im,add_zero] using (show nativeMarkedCuspHeight c < (cuspParameter z).im from hz)
  primitive := nativeMarkedCuspCoordinate_primitive c
  integralBasis := nativeMarkedIntegralBasis
  realBasis := nativeMarkedRealBasis
  complexBasis := nativeMarkedComplexBasis
  integral_compatible := by
    intro u w
    ext i
    fin_cases i <;> rfl
  complex_compatible := by
    intro v
    ext i
    fin_cases i <;> rfl
  block := Center.Native.B₀
  monodromy := by
    intro v
    change nativeLinearEquiv Center.Native.a₀ (nativeMarkedRealBasis v)=_
    rw [nativeLinearEquiv_apply,Center.Native.paperData_linRepReal_a₀]
    ext i
    fin_cases i <;> simp [nativeMarkedRealBasis,Center.Native.M₀ℝ,
      Center.Native.M₀,Center.Native.B₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> ring
  correction := nativeCuspCorrection c
  correction_holomorphic := (nativeCuspPeriodData c hc).holomorphic
  quotientFrame := constructedQuotientFrame c hc
  frame_domain := by intro z _; trivial
  frame_equation := by
    intro z hz v
    have hq : ‖cuspExponential z‖ < (nativeCuspData c).radius := by
      simpa only [Metric.mem_ball,dist_zero_right,cuspExponential] using
        nativeCusp_logarithmic_disc c (cuspParameter z) hz
    change (periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).mulVec
      (nativeMarkedComplexBasis v)=
        (-cuspParameter z • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+
          nativeCuspCorrection c (Complex.exp (2*Real.pi*Complex.I*cuspParameter z))).mulVec v.1+v.2
    rw [← nativeLogPeriod_original_columns c z hq]
    ext i
    fin_cases i <;> simp [nativeMarkedComplexBasis,nativeLogPeriodMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  unimodular := (nativeCuspPeriodData c hc).unimodular
  unit_estimate := cusp_correction_small (nativeCuspPeriodData c hc)

def nativeMarkedPeriodPlane (c : ℂ) (hc : AdmissibleConstant c) :
    MarkedPeriodPlane (r := 2) (a := baseAtlas) (R := realForm)
      (Λ := nativeFullLattice) (G := Center.Native.Γ) PUnit.{1} := {
  plane := nativeEquivariantPeriodPlane c hc
  cusp := fun _ => nativeMarkedCusp c hc }

theorem nativeMarkedPeriodPlane_marking (c : ℂ) (hc : AdmissibleConstant c) :
    (nativeMarkedPeriodPlane c hc).plane=nativeEquivariantPeriodPlane c hc ∧
    ((nativeMarkedPeriodPlane c hc).cusp PUnit.unit).peripheral=Center.Native.a₀ ∧
    ((nativeMarkedPeriodPlane c hc).cusp PUnit.unit).block=Center.Native.B₀ ∧
    ((nativeMarkedPeriodPlane c hc).cusp PUnit.unit).correction=nativeCuspCorrection c ∧
    ((nativeMarkedPeriodPlane c hc).cusp PUnit.unit).radius=(nativeCuspData c).radius ∧
    (∀ v : GraphComplex 2, ((nativeMarkedPeriodPlane c hc).cusp PUnit.unit).complexBasis v =
      ![v.1 0,v.1 1,v.2 0,v.2 1]) ∧
    ∀ z, ‖cuspExponential z‖ < (nativeCuspData c).radius →
      ((nativeMarkedPeriodPlane c hc).cusp PUnit.unit).coordinate z=cuspParameter z :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem native_period_plane_exists :
    ∃ c : ℂ, ∃ hc : AdmissibleConstant c,
      Nonempty (MarkedPeriodPlane (r := 2) (a := baseAtlas) (R := realForm)
        (Λ := nativeFullLattice) (G := Center.Native.Γ) PUnit.{1}) ∧
      (∀ z, HasHermitianInertia (fun x y : (constructedPeriodInput c hc).periods.plane z =>
        Complex.I*nativeForm x.val (fun i => conj (y.val i))) 1 1) ∧
      Hol (constructedOpenAtlas c hc).charts coarseBaseAtlas.charts Center.Native.baseProjection ∧
      Smooth (constructedOpenAtlas c hc).charts Center.Native.instChartedSpaceOpenCenter id ∧
      Smooth Center.Native.instChartedSpaceOpenCenter (constructedOpenAtlas c hc).charts id := by
  obtain ⟨c,hc⟩ := admissibleConstant_nonempty_open.1
  exact ⟨c,hc,⟨nativeMarkedPeriodPlane c hc⟩,(fun z => (constructedPeriodInput_indefinite c hc z).2),
    (constructedOpen_projection c hc).1,constructedOpen_smooth c hc⟩

end Center.Native.Complex
end
