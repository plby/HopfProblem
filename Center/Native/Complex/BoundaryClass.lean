/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.AnnularComparison
import Lib.Topology.MappingTorus.TranslationDefect

/-! # The native annular translation and its integral boundary class -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
def nativeBoundaryT (c q : ℂ) : Fin 2 → ℂ :=
  (nativeCuspCorrection c q).mulVec nativeCuspFirstBlock+nativeCuspLastBlock-(1/2:ℂ) • nativeCuspNilpotentBlock
def nativeBoundaryV (c : ℂ) (R θ r : ℝ) : Fin 2 → ℂ :=
  let y := 2*R/r
  ((y^2/2:ℝ):ℂ) • nativeCuspNilpotentBlock+(Complex.I*y) • nativeBoundaryT c (nativeQ R θ r)
def nativeExplicitDelta (c : ℂ) (R θ r : ℝ) : Center.Native.E 4 :=
  let y := 2*R/r
  let C := nativeCuspCorrection c (nativeQ R θ r)
  let T := nativeBoundaryT c (nativeQ R θ r)
  let u := (-y • Center.Native.B₀.map (Int.cast : ℤ → ℝ)+C.map Complex.im)⁻¹.mulVec (fun j => y*(T j).re)
  let w := (y^2/2) • (fun j => (nativeCuspNilpotentBlock j).re) -
    y • (fun j => (T j).im)+(θ • Center.Native.B₀.map (Int.cast : ℤ → ℝ)-C.map Complex.re).mulVec u
  ![u 0,u 1,w 0,w 1]

private theorem nativeM0_real (x : Center.Native.E 4) :
    (Center.Native.realMat Center.Native.M₀).mulVec x= ![x 0,x 1,x 2+x 1,x 3-x 0] := by
  rw [show Center.Native.realMat Center.Native.M₀=Center.Native.M₀ℝ from rfl,Center.Native.M₀ℝ_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

def nativePeripheralLinear : Center.Native.E 4 ≃L[ℝ] Center.Native.E 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := Matrix.mulVecLin (Center.Native.realMat Center.Native.M₀)
    invFun := fun x => ![x 0,x 1,x 2-x 1,x 3+x 0]
    left_inv := by
      intro x
      change ![((Center.Native.realMat Center.Native.M₀).mulVec x) 0,
        ((Center.Native.realMat Center.Native.M₀).mulVec x) 1,
        ((Center.Native.realMat Center.Native.M₀).mulVec x) 2-((Center.Native.realMat Center.Native.M₀).mulVec x) 1,
        ((Center.Native.realMat Center.Native.M₀).mulVec x) 3+((Center.Native.realMat Center.Native.M₀).mulVec x) 0]=x
      rw [nativeM0_real]
      ext i
      fin_cases i <;> simp
    right_inv := by
      intro x
      change (Center.Native.realMat Center.Native.M₀).mulVec _=x
      rw [nativeM0_real]
      ext i
      fin_cases i <;> simp }

theorem nativePeripheralLinear_apply (x : Center.Native.E 4) :
    nativePeripheralLinear x=(Center.Native.realMat Center.Native.M₀).mulVec x := rfl

theorem nativePeripheralLattice (x : Center.Native.E 4) : x ∈ nativeFullLattice ↔ nativePeripheralLinear x ∈ nativeFullLattice := by
  rw [nativeFullLattice_mem,nativeFullLattice_mem,nativePeripheralLinear_apply,nativeM0_real]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨![v 0,v 1,v 2+v 1,v 3-v 0],?_⟩
    ext i
    fin_cases i <;> simp [Center.Native.realVec]
  · rintro ⟨v,hv⟩
    refine ⟨![v 0,v 1,v 2-v 1,v 3+v 0],?_⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [Center.Native.realVec] at h0 h1 h2 h3
    ext i
    fin_cases i <;> simp [Center.Native.realVec,h0,h1] <;> linarith

def nativeCoinvariantRelations : Submodule ℤ (Fin 4 → ℤ) := (Matrix.toLin' (1-Center.Native.M₀)).range
abbrev NativeCoinvariants := (Fin 4 → ℤ) ⧸ nativeCoinvariantRelations

private theorem nativeCoinvariant_image (v : Fin 4 → ℤ) :
    (1-Center.Native.M₀).mulVec v= ![0,0,-v 1,v 0] := by
  ext i
  fin_cases i <;> simp [Center.Native.M₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

theorem nativeCoinvariantRelations_exact : nativeCoinvariantRelations=nativeLastPlane := by
  ext v
  rw [nativeLastPlane_mem]
  change (∃ x, (1-Center.Native.M₀).mulVec x=v) ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    simp [nativeCoinvariant_image]
  · rintro ⟨h0,h1⟩
    refine ⟨![v 3,-v 2,0,0],?_⟩
    rw [nativeCoinvariant_image]
    ext i
    fin_cases i <;> simp [h0,h1]

private def nativeFirstCoordinates : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 0,v 1]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

private theorem nativeFirstCoordinates_ker : nativeFirstCoordinates.ker=nativeCoinvariantRelations := by
  rw [nativeCoinvariantRelations_exact]
  ext x
  rw [nativeLastPlane_mem,LinearMap.mem_ker]
  change ![x 0,x 1]=0 ↔ _
  simp [funext_iff,Fin.forall_fin_succ]

private def nativeCoinvariantProjection : NativeCoinvariants →ₗ[ℤ] (Fin 2 → ℤ) :=
  nativeCoinvariantRelations.liftQ nativeFirstCoordinates (le_of_eq nativeFirstCoordinates_ker.symm)

private theorem nativeCoinvariantProjection_bijective : Bijective nativeCoinvariantProjection := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := nativeCoinvariantRelations.mkQ_surjective x
    obtain ⟨y,rfl⟩ := nativeCoinvariantRelations.mkQ_surjective y
    intro h
    apply (Submodule.Quotient.eq nativeCoinvariantRelations).mpr
    rw [← nativeFirstCoordinates_ker,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr h
  · intro v
    refine ⟨nativeCoinvariantRelations.mkQ ![v 0,v 1,0,0],?_⟩
    change ![v 0,v 1]=v
    ext i
    fin_cases i <;> rfl

def nativeCoinvariantEquiv : NativeCoinvariants ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  LinearEquiv.ofBijective nativeCoinvariantProjection nativeCoinvariantProjection_bijective

theorem nativeCoinvariantEquiv_mk (v : Fin 4 → ℤ) :
    nativeCoinvariantEquiv (nativeCoinvariantRelations.mkQ v)= ![v 0,v 1] := rfl


private def nativeLatticeCast : (Fin 4 → ℤ) →ₗ[ℤ] nativeFullLattice where
  toFun v := ⟨Center.Native.realVec v,(nativeFullLattice_mem _).mpr ⟨v,rfl⟩⟩
  map_add' v w := Subtype.ext (Center.Native.realVec_add v w)
  map_smul' n v := by ext i; simp [Center.Native.realVec]

private def nativeLatticeEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] nativeFullLattice :=
  LinearEquiv.ofBijective nativeLatticeCast ⟨by
    intro v w h
    have h' := congrArg Subtype.val h
    ext i
    exact Int.cast_injective (congrFun h' i), by
    intro x
    obtain ⟨v,hv⟩ := (nativeFullLattice_mem x.val).mp x.property
    exact ⟨v,Subtype.ext hv⟩⟩

private theorem nativeLattice_difference (v : Fin 4 → ℤ) :
    latticeDifference nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      (nativeLatticeEquiv v) = nativeLatticeEquiv ((1-Center.Native.M₀).mulVec v) := by
  apply Subtype.ext
  change Center.Native.realVec v-nativePeripheralLinear (Center.Native.realVec v)=_
  rw [nativePeripheralLinear_apply,nativeM0_real,nativeCoinvariant_image]
  ext i
  fin_cases i <;> simp [nativeLatticeEquiv,nativeLatticeCast,Center.Native.realVec]

private theorem nativeLattice_relations :
    nativeCoinvariantRelations =
      ((latticeDifference nativeFullLattice nativePeripheralLinear nativePeripheralLattice).range).comap
        nativeLatticeEquiv.toLinearMap := by
  ext v
  change (∃ w, (1-Center.Native.M₀).mulVec w=v) ↔
    ∃ w, latticeDifference nativeFullLattice nativePeripheralLinear nativePeripheralLattice w=nativeLatticeEquiv v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨nativeLatticeEquiv w,nativeLattice_difference w⟩
  · rintro ⟨w,hw⟩
    obtain ⟨w,rfl⟩ := nativeLatticeEquiv.surjective w
    exact ⟨w,nativeLatticeEquiv.injective ((nativeLattice_difference w).symm.trans hw)⟩

private def nativeLatticeQuotient : NativeCoinvariants ≃ₗ[ℤ]
    TranslationCoinvariants nativeFullLattice nativePeripheralLinear nativePeripheralLattice :=
  Submodule.Quotient.equiv nativeCoinvariantRelations
    (latticeDifference nativeFullLattice nativePeripheralLinear nativePeripheralLattice).range
    nativeLatticeEquiv (by rw [nativeLattice_relations]; exact Submodule.map_comap_eq_of_surjective nativeLatticeEquiv.surjective _)

def nativeRealCoinvariantEquiv : TranslationCoinvariants nativeFullLattice nativePeripheralLinear nativePeripheralLattice ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  nativeLatticeQuotient.symm.trans nativeCoinvariantEquiv

theorem nativeRealCoinvariantEquiv_mk (v : Fin 4 → ℤ) :
    nativeRealCoinvariantEquiv ((latticeDifference nativeFullLattice nativePeripheralLinear nativePeripheralLattice).range.mkQ
      ⟨Center.Native.realVec v,by exact (nativeFullLattice_mem _).mpr ⟨v,rfl⟩⟩)= ![v 0,v 1] := by
  change nativeCoinvariantEquiv (nativeLatticeQuotient.symm
    (nativeLatticeQuotient (nativeCoinvariantRelations.mkQ v)))=_
  rw [LinearEquiv.symm_apply_apply,nativeCoinvariantEquiv_mk]

private def nativeTorusMap : (Center.Native.E 4 ⧸ nativeFullLattice) → Center.Native.Torus 4 :=
  Quotient.lift Center.Native.toTorus (by
    intro x y h
    have hm : x-y ∈ nativeFullLattice := (nativeFullLattice.quotientRel_def).mp h
    obtain ⟨v,hv⟩ := (nativeFullLattice_mem _).mp hm
    apply sub_eq_zero.mp
    rw [← Center.Native.toTorus_sub,← hv]
    exact Center.Native.toTorus_intCast v)

private def nativeTorusHomeomorph : (Center.Native.E 4 ⧸ nativeFullLattice) ≃ₜ Center.Native.Torus 4 :=
  (Equiv.ofBijective nativeTorusMap ⟨by
    intro x y h
    obtain ⟨x,rfl⟩ := nativeFullLattice.mkQ_surjective x
    obtain ⟨y,rfl⟩ := nativeFullLattice.mkQ_surjective y
    obtain ⟨v,hv⟩ := Center.Native.exists_int_of_toTorus_eq h
    apply (Submodule.Quotient.eq nativeFullLattice).mpr
    apply (nativeFullLattice_mem _).mpr
    exact ⟨v,by rw [hv]; exact (add_sub_cancel_left _ _).symm⟩,by
    intro x
    obtain ⟨v,rfl⟩ := Center.Native.toTorus_surjective x
    exact ⟨nativeFullLattice.mkQ v,rfl⟩⟩)
    |>.toHomeomorphOfContinuousOpen
    (Center.Native.continuous_toTorus.quotient_lift _) (by
      intro U hU
      have he : nativeTorusMap '' U=Center.Native.toTorus '' (nativeFullLattice.mkQ ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          obtain ⟨x,rfl⟩ := nativeFullLattice.mkQ_surjective x
          exact ⟨x,hx,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨nativeFullLattice.mkQ x,hx,rfl⟩
      change IsOpen (nativeTorusMap '' U)
      rw [he]
      exact Center.Native.isOpenMap_toTorus _ (hU.preimage nativeFullLattice.continuous_mkQ))

private def nativeBoundaryCylinder : (ℝ × (Center.Native.E 4 ⧸ nativeFullLattice)) ≃ₜ
    (Center.Native.Torus 4 × ℝ) :=
  ((Homeomorph.refl ℝ).prodCongr nativeTorusHomeomorph).trans (Homeomorph.prodComm _ _)

private abbrev nativeAffineMonodromy :=
  affineLatticeHomeomorph nativeFullLattice nativePeripheralLinear nativePeripheralLattice Center.Native.paperData.cuspShift

private theorem nativeBoundaryCylinder_one (p : ℝ × (Center.Native.E 4 ⧸ nativeFullLattice)) :
    nativeBoundaryCylinder (MappingTorus.deck nativeAffineMonodromy.symm 1 p)=
      Center.Native.glueHomeo (nativeBoundaryCylinder p) := by
  obtain ⟨θ,x⟩ := p
  obtain ⟨x,rfl⟩ := nativeFullLattice.mkQ_surjective x
  simp only [MappingTorus.deck,Int.cast_one,zpow_neg_one,Homeomorph.inv_apply,Homeomorph.symm_symm]
  change (Center.Native.toTorus (nativePeripheralLinear x+Center.Native.paperData.cuspShift),θ+1)=
    (Center.Native.cuspMap (Center.Native.toTorus x),θ+1)
  congr 1
  rw [Center.Native.cuspMap,Center.Native.intAct_toTorus]
  rfl

private theorem nativeBoundaryCylinder_deck (n : ℤ) (p : ℝ × (Center.Native.E 4 ⧸ nativeFullLattice)) :
    nativeBoundaryCylinder (MappingTorus.deck nativeAffineMonodromy.symm n p)=
      (Center.Native.glueHomeo^n) (nativeBoundaryCylinder p) := by
  have hn (p : ℝ × (Center.Native.E 4 ⧸ nativeFullLattice)) :
      nativeBoundaryCylinder (MappingTorus.deck nativeAffineMonodromy.symm (-1) p)=
        (Center.Native.glueHomeo⁻¹) (nativeBoundaryCylinder p) := by
    apply Center.Native.glueHomeo.injective
    rw [← nativeBoundaryCylinder_one,← MappingTorus.deck_add]
    simp
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [MappingTorus.deck_add,ih,nativeBoundaryCylinder_one,zpow_add,zpow_one,Homeomorph.mul_apply]
  | pred n ih =>
    rw [sub_eq_add_neg,MappingTorus.deck_add,ih,hn,zpow_add,zpow_neg_one,Homeomorph.mul_apply]

def nativeMappingTorusHomeomorph :
    AffineMappingTorus nativeFullLattice nativePeripheralLinear nativePeripheralLattice Center.Native.paperData.cuspShift ≃ₜ
      Center.Native.MappingTorus :=
  Homeomorph.Quotient.congr nativeBoundaryCylinder (by
    intro p q
    change (∃ n, MappingTorus.deck nativeAffineMonodromy.symm n p=q) ↔ _
    rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨n,rfl⟩
      refine ⟨⟨Center.Native.glueAction (Multiplicative.ofAdd (-n)),⟨_,rfl⟩⟩,?_⟩
      change (Center.Native.glueHomeo^(-n)) (nativeBoundaryCylinder (MappingTorus.deck nativeAffineMonodromy.symm n p))=_
      rw [nativeBoundaryCylinder_deck,← Homeomorph.mul_apply,← zpow_add]
      simp
    · rintro ⟨⟨g,⟨n,rfl⟩⟩,hg⟩
      refine ⟨-n.toAdd,nativeBoundaryCylinder.injective ?_⟩
      rw [nativeBoundaryCylinder_deck]
      change (Center.Native.glueHomeo^n.toAdd) (nativeBoundaryCylinder q)=nativeBoundaryCylinder p at hg
      rw [← hg,← Homeomorph.mul_apply,← zpow_add]
      simp)

theorem nativeMappingTorusHomeomorph_mk (θ : ℝ) (x : Center.Native.E 4) :
    nativeMappingTorusHomeomorph (affineMappingTorusMk nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      Center.Native.paperData.cuspShift θ (nativeFullLattice.mkQ x))=nativeBoundaryMk θ x := rfl

/-- Every point of the mapping torus is `nativeBoundaryMk θ x`. -/
theorem nativeBoundaryMk_surjective (q : Center.Native.MappingTorus) :
    ∃ θ x, nativeBoundaryMk θ x=q := by
  obtain ⟨⟨x,θ⟩,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨x,rfl⟩ := Center.Native.toTorus_surjective x
  exact ⟨θ,x,rfl⟩

variable {c : ℂ} (P : NativeAnnularParameters c) (hc : AdmissibleConstant c)
theorem nativeBoundaryV_formula (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    let s := nativeS P.R θ r.val
    let q := nativeQ P.R θ r.val
    let y := 2*P.R/r.val
    let D := nativeCuspData c
    nativeLogPeriodMap c s (nativeCuspPolynomial s-nativeCuspPolynomial θ)=nativeBoundaryV c P.R θ r.val ∧
    nativeBoundaryV c P.R θ r.val =
      ![((y^2:ℝ)+Complex.I*y*(2*D.h q-12*D.m q-3))/24,
        ((y^2:ℝ)+Complex.I*y*(2*D.h q+2*D.m q-2*D.b q+7))/24] := by
  dsimp only
  constructor
  · rw [nativeLogPeriodMap_apply]
    ext i
    fin_cases i <;>
      simp [nativeLogPeriodMatrix,nativeCuspCorrection,nativeCuspPolynomial,nativeBoundaryV,
        nativeBoundaryT,nativeCuspFirstBlock,nativeCuspLastBlock,nativeCuspNilpotentBlock,
        nativeS,nativeQ,Center.Native.B₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
        Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  · ext i
    fin_cases i <;>
      simp [nativeBoundaryV,nativeBoundaryT,nativeCuspCorrection,nativeCuspFirstBlock,
        nativeCuspLastBlock,nativeCuspNilpotentBlock,
        Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;> ring

theorem nativeBoundaryDelta_explicit (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeBoundaryDelta c P.R θ r.val=nativeExplicitDelta c P.R θ r.val := by
  let y := 2*P.R/r.val
  let C := nativeCuspCorrection c (nativeQ P.R θ r.val)
  let T := nativeBoundaryT c (nativeQ P.R θ r.val)
  have hi : ((-nativeS P.R θ r.val • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+C).map Complex.im)=
      -y • Center.Native.B₀.map (Int.cast : ℤ → ℝ)+C.map Complex.im := by
    ext i j
    simp [nativeS,y,Complex.mul_im]
  have hr : ((-nativeS P.R θ r.val • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+C).map Complex.re)=
      -(θ • Center.Native.B₀.map (Int.cast : ℤ → ℝ)-C.map Complex.re) := by
    ext i j
    simp [nativeS,Complex.mul_re]
    ring
  have hvi : (fun j => (nativeBoundaryV c P.R θ r.val j).im)=(fun j => y*(T j).re) := by
    ext j
    change ((((y^2/2:ℝ):ℂ)*nativeCuspNilpotentBlock j+(Complex.I*(y:ℂ))*T j).im)=_
    have hn : nativeCuspNilpotentBlock j=(1/12:ℂ) := by fin_cases j <;> rfl
    simp [hn,pow_two,Complex.mul_im]
  have hvr : (fun j => (nativeBoundaryV c P.R θ r.val j).re)=
      (y^2/2) • (fun j => (nativeCuspNilpotentBlock j).re)-y • (fun j => (T j).im) := by
    ext j
    change ((((y^2/2:ℝ):ℂ)*nativeCuspNilpotentBlock j+(Complex.I*(y:ℂ))*T j).re)=_
    simp [pow_two,Complex.mul_re]
    ring
  dsimp only [C] at hi hr
  unfold nativeBoundaryDelta
  dsimp only
  rw [(nativeBoundaryV_formula P θ r).1]
  simp only [realGraphInverse,hi,hr,hvi,hvr,Matrix.neg_mulVec,sub_neg_eq_add]
  rfl

private theorem nativeQ_period (R θ r : ℝ) : nativeQ R (θ+1) r=nativeQ R θ r := by
  have hs : nativeS R (θ+1) r=nativeS R θ r+1 := by simp [nativeS]; ring
  unfold nativeQ
  rw [hs]
  have he : 2*Real.pi*Complex.I*(nativeS R θ r+1)=2*Real.pi*Complex.I*nativeS R θ r+2*Real.pi*Complex.I := by ring
  rw [he,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem nativeBoundaryDelta_defect (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeBoundaryDelta c P.R (θ+1) r.val-nativePeripheralLinear (nativeBoundaryDelta c P.R θ r.val)=0 := by
  rw [nativeBoundaryDelta_explicit P,nativeBoundaryDelta_explicit P,nativePeripheralLinear_apply,nativeM0_real]
  apply sub_eq_zero.mpr
  simp only [nativeExplicitDelta,nativeQ_period]
  ext i
  fin_cases i <;> simp [Center.Native.B₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem nativeBoundary_strip (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeS P.R θ r.val ∈ logStripOpen (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)) := by
  have h := P.disc r.val ⟨le_of_lt r.property.1,le_of_lt r.property.2⟩
  rw [← Real.exp_log (nativeCuspData c).positive,Real.exp_lt_exp] at h
  have hs : (nativeS P.R θ r.val).im=2*P.R/r.val := by simp [nativeS]
  change -Real.log (nativeCuspData c).radius/(2*Real.pi) < (nativeS P.R θ r.val).im
  rw [hs]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr
  nlinarith [show -4*Real.pi*P.R/r.val= -(2*P.R/r.val)*(2*Real.pi) by ring]

include hc in
theorem nativeBoundaryDelta_continuous : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => nativeBoundaryDelta c P.R p.1 p.2.val) := by
  let D := nativeCuspPeriodData c hc
  let s : ℝ × Set.Ioo P.inner P.outer → ℂ := fun p => nativeS P.R p.1 p.2.val
  let q : ℝ × Set.Ioo P.inner P.outer → ℂ := fun p => nativeQ P.R p.1 p.2.val
  have hy : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => 2*P.R/p.2.val) :=
    continuous_const.div (continuous_subtype_val.comp continuous_snd)
      (fun p => ne_of_gt (P.inner_positive.trans p.2.property.1))
  have hs : Continuous s := by
    have he : s=fun p => (p.1:ℂ)+Complex.I*((2*P.R/p.2.val:ℝ):ℂ) := by
      funext p
      simp [s,nativeS]
    rw [he]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hy))
  have hq : Continuous q := Complex.continuous_exp.comp ((continuous_const.mul hs))
  have hmem (p : ℝ × Set.Ioo P.inner P.outer) : q p ∈ Metric.ball 0 D.radius := by
    exact nativeCusp_logarithmic_disc c (s p) (nativeBoundary_strip P hc p.1 p.2)
  have hC : Continuous (fun p => D.correction (q p)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (D.holomorphic i j).continuousOn.comp_continuous hq hmem
  let Z : ℝ × Set.Ioo P.inner P.outer → Matrix (Fin 2) (Fin 2) ℂ := fun p => cuspGraphMatrix D (s p)
  have hZ : Continuous Z := (hs.neg.smul continuous_const).add hC
  have hY (p : ℝ × Set.Ioo P.inner P.outer) : IsUnit ((Z p).map Complex.im).det :=
    D.nondegenerate (s p) (nativeBoundary_strip P hc p.1 p.2)
  have hIm : Continuous (fun p => (Z p).map Complex.im) :=
    continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_im.comp ((continuous_apply j).comp ((continuous_apply i).comp hZ))
  have hI : Continuous (fun p => ((Z p).map Complex.im)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) ((Z p).map Complex.im).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hY p).ne_zero
    exact (continuousAt_matrix_inv ((Z p).map Complex.im) hi).comp (x := p)
      (f := fun p => (Z p).map Complex.im) hIm.continuousAt

  have hV : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => nativeBoundaryV c P.R p.1 p.2.val) := by
    have hT : Continuous (fun p => nativeBoundaryT c (q p)) := by
      exact ((hC.matrix_mulVec continuous_const).add continuous_const).sub continuous_const
    exact ((Complex.continuous_ofReal.comp ((hy.pow 2).div_const 2)).smul continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp hy)).smul hT)

  have hu : Continuous (fun p => ((Z p).map Complex.im)⁻¹.mulVec (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).im)) :=
    hI.matrix_mulVec (continuous_pi fun j => Complex.continuous_im.comp ((continuous_apply j).comp hV))
  have hw : Continuous (fun p => (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).re)-
      ((Z p).map Complex.re).mulVec (((Z p).map Complex.im)⁻¹.mulVec (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).im))) :=
    (continuous_pi fun j => Complex.continuous_re.comp ((continuous_apply j).comp hV)).sub
      ((continuous_pi fun i => continuous_pi fun j => Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp hZ))).matrix_mulVec hu)
  have he : (fun p : ℝ × Set.Ioo P.inner P.outer => nativeBoundaryDelta c P.R p.1 p.2.val)=
      fun p => ![(((Z p).map Complex.im)⁻¹.mulVec (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).im)) 0,
        (((Z p).map Complex.im)⁻¹.mulVec (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).im)) 1,
        ((fun j => (nativeBoundaryV c P.R p.1 p.2.val j).re)-((Z p).map Complex.re).mulVec
          (((Z p).map Complex.im)⁻¹.mulVec (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).im))) 0,
        ((fun j => (nativeBoundaryV c P.R p.1 p.2.val j).re)-((Z p).map Complex.re).mulVec
          (((Z p).map Complex.im)⁻¹.mulVec (fun j => (nativeBoundaryV c P.R p.1 p.2.val j).im))) 1] := by
    funext p
    unfold nativeBoundaryDelta
    dsimp only
    rw [(nativeBoundaryV_formula P p.1 p.2).1]
    rfl
  rw [he]
  apply continuous_pi
  intro i
  fin_cases i
  · simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ'] using
      continuous_pi_iff.mp hu (0 : Fin 2)
  · simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ'] using
      continuous_pi_iff.mp hu (1 : Fin 2)
  · simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ'] using
      continuous_pi_iff.mp hw (0 : Fin 2)
  · simpa only [Matrix.cons_val_zero',Matrix.cons_val_succ'] using
      continuous_pi_iff.mp hw (1 : Fin 2)

def nativeBoundaryTranslation (hc : AdmissibleConstant c) (r : Set.Ioo P.inner P.outer) :
    TranslationSection nativeFullLattice nativePeripheralLinear nativePeripheralLattice where
  value := ⟨fun θ => nativeFullLattice.mkQ (nativeBoundaryDelta c P.R θ r.val),by
    have h := (nativeBoundaryDelta_continuous P hc).comp
      (show Continuous (fun θ : ℝ => (θ,r)) from continuous_id.prodMk continuous_const)
    have hq := nativeFullLattice.continuous_mkQ.comp h
    simpa only [Function.comp_def] using hq⟩
  covariance := by
    intro θ
    change nativeFullLattice.mkQ (nativeBoundaryDelta c P.R (θ+1) r.val)=
      latticeLinearHomeomorph nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        (nativeFullLattice.mkQ (nativeBoundaryDelta c P.R θ r.val))
    rw [latticeLinearHomeomorph_mk]
    exact congrArg nativeFullLattice.mkQ (sub_eq_zero.mp (nativeBoundaryDelta_defect P θ r))

def nativeBoundaryTranslationLift (r : Set.Ioo P.inner P.outer) :
    TranslationLift nativeFullLattice nativePeripheralLinear nativePeripheralLattice (nativeBoundaryTranslation P hc r) where
  value := ⟨fun θ => nativeBoundaryDelta c P.R θ r.val,by
    have h := (nativeBoundaryDelta_continuous P hc).comp
      (show Continuous (fun θ : ℝ => (θ,r)) from continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def] using h⟩
  projects := by intro θ; rfl

theorem nativeBoundaryTranslation_zero (r : Set.Ioo P.inner P.outer) :
    translationDefect nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      (nativeBoundaryTranslation P hc r) (nativeBoundaryTranslationLift P hc r)=0 ∧
    translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice (nativeBoundaryTranslation P hc r)=0 ∧
    nativeRealCoinvariantEquiv (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      (nativeBoundaryTranslation P hc r))= ![0,0] := by
  have hd : translationDefect nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      (nativeBoundaryTranslation P hc r) (nativeBoundaryTranslationLift P hc r)=0 := by
    apply Subtype.ext
    exact (by simpa [translationDefect,nativeBoundaryTranslationLift] using nativeBoundaryDelta_defect P 0 r)
  have hz : translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      (nativeBoundaryTranslation P hc r)=0 := by
    rw [translationClass_of_lift _ _ _ _ (nativeBoundaryTranslationLift P hc r),hd,map_zero]
  exact ⟨hd,hz,by rw [hz,map_zero]; ext i; fin_cases i <;> rfl⟩

theorem nativeBoundaryComparison_isotopy :
    ∃ H : Set.Icc (0:ℝ) 1 → (NativeBoundaryAnnulus P ≃ₜ NativeBoundaryAnnulus P),
      Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus P => H p.1 p.2) ∧ Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus P => (H p.1).symm p.2) ∧
      H ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ ∧ H ⟨1,by constructor <;> norm_num⟩=nativeBoundaryComparison P hc ∧
      (∀ u θ x r, H u (nativeBoundaryMk θ x,r)=
        (nativeBoundaryMk θ (x+u.val • nativeBoundaryDelta c P.R θ r.val),r)) ∧
      ∀ u θ x r, (H u).symm (nativeBoundaryMk θ x,r)=
        (nativeBoundaryMk θ (x-u.val • nativeBoundaryDelta c P.R θ r.val),r) := by
  let δ : C(ℝ × Set.Ioo P.inner P.outer,Center.Native.E 4) :=
    ⟨fun p => nativeBoundaryDelta c P.R p.1 p.2.val,nativeBoundaryDelta_continuous P hc⟩
  obtain ⟨H,hH,hHinv,hplus,hminus,hzero⟩ := translation_family_isotopy
    nativeFullLattice nativePeripheralLinear nativePeripheralLattice Center.Native.paperData.cuspShift
      P.inner P.outer P.ordered δ (fun θ r => sub_eq_zero.mp (nativeBoundaryDelta_defect P θ r))
  let e := nativeMappingTorusHomeomorph.prodCongr (Homeomorph.refl (Set.Ioo P.inner P.outer))
  let K : Set.Icc (0:ℝ) 1 → (NativeBoundaryAnnulus P ≃ₜ NativeBoundaryAnnulus P) :=
    fun u => (e.symm.trans (H u)).trans e
  have hm (θ : ℝ) (x : Center.Native.E 4) (r : Set.Ioo P.inner P.outer) :
      e (affineMappingTorusMk nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        Center.Native.paperData.cuspShift θ (nativeFullLattice.mkQ x),r)=(nativeBoundaryMk θ x,r) := by
    exact Prod.ext (nativeMappingTorusHomeomorph_mk θ x) rfl
  have hp (u : Set.Icc (0:ℝ) 1) (θ : ℝ) (x : Center.Native.E 4) (r : Set.Ioo P.inner P.outer) :
      K u (nativeBoundaryMk θ x,r)=(nativeBoundaryMk θ (x+u.val • nativeBoundaryDelta c P.R θ r.val),r) := by
    rw [← hm θ x r]
    change e (H u (e.symm (e _)))=_
    rw [Homeomorph.symm_apply_apply,hplus]
    rw [← map_add]
    exact hm _ _ _
  have hn (u : Set.Icc (0:ℝ) 1) (θ : ℝ) (x : Center.Native.E 4) (r : Set.Ioo P.inner P.outer) :
      (K u).symm (nativeBoundaryMk θ x,r)=(nativeBoundaryMk θ (x-u.val • nativeBoundaryDelta c P.R θ r.val),r) := by
    rw [← hm θ x r]
    change e ((H u).symm (e.symm (e _)))=_
    rw [Homeomorph.symm_apply_apply,hminus]
    rw [← map_sub]
    exact hm _ _ _
  refine ⟨K,?_,?_,?_,?_,hp,hn⟩
  · exact e.continuous.comp (hH.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · exact e.continuous.comp (hHinv.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · apply Homeomorph.ext
    intro p
    change e (H ⟨0,_⟩ (e.symm p))=p
    simp only [hzero,Homeomorph.refl_apply,id_eq,Homeomorph.apply_symm_apply]
  · apply Homeomorph.ext
    rintro ⟨q,r⟩
    obtain ⟨θ,x,rfl⟩ := nativeBoundaryMk_surjective q
    rw [hp,nativeBoundaryComparison_identity]
    simp

def nativeShearTranslation (ell : ℤ) : TranslationSection nativeFullLattice nativePeripheralLinear nativePeripheralLattice where
  value := ⟨fun θ => nativeFullLattice.mkQ (Center.Native.shearVector ell θ),by
    exact nativeFullLattice.continuous_mkQ.comp (Center.Native.continuous_shearVector ell)⟩
  covariance := by
    intro θ
    change nativeFullLattice.mkQ (Center.Native.shearVector ell (θ+1))=
      latticeLinearHomeomorph nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        (nativeFullLattice.mkQ (Center.Native.shearVector ell θ))
    rw [latticeLinearHomeomorph_mk]
    apply (Submodule.Quotient.eq nativeFullLattice).mpr
    rw [nativePeripheralLinear_apply]
    exact (nativeFullLattice_mem _).mpr ⟨ell • Center.Native.eγ,(Center.Native.shearVector_succ ell θ).symm⟩

theorem nativeShearTranslation_class (ell : ℤ) :
    nativeRealCoinvariantEquiv (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
      (nativeShearTranslation ell))= ![ell,0] := by
  let s : TranslationLift nativeFullLattice nativePeripheralLinear nativePeripheralLattice (nativeShearTranslation ell) :=
    ⟨⟨Center.Native.shearVector ell,Center.Native.continuous_shearVector ell⟩,fun _ => rfl⟩
  have he : translationDefect nativeFullLattice nativePeripheralLinear nativePeripheralLattice (nativeShearTranslation ell) s=
      nativeLatticeEquiv (ell • Center.Native.eγ) := by
    apply Subtype.ext
    change Center.Native.shearVector ell 1-nativePeripheralLinear (Center.Native.shearVector ell 0)=
      Center.Native.realVec (ell • Center.Native.eγ)
    rw [nativePeripheralLinear_apply,nativeM0_real]
    ext i
    fin_cases i <;> simp [Center.Native.shearVector,Center.Native.realVec,Center.Native.eγ]
  rw [translationClass_of_lift _ _ _ _ s,he]
  change nativeRealCoinvariantEquiv ((latticeDifference _ _ _).range.mkQ
    ⟨Center.Native.realVec (ell • Center.Native.eγ),_⟩)=_
  rw [nativeRealCoinvariantEquiv_mk]
  simp [Center.Native.eγ]

end Center.Native.Complex
end
