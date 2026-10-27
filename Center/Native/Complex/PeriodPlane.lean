/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Nondegeneracy

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

private theorem nativePeriod_holomorphic (c : ℂ) :
    Hol baseAtlas.charts (inferInstance : ChartedSpace
      ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)))
      (fun z => nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) := by
  let T : (Fin 2 → Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap
  have hm : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Fin 2 → Fin 4 → ℂ) 1
      (fun z i j => periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) i j) := by
    apply contMDiff_pi_space.mpr
    intro i
    apply contMDiff_pi_space.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact contMDiff_const.mul firstAffineFunction_spec.1
    · exact scalarLift_spec.1
    · exact contMDiff_const
    · exact contMDiff_const
    · exact secondAffineFunction_spec.1.1.add contMDiff_const
    · exact firstAffineFunction_spec.1
    · exact contMDiff_const
    · exact contMDiff_const
  exact T.contDiff.contMDiff.comp hm

private def nativeRealBlocks : (Fin 4 → ℝ) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun x := (![x 0,x 1],![x 2,x 3])
  invFun x := ![x.1 0,x.1 1,x.2 0,x.2 1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem nativePeriod_real_bijective (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    Bijective (fun x : Center.Native.E 4 =>
      nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (realForm.embed x)) := by
  have h := (realGraphPeriod_bijective_iff
    (graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z))).mpr
      (graph_nondegenerate _ _ _ (scalarLift_spec.2.1 z) ((admissibleConstant_iff c).mp hc z))
  have he : (fun x : Center.Native.E 4 =>
      nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (realForm.embed x))=
      realGraphPeriod (graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∘ nativeRealBlocks := by
    funext x i
    fin_cases i <;> simp [nativePeriodMap_apply,realGraphPeriod,nativeRealBlocks,
      periodMatrix,graphMatrix,realForm,piOfRealCLM,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  rw [he]
  exact h.comp nativeRealBlocks.bijective

def nativeMatrixInput (c : ℂ) (hc : AdmissibleConstant c) :
    QuotientMatrixInput.{0,0,0,0,0,0} (F := Fin 2 → ℂ) baseAtlas realForm where
  Index := PUnit
  domain := fun _ => ⊤
  cover := fun _ => ⟨PUnit.unit,Set.mem_univ _⟩
  matrix := fun _ z => nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)
  holomorphic := fun _ => (nativePeriod_holomorphic c).contMDiffOn
  real_bijective := fun _ z _ => nativePeriod_real_bijective c hc z
  same_kernel := fun _ _ _ _ _ => rfl

private def nativeMonodromyMatrix (g : Center.Native.Γ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Center.Native.paperData.linRep g : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℂ)

private theorem nativeMonodromyMatrix_apply (g : Center.Native.Γ) (x : Fin 4 → ℂ) :
    complexify realForm realForm (monodromy g) x = (nativeMonodromyMatrix g).mulVec x := by
  funext i
  apply Complex.ext <;>
    simp [complexify_apply,realForm,piOfRealCLM,piReCLM,piImCLM,monodromy,
      Center.Native.LatticeData.linRepReal,Center.Native.realMat,nativeMonodromyMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

private theorem nativeMonodromyMatrix_one : nativeMonodromyMatrix 1=1 := by
  simp [nativeMonodromyMatrix,Matrix.map_one]

private theorem nativeMonodromyMatrix_mul (g h : Center.Native.Γ) :
    nativeMonodromyMatrix (g*h)=nativeMonodromyMatrix g*nativeMonodromyMatrix h := by
  simp only [nativeMonodromyMatrix,map_mul,Units.val_mul]
  exact Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem nativeMonodromyMatrix_first : nativeMonodromyMatrix Center.Native.a₁=
    Center.Native.A₁.map (Int.cast : ℤ → ℂ) := by
  simp [nativeMonodromyMatrix,Center.Native.LatticeData.A₁unit]

private theorem nativeMonodromyMatrix_second : nativeMonodromyMatrix Center.Native.a₂=
    Center.Native.A₂.map (Int.cast : ℤ → ℂ) := by
  simp [nativeMonodromyMatrix,Center.Native.LatticeData.A₂unit]

private theorem nativeShifted_second_equations (c : ℂ) (z : UpperHalfPlane) :
    shiftedSecond c (Center.Native.a₁•z)=shiftedSecond c z+2-6*(1-firstAffineFunction z)^2/scalarLift z ∧
    shiftedSecond c (Center.Native.a₂•z)=shiftedSecond c z-3-6*firstAffineFunction z^2/scalarLift z := by
  constructor
  · have h := secondAffineFunction_spec.1.2.2.1 z
    dsimp [shiftedSecond]
    linear_combination h
  · have h := secondAffineFunction_spec.1.2.2.2 z
    dsimp [shiftedSecond]
    linear_combination h

private theorem nativePlane_generator_covariance (c : ℂ) (z : UpperHalfPlane) :
    (∀ x ∈ nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z),
      (nativeMonodromyMatrix Center.Native.a₁).mulVec x ∈
        nativeGraphPlane (scalarLift (Center.Native.a₁•z)) (firstAffineFunction (Center.Native.a₁•z)) (shiftedSecond c (Center.Native.a₁•z))) ∧
    (∀ x ∈ nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z),
      (nativeMonodromyMatrix Center.Native.a₂).mulVec x ∈
        nativeGraphPlane (scalarLift (Center.Native.a₂•z)) (firstAffineFunction (Center.Native.a₂•z)) (shiftedSecond c (Center.Native.a₂•z))) := by
  have ht : scalarLift z ≠ 0 := by
    intro h
    have hz := scalarLift_spec.2.1 z
    rw [h,Complex.zero_im] at hz
    exact lt_irrefl _ hz
  constructor
  · intro x hx
    change (periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).mulVec x=0 at hx
    change (periodMatrix _ _ _).mulVec ((nativeMonodromyMatrix Center.Native.a₁).mulVec x)=0
    rw [nativeMonodromyMatrix_first,scalarLift_spec.2.2.2.1,firstAffineFunction_spec.2.2.1,
      (nativeShifted_second_equations c z).1,Matrix.mulVec_mulVec,first_covariance _ _ _ ht,
      ← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  · intro x hx
    change (periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).mulVec x=0 at hx
    change (periodMatrix _ _ _).mulVec ((nativeMonodromyMatrix Center.Native.a₂).mulVec x)=0
    rw [nativeMonodromyMatrix_second,scalarLift_spec.2.2.2.2,firstAffineFunction_spec.2.2.2,
      (nativeShifted_second_equations c z).2,Matrix.mulVec_mulVec,second_covariance _ _ _ ht,
      ← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]

private theorem nativePlane_covariance (c : ℂ) (g : Center.Native.Γ) (z : UpperHalfPlane)
    (x : Fin 4 → ℂ) (hx : x ∈ nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) :
    (nativeMonodromyMatrix g).mulVec x ∈ nativeGraphPlane (scalarLift (g•z)) (firstAffineFunction (g•z)) (shiftedSecond c (g•z)) := by
  induction g using Center.Native.gamma_induction generalizing z x with
  | h1 => simpa [nativeMonodromyMatrix_one] using hx
  | ha₁ => exact (nativePlane_generator_covariance c z).1 x hx
  | ha₂ => exact (nativePlane_generator_covariance c z).2 x hx
  | hmul a b ha hb =>
    rw [nativeMonodromyMatrix_mul,← Matrix.mulVec_mulVec,mul_smul]
    exact ha _ _ (hb _ _ hx)

def constructedPeriodInput (c : ℂ) (hc : AdmissibleConstant c) : PeriodInput where
  periods := ofQuotientMatrices baseAtlas realForm (nativeMatrixInput c hc)
  covariance := by
    intro g z x hx
    obtain ⟨y,hy,rfl⟩ := hx
    change complexify realForm realForm (monodromy g) y ∈ nativeGraphPlane _ _ _
    rw [nativeMonodromyMatrix_apply]
    exact nativePlane_covariance c g z y hy

def constructedQuotientFrame (c : ℂ) (hc : AdmissibleConstant c) : QuotientFrame (constructedPeriodInput c hc).periods where
  domain := ⊤
  matrix := fun z => nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)
  holomorphic := (nativePeriod_holomorphic c).contMDiffOn
  surjective := fun z _ => ((nativePeriod_real_bijective c hc z).2.of_comp)
  kernel := fun _ _ => rfl

theorem constructedPeriodInput_kernel (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    (constructedPeriodInput c hc).periods.plane z = nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := rfl

theorem constructedPeriodInput_equivariant (c : ℂ) (hc : AdmissibleConstant c)
    (g : Center.Native.Γ) (z : UpperHalfPlane) :
    (constructedPeriodInput c hc).periods.plane (g • z) =
      ((constructedPeriodInput c hc).periods.plane z).map (complexify realForm realForm (monodromy g)).toLinearMap := by
  apply le_antisymm
  · intro x hx
    refine ⟨(nativeMonodromyMatrix g⁻¹).mulVec x,?_,?_⟩
    · rw [constructedPeriodInput_kernel]
      have h := nativePlane_covariance c g⁻¹ (g•z) x hx
      simpa only [inv_smul_smul,SetLike.mem_coe] using h
    · change complexify realForm realForm (monodromy g) ((nativeMonodromyMatrix g⁻¹).mulVec x)=x
      rw [nativeMonodromyMatrix_apply,Matrix.mulVec_mulVec,← nativeMonodromyMatrix_mul,
        mul_inv_cancel,nativeMonodromyMatrix_one,Matrix.one_mulVec]
  · exact (constructedPeriodInput c hc).covariance g z

theorem constructedPeriodInput_indefinite (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    (∀ x ∈ (constructedPeriodInput c hc).periods.plane z,
      ∀ y ∈ (constructedPeriodInput c hc).periods.plane z, nativeForm x y=0) ∧
    HasHermitianInertia (fun x y : (constructedPeriodInput c hc).periods.plane z =>
      Complex.I*nativeForm x.val (fun i => conj (y.val i))) 1 1 := by
  rw [constructedPeriodInput_kernel]
  refine ⟨?_,(native_hermitian_signature _ _ _ (scalarLift_spec.2.1 z) ((admissibleConstant_iff c).mp hc z)).1⟩
  intro x hx y hy
  rw [nativeGraphPlane_mem] at hx hy
  dsimp [nativeForm]
  rw [hx.1,hx.2,hy.1,hy.2]
  ring

theorem constructedPeriodInput_stabilizer (c : ℂ) (hc : AdmissibleConstant c)
    (z : UpperHalfPlane) (g : Center.Native.Γ) (hg : g • z=z) :
    ((constructedPeriodInput c hc).periods.plane z).map (complexify realForm realForm (monodromy g)).toLinearMap =
      (constructedPeriodInput c hc).periods.plane z := by
  rw [← constructedPeriodInput_equivariant,hg]

theorem firstAffineFunction_fixed_values :
    firstAffineFunction nativeFirstPoint = 1/(1+modularFirstPoint.val) ∧
    firstAffineFunction nativeSecondPoint = (1+Complex.I)/2 ∧
    2-6*(1-firstAffineFunction nativeFirstPoint)^2/scalarLift nativeFirstPoint = 0 ∧
    -3-6*firstAffineFunction nativeSecondPoint^2/scalarLift nativeSecondPoint = 0 := by
  have ht : modularFirstPoint.val ≠ 0 := by
    intro h
    have hi : modularFirstPoint.val.im<0 := modularFirstPoint.property
    rw [h,Complex.zero_im] at hi
    exact lt_irrefl _ hi
  have ht1 : 1+modularFirstPoint.val ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im,Complex.one_im,Complex.zero_im,zero_add] at hi
    exact (ne_of_lt modularFirstPoint.property) hi
  have h1 := firstAffineFunction_spec.2.2.1 nativeFirstPoint
  have h2 := firstAffineFunction_spec.2.2.2 nativeSecondPoint
  rw [nativeVertices_fixed.1,scalarLift_finite_marking.1] at h1
  rw [nativeVertices_fixed.2,scalarLift_finite_marking.2.1] at h2
  refine ⟨?_,?_,?_,?_⟩
  · apply (eq_div_iff ht1).mpr
    have h := (eq_div_iff ht).mp h1
    linear_combination h
  · change firstAffineFunction nativeSecondPoint=1+firstAffineFunction nativeSecondPoint/(-Complex.I) at h2
    have hi : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    field_simp at h2
    apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    linear_combination (1-Complex.I)*h2 + (firstAffineFunction nativeSecondPoint-1)*Complex.I_mul_I
  · have h := secondAffineFunction_spec.1.2.2.1 nativeFirstPoint
    rw [nativeVertices_fixed.1,sub_self] at h
    exact h.symm
  · have h := secondAffineFunction_spec.1.2.2.2 nativeSecondPoint
    rw [nativeVertices_fixed.2,sub_self] at h
    exact h.symm

private def nativeTriangularEquiv (a b : ℂ) (ha : a ≠ 0) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![a*v 0,b*v 0+v 1]
  invFun v := ![v 0/a,v 1-b*(v 0/a)]
  left_inv v := by funext i; fin_cases i <;> simp [ha]
  right_inv v := by funext i; fin_cases i <;> simp [div_eq_mul_inv,mul_comm,ha]
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private theorem nativeTriangular_diagonal (a b : ℂ) (ha : a ≠ 0) (h1 : a ≠ 1) (v : Fin 2 → ℂ) :
    nativeTriangularEquiv 1 (-b/(a-1)) one_ne_zero (nativeTriangularEquiv a b ha v)=
      ![a*(nativeTriangularEquiv 1 (-b/(a-1)) one_ne_zero v) 0,
        (nativeTriangularEquiv 1 (-b/(a-1)) one_ne_zero v) 1] := by
  funext i
  fin_cases i <;> simp [nativeTriangularEquiv]
  field_simp [sub_ne_zero.mpr h1]
  ring

private theorem nativeFirst_character :
    -1/scalarLift nativeFirstPoint=Complex.exp (4*Real.pi*Complex.I/3) := by
  rw [scalarLift_finite_marking.1]
  have he : 4*(Real.pi:ℂ)*Complex.I/3 = ((Real.pi/3+Real.pi : ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I,Real.cos_add_pi,Real.sin_add_pi,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  have hr : (Real.sqrt 3 : ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ht : modularFirstPoint.val ≠ 0 := by
    intro h
    have hi : modularFirstPoint.val.im<0 := modularFirstPoint.property
    rw [h,Complex.zero_im] at hi
    exact lt_irrefl _ hi
  apply (div_eq_iff ht).mpr
  change (-1:ℂ)=_ *((1-Complex.I*Real.sqrt 3)/2)
  push_cast
  calc
    (-1:ℂ)=(-1-(Real.sqrt 3 : ℂ)^2)/4 := by rw [hr]; norm_num
    _ = _ := by ring_nf; simp [Complex.I_sq]; ring

private theorem nativeSecond_character : 1/scalarLift nativeSecondPoint=Complex.I := by
  rw [scalarLift_finite_marking.2.1]
  simp

theorem finite_quotient_characters (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ R₁ R₂ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
      (∀ x, nativePeriodMap (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint)
        (shiftedSecond c nativeFirstPoint) ((Center.Native.A₁.map (Int.cast : ℤ → ℂ)).mulVec x) =
        R₁ (nativePeriodMap (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint) (shiftedSecond c nativeFirstPoint) x)) ∧
      (∀ x, nativePeriodMap (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint)
        (shiftedSecond c nativeSecondPoint) ((Center.Native.A₂.map (Int.cast : ℤ → ℂ)).mulVec x) =
        R₂ (nativePeriodMap (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint) (shiftedSecond c nativeSecondPoint) x)) ∧
      ∃ e₁ e₂ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
        (∀ v, e₁ (R₁ v) = ![Complex.exp (4*Real.pi*Complex.I/3)*(e₁ v) 0,(e₁ v) 1]) ∧
        (∀ v, e₂ (R₂ v) = ![Complex.I*(e₂ v) 0,(e₂ v) 1]) := by
  have ht (z : UpperHalfPlane) : scalarLift z ≠ 0 := by
    intro h
    have hi := scalarLift_spec.2.1 z
    rw [h,Complex.zero_im] at hi
    exact lt_irrefl _ hi
  let a := -1/scalarLift nativeFirstPoint
  let b := (1-firstAffineFunction nativeFirstPoint)/scalarLift nativeFirstPoint
  let d := 1/scalarLift nativeSecondPoint
  let e := -firstAffineFunction nativeSecondPoint/scalarLift nativeSecondPoint
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) (ht _)
  have hd : d ≠ 0 := div_ne_zero one_ne_zero (ht _)
  have ha1 : a ≠ 1 := by
    intro h
    have he := (div_eq_iff (ht nativeFirstPoint)).mp h
    have hi := congrArg Complex.im he
    simp only [one_mul,Complex.neg_im,Complex.one_im,neg_zero] at hi
    exact (ne_of_lt (scalarLift_spec.2.1 _)) hi.symm
  have hd1 : d ≠ 1 := by
    change 1/scalarLift nativeSecondPoint ≠ 1
    rw [nativeSecond_character]
    norm_num [Complex.ext_iff]
  refine ⟨nativeTriangularEquiv a b ha,nativeTriangularEquiv d e hd,?_,?_,
    nativeTriangularEquiv 1 (-b/(a-1)) one_ne_zero,
    nativeTriangularEquiv 1 (-e/(d-1)) one_ne_zero,?_,?_⟩
  · intro x
    have hm := first_covariance (scalarLift nativeFirstPoint) (firstAffineFunction nativeFirstPoint)
      (shiftedSecond c nativeFirstPoint) (ht _)
    rw [← scalarLift_spec.2.2.2.1 nativeFirstPoint,← firstAffineFunction_spec.2.2.1 nativeFirstPoint,
      ← (nativeShifted_second_equations c nativeFirstPoint).1,nativeVertices_fixed.1] at hm
    change (periodMatrix _ _ _).mulVec ((Center.Native.A₁.map (Int.cast : ℤ → ℂ)).mulVec x)=_
    rw [Matrix.mulVec_mulVec,hm,← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> simp [nativeTriangularEquiv,a,b,nativePeriodMap_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    left
    simpa only [nativeVertices_fixed.1] using firstAffineFunction_spec.2.2.1 nativeFirstPoint
  · intro x
    have hm := second_covariance (scalarLift nativeSecondPoint) (firstAffineFunction nativeSecondPoint)
      (shiftedSecond c nativeSecondPoint) (ht _)
    rw [← scalarLift_spec.2.2.2.2 nativeSecondPoint,← firstAffineFunction_spec.2.2.2 nativeSecondPoint,
      ← (nativeShifted_second_equations c nativeSecondPoint).2,nativeVertices_fixed.2] at hm
    change (periodMatrix _ _ _).mulVec ((Center.Native.A₂.map (Int.cast : ℤ → ℂ)).mulVec x)=_
    rw [Matrix.mulVec_mulVec,hm,← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> simp [nativeTriangularEquiv,d,e,nativePeriodMap_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · intro v
    have h := nativeTriangular_diagonal a b ha ha1 v
    rw [h]
    exact congrArg (fun k : ℂ => ![k*(nativeTriangularEquiv 1 (-b/(a-1)) one_ne_zero v) 0,
      (nativeTriangularEquiv 1 (-b/(a-1)) one_ne_zero v) 1]) nativeFirst_character
  · intro v
    have h := nativeTriangular_diagonal d e hd hd1 v
    rw [h]
    exact congrArg (fun k : ℂ => ![k*(nativeTriangularEquiv 1 (-e/(d-1)) one_ne_zero v) 0,
      (nativeTriangularEquiv 1 (-e/(d-1)) one_ne_zero v) 1]) nativeSecond_character

end Center.Native.Complex
end
