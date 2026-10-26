/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.BranchedCover

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry

def lowerHalfPlaneOpen : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z.im < 0},isOpen_lt Complex.continuous_im continuous_const⟩
abbrev LowerHalfPlane := lowerHalfPlaneOpen

def lowerAtlas : Atlas ℂ LowerHalfPlane where
  charts := inferInstance
  manifold := by infer_instance

/-- Multiplicity of a map into the lower half-plane is the multiplicity of its complex values. -/
theorem lowerAtlas_curveMultiplicity {X : Type*} [TopologicalSpace X] (a : Atlas ℂ X)
    (f : X → LowerHalfPlane) (x : X) :
    curveMultiplicity a lowerAtlas f x =
      curveMultiplicity a ⟨complexCharts, by infer_instance⟩ (fun y => (f y : ℂ)) x := rfl

def lowerToUpper : LowerHalfPlane ≃ₜ UpperHalfPlane where
  toFun z := ⟨-z.val,by change 0 < -z.val.im; exact neg_pos.mpr z.property⟩
  invFun z := ⟨-(z:ℂ),by change -(z:ℂ).im < 0; exact neg_neg_of_pos z.im_pos⟩
  left_inv z := by apply Subtype.ext; exact neg_neg z.val
  right_inv z := by apply UpperHalfPlane.ext; exact neg_neg (z:ℂ)
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr continuous_subtype_val.neg
  continuous_invFun := continuous_induced_rng.mpr UpperHalfPlane.continuous_coe.neg

theorem lowerToUpper_biholomorphic : Bihol lowerAtlas.charts upperAtlas.charts lowerToUpper := by
  constructor
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 lowerToUpper
    have he : (fun z : LowerHalfPlane => UpperHalfPlane.ofComplex (-z.val)) = lowerToUpper :=
      funext (fun z => UpperHalfPlane.ofComplex_apply (lowerToUpper z))
    rw [← he]
    intro z
    exact (UpperHalfPlane.contMDiffAt_ofComplex (lowerToUpper z).im_pos).comp z
      (contMDiff_subtype_val.neg.contMDiffAt)
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 lowerToUpper.symm
    have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ lowerToUpper.symm := by
      apply (ContMDiff.subtypeVal_comp_iff lowerHalfPlaneOpen lowerToUpper.symm).mp
      exact UpperHalfPlane.contMDiff_coe.neg
    exact h.of_le (by simp)

/-- A lower-half-plane point is nonzero. -/
theorem lower_ne_zero (z : LowerHalfPlane) : z.val ≠ 0 := by
  intro he
  have hi : z.val.im < 0 := z.property
  rw [he,Complex.zero_im] at hi
  exact lt_irrefl _ hi

/-- A lower-half-plane point differs from one. -/
theorem lower_one_sub_ne_zero (z : LowerHalfPlane) : 1-z.val ≠ 0 := by
  intro he
  have hi : z.val.im < 0 := z.property
  have hre := congrArg Complex.im (sub_eq_zero.mp he)
  rw [Complex.one_im] at hre
  linarith

/-- The three rational maps have negative imaginary part in the lower half-plane. -/
private theorem lower_generator_im (z : LowerHalfPlane) :
    ((z.val-1)/z.val).im < 0 ∧ (1/(1-z.val)).im < 0 ∧ (-1/z.val).im < 0 := by
  have hz : z.val.im < 0 := z.property
  have hn := Complex.normSq_pos.mpr (lower_ne_zero z)
  have hd := Complex.normSq_pos.mpr (lower_one_sub_ne_zero z)
  simp only [Complex.div_im,Complex.sub_im,Complex.sub_re,Complex.one_im,Complex.one_re,
    Complex.neg_im,Complex.neg_re,sub_zero,zero_mul,neg_zero,one_mul,neg_neg]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = z.val.im / Complex.normSq z.val := by ring
      _ < 0 := div_neg_of_neg_of_pos hz hn
  · calc
      _ = z.val.im / Complex.normSq (1-z.val) := by ring
      _ < 0 := div_neg_of_neg_of_pos hz hd
  · calc
      _ = z.val.im / Complex.normSq z.val := by ring
      _ < 0 := div_neg_of_neg_of_pos hz hn

def lowerFirst : LowerHalfPlane ≃ₜ LowerHalfPlane where
  toFun z := ⟨(z.val-1)/z.val,(lower_generator_im z).1⟩
  invFun z := ⟨1/(1-z.val),(lower_generator_im z).2.1⟩
  left_inv z := by apply Subtype.ext; dsimp; field_simp [lower_ne_zero z]; ring
  right_inv z := by apply Subtype.ext; dsimp; field_simp [lower_one_sub_ne_zero z]; ring
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_subtype_val.sub continuous_const).div continuous_subtype_val lower_ne_zero)
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_const.div (continuous_const.sub continuous_subtype_val) lower_one_sub_ne_zero)

def lowerSecond : LowerHalfPlane ≃ₜ LowerHalfPlane where
  toFun z := ⟨-1/z.val,(lower_generator_im z).2.2⟩
  invFun z := ⟨-1/z.val,(lower_generator_im z).2.2⟩
  left_inv z := by apply Subtype.ext; dsimp; field_simp
  right_inv z := by apply Subtype.ext; dsimp; field_simp
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_const.div continuous_subtype_val lower_ne_zero)
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_const.div continuous_subtype_val lower_ne_zero)

def ModularLowerGroup : Subgroup (LowerHalfPlane ≃ₜ LowerHalfPlane) := Subgroup.closure {lowerFirst,lowerSecond}

instance modularUpperAction : MulAction ModularLowerGroup UpperHalfPlane where
  smul g z := lowerToUpper (g.val (lowerToUpper.symm z))
  one_smul z := lowerToUpper.apply_symm_apply z
  mul_smul g h z := by
    change lowerToUpper (g.val (h.val (lowerToUpper.symm z))) =
      lowerToUpper (g.val (lowerToUpper.symm (lowerToUpper (h.val (lowerToUpper.symm z)))))
    rw [lowerToUpper.symm_apply_apply]

def modularFirstPoint : LowerHalfPlane := ⟨(1-Complex.I*Real.sqrt 3)/2,by
  change ((1-Complex.I*Real.sqrt 3)/2 : ℂ).im < 0
  simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.one_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,one_mul,zero_mul,add_zero,zero_add,zero_sub]
  have hs : 0 < Real.sqrt 3 := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hs) (by norm_num)⟩
def modularSecondPoint : LowerHalfPlane := ⟨-Complex.I,by change (-Complex.I).im < 0; norm_num⟩
def modularReflectionS (z : ℂ) : ℂ := 1/conj z
def modularReflectionU (z : ℂ) : ℂ := 1-conj z
def modularReflectionV (z : ℂ) : ℂ := -conj z

/-- Every modular matrix acts continuously on the upper half-plane. -/
instance modularMatrix_continuous : ContinuousConstSMul (Matrix.SpecialLinearGroup (Fin 2) ℤ) UpperHalfPlane where
  continuous_const_smul g := by
    change Continuous (fun z : UpperHalfPlane => Matrix.SpecialLinearGroup.mapGL ℝ g • z)
    exact continuous_const_smul _

/-- The modular matrix action transported to the lower half-plane. -/
private def modularLowerMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ →* (LowerHalfPlane ≃ₜ LowerHalfPlane) where
  toFun g := (lowerToUpper.trans (Homeomorph.smul g)).trans lowerToUpper.symm
  map_one' := by ext z; simp
  map_mul' g h := by
    apply Homeomorph.ext
    intro z
    change lowerToUpper.symm ((g*h) • lowerToUpper z) =
      lowerToUpper.symm (g • lowerToUpper (lowerToUpper.symm (h • lowerToUpper z)))
    rw [lowerToUpper.apply_symm_apply,mul_smul]

private theorem modularLowerMatrix_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : LowerHalfPlane) :
    modularLowerMatrix g z = lowerToUpper.symm (g • lowerToUpper z) := rfl

/-- The matrix `S` acts by the second lower generator. -/
private theorem modularLowerMatrix_S : modularLowerMatrix ModularGroup.S = lowerSecond := by
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  rw [modularLowerMatrix_apply,UpperHalfPlane.modular_S_smul]
  change -(-(-z.val))⁻¹ = -1/z.val
  simp only [neg_div,one_div,inv_neg,neg_neg]

/-- The inverse translation followed by `S` acts by the first lower generator. -/
private theorem modularLowerMatrix_first : modularLowerMatrix (ModularGroup.T⁻¹*ModularGroup.S) = lowerFirst := by
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  rw [modularLowerMatrix_apply,mul_smul]
  change -(ModularGroup.T⁻¹ • (ModularGroup.S • lowerToUpper z) : UpperHalfPlane).coe = (z.val-1)/z.val
  have he := ModularGroup.coe_T_zpow_smul_eq (ModularGroup.S • lowerToUpper z) (n := -1)
  rw [zpow_neg_one] at he
  rw [he,UpperHalfPlane.modular_S_smul]
  change -((-(-z.val))⁻¹+(-1:ℤ)) = (z.val-1)/z.val
  push_cast
  field_simp [lower_ne_zero z]
  ring

/-- The image of the translation matrix is a product of the two lower generators. -/
private theorem modularLowerMatrix_T : modularLowerMatrix ModularGroup.T = (lowerFirst*lowerSecond)⁻¹ := by
  have hS : modularLowerMatrix (ModularGroup.S*ModularGroup.S) = 1 := by
    rw [map_mul,modularLowerMatrix_S]
    apply Homeomorph.ext
    intro z
    apply Subtype.ext
    change -1/(-1/z.val) = z.val
    field_simp
  have h : lowerFirst*lowerSecond = modularLowerMatrix ModularGroup.T⁻¹ := by
    rw [← modularLowerMatrix_first,← modularLowerMatrix_S,← map_mul,mul_assoc,map_mul,hS,mul_one]
  rw [h,map_inv,inv_inv]

/-- Every modular matrix acts through the generated lower group. -/
private theorem modularLowerMatrix_mem (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    modularLowerMatrix g ∈ ModularLowerGroup := by
  have h : Subgroup.closure {ModularGroup.S,ModularGroup.T} ≤
      ModularLowerGroup.comap modularLowerMatrix := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · change modularLowerMatrix ModularGroup.S ∈ ModularLowerGroup
      rw [modularLowerMatrix_S]
      exact Subgroup.subset_closure (by simp)
    · have he := Set.mem_singleton_iff.mp ha
      subst a
      change modularLowerMatrix ModularGroup.T ∈ ModularLowerGroup
      rw [modularLowerMatrix_T]
      exact inv_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
  rw [SpecialLinearGroup.SL2Z_generators] at h
  exact h (by trivial)

/-- The modular matrix image is the generated lower homeomorphism group. -/
private theorem modularLowerMatrix_range : modularLowerMatrix.range = ModularLowerGroup := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact modularLowerMatrix_mem g
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact ⟨ModularGroup.T⁻¹*ModularGroup.S,modularLowerMatrix_first⟩
    · exact ⟨ModularGroup.S,modularLowerMatrix_S.trans (Set.mem_singleton_iff.mp hg).symm⟩

/-- The surjection from modular matrices to the generated lower group. -/
private def modularMatrixProjection : Matrix.SpecialLinearGroup (Fin 2) ℤ →* ModularLowerGroup :=
  modularLowerMatrix.codRestrict _ modularLowerMatrix_mem

private theorem modularMatrixProjection_surjective : Function.Surjective modularMatrixProjection := by
  intro g
  have hg : g.val ∈ modularLowerMatrix.range := modularLowerMatrix_range.symm ▸ g.property
  obtain ⟨m,hm⟩ := hg
  exact ⟨m,Subtype.ext hm⟩

private theorem modularMatrixProjection_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    modularMatrixProjection g • z = g • z := by
  change lowerToUpper (lowerToUpper.symm (g • lowerToUpper (lowerToUpper.symm z))) = g • z
  rw [lowerToUpper.apply_symm_apply,lowerToUpper.apply_symm_apply]

/-- Modular matrices act properly discontinuously on the upper half-plane. -/
instance modularMatrix_proper : ProperlyDiscontinuousSMul (Matrix.SpecialLinearGroup (Fin 2) ℤ) UpperHalfPlane := by
  let f := (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
    Matrix.GeneralLinearGroup (Fin 2) ℝ).rangeRestrict
  have hi : Function.Injective f := by
    intro a b h
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_mapGLInt.injective (congrArg Subtype.val h)
  constructor
  intro K L hK hL
  have hf := @finite_disjoint_inter_image
    (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
      Matrix.GeneralLinearGroup (Fin 2) ℝ).range UpperHalfPlane _ _ _ K L hK hL
  apply (hf.preimage hi.injOn).subset
  intro g hg
  exact hg

/-- The generated modular group acts properly discontinuously. -/
instance modularLowerGroup_proper : ProperlyDiscontinuousSMul ModularLowerGroup UpperHalfPlane := by
  constructor
  intro K L hK hL
  have hf := @finite_disjoint_inter_image (Matrix.SpecialLinearGroup (Fin 2) ℤ)
    UpperHalfPlane _ _ _ K L hK hL
  apply (hf.image modularMatrixProjection).subset
  intro g hg
  obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
  refine ⟨m,?_,rfl⟩
  rcases hg with ⟨z,⟨w,hw,rfl⟩,hz⟩
  change modularMatrixProjection m • w ∈ L at hz
  rw [modularMatrixProjection_smul] at hz
  exact ⟨m • w,⟨w,hw,rfl⟩,hz⟩

/-- The generated homeomorphism group acts faithfully. -/
instance modularLowerGroup_faithful : FaithfulSMul ModularLowerGroup UpperHalfPlane where
  eq_of_smul_eq_smul {g h} he := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    apply lowerToUpper.injective
    have hx := he (lowerToUpper z)
    change lowerToUpper (g.val (lowerToUpper.symm (lowerToUpper z))) =
      lowerToUpper (h.val (lowerToUpper.symm (lowerToUpper z))) at hx
    rw [lowerToUpper.symm_apply_apply] at hx
    exact hx

/-- Every modular group element acts holomorphically. -/
private theorem modularLowerGroup_holomorphic (g : ModularLowerGroup) :
    Hol upperAtlas.charts upperAtlas.charts (fun z => g • z) := by
  obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
  change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => modularMatrixProjection m • z)
  simp only [modularMatrixProjection_smul]
  change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1
    (fun z : UpperHalfPlane => Matrix.SpecialLinearGroup.mapGL ℝ m • z)
  exact UpperHalfPlane.contMDiff_smul (by simp)

/-- The reflection in the imaginary axis of the upper half-plane. -/
private def modularAxisReflection : UpperHalfPlane ≃ₜ UpperHalfPlane where
  toFun z := ⟨-conj (z:ℂ),by simpa using z.im_pos⟩
  invFun z := ⟨-conj (z:ℂ),by simpa using z.im_pos⟩
  left_inv z := by apply UpperHalfPlane.ext; simp
  right_inv z := by apply UpperHalfPlane.ext; simp
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).neg
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).neg

private theorem modularAxisReflection_involution (z : UpperHalfPlane) :
    modularAxisReflection (modularAxisReflection z) = z := modularAxisReflection.left_inv z

/-- The geodesic side reflections of the modular triangle. -/
private def modularSideReflection : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane :=
  ![modularAxisReflection.trans (Homeomorph.smul ModularGroup.T⁻¹),
    modularAxisReflection.trans (Homeomorph.smul ModularGroup.S),modularAxisReflection]

private theorem modularSideReflection_coe (z : UpperHalfPlane) :
    (modularSideReflection 0 z : ℂ) = -1-conj (z:ℂ) ∧
    (modularSideReflection 1 z : ℂ) = 1/conj (z:ℂ) ∧
    (modularSideReflection 2 z : ℂ) = -conj (z:ℂ) := by
  refine ⟨?_,?_,rfl⟩
  · change (ModularGroup.T⁻¹ • modularAxisReflection z : UpperHalfPlane).coe = _
    have he := ModularGroup.coe_T_zpow_smul_eq (modularAxisReflection z) (n := -1)
    rw [zpow_neg_one] at he
    rw [he]
    change -conj (z:ℂ)+(-1:ℤ) = -1-conj (z:ℂ)
    push_cast
    ring
  · rw [show modularSideReflection 1 z = ModularGroup.S • modularAxisReflection z from rfl,
      UpperHalfPlane.modular_S_smul]
    change (-(-conj (z:ℂ)))⁻¹ = 1/conj (z:ℂ)
    simp

private theorem modularSideReflection_involution (i : Fin 3) (z : UpperHalfPlane) :
    modularSideReflection i (modularSideReflection i z) = z := by
  fin_cases i
  · apply UpperHalfPlane.ext
    change (modularSideReflection 0 (modularSideReflection 0 z) : ℂ) = (z:ℂ)
    rw [(modularSideReflection_coe _).1,(modularSideReflection_coe _).1]
    simp
  · apply UpperHalfPlane.ext
    change (modularSideReflection 1 (modularSideReflection 1 z) : ℂ) = (z:ℂ)
    rw [(modularSideReflection_coe _).2.1,(modularSideReflection_coe _).2.1]
    simp
  · exact modularAxisReflection.left_inv z

private theorem modularSideReflection_antiMobius (i : Fin 3) :
    ∃ a b c d : ℝ, a*d-b*c < 0 ∧ ∀ z : UpperHalfPlane,
      (modularSideReflection i z : ℂ) = (a*conj (z:ℂ)+b)/(c*conj (z:ℂ)+d) := by
  fin_cases i
  · refine ⟨-1,-1,0,1,by norm_num,?_⟩
    intro z
    change (modularSideReflection 0 z : ℂ) = _
    rw [(modularSideReflection_coe _).1]
    push_cast
    ring
  · refine ⟨0,1,1,0,by norm_num,?_⟩
    intro z
    simpa using (modularSideReflection_coe z).2.1
  · refine ⟨-1,0,0,1,by norm_num,?_⟩
    intro z
    simpa using (modularSideReflection_coe z).2.2

/-- A real shear straightening the circular side of the modular triangle. -/
private def modularStripMap : ℂ ≃ₜ ℂ where
  toFun z := ((-2*z.re:ℝ):ℂ) + ((z.im-Real.sqrt (1-z.re^2):ℝ):ℂ)*Complex.I
  invFun w := ((-w.re/2:ℝ):ℂ) + ((w.im+Real.sqrt (1-(-w.re/2)^2):ℝ):ℂ)*Complex.I
  left_inv z := by
    apply Complex.ext <;> simp <;> ring
  right_inv w := by
    apply Complex.ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem modularStripMap_re (z : ℂ) : (modularStripMap z).re = -2*z.re := by simp [modularStripMap]
private theorem modularStripMap_im (z : ℂ) : (modularStripMap z).im = z.im-Real.sqrt (1-z.re^2) := by simp [modularStripMap]

/-- The open modular half-domain in the upper half-plane. -/
private def modularTriangleChamber : TopologicalSpace.Opens UpperHalfPlane :=
  ⟨{z | -(1/2:ℝ) < (z:ℂ).re ∧ (z:ℂ).re < 0 ∧ 1 < ‖(z:ℂ)‖},
    (isOpen_lt continuous_const (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)).inter
      ((isOpen_lt (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_coe.norm))⟩

/-- The closed modular half-domain. -/
private def modularClosedHalf : Set UpperHalfPlane :=
  {z | -(1/2:ℝ) ≤ (z:ℂ).re ∧ (z:ℂ).re ≤ 0 ∧ 1 ≤ ‖(z:ℂ)‖}

private theorem modular_norm_sqrt (z : UpperHalfPlane) (h₀ : -(1/2:ℝ) ≤ (z:ℂ).re)
    (h₁ : (z:ℂ).re ≤ 0) :
    (1 ≤ ‖(z:ℂ)‖ ↔ Real.sqrt (1-(z:ℂ).re^2) ≤ (z:ℂ).im) ∧
    (1 < ‖(z:ℂ)‖ ↔ Real.sqrt (1-(z:ℂ).re^2) < (z:ℂ).im) := by
  have hs : 0 ≤ 1-(z:ℂ).re^2 := by nlinarith
  have hsq := Real.sq_sqrt hs
  have hn := norm_nonneg (z:ℂ)
  have hi : 0 < (z:ℂ).im := z.im_pos
  have he := Complex.sq_norm (z:ℂ)
  rw [Complex.normSq_apply] at he
  have hp := Real.sqrt_nonneg (1-(z:ℂ).re^2)
  constructor <;> constructor <;> intro h <;> nlinarith

private theorem modularTriangleChamber_strip (z : UpperHalfPlane) :
    z ∈ modularTriangleChamber ↔
      0 < (modularStripMap (z:ℂ)).re ∧ (modularStripMap (z:ℂ)).re < 1 ∧
        0 < (modularStripMap (z:ℂ)).im := by
  rw [modularStripMap_re,modularStripMap_im]
  change (_ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    exact ⟨by linarith,by linarith,sub_pos.mpr ((modular_norm_sqrt z h₀.le h₁.le).2.mp h₂)⟩
  · rintro ⟨h₀,h₁,h₂⟩
    have h₀' : -(1/2:ℝ) < (z:ℂ).re := by linarith
    have h₁' : (z:ℂ).re < 0 := by linarith
    exact ⟨h₀',h₁',(modular_norm_sqrt z h₀'.le h₁'.le).2.mpr (sub_pos.mp h₂)⟩

private theorem modularClosedHalf_strip (z : UpperHalfPlane) :
    z ∈ modularClosedHalf ↔
      0 ≤ (modularStripMap (z:ℂ)).re ∧ (modularStripMap (z:ℂ)).re ≤ 1 ∧
        0 ≤ (modularStripMap (z:ℂ)).im := by
  rw [modularStripMap_re,modularStripMap_im]
  change (_ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    exact ⟨by linarith,by linarith,sub_nonneg.mpr ((modular_norm_sqrt z h₀ h₁).1.mp h₂)⟩
  · rintro ⟨h₀,h₁,h₂⟩
    have h₀' : -(1/2:ℝ) ≤ (z:ℂ).re := by linarith
    have h₁' : (z:ℂ).re ≤ 0 := by linarith
    exact ⟨h₀',h₁',(modular_norm_sqrt z h₀' h₁').1.mpr (sub_nonneg.mp h₂)⟩

/-- The closure of the modular triangle is its three weak inequalities. -/
private theorem modularTriangleChamber_closure : closure (modularTriangleChamber : Set UpperHalfPlane) = modularClosedHalf := by
  let f : UpperHalfPlane → ℝ × ℝ := fun z => Complex.equivRealProdCLM (modularStripMap (z:ℂ))
  have hf : Continuous f := Complex.equivRealProdCLM.continuous.comp
    (modularStripMap.continuous.comp UpperHalfPlane.continuous_coe)
  have ho : IsOpenMap f := Complex.equivRealProdCLM.toHomeomorph.isOpenMap.comp
    (modularStripMap.isOpenMap.comp UpperHalfPlane.isOpenEmbedding_coe.isOpenMap)
  have he : (modularTriangleChamber : Set UpperHalfPlane) = f ⁻¹' (Set.Ioo 0 1 ×ˢ Set.Ioi 0) := by
    ext z
    change (z ∈ modularTriangleChamber ↔ (0 < (modularStripMap (z:ℂ)).re ∧
      (modularStripMap (z:ℂ)).re < 1) ∧ 0 < (modularStripMap (z:ℂ)).im)
    simpa only [and_assoc] using modularTriangleChamber_strip z
  rw [he,← ho.preimage_closure_eq_closure_preimage hf,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1),closure_Ioi]
  ext z
  change ((0 ≤ (modularStripMap (z:ℂ)).re ∧ (modularStripMap (z:ℂ)).re ≤ 1) ∧
    0 ≤ (modularStripMap (z:ℂ)).im ↔ z ∈ modularClosedHalf)
  simpa only [and_assoc] using (modularClosedHalf_strip z).symm

/-- A point in the modular triangle. -/
private theorem modularTriangleChamber_nonempty : (modularTriangleChamber : Set UpperHalfPlane).Nonempty := by
  refine ⟨⟨(-1/4:ℂ)+2*Complex.I,by norm_num⟩,?_,?_,?_⟩
  · norm_num
  · norm_num
  · have h := Complex.abs_im_le_norm ((-1/4:ℂ)+2*Complex.I)
    norm_num at h ⊢
    linarith

/-- The first generator as an element of the modular homeomorphism group. -/
def modularFirstElement : ModularLowerGroup := ⟨lowerFirst,Subgroup.subset_closure (by simp)⟩
/-- The second generator as an element of the modular homeomorphism group. -/
def modularSecondElement : ModularLowerGroup := ⟨lowerSecond,Subgroup.subset_closure (by simp)⟩

private theorem modularMatrixProjection_first : modularMatrixProjection (ModularGroup.T⁻¹*ModularGroup.S) = modularFirstElement :=
  Subtype.ext modularLowerMatrix_first

private theorem modularMatrixProjection_S : modularMatrixProjection ModularGroup.S = modularSecondElement :=
  Subtype.ext modularLowerMatrix_S

private theorem modularMatrixProjection_T : modularMatrixProjection ModularGroup.T =
    (modularFirstElement*modularSecondElement)⁻¹ := Subtype.ext modularLowerMatrix_T

private theorem modularMatrixProjection_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    modularMatrixProjection (-g) = modularMatrixProjection g := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  simp only [modularMatrixProjection_smul,ModularGroup.SL_neg_smul]

private theorem modularTriangle_generators : Subgroup.closure {modularFirstElement,modularSecondElement} = ⊤ := by
  apply top_unique
  intro g _
  have h : ModularLowerGroup ≤ (Subgroup.closure {modularFirstElement,modularSecondElement}).map ModularLowerGroup.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨modularFirstElement,Subgroup.subset_closure (by simp),rfl⟩
    · exact ⟨modularSecondElement,Subgroup.subset_closure (by simp),(Set.mem_singleton_iff.mp hx).symm⟩
  obtain ⟨g',hg',he⟩ := h g.property
  exact (Subtype.ext he : g'=g) ▸ hg'

private theorem modularTriangle_products (z : UpperHalfPlane) :
    modularFirstElement • z = modularSideReflection 0 (modularSideReflection 1 z) ∧
    modularSecondElement • z = modularSideReflection 1 (modularSideReflection 2 z) := by
  constructor
  · rw [← modularMatrixProjection_first,modularMatrixProjection_smul,mul_smul]
    apply UpperHalfPlane.ext
    have he := ModularGroup.coe_T_zpow_smul_eq (ModularGroup.S • z) (n := -1)
    rw [zpow_neg_one] at he
    rw [he,UpperHalfPlane.modular_S_smul,(modularSideReflection_coe _).1,(modularSideReflection_coe _).2.1]
    simp only [map_div₀,map_inv₀,map_one,Complex.conj_conj,inv_neg,Int.cast_neg,Int.cast_one,one_div]
    ring
  · rw [← modularMatrixProjection_S,modularMatrixProjection_smul,UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    rw [(modularSideReflection_coe _).2.1,(modularSideReflection_coe _).2.2]
    simp

/-- The two elliptic generators have orders three and two. -/
theorem modularTriangle_orders : orderOf modularFirstElement = 3 ∧ orderOf modularSecondElement = 2 := by
  have h₁ : modularFirstElement^3=1 := by
    rw [← modularMatrixProjection_first,← map_pow]
    have he : (ModularGroup.T⁻¹*ModularGroup.S)^3 = 1 := by decide
    rw [he,map_one]
  have h₂ : modularSecondElement^2=1 := by
    rw [← modularMatrixProjection_S,← map_pow]
    have he : ModularGroup.S^2 = -1 := by decide
    rw [he,modularMatrixProjection_neg,map_one]
  have hn₁ : modularFirstElement ≠ 1 := by
    intro he
    have hz := congrArg (fun g : ModularLowerGroup => (g.val modularSecondPoint).val) he
    change ((-Complex.I)-1)/(-Complex.I) = -Complex.I at hz
    norm_num [Complex.ext_iff,Complex.div_re,Complex.normSq_apply] at hz
  have hn₂ : modularSecondElement ≠ 1 := by
    intro he
    let z : LowerHalfPlane := ⟨1-Complex.I,by change (1-Complex.I).im<0; norm_num⟩
    have hz := congrArg (fun g : ModularLowerGroup => (g.val z).val) he
    change -1/(1-Complex.I) = 1-Complex.I at hz
    norm_num [Complex.ext_iff,Complex.div_re,Complex.normSq_apply] at hz
  exact ⟨orderOf_eq_prime h₁ hn₁,orderOf_eq_prime h₂ hn₂⟩

/-- The three sides are two vertical geodesics and the unit semicircle. -/
private theorem modularSideReflection_fixed (z : UpperHalfPlane) :
    (modularSideReflection 0 z = z ↔ (z:ℂ).re = -(1/2:ℝ)) ∧
    (modularSideReflection 1 z = z ↔ ‖(z:ℂ)‖ = 1) ∧
    (modularSideReflection 2 z = z ↔ (z:ℂ).re = 0) := by
  refine ⟨?_,?_,?_⟩
  · rw [UpperHalfPlane.ext_iff,(modularSideReflection_coe _).1,Complex.ext_iff]
    simp only [Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im,neg_zero,zero_sub,neg_neg,eq_self,and_true]
    constructor <;> intro h <;> linarith
  · rw [UpperHalfPlane.ext_iff,(modularSideReflection_coe _).2.1,
      div_eq_iff (map_ne_zero (starRingEnd ℂ) |>.mpr z.ne_zero),Complex.mul_conj]
    have he : (1:ℂ) = Complex.normSq (z:ℂ) ↔ ‖(z:ℂ)‖ = 1 := by
      rw [← Complex.ofReal_one,Complex.ofReal_inj,← Complex.sq_norm]
      have hn := norm_nonneg (z:ℂ)
      constructor <;> intro h <;> nlinarith
    exact he
  · rw [UpperHalfPlane.ext_iff,(modularSideReflection_coe _).2.2,Complex.ext_iff]
    simp only [Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,neg_neg,eq_self,and_true]
    constructor <;> intro h <;> linarith

/-- The sides form the finite boundary of the modular triangle. -/
private theorem modularTriangle_edges : frontier (modularTriangleChamber : Set UpperHalfPlane) =
    closure (modularTriangleChamber : Set UpperHalfPlane) ∩ {z | ∃ i, modularSideReflection i z = z} := by
  rw [modularTriangleChamber.isOpen.frontier_eq,modularTriangleChamber_closure]
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    refine ⟨hz,?_⟩
    by_cases h₀ : (z:ℂ).re = -(1/2:ℝ)
    · exact ⟨0,(modularSideReflection_fixed z).1.mpr h₀⟩
    by_cases h₁ : (z:ℂ).re = 0
    · exact ⟨2,(modularSideReflection_fixed z).2.2.mpr h₁⟩
    refine ⟨1,(modularSideReflection_fixed z).2.1.mpr ?_⟩
    change ¬ (_ ∧ _ ∧ _) at hn
    have hp : -(1/2:ℝ) < (z:ℂ).re := lt_of_le_of_ne hz.1 (Ne.symm h₀)
    have hq : (z:ℂ).re < 0 := lt_of_le_of_ne hz.2.1 h₁
    exact le_antisymm (le_of_not_gt (fun hh => hn ⟨hp,hq,hh⟩)) hz.2.2
  · rintro ⟨hz,i,hi⟩
    refine ⟨hz,?_⟩
    intro hc
    change _ ∧ _ ∧ _ at hc
    fin_cases i
    · have he := (modularSideReflection_fixed z).1.mp hi
      linarith [hc.1]
    · have he := (modularSideReflection_fixed z).2.1.mp hi
      linarith [hc.2.2]
    · have he := (modularSideReflection_fixed z).2.2.mp hi
      linarith [hc.2.1]

/-- Translation pairs the left vertical side with its reflection. -/
private theorem modular_T_left (z : UpperHalfPlane) (hz : (z:ℂ).re = -(1/2:ℝ)) :
    ModularGroup.T • z = modularAxisReflection z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_T_smul]
  change 1+(z:ℂ) = -conj (z:ℂ)
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.intCast_re,Complex.intCast_im] <;> push_cast <;> linarith

private theorem modular_Tinv_right (z : UpperHalfPlane) (hz : (z:ℂ).re = (1/2:ℝ)) :
    ModularGroup.T⁻¹ • z = modularAxisReflection z := by
  apply UpperHalfPlane.ext
  have he := ModularGroup.coe_T_zpow_smul_eq z (n := -1)
  rw [zpow_neg_one] at he
  rw [he]
  change (z:ℂ)+(-1:ℤ) = -conj (z:ℂ)
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.intCast_re,Complex.intCast_im] <;> push_cast <;> linarith

/-- Inversion pairs the unit semicircle with its reflection. -/
private theorem modular_S_circle (z : UpperHalfPlane) (hz : ‖(z:ℂ)‖ = 1) :
    ModularGroup.S • z = modularAxisReflection z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  change (-(z:ℂ))⁻¹ = -conj (z:ℂ)
  rw [inv_neg,neg_inj,inv_eq_one_div,div_eq_iff z.ne_zero,mul_comm,Complex.mul_conj,← Complex.sq_norm,hz]
  norm_num

private theorem modularAxisReflection_re (z : UpperHalfPlane) :
    (modularAxisReflection z : ℂ).re = -(z:ℂ).re := by simp [modularAxisReflection]

private theorem modularAxisReflection_norm (z : UpperHalfPlane) :
    ‖(modularAxisReflection z : ℂ)‖ = ‖(z:ℂ)‖ := by simp [modularAxisReflection]

/-- The boundary identifications of the full modular fundamental domain. -/
private theorem modular_fd_pair (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane)
    (hz : z ∈ ModularGroup.fd) (hg : g • z ∈ ModularGroup.fd) :
    g • z = z ∨ ((|(z:ℂ).re| = 1/2 ∨ ‖(z:ℂ)‖ = 1) ∧ g • z = modularAxisReflection z) := by
  have hr : (UpperHalfPlane.ρ:ℂ).re = -(1/2:ℝ) := by norm_num [UpperHalfPlane.ρ]
  have hρ : (1:ℝ) +ᵥ UpperHalfPlane.ρ = modularAxisReflection UpperHalfPlane.ρ := by
    exact (UpperHalfPlane.modular_T_smul _).symm.trans (modular_T_left _ hr)
  have hT : ModularGroup.T • UpperHalfPlane.ρ = modularAxisReflection UpperHalfPlane.ρ := modular_T_left _ hr
  have hS : ModularGroup.S • UpperHalfPlane.ρ = modularAxisReflection UpperHalfPlane.ρ :=
    modular_S_circle _ UpperHalfPlane.norm_ρ
  have hTi : ModularGroup.T⁻¹ • modularAxisReflection UpperHalfPlane.ρ = UpperHalfPlane.ρ := by rw [← hT,inv_smul_smul]
  have hSi : ModularGroup.S • modularAxisReflection UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
    rw [modular_S_circle _ (by rw [modularAxisReflection_norm,UpperHalfPlane.norm_ρ]),modularAxisReflection_involution]
  have hbd : |(UpperHalfPlane.ρ:ℂ).re| = 1/2 := by rw [hr]; norm_num
  have hbdi : |(modularAxisReflection UpperHalfPlane.ρ:ℂ).re| = 1/2 := by rw [modularAxisReflection_re,abs_neg]; exact hbd
  rcases ModularGroup.cases_of_mem_fd_smul_mem_fd hz hg with h | h | h | h | h | h | h | h | h | h
  · rcases h with rfl | rfl <;> simp
  · rcases h with ⟨h,hr⟩
    have hrr : (z:ℂ).re = -(1/2:ℝ) := by change (z:ℂ).re = -1/2 at hr; linarith
    right
    refine ⟨Or.inl (by rw [hrr]; norm_num),?_⟩
    rcases h with rfl | rfl <;> simpa only [ModularGroup.SL_neg_smul] using modular_T_left z hrr
  · rcases h with ⟨h,hr⟩
    right
    refine ⟨Or.inl (by change |(z:ℂ).re|=1/2; rw [show (z:ℂ).re=1/2 from hr]; norm_num),?_⟩
    rcases h with rfl | rfl <;> simpa only [ModularGroup.SL_neg_smul] using modular_Tinv_right z hr
  · rcases h with ⟨h,hn⟩
    right
    refine ⟨Or.inr hn,?_⟩
    rcases h with rfl | rfl <;> simpa only [ModularGroup.SL_neg_smul] using modular_S_circle z hn
  · rcases h with ⟨h,rfl⟩
    rcases h with rfl | rfl <;> simp only [hρ,ModularGroup.SL_neg_smul,mul_smul,hSi,hT,true_or,eq_self]
  · rcases h with ⟨h,rfl⟩
    right
    refine ⟨Or.inl (by rw [hρ]; exact hbdi),?_⟩
    rcases h with rfl | rfl <;> simp only [hρ,ModularGroup.SL_neg_smul,mul_smul,hTi,hS,modularAxisReflection_involution]
  · rcases h with ⟨h,rfl⟩
    rcases h with rfl | rfl <;> simp only [hρ,ModularGroup.SL_neg_smul,mul_smul,hTi,hS,true_or,eq_self]
  · rcases h with ⟨h,rfl⟩
    rcases h with rfl | rfl <;> simp only [ModularGroup.SL_neg_smul,mul_smul,hT,hSi,true_or,eq_self]
  · rcases h with ⟨h,rfl⟩
    right
    refine ⟨Or.inl hbd,?_⟩
    rcases h with rfl | rfl <;> simp only [ModularGroup.SL_neg_smul,mul_smul,hT,hSi]
  · rcases h with ⟨h,rfl⟩
    rcases h with rfl | rfl <;> simp only [ModularGroup.SL_neg_smul,mul_smul,hS,hTi,true_or,eq_self]

/-- The straightened upper-half-plane coordinate. -/
private abbrev modularStrip (z : UpperHalfPlane) : ℂ := modularStripMap (z:ℂ)

private theorem modularStrip_continuous : Continuous modularStrip := modularStripMap.continuous.comp UpperHalfPlane.continuous_coe

private theorem modularStrip_embedding : Topology.IsEmbedding modularStrip := modularStripMap.isEmbedding.comp UpperHalfPlane.isEmbedding_coe

/-- Every point of the closed half-strip comes from the modular half-domain. -/
private theorem modularStrip_surjective (ξ : ℂ) (h₀ : 0 ≤ ξ.re) (h₁ : ξ.re ≤ 1) (h₂ : 0 ≤ ξ.im) :
    ∃ z ∈ modularClosedHalf, modularStrip z = ξ := by
  have hs : 0 < 1-(-ξ.re/2)^2 := by nlinarith
  have hi : 0 < (modularStripMap.symm ξ).im := by
    change 0 < (((-ξ.re/2:ℝ):ℂ)+((ξ.im+Real.sqrt (1-(-ξ.re/2)^2):ℝ):ℂ)*Complex.I).im
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    exact add_pos_of_nonneg_of_pos h₂ (Real.sqrt_pos.mpr hs)
  let z : UpperHalfPlane := ⟨modularStripMap.symm ξ,hi⟩
  have he : modularStrip z = ξ := modularStripMap.apply_symm_apply ξ
  refine ⟨z,?_,he⟩
  rw [modularClosedHalf_strip]
  change 0 ≤ (modularStrip z).re ∧ (modularStrip z).re ≤ 1 ∧ 0 ≤ (modularStrip z).im
  rw [he]
  exact ⟨h₀,h₁,h₂⟩

/-- A bounded triangular coordinate on the closed modular half-domain. -/
private def modularTrianglePack (z : modularClosedHalf) : UpperHalfPlane :=
  ⟨((modularStrip z.val).re / ((1:ℝ)*(1+(modularStrip z.val).im)) : ℝ) +
    ((1 / (1+(modularStrip z.val).im) : ℝ) : ℂ)*Complex.I,by
      have hi := ((modularClosedHalf_strip z.val).mp z.property).2.2
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
      positivity⟩

/-- The inverse real coordinates of the bounded triangular map. -/
private def modularTriangleUnpack (w : UpperHalfPlane) : ℂ :=
  (((1:ℝ)*(w:ℂ).re/(w:ℂ).im : ℝ) : ℂ) +
    ((1/(w:ℂ).im-1 : ℝ) : ℂ)*Complex.I

private theorem modularTrianglePack_continuous : Continuous modularTrianglePack := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hn (z : modularClosedHalf) : 1+(modularStrip z.val).im ≠ 0 := by
    have hi := ((modularClosedHalf_strip z.val).mp z.property).2.2
    positivity
  have hc : Continuous (fun z : modularClosedHalf => modularStrip z.val) :=
    modularStrip_continuous.comp continuous_subtype_val
  change Continuous (fun z : modularClosedHalf =>
    (((modularStrip z.val).re / ((1:ℝ)*(1+(modularStrip z.val).im)) : ℝ) : ℂ) +
      ((1 / (1+(modularStrip z.val).im) : ℝ) : ℂ)*Complex.I)
  exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hc).div
    (continuous_const.mul (continuous_const.add (Complex.continuous_im.comp hc)))
    (fun z => mul_ne_zero (one_ne_zero : (1:ℝ) ≠ 0) (hn z)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (Complex.continuous_im.comp hc)) hn)).mul continuous_const)

private theorem modularTriangleUnpack_continuous : Continuous modularTriangleUnpack := by
  unfold modularTriangleUnpack
  have hn (w : UpperHalfPlane) : (w:ℂ).im ≠ 0 := w.im_pos.ne'
  fun_prop

private theorem modularTriangleUnpack_pack (z : modularClosedHalf) :
    modularTriangleUnpack (modularTrianglePack z) = modularStrip z.val := by
  have hi := ((modularClosedHalf_strip z.val).mp z.property).2.2
  have hn : 1+(modularStrip z.val).im ≠ 0 := by positivity
  apply Complex.ext <;>
    simp only [modularTriangleUnpack,modularTrianglePack,UpperHalfPlane.coe_mk,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero] <;>
    field_simp [hn,(one_ne_zero : (1:ℝ) ≠ 0)] <;> ring


/-- The bounded triangular coordinate is an embedding. -/
private theorem modularTrianglePack_embedding : Topology.IsEmbedding modularTrianglePack := by
  apply Topology.IsEmbedding.of_comp modularTrianglePack_continuous modularTriangleUnpack_continuous
  convert modularStrip_embedding.comp Topology.IsEmbedding.subtypeVal using 1
  funext z
  exact modularTriangleUnpack_pack z

/-- The closed Euclidean triangle with vertices `0`, `I`, and `1+I`. -/
private def modularClosedTriangle : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ w.im ∧ w.im ≤ 1}

private theorem modularClosedTriangle_closed : IsClosed modularClosedTriangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

private theorem modularClosedTriangle_compact : IsCompact modularClosedTriangle := by
  apply Metric.isCompact_of_isClosed_isBounded modularClosedTriangle_closed
  have hb : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 2) := Metric.isBounded_closedBall
  apply hb.subset
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have h1 : 0 ≤ w.im := hw.1.trans hw.2.1
  have h2 := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1,abs_of_nonneg h1] at h2
  linarith [hw.2.1,hw.2.2]

private theorem modularClosedTriangle_convex : Convex ℝ modularClosedTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x+b • y).re ∧ (a • x+b • y).re ≤ (a • x+b • y).im ∧
    (a • x+b • y).im ≤ 1
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- The three strict affine inequalities describe the triangle's interior. -/
private theorem modularClosedTriangle_interior : interior modularClosedTriangle =
    {w | 0 < w.re ∧ w.re < w.im ∧ w.im < 1} := by
  have hR : IsOpenMap (fun w : ℂ => w.re) :=
    Complex.reCLM.isOpenMap (fun r => ⟨(r:ℂ),Complex.ofReal_re r⟩)
  have hI : IsOpenMap (fun w : ℂ => w.im) :=
    Complex.imCLM.isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have hD : IsOpenMap (fun w : ℂ => w.im-w.re) :=
    (Complex.imCLM-Complex.reCLM).isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have he : modularClosedTriangle =
      (fun w : ℂ => w.re) ⁻¹' Set.Ici 0 ∩
      ((fun w : ℂ => w.im-w.re) ⁻¹' Set.Ici 0 ∩
        (fun w : ℂ => w.im) ⁻¹' Set.Iic 1) := by
    ext w
    simp only [modularClosedTriangle,Set.mem_setOf_eq,Set.mem_inter_iff,
      Set.mem_preimage,Set.mem_Ici,Set.mem_Iic,sub_nonneg]
  rw [he,interior_inter,interior_inter,
    ← hR.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← hD.preimage_interior_eq_interior_preimage (Complex.continuous_im.sub Complex.continuous_re),
    ← hI.preimage_interior_eq_interior_preimage Complex.continuous_im,
    interior_Ici,interior_Iic]
  ext w
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioi,Set.mem_Iio,sub_pos]

/-- The triangle has nonempty interior. -/
private theorem modularClosedTriangle_interior_nonempty : (interior modularClosedTriangle).Nonempty := by
  rw [modularClosedTriangle_interior]
  refine ⟨(1/4:ℂ)+(1/2:ℂ)*Complex.I,?_⟩
  norm_num

/-- The bounded triangular coordinate takes its values in the Euclidean triangle. -/
private theorem modularTrianglePack_mem (z : modularClosedHalf) :
    (modularTrianglePack z : ℂ) ∈ modularClosedTriangle := by
  have hz := (modularClosedHalf_strip z.val).mp z.property
  have hn : 0 < 1+(modularStrip z.val).im := by linarith [hz.2.2]
  change 0 ≤ (modularTrianglePack z : ℂ).re ∧
    (modularTrianglePack z : ℂ).re ≤ (modularTrianglePack z : ℂ).im ∧
      (modularTrianglePack z : ℂ).im ≤ 1
  simp only [modularTrianglePack,UpperHalfPlane.coe_mk,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  refine ⟨div_nonneg hz.1 (mul_pos (zero_lt_one : (0:ℝ)<1) hn).le,?_,?_⟩
  · rw [div_le_div_iff₀ (mul_pos (zero_lt_one : (0:ℝ)<1) hn) hn]
    nlinarith [hz.2.1]
  · rw [div_le_one hn]
    linarith [hz.2.2]

/-- The bounded coordinate valued in the closed Euclidean triangle. -/
private def modularTrianglePackToTriangle (z : modularClosedHalf) : modularClosedTriangle :=
  ⟨modularTrianglePack z,modularTrianglePack_mem z⟩

private theorem modularTrianglePackToTriangle_embedding : Topology.IsEmbedding modularTrianglePackToTriangle :=
  (UpperHalfPlane.isEmbedding_coe.comp modularTrianglePack_embedding).codRestrict _ _

/-- The inverse triangular coordinate is injective in the upper half-plane. -/
private theorem modularTriangleUnpack_injective : Function.Injective modularTriangleUnpack := by
  intro w v h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [modularTriangleUnpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
    add_zero,zero_add,sub_zero] at hr hi
  have he : (w:ℂ).im = (v:ℂ).im := by
    apply inv_injective
    simpa only [one_div] using sub_left_injective hi
  apply UpperHalfPlane.ext
  apply Complex.ext _ he
  rw [he] at hr
  have ht := (div_left_inj' (show (v:ℂ).im ≠ 0 from v.im_pos.ne')).mp hr
  exact mul_left_cancel₀ (one_ne_zero : (1:ℝ) ≠ 0) ht

/-- The puncture of the Euclidean triangle is the image of the finite modular half-domain. -/
private theorem modularTrianglePackToTriangle_range : Set.range modularTrianglePackToTriangle =
    {⟨0,by simp [modularClosedTriangle]⟩}ᶜ := by
  ext w
  simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro ⟨z,rfl⟩ he
    have hi := congrArg (fun q : modularClosedTriangle => q.val.im) he
    have hp : 0 < (modularTrianglePack z : ℂ).im := (modularTrianglePack z).im_pos
    change (modularTrianglePack z : ℂ).im = 0 at hi
    linarith
  · intro hw
    have hi : 0 < w.val.im := by
      have hnn := w.property.1.trans w.property.2.1
      apply lt_of_le_of_ne hnn
      intro he
      have hre : w.val.re = 0 := le_antisymm (by linarith [w.property.2.1]) w.property.1
      apply hw
      apply Subtype.ext
      exact Complex.ext hre he.symm
    let W : UpperHalfPlane := ⟨w.val,hi⟩
    have hu : 0 ≤ (modularTriangleUnpack W).re ∧
        (modularTriangleUnpack W).re ≤ (1:ℝ) ∧ 0 ≤ (modularTriangleUnpack W).im := by
      simp only [modularTriangleUnpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
        add_zero,zero_add,sub_zero,W,UpperHalfPlane.coe_mk]
      refine ⟨div_nonneg (mul_nonneg (zero_lt_one : (0:ℝ)<1).le w.property.1) hi.le,?_,?_⟩
      · rw [div_le_iff₀ hi]
        exact mul_le_mul_of_nonneg_left w.property.2.1 (zero_lt_one : (0:ℝ)<1).le
      · rw [sub_nonneg,le_div_iff₀ hi,one_mul]
        exact w.property.2.2
    obtain ⟨z,hz,hze⟩ := modularStrip_surjective (modularTriangleUnpack W) hu.1 hu.2.1 hu.2.2
    refine ⟨⟨z,hz⟩,?_⟩
    apply Subtype.ext
    change (modularTrianglePack ⟨z,hz⟩ : ℂ) = (W : ℂ)
    congr 1
    exact modularTriangleUnpack_injective ((modularTriangleUnpack_pack ⟨z,hz⟩).trans hze)

/-- The finite closed modular half-domain is noncompact. -/
private theorem modularTriangleChamber_noncompact : ¬ IsCompact modularClosedHalf := by
  intro h
  obtain ⟨M,hM⟩ := h.bddAbove_image
    (Complex.continuous_im.comp modularStrip_continuous).continuousOn
  let t : ℝ := max M 0+1
  obtain ⟨z,hz,hze⟩ := modularStrip_surjective ((t:ℂ)*Complex.I)
    (by simp) (by simpa using (zero_lt_one : (0:ℝ)<1).le) (by simp [t]; positivity)
  have ht : (modularStrip z).im ≤ M := hM ⟨z,hz,rfl⟩
  rw [hze] at ht
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
    Complex.I_re,mul_one,mul_zero,add_zero] at ht
  dsimp [t] at ht
  linarith [le_max_left M 0]

/-- The closed triangle in the one-point compactification of the upper half-plane. -/
private def modularCompactTriangle : Set (OnePoint UpperHalfPlane) :=
  closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' modularTriangleChamber)

private theorem modularCompactTriangle_finite (z : UpperHalfPlane) :
    (z : OnePoint UpperHalfPlane) ∈ modularCompactTriangle ↔ z ∈ modularClosedHalf := by
  change z ∈ ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) ⁻¹'
    closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' modularTriangleChamber) ↔ _
  rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image,
    modularTriangleChamber_closure]

private theorem modularCompactTriangle_infty : (OnePoint.infty : OnePoint UpperHalfPlane) ∈ modularCompactTriangle := by
  by_contra hn
  have he : modularCompactTriangle =
      ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' modularClosedHalf := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hn]
    | coe z => simpa only [OnePoint.coe_injective.mem_set_image] using modularCompactTriangle_finite z
  apply modularTriangleChamber_noncompact
  have hc : IsClosed modularCompactTriangle := isClosed_closure
  rw [he,OnePoint.isClosed_image_coe] at hc
  exact hc.2

/-- The finite inclusion of the modular half-domain into its compactification. -/
private def modularTriangleFiniteInclusion (z : modularClosedHalf) : modularCompactTriangle :=
  ⟨z.val,(modularCompactTriangle_finite z.val).mpr z.property⟩

private theorem modularTriangleFiniteInclusion_embedding : Topology.IsEmbedding modularTriangleFiniteInclusion :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _

private theorem modularTriangleFiniteInclusion_range : Set.range modularTriangleFiniteInclusion =
    {⟨OnePoint.infty,modularCompactTriangle_infty⟩}ᶜ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩ he
    exact OnePoint.coe_ne_infty z.val (congrArg Subtype.val he)
  · intro hx
    have hn : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    refine ⟨⟨z,(modularCompactTriangle_finite z).mp (hz.symm ▸ x.property)⟩,?_⟩
    exact Subtype.ext hz

/-- Both triangular compactifications are the one-point compactification of the finite modular half-domain. -/
private def modularTriangleCompactHomeomorph : modularCompactTriangle ≃ₜ modularClosedTriangle := by
  letI : CompactSpace modularCompactTriangle := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace modularClosedTriangle := isCompact_iff_compactSpace.mp modularClosedTriangle_compact
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,modularCompactTriangle_infty⟩
    modularTriangleFiniteInclusion modularTriangleFiniteInclusion_embedding
    modularTriangleFiniteInclusion_range).symm.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [modularClosedTriangle]⟩
      modularTrianglePackToTriangle modularTrianglePackToTriangle_embedding modularTrianglePackToTriangle_range)

private theorem modularTriangleCompactHomeomorph_finite (z : modularClosedHalf) :
    modularTriangleCompactHomeomorph (modularTriangleFiniteInclusion z) = modularTrianglePackToTriangle z := by
  letI : CompactSpace modularCompactTriangle := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace modularClosedTriangle := isCompact_iff_compactSpace.mp modularClosedTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,modularCompactTriangle_infty⟩
    modularTriangleFiniteInclusion modularTriangleFiniteInclusion_embedding modularTriangleFiniteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [modularClosedTriangle]⟩
    modularTrianglePackToTriangle modularTrianglePackToTriangle_embedding modularTrianglePackToTriangle_range
  change f (e.symm (modularTriangleFiniteInclusion z)) = _
  have he : e (z : OnePoint modularClosedHalf) = modularTriangleFiniteInclusion z := rfl
  rw [← he,e.symm_apply_apply]
  rfl

private theorem modularTriangleCompactHomeomorph_infty :
    modularTriangleCompactHomeomorph ⟨OnePoint.infty,modularCompactTriangle_infty⟩ = ⟨0,by simp [modularClosedTriangle]⟩ := by
  letI : CompactSpace modularCompactTriangle := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace modularClosedTriangle := isCompact_iff_compactSpace.mp modularClosedTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,modularCompactTriangle_infty⟩
    modularTriangleFiniteInclusion modularTriangleFiniteInclusion_embedding modularTriangleFiniteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [modularClosedTriangle]⟩
    modularTrianglePackToTriangle modularTrianglePackToTriangle_embedding modularTrianglePackToTriangle_range
  change f (e.symm ⟨OnePoint.infty,modularCompactTriangle_infty⟩) = _
  have he : e OnePoint.infty = ⟨OnePoint.infty,modularCompactTriangle_infty⟩ := rfl
  rw [← he,e.symm_apply_apply]
  rfl

/-- An ambient homeomorphism carrying the closed triangle to the closed disk. -/
private theorem modularTriangleDisk_exists : ∃ e : ℂ ≃ₜ ℂ,
    e '' modularClosedTriangle = Metric.closedBall (0:ℂ) 1 ∧
      e '' interior modularClosedTriangle = Metric.ball (0:ℂ) 1 := by
  obtain ⟨e,hi,hc,hf⟩ := exists_homeomorph_image_eq modularClosedTriangle_convex
    modularClosedTriangle_interior_nonempty (modularClosedTriangle_compact.isVonNBounded ℝ)
    (convex_closedBall (0:ℂ) 1)
    (show (interior (Metric.closedBall (0:ℂ) 1)).Nonempty from
      ⟨0,Metric.ball_subset_interior_closedBall (by simp)⟩)
    ((isCompact_closedBall (0:ℂ) 1).isVonNBounded ℝ)
  exact ⟨e,by simpa only [modularClosedTriangle_closed.closure_eq,Metric.isClosed_closedBall.closure_eq] using hc,
    by simpa only [interior_closedBall (0:ℂ) one_ne_zero] using hi⟩

/-- The ambient triangle-to-disk homeomorphism. -/
private def modularTriangleDiskAmbient : ℂ ≃ₜ ℂ := modularTriangleDisk_exists.choose

private theorem modularTriangleDiskAmbient_image : modularTriangleDiskAmbient '' modularClosedTriangle =
    Metric.closedBall (0:ℂ) 1 := modularTriangleDisk_exists.choose_spec.1

private theorem modularTriangleDiskAmbient_interior : modularTriangleDiskAmbient '' interior modularClosedTriangle =
    Metric.ball (0:ℂ) 1 := modularTriangleDisk_exists.choose_spec.2

/-- The closed triangle is homeomorphic to the closed unit disk. -/
private def modularTriangleDiskHomeomorph : modularCompactTriangle ≃ₜ Metric.closedBall (0:ℂ) 1 :=
  modularTriangleCompactHomeomorph.trans (modularTriangleDiskAmbient.subtype (by
    intro z
    rw [← modularTriangleDiskAmbient_image,modularTriangleDiskAmbient.injective.mem_set_image]))

/-- The bounded triangular coordinate identifies the two open interiors. -/
private theorem modularTrianglePack_interior (z : modularClosedHalf) :
    (modularTrianglePack z : ℂ) ∈ interior modularClosedTriangle ↔ z.val ∈ modularTriangleChamber := by
  rw [modularClosedTriangle_interior,modularTriangleChamber_strip]
  have hz := (modularClosedHalf_strip z.val).mp z.property
  have hn : 0 < 1+(modularStrip z.val).im := by linarith [hz.2.2]
  simp only [Set.mem_setOf_eq,modularTrianglePack,UpperHalfPlane.coe_mk,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  rw [lt_div_iff₀ (mul_pos (zero_lt_one : (0:ℝ)<1) hn),zero_mul,
    div_lt_div_iff₀ (mul_pos (zero_lt_one : (0:ℝ)<1) hn) hn,div_lt_one hn]
  constructor
  · rintro ⟨h0,hp,hi⟩
    exact ⟨h0,by nlinarith,by linarith⟩
  · rintro ⟨h0,hp,hi⟩
    exact ⟨h0,by nlinarith,by linarith⟩

/-- The closed disk homeomorphism carries exactly the open chamber to the open disk. -/
private theorem modularTriangleDiskHomeomorph_interior (x : modularCompactTriangle) :
    ‖(modularTriangleDiskHomeomorph x).val‖ < 1 ↔
      ∃ z ∈ modularTriangleChamber, (z : OnePoint UpperHalfPlane) = x.val := by
  change ‖modularTriangleDiskAmbient (modularTriangleCompactHomeomorph x).val‖ < 1 ↔ _
  have he (w : ℂ) : ‖w‖ < 1 ↔ w ∈ Metric.ball (0:ℂ) 1 := by simp only [Metric.mem_ball,dist_zero_right]
  rw [he]
  rw [← modularTriangleDiskAmbient_interior,modularTriangleDiskAmbient.injective.mem_set_image]
  obtain ⟨x,hx⟩ := x
  induction x using OnePoint.rec with
  | infty =>
      rw [modularTriangleCompactHomeomorph_infty,modularClosedTriangle_interior]
      simp
  | coe z =>
      have hz := (modularCompactTriangle_finite z).mp hx
      change (modularTriangleCompactHomeomorph (modularTriangleFiniteInclusion ⟨z,hz⟩)).val ∈
        interior modularClosedTriangle ↔ _
      rw [modularTriangleCompactHomeomorph_finite]
      change (modularTrianglePack ⟨z,hz⟩ : ℂ) ∈ interior modularClosedTriangle ↔ _
      rw [modularTrianglePack_interior]
      simp

/-- A closed modular half-domain lies in the full fundamental domain. -/
private theorem modularClosedHalf_fd (z : UpperHalfPlane) (hz : z ∈ modularClosedHalf) : z ∈ ModularGroup.fd :=
  ⟨Complex.one_le_normSq_iff.mpr hz.2.2,by
    change |(z:ℂ).re| ≤ 1/2
    exact abs_le.mpr ⟨hz.1,by linarith [hz.2.1]⟩⟩

private theorem modularAxisReflection_fd (z : UpperHalfPlane) (hz : z ∈ ModularGroup.fd) :
    modularAxisReflection z ∈ ModularGroup.fd := by
  refine ⟨Complex.one_le_normSq_iff.mpr ?_,?_⟩
  · rw [modularAxisReflection_norm]
    exact Complex.one_le_normSq_iff.mp hz.1
  · change |(modularAxisReflection z:ℂ).re| ≤ 1/2
    rw [modularAxisReflection_re,abs_neg]
    exact hz.2

private theorem modularSideReflection_one_S (z : UpperHalfPlane) :
    modularSideReflection 1 (ModularGroup.S • z) = modularAxisReflection z := by
  rw [← modularMatrixProjection_smul,modularMatrixProjection_S,(modularTriangle_products z).2]
  exact modularSideReflection_involution 1 _

/-- Every orbit meets one of the two reflected modular triangles. -/
private theorem modularTriangle_cover (z : UpperHalfPlane) :
    ∃ g : ModularLowerGroup, g • z ∈ closure (modularTriangleChamber : Set UpperHalfPlane) ∨
      modularSideReflection 1 (g • z) ∈ closure (modularTriangleChamber : Set UpperHalfPlane) := by
  rw [modularTriangleChamber_closure]
  obtain ⟨m,hm⟩ := ModularGroup.exists_smul_mem_fd z
  by_cases hr : (m • z : UpperHalfPlane).coe.re ≤ 0
  · refine ⟨modularMatrixProjection m,Or.inl ?_⟩
    rw [modularMatrixProjection_smul]
    exact ⟨(abs_le.mp hm.2).1,hr,Complex.one_le_normSq_iff.mp hm.1⟩
  · refine ⟨modularMatrixProjection (ModularGroup.S*m),Or.inr ?_⟩
    rw [modularMatrixProjection_smul,mul_smul,modularSideReflection_one_S]
    change -(1/2:ℝ) ≤ (modularAxisReflection (m•z):ℂ).re ∧
      (modularAxisReflection (m•z):ℂ).re ≤ 0 ∧ 1 ≤ ‖(modularAxisReflection (m•z):ℂ)‖
    rw [modularAxisReflection_re,modularAxisReflection_norm]
    have hh : |(m • z : UpperHalfPlane).coe.re| ≤ 1/2 := hm.2
    exact ⟨by linarith [(abs_le.mp hh).2],by linarith,Complex.one_le_normSq_iff.mp hm.1⟩

/-- No distinct points of the closed modular triangle lie in the same orbit. -/
private theorem modularTriangle_same (z w : UpperHalfPlane)
    (hz : z ∈ closure (modularTriangleChamber : Set UpperHalfPlane))
    (hw : w ∈ closure (modularTriangleChamber : Set UpperHalfPlane))
    (he : triangleOrbit ModularLowerGroup z = triangleOrbit ModularLowerGroup w) : z = w := by
  rw [modularTriangleChamber_closure] at hz hw
  obtain ⟨g,hg⟩ := Quotient.exact he
  obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
  dsimp only at hg
  rw [modularMatrixProjection_smul] at hg
  rcases modular_fd_pair m w (modularClosedHalf_fd w hw) (hg.symm ▸ modularClosedHalf_fd z hz) with h | ⟨_,h⟩
  · exact hg.symm.trans h
  · have hzw := hg.symm.trans h
    have hr : (w:ℂ).re = 0 := by
      have hh := hz.2.1
      rw [hzw,modularAxisReflection_re] at hh
      linarith [hw.2.1]
    exact hzw.trans ((modularSideReflection_fixed w).2.2.mpr hr)

/-- Points on the sides have the same orbit as their reflection. -/
private theorem modularTriangle_boundary_orbit (z : UpperHalfPlane)
    (hz : z ∈ frontier (modularTriangleChamber : Set UpperHalfPlane)) :
    triangleOrbit ModularLowerGroup z = triangleOrbit ModularLowerGroup (modularSideReflection 1 z) := by
  rw [modularTriangle_edges] at hz
  obtain ⟨i,hi⟩ := hz.2
  fin_cases i
  · apply Quotient.sound
    refine ⟨modularFirstElement,?_⟩
    change modularFirstElement • modularSideReflection 1 z = z
    rw [(modularTriangle_products _).1,modularSideReflection_involution]
    exact hi
  · change modularSideReflection 1 z = z at hi
    rw [hi]
  · apply Eq.symm
    apply Quotient.sound
    refine ⟨modularSecondElement,?_⟩
    change modularSecondElement • z = modularSideReflection 1 z
    change modularSideReflection 2 z = z at hi
    rw [(modularTriangle_products _).2,hi]

/-- Identifications between the two closed triangles are exactly their boundary. -/
private theorem modularTriangle_across (z w : UpperHalfPlane)
    (hz : z ∈ closure (modularTriangleChamber : Set UpperHalfPlane))
    (hw : w ∈ closure (modularTriangleChamber : Set UpperHalfPlane)) :
    (triangleOrbit ModularLowerGroup z = triangleOrbit ModularLowerGroup (modularSideReflection 1 w) ↔
      z = w ∧ z ∈ frontier (modularTriangleChamber : Set UpperHalfPlane)) := by
  constructor
  · intro he
    have haxis : triangleOrbit ModularLowerGroup (modularSideReflection 1 w) =
        triangleOrbit ModularLowerGroup (modularAxisReflection w) := by
      apply Quotient.sound
      refine ⟨modularSecondElement,?_⟩
      change modularSecondElement • modularAxisReflection w = modularSideReflection 1 w
      rw [← modularMatrixProjection_S,modularMatrixProjection_smul]
      rfl
    obtain ⟨g,hg⟩ := Quotient.exact (he.trans haxis)
    obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
    dsimp only at hg
    rw [modularMatrixProjection_smul] at hg
    have hz' := modularTriangleChamber_closure ▸ hz
    have hw' := modularTriangleChamber_closure ▸ hw
    rcases modular_fd_pair m (modularAxisReflection w)
      (modularAxisReflection_fd w (modularClosedHalf_fd w hw'))
      (hg.symm ▸ modularClosedHalf_fd z hz') with h | ⟨hb,h⟩
    · have hzw := hg.symm.trans h
      have hr : (w:ℂ).re = 0 := by
        have hh := hz'.2.1
        rw [hzw,modularAxisReflection_re] at hh
        linarith [hw'.2.1]
      have hew := hzw.trans ((modularSideReflection_fixed w).2.2.mpr hr)
      refine ⟨hew,?_⟩
      rw [hew,modularTriangle_edges]
      exact ⟨hw,2,(modularSideReflection_fixed w).2.2.mpr hr⟩
    · have hew : z=w := hg.symm.trans (h.trans (modularAxisReflection_involution w))
      refine ⟨hew,?_⟩
      rw [hew,modularTriangle_edges]
      refine ⟨hw,?_⟩
      rcases hb with hr | hn
      · rw [modularAxisReflection_re,abs_neg,abs_of_nonpos hw'.2.1] at hr
        exact ⟨0,(modularSideReflection_fixed w).1.mpr (by linarith)⟩
      · rw [modularAxisReflection_norm] at hn
        exact ⟨1,(modularSideReflection_fixed w).2.1.mpr hn⟩
  · rintro ⟨rfl,hz⟩
    exact modularTriangle_boundary_orbit _ hz

/-- The two modular vertices in the upper half-plane. -/
private theorem modularVertices_upper : lowerToUpper modularFirstPoint = UpperHalfPlane.ρ ∧
    lowerToUpper modularSecondPoint = UpperHalfPlane.I := by
  constructor
  · apply UpperHalfPlane.ext
    change -((1-Complex.I*Real.sqrt 3)/2) = (⟨-1/2,Real.sqrt 3/2⟩ : ℂ)
    apply Complex.ext <;> simp <;> ring
  · apply UpperHalfPlane.ext
    change -(-Complex.I) = Complex.I
    exact neg_neg _

private theorem modularVertices_mem : lowerToUpper modularFirstPoint ∈ modularClosedHalf ∧
    lowerToUpper modularSecondPoint ∈ modularClosedHalf := by
  rw [modularVertices_upper.1,modularVertices_upper.2]
  constructor
  · exact ⟨by norm_num [UpperHalfPlane.ρ],by norm_num [UpperHalfPlane.ρ],UpperHalfPlane.norm_ρ.ge⟩
  · exact ⟨by norm_num,by norm_num,by norm_num⟩

private theorem modularVertices_distinct : lowerToUpper modularFirstPoint ≠ lowerToUpper modularSecondPoint := by
  rw [modularVertices_upper.1,modularVertices_upper.2]
  intro h
  have hr := congrArg UpperHalfPlane.re h
  norm_num [UpperHalfPlane.ρ] at hr

/-- The first pair of sides meets only at the vertex of order three. -/
private theorem modularTriangle_first_vertex :
    {z ∈ closure (modularTriangleChamber : Set UpperHalfPlane) |
      modularSideReflection 0 z = z ∧ modularSideReflection 1 z = z} = {lowerToUpper modularFirstPoint} := by
  rw [modularTriangleChamber_closure,modularVertices_upper.1]
  ext z
  constructor
  · rintro ⟨_,h₀,h₁⟩
    apply Set.mem_singleton_iff.mpr
    apply UpperHalfPlane.eq_of_re_of_norm
    · have hr := (modularSideReflection_fixed z).1.mp h₀
      change (z:ℂ).re = -1/2
      linarith
    · rw [(modularSideReflection_fixed z).2.1.mp h₁,UpperHalfPlane.norm_ρ]
  · rintro rfl
    exact ⟨modularVertices_upper.1 ▸ modularVertices_mem.1,
      (modularSideReflection_fixed _).1.mpr (by norm_num [UpperHalfPlane.ρ]),
      (modularSideReflection_fixed _).2.1.mpr UpperHalfPlane.norm_ρ⟩

/-- The second pair of sides meets only at the vertex of order two. -/
private theorem modularTriangle_second_vertex :
    {z ∈ closure (modularTriangleChamber : Set UpperHalfPlane) |
      modularSideReflection 1 z = z ∧ modularSideReflection 2 z = z} = {lowerToUpper modularSecondPoint} := by
  rw [modularTriangleChamber_closure,modularVertices_upper.2]
  ext z
  constructor
  · rintro ⟨_,h₀,h₁⟩
    apply Set.mem_singleton_iff.mpr
    apply UpperHalfPlane.eq_of_re_of_norm
    · exact (modularSideReflection_fixed z).2.2.mp h₁
    · simpa using (modularSideReflection_fixed z).2.1.mp h₀
  · rintro rfl
    exact ⟨modularVertices_upper.2 ▸ modularVertices_mem.2,
      (modularSideReflection_fixed _).2.1.mpr (by norm_num),
      (modularSideReflection_fixed _).2.2.mpr (by norm_num)⟩

private theorem modularTriangle_no_third_vertex :
    ¬ ∃ z ∈ closure (modularTriangleChamber : Set UpperHalfPlane),
      modularSideReflection 0 z = z ∧ modularSideReflection 2 z = z := by
  rintro ⟨z,_,h₀,h₁⟩
  have ha := (modularSideReflection_fixed z).1.mp h₀
  have hb := (modularSideReflection_fixed z).2.2.mp h₁
  linarith

private theorem modularMatrixProjection_ST : modularMatrixProjection (ModularGroup.S*ModularGroup.T) = modularFirstElement⁻¹ := by
  have he : ModularGroup.S*ModularGroup.T = -((ModularGroup.T⁻¹*ModularGroup.S)⁻¹) := by decide
  rw [he,modularMatrixProjection_neg,map_inv,modularMatrixProjection_first]

/-- The stabilizer of the first modular vertex. -/
theorem modularTriangle_first_stabilizer : MulAction.stabilizer ModularLowerGroup (lowerToUpper modularFirstPoint) =
    Subgroup.zpowers modularFirstElement := by
  rw [modularVertices_upper.1]
  apply le_antisymm
  · intro g hg
    obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
    change modularMatrixProjection m • UpperHalfPlane.ρ = UpperHalfPlane.ρ at hg
    rw [modularMatrixProjection_smul,ModularGroup.stabilizer_ρ] at hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [modularMatrixProjection_neg,map_one,modularMatrixProjection_ST,modularMatrixProjection_first]
    all_goals first | exact one_mem _ | exact Subgroup.mem_zpowers _ | exact inv_mem (Subgroup.mem_zpowers _)
  · apply Subgroup.zpowers_le.mpr
    change modularFirstElement • UpperHalfPlane.ρ = UpperHalfPlane.ρ
    rw [← modularMatrixProjection_first,modularMatrixProjection_smul,ModularGroup.stabilizer_ρ]
    simp

/-- The stabilizer of the second modular vertex. -/
theorem modularTriangle_second_stabilizer : MulAction.stabilizer ModularLowerGroup (lowerToUpper modularSecondPoint) =
    Subgroup.zpowers modularSecondElement := by
  rw [modularVertices_upper.2]
  apply le_antisymm
  · intro g hg
    obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
    change modularMatrixProjection m • UpperHalfPlane.I = UpperHalfPlane.I at hg
    rw [modularMatrixProjection_smul,ModularGroup.stabilizer_I] at hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals simp only [modularMatrixProjection_neg,map_one,modularMatrixProjection_S]
    all_goals first | exact one_mem _ | exact Subgroup.mem_zpowers _
  · apply Subgroup.zpowers_le.mpr
    change modularSecondElement • UpperHalfPlane.I = UpperHalfPlane.I
    rw [← modularMatrixProjection_S,modularMatrixProjection_smul,ModularGroup.stabilizer_I]
    simp

/-- The coarse orbit is unchanged by a modular matrix. -/
private theorem modularOrbit_matrix (m : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    triangleOrbit ModularLowerGroup (m • z) = triangleOrbit ModularLowerGroup z :=
  Quotient.sound ⟨modularMatrixProjection m,modularMatrixProjection_smul m z⟩

/-- Only the two elliptic orbits have nontrivial modular stabilizers. -/
private theorem modularTriangle_other_stabilizers (z : UpperHalfPlane)
    (h₁ : triangleOrbit ModularLowerGroup z ≠ triangleOrbit ModularLowerGroup (lowerToUpper modularFirstPoint))
    (h₂ : triangleOrbit ModularLowerGroup z ≠ triangleOrbit ModularLowerGroup (lowerToUpper modularSecondPoint)) :
    MulAction.stabilizer ModularLowerGroup z = ⊥ := by
  rw [modularVertices_upper.1] at h₁
  rw [modularVertices_upper.2] at h₂
  apply bot_unique
  intro g hg
  obtain ⟨n,rfl⟩ := modularMatrixProjection_surjective g
  change modularMatrixProjection n • z = z at hg
  rw [modularMatrixProjection_smul] at hg
  obtain ⟨m,hm⟩ := ModularGroup.exists_smul_mem_fd z
  have hn : (m*n*m⁻¹) • (m•z) = m•z := by simp only [mul_smul,inv_smul_smul,hg]
  have hI : m•z ≠ UpperHalfPlane.I := by
    intro he
    exact h₂ ((modularOrbit_matrix m z).symm.trans (congrArg (triangleOrbit ModularLowerGroup) he))
  have hR : m•z ≠ UpperHalfPlane.ρ := by
    intro he
    exact h₁ ((modularOrbit_matrix m z).symm.trans (congrArg (triangleOrbit ModularLowerGroup) he))
  have hR' : m•z ≠ (1:ℝ) +ᵥ UpperHalfPlane.ρ := by
    intro he
    apply h₁
    calc
      triangleOrbit ModularLowerGroup z = triangleOrbit ModularLowerGroup (m•z) := (modularOrbit_matrix m z).symm
      _ = triangleOrbit ModularLowerGroup (ModularGroup.T • UpperHalfPlane.ρ) := by rw [he,UpperHalfPlane.modular_T_smul]
      _ = triangleOrbit ModularLowerGroup UpperHalfPlane.ρ := modularOrbit_matrix _ _
  have hconj : modularMatrixProjection (m*n*m⁻¹) = 1 := by
    rcases ModularGroup.stabilizer_of_ne hm hn hI hR hR' with he | he
    · rw [he,map_one]
    · rw [he,modularMatrixProjection_neg,map_one]
  rw [map_mul,map_mul,map_inv] at hconj
  have he := congrArg (fun a => (modularMatrixProjection m)⁻¹*a*modularMatrixProjection m) hconj
  simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,mul_one,one_mul,inv_mul_cancel] at he
  exact he

/-- A modular matrix carrying two high points has zero lower-left entry. -/
private theorem modularMatrix_high (m : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane)
    (hz : 2 < (z:ℂ).im) (hm : 2 < (m•z : UpperHalfPlane).coe.im) : m 1 0 = 0 := by
  by_contra hc
  have hcZ : (1:ℤ) ≤ (m 1 0)^2 := by nlinarith [sq_pos_of_ne_zero hc]
  have hcR : (1:ℝ) ≤ (m 1 0:ℝ)^2 := by exact_mod_cast hcZ
  have hd : (z:ℂ).im^2 ≤ Complex.normSq (UpperHalfPlane.denom m z) := by
    have hb := UpperHalfPlane.c_mul_im_sq_le_normSq_denom (Matrix.SpecialLinearGroup.mapGL ℝ m) z
    change ((m 1 0:ℝ)*(z:ℂ).im)^2 ≤ Complex.normSq (UpperHalfPlane.denom m z) at hb
    nlinarith [mul_le_mul_of_nonneg_right hcR (sq_nonneg (z:ℂ).im)]
  have hdp := UpperHalfPlane.normSq_denom_pos (Matrix.SpecialLinearGroup.mapGL ℝ m) z.im_ne_zero
  have he := ModularGroup.im_smul_eq_div_normSq m z
  change (m•z : UpperHalfPlane).coe.im = (z:ℂ).im / Complex.normSq (UpperHalfPlane.denom m z) at he
  rw [he] at hm
  have hh := (lt_div_iff₀ hdp).mp hm
  change 2 * Complex.normSq (UpperHalfPlane.denom m z) < (z:ℂ).im at hh
  nlinarith

/-- The high modular horoball is precisely invariant under unit translation. -/
private theorem modularTriangle_precisely_invariant (g : ModularLowerGroup)
    (hg : ∃ z : UpperHalfPlane, 2 < (z:ℂ).im ∧ 2 < (g•z : UpperHalfPlane).coe.im) :
    g ∈ Subgroup.zpowers (modularFirstElement*modularSecondElement)⁻¹ := by
  obtain ⟨m,rfl⟩ := modularMatrixProjection_surjective g
  obtain ⟨z,hz,hm⟩ := hg
  rw [modularMatrixProjection_smul] at hm
  obtain ⟨n,hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero (modularMatrix_high m z hz hm)
  have he : modularMatrixProjection m = modularMatrixProjection ModularGroup.T ^ n := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
    intro w
    rw [← map_zpow,modularMatrixProjection_smul,modularMatrixProjection_smul]
    exact hn w
  rw [he,modularMatrixProjection_T]
  exact zpow_mem (Subgroup.mem_zpowers _) n

/-- Unit translation is the primitive parabolic product. -/
private theorem modularTriangle_cusp_shift (z : UpperHalfPlane) :
    ((modularFirstElement*modularSecondElement)⁻¹ • z : UpperHalfPlane).coe = (z:ℂ)+1 := by
  rw [← modularMatrixProjection_T,modularMatrixProjection_smul,UpperHalfPlane.modular_T_smul]
  change 1+(z:ℂ) = (z:ℂ)+1
  ring

/-- Above height two the modular triangle is the vertical half-strip. -/
private theorem modularTriangle_high_strip (z : UpperHalfPlane) (hz : 2 < (z:ℂ).im) :
    z ∈ modularTriangleChamber ↔ -(1/2:ℝ) < (z:ℂ).re ∧ (z:ℂ).re < -(1/2:ℝ)+1/2 := by
  have hn : 1 < ‖(z:ℂ)‖ := by
    have hb := Complex.abs_im_le_norm (z:ℂ)
    rw [abs_of_pos (show 0<(z:ℂ).im from z.im_pos)] at hb
    linarith
  change (_ ∧ _ ∧ _) ↔ _
  rw [neg_add_cancel, and_iff_left hn]

/-- The modular reflected triangle, with its two elliptic vertices and its cusp. -/
def modularTriangle : ReflectedTriangle ModularLowerGroup 3 2 where
  orders := by norm_num
  chamber := modularTriangleChamber
  nonempty := modularTriangleChamber_nonempty
  reflection := modularSideReflection
  involution := modularSideReflection_involution
  antiMobius := modularSideReflection_antiMobius
  compactTriangle := modularTriangleDiskHomeomorph
  interior := modularTriangleDiskHomeomorph_interior
  edge_boundary := modularTriangle_edges
  p₁ := lowerToUpper modularFirstPoint
  p₂ := lowerToUpper modularSecondPoint
  distinct := modularVertices_distinct
  first_vertex := modularTriangle_first_vertex
  second_vertex := modularTriangle_second_vertex
  no_third_finite_vertex := modularTriangle_no_third_vertex
  g₁ := modularFirstElement
  g₂ := modularSecondElement
  generators := modularTriangle_generators
  first_product := fun z => (modularTriangle_products z).1
  second_product := fun z => (modularTriangle_products z).2
  first_order := modularTriangle_orders.1
  second_order := modularTriangle_orders.2
  faithful := inferInstance
  proper := inferInstance
  holomorphic := modularLowerGroup_holomorphic
  cover := modularTriangle_cover
  same_triangle := modularTriangle_same
  across_triangles := modularTriangle_across
  first_stabilizer := modularTriangle_first_stabilizer
  second_stabilizer := modularTriangle_second_stabilizer
  other_stabilizers := modularTriangle_other_stabilizers
  cusp := Homeomorph.refl _
  cusp_holomorphic := ⟨contMDiff_id,contMDiff_id⟩
  cusp_shift := modularTriangle_cusp_shift
  height := 2
  height_positive := by norm_num
  precisely_invariant := modularTriangle_precisely_invariant
  strip_left := -(1/2)
  strip := modularTriangle_high_strip

theorem modularTriangle_marking : modularTriangle.p₁ = lowerToUpper modularFirstPoint ∧
    modularTriangle.p₂ = lowerToUpper modularSecondPoint ∧
    modularTriangle.g₁.val = lowerFirst ∧ modularTriangle.g₂.val = lowerSecond := ⟨rfl,rfl,rfl,rfl⟩

theorem modularTriangle_chamber (z : LowerHalfPlane) :
    lowerToUpper z ∈ modularTriangle.chamber ↔ 0 < z.val.re ∧ z.val.re < 1/2 ∧ 1 < ‖z.val‖ := by
  change -(1/2:ℝ) < (-z.val).re ∧ (-z.val).re < 0 ∧ 1 < ‖-z.val‖ ↔ _
  simp only [Complex.neg_re,norm_neg]
  constructor <;> rintro ⟨h₀,h₁,h₂⟩ <;> exact ⟨by linarith,by linarith,h₂⟩

theorem modular_reflection_products (z : LowerHalfPlane) :
    (lowerFirst z).val = modularReflectionU (modularReflectionS z.val) ∧
    (lowerSecond z).val = modularReflectionS (modularReflectionV z.val) ∧
    (lowerToUpper.symm (modularTriangle.reflection 0 (lowerToUpper z))).val = modularReflectionU z.val ∧
    (lowerToUpper.symm (modularTriangle.reflection 1 (lowerToUpper z))).val = modularReflectionS z.val ∧
    (lowerToUpper.symm (modularTriangle.reflection 2 (lowerToUpper z))).val = modularReflectionV z.val := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (z.val-1)/z.val = 1-conj (1/conj z.val)
    simp only [map_div₀,map_one,Complex.conj_conj]
    field_simp [lower_ne_zero z]
  · change -1/z.val = 1/conj (-conj z.val)
    simp only [map_neg,Complex.conj_conj,div_neg,neg_div,one_div]
  · change -(modularSideReflection 0 (lowerToUpper z):ℂ) = 1-conj z.val
    rw [(modularSideReflection_coe _).1]
    change -(-1-conj (-z.val)) = 1-conj z.val
    simp
    ring
  · change -(modularSideReflection 1 (lowerToUpper z):ℂ) = 1/conj z.val
    rw [(modularSideReflection_coe _).2.1]
    change -(1/conj (-z.val)) = 1/conj z.val
    simp
  · change -(modularSideReflection 2 (lowerToUpper z):ℂ) = -conj z.val
    rw [(modularSideReflection_coe _).2.2]
    change -(-conj (-z.val)) = -conj z.val
    simp

def modularCoordinate (z : LowerHalfPlane) : ℂ := triangleCoordinate modularTriangle (lowerToUpper z)

theorem modularCoordinate_holomorphic : Hol lowerAtlas.charts complexCharts modularCoordinate :=
  (triangleCoordinate_holomorphic modularTriangle).comp lowerToUpper_biholomorphic.1

/-- Multiplicity is preserved by negation from the lower to the upper half-plane. -/
theorem modularMultiplicity_neg (f : UpperHalfPlane → ℂ) (p : LowerHalfPlane) :
    curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ (fun z => f (lowerToUpper z)) p =
      curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ f (lowerToUpper p) := by
  change analyticOrderAt (fun w : ℂ => f (lowerToUpper ((chartAt ℂ p).symm w)) - f (lowerToUpper p)) p.val =
    analyticOrderAt (fun w : ℂ => f (UpperHalfPlane.ofComplex w) - f (lowerToUpper p)) (-p.val)
  have he : (fun w : ℂ => f (lowerToUpper ((chartAt ℂ p).symm w)) - f (lowerToUpper p)) =ᶠ[𝓝 p.val]
      (fun w : ℂ => f (UpperHalfPlane.ofComplex (-w)) - f (lowerToUpper p)) := by
    filter_upwards [chart_target_mem_nhds ℂ p,lowerHalfPlaneOpen.isOpen.mem_nhds p.property] with w ht hw
    congr 2
    have hc : ((chartAt ℂ p).symm w).val = w := (chartAt ℂ p).right_inv ht
    have hi : 0 < (-w).im := by change -w.im>0; exact neg_pos.mpr hw
    apply UpperHalfPlane.ext
    change -((chartAt ℂ p).symm w).val = (UpperHalfPlane.ofComplex (-w):ℂ)
    rw [hc,UpperHalfPlane.ofComplex_apply_of_im_pos hi]
  rw [analyticOrderAt_congr he]
  have hn : AnalyticAt ℂ (fun w : ℂ => -w) p.val := analyticAt_id.neg
  have hd : deriv (fun w : ℂ => -w) p.val ≠ 0 := by simp
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := fun w : ℂ => f (UpperHalfPlane.ofComplex w) - f (lowerToUpper p)) hn hd

theorem modularCoordinate_normalized : modularCoordinate modularFirstPoint = 0 ∧
    modularCoordinate modularSecondPoint = 1 ∧
    curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate modularFirstPoint = 3 ∧
    curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate modularSecondPoint = 2 := by
  have hv := trianglePlaneLift_vertex_values modularTriangle
  rw [← triangleCoordinate_eq] at hv
  refine ⟨hv.1,hv.2,?_,?_⟩
  · change curveMultiplicity lowerAtlas _ (fun z => triangleCoordinate modularTriangle (lowerToUpper z)) _ = 3
    rw [modularMultiplicity_neg]
    exact (triangleCoordinate_orders modularTriangle).1
  · change curveMultiplicity lowerAtlas _ (fun z => triangleCoordinate modularTriangle (lowerToUpper z)) _ = 2
    rw [modularMultiplicity_neg]
    exact (triangleCoordinate_orders modularTriangle).2.1

theorem modularCoordinate_primitive_pole : ∃ ε Y : ℝ, 0 < ε ∧
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧ u 0 ≠ 0 ∧
      ∀ z : LowerHalfPlane, z.val.im < -Y →
        modularCoordinate z ^ (-1:ℤ) = Complex.exp (-2*Real.pi*Complex.I*z.val) *
          u (Complex.exp (-2*Real.pi*Complex.I*z.val)) := by
  obtain ⟨ε,Y,hε,_,u,hu,hu₀,hformula⟩ := triangleCoordinate_primitive_pole modularTriangle
  refine ⟨ε,Y,hε,u,hu,hu₀,?_⟩
  intro z hz
  have hh : Y < (modularTriangle.cusp (lowerToUpper z):ℂ).im := by change Y < (-z.val).im; simp only [Complex.neg_im]; linarith
  have he := (hformula (lowerToUpper z) hh).2
  change (modularCoordinate z)⁻¹ = _ at he
  have hex : triangleCuspExponential modularTriangle (lowerToUpper z) = Complex.exp (-2*Real.pi*Complex.I*z.val) := by
    unfold triangleCuspExponential
    change Complex.exp (2*Real.pi*Complex.I*(-z.val)) = _
    congr 1
    ring
  simpa only [hex,zpow_neg_one] using he

/-- The lower group acts by biholomorphisms. -/
theorem modularLower_biholomorphic (g : ModularLowerGroup) : Bihol lowerAtlas.charts lowerAtlas.charts g.val := by
  have h (g : ModularLowerGroup) : Hol lowerAtlas.charts lowerAtlas.charts g.val := by
    have he : (fun z => lowerToUpper.symm (g • lowerToUpper z)) = g.val := by
      funext z
      change lowerToUpper.symm (lowerToUpper (g.val (lowerToUpper.symm (lowerToUpper z)))) = g.val z
      rw [lowerToUpper.symm_apply_apply,lowerToUpper.symm_apply_apply]
    rw [← he]
    exact lowerToUpper_biholomorphic.2.comp ((modularLowerGroup_holomorphic g).comp lowerToUpper_biholomorphic.1)
  exact ⟨h g,h g⁻¹⟩

/-- The normalized modular coordinate is constant on group orbits. -/
theorem modularCoordinate_invariant (g : ModularLowerGroup) (z : LowerHalfPlane) :
    modularCoordinate (g.val z) = modularCoordinate z := by
  apply (triangleCoordinate_orbits modularTriangle _ _).mpr
  apply Quotient.sound
  refine ⟨g,?_⟩
  change lowerToUpper (g.val (lowerToUpper.symm (lowerToUpper z))) = lowerToUpper (g.val z)
  rw [lowerToUpper.symm_apply_apply]

/-- Equal normalized values are exactly lower modular orbits. -/
theorem modularCoordinate_orbit (z w : LowerHalfPlane) :
    modularCoordinate z = modularCoordinate w ↔ ∃ g : ModularLowerGroup, g.val w = z := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits modularTriangle _ _).mp he)
    refine ⟨g,lowerToUpper.injective ?_⟩
    change lowerToUpper (g.val (lowerToUpper.symm (lowerToUpper w))) = lowerToUpper z at hg
    rwa [lowerToUpper.symm_apply_apply] at hg
  · rintro ⟨g,rfl⟩
    exact modularCoordinate_invariant g w

/-- A translated radial chart at each point of a modular fibre. -/
private theorem modular_branchDisc_of_chart (p : LowerHalfPlane)
    (c : CenteredCurveChart (⟨complexCharts,by infer_instance⟩ : Atlas ℂ ℂ) (modularCoordinate p))
    (e : OpenPartialHomeomorph LowerHalfPlane ℂ) (k : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r) (hrk : r^k=c.radius)
    (het : e.target=Metric.ball 0 r)
    (heh : HolOn lowerAtlas.charts complexCharts e e.source)
    (hei : HolOn complexCharts lowerAtlas.charts e.symm e.target)
    (himage : c.chart.source=modularCoordinate '' e.source)
    (heq : ∀ y ∈ e.source, c.chart (modularCoordinate y) = e y ^ k)
    (hdis : ∀ g : ModularLowerGroup, (g.val '' e.source ∩ e.source).Nonempty → g.val p=p)
    (hstab : ∀ g : ModularLowerGroup, g.val p=p → ∀ y, g.val y ∈ e.source ↔ y ∈ e.source) :
    Nonempty (BranchDisc.{0,0,0} lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate (modularCoordinate p)) := by
  let F := {y : LowerHalfPlane // modularCoordinate y=modularCoordinate p}
  have hg : ∀ i : F, ∃ g : ModularLowerGroup, g.val p=i.val := fun i =>
    (modularCoordinate_orbit _ _).mp i.property
  choose g hg using hg
  let s (i : F) := (g i).val.symm.toOpenPartialHomeomorph.trans e
  have hs (i : F) (y : LowerHalfPlane) : y ∈ (s i).source ↔ (g i).val.symm y ∈ e.source := by
    change (y ∈ Set.univ ∧ (g i).val.symm y ∈ e.source) ↔ _
    simp only [Set.mem_univ,true_and]
  have ht (i : F) : (s i).target=e.target := by
    change e.target ∩ e.symm ⁻¹' Set.univ=e.target
    simp
  refine ⟨{ target:=c
            Index:=F
            sheet:=s
            exponent:=fun _=>k
            positive:=fun _=>hk
            radius:=fun _=>r
            radius_positive:=fun _=>hr
            radius_power:=fun _=>hrk
            sheet_target:=fun i=>(ht i).trans het
            disjoint:=?_
            covered:=?_
            mapsTo:=?_
            holomorphic:=?_
            inverse_holomorphic:=?_
            power:=?_ }⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    rw [hs] at hi hj
    have hfix : ((g i)⁻¹*g j).val p=p := hdis _ ⟨(g i).val.symm y,⟨(g j).val.symm y,hj,by
      change (g i).val.symm ((g j).val ((g j).val.symm y)) = _
      rw [Homeomorph.apply_symm_apply]⟩,hi⟩
    have hep : i.val=j.val := by
      rw [← hg i,← hg j]
      have he := congrArg (g i).val hfix
      change (g i).val ((g i).val.symm ((g j).val p)) = (g i).val p at he
      rw [Homeomorph.apply_symm_apply] at he
      exact he.symm
    exact hij (Subtype.ext hep)
  · ext y
    constructor
    · intro hy
      rw [Set.mem_preimage,himage] at hy
      obtain ⟨x,hx,hxy⟩ := hy
      obtain ⟨a,ha⟩ := (modularCoordinate_orbit y x).mp hxy.symm
      let i : F := ⟨a.val p,modularCoordinate_invariant a p⟩
      have hfix : ((g i)⁻¹*a).val p=p := by
        change (g i).val.symm (a.val p)=p
        rw [show a.val p=(g i).val p from (hg i).symm,Homeomorph.symm_apply_apply]
      have hmem := (hstab ((g i)⁻¹*a) hfix x).mpr hx
      apply Set.mem_iUnion.mpr
      refine ⟨i,(hs i y).mpr ?_⟩
      change (g i).val.symm (a.val x) ∈ e.source at hmem
      rwa [ha] at hmem
    · intro hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      rw [Set.mem_preimage,himage]
      refine ⟨(g i).val.symm y,(hs i y).mp hi,?_⟩
      exact modularCoordinate_invariant (g i)⁻¹ y
  · intro i y hy
    rw [himage]
    exact ⟨(g i).val.symm y,(hs i y).mp hy,modularCoordinate_invariant (g i)⁻¹ y⟩
  · intro i
    change HolOn lowerAtlas.charts complexCharts (e ∘ (g i).val.symm) (s i).source
    exact heh.comp ((modularLower_biholomorphic (g i)).2.contMDiffOn) (fun y hy=>(hs i y).mp hy)
  · intro i
    change HolOn complexCharts lowerAtlas.charts ((g i).val ∘ e.symm) (s i).target
    exact (modularLower_biholomorphic (g i)).1.comp_contMDiffOn (hei.mono (by rw [ht]))
  · intro i y hy
    change c.chart (modularCoordinate y) = e ((g i).val.symm y)^k
    rw [← modularCoordinate_invariant (g i)⁻¹ y]
    exact heq _ ((hs i y).mp hy)

/-- A conformal power germ with separated translates yields all branch charts over its value. -/
private theorem modular_branchDisc_of_power (p : LowerHalfPlane) (q : LowerHalfPlane → ℂ)
    (hq : Topology.IsOpenEmbedding q) (hq0 : q p=0)
    (hqr : Set.range q=Metric.ball 0 1) (hqh : Hol lowerAtlas.charts complexCharts q)
    (k : ℕ) (hk : 0<k) (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (hAd : deriv A 0≠0)
    (hf : modularCoordinate =ᶠ[𝓝 p] fun y=>A (q y^k))
    (U : Set LowerHalfPlane) (hU : U∈𝓝 p)
    (hdis : ∀ g : ModularLowerGroup, (g.val '' U ∩ U).Nonempty → g.val p=p)
    (hstab : ∀ g : ModularLowerGroup, g.val p=p → ∀ y, ‖q (g.val y)‖=‖q y‖) :
    Nonempty (BranchDisc.{0,0,0} lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate (modularCoordinate p)) := by
  letI : Nonempty LowerHalfPlane := ⟨p⟩
  let d := hq.toOpenPartialHomeomorph q
  have hd0 : (0:ℂ)∈d.target := by rw [← hq0]; exact d.map_source (by trivial)
  have hdp : d.symm 0=p := by rw [← hq0]; exact d.left_inv (by trivial)
  have hn : ∀ᶠ w : ℂ in 𝓝 0, d.symm w∈U ∧ modularCoordinate (d.symm w)=A (q (d.symm w)^k) := by
    have hc : Tendsto d.symm (𝓝 0) (𝓝 p) := hdp ▸ (d.continuousAt_symm hd0).tendsto
    exact hc.eventually (inter_mem hU hf)
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (hn.and (d.open_target.mem_nhds hd0))
  let DA := (hA.hasStrictDerivAt.hasStrictFDerivAt_equiv hAd).toOpenPartialHomeomorph A
  have hDA : (0:ℂ)∈DA.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨t,ht,htball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (DA.open_source.mem_nhds hDA) hA.eventually_analyticAt)
  let r : ℝ := min (min s t) 1 / 2
  have hr : 0<r := by dsimp [r]; positivity
  have hrs : r<s := by dsimp [r]; linarith [min_le_left s t,min_le_left (min s t) 1]
  have hrt : r<t := by dsimp [r]; linarith [min_le_right s t,min_le_left (min s t) 1]
  have hr1 : r<1 := by dsimp [r]; linarith [min_le_right (min s t) 1]
  have hrk : 0<r^k := pow_pos hr _
  have hrkle : r^k≤r := by simpa using pow_le_pow_of_le_one hr.le hr1.le (show 1≤k by omega)
  have hAsub : Metric.ball (0:ℂ) (r^k) ⊆ DA.source := fun w hw=>
    (htball (Metric.ball_subset_ball (hrkle.trans hrt.le) hw)).1
  let B := DA.restrOpen (Metric.ball 0 (r^k)) Metric.isOpen_ball
  have hBs : B.source=Metric.ball 0 (r^k) := Set.inter_eq_right.mpr hAsub
  have hBh : AnalyticOnNhd ℂ B B.source := by
    intro w hw
    exact (htball (Metric.ball_subset_ball (hrkle.trans hrt.le) (hBs ▸ hw))).2
  have hBhol : HolOn complexCharts complexCharts B B.source :=
    contMDiffOn_iff_contDiffOn.mpr (hBh.contDiffOn B.open_source.uniqueDiffOn)
  have hBihol : HolOn complexCharts complexCharts B.symm B.target :=
    liftGerm_curve_inverse ⟨complexCharts,by infer_instance⟩ ⟨complexCharts,by infer_instance⟩ B hBhol
  have hzero : modularCoordinate p=A 0 := by simpa only [hq0,zero_pow hk.ne'] using hf.self_of_nhds
  let c : CenteredCurveChart (⟨complexCharts,by infer_instance⟩ : Atlas ℂ ℂ) (modularCoordinate p) :=
    { chart:=B.symm
      mem_source:=by rw [hzero]; exact B.map_source (hBs.symm ▸ Metric.mem_ball_self hrk)
      center:=by rw [hzero]; exact B.left_inv (hBs.symm ▸ Metric.mem_ball_self hrk)
      radius:=r^k
      positive:=hrk
      target:=hBs
      holomorphic:=hBihol
      inverse_holomorphic:=hBhol }
  let e := (d.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have het : e.target=Metric.ball 0 r := by
    change d.target ∩ Metric.ball 0 r=Metric.ball 0 r
    apply Set.inter_eq_right.mpr
    intro w hw
    exact (hball (Metric.ball_subset_ball hrs.le hw)).2
  have hes (y : LowerHalfPlane) : y∈e.source ↔ ‖q y‖<r := by
    change (y∈Set.univ ∧ q y∈Metric.ball 0 r) ↔ _
    simp
  have hsmall (y : LowerHalfPlane) (hy : y∈e.source) :
      y∈U ∧ modularCoordinate y=A (q y^k) := by
    have hb := (hball (show q y∈Metric.ball 0 s from by simpa using ((hes y).mp hy).trans hrs)).1
    have hdy : d.symm (q y)=y := d.left_inv (by trivial)
    rwa [hdy] at hb
  have hpw (y : LowerHalfPlane) (hy : y∈e.source) : q y^k∈B.source := by
    rw [hBs,Metric.mem_ball,dist_zero_right,norm_pow]
    exact pow_lt_pow_left₀ ((hes y).mp hy) (norm_nonneg _) hk.ne'
  have heh : HolOn lowerAtlas.charts complexCharts e e.source := hqh.contMDiffOn
  have hei : HolOn complexCharts lowerAtlas.charts e.symm e.target :=
    liftGerm_curve_inverse lowerAtlas ⟨complexCharts,by infer_instance⟩ e heh
  have heq (y : LowerHalfPlane) (hy : y∈e.source) : c.chart (modularCoordinate y)=e y^k := by
    rw [(hsmall y hy).2]
    exact B.left_inv (hpw y hy)
  have himage : c.chart.source=modularCoordinate '' e.source := by
    change B.target=modularCoordinate '' e.source
    rw [← B.image_source_eq_target]
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      let ξ:=triangleCornerRoot k w
      have hξ : ξ^k=w := triangleCornerRoot_pow k hk.ne' w
      have hξr : ‖ξ‖<r := by
        apply (pow_lt_pow_iff_left₀ (norm_nonneg ξ) hr.le hk.ne').mp
        rw [← norm_pow,hξ]
        simpa only [hBs,Metric.mem_ball,dist_zero_right] using hw
      have hξd : ξ∈d.target := (hball (show ξ∈Metric.ball 0 s from by simpa using hξr.trans hrs)).2
      have hqξ : q (d.symm ξ)=ξ := d.right_inv hξd
      have hy : d.symm ξ∈e.source := (hes _).mpr (by rw [hqξ]; exact hξr)
      refine ⟨d.symm ξ,hy,?_⟩
      rw [(hsmall _ hy).2,hqξ,hξ]
      rfl
    · rintro ⟨y,hy,rfl⟩
      exact ⟨q y^k,hpw y hy,(hsmall y hy).2.symm⟩
  apply modular_branchDisc_of_chart p c e k hk r hr rfl het heh hei himage heq
  · intro g hg
    apply hdis g
    exact hg.mono (Set.inter_subset_inter (Set.image_mono (fun y hy=>(hsmall y hy).1))
      (fun y hy=>(hsmall y hy).1))
  · intro g hg y
    rw [hes,hes,hstab g hg y]

instance modularLowerGroup_continuous : ContinuousConstSMul ModularLowerGroup UpperHalfPlane where
  continuous_const_smul g := (modularLowerGroup_holomorphic g).continuous

theorem modularUpperAction_on_lower (g : ModularLowerGroup) (z : LowerHalfPlane) :
    g • lowerToUpper z = lowerToUpper (g.val z) := by
  change lowerToUpper (g.val (lowerToUpper.symm (lowerToUpper z))) = _
  rw [lowerToUpper.symm_apply_apply]

/-- The finite cyclic stabilizer preserves the radial coordinate at its vertex. -/
private theorem modularCorner_stabilizer_norm (p : UpperHalfPlane) (u : ℂ) (hu : ‖u‖=1)
    (i j : Fin 3) (hi : modularTriangle.reflection i p=p) (hj : modularTriangle.reflection j p=p)
    (a : ModularLowerGroup) (ha : ∀ z, a•z=modularTriangle.reflection i (modularTriangle.reflection j z))
    (hst : MulAction.stabilizer ModularLowerGroup p=Subgroup.zpowers a)
    (g : ModularLowerGroup) (hg : g•p=p) (z : UpperHalfPlane) :
    ‖triangleCornerCoordinate p u (g•z)‖=‖triangleCornerCoordinate p u z‖ := by
  obtain ⟨v,hv,hvi⟩ := triangle_reflection_rotated_coordinate modularTriangle i p hi hu
  obtain ⟨w,hw,hwj⟩ := triangle_reflection_rotated_coordinate modularTriangle j p hj hu
  let H : Subgroup ModularLowerGroup :=
    { carrier:={b | ∀ y, ‖triangleCornerCoordinate p u (b•y)‖=‖triangleCornerCoordinate p u y‖}
      one_mem':=by simp
      mul_mem':=by intro b c hb hc y; rw [mul_smul,hb,hc]
      inv_mem':=by
        intro b hb y
        have he:=hb (b⁻¹•y)
        rw [smul_inv_smul] at he
        exact he.symm }
  have hgen : a∈H := by
    intro y
    rw [ha,hvi,hwj]
    simp only [norm_mul,Complex.norm_conj,hv,hw,one_mul]
  have hg' : g∈Subgroup.zpowers a := hst ▸ hg
  exact (Subgroup.zpowers_le.mpr hgen) hg' z

/-- A finite modular vertex admits a branch disc over its normalized value. -/
private theorem modular_branchDisc_vertex (p : LowerHalfPlane)
    (hp : lowerToUpper p∈frontier (modularTriangle.chamber : Set UpperHalfPlane))
    (i j : Fin 3) (hi : modularTriangle.reflection i (lowerToUpper p)=lowerToUpper p)
    (hj : modularTriangle.reflection j (lowerToUpper p)=lowerToUpper p)
    (a : ModularLowerGroup) (ha : ∀ z, a•z=modularTriangle.reflection i (modularTriangle.reflection j z))
    (hst : MulAction.stabilizer ModularLowerGroup (lowerToUpper p)=Subgroup.zpowers a) :
    Nonempty (BranchDisc.{0,0,0} lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate (modularCoordinate p)) := by
  obtain ⟨k,hk,_,_,_,u,hu,A,hA,hAd,hformula⟩ := trianglePlaneLift_boundary_germ modularTriangle (lowerToUpper p) hp
  let Q:=triangleCornerCoordinate (lowerToUpper p) u
  let q:=Q ∘ lowerToUpper
  have hQ : Topology.IsOpenEmbedding Q := Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨triangleCornerCoordinate_continuous _ _,triangleCornerCoordinate_injective _
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),triangleCornerCoordinate_isOpenMap _ hu⟩
  have hq : Topology.IsOpenEmbedding q := hQ.comp lowerToUpper.isOpenEmbedding
  have hq0 : q p=0 := triangleCornerCoordinate_center _ _
  have hqr : Set.range q=Metric.ball 0 1 := by
    rw [Set.range_comp,lowerToUpper.surjective.range_eq,Set.image_univ,triangleCornerCoordinate_range _ hu]
    ext w
    simp
  have hQh : Hol upperAtlas.charts complexCharts Q := by
    have hd:=UpperHalfPlane.mdifferentiable_iff.mp (triangleCornerCoordinate_mdifferentiable (lowerToUpper p) u)
    have hc : ContDiffOn ℂ 1 (Q ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0<z.im} :=
      hd.contDiffOn UpperHalfPlane.isOpen_upperHalfPlaneSet
    intro z
    exact UpperHalfPlane.contMDiffAt_iff.mpr (hc.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
  have hqh : Hol lowerAtlas.charts complexCharts q := hQh.comp lowerToUpper_biholomorphic.1
  have hf : modularCoordinate =ᶠ[𝓝 p] fun y=>A (q y^k) := by
    have he:=hformula.comp_tendsto lowerToUpper.continuous.continuousAt.tendsto
    change (fun y=>triangleCoordinate modularTriangle (lowerToUpper y)) =ᶠ[𝓝 p] _
    simpa only [triangleCoordinate_eq,q,Q,Function.comp_def] using he
  obtain ⟨V,hV,hsep⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self ModularLowerGroup (lowerToUpper p)
  let U:=lowerToUpper ⁻¹' V
  have hU : U∈𝓝 p := lowerToUpper.continuous.continuousAt.preimage_mem_nhds hV
  apply modular_branchDisc_of_power p q hq hq0 hqr hqh k hk A hA hAd hf U hU
  · intro g hg
    obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := hg
    apply lowerToUpper.injective
    rw [← modularUpperAction_on_lower]
    apply hsep g
    exact ⟨lowerToUpper (g.val x),⟨lowerToUpper x,hx,modularUpperAction_on_lower g x⟩,hy⟩
  · intro g hg y
    have hgp : g•lowerToUpper p=lowerToUpper p := by rw [modularUpperAction_on_lower,hg]
    have he:=modularCorner_stabilizer_norm (lowerToUpper p) u hu i j hi hj a ha hst g hgp (lowerToUpper y)
    rwa [modularUpperAction_on_lower] at he

/-- The upper modular coordinate is a quotient map. -/
private theorem modularUpperCoordinate_quotient : Topology.IsQuotientMap (triangleCoordinate modularTriangle) := by
  rw [triangleCoordinate_eq]
  exact (trianglePlaneHomeomorph modularTriangle).isQuotientMap.comp isQuotientMap_quotient_mk'

/-- The lower modular coordinate takes every finite value. -/
private theorem modularCoordinate_surjective : Function.Surjective modularCoordinate :=
  modularUpperCoordinate_quotient.surjective.comp lowerToUpper.surjective

/-- Away from the two elliptic values the modular quotient is a covering map. -/
theorem modularCoordinate_covering : IsCoveringMap
    (fun y : {y : LowerHalfPlane // modularCoordinate y∉({0,1}:Set ℂ)}=>
      (⟨modularCoordinate y,y.property⟩ : {z : ℂ // z∉({0,1}:Set ℂ)})) := by
  have hfG : ∀ {z w : UpperHalfPlane}, triangleCoordinate modularTriangle z=triangleCoordinate modularTriangle w ↔
      z∈MulAction.orbit ModularLowerGroup w := by
    intro z w
    rw [triangleCoordinate_orbits]
    exact Quotient.eq''
  have hc:=modularUpperCoordinate_quotient.isCoveringMapOn_of_properlyDiscontinuousSMul hfG
  have hc' : IsCoveringMapOn (triangleCoordinate modularTriangle) ({0,1}:Set ℂ)ᶜ := by
    apply hc.mono
    intro v hv
    obtain ⟨z,rfl⟩ := modularUpperCoordinate_quotient.surjective v
    refine ⟨z,modularTriangle.other_stabilizers z ?_ ?_,rfl⟩
    · intro he
      have hh := (triangleCoordinate_orbits modularTriangle z modularTriangle.p₁).mpr he
      have hv0 : triangleCoordinate modularTriangle modularTriangle.p₁=0 := by
        rw [triangleCoordinate_eq]; exact (trianglePlaneLift_vertex_values modularTriangle).1
      exact hv (by rw [hh,hv0]; simp)
    · intro he
      have hh := (triangleCoordinate_orbits modularTriangle z modularTriangle.p₂).mpr he
      have hv1 : triangleCoordinate modularTriangle modularTriangle.p₂=1 := by
        rw [triangleCoordinate_eq]; exact (trianglePlaneLift_vertex_values modularTriangle).2
      exact hv (by rw [hh,hv1]; simp)
  exact (hc'.comp_homeomorph lowerToUpper).isCoveringMap_restrictPreimage

/-- The two elliptic values admit uniform branch-disc charts. -/
private theorem modularCoordinate_branchDisc (z : ℂ) (hz : z∈({0,1}:Set ℂ)) :
    Nonempty (BranchDisc.{0,0,0} lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate z) := by
  have hv:=triangle_vertex_properties modularTriangle
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · rw [← modularCoordinate_normalized.1]
    apply modular_branchDisc_vertex modularFirstPoint ?_ 0 1 hv.1.2.1 hv.1.2.2 modularTriangle.g₁
      modularTriangle.first_product modularTriangle.first_stabilizer
    rw [modularTriangle.edge_boundary]
    exact ⟨hv.1.1,0,hv.1.2.1⟩
  · have he:=Set.mem_singleton_iff.mp hz
    subst z
    rw [← modularCoordinate_normalized.2.1]
    apply modular_branchDisc_vertex modularSecondPoint ?_ 1 2 hv.2.2.1 hv.2.2.2 modularTriangle.g₂
      modularTriangle.second_product modularTriangle.second_stabilizer
    rw [modularTriangle.edge_boundary]
    exact ⟨hv.2.1,1,hv.2.2.1⟩

def modularBranchedCover : CurveBranchedCover.{0,0,0} lowerAtlas ⟨complexCharts,by infer_instance⟩ where
  map:=modularCoordinate
  holomorphic:=modularCoordinate_holomorphic
  surjective:=modularCoordinate_surjective
  branchValues:={0,1}
  closed:=Set.toFinite _ |>.isClosed
  discrete:=by infer_instance
  covering:=modularCoordinate_covering
  branchDisc:=fun z hz=>Classical.choice (modularCoordinate_branchDisc z hz)

theorem modularBranchedCover_map : modularBranchedCover.map=modularCoordinate ∧
    modularBranchedCover.branchValues={0,1} := ⟨rfl,rfl⟩

end ComplexGeometry
end
