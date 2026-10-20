/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Shared.Proof.LCP.PeriodConstruction
import Center.Native.ClosedCenterGluing

/-!
# The native base against the old base

`Center/Native/HyperbolicBase.lean` lets `Γ = ℤ/3 * ℤ/4` act on `ℍ` by the rotations `ell₁`
(by `2π/3` about `t₁ i`) and `ell₂` (by `π/2` about `i`), with the cusp at `1 + √2`;
`Shared/Proof/LCP/PeriodConstruction.lean` (moved from `Hopf/Proof/LCP/`) lets the same group `SpecialPeriods.TriangleGroup` act by
`generatorOneSL` (about `e^{2πi/3}`) and `generatorTwoSL` (about `-(2 + √2)/2 + (√2/2) i`), with
the cusp at `∞`.  The two are conjugate in `SL(2, ℝ)`:

  `conjugator = (1/s) · [[0, -2w], [1, w]]`, `w = 1 + √2`, `s = √(2w)`,

carries `ell₁` to `generatorOneSL⁻¹` and `ell₂` to `-generatorTwoSL⁻¹`, i.e. intertwines the two
actions along the automorphism `flip` of `Γ` that inverts both generators.  Hence `z ↦ conjugator • z`
descends to a homeomorphism `ℍ/Γ ≃ₜ ℍ/TriangleGroup` (`baseHomeomorph`) and to
`ℍ/Γ ∪ {cusp} ≃ₜ TriangleCompactifiedOrbitSpace` (`compactBaseHomeomorph`), cusp point to cusp point.
-/

open Set Topology
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Center.Native.BaseAgreement

open Center.Native SpecialPeriods

/-! ### The conjugator -/

/-- The scale `s = √(2w)`, `w = 1 + √2`. -/
def scale : ℝ := Real.sqrt (2 * Triangle.width)

theorem scale_pos : 0 < scale := Real.sqrt_pos.mpr (by have := Triangle.width_pos; linarith)

theorem scale_ne_zero : scale ≠ 0 := scale_pos.ne'

theorem scale_mul_self : scale * scale = 2 * Triangle.width :=
  Real.mul_self_sqrt (by have := Triangle.width_pos; linarith)

/-- The matrix `(1/s) · [[0, -2w], [1, w]]` conjugating the native representation to the old. -/
def conjugator : SL(2, ℝ) :=
  ⟨!![0, -scale; scale⁻¹, Triangle.width / scale], by
    have hs := scale_ne_zero
    simp [Matrix.det_fin_two_of]
    field_simp⟩

@[simp] theorem coe_conjugator :
    (conjugator : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -scale; scale⁻¹, Triangle.width / scale] := rfl

/-- `ell₁` in terms of `w`: `t₁ = √3 w`, so `ell₁ = [[1/2, 3w/2], [-1/(2w), 1/2]]`. -/
theorem coe_ell₁_width :
    (ell₁ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1 / 2, 3 * Triangle.width / 2; -1 / (2 * Triangle.width), 1 / 2] := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hw : Triangle.width ≠ 0 := Triangle.width_ne_zero
  have ht : t₁ = √3 * Triangle.width := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ell₁, ht]
  all_goals field_simp
  all_goals nlinarith [h3]

theorem conjugator_mul_ell₁ : conjugator * ell₁ = Triangle.generatorOneSL⁻¹ * conjugator := by
  have hs := scale_ne_zero
  have hss := scale_mul_self
  have hw : Triangle.width ≠ 0 := Triangle.width_ne_zero
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, coe_conjugator, coe_ell₁_width,
    Triangle.coe_generatorOneSL, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    nlinarith [hss]

theorem conjugator_mul_ell₂ : conjugator * ell₂ = -Triangle.generatorTwoSL⁻¹ * conjugator := by
  have hs := scale_ne_zero
  have hss := scale_mul_self
  have hw : Triangle.width ≠ 0 := Triangle.width_ne_zero
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hwdef : Triangle.width = 1 + √2 := rfl
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv, coe_conjugator,
    Triangle.coe_generatorTwoSL, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ell₂, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    field_simp <;> nlinarith [hss, h2]

/-! ### The intertwining automorphism -/

/-- The automorphism of `Γ = ℤ/3 * ℤ/4` inverting both generators. -/
def flip : Γ →* Γ :=
  Γ.lift a₁⁻¹ a₂⁻¹ (by rw [inv_pow, a₁_pow_three, inv_one]) (by rw [inv_pow, a₂_pow_four, inv_one])

@[simp] theorem flip_a₁ : flip a₁ = a₁⁻¹ := Γ.lift_a₁ _ _ _ _
@[simp] theorem flip_a₂ : flip a₂ = a₂⁻¹ := Γ.lift_a₂ _ _ _ _

theorem flip_flip (g : Γ) : flip (flip g) = g := by
  have h : flip.comp flip = MonoidHom.id Γ :=
    Γ.hom_ext (by simp) (by simp)
  exact congrArg (fun f : Γ →* Γ => f g) h

/-- The old action of `Γ = TriangleGroup` on `ℍ`, as a homomorphism to permutations. -/
abbrev oldRep : Γ →* Equiv.Perm ℍ := triangleGeometricRepresentation

theorem oldRep_a₁ : oldRep a₁ = Triangle.realSLPermutation Triangle.generatorOneSL := by
  change triangleGeometricRepresentation triangleGenerator₁ = _
  rw [triangleGeometricRepresentation_generator₁]
  rfl

theorem oldRep_a₂ : oldRep a₂ = Triangle.realSLPermutation Triangle.generatorTwoSL := by
  change triangleGeometricRepresentation triangleGenerator₂ = _
  rw [triangleGeometricRepresentation_generator₂]
  rfl

theorem oldRep_inv_a₁ (z : ℍ) : oldRep a₁⁻¹ z = Triangle.generatorOneSL⁻¹ • z := by
  rw [map_inv, oldRep_a₁, ← map_inv]
  rfl

theorem oldRep_inv_a₂ (z : ℍ) : oldRep a₂⁻¹ z = Triangle.generatorTwoSL⁻¹ • z := by
  rw [map_inv, oldRep_a₂, ← map_inv]
  rfl

/-- The native action conjugated by `conjugator`, as a homomorphism to permutations. -/
def conjugatedRep : Γ →* Equiv.Perm ℍ :=
  (MulAut.conj (MulAction.toPerm conjugator)).toMonoidHom.comp (MulAction.toPermHom Γ ℍ)

theorem conjugatedRep_apply (g : Γ) (z : ℍ) :
    conjugatedRep g z = conjugator • baseAction g (conjugator⁻¹ • z) := by
  simp only [conjugatedRep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Equiv.Perm.coe_mul, Function.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Γ_smul_def]
  rfl

theorem sl_smul_inv_smul (m : SL(2, ℝ)) (z : ℍ) : m • m⁻¹ • z = z := by
  rw [← mul_smul, mul_inv_cancel, one_smul]

/-- The intertwining identity on the generators and hence on `Γ`: the native action followed by
`conjugator` is `conjugator` followed by the old action of the flipped element. -/
theorem conjugatedRep_eq : conjugatedRep = oldRep.comp flip := by
  apply Γ.hom_ext
  · refine Equiv.ext fun z => ?_
    rw [MonoidHom.comp_apply, flip_a₁, conjugatedRep_apply, baseAction_a₁, slToHomeo_apply,
      oldRep_inv_a₁, ← mul_smul, conjugator_mul_ell₁, mul_smul, sl_smul_inv_smul]
  · refine Equiv.ext fun z => ?_
    rw [MonoidHom.comp_apply, flip_a₂, conjugatedRep_apply, baseAction_a₂, slToHomeo_apply,
      oldRep_inv_a₂, ← mul_smul, conjugator_mul_ell₂, mul_smul, sl_smul_inv_smul,
      ← neg_one_mul, mul_smul, sl_neg_one_smul]

theorem conjugator_smul_baseAction (g : Γ) (z : ℍ) :
    conjugator • baseAction g z = oldRep (flip g) (conjugator • z) := by
  have h := congrArg (fun f : Γ →* Equiv.Perm ℍ => f g (conjugator • z)) conjugatedRep_eq
  simp only [conjugatedRep_apply, MonoidHom.comp_apply] at h
  rwa [← mul_smul, inv_mul_cancel, one_smul] at h

theorem conjugator_inv_smul_oldRep (g : Γ) (z : ℍ) :
    conjugator⁻¹ • oldRep g z = baseAction (flip g) (conjugator⁻¹ • z) := by
  have h := conjugator_smul_baseAction (flip g) (conjugator⁻¹ • z)
  rw [flip_flip, sl_smul_inv_smul] at h
  rw [← h, ← mul_smul, inv_mul_cancel, one_smul]

/-! ### The base identification -/

/-- The orbit relation of the old action. -/
abbrev oldOrbitRel : Setoid ℍ :=
  letI := triangleGeometricAction
  MulAction.orbitRel TriangleGroup ℍ

theorem oldOrbitRel_iff (z w : ℍ) : oldOrbitRel z w ↔ ∃ g : Γ, oldRep g w = z := Iff.rfl

theorem orbitRel_iff (z w : ℍ) : MulAction.orbitRel Γ ℍ z w ↔ ∃ g : Γ, baseAction g w = z := Iff.rfl

/-- The old orbit space is the quotient by `oldOrbitRel`. -/
theorem triangleOrbitSpace_def : TriangleOrbitSpace = Quotient oldOrbitRel := rfl

/-- `z ↦ conjugator • z` carries native orbits to old orbits. -/
theorem orbitRel_iff_oldOrbitRel (z w : ℍ) :
    MulAction.orbitRel Γ ℍ z w ↔ oldOrbitRel (conjugator • z) (conjugator • w) := by
  rw [orbitRel_iff, oldOrbitRel_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨flip g, (conjugator_smul_baseAction g w).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨flip g, ?_⟩
    have h := conjugator_inv_smul_oldRep g (conjugator • w)
    rw [hg, ← mul_smul, inv_mul_cancel, one_smul, ← mul_smul, inv_mul_cancel, one_smul] at h
    exact h.symm

/-- The equivalence of orbit spaces induced by the conjugator. -/
def baseEquiv : BaseOrbifold ≃ TriangleOrbitSpace :=
  Quotient.congr (MulAction.toPerm conjugator) orbitRel_iff_oldOrbitRel

theorem baseEquiv_mk (z : ℍ) : baseEquiv (baseMk z) = triangleOrbitProjection (conjugator • z) := rfl

theorem baseEquiv_symm_mk (z : ℍ) :
    baseEquiv.symm (triangleOrbitProjection z) = baseMk (conjugator⁻¹ • z) := rfl

theorem continuous_baseEquiv : Continuous baseEquiv := by
  refine (isQuotientMap_quotient_mk' (s := MulAction.orbitRel Γ ℍ)).continuous_iff.mpr ?_
  exact (continuous_quotient_mk' (s := oldOrbitRel)).comp (continuous_const_smul conjugator)

theorem continuous_baseEquiv_symm : Continuous baseEquiv.symm := by
  refine (isQuotientMap_quotient_mk' (s := oldOrbitRel)).continuous_iff.mpr ?_
  exact (continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)).comp
    (continuous_const_smul conjugator⁻¹)

/-- The identification `ℍ/Γ ≃ₜ ℍ/TriangleGroup` of the native base with the old base. -/
def baseHomeomorph : BaseOrbifold ≃ₜ TriangleOrbitSpace where
  toEquiv := baseEquiv
  continuous_toFun := continuous_baseEquiv
  continuous_invFun := continuous_baseEquiv_symm

theorem baseHomeomorph_mk (z : ℍ) :
    baseHomeomorph (baseMk z) = triangleOrbitProjection (conjugator • z) := rfl

/-- The identification of the compactified bases, cusp point to cusp point. -/
def compactBaseHomeomorph : CompactBase ≃ₜ TriangleCompactifiedOrbitSpace :=
  baseHomeomorph.onePointCongr

@[simp] theorem compactBaseHomeomorph_cuspPoint :
    compactBaseHomeomorph cuspPoint = triangleCuspPoint := rfl

theorem compactBaseHomeomorph_coe (b : BaseOrbifold) :
    compactBaseHomeomorph (b : CompactBase) = triangleOpenInclusion (baseHomeomorph b) := rfl

end Center.Native.BaseAgreement

end
