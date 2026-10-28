/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.DiscQuotient
import Lib.Topology.Covering.StabilizerNeighborhood

/-!
# The Cayley coordinate at a point of the upper half-plane

For `p ∈ ℍ` the map `z ↦ (z - p)/(z - p̄)` is a biholomorphism of `ℍ` onto the unit disc
(`cayleyHomeomorph`, `cayleyHomeomorph_formula`, `cayleyHomeomorph_biholomorphic`), with inverse
`w ↦ (p - w p̄)/(1 - w)` and the explicit imaginary part of the inverse
(`cayleyHomeomorph_inverse`). A Möbius transformation fixing `p` acts in this coordinate as the
rotation by its rotation factor (`cayley_rotation`); when it has exact order `m` as a
transformation, the rotation factor is a primitive `m`-th root of unity (`cayley_rotation_order`).
The rotation `z ↦ (cos θ z + sin θ)/(-sin θ z + cos θ)` fixing `i` has derivative `e^{2iθ}` there
(`rotation_derivative`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
/-- The Cayley coordinate `z ↦ (z - p)/(z - p̄)` of the upper half-plane centred at `p`. -/
def cayleyHomeomorph (p : UpperHalfPlane) : UpperHalfPlane ≃ₜ discOpen 1 where
  toFun z := ⟨StabilizerNeighborhood.cayleyInv p z, by
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    exact StabilizerNeighborhood.norm_cayleyInv_lt_one p z.im_pos⟩
  invFun w := UpperHalfPlane.mk (StabilizerNeighborhood.cayley p w.val)
    (StabilizerNeighborhood.cayley_im_pos p (by
      have hw : w.val ∈ Metric.ball (0 : ℂ) 1 := w.property
      rwa [Metric.mem_ball, dist_zero_right] at hw))
  left_inv z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_mk]
    exact StabilizerNeighborhood.cayley_cayleyInv p z.im_pos
  right_inv w := by
    have hw : ‖w.val‖ < 1 := by
      have hw : w.val ∈ Metric.ball (0 : ℂ) 1 := w.property
      rwa [Metric.mem_ball, dist_zero_right] at hw
    apply Subtype.ext
    show StabilizerNeighborhood.cayleyInv p (StabilizerNeighborhood.cayley p w.val) = w.val
    exact StabilizerNeighborhood.cayleyInv_cayley p hw
  continuous_toFun := (StabilizerNeighborhood.continuous_cayleyInv_coe p).subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    refine StabilizerNeighborhood.continuous_cayley_comp p continuous_subtype_val fun w => ?_
    have hw : w.val ∈ Metric.ball (0 : ℂ) 1 := w.property
    rwa [Metric.mem_ball, dist_zero_right] at hw

private theorem norm_lt_one (w : discOpen 1) : ‖w.val‖ < 1 := by
  have hw : w.val ∈ Metric.ball (0 : ℂ) 1 := w.property
  rwa [Metric.mem_ball, dist_zero_right] at hw

/-- The Cayley map `w ↦ (w - p)/(w - p̄)` is complex differentiable on the upper half-plane of `ℂ`. -/
theorem cayleyInv_contDiffAt (p : UpperHalfPlane) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℂ 1 (StabilizerNeighborhood.cayleyInv p) z := by
  unfold StabilizerNeighborhood.cayleyInv
  exact ((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).div
    ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const)
    (StabilizerNeighborhood.cayleyInv_denom_ne_zero p hz)

/-- The inverse Cayley map `w ↦ (p - w p̄)/(1 - w)` is complex differentiable on the unit disc. -/
theorem cayley_contDiffAt (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1) :
    ContDiffAt ℂ 1 (StabilizerNeighborhood.cayley p) w := by
  unfold StabilizerNeighborhood.cayley
  exact contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
    (contDiffAt_const.sub contDiffAt_id)
    (StabilizerNeighborhood.one_sub_ne_zero_of_norm_lt_one hw))

/-- The Cayley coordinate has modulus `tanh(d/2)` at hyperbolic distance `d` from the centre. -/
theorem norm_cayley (p z : UpperHalfPlane) :
    ‖(cayleyHomeomorph p z).val‖ = Real.tanh (dist z p/2) := by
  set v := (StabilizerNeighborhood.hyperbolicExp p).symm z
  have hz : StabilizerNeighborhood.hyperbolicExp p v = z := Homeomorph.apply_symm_apply _ z
  have hc : (cayleyHomeomorph p z).val =
      StabilizerNeighborhood.discCoord p.im v := by
    show StabilizerNeighborhood.cayleyInv p z = _
    rw [← hz, StabilizerNeighborhood.hyperbolicExp_coe,
      StabilizerNeighborhood.cayleyInv_cayley p (StabilizerNeighborhood.norm_discCoord_lt_one _ v)]
  rw [hc, StabilizerNeighborhood.norm_discCoord_of_pos p.im_pos, dist_comm, ← hz,
    StabilizerNeighborhood.hyperbolicExp_distance]
  congr 1
  field_simp

/-- The Cayley coordinate is `(z - p)/(z - p̄)`. -/
theorem cayleyHomeomorph_formula (p z : UpperHalfPlane) :
    (cayleyHomeomorph p z).val=((z:ℂ)-(p:ℂ))/((z:ℂ)-conj (p:ℂ)) := by
  show StabilizerNeighborhood.cayleyInv p z = _
  have hpbar : (p.re : ℂ) - (p.im : ℂ) * Complex.I = conj (p : ℂ) := by
    apply Complex.ext <;> simp
  unfold StabilizerNeighborhood.cayleyInv
  rw [← hpbar, StabilizerNeighborhood.coe_eq_re_add_im p]
  congr 1 <;> ring

/-- The inverse Cayley coordinate is `w ↦ (p - w p̄)/(1 - w)`, with imaginary part
`im p (1 - |w|²)/|1 - w|²`. -/
theorem cayleyHomeomorph_inverse (p : UpperHalfPlane) (w : discOpen 1) :
    ((cayleyHomeomorph p).symm w : ℂ)=((p:ℂ)-w.val*conj (p:ℂ))/(1-w.val) ∧
    ((cayleyHomeomorph p).symm w).im=p.im*(1-‖w.val‖^2)/‖1-w.val‖^2 := by
  have hw := norm_lt_one w
  refine ⟨?_, StabilizerNeighborhood.cayley_im p hw⟩
  have h1 : (1 : ℂ) - w.val ≠ 0 := StabilizerNeighborhood.one_sub_ne_zero_of_norm_lt_one hw
  have hpbar : conj (p : ℂ) = (p.re : ℂ) - (p.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  show StabilizerNeighborhood.cayley p w.val = _
  unfold StabilizerNeighborhood.cayley
  rw [hpbar, StabilizerNeighborhood.coe_eq_re_add_im p]
  field_simp
  ring

/-- The Cayley coordinate is a biholomorphism of `ℍ` onto the unit disc. -/
theorem cayleyHomeomorph_biholomorphic (p : UpperHalfPlane) :
    Bihol (inferInstance : ChartedSpace ℂ UpperHalfPlane) (discAtlas 1).charts
      (cayleyHomeomorph p) := by
  constructor
  · refine (hol_restricted_iff (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ) (discOpen 1)
      (⟨inferInstance, inferInstance⟩ : Atlas ℂ UpperHalfPlane) _).2 ?_
    show ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => StabilizerNeighborhood.cayleyInv p z)
    intro z
    have hc : ContDiffAt ℂ 1 (StabilizerNeighborhood.cayleyInv p) (z : ℂ) :=
      cayleyInv_contDiffAt p z.im_pos
    exact hc.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)
  · show @ContMDiff ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (discOpen 1) _ (discAtlas 1).charts ℂ _ _ ℂ _ 𝓘(ℂ)
      UpperHalfPlane _ _ 1 (cayleyHomeomorph p).symm
    let _d := (discAtlas 1).charts
    intro w
    have hw := norm_lt_one w
    have him : 0 < (StabilizerNeighborhood.cayley p w.val).im :=
      StabilizerNeighborhood.cayley_im_pos p hw
    have hval : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val : discOpen 1 → ℂ) w :=
      restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ) (discOpen 1) w
    have hc : ContDiffAt ℂ 1 (StabilizerNeighborhood.cayley p) w.val := cayley_contDiffAt p hw
    have h := (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) him).comp w
      (hc.contMDiffAt.comp w hval)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => ?_)
    have hw' := norm_lt_one w'
    show (cayleyHomeomorph p).symm w' = UpperHalfPlane.ofComplex
      (StabilizerNeighborhood.cayley p w'.val)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (StabilizerNeighborhood.cayley_im_pos p hw')]
    rfl

/-- A Möbius transformation fixing `p` acts in the Cayley coordinate by its rotation factor. -/
theorem cayley_rotation (p : UpperHalfPlane) (A : SL(2,ℝ)) (hA : A • p=p) (z : UpperHalfPlane) :
    (cayleyHomeomorph p (A • z)).val =
      StabilizerNeighborhood.rotationFactor p A*(cayleyHomeomorph p z).val :=
  StabilizerNeighborhood.cayleyInv_sl_smul p A hA z

/-- A Möbius transformation fixing `p` of exact order `m` as a transformation has a primitive
`m`-th root of unity as rotation factor. -/
theorem cayley_rotation_order (p : UpperHalfPlane) (A : SL(2,ℝ)) (hA : A • p=p)
    (m : ℕ) (hm : 0 < m)
    (hperiod : ∀ z : UpperHalfPlane, A^m • z=z)
    (hexact : ∀ k : ℕ, 0 < k → k < m → ∃ z : UpperHalfPlane, A^k • z ≠ z) :
    IsPrimitiveRoot (StabilizerNeighborhood.rotationFactor p A) m := by
  set ρ := StabilizerNeighborhood.rotationFactor p A
  have hpow : ∀ (k : ℕ) (z : UpperHalfPlane),
      (cayleyHomeomorph p (A^k • z)).val = ρ^k * (cayleyHomeomorph p z).val := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_smul, one_mul]
    | succ k ih => intro z; rw [pow_succ', mul_smul, cayley_rotation p A hA, ih, pow_succ', mul_assoc]
  -- a point with nonzero Cayley coordinate
  let w₀ : discOpen 1 := ⟨1/2, by
    show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    norm_num⟩
  let z₀ := (cayleyHomeomorph p).symm w₀
  have hz₀ : (cayleyHomeomorph p z₀).val ≠ 0 := by
    rw [Homeomorph.apply_symm_apply]
    norm_num [w₀]
  have hone : ∀ k : ℕ, ρ^k = 1 ↔ ∀ z : UpperHalfPlane, A^k • z = z := by
    intro k
    constructor
    · intro hk z
      apply (cayleyHomeomorph p).injective
      apply Subtype.ext
      rw [hpow, hk, one_mul]
    · intro hk
      have h := hpow k z₀
      rw [hk z₀] at h
      exact (mul_eq_right₀ hz₀).1 h.symm
  refine IsPrimitiveRoot.mk_of_lt ρ hm ((hone m).2 hperiod) fun l hl hlm hρ => ?_
  obtain ⟨z, hz⟩ := hexact l hl hlm
  exact hz ((hone l).1 hρ z)

/-- The rotation `z ↦ (cos θ z + sin θ)/(-sin θ z + cos θ)` has derivative `e^{2iθ}` at `i`. -/
theorem rotation_derivative (θ : ℝ) :
    HasDerivAt (fun z : ℂ => ((Real.cos θ:ℂ)*z+(Real.sin θ:ℂ))/
      (-(Real.sin θ:ℂ)*z+(Real.cos θ:ℂ))) (Complex.exp (2*θ*Complex.I)) Complex.I := by
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have hcs : c^2 + s^2 = 1 := by
    simp only [c, s]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  have hden : -s*Complex.I+c ≠ 0 := by
    intro h
    have h0 : (1:ℂ) = 0 := by
      linear_combination -hcs + (c + s*Complex.I) * h + s^2 * Complex.I_sq
    exact one_ne_zero h0
  have hnum : HasDerivAt (fun z : ℂ => c*z+s) c Complex.I := by
    simpa using ((hasDerivAt_id Complex.I).const_mul c).add_const s
  have hdenom : HasDerivAt (fun z : ℂ => -s*z+c) (-s) Complex.I := by
    simpa using ((hasDerivAt_id Complex.I).const_mul (-s)).add_const c
  refine (hnum.div hdenom hden).congr_deriv ?_
  have hexp : Complex.exp (2*θ*Complex.I) = (c^2 - s^2) + 2*s*c*Complex.I := by
    rw [show (2*(θ:ℂ)*Complex.I) = ((2*θ : ℝ) : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul,
      Real.sin_two_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    linear_combination hcs
  rw [hexp, div_eq_iff (pow_ne_zero 2 hden)]
  linear_combination -(c^2+s^2) * hcs -
    ((c^2 - s^2)*s^2 - 4*s^2*c^2 + 2*s^3*c*Complex.I) * Complex.I_sq
end ComplexGeometry.Finite
end
