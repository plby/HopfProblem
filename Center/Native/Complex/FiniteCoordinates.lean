/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FiniteMarking
import Lib.Geometry.Complex.Cayley
import Lib.Geometry.Manifold.Morse.Cubic.Tanh
import Lib.Geometry.Complex.Examples.Shear

/-!
# Cayley coordinates at the native finite cone points

At the cone point `pᵢ` the native elliptic generator acts in the Cayley coordinate centred at `pᵢ`
as the rotation by the positive multiplier `e^{2πi/mᵢ}` (`nativeMultiplier`,
`native_positive_rotation`), a primitive `mᵢ`-th root of unity (`native_multiplier_primitive`).
The Cayley coordinate maps the hyperbolic disc of radius `r` about `pᵢ` biholomorphically onto the
Euclidean disc of radius `tanh(r/2)` (`cayleyRadius`, `nativeDiscCoordinate`,
`nativeDiscCoordinate_formula`, `nativeDiscCoordinate_biholomorphic`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts
/-- The positive rotation multiplier `e^{2πi/mᵢ}` at the cone point `pᵢ`. -/
def nativeMultiplier (i : Fin 2) : ℂ := Complex.exp (2*Real.pi*Complex.I/(Center.Native.FinitePoint.order i:ℂ))

private theorem rotationFactor_ell_zero :
    StabilizerNeighborhood.rotationFactor (point 0) (ell 0) = nativeMultiplier 0 := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht : (Center.Native.t₁ : ℂ) ≠ 0 := by exact_mod_cast Center.Native.t₁_pos.ne'
  have hexp : nativeMultiplier 0 = -1/2 + ((√3/2 : ℝ) : ℂ)*Complex.I := by
    unfold nativeMultiplier
    rw [show 2*(Real.pi:ℂ)*Complex.I/((order 0 : ℕ) : ℂ) = ((Real.pi - Real.pi/3 : ℝ) : ℂ)*Complex.I by
      rw [show order 0 = 3 from rfl]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast
    ring
  rw [hexp]
  simp only [StabilizerNeighborhood.rotationFactor, StabilizerNeighborhood.slDenom, ell,
    ↓reduceIte, Center.Native.ell₁, point_zero_coe]
  simp
  have h3' : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by exact_mod_cast h3
  have hs : -(((√3:ℝ):ℂ) / 2) / (Center.Native.t₁:ℂ) * ((Center.Native.t₁:ℂ) * Complex.I) =
      -(((√3:ℝ):ℂ)/2*Complex.I) := by field_simp
  have hd : -(((√3:ℝ):ℂ)/2*Complex.I) + 2⁻¹ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [hs, div_eq_iff hd]
  linear_combination (Complex.I^2/4) * h3' + (3/4) * Complex.I_sq

private theorem rotationFactor_ell_one :
    StabilizerNeighborhood.rotationFactor (point 1) (ell 1) = nativeMultiplier 1 := by
  have hexp : nativeMultiplier 1 = Complex.I := by
    unfold nativeMultiplier
    rw [show 2*(Real.pi:ℂ)*Complex.I/((order 1 : ℕ) : ℂ) = (Real.pi:ℂ)/2*Complex.I by
      rw [show order 1 = 4 from rfl]; push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [hexp]
  simp only [StabilizerNeighborhood.rotationFactor, StabilizerNeighborhood.slDenom, ell,
    one_ne_zero, ↓reduceIte, Center.Native.ell₂, Center.Native.rot, point_one_coe]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hd : -(((√2:ℝ):ℂ)/2*Complex.I) + ((√2:ℝ):ℂ)/2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff hd]
  linear_combination (((√2:ℝ):ℂ)/2) * Complex.I_sq

private theorem rotationFactor_ell (i : Fin 2) :
    StabilizerNeighborhood.rotationFactor (point i) (ell i) = nativeMultiplier i := by
  match i with
  | 0 => exact rotationFactor_ell_zero
  | 1 => exact rotationFactor_ell_one

private theorem gen_smul_eq_ell (i : Fin 2) (z : UpperHalfPlane) : gen i • z = ell i • z := by
  simpa only [pow_one] using gen_pow_smul i 1 z

private theorem ell_fixes (i : Fin 2) : ell i • point i = point i := by
  rw [← gen_smul_eq_ell]
  exact gen_smul_point i

/-- In the Cayley coordinate at `pᵢ` the native generator is the rotation by the positive
multiplier. -/
theorem native_positive_rotation (i : Fin 2) (z : UpperHalfPlane) :
    (ComplexGeometry.Finite.cayleyHomeomorph (Center.Native.FinitePoint.Charts.point i) (Center.Native.FinitePoint.Charts.gen i • z)).val =
      nativeMultiplier i * (ComplexGeometry.Finite.cayleyHomeomorph (Center.Native.FinitePoint.Charts.point i) z).val := by
  rw [gen_smul_eq_ell, ComplexGeometry.Finite.cayley_rotation _ _ (ell_fixes i), rotationFactor_ell]

/-- The positive multiplier is a primitive root of unity of the order of the cone point. -/
theorem native_multiplier_primitive (i : Fin 2) : IsPrimitiveRoot (nativeMultiplier i) (Center.Native.FinitePoint.order i) :=
  Complex.isPrimitiveRoot_exp _ (by
    match i with
    | 0 => exact (by decide : (3 : ℕ) ≠ 0)
    | 1 => exact (by decide : (4 : ℕ) ≠ 0))

/-- The Euclidean radius `tanh(r/2)` of the Cayley image of the hyperbolic disc of radius `r`. -/
def cayleyRadius (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : ℝ := Real.tanh (r.val/2)

/-- The Cayley coordinate has modulus `tanh(d/2)` at hyperbolic distance `d` from the centre. -/
theorem norm_cayley (p z : UpperHalfPlane) :
    ‖(ComplexGeometry.Finite.cayleyHomeomorph p z).val‖ = Real.tanh (dist z p/2) := by
  set v := (StabilizerNeighborhood.hyperbolicExp p).symm z
  have hz : StabilizerNeighborhood.hyperbolicExp p v = z := Homeomorph.apply_symm_apply _ z
  have hc : (ComplexGeometry.Finite.cayleyHomeomorph p z).val =
      StabilizerNeighborhood.discCoord p.im v := by
    show StabilizerNeighborhood.cayleyInv p z = _
    rw [← hz, StabilizerNeighborhood.hyperbolicExp_coe,
      StabilizerNeighborhood.cayleyInv_cayley p (StabilizerNeighborhood.norm_discCoord_lt_one _ v)]
  rw [hc, StabilizerNeighborhood.norm_discCoord_of_pos p.im_pos, dist_comm, ← hz,
    StabilizerNeighborhood.hyperbolicExp_distance]
  congr 1
  field_simp

/-- A point lies in the hyperbolic disc of radius `r` about `pᵢ` exactly when its Cayley coordinate
has modulus less than `tanh(r/2)`. -/
theorem mem_disc_iff_cayley (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (z : UpperHalfPlane) :
    z ∈ Center.Native.FinitePoint.Charts.disc i r ↔
      ‖(ComplexGeometry.Finite.cayleyHomeomorph (point i) z).val‖ < cayleyRadius i r := by
  rw [mem_disc_iff, norm_cayley, cayleyRadius, Real.strictMono_tanh.lt_iff_lt]
  constructor <;> intro h <;> linarith

/-- The Cayley radius is less than one. -/
theorem cayleyRadius_lt_one (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    cayleyRadius i r < 1 := Real.tanh_lt_one _

/-- Membership in the open disc of radius `ρ`. -/
theorem mem_discOpen_iff (ρ : ℝ) (w : ℂ) :
    w ∈ ComplexGeometry.Finite.discOpen ρ ↔ ‖w‖ < ρ := by
  show w ∈ Metric.ball (0 : ℂ) ρ ↔ _
  rw [Metric.mem_ball, dist_zero_right]

/-- The Cayley coordinate of the hyperbolic disc of radius `r` about `pᵢ`, onto the Euclidean disc
of radius `tanh(r/2)`. -/
def nativeDiscCoordinate (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : Center.Native.FinitePoint.Charts.disc i r ≃ₜ ComplexGeometry.Finite.discOpen (cayleyRadius i r) where
  toFun z := ⟨(ComplexGeometry.Finite.cayleyHomeomorph (point i) z.val).val,
    (mem_discOpen_iff _ _).2 ((mem_disc_iff_cayley i r z.val).1 z.property)⟩
  invFun w := ⟨(ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm
      ⟨w.val, (mem_discOpen_iff _ _).2 (((mem_discOpen_iff _ _).1 w.property).trans
        (cayleyRadius_lt_one i r))⟩, by
    rw [mem_disc_iff_cayley, Homeomorph.apply_symm_apply]
    exact (mem_discOpen_iff _ _).1 w.property⟩
  left_inv z := by
    apply Subtype.ext
    show (ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm
      ⟨(ComplexGeometry.Finite.cayleyHomeomorph (point i) z.val).val, _⟩ = z.val
    rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    show ((ComplexGeometry.Finite.cayleyHomeomorph (point i))
      ((ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm ⟨w.val, _⟩)).val = w.val
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := (continuous_subtype_val.comp
    ((ComplexGeometry.Finite.cayleyHomeomorph (point i)).continuous.comp
      continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- The disc coordinate is the Cayley coordinate at `pᵢ`. -/
theorem nativeDiscCoordinate_formula (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (z : Center.Native.FinitePoint.Charts.disc i r) :
    (nativeDiscCoordinate i r z).val=(ComplexGeometry.Finite.cayleyHomeomorph (Center.Native.FinitePoint.Charts.point i) z.val).val := rfl

/-- The disc coordinate is a biholomorphism of the hyperbolic disc onto the Euclidean disc. -/
theorem nativeDiscCoordinate_biholomorphic (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Bihol (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)).charts
      (ComplexGeometry.Finite.discAtlas (cayleyRadius i r)).charts (nativeDiscCoordinate i r) := by
  have hc := ComplexGeometry.Finite.cayleyHomeomorph_biholomorphic (point i)
  have hv₁ := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
    (ComplexGeometry.Finite.discOpen 1)
  have hvρ := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
    (ComplexGeometry.Finite.discOpen (cayleyRadius i r))
  have hvd := restriction_holomorphic baseAtlas (Center.Native.FinitePoint.Charts.disc i r)
  constructor
  · refine (hol_restricted_iff (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
      (ComplexGeometry.Finite.discOpen (cayleyRadius i r))
      (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)) _).2 ?_
    show Hol _ _ ((Subtype.val ∘ ⇑(ComplexGeometry.Finite.cayleyHomeomorph (point i))) ∘
      (Subtype.val : Center.Native.FinitePoint.Charts.disc i r → UpperHalfPlane))
    exact hol_comp_explicit _ _ _ (hol_comp_explicit _ _ _ hv₁ hc.1) hvd
  · refine (hol_restricted_iff baseAtlas (Center.Native.FinitePoint.Charts.disc i r)
      (ComplexGeometry.Finite.discAtlas (cayleyRadius i r)) _).2 ?_
    have hincl : Hol (ComplexGeometry.Finite.discAtlas (cayleyRadius i r)).charts
        (ComplexGeometry.Finite.discAtlas 1).charts
        (fun w : ComplexGeometry.Finite.discOpen (cayleyRadius i r) =>
          (⟨w.val, (mem_discOpen_iff _ _).2 (((mem_discOpen_iff _ _).1 w.property).trans
            (cayleyRadius_lt_one i r))⟩ : ComplexGeometry.Finite.discOpen 1)) :=
      (hol_restricted_iff (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
        (ComplexGeometry.Finite.discOpen 1) (ComplexGeometry.Finite.discAtlas (cayleyRadius i r))
        _).2 hvρ
    show Hol _ _ (⇑(ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm ∘
      (fun w : ComplexGeometry.Finite.discOpen (cayleyRadius i r) =>
          (⟨w.val, (mem_discOpen_iff _ _).2 (((mem_discOpen_iff _ _).1 w.property).trans
            (cayleyRadius_lt_one i r))⟩ : ComplexGeometry.Finite.discOpen 1)))
    exact hol_comp_explicit _ _ _ hc.2 hincl

end Center.Native.Complex.Finite
end
