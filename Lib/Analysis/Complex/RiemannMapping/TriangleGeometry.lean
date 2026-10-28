/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.StripCompactification
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Manifold.Instances.RiemannSphere

/-! # Local sectors of a reflected geodesic triangle -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uG
def upperAtlas : Atlas ℂ UpperHalfPlane where
  charts := inferInstance
  manifold := by infer_instance

/-- Points off the imaginary axis are dense in the upper half-plane. -/
theorem upperHalfPlane_re_ne_zero_dense : Dense {z : UpperHalfPlane | (z : ℂ).re ≠ 0} :=
  (dense_compl_singleton (0 : ℝ)).preimage UpperHalfPlane.isOpenMap_re

/-- The reflection in the imaginary axis of the upper half-plane. -/
def upperAxisReflection : UpperHalfPlane ≃ₜ UpperHalfPlane where
  toFun z := ⟨-conj (z:ℂ),by simpa using z.im_pos⟩
  invFun z := ⟨-conj (z:ℂ),by simpa using z.im_pos⟩
  left_inv z := by apply UpperHalfPlane.ext; simp
  right_inv z := by apply UpperHalfPlane.ext; simp
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).neg
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).neg

/-- The axis reflection is an involution. -/
theorem upperAxisReflection_involution (z : UpperHalfPlane) :
    upperAxisReflection (upperAxisReflection z) = z := upperAxisReflection.left_inv z

/-- The axis reflection negates the real part. -/
theorem upperAxisReflection_re (z : UpperHalfPlane) :
    (upperAxisReflection z : ℂ).re = -(z:ℂ).re := by simp [upperAxisReflection]

/-- The axis reflection preserves the modulus. -/
theorem upperAxisReflection_norm (z : UpperHalfPlane) :
    ‖(upperAxisReflection z : ℂ)‖ = ‖(z:ℂ)‖ := by simp [upperAxisReflection]

/-- Dilation by two in the upper half-plane. -/
def upperDoubleHomeomorph : UpperHalfPlane ≃ₜ UpperHalfPlane where
  toFun z := ⟨2*(z:ℂ),by
    have hi : 0 < (z:ℂ).im := z.im_pos
    simpa only [Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero] using
      mul_pos (show (0:ℝ)<2 by norm_num) hi⟩
  invFun z := ⟨(z:ℂ)/2,by
    have hi : 0 < (z:ℂ).im := z.im_pos
    simpa only [Complex.div_ofNat_im] using div_pos hi (show (0:ℝ)<2 by norm_num)⟩
  left_inv z := by apply UpperHalfPlane.ext; simp
  right_inv z := by apply UpperHalfPlane.ext; dsimp; ring
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (continuous_const.mul UpperHalfPlane.continuous_coe)
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (UpperHalfPlane.continuous_coe.div_const (2:ℂ))

/-- Holomorphy of the dilation and its inverse. -/
theorem upperDoubleHomeomorph_biholomorphic : Bihol upperAtlas.charts upperAtlas.charts upperDoubleHomeomorph := by
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (2:ℂ)*(z:ℂ)) :=
    contMDiff_const.mul UpperHalfPlane.contMDiff_coe
  have hI : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (z:ℂ)/(2:ℂ)) :=
    UpperHalfPlane.contMDiff_coe.div_const 2
  constructor
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 upperDoubleHomeomorph
    have he : (fun z : UpperHalfPlane => UpperHalfPlane.ofComplex (2*(z:ℂ))) = upperDoubleHomeomorph :=
      funext (fun z => UpperHalfPlane.ofComplex_apply (upperDoubleHomeomorph z))
    rw [← he]
    intro z
    exact (UpperHalfPlane.contMDiffAt_ofComplex (upperDoubleHomeomorph z).im_pos).comp z (hF z)
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 upperDoubleHomeomorph.symm
    have he : (fun z : UpperHalfPlane => UpperHalfPlane.ofComplex ((z:ℂ)/2)) = upperDoubleHomeomorph.symm :=
      funext (fun z => UpperHalfPlane.ofComplex_apply (upperDoubleHomeomorph.symm z))
    rw [← he]
    intro z
    exact (UpperHalfPlane.contMDiffAt_ofComplex (upperDoubleHomeomorph.symm z).im_pos).comp z (hI z)

/-- The exponential of the primitive order-three angle. -/
theorem exp_two_pi_mul_I_div_three : Complex.exp (2*Real.pi*Complex.I/3) =
    (-1+(Real.sqrt 3:ℂ)*Complex.I)/2 := by
  have he : (2:ℂ)*Real.pi*Complex.I/3 = ((2*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_mul_I]
  have ht : 2*Real.pi/3 = Real.pi-Real.pi/3 := by ring
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,ht,Real.cos_pi_sub,Real.sin_pi_sub,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  push_cast
  ring

section
variable (G : Type uG) [Group G] [MulAction G UpperHalfPlane]
def triangleOrbit (z : UpperHalfPlane) : MulAction.orbitRel.Quotient G UpperHalfPlane := Quotient.mk _ z
abbrev CompactifiedTriangleQuotient := OnePoint (MulAction.orbitRel.Quotient G UpperHalfPlane)
structure ReflectedTriangle (m n : ℕ) where
  orders : 2 ≤ m ∧ 2 ≤ n ∧ (1:ℝ)/m+1/n < 1
  chamber : TopologicalSpace.Opens UpperHalfPlane
  nonempty : (chamber : Set UpperHalfPlane).Nonempty
  reflection : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane
  involution : ∀ i z, reflection i (reflection i z) = z
  antiMobius : ∀ i, ∃ a b c d : ℝ, a*d-b*c < 0 ∧
    ∀ z : UpperHalfPlane, (reflection i z : ℂ) = (a*conj (z:ℂ)+b)/(c*conj (z:ℂ)+d)
  compactTriangle : closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' chamber) ≃ₜ
    (Metric.closedBall (0:ℂ) 1)
  interior : ∀ x, ‖(compactTriangle x).val‖ < 1 ↔ ∃ z ∈ chamber, (z : OnePoint UpperHalfPlane) = x.val
  edge_boundary : frontier (chamber : Set UpperHalfPlane) =
    closure (chamber : Set UpperHalfPlane) ∩ {z | ∃ i, reflection i z = z}
  p₁ : UpperHalfPlane
  p₂ : UpperHalfPlane
  distinct : p₁ ≠ p₂
  first_vertex : {z ∈ closure (chamber : Set UpperHalfPlane) | reflection 0 z = z ∧ reflection 1 z = z} = {p₁}
  second_vertex : {z ∈ closure (chamber : Set UpperHalfPlane) | reflection 1 z = z ∧ reflection 2 z = z} = {p₂}
  no_third_finite_vertex : ¬ ∃ z ∈ closure (chamber : Set UpperHalfPlane), reflection 0 z = z ∧ reflection 2 z = z
  g₁ : G
  g₂ : G
  generators : Subgroup.closure {g₁,g₂} = ⊤
  first_product : ∀ z, g₁ • z = reflection 0 (reflection 1 z)
  second_product : ∀ z, g₂ • z = reflection 1 (reflection 2 z)
  first_order : orderOf g₁ = m
  second_order : orderOf g₂ = n
  faithful : FaithfulSMul G UpperHalfPlane
  proper : ProperlyDiscontinuousSMul G UpperHalfPlane
  holomorphic : ∀ g : G, Hol upperAtlas.charts upperAtlas.charts (fun z => g • z)
  cover : ∀ z, ∃ g : G, g • z ∈ closure (chamber : Set UpperHalfPlane) ∨
    reflection 1 (g • z) ∈ closure (chamber : Set UpperHalfPlane)
  same_triangle : ∀ z w, z ∈ closure (chamber : Set UpperHalfPlane) →
    w ∈ closure (chamber : Set UpperHalfPlane) → triangleOrbit G z = triangleOrbit G w → z = w
  across_triangles : ∀ z w, z ∈ closure (chamber : Set UpperHalfPlane) →
    w ∈ closure (chamber : Set UpperHalfPlane) →
    (triangleOrbit G z = triangleOrbit G (reflection 1 w) ↔ z = w ∧ z ∈ frontier (chamber : Set UpperHalfPlane))
  first_stabilizer : MulAction.stabilizer G p₁ = Subgroup.zpowers g₁
  second_stabilizer : MulAction.stabilizer G p₂ = Subgroup.zpowers g₂
  other_stabilizers : ∀ z, triangleOrbit G z ≠ triangleOrbit G p₁ →
    triangleOrbit G z ≠ triangleOrbit G p₂ → MulAction.stabilizer G z = ⊥
  cusp : UpperHalfPlane ≃ₜ UpperHalfPlane
  cusp_holomorphic : Bihol upperAtlas.charts upperAtlas.charts cusp
  cusp_shift : ∀ z, (cusp ((g₁*g₂)⁻¹ • z) : ℂ) = (cusp z : ℂ)+1
  height : ℝ
  height_positive : 0 < height
  precisely_invariant : ∀ g : G, (∃ z, height < (cusp z : ℂ).im ∧ height < (cusp (g • z) : ℂ).im) →
    g ∈ Subgroup.zpowers (g₁*g₂)⁻¹
  strip_left : ℝ
  strip : ∀ z, height < (cusp z : ℂ).im →
    (z ∈ chamber ↔ strip_left < (cusp z : ℂ).re ∧ (cusp z : ℂ).re < strip_left+1/2)
def triangleCornerCoordinate (p : UpperHalfPlane) (u : ℂ) (z : UpperHalfPlane) : ℂ :=
  u * ((z : ℂ) - (p : ℂ)) / ((z : ℂ) - conj (p : ℂ))
def TriangleCornerSector (C : TopologicalSpace.Opens UpperHalfPlane)
    (r : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane) (p : UpperHalfPlane)
    (k : ℕ) (i j : Fin 3) : Prop :=
  ∃ u : ℂ, ∃ ε : ℝ, ‖u‖ = 1 ∧ 0 < ε ∧ ε < 1 ∧
    (∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ C ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi / k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ))) ∧
    (∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ closure (C : Set UpperHalfPlane) ↔
        ∃ t θ : ℝ, 0 ≤ t ∧ t < ε ∧ 0 ≤ θ ∧ θ ≤ Real.pi / k ∧
          triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ))) ∧
    ((∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
        ((r i z = z ↔ (triangleCornerCoordinate p u z).im = 0) ∧
         (r j z = z ↔ (Complex.exp (-Complex.I * (Real.pi / k : ℝ)) *
           triangleCornerCoordinate p u z).im = 0))) ∨
     (∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
        ((r j z = z ↔ (triangleCornerCoordinate p u z).im = 0) ∧
         (r i z = z ↔ (Complex.exp (-Complex.I * (Real.pi / k : ℝ)) *
           triangleCornerCoordinate p u z).im = 0))))
variable {G} {m n : ℕ} (T : ReflectedTriangle G m n)
theorem triangle_chamber_avoids_reflections (z : UpperHalfPlane) (hz : z ∈ T.chamber) :
    ∀ i : Fin 3, T.reflection i z ≠ z := by
  intro i hi
  have hf : z ∈ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.edge_boundary]
    exact ⟨subset_closure hz, i, hi⟩
  rw [T.chamber.isOpen.frontier_eq] at hf
  exact hf.2 hz

/-- The pole of the centered disc coordinate lies outside the upper half-plane. -/
theorem triangleCornerCoordinate_denominator_ne (p z : UpperHalfPlane) :
    (z : ℂ) - conj (p : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.im (sub_eq_zero.mp h)
  simp only [Complex.conj_im] at he
  have hz : 0 < (z : ℂ).im := z.im_pos
  have hp : 0 < (p : ℂ).im := p.im_pos
  linarith

/-- The centered coordinate vanishes at its center. -/
theorem triangleCornerCoordinate_center (p : UpperHalfPlane) (u : ℂ) :
    triangleCornerCoordinate p u p = 0 := by
  simp [triangleCornerCoordinate]

/-- The centered coordinate takes values in the unit disc. -/
private theorem triangleCornerCoordinate_norm_lt (p z : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖triangleCornerCoordinate p u z‖ < 1 := by
  rw [triangleCornerCoordinate,norm_div,norm_mul,hu,one_mul,
    div_lt_one (norm_pos_iff.mpr (triangleCornerCoordinate_denominator_ne p z))]
  have he : ‖(z : ℂ) - conj (p : ℂ)‖ ^ 2 - ‖(z : ℂ) - p‖ ^ 2 = 4 * (z : ℂ).im * (p : ℂ).im := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    ring
  have hp : 0 < (z : ℂ).im * (p : ℂ).im := mul_pos z.im_pos p.im_pos
  nlinarith [norm_nonneg ((z : ℂ) - p),norm_nonneg ((z : ℂ) - conj (p : ℂ))]

/-- The centered coordinate is injective for a nonzero rotation factor. -/
theorem triangleCornerCoordinate_injective (p : UpperHalfPlane) {u : ℂ} (hu : u ≠ 0) :
    Function.Injective (triangleCornerCoordinate p u) := by
  intro z w he
  unfold triangleCornerCoordinate at he
  rw [mul_div_assoc,mul_div_assoc] at he
  have h := (div_eq_div_iff (triangleCornerCoordinate_denominator_ne p z)
    (triangleCornerCoordinate_denominator_ne p w)).mp (mul_left_cancel₀ hu he)
  have hp : (p : ℂ) - conj (p : ℂ) ≠ 0 := triangleCornerCoordinate_denominator_ne p p
  have hz : ((z : ℂ) - w) * ((p : ℂ) - conj (p : ℂ)) = 0 := by
    linear_combination h
  exact UpperHalfPlane.coe_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp))

/-- The centered coordinate is continuous throughout the upper half-plane. -/
theorem triangleCornerCoordinate_continuous (p : UpperHalfPlane) (u : ℂ) :
    Continuous (triangleCornerCoordinate p u) :=
  (continuous_const.mul (UpperHalfPlane.continuous_coe.sub continuous_const)).div
    (UpperHalfPlane.continuous_coe.sub continuous_const) (triangleCornerCoordinate_denominator_ne p)

/-- The inverse fractional-linear formula for the centered disc coordinate. -/
def triangleDiscInverse (p : UpperHalfPlane) (w : ℂ) : ℂ :=
  ((p : ℂ) - w * conj (p : ℂ)) / (1-w)

/-- The inverse centered coordinate takes the open unit disc into the upper half-plane. -/
theorem triangleDiscInverse_im_pos (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (triangleDiscInverse p w).im := by
  have hnorm : w.re*w.re + w.im*w.im < 1 := by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg w]
  have hw1 : 1-w ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hw
    exact lt_irrefl _ hw
  have hd : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr hw1
  unfold triangleDiscInverse
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ hd
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  have hp : 0 < (p : ℂ).im := p.im_pos
  nlinarith [mul_pos hp (sub_pos.mpr hnorm)]

/-- The inverse centered coordinate recovers an upper half-plane point. -/
theorem triangleDiscInverse_coordinate (p z : UpperHalfPlane) :
    triangleDiscInverse p (triangleCornerCoordinate p 1 z) = z := by
  have hd := triangleCornerCoordinate_denominator_ne p z
  have hp := triangleCornerCoordinate_denominator_ne p p
  have hn : 1 - ((z : ℂ) - p) / ((z : ℂ) - conj (p : ℂ)) ≠ 0 := by
    intro h
    have he := (div_eq_one_iff_eq hd).mp (sub_eq_zero.mp h).symm
    apply hp
    linear_combination -he
  unfold triangleDiscInverse triangleCornerCoordinate
  simp only [one_mul]
  field_simp [hd,hp,hn]
  <;> ring

/-- The centered coordinate recovers a point of the open unit disc from its inverse. -/
theorem triangleCoordinate_discInverse (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1) :
    triangleCornerCoordinate p 1 ⟨triangleDiscInverse p w,triangleDiscInverse_im_pos p hw⟩ = w := by
  have hw1 : 1-w ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he,norm_one] at hw
    exact lt_irrefl _ hw
  have hd := triangleCornerCoordinate_denominator_ne p
    ⟨triangleDiscInverse p w,triangleDiscInverse_im_pos p hw⟩
  unfold triangleCornerCoordinate
  simp only [one_mul,UpperHalfPlane.coe_mk]
  apply (div_eq_iff hd).2
  unfold triangleDiscInverse
  field_simp
  <;> ring

/-- The centered fractional-linear map identifies the upper half-plane with the open unit disc. -/
private def triangleDiscHomeomorph (p : UpperHalfPlane) : UpperHalfPlane ≃ₜ {w : ℂ // ‖w‖ < 1} where
  toFun z := ⟨triangleCornerCoordinate p 1 z,triangleCornerCoordinate_norm_lt p z (by simp)⟩
  invFun w := ⟨triangleDiscInverse p w.val,triangleDiscInverse_im_pos p w.property⟩
  left_inv z := UpperHalfPlane.coe_injective (triangleDiscInverse_coordinate p z)
  right_inv w := Subtype.ext (triangleCoordinate_discInverse p w.property)
  continuous_toFun := (triangleCornerCoordinate_continuous p 1).subtype_mk _
  continuous_invFun := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    exact (continuous_const.sub (continuous_subtype_val.mul continuous_const)).div
      (continuous_const.sub continuous_subtype_val) (fun w => by
        intro h
        have hw : w.val = (1 : ℂ) := (sub_eq_zero.mp h).symm
        have hn := w.property
        rw [hw,norm_one] at hn
        exact lt_irrefl _ hn)

/-- The chamber is connected because it is the interior of the specified closed disc. -/
private theorem triangle_chamber_connected : IsConnected (T.chamber : Set UpperHalfPlane) := by
  let S : Set (Metric.closedBall (0 : ℂ) 1) := {w | ‖w.val‖ < 1}
  have hSimage : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) '' S = Metric.ball 0 1 := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      change ‖v.val‖ < 1 at hv
      simpa only [Metric.mem_ball,dist_zero_right] using hv
    · intro hw
      have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hw
      exact ⟨⟨w,by simpa only [Metric.mem_closedBall,dist_zero_right] using hw'.le⟩,hw',rfl⟩
  have hS : IsPreconnected S := Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    (hSimage.symm ▸ (convex_ball (0 : ℂ) 1).isPreconnected)
  have hpre := hS.image T.compactTriangle.symm T.compactTriangle.symm.continuous.continuousOn
  have himage := hpre.image Subtype.val continuous_subtype_val.continuousOn
  have he : Subtype.val '' (T.compactTriangle.symm '' S) =
      ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' T.chamber := by
    ext x
    constructor
    · rintro ⟨q,⟨w,hw,rfl⟩,rfl⟩
      apply (T.interior (T.compactTriangle.symm w)).mp
      rw [T.compactTriangle.apply_symm_apply]
      exact hw
    · rintro ⟨z,hz,rfl⟩
      let q : closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' T.chamber) :=
        ⟨(z : OnePoint UpperHalfPlane),subset_closure ⟨z,hz,rfl⟩⟩
      refine ⟨q,⟨T.compactTriangle q,?_,T.compactTriangle.symm_apply_apply q⟩,rfl⟩
      exact (T.interior q).mpr ⟨z,hz,rfl⟩
  rw [he] at himage
  exact ⟨T.nonempty,OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.mp himage⟩

/-- A reflection fixing the center becomes a conjugate-linear unit map in its disc coordinate. -/
private theorem triangle_reflection_coordinate (i : Fin 3) (p : UpperHalfPlane)
    (hp : T.reflection i p = p) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z : UpperHalfPlane,
      triangleCornerCoordinate p 1 (T.reflection i z) = v * conj (triangleCornerCoordinate p 1 z) := by
  obtain ⟨a,b,c,d,hdet,hr⟩ := T.antiMobius i
  have hden (z : UpperHalfPlane) : (c : ℂ) * conj (z : ℂ) + d ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_im,Complex.zero_im,zero_mul,add_zero] at him
    have hz : 0 < (z : ℂ).im := z.im_pos
    have hc : c = 0 := by nlinarith
    simp only [hc,Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_re,Complex.zero_re] at hre
    subst c
    subst d
    norm_num at hdet
  let A : ℂ := a - (p : ℂ) * c
  let B : ℂ := a - conj (p : ℂ) * c
  have hA : A ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [A,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,zero_sub,Complex.zero_im] at him
    have hpi : 0 < (p : ℂ).im := p.im_pos
    have hc : c = 0 := by nlinarith
    simp only [A,hc,Complex.ofReal_zero,mul_zero,sub_zero,Complex.ofReal_re,Complex.zero_re] at hre
    subst c
    subst a
    norm_num at hdet
  have hAB : conj A = B := by simp [A,B]
  have hB : B ≠ 0 := hAB ▸ (map_ne_zero (starRingEnd ℂ)).mpr hA
  have he : (a : ℂ) * conj (p : ℂ) + b = (p : ℂ) * ((c : ℂ) * conj (p : ℂ) + d) := by
    apply (div_eq_iff (hden p)).mp
    rw [← hr, hp]
  have he' : (a : ℂ) * (p : ℂ) + b = conj (p : ℂ) * ((c : ℂ) * (p : ℂ) + d) := by
    simpa using congrArg (starRingEnd ℂ) he
  refine ⟨A / B, ?_, fun z => ?_⟩
  · rw [norm_div, ← hAB, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hA)]
  · have hn : ((T.reflection i z : UpperHalfPlane) : ℂ) - p =
        A * (conj (z : ℂ) - conj (p : ℂ)) / ((c : ℂ) * conj (z : ℂ) + d) := by
      rw [hr]
      apply (eq_div_iff (hden z)).mpr
      dsimp [A]
      rw [sub_mul,div_mul_cancel₀ _ (hden z)]
      linear_combination he
    have hd : ((T.reflection i z : UpperHalfPlane) : ℂ) - conj (p : ℂ) =
        B * (conj (z : ℂ) - p) / ((c : ℂ) * conj (z : ℂ) + d) := by
      rw [hr]
      apply (eq_div_iff (hden z)).mpr
      dsimp [B]
      rw [sub_mul,div_mul_cancel₀ _ (hden z)]
      linear_combination he'
    have hz : conj (z : ℂ) - p ≠ 0 := by
      have h := (map_ne_zero (starRingEnd ℂ)).mpr (triangleCornerCoordinate_denominator_ne p z)
      simpa using h
    simp only [triangleCornerCoordinate,one_mul]
    rw [map_div₀,map_sub,map_sub,Complex.conj_conj,hn,hd]
    rw [div_div_div_cancel_right₀ (hden z)]
    field_simp [hB,hz]

/-- Rotating a centered coordinate multiplies its values by the rotation factor. -/
theorem triangleCornerCoordinate_factor (p z : UpperHalfPlane) (u : ℂ) :
    triangleCornerCoordinate p u z = u * triangleCornerCoordinate p 1 z := by
  simp only [triangleCornerCoordinate,one_mul,mul_div_assoc]

/-- A unit conjugate-linear reflection is conjugated to complex conjugation by a rotation. -/
private theorem triangle_reflection_real_coordinate (i : Fin 3) (p : UpperHalfPlane)
    (hp : T.reflection i p = p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : UpperHalfPlane,
      triangleCornerCoordinate p u (T.reflection i z) = conj (triangleCornerCoordinate p u z) := by
  obtain ⟨v,hv,hr⟩ := triangle_reflection_coordinate T i p hp
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (conj v) (by decide : 0 < 2)
  have hun : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow,Complex.norm_conj,hv] at h
    nlinarith [norm_nonneg u]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hun]; norm_num)
  have huv : u * v = conj u := by
    apply mul_left_cancel₀ hu0
    calc
      u * (u * v) = u^2 * v := by ring
      _ = conj v * v := by rw [hu]
      _ = 1 := by rw [mul_comm,Complex.mul_conj]; simp [← Complex.sq_norm,hv]
      _ = u * conj u := by rw [Complex.mul_conj]; simp [← Complex.sq_norm,hun]
  refine ⟨u,hun,fun z => ?_⟩
  rw [triangleCornerCoordinate_factor p (T.reflection i z) u,
    triangleCornerCoordinate_factor p z u,hr,map_mul,← huv]
  ring

/-- The fixed line of a normalized reflection is the real diameter. -/
theorem triangle_reflection_fixed_iff_real (i : Fin 3) (p : UpperHalfPlane)
    {u : ℂ} (hu : ‖u‖ = 1)
    (hr : ∀ z : UpperHalfPlane,
      triangleCornerCoordinate p u (T.reflection i z) = conj (triangleCornerCoordinate p u z))
    (z : UpperHalfPlane) :
    T.reflection i z = z ↔ (triangleCornerCoordinate p u z).im = 0 := by
  rw [← Complex.conj_eq_iff_im,← hr]
  exact (triangleCornerCoordinate_injective p (norm_ne_zero_iff.mp (by rw [hu]; norm_num))).eq_iff.symm

/-- A normalized incident reflection can be oriented with the connected chamber above its diameter. -/
theorem triangle_reflection_positive_coordinate (i : Fin 3) (p : UpperHalfPlane)
    (hp : T.reflection i p = p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      (∀ z : UpperHalfPlane,
        triangleCornerCoordinate p u (T.reflection i z) = conj (triangleCornerCoordinate p u z)) ∧
      ∀ z ∈ T.chamber, 0 < (triangleCornerCoordinate p u z).im := by
  obtain ⟨u,hu,hr⟩ := triangle_reflection_real_coordinate T i p hp
  have hf := Complex.continuous_im.comp (triangleCornerCoordinate_continuous p u)
  have hn (z : UpperHalfPlane) (hz : z ∈ T.chamber) : (triangleCornerCoordinate p u z).im ≠ 0 := by
    intro h
    exact triangle_chamber_avoids_reflections T z hz i
      ((triangle_reflection_fixed_iff_real T i p hu hr z).mpr h)
  rcases (triangle_chamber_connected T).isPreconnected.mapsTo_Ioi_or_Iio hf.continuousOn hn with h | h
  · exact ⟨u,hu,hr,h⟩
  · refine ⟨-u,by simpa using hu,?_,?_⟩
    · intro z
      simpa only [triangleCornerCoordinate,neg_mul,neg_div,map_neg] using congrArg Neg.neg (hr z)
    · intro z hz
      have hz' : (triangleCornerCoordinate p u z).im < 0 := h hz
      simpa only [triangleCornerCoordinate,neg_mul,neg_div,Complex.neg_im,neg_pos] using hz'

/-- A unit complex number times its conjugate is one. -/
theorem triangle_unit_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj]
  simp [← Complex.sq_norm,hu]

/-- A centered reflection remains conjugate-linear after rotating its coordinate. -/
theorem triangle_reflection_rotated_coordinate (i : Fin 3) (p : UpperHalfPlane)
    (hp : T.reflection i p = p) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z : UpperHalfPlane,
      triangleCornerCoordinate p u (T.reflection i z) = v * conj (triangleCornerCoordinate p u z) := by
  obtain ⟨v,hv,hr⟩ := triangle_reflection_coordinate T i p hp
  refine ⟨u^2*v,by simp [norm_mul,norm_pow,hu,hv],fun z => ?_⟩
  rw [triangleCornerCoordinate_factor p (T.reflection i z) u,
    triangleCornerCoordinate_factor p z u,hr,map_mul]
  linear_combination -(u*v*conj (triangleCornerCoordinate p 1 z)) * triangle_unit_mul_conj hu

/-- Powers of a centered rotation multiply its coordinate by the corresponding powers. -/
theorem triangle_rotation_powers (p : UpperHalfPlane) (u q : ℂ) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) (l : ℕ) (z : UpperHalfPlane) :
    triangleCornerCoordinate p u (g^l • z) = q^l * triangleCornerCoordinate p u z := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ',mul_smul,hg,ih,pow_succ']; ring

include T in
/-- A faithful action and its centered rotation have the same exact order. -/
theorem triangle_rotation_order (p : UpperHalfPlane) {u q : ℂ} (hu : ‖u‖ = 1) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) : orderOf q = orderOf g := by
  letI : FaithfulSMul G UpperHalfPlane := T.faithful
  have hi := triangleCornerCoordinate_injective p
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have hpow := triangle_rotation_powers p u q g hg
  rw [orderOf_eq_orderOf_iff]
  intro l
  constructor
  · intro hq
    apply eq_of_smul_eq_smul (α := UpperHalfPlane)
    intro z
    apply hi
    simpa only [hpow,hq,one_smul,one_mul]
  · intro hg'
    obtain ⟨z,hz⟩ := exists_ne p
    have hw : triangleCornerCoordinate p u z ≠ 0 := by
      intro hw
      apply hz
      apply hi
      simpa only [triangleCornerCoordinate_center] using hw
    have h := hpow l z
    rw [hg',one_smul] at h
    exact mul_right_cancel₀ hw (by simpa using h.symm : q^l * triangleCornerCoordinate p u z =
      1 * triangleCornerCoordinate p u z)

/-- The two finite vertices belong to the closure and are fixed by their incident reflections. -/
theorem triangle_vertex_properties :
    (T.p₁ ∈ closure (T.chamber : Set UpperHalfPlane) ∧
      T.reflection 0 T.p₁ = T.p₁ ∧ T.reflection 1 T.p₁ = T.p₁) ∧
    (T.p₂ ∈ closure (T.chamber : Set UpperHalfPlane) ∧
      T.reflection 1 T.p₂ = T.p₂ ∧ T.reflection 2 T.p₂ = T.p₂) := by
  constructor
  · have h : T.p₁ ∈ ({T.p₁} : Set UpperHalfPlane) := mem_singleton T.p₁
    rw [← T.first_vertex] at h
    exact h
  · have h : T.p₂ ∈ ({T.p₂} : Set UpperHalfPlane) := mem_singleton T.p₂
    rw [← T.second_vertex] at h
    exact h

/-- Each finite vertex misses its nonincident reflection locus. -/
private theorem triangle_vertex_nonincident :
    T.reflection 2 T.p₁ ≠ T.p₁ ∧ T.reflection 0 T.p₂ ≠ T.p₂ := by
  have hp := triangle_vertex_properties T
  exact ⟨fun h => T.no_third_finite_vertex ⟨T.p₁,hp.1.1,hp.1.2.1,h⟩,
    fun h => T.no_third_finite_vertex ⟨T.p₂,hp.2.1,h,hp.2.2.2⟩⟩

/-- A nonincident reflection locus misses a sufficiently small centered disc. -/
theorem triangle_reflection_avoiding_disc (i : Fin 3) (p : UpperHalfPlane)
    (hp : T.reflection i p ≠ p) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z : UpperHalfPlane,
      ‖triangleCornerCoordinate p u z‖ < ε → T.reflection i z ≠ z := by
  let e := triangleDiscHomeomorph p
  have hopen : IsOpen {z : UpperHalfPlane | T.reflection i z ≠ z} :=
    (isClosed_eq (T.reflection i).continuous continuous_id).isOpen_compl
  have hmem : {w | T.reflection i (e.symm w) ≠ e.symm w} ∈ 𝓝 (e p) := by
    have hmem' : {z : UpperHalfPlane | T.reflection i z ≠ z} ∈ 𝓝 (e.symm (e p)) := by
      simpa only [e.symm_apply_apply] using hopen.mem_nhds hp
    exact e.symm.continuous.continuousAt.preimage_mem_nhds hmem'
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min (r/2) (1/2),lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num),fun z hz => ?_⟩
  have hez : e z ∈ Metric.ball (e p) r := by
    change dist (triangleCornerCoordinate p 1 z) (triangleCornerCoordinate p 1 p) < r
    rw [triangleCornerCoordinate_center,dist_zero_right]
    rw [triangleCornerCoordinate_factor,norm_mul,hu,one_mul] at hz
    exact lt_trans hz (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simpa only [Set.mem_setOf_eq,e.symm_apply_apply] using hball hez

/-- A connected set meeting the chamber and missing all walls lies entirely in the chamber. -/
theorem triangle_chamber_contains_connected (S : Set UpperHalfPlane)
    (hS : IsPreconnected S) (hmeet : (S ∩ (T.chamber : Set UpperHalfPlane)).Nonempty)
    (hwall : ∀ z ∈ S, ∀ i : Fin 3, T.reflection i z ≠ z) :
    S ⊆ (T.chamber : Set UpperHalfPlane) := by
  apply hS.subset_of_closure_inter_subset T.chamber.isOpen hmeet
  rintro z ⟨hc,hz⟩
  by_contra h
  have hf : z ∈ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.chamber.isOpen.frontier_eq]
    exact ⟨hc,h⟩
  rw [T.edge_boundary] at hf
  obtain ⟨i,hi⟩ := hf.2
  exact hwall z hz i hi

/-- Successive rotations multiply the centered coordinate. -/
private theorem triangleCornerCoordinate_mul (p z : UpperHalfPlane) (u v : ℂ) :
    triangleCornerCoordinate p (v*u) z = v * triangleCornerCoordinate p u z := by
  unfold triangleCornerCoordinate
  ring

/-- Distinct unit conjugate-linear reflections determine a unit direction in the upper half-plane. -/
private theorem triangle_unit_reflection_direction {q : ℂ} (hq : ‖q‖ = 1) (hq1 : q ≠ 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ 0 < v.im ∧ v^2 = q := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
  have hvn : ‖v‖ = 1 := by
    have h := congrArg norm hv
    rw [norm_pow,hq] at h
    nlinarith [norm_nonneg v]
  have hvi : v.im ≠ 0 := by
    intro h
    apply hq1
    have he := triangle_unit_mul_conj hvn
    rw [Complex.conj_eq_iff_im.mpr h] at he
    exact hv.symm.trans (by simpa only [pow_two] using he)
  rcases lt_or_gt_of_ne hvi with h | h
  · exact ⟨-v,by simpa using hvn,by simpa using h,by simpa using hv⟩
  · exact ⟨v,hvn,h,hv⟩

/-- The second reflection becomes conjugation after rotating its unit fixed direction to the real axis. -/
private theorem triangle_reflection_direction_coordinate (i : Fin 3) (p : UpperHalfPlane)
    {u v : ℂ} (hv : ‖v‖ = 1)
    (hi : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection i z) =
      v^2 * conj (triangleCornerCoordinate p u z)) :
    ∀ z : UpperHalfPlane, triangleCornerCoordinate p (conj v * u) (T.reflection i z) =
      conj (triangleCornerCoordinate p (conj v * u) z) := by
  intro z
  rw [triangleCornerCoordinate_mul,triangleCornerCoordinate_mul,hi,map_mul,Complex.conj_conj]
  linear_combination (v * conj (triangleCornerCoordinate p u z)) * triangle_unit_mul_conj hv

/-- The two incident reflection directions have nonzero angle, and the chamber chooses one side. -/
private theorem triangle_incident_directions (i j : Fin 3) (p : UpperHalfPlane)
    (hi : T.reflection i p = p) (hj : T.reflection j p = p)
    (g : G) (hg : ∀ z : UpperHalfPlane, g • z = T.reflection i (T.reflection j z))
    (horder : 2 ≤ orderOf g) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < v.im ∧
      (∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection j z) =
        conj (triangleCornerCoordinate p u z)) ∧
      (∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection i z) =
        v^2 * conj (triangleCornerCoordinate p u z)) ∧
      (∀ z ∈ T.chamber, 0 < (triangleCornerCoordinate p u z).im) ∧
      ((∀ z ∈ T.chamber, (conj v * triangleCornerCoordinate p u z).im < 0) ∨
       (∀ z ∈ T.chamber, 0 < (conj v * triangleCornerCoordinate p u z).im)) := by
  obtain ⟨u,hu,hrj,hC⟩ := triangle_reflection_positive_coordinate T j p hj
  obtain ⟨q,hq,hri⟩ := triangle_reflection_rotated_coordinate T i p hi hu
  have hgq (z : UpperHalfPlane) : triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z := by rw [hg,hri,hrj,Complex.conj_conj]
  have hqo := triangle_rotation_order T p hu g hgq
  have hq1 : q ≠ 1 := by
    intro h
    rw [h,orderOf_one] at hqo
    omega
  obtain ⟨v,hv,hvi,hvq⟩ := triangle_unit_reflection_direction hq hq1
  have hri' : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection i z) =
      v^2 * conj (triangleCornerCoordinate p u z) := by simpa only [hvq] using hri
  refine ⟨u,v,hu,hv,hvi,hrj,hri',hC,?_⟩
  have hrv := triangle_reflection_direction_coordinate T i p hv hri'
  have hvu : ‖conj v * u‖ = 1 := by simp [norm_mul,Complex.norm_conj,hv,hu]
  have hn (z : UpperHalfPlane) (hz : z ∈ T.chamber) :
      (conj v * triangleCornerCoordinate p u z).im ≠ 0 := by
    intro h
    apply triangle_chamber_avoids_reflections T z hz i
    apply (triangle_reflection_fixed_iff_real T i p hvu hrv z).mpr
    simpa only [triangleCornerCoordinate_mul] using h
  have hcontinuous : Continuous (fun z => (conj v * triangleCornerCoordinate p u z).im) :=
    Complex.continuous_im.comp (continuous_const.mul (triangleCornerCoordinate_continuous p u))
  exact ((triangle_chamber_connected T).isPreconnected.mapsTo_Ioi_or_Iio
    hcontinuous.continuousOn hn).symm

/-- The incident directions may be ordered so that the chamber lies in their positive wedge. -/
private theorem triangle_incident_wedge (i j : Fin 3) (p : UpperHalfPlane)
    (hi : T.reflection i p = p) (hj : T.reflection j p = p)
    (g : G) (hg : ∀ z : UpperHalfPlane, g • z = T.reflection i (T.reflection j z))
    (horder : 2 ≤ orderOf g) :
    ∃ u v : ℂ, ∃ a b : Fin 3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < v.im ∧
      ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧
      (∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection a z) =
        conj (triangleCornerCoordinate p u z)) ∧
      (∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection b z) =
        v^2 * conj (triangleCornerCoordinate p u z)) ∧
      ∀ z ∈ T.chamber, 0 < (triangleCornerCoordinate p u z).im ∧
        (conj v * triangleCornerCoordinate p u z).im < 0 := by
  obtain ⟨u,v,hu,hv,hvi,hrj,hri,hC,hside⟩ := triangle_incident_directions T i j p hi hj g hg horder
  rcases hside with hside | hside
  · exact ⟨u,v,j,i,hu,hv,hvi,Or.inr ⟨rfl,rfl⟩,hrj,hri,fun z hz => ⟨hC z hz,hside z hz⟩⟩
  · refine ⟨conj v * u,-conj v,i,j,by simp [norm_mul,hv,hu],by simp [hv],by simpa using hvi,
      Or.inl ⟨rfl,rfl⟩,triangle_reflection_direction_coordinate T i p hv hri,?_,?_⟩
    · intro z
      rw [triangleCornerCoordinate_mul,triangleCornerCoordinate_mul,hrj,map_mul,Complex.conj_conj]
      have hc := triangle_unit_mul_conj (by simpa using hv : ‖conj v‖ = 1)
      simp only [Complex.conj_conj] at hc
      linear_combination -(conj v * conj (triangleCornerCoordinate p u z)) * hc
    · intro z hz
      rw [triangleCornerCoordinate_mul]
      refine ⟨hside z hz,?_⟩
      have he : conj (-conj v) * (conj v * triangleCornerCoordinate p u z) =
          -triangleCornerCoordinate p u z := by
        rw [map_neg,Complex.conj_conj,neg_mul,← mul_assoc,triangle_unit_mul_conj hv,one_mul]
      rw [he,Complex.neg_im]
      exact neg_neg_of_pos (hC z hz)

/-- Rotation by a unit complex number is a homeomorphism of the open unit disc. -/
private def triangleDiscRotation (u : ℂ) (hu : ‖u‖ = 1) :
    {w : ℂ // ‖w‖ < 1} ≃ₜ {w : ℂ // ‖w‖ < 1} where
  toFun w := ⟨u*w.val,by simpa only [norm_mul,hu,one_mul] using w.property⟩
  invFun w := ⟨conj u*w.val,by simpa only [norm_mul,Complex.norm_conj,hu,one_mul] using w.property⟩
  left_inv w := by
    apply Subtype.ext
    change conj u * (u*w.val) = w.val
    rw [← mul_assoc,mul_comm (conj u) u,triangle_unit_mul_conj hu,one_mul]
  right_inv w := by
    apply Subtype.ext
    change u * (conj u*w.val) = w.val
    rw [← mul_assoc,triangle_unit_mul_conj hu,one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- A centered coordinate with unit rotation is a homeomorphism onto the open unit disc. -/
private def triangleRotatedDiscHomeomorph (p : UpperHalfPlane) (u : ℂ) (hu : ‖u‖ = 1) :
    UpperHalfPlane ≃ₜ {w : ℂ // ‖w‖ < 1} :=
  (triangleDiscHomeomorph p).trans (triangleDiscRotation u hu)

/-- The rotated disc homeomorphism has the displayed fractional-linear coordinate. -/
private theorem triangleRotatedDiscHomeomorph_apply (p z : UpperHalfPlane) (u : ℂ) (hu : ‖u‖ = 1) :
    ((triangleRotatedDiscHomeomorph p u hu z).val : ℂ) = triangleCornerCoordinate p u z := by
  exact (triangleCornerCoordinate_factor p z u).symm

/-- The intersection of a disc with two open linear half-planes is convex. -/
private theorem triangle_wedge_convex (v : ℂ) (ε : ℝ) :
    Convex ℝ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im ∧ (conj v * w).im < 0} := by
  have h₁ : IsLinearMap ℝ (fun w : ℂ => w.im) := Complex.imLm.isLinear
  have h₂ : IsLinearMap ℝ (fun w : ℂ => (conj v * w).im) := by
    constructor
    · intro x y
      simp [mul_add]
    · intro t x
      simp [Complex.real_smul,← mul_assoc,mul_comm (conj v) (t : ℂ)]
      <;> ring
  convert (convex_ball (0 : ℂ) ε).inter
    ((convex_halfSpace_gt h₁ 0).inter (convex_halfSpace_lt h₂ 0)) using 1
  all_goals first | rfl | ext w; simp only [Metric.mem_ball,dist_zero_right,Set.mem_setOf_eq,Set.mem_inter_iff]

/-- The centered coordinate is an open map into ℂ. -/
theorem triangleCornerCoordinate_isOpenMap (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1) :
    IsOpenMap (triangleCornerCoordinate p u) := by
  let e := triangleRotatedDiscHomeomorph p u hu
  have he : (fun z : UpperHalfPlane => (e z).val) = triangleCornerCoordinate p u :=
    funext fun z => triangleRotatedDiscHomeomorph_apply p z u hu
  rw [← he]
  exact (isOpen_lt continuous_norm continuous_const).isOpenMap_subtype_val.comp e.isOpenMap

/-- Every point of the open unit disc is a centered coordinate value. -/
theorem triangleCornerCoordinate_range (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1) :
    Set.range (triangleCornerCoordinate p u) = {w : ℂ | ‖w‖ < 1} := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact triangleCornerCoordinate_norm_lt p z hu
  · intro hw
    let e := triangleRotatedDiscHomeomorph p u hu
    refine ⟨e.symm ⟨w,hw⟩,?_⟩
    rw [← triangleRotatedDiscHomeomorph_apply p _ u hu]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w,hw⟩)

/-- An open wedge in a sufficiently small centered disc is connected. -/
theorem triangle_wedge_preconnected (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (v : ℂ) {ε : ℝ} (hε : ε < 1) :
    IsPreconnected {z : UpperHalfPlane | ‖triangleCornerCoordinate p u z‖ < ε ∧
      0 < (triangleCornerCoordinate p u z).im ∧
      (conj v * triangleCornerCoordinate p u z).im < 0} := by
  apply (triangle_wedge_convex v ε).isPreconnected.preimage_of_isOpenMap
    (triangleCornerCoordinate_injective p (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))
    (triangleCornerCoordinate_isOpenMap p hu)
  rw [triangleCornerCoordinate_range p hu]
  exact fun w hw => lt_trans hw.1 hε

/-- A chamber occupies the whole local wedge cut by its two incident reflections. -/
private theorem triangle_chamber_local_wedge (p : UpperHalfPlane) (a b o : Fin 3)
    (hall : ∀ i : Fin 3, i = a ∨ i = b ∨ i = o)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane))
    (ho : T.reflection o p ≠ p) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection a z) =
      conj (triangleCornerCoordinate p u z))
    (hb : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection b z) =
      v^2 * conj (triangleCornerCoordinate p u z))
    (hC : ∀ z ∈ T.chamber, 0 < (triangleCornerCoordinate p u z).im ∧
      (conj v * triangleCornerCoordinate p u z).im < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z : UpperHalfPlane,
      ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ 0 < (triangleCornerCoordinate p u z).im ∧
        (conj v * triangleCornerCoordinate p u z).im < 0) := by
  obtain ⟨ε,hε,hε1,havoid⟩ := triangle_reflection_avoiding_disc T o p ho hu
  refine ⟨ε,hε,hε1,?_⟩
  let S : Set UpperHalfPlane := {z | ‖triangleCornerCoordinate p u z‖ < ε ∧
    0 < (triangleCornerCoordinate p u z).im ∧ (conj v * triangleCornerCoordinate p u z).im < 0}
  have hmeet : (S ∩ (T.chamber : Set UpperHalfPlane)).Nonempty := by
    have hopen : IsOpen {z : UpperHalfPlane | ‖triangleCornerCoordinate p u z‖ < ε} :=
      isOpen_lt (triangleCornerCoordinate_continuous p u).norm continuous_const
    have hpc : p ∈ {z : UpperHalfPlane | ‖triangleCornerCoordinate p u z‖ < ε} := by
      simpa only [Set.mem_setOf_eq,triangleCornerCoordinate_center,norm_zero] using hε
    obtain ⟨z,hz,hzc⟩ := mem_closure_iff.mp hp _ hopen hpc
    exact ⟨z,⟨hz,hC z hzc⟩,hzc⟩
  have hsubset : S ⊆ (T.chamber : Set UpperHalfPlane) := by
    apply triangle_chamber_contains_connected T S (triangle_wedge_preconnected p hu v hε1) hmeet
    intro z hz i
    rcases hall i with hia | hib | hio
    · subst i
      intro h
      exact hz.2.1.ne' ((triangle_reflection_fixed_iff_real T a p hu ha z).mp h)
    · subst i
      intro h
      have hvu : ‖conj v * u‖ = 1 := by simp [norm_mul,hv,hu]
      have he := (triangle_reflection_fixed_iff_real T b p hvu
        (triangle_reflection_direction_coordinate T b p hv hb) z).mp h
      rw [triangleCornerCoordinate_mul] at he
      exact hz.2.2.ne he
    · subst i
      exact havoid z hz.1
  intro z hz
  exact ⟨fun hc => hC z hc,fun hw => hsubset ⟨hz,hw⟩⟩

/-- The closed wedge inside an open disc is approached by points of its open wedge. -/
private theorem triangle_closed_wedge_mem_closure {v w : ℂ} {ε : ℝ} (hvi : 0 < v.im)
    (hw : ‖w‖ < ε) (hw₁ : 0 ≤ w.im) (hw₂ : (conj v * w).im ≤ 0) :
    w ∈ closure {q : ℂ | ‖q‖ < ε ∧ 0 < q.im ∧ (conj v * q).im < 0} := by
  let f : ℝ → ℂ := fun t => w + (t : ℂ) * (1+v)
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = w := by simp [f]
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    rw [← hf0]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have hnorm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f t‖ < ε :=
    ht.norm.eventually (gt_mem_nhds hw)
  filter_upwards [self_mem_nhdsWithin,hnorm] with t ht hnorm
  refine ⟨hnorm,?_,?_⟩
  · change 0 < (w + (t : ℂ)*(1+v)).im
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_im,zero_add,zero_mul,add_zero]
    exact add_pos_of_nonneg_of_pos hw₁ (mul_pos ht hvi)
  · have he : (conj v * f t).im = (conj v * w).im - t*v.im := by
      simp [f,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im]
      <;> ring
    rw [he]
    nlinarith [mul_pos ht hvi]

/-- The chamber closure occupies the corresponding closed wedge inside the same small disc. -/
private theorem triangle_chamber_local_wedge_closure (p : UpperHalfPlane) {u v : ℂ}
    (hu : ‖u‖ = 1) (hvi : 0 < v.im) {ε : ℝ}
    (hC : ∀ z ∈ T.chamber, 0 < (triangleCornerCoordinate p u z).im ∧
      (conj v * triangleCornerCoordinate p u z).im < 0)
    (hlocal : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ 0 < (triangleCornerCoordinate p u z).im ∧
        (conj v * triangleCornerCoordinate p u z).im < 0)) :
    ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ closure (T.chamber : Set UpperHalfPlane) ↔
        0 ≤ (triangleCornerCoordinate p u z).im ∧
        (conj v * triangleCornerCoordinate p u z).im ≤ 0) := by
  let W : Set ℂ := {w | ‖w‖ < ε ∧ 0 < w.im ∧ (conj v * w).im < 0}
  have hf := triangleCornerCoordinate_continuous p u
  have hclosed : IsClosed {z : UpperHalfPlane | 0 ≤ (triangleCornerCoordinate p u z).im ∧
      (conj v * triangleCornerCoordinate p u z).im ≤ 0} :=
    (isClosed_le continuous_const (Complex.continuous_im.comp hf)).inter
      (isClosed_le (Complex.continuous_im.comp (continuous_const.mul hf)) continuous_const)
  intro z hz
  constructor
  · intro hc
    have hs : (T.chamber : Set UpperHalfPlane) ⊆
        {x | 0 ≤ (triangleCornerCoordinate p u x).im ∧
          (conj v * triangleCornerCoordinate p u x).im ≤ 0} :=
      fun x hx => ⟨(hC x hx).1.le,(hC x hx).2.le⟩
    exact closure_minimal hs hclosed hc
  · intro hw
    have hwc : triangleCornerCoordinate p u z ∈ closure W :=
      triangle_closed_wedge_mem_closure hvi hz hw.1 hw.2
    have hpre : z ∈ closure (triangleCornerCoordinate p u ⁻¹' W) := by
      rw [← (triangleCornerCoordinate_isOpenMap p hu).preimage_closure_eq_closure_preimage hf]
      exact hwc
    apply closure_mono (s := triangleCornerCoordinate p u ⁻¹' W) _ hpre
    exact fun x hx => (hlocal x hx.1).mpr hx.2

/-- The imaginary part of a polar coordinate is its radius times the sine of its angle. -/
theorem triangle_polar_im (t θ : ℝ) :
    ((t : ℂ) * Complex.exp (Complex.I * θ)).im = t * Real.sin θ := by
  simp [Complex.mul_im,Complex.exp_im]

/-- Rotating a polar coordinate subtracts the angle of the rotation from its argument. -/
private theorem triangle_polar_rotated_im (t θ α : ℝ) :
    (Complex.exp (-Complex.I * α) * ((t : ℂ) * Complex.exp (Complex.I * θ))).im =
      t * Real.sin (θ-α) := by
  have he : Complex.exp (-Complex.I * α) * ((t : ℂ) * Complex.exp (Complex.I * θ)) =
      (t : ℂ) * Complex.exp (Complex.I * (θ-α : ℝ)) := by
    rw [mul_left_comm,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,triangle_polar_im]

/-- A strict wedge of angle between zero and pi has the usual polar description. -/
private theorem triangle_wedge_polar {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi) (w : ℂ) :
    (0 < w.im ∧ (Complex.exp (-Complex.I * α) * w).im < 0) ↔
      ∃ t θ : ℝ, 0 < t ∧ 0 < θ ∧ θ < α ∧
        w = (t : ℂ) * Complex.exp (Complex.I * θ) := by
  constructor
  · rintro ⟨hw,hr⟩
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    have ht : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hθ : 0 < w.arg := by
      have hle := Complex.arg_nonneg_iff.mpr hw.le
      have hne : w.arg ≠ 0 := fun h => hw.ne' (Complex.arg_eq_zero_iff.mp h).2
      exact lt_of_le_of_ne hle hne.symm
    have hθπ : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
    have he : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * w.arg) := by
      simpa only [mul_comm Complex.I] using (Complex.norm_mul_exp_arg_mul_I w).symm
    have hrs : Real.sin (w.arg-α) < 0 := by
      rw [he,triangle_polar_rotated_im] at hr
      nlinarith
    have hθα : w.arg < α := by
      by_contra h
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (le_of_not_gt h))
        (by linarith : w.arg-α ≤ Real.pi)
      linarith
    exact ⟨‖w‖,w.arg,ht,hθ,hθα,he⟩
  · rintro ⟨t,θ,ht,hθ,hθα,rfl⟩
    rw [triangle_polar_im,triangle_polar_rotated_im]
    exact ⟨mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ (lt_trans hθα hαπ)),
      mul_neg_of_pos_of_neg ht (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))⟩

/-- A closed wedge of angle between zero and pi has the corresponding nonnegative polar description. -/
private theorem triangle_closed_wedge_polar {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi) (w : ℂ) :
    (0 ≤ w.im ∧ (Complex.exp (-Complex.I * α) * w).im ≤ 0) ↔
      ∃ t θ : ℝ, 0 ≤ t ∧ 0 ≤ θ ∧ θ ≤ α ∧
        w = (t : ℂ) * Complex.exp (Complex.I * θ) := by
  constructor
  · rintro ⟨hw,hr⟩
    by_cases hw0 : w = 0
    · exact ⟨0,0,le_rfl,le_rfl,hα.le,by simp [hw0]⟩
    have ht : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hθ : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw
    have hθπ := Complex.arg_le_pi w
    have he : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * w.arg) := by
      simpa only [mul_comm Complex.I] using (Complex.norm_mul_exp_arg_mul_I w).symm
    have hrs : Real.sin (w.arg-α) ≤ 0 := by
      rw [he,triangle_polar_rotated_im] at hr
      nlinarith
    have hθα : w.arg ≤ α := by
      by_contra h
      have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_of_not_ge h))
        (by linarith : w.arg-α < Real.pi)
      linarith
    exact ⟨‖w‖,w.arg,ht.le,hθ,hθα,he⟩
  · rintro ⟨t,θ,ht,hθ,hθα,rfl⟩
    rw [triangle_polar_im,triangle_polar_rotated_im]
    exact ⟨mul_nonneg ht (Real.sin_nonneg_of_nonneg_of_le_pi hθ (le_trans hθα hαπ.le)),
      mul_nonpos_of_nonneg_of_nonpos ht
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))⟩

/-- The principal argument of an upper unit direction lies strictly between zero and pi. -/
private theorem triangle_direction_argument {v : ℂ} (hv : ‖v‖ = 1) (hvi : 0 < v.im) :
    0 < v.arg ∧ v.arg < Real.pi ∧ v = Complex.exp (Complex.I * v.arg) := by
  have harg : 0 < v.arg := by
    have hle := Complex.arg_nonneg_iff.mpr hvi.le
    have hne : v.arg ≠ 0 := fun h => hvi.ne' (Complex.arg_eq_zero_iff.mp h).2
    exact lt_of_le_of_ne hle hne.symm
  refine ⟨harg,Complex.arg_lt_pi_iff.mpr (Or.inr hvi.ne'),?_⟩
  simpa only [hv,Complex.ofReal_one,one_mul,mul_comm Complex.I] using
    (Complex.norm_mul_exp_arg_mul_I v).symm

/-- The norm of a nonnegative-radius polar coordinate is its radius. -/
theorem triangle_polar_norm {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖(t : ℂ) * Complex.exp (Complex.I * θ)‖ = t := by
  simp [norm_mul,Complex.norm_exp,ht]

/-- Complex conjugation reverses the argument of a polar unit. -/
private theorem triangle_exp_conj (α : ℝ) :
    conj (Complex.exp (Complex.I * α)) = Complex.exp (-Complex.I * α) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- An angular displacement is represented by its principal real value without changing its norm. -/
private theorem triangle_angle_norm (θ : Real.Angle) : ‖θ‖ = |θ.toReal| := by
  have h := (AddCircle.norm_coe_eq_abs_iff (p := 2*Real.pi) Real.two_pi_pos.ne').mpr
    (by simpa only [abs_of_pos Real.two_pi_pos,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      using Real.Angle.abs_toReal_le_pi θ)
  change ‖(θ.toReal : Real.Angle)‖ = |θ.toReal| at h
  rw [Real.Angle.coe_toReal] at h
  exact h

/-- Points of a small angular ball have real displacements within its radius. -/
private theorem triangle_angle_ball {θ c : Real.Angle} {r : ℝ} (h : θ ∈ Metric.ball c r) :
    ∃ t : ℝ, |t| < r ∧ θ = c + (t : Real.Angle) := by
  refine ⟨(θ-c).toReal,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_eq_norm,triangle_angle_norm] using h
  · rw [Real.Angle.coe_toReal]
    abel

/-- Pairwise disjoint open arcs have total length at most the circumference. -/
private theorem triangle_disjoint_arcs_length {ι : Type*} [Fintype ι] (c : ι → AddCircle (2*Real.pi))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi)
    (hd : Pairwise fun i j => Disjoint (Metric.ball (c i) (α/2)) (Metric.ball (c j) (α/2))) :
    (Fintype.card ι : ℝ) * α ≤ 2 * Real.pi := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  have hm (x : AddCircle (2*Real.pi)) : MeasureTheory.volume (Metric.ball x (α/2)) = ENNReal.ofReal α := by
    rw [← MeasureTheory.measure_congr (AddCircle.closedBall_ae_eq_ball (x := x) (ε := α/2)),
      AddCircle.volume_closedBall]
    congr 1
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),min_eq_right (by linarith)]
  have hi : MeasureTheory.volume (⋃ i, Metric.ball (c i) (α/2)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)*α) := by
    rw [MeasureTheory.measure_iUnion hd (fun _ => measurableSet_ball),tsum_fintype]
    simp only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hle : MeasureTheory.volume (⋃ i, Metric.ball (c i) (α/2)) ≤
      MeasureTheory.volume (Set.univ : Set (AddCircle (2*Real.pi))) :=
    MeasureTheory.measure_mono (Set.subset_univ _)
  rw [hi,AddCircle.measure_univ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff Real.two_pi_pos.le).mp hle

/-- Taking a group translate preserves its orbit class. -/
theorem triangleOrbit_smul (g : G) (z : UpperHalfPlane) :
    triangleOrbit G (g • z) = triangleOrbit G z := by
  apply Quotient.sound
  exact ⟨g,rfl⟩

/-- Inverting a centered rotation inverts its complex coefficient. -/
private theorem triangle_rotation_inverse (p : UpperHalfPlane) (u : ℂ) {q : ℂ} (hq : q ≠ 0) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) (z : UpperHalfPlane) :
    triangleCornerCoordinate p u (g⁻¹ • z) = q⁻¹ * triangleCornerCoordinate p u z := by
  have h := hg (g⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [h,← mul_assoc,inv_mul_cancel₀ hq,one_mul]

/-- Two distinct rotational images of the open chamber are disjoint. -/
private theorem triangle_rotation_nonoverlap (p : UpperHalfPlane) {u q : ℂ} (hu : ‖u‖ = 1)
    (g : G) (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) (hp : p ∉ T.chamber)
    {a b : ℕ} (ha : a < orderOf q) (hb : b < orderOf q)
    {z w : UpperHalfPlane} (hz : z ∈ T.chamber) (hw : w ∈ T.chamber)
    (he : q^a * triangleCornerCoordinate p u z = q^b * triangleCornerCoordinate p u w) :
    a = b ∧ z = w := by
  have hcoord := triangleCornerCoordinate_injective p
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have heq : g^a • z = g^b • w := by
    apply hcoord
    simpa only [triangle_rotation_powers p u q g hg] using he
  have horbit : triangleOrbit G z = triangleOrbit G w := by
    rw [← triangleOrbit_smul (g^a) z,heq,triangleOrbit_smul]
  have hzw := T.same_triangle z w (subset_closure hz) (subset_closure hw) horbit
  subst w
  have hz0 : triangleCornerCoordinate p u z ≠ 0 := by
    intro hz0
    have hzp : z = p := hcoord (by simpa only [triangleCornerCoordinate_center] using hz0)
    exact hp (hzp ▸ hz)
  exact ⟨pow_injOn_Iio_orderOf ha hb (mul_right_cancel₀ hz0 he),rfl⟩

/-- A rotational chamber image cannot meet an image of its reflected chamber. -/
private theorem triangle_rotation_reflection_nonoverlap (p : UpperHalfPlane) {u q s : ℂ}
    (hu : ‖u‖ = 1) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z)
    (hr : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection 1 z) =
      s * conj (triangleCornerCoordinate p u z))
    (a b : ℕ) {z w : UpperHalfPlane} (hz : z ∈ T.chamber) (hw : w ∈ T.chamber) :
    q^a * triangleCornerCoordinate p u z ≠ q^b * (s * conj (triangleCornerCoordinate p u w)) := by
  intro he
  have hcoord := triangleCornerCoordinate_injective p
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have heq : g^a • z = g^b • T.reflection 1 w := by
    apply hcoord
    simpa only [triangle_rotation_powers p u q g hg,hr] using he
  have horbit : triangleOrbit G z = triangleOrbit G (T.reflection 1 w) := by
    rw [← triangleOrbit_smul (g^a) z,heq,triangleOrbit_smul]
  have hf := ((T.across_triangles z w (subset_closure hz) (subset_closure hw)).mp horbit).2
  rw [T.chamber.isOpen.frontier_eq] at hf
  exact hf.2 hz

/-- Two distinct reflected rotational images of the open chamber are disjoint. -/
private theorem triangle_reflected_rotation_nonoverlap (p : UpperHalfPlane) {u q s : ℂ}
    (hu : ‖u‖ = 1) (hq : ‖q‖ = 1) (hs : ‖s‖ = 1) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) (hp : p ∉ T.chamber)
    {a b : ℕ} (ha : a < orderOf q) (hb : b < orderOf q)
    {z w : UpperHalfPlane} (hz : z ∈ T.chamber) (hw : w ∈ T.chamber)
    (he : q^a * (s * conj (triangleCornerCoordinate p u z)) =
      q^b * (s * conj (triangleCornerCoordinate p u w))) : a = b ∧ z = w := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; norm_num)
  have hqconj : conj q = q⁻¹ := by
    apply mul_left_cancel₀ hq0
    rw [mul_inv_cancel₀ hq0,triangle_unit_mul_conj hq]
  have he' : q^a * conj (triangleCornerCoordinate p u z) =
      q^b * conj (triangleCornerCoordinate p u w) := by
    apply mul_left_cancel₀ hs0
    simpa only [mul_left_comm] using he
  have he'' := congrArg (starRingEnd ℂ) he'
  simp only [map_mul,map_pow,hqconj,Complex.conj_conj] at he''
  have hqorder : orderOf q⁻¹ = orderOf q := by
    rw [triangle_rotation_order T p hu g⁻¹ (triangle_rotation_inverse p u hq0 g hg),
      orderOf_inv,triangle_rotation_order T p hu g hg]
  exact triangle_rotation_nonoverlap T p hu g⁻¹
    (triangle_rotation_inverse p u hq0 g hg) hp
    (by simpa only [hqorder] using ha) (by simpa only [hqorder] using hb) hz hw he''

/-- Multiplying an angle by a natural number raises its unit complex value to that power. -/
private theorem angle_toCircle_nsmul (n : ℕ) (θ : Real.Angle) :
    ((n • θ).toCircle : ℂ) = (θ.toCircle : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,Real.Angle.toCircle_add,Circle.coe_mul,ih,pow_succ]

/-- The principal argument recovers a unit complex number. -/
private theorem angle_toCircle_arg {q : ℂ} (hq : ‖q‖ = 1) :
    ((q.arg : Real.Angle).toCircle : ℂ) = q := by
  rw [Real.Angle.toCircle_coe,Circle.coe_exp]
  simpa only [hq,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I q

/-- An open arc centered halfway through an angular interval has that interval as real parameters. -/
private theorem triangle_arc_polar {α : ℝ} {θ c : Real.Angle}
    (h : θ ∈ Metric.ball (c + (α/2 : ℝ)) (α/2)) :
    ∃ φ : ℝ, 0 < φ ∧ φ < α ∧
      (θ.toCircle : ℂ) = (c.toCircle : ℂ) * Complex.exp (Complex.I * φ) := by
  obtain ⟨t,ht,he⟩ := triangle_angle_ball h
  refine ⟨α/2+t,by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2],?_⟩
  rw [he,Real.Angle.toCircle_add,Circle.coe_mul,Real.Angle.toCircle_add,Circle.coe_mul,
    Real.Angle.toCircle_coe,Circle.coe_exp,Real.Angle.toCircle_coe,Circle.coe_exp,mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A reflected open arc has decreasing real angular parameters. -/
private theorem triangle_reflected_arc_polar {α : ℝ} {θ c : Real.Angle}
    (h : θ ∈ Metric.ball (c - (α/2 : ℝ)) (α/2)) :
    ∃ φ : ℝ, 0 < φ ∧ φ < α ∧
      (θ.toCircle : ℂ) = (c.toCircle : ℂ) * conj (Complex.exp (Complex.I * φ)) := by
  obtain ⟨t,ht,he⟩ := triangle_angle_ball h
  refine ⟨α/2-t,by linarith [(abs_lt.mp ht).2],by linarith [(abs_lt.mp ht).1],?_⟩
  have he' : θ = c + ((t-α/2 : ℝ) : Real.Angle) := by
    rw [he,Real.Angle.coe_sub]
    abel
  rw [he',Real.Angle.toCircle_add,Circle.coe_mul,Real.Angle.toCircle_coe,Circle.coe_exp,triangle_exp_conj]
  congr 2
  push_cast
  ring

/-- Every sufficiently small polar point in a chamber's local sector is represented by a chamber point. -/
private theorem triangle_sector_radial_point (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    {α ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < α ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    {φ : ℝ} (hφ : 0 < φ) (hφα : φ < α) :
    ∃ z : UpperHalfPlane, z ∈ T.chamber ∧
      triangleCornerCoordinate p u z = (ε/2 : ℝ) * Complex.exp (Complex.I * φ) := by
  have ht : 0 < ε/2 := by linarith
  have hnorm : ‖((ε/2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ)‖ = ε/2 :=
    triangle_polar_norm ht.le φ
  have hrange : ((ε/2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ) ∈
      Set.range (triangleCornerCoordinate p u) := by
    rw [triangleCornerCoordinate_range p hu]
    change ‖((ε/2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ)‖ < 1
    rw [hnorm]
    linarith
  obtain ⟨z,hz⟩ := hrange
  refine ⟨z,?_,hz⟩
  apply (hsector z (by rw [hz,hnorm]; linarith)).mpr
  exact ⟨ε/2,φ,ht,by linarith,hφ,hφα,hz⟩

/-- The centers of the rotational and reflected angular images of a sector. -/
private def triangleDihedralArcCenter (q s : ℂ) (α : ℝ) (j : ℕ) (b : Bool) : Real.Angle :=
  j • (q.arg : Real.Angle) + if b then (s.arg : Real.Angle) - (α/2 : ℝ) else (α/2 : ℝ)

/-- A point of a dihedral arc is the coordinate of the corresponding chamber image at a fixed radius. -/
private theorem triangle_arc_chamber_lift (p : UpperHalfPlane) {u q s : ℂ}
    (hu : ‖u‖ = 1) (hq : ‖q‖ = 1) (hs : ‖s‖ = 1)
    {α ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < α ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    (j : ℕ) (b : Bool) {θ : Real.Angle}
    (hθ : θ ∈ Metric.ball (triangleDihedralArcCenter q s α j b) (α/2)) :
    ∃ z : UpperHalfPlane, z ∈ T.chamber ∧
      (ε/2 : ℝ) * (θ.toCircle : ℂ) =
        q^j * (if b then s * conj (triangleCornerCoordinate p u z) else triangleCornerCoordinate p u z) := by
  cases b
  · obtain ⟨φ,hφ,hφα,hθφ⟩ := triangle_arc_polar (by simpa only [triangleDihedralArcCenter,Bool.false_eq_true,ite_false] using hθ)
    obtain ⟨z,hz,hcoord⟩ := triangle_sector_radial_point T p hu hε hε1 hsector hφ hφα
    refine ⟨z,hz,?_⟩
    simp only [Bool.false_eq_true,ite_false]
    rw [hθφ,angle_toCircle_nsmul,angle_toCircle_arg hq,hcoord]
    ring
  · have hθ' : θ ∈ Metric.ball
        ((j • (q.arg : Real.Angle) + (s.arg : Real.Angle)) - (α/2 : ℝ)) (α/2) := by
      simpa only [triangleDihedralArcCenter,ite_true,add_sub_assoc] using hθ
    obtain ⟨φ,hφ,hφα,hθφ⟩ := triangle_reflected_arc_polar hθ'
    obtain ⟨z,hz,hcoord⟩ := triangle_sector_radial_point T p hu hε hε1 hsector hφ hφα
    refine ⟨z,hz,?_⟩
    simp only [ite_true]
    rw [hθφ,Real.Angle.toCircle_add,Circle.coe_mul,angle_toCircle_nsmul,angle_toCircle_arg hq,
      angle_toCircle_arg hs,hcoord,map_mul]
    simp only [Complex.conj_ofReal]
    ring

/-- Dihedral non-overlap bounds a local chamber angle by half the angular period divided by the order. -/
private theorem triangle_sector_angle_upper_bound (p : UpperHalfPlane) {u q s : ℂ}
    (hu : ‖u‖ = 1) (hq : ‖q‖ = 1) (hs : ‖s‖ = 1) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z)
    (hr : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection 1 z) =
      s * conj (triangleCornerCoordinate p u z))
    {α ε : ℝ} (hα : 0 < α) (hαπ : α < Real.pi) (hε : 0 < ε) (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < α ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ))) :
    2 * (orderOf q : ℝ) * α ≤ 2 * Real.pi := by
  have hp : p ∉ T.chamber := by
    intro hpc
    obtain ⟨t,θ,ht,_,_,_,he⟩ := (hsector p (by
      simpa only [triangleCornerCoordinate_center,norm_zero] using hε)).mp hpc
    have hn := congrArg norm he
    rw [triangleCornerCoordinate_center,norm_zero,triangle_polar_norm ht.le] at hn
    linarith
  let c : Fin (orderOf q) × Bool → Real.Angle :=
    fun j => triangleDihedralArcCenter q s α j.1.val j.2
  have hd : Pairwise fun i j => Disjoint (Metric.ball (c i) (α/2)) (Metric.ball (c j) (α/2)) := by
    rintro ⟨a,ba⟩ ⟨b,bb⟩ hab
    apply Set.disjoint_left.mpr
    intro θ hθa hθb
    obtain ⟨z,hz,hea⟩ := triangle_arc_chamber_lift T p hu hq hs hε hε1 hsector a.val ba hθa
    obtain ⟨w,hw,heb⟩ := triangle_arc_chamber_lift T p hu hq hs hε hε1 hsector b.val bb hθb
    have he := hea.symm.trans heb
    cases ba <;> cases bb <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he
    · have hab' := (triangle_rotation_nonoverlap T p hu g hg hp a.isLt b.isLt hz hw he).1
      exact hab (Prod.ext (Fin.ext hab') rfl)
    · exact triangle_rotation_reflection_nonoverlap T p hu g hg hr a.val b.val hz hw he
    · exact triangle_rotation_reflection_nonoverlap T p hu g hg hr b.val a.val hw hz he.symm
    · have hab' := (triangle_reflected_rotation_nonoverlap T p hu hq hs g hg hp a.isLt b.isLt hz hw he).1
      exact hab (Prod.ext (Fin.ext hab') rfl)
  have hbound := triangle_disjoint_arcs_length (show Fin (orderOf q) × Bool → AddCircle (2*Real.pi) from c)
    hα hαπ hd
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hbound
  nlinarith

/-- Finite rotation order gives the lower bound for a positive corner angle. -/
private theorem triangle_angle_order_lower {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k)
    (hp : (Complex.exp (Complex.I * α)^2)^k = 1) : Real.pi ≤ (k : ℝ)*α := by
  have he : Complex.exp (((2*k : ℕ) : ℂ) * (Complex.I * α)) = 1 := by
    rw [Complex.exp_nat_mul,pow_mul]
    exact hp
  obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp he
  have him := congrArg Complex.im hl
  simp only [Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.intCast_re,Complex.intCast_im,
    zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul,Nat.cast_mul,Nat.cast_ofNat] at him
  norm_num at him
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlpos : 0 < (l : ℝ) := by nlinarith [mul_pos hkr hα,Real.pi_pos]
  have hlpos' : 0 < l := by exact_mod_cast hlpos
  have hlone : (1 : ℝ) ≤ l := by exact_mod_cast (show (1 : ℤ) ≤ l by omega)
  nlinarith [Real.pi_pos]

/-- Inverting the product of two involutive reflections reverses their order. -/
private theorem triangle_reflection_product_inverse (i j : Fin 3) (g : G)
    (hg : ∀ z : UpperHalfPlane, g • z = T.reflection i (T.reflection j z))
    (z : UpperHalfPlane) : g⁻¹ • z = T.reflection j (T.reflection i z) := by
  apply (MulAction.injective g)
  change g • (g⁻¹ • z) = g • T.reflection j (T.reflection i z)
  rw [smul_inv_smul,hg,T.involution,T.involution]

/-- Reflection non-overlap forces the primitive sector at a finite vertex. -/
private theorem triangle_corner_primitive_sector (i j o : Fin 3) (p : UpperHalfPlane) (k : ℕ)
    (hall : ∀ l : Fin 3, l = i ∨ l = j ∨ l = o)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane))
    (hi : T.reflection i p = p) (hj : T.reflection j p = p)
    (hr₁ : T.reflection 1 p = p) (ho : T.reflection o p ≠ p)
    (g : G) (hg : ∀ z : UpperHalfPlane, g • z = T.reflection i (T.reflection j z))
    (horder : orderOf g = k) (hk : 2 ≤ k) :
    TriangleCornerSector T.chamber T.reflection p k i j := by
  obtain ⟨u,v,a,b,hu,hv,hvi,hab,ha,hb,hC⟩ :=
    triangle_incident_wedge T i j p hi hj g hg (horder.symm ▸ hk)
  have hall' : ∀ l : Fin 3, l = a ∨ l = b ∨ l = o := by
    intro l
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hall l
    · rcases hall l with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  obtain ⟨ε,hε,hε1,hlocal⟩ := triangle_chamber_local_wedge T p a b o hall' hp ho hu hv ha hb hC
  have hclosed := triangle_chamber_local_wedge_closure T p hu hvi hC hlocal
  obtain ⟨hα,hαπ,hvarg⟩ := triangle_direction_argument hv hvi
  have hvconj : conj v = Complex.exp (-Complex.I * v.arg) := by
    nth_rw 1 [hvarg]
    exact triangle_exp_conj v.arg
  have hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < v.arg ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)) := by
    intro z hz
    rw [hlocal z hz,hvconj,triangle_wedge_polar hα hαπ]
    constructor
    · rintro ⟨t,θ,ht,hθ,hθα,he⟩
      have htε : t < ε := by rw [he,triangle_polar_norm ht.le] at hz; exact hz
      exact ⟨t,θ,ht,htε,hθ,hθα,he⟩
    · rintro ⟨t,θ,ht,_,hθ,hθα,he⟩
      exact ⟨t,θ,ht,hθ,hθα,he⟩
  have hsectorClosed : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ closure (T.chamber : Set UpperHalfPlane) ↔
        ∃ t θ : ℝ, 0 ≤ t ∧ t < ε ∧ 0 ≤ θ ∧ θ ≤ v.arg ∧
          triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)) := by
    intro z hz
    rw [hclosed z hz,hvconj,triangle_closed_wedge_polar hα hαπ]
    constructor
    · rintro ⟨t,θ,ht,hθ,hθα,he⟩
      have htε : t < ε := by rw [he,triangle_polar_norm ht] at hz; exact hz
      exact ⟨t,θ,ht,htε,hθ,hθα,he⟩
    · rintro ⟨t,θ,ht,_,hθ,hθα,he⟩
      exact ⟨t,θ,ht,hθ,hθα,he⟩
  have hex : ∃ g' : G, (∀ z : UpperHalfPlane, g' • z = T.reflection b (T.reflection a z)) ∧
      orderOf g' = k := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨g⁻¹,triangle_reflection_product_inverse T _ _ g hg,by rw [orderOf_inv,horder]⟩
    · exact ⟨g,hg,horder⟩
  obtain ⟨g',hg',horder'⟩ := hex
  have hgq (z : UpperHalfPlane) : triangleCornerCoordinate p u (g' • z) =
      v^2 * triangleCornerCoordinate p u z := by rw [hg',hb,ha,Complex.conj_conj]
  have hqo : orderOf (v^2) = k := (triangle_rotation_order T p hu g' hgq).trans horder'
  obtain ⟨s,hs,hrs⟩ := triangle_reflection_rotated_coordinate T 1 p hr₁ hu
  have hupper := triangle_sector_angle_upper_bound T p hu (by simp [norm_pow,hv]) hs g' hgq hrs
    hα hαπ hε hε1 hsector
  rw [hqo] at hupper
  have hpower : (Complex.exp (Complex.I * v.arg)^2)^k = 1 := by
    rw [← hvarg,← hqo]
    exact pow_orderOf_eq_one (v^2)
  have hlower := triangle_angle_order_lower hα (by omega : 0 < k) hpower
  have hkr : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hangle : v.arg = Real.pi / k := (eq_div_iff hkr.ne').mpr (by nlinarith)
  refine ⟨u,ε,hu,hε,hε1,?_,?_,?_⟩
  · simpa only [hangle] using hsector
  · simpa only [hangle] using hsectorClosed
  · have hline (z : UpperHalfPlane) : T.reflection a z = z ↔
        (triangleCornerCoordinate p u z).im = 0 := triangle_reflection_fixed_iff_real T a p hu ha z
    have hline' (z : UpperHalfPlane) : T.reflection b z = z ↔
        (Complex.exp (-Complex.I * (Real.pi / k : ℝ)) * triangleCornerCoordinate p u z).im = 0 := by
      have hvu : ‖conj v*u‖ = 1 := by simp [norm_mul,hv,hu]
      have he := triangle_reflection_fixed_iff_real T b p hvu
        (triangle_reflection_direction_coordinate T b p hv hb) z
      simpa only [triangleCornerCoordinate_mul,hvconj,hangle] using he
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (fun z _ => ⟨hline z,hline' z⟩)
    · exact Or.inr (fun z _ => ⟨hline z,hline' z⟩)

theorem triangle_primitive_sectors :
    TriangleCornerSector T.chamber T.reflection T.p₁ m 0 1 ∧
    TriangleCornerSector T.chamber T.reflection T.p₂ n 1 2 := by
  have hp := triangle_vertex_properties T
  have hnon := triangle_vertex_nonincident T
  constructor
  · exact triangle_corner_primitive_sector T 0 1 2 T.p₁ m
      (by intro l; fin_cases l <;> simp) hp.1.1 hp.1.2.1 hp.1.2.2 hp.1.2.2 hnon.1
      T.g₁ T.first_product T.first_order T.orders.1
  · exact triangle_corner_primitive_sector T 1 2 0 T.p₂ n
      (by intro l; fin_cases l <;> simp) hp.2.1 hp.2.2.1 hp.2.2.2 hp.2.2.1 hnon.2
      T.g₂ T.second_product T.second_order T.orders.2.1
end
end ComplexGeometry
end

namespace ComplexGeometry.ReflectedTriangle
open HalfStripStraightening

/-- A closed half-strip chart compactifies an open chamber to a closed disc,
with the chamber as its open interior. -/
theorem compactTriangleOfHalfStrip
    (C : TopologicalSpace.Opens UpperHalfPlane)
    (Φ : closure (C : Set UpperHalfPlane) → ℂ)
    (hΦ : Topology.IsEmbedding Φ)
    (hrange : Set.range Φ = {w : ℂ | 0 ≤ w.re ∧ w.re ≤ Real.pi ∧ 0 ≤ w.im})
    (hint : ∀ z : closure (C : Set UpperHalfPlane),
      (0 < (Φ z).re ∧ (Φ z).re < Real.pi ∧ 0 < (Φ z).im) ↔ z.val ∈ C) :
    ∃ e : closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' (C : Set UpperHalfPlane)) ≃ₜ
        Metric.closedBall (0 : ℂ) 1,
      ∀ x, ‖(e x).val‖ < 1 ↔ ∃ z ∈ C, (z : OnePoint UpperHalfPlane) = x.val := by
  let K : Set UpperHalfPlane := closure (C : Set UpperHalfPlane)
  have hstrip (z : K) : 0 ≤ (Φ z).re ∧ (Φ z).re ≤ Real.pi ∧ 0 ≤ (Φ z).im := by
    change Φ z ∈ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ Real.pi ∧ 0 ≤ w.im}
    rw [← hrange]
    exact Set.mem_range_self z
  have hsurj (ξ : ℂ) (h₀ : 0 ≤ ξ.re) (h₁ : ξ.re ≤ Real.pi) (h₂ : 0 ≤ ξ.im) :
      ∃ z : K, Φ z = ξ := by
    have : ξ ∈ Set.range Φ := hrange.symm ▸ ⟨h₀,h₁,h₂⟩
    exact this
  let pack (z : K) : UpperHalfPlane :=
    ⟨((Φ z).re / (Real.pi*(1+(Φ z).im)) : ℝ) +
      ((1 / (1+(Φ z).im) : ℝ) : ℂ)*Complex.I,by
        have hi := (hstrip z).2.2
        simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
          Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
        positivity⟩

  let unpack (w : UpperHalfPlane) : ℂ :=
    ((Real.pi*(w:ℂ).re/(w:ℂ).im : ℝ) : ℂ) +
      ((1/(w:ℂ).im-1 : ℝ) : ℂ)*Complex.I

  have pack_continuous : Continuous pack := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have hn (z : K) : 1+(Φ z).im ≠ 0 := by
      have hi := (hstrip z).2.2
      positivity
    have hc : Continuous (fun z : K => Φ z) :=
      hΦ.continuous
    change Continuous (fun z : K =>
      (((Φ z).re / (Real.pi*(1+(Φ z).im)) : ℝ) : ℂ) +
        ((1 / (1+(Φ z).im) : ℝ) : ℂ)*Complex.I)
    exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hc).div
      (continuous_const.mul (continuous_const.add (Complex.continuous_im.comp hc)))
      (fun z => mul_ne_zero Real.pi_pos.ne' (hn z)))).add
        ((Complex.continuous_ofReal.comp (continuous_const.div
          (continuous_const.add (Complex.continuous_im.comp hc)) hn)).mul continuous_const)

  have unpack_continuous : Continuous unpack := by
    unfold unpack
    have hn (w : UpperHalfPlane) : (w:ℂ).im ≠ 0 := w.im_pos.ne'
    fun_prop

  have unpack_pack (z : K) :
      unpack (pack z) = Φ z := by
    have hi := (hstrip z).2.2
    have hn : 1+(Φ z).im ≠ 0 := by positivity
    apply Complex.ext <;>
      simp only [unpack,pack,UpperHalfPlane.coe_mk,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero] <;>
      field_simp [hn,Real.pi_pos.ne'] <;> ring


  have pack_embedding : Topology.IsEmbedding pack := by
    apply Topology.IsEmbedding.of_comp pack_continuous unpack_continuous
    convert hΦ using 1
    funext z
    exact unpack_pack z

  have pack_mem (z : K) :
      (pack z : ℂ) ∈ closedEuclideanTriangle := by
    have hz := hstrip z
    have hn : 0 < 1+(Φ z).im := by linarith [hz.2.2]
    change 0 ≤ (pack z : ℂ).re ∧
      (pack z : ℂ).re ≤ (pack z : ℂ).im ∧
        (pack z : ℂ).im ≤ 1
    simp only [pack,UpperHalfPlane.coe_mk,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
    refine ⟨div_nonneg hz.1 (mul_pos Real.pi_pos hn).le,?_,?_⟩
    · rw [div_le_div_iff₀ (mul_pos Real.pi_pos hn) hn]
      nlinarith [hz.2.1]
    · rw [div_le_one hn]
      linarith [hz.2.2]

  let packToTriangle (z : K) : closedEuclideanTriangle :=
    ⟨pack z,pack_mem z⟩

  have packToTriangle_embedding : Topology.IsEmbedding packToTriangle :=
    (UpperHalfPlane.isEmbedding_coe.comp pack_embedding).codRestrict _ _

  have unpack_injective : Function.Injective unpack := by
    intro w v h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [unpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
      add_zero,zero_add,sub_zero] at hr hi
    have he : (w:ℂ).im = (v:ℂ).im := by
      apply inv_injective
      simpa only [one_div] using sub_left_injective hi
    apply UpperHalfPlane.ext
    apply Complex.ext _ he
    rw [he] at hr
    have ht := (div_left_inj' (show (v:ℂ).im ≠ 0 from v.im_pos.ne')).mp hr
    exact mul_left_cancel₀ Real.pi_pos.ne' ht

  have packToTriangle_range : Set.range packToTriangle =
      {⟨0,by simp [closedEuclideanTriangle]⟩}ᶜ := by
    ext w
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_range]
    constructor
    · rintro ⟨z,rfl⟩ he
      have hi := congrArg (fun q : closedEuclideanTriangle => q.val.im) he
      have hp : 0 < (pack z : ℂ).im := (pack z).im_pos
      change (pack z : ℂ).im = 0 at hi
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
      have hu : 0 ≤ (unpack W).re ∧
          (unpack W).re ≤ Real.pi ∧ 0 ≤ (unpack W).im := by
        simp only [unpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
          add_zero,zero_add,sub_zero,W,UpperHalfPlane.coe_mk]
        refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le w.property.1) hi.le,?_,?_⟩
        · rw [div_le_iff₀ hi]
          exact mul_le_mul_of_nonneg_left w.property.2.1 Real.pi_pos.le
        · rw [sub_nonneg,le_div_iff₀ hi,one_mul]
          exact w.property.2.2
      obtain ⟨z,hze⟩ := hsurj (unpack W) hu.1 hu.2.1 hu.2.2
      refine ⟨z,?_⟩
      apply Subtype.ext
      change (pack z : ℂ) = (W : ℂ)
      congr 1
      exact unpack_injective ((unpack_pack z).trans hze)

  have closed_noncompact : ¬ IsCompact K := by
    intro h
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image
      (Complex.continuous_im.comp hΦ.continuous).continuousOn
    let t : ℝ := max M 0+1
    obtain ⟨z,hze⟩ := hsurj ((t:ℂ)*Complex.I)
      (by simp) (by simpa using Real.pi_pos.le) (by simp [t]; positivity)
    have ht : (Φ z).im ≤ M := hM ⟨z,Set.mem_univ _,rfl⟩
    rw [hze] at ht
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
      Complex.I_re,mul_one,mul_zero,add_zero] at ht
    dsimp [t] at ht
    linarith [le_max_left M 0]
  let D := closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' (C : Set UpperHalfPlane))
  have compactTriangle_finite (z : UpperHalfPlane) :
      (z : OnePoint UpperHalfPlane) ∈ D ↔ z ∈ K := by
    change z ∈ ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) ⁻¹'
      closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' (C : Set UpperHalfPlane)) ↔ _
    rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
  have compactTriangle_infty : (OnePoint.infty : OnePoint UpperHalfPlane) ∈ D := by
    by_contra hn
    have he : D = ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' K := by
      ext x
      induction x using OnePoint.rec with
      | infty => simp [hn]
      | coe z => simpa only [OnePoint.coe_injective.mem_set_image] using compactTriangle_finite z
    apply closed_noncompact
    have hc : IsClosed D := isClosed_closure
    rw [he,OnePoint.isClosed_image_coe] at hc
    exact hc.2
  let finiteInclusion (z : K) : D :=
    ⟨z.val,(compactTriangle_finite z.val).mpr z.property⟩
  have finiteInclusion_embedding : Topology.IsEmbedding finiteInclusion :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  have finiteInclusion_range : Set.range finiteInclusion =
      {⟨OnePoint.infty,compactTriangle_infty⟩}ᶜ := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩ he
      exact OnePoint.coe_ne_infty z.val (congrArg Subtype.val he)
    · intro hx
      have hn : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
      obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
      refine ⟨⟨z,(compactTriangle_finite z).mp (hz.symm ▸ x.property)⟩,?_⟩
      exact Subtype.ext hz
  letI : CompactSpace D := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace closedEuclideanTriangle := isCompact_iff_compactSpace.mp closedEuclideanTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,compactTriangle_infty⟩
    finiteInclusion finiteInclusion_embedding finiteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [closedEuclideanTriangle]⟩
    packToTriangle packToTriangle_embedding packToTriangle_range
  let compactHomeomorph := e.symm.trans f
  have compactHomeomorph_finite (z : K) :
      compactHomeomorph (finiteInclusion z) = packToTriangle z := by
    change f (e.symm (finiteInclusion z)) = _
    have he : e (z : OnePoint K) = finiteInclusion z := rfl
    rw [← he,e.symm_apply_apply]
    rfl
  have compactHomeomorph_infty : compactHomeomorph ⟨OnePoint.infty,compactTriangle_infty⟩ =
      ⟨0,by simp [closedEuclideanTriangle]⟩ := by
    change f (e.symm ⟨OnePoint.infty,compactTriangle_infty⟩) = _
    have he : e OnePoint.infty = ⟨OnePoint.infty,compactTriangle_infty⟩ := rfl
    rw [← he,e.symm_apply_apply]
    rfl
  let diskHomeomorph : D ≃ₜ Metric.closedBall (0 : ℂ) 1 := compactHomeomorph.trans (closedEuclideanTriangleDisk.subtype (by
    intro z
    rw [← closedEuclideanTriangleDisk_image,closedEuclideanTriangleDisk.injective.mem_set_image]))
  have pack_interior (z : K) :
      (pack z : ℂ) ∈ _root_.interior closedEuclideanTriangle ↔ z.val ∈ C := by
    rw [closedEuclideanTriangle_interior,← hint z]
    have hz := hstrip z
    have hn : 0 < 1+(Φ z).im := by linarith [hz.2.2]
    simp only [Set.mem_setOf_eq,pack,UpperHalfPlane.coe_mk,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
    rw [lt_div_iff₀ (mul_pos Real.pi_pos hn),zero_mul,
      div_lt_div_iff₀ (mul_pos Real.pi_pos hn) hn,div_lt_one hn]
    constructor
    · rintro ⟨h0,hp,hi⟩
      exact ⟨h0,by nlinarith,by linarith⟩
    · rintro ⟨h0,hp,hi⟩
      exact ⟨h0,by nlinarith,by linarith⟩

  refine ⟨diskHomeomorph, ?_⟩
  intro x
  change ‖closedEuclideanTriangleDisk (compactHomeomorph x).val‖ < 1 ↔ _
  have he (w : ℂ) : ‖w‖ < 1 ↔ w ∈ Metric.ball (0:ℂ) 1 := by simp only [Metric.mem_ball,dist_zero_right]
  rw [he]
  rw [← closedEuclideanTriangleDisk_interior,closedEuclideanTriangleDisk.injective.mem_set_image]
  obtain ⟨x,hx⟩ := x
  induction x using OnePoint.rec with
  | infty =>
      rw [compactHomeomorph_infty,closedEuclideanTriangle_interior]
      simp
  | coe z =>
      have hz := (compactTriangle_finite z).mp hx
      change (compactHomeomorph (finiteInclusion ⟨z,hz⟩)).val ∈
        _root_.interior closedEuclideanTriangle ↔ _
      rw [compactHomeomorph_finite]
      change (pack ⟨z,hz⟩ : ℂ) ∈ _root_.interior closedEuclideanTriangle ↔ _
      rw [pack_interior]
      simp

end ComplexGeometry.ReflectedTriangle
