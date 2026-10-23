# Checked local reflected-triangle proof prefix

Historical checkpoint: C3-N49 was subsequently completed in N49_BOUNDARY_COMMIT.
The full proof is now in `Lib/Analysis/Complex/RiemannMapping/TriangleGeometry.lean`.

At this checkpoint C3-N49 was **unfinished**. This is a durable proof prefix for the next seat,
not an additional completed boundary. It preserves the frozen prelude and
`triangle_chamber_avoids_reflections`; `triangle_primitive_sectors` is absent.
No placeholder declaration or additional hypothesis has been introduced.

The prefix proves the centered disc homeomorphism, conjugate-linear reflection
form, chamber connectedness and wall avoidance, exact rotation order,
nonincident-wall separation, incident wedge orientation, and local open-wedge
equality. These are the corresponding steps of P009a. The closed-wedge clause,
polar-coordinate translation, and the dihedral angle bound remain.

Restore the code block below to the ledger destination
`Lib/Analysis/Complex/RiemannMapping/TriangleGeometry.lean` and continue N49.
Keep the record's imports, visibility, namespaces, and final output signatures.
Register and audit the production module only when the entire N49 boundary is
complete. The previous seat's N07 prefix remains in the main receipt.

Validation: the source and an augmented 83-declaration axiom probe each exited
0 through this seat's guarded wrapper, pinned to cores 16–19. All 83 axiom sets
are contained in `[propext, Classical.choice, Quot.sound]`. This is a prefix
check, not N49's completed focused check. Probe and log:
`scratch/N49PrefixAxioms.lean`, `scratch/N49PrefixAxioms.log`.

Source SHA-256: `666faaff3b22d277f690e9194a4030831191791c669d4c62f6db1379c3bf40e8`.
Model: GPT-6 (Codex), effort xhigh.

```lean
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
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
  have hc : z ∈ closure (T.chamber : Set UpperHalfPlane) := subset_closure hz
  have hn : z ∉ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.chamber.isOpen.frontier_eq]
    exact fun h => h.2 hz
  have hbad (he : triangleOrbit G z = triangleOrbit G (T.reflection 1 z)) : False :=
    hn ((T.across_triangles z z hc hc).1 he).2
  intro i hi
  fin_cases i
  · apply hbad
    apply Quotient.sound
    refine ⟨T.g₁, ?_⟩
    change T.reflection 0 z = z at hi
    change T.g₁ • T.reflection 1 z = z
    rw [T.first_product, T.involution, hi]
  · apply hbad
    change T.reflection 1 z = z at hi
    rw [hi]
  · apply hbad
    apply Eq.symm
    apply Quotient.sound
    refine ⟨T.g₂, ?_⟩
    change T.reflection 2 z = z at hi
    change T.g₂ • z = T.reflection 1 z
    rw [T.second_product, hi]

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
theorem triangleCornerCoordinate_norm_lt (p z : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1) :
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
def triangleDiscHomeomorph (p : UpperHalfPlane) : UpperHalfPlane ≃ₜ {w : ℂ // ‖w‖ < 1} where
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
theorem triangle_chamber_connected : IsConnected (T.chamber : Set UpperHalfPlane) := by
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
theorem triangle_reflection_coordinate (i : Fin 3) (p : UpperHalfPlane)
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
theorem triangle_reflection_real_coordinate (i : Fin 3) (p : UpperHalfPlane)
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

include T in
/-- A faithful action and its centered rotation have the same exact order. -/
theorem triangle_rotation_order (p : UpperHalfPlane) {u q : ℂ} (hu : ‖u‖ = 1) (g : G)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) : orderOf q = orderOf g := by
  letI : FaithfulSMul G UpperHalfPlane := T.faithful
  have hi := triangleCornerCoordinate_injective p
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have hpow (l : ℕ) (z : UpperHalfPlane) :
      triangleCornerCoordinate p u (g^l • z) = q^l * triangleCornerCoordinate p u z := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ',mul_smul,hg,ih,pow_succ']; ring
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
theorem triangle_vertex_nonincident :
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
theorem triangleCornerCoordinate_mul (p z : UpperHalfPlane) (u v : ℂ) :
    triangleCornerCoordinate p (v*u) z = v * triangleCornerCoordinate p u z := by
  unfold triangleCornerCoordinate
  ring

/-- Distinct unit conjugate-linear reflections determine a unit direction in the upper half-plane. -/
theorem triangle_unit_reflection_direction {q : ℂ} (hq : ‖q‖ = 1) (hq1 : q ≠ 1) :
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
theorem triangle_reflection_direction_coordinate (i : Fin 3) (p : UpperHalfPlane)
    {u v : ℂ} (hv : ‖v‖ = 1)
    (hi : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection i z) =
      v^2 * conj (triangleCornerCoordinate p u z)) :
    ∀ z : UpperHalfPlane, triangleCornerCoordinate p (conj v * u) (T.reflection i z) =
      conj (triangleCornerCoordinate p (conj v * u) z) := by
  intro z
  rw [triangleCornerCoordinate_mul,triangleCornerCoordinate_mul,hi,map_mul,Complex.conj_conj]
  linear_combination (v * conj (triangleCornerCoordinate p u z)) * triangle_unit_mul_conj hv

/-- The two incident reflection directions have nonzero angle, and the chamber chooses one side. -/
theorem triangle_incident_directions (i j : Fin 3) (p : UpperHalfPlane)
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
theorem triangle_incident_wedge (i j : Fin 3) (p : UpperHalfPlane)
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
def triangleDiscRotation (u : ℂ) (hu : ‖u‖ = 1) :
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
def triangleRotatedDiscHomeomorph (p : UpperHalfPlane) (u : ℂ) (hu : ‖u‖ = 1) :
    UpperHalfPlane ≃ₜ {w : ℂ // ‖w‖ < 1} :=
  (triangleDiscHomeomorph p).trans (triangleDiscRotation u hu)

/-- The rotated disc homeomorphism has the displayed fractional-linear coordinate. -/
theorem triangleRotatedDiscHomeomorph_apply (p z : UpperHalfPlane) (u : ℂ) (hu : ‖u‖ = 1) :
    ((triangleRotatedDiscHomeomorph p u hu z).val : ℂ) = triangleCornerCoordinate p u z := by
  exact (triangleCornerCoordinate_factor p z u).symm

/-- The intersection of a disc with two open linear half-planes is convex. -/
theorem triangle_wedge_convex (v : ℂ) (ε : ℝ) :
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

/-- The centered coordinate is open onto the complex plane. -/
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
theorem triangle_chamber_local_wedge (p : UpperHalfPlane) (a b o : Fin 3)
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
end
end ComplexGeometry
end
```
