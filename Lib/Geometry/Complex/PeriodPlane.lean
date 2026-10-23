/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics

/-!
# Period planes and the real complex structure

A real form of a complex vector space `W` is a real space `V` with `W = V ⊕ i V`
(`ComplexGeometry.RealForm`): an embedding and real and imaginary parts. Conjugation of a
complex subspace `P` is the subspace `conjugate R P` of vectors whose complex conjugate lies in
`P`. A complex structure on `V` is a real endomorphism with `J ∘ J = -1`
(`ComplexStructure`), and its negative plane `negativePlane R J` is the `(-i)`-eigenspace of the
complexification of `J`.

Period planes, the complex subspaces `P` of `W` with `W = P ⊕ conjugate R P`, correspond
bijectively to complex structures on `V` (`planeComplexStructureEquiv`): the structure of a plane
is `-i` on `P` and `i` on its conjugate, restricted to `V`; a complex structure is sent to its
negative plane. In finite dimension the real quotient map `V → W ⧸ P` is a real isomorphism
(`realQuotientEquiv`) intertwining `J` with multiplication by `i` (`quotient_intertwines`), and
`V` has twice the complex dimension of `P` (`plane_half_dimension`).

A complex-linear map `L : W → F` which is bijective on the real form `V` is surjective with
kernel a period plane of the dimension of `F` (`real_bijective_kernel_period`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- A real form of the complex space `W`: a real space `V` with `W = V ⊕ i V`. -/
structure RealForm (V : Type uV) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Type uW) [NormedAddCommGroup W] [NormedSpace ℂ W] where
  embed : V →L[ℝ] W
  re : W →L[ℝ] V
  im : W →L[ℝ] V
  re_embed : ∀ v, re (embed v) = v
  im_embed : ∀ v, im (embed v) = 0
  re_I_embed : ∀ v, re (Complex.I • embed v) = 0
  im_I_embed : ∀ v, im (Complex.I • embed v) = v
  decompose : ∀ w, embed (re w) + Complex.I • embed (im w) = w

end

section

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (R : RealForm V W)

namespace RealForm

theorem re_I_smul (w : W) : R.re (Complex.I • w) = -R.im w := by
  conv_lhs => rw [← R.decompose w]
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_add, map_neg, R.re_I_embed,
    R.re_embed, zero_add]

theorem im_I_smul (w : W) : R.im (Complex.I • w) = R.re w := by
  conv_lhs => rw [← R.decompose w]
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_add, map_neg, R.im_I_embed,
    R.im_embed, neg_zero, add_zero]

theorem eq_of_re_im {w w' : W} (h₁ : R.re w = R.re w') (h₂ : R.im w = R.im w') : w = w' := by
  rw [← R.decompose w, ← R.decompose w', h₁, h₂]

/-- A complex scalar acts through its real and imaginary parts. -/
theorem smul_eq_re_add_im (z : ℂ) (w : W) : z • w = z.re • w + z.im • (Complex.I • w) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- Complex conjugation of `W` with respect to the real form. -/
def conjMap : W →L[ℝ] W := R.embed.comp R.re - Complex.I • R.embed.comp R.im

theorem conjMap_apply (w : W) :
    R.conjMap w = R.embed (R.re w) - Complex.I • R.embed (R.im w) := rfl

theorem re_conjMap (w : W) : R.re (R.conjMap w) = R.re w := by
  rw [conjMap_apply, map_sub, R.re_embed, R.re_I_embed, sub_zero]

theorem im_conjMap (w : W) : R.im (R.conjMap w) = -R.im w := by
  rw [conjMap_apply, map_sub, R.im_embed, R.im_I_embed, zero_sub]

theorem conjMap_conjMap (w : W) : R.conjMap (R.conjMap w) = w :=
  R.eq_of_re_im (by rw [re_conjMap, re_conjMap]) (by rw [im_conjMap, im_conjMap, neg_neg])

theorem conjMap_injective : Function.Injective R.conjMap :=
  Function.LeftInverse.injective R.conjMap_conjMap

theorem conjMap_embed (v : V) : R.conjMap (R.embed v) = R.embed v := by
  rw [conjMap_apply, R.re_embed, R.im_embed, map_zero, smul_zero, sub_zero]

theorem conjMap_I_smul (w : W) : R.conjMap (Complex.I • w) = -Complex.I • R.conjMap w := by
  rw [conjMap_apply, re_I_smul, im_I_smul, map_neg, conjMap_apply, neg_smul, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  abel

theorem conjMap_smul (z : ℂ) (w : W) : R.conjMap (z • w) = conj z • R.conjMap w := by
  have hz : conj z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [RealForm.smul_eq_re_add_im, map_add, map_smul, map_smul, R.conjMap_I_smul, hz, sub_smul,
    mul_smul, Complex.coe_smul, Complex.coe_smul, neg_smul, smul_neg, sub_eq_add_neg]

theorem eq_embed_re_of_conjMap_eq {w : W} (h : R.conjMap w = w) : w = R.embed (R.re w) := by
  have h₂ : R.im w + R.im w = 0 := by
    have := congrArg R.im h
    rw [im_conjMap] at this
    conv_lhs => arg 1; rw [← this]
    exact neg_add_cancel _
  rw [← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h₂
  conv_lhs => rw [← R.decompose w]
  rw [h₂, map_zero, smul_zero, add_zero]

theorem embed_re_add (w : W) : R.embed (R.re w) + R.embed (R.re w) = w + R.conjMap w :=
  R.eq_of_re_im (by rw [map_add, map_add, R.re_embed, re_conjMap])
    (by rw [map_add, map_add, R.im_embed, im_conjMap, add_zero, add_neg_cancel])

/-- The complexification of a real endomorphism of `V`. -/
def extend (J : V →L[ℝ] V) : W →L[ℝ] W :=
  R.embed.comp (J.comp R.re) + Complex.I • R.embed.comp (J.comp R.im)

theorem extend_apply (J : V →L[ℝ] V) (w : W) :
    R.extend J w = R.embed (J (R.re w)) + Complex.I • R.embed (J (R.im w)) := rfl

theorem re_extend (J : V →L[ℝ] V) (w : W) : R.re (R.extend J w) = J (R.re w) := by
  rw [extend_apply, map_add, R.re_embed, R.re_I_embed, add_zero]

theorem im_extend (J : V →L[ℝ] V) (w : W) : R.im (R.extend J w) = J (R.im w) := by
  rw [extend_apply, map_add, R.im_embed, R.im_I_embed, zero_add]

theorem extend_embed (J : V →L[ℝ] V) (v : V) : R.extend J (R.embed v) = R.embed (J v) := by
  rw [extend_apply, R.re_embed, R.im_embed, map_zero, map_zero, smul_zero, add_zero]

theorem extend_I_smul (J : V →L[ℝ] V) (w : W) :
    R.extend J (Complex.I • w) = Complex.I • R.extend J w := by
  rw [extend_apply, extend_apply, re_I_smul, im_I_smul, map_neg, map_neg, smul_add, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  abel

theorem extend_smul (J : V →L[ℝ] V) (z : ℂ) (w : W) :
    R.extend J (z • w) = z • R.extend J w := by
  rw [RealForm.smul_eq_re_add_im, map_add, map_smul, map_smul, R.extend_I_smul,
    RealForm.smul_eq_re_add_im z (R.extend J w)]

theorem conjMap_extend (J : V →L[ℝ] V) (w : W) :
    R.conjMap (R.extend J w) = R.extend J (R.conjMap w) := by
  rw [conjMap_apply, re_extend, im_extend, extend_apply, re_conjMap, im_conjMap, map_neg, map_neg,
    smul_neg, sub_eq_add_neg]

theorem extend_extend {J : V →L[ℝ] V} (hJ : ∀ x, J (J x) = -x) (w : W) :
    R.extend J (R.extend J w) = -w := by
  rw [extend_apply, re_extend, im_extend, hJ, hJ, map_neg, map_neg, smul_neg, ← neg_add,
    R.decompose]

end RealForm

/-- The complex conjugate of a complex subspace: the vectors whose conjugate lies in it. -/
def conjugate (R : RealForm V W) (P : Submodule ℂ W) : Submodule ℂ W where
  carrier := {w | R.conjMap w ∈ P}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact P.add_mem ha hb
  smul_mem' z w hw := by
    simp only [Set.mem_ofPred_eq] at *
    rw [R.conjMap_smul]
    exact P.smul_mem _ hw

theorem mem_conjugate (P : Submodule ℂ W) (w : W) :
    w ∈ conjugate R P ↔ R.embed (R.re w) - Complex.I • R.embed (R.im w) ∈ P := Iff.rfl

/-- A complex structure on the real space `V`: a real endomorphism squaring to `-1`. -/
def ComplexStructure := {J : V →L[ℝ] V // ∀ x, J (J x) = -x}

/-- The negative plane of a complex structure: the `(-i)`-eigenspace of its complexification. -/
def negativePlane (R : RealForm V W) (J : ComplexStructure (V := V)) : Submodule ℂ W where
  carrier :=
    {w | R.embed (J.val (R.re w)) + Complex.I • R.embed (J.val (R.im w)) = -Complex.I • w}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [← R.extend_apply] at ha hb ⊢
    rw [map_add, ha, hb, smul_add]
  smul_mem' z w hw := by
    simp only [Set.mem_ofPred_eq] at *
    rw [← R.extend_apply] at hw ⊢
    rw [R.extend_smul, hw, smul_comm]

theorem mem_negativePlane (J : ComplexStructure (V := V)) (w : W) :
    w ∈ negativePlane R J ↔
      R.embed (J.val (R.re w)) + Complex.I • R.embed (J.val (R.im w)) = -Complex.I • w := Iff.rfl

theorem mem_conjugate_iff (P : Submodule ℂ W) (w : W) :
    w ∈ conjugate R P ↔ R.conjMap w ∈ P := Iff.rfl

theorem conjugate_conjugate (P : Submodule ℂ W) : conjugate R (conjugate R P) = P := by
  ext w
  rw [mem_conjugate_iff, mem_conjugate_iff, R.conjMap_conjMap]

theorem exists_add_of_isCompl {P Q : Submodule ℂ W} (h : IsCompl P Q) (w : W) :
    ∃ p ∈ P, ∃ q ∈ Q, w = p + q := by
  have hw : w ∈ P ⊔ Q := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hw
  exact ⟨p, hp, q, hq, hpq.symm⟩

theorem I_sub_neg_I_ne_zero : Complex.I - -Complex.I ≠ 0 := by
  rw [sub_neg_eq_add, ← two_mul]
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero

/-- The complex-linear endomorphism of `W` which is `-i` on a period plane and `i` on its
conjugate. -/
def planeJ (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) : W →ₗ[ℂ] W :=
  Complex.I • LinearMap.id - (2 * Complex.I) • P.projection (conjugate R P) hP

theorem planeJ_apply (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (w : W) :
    planeJ R P hP w = Complex.I • w - (2 * Complex.I) • P.projection (conjugate R P) hP w := rfl

theorem planeJ_apply_of_mem_left {P : Submodule ℂ W} {hP : IsCompl P (conjugate R P)} {w : W}
    (hw : w ∈ P) : planeJ R P hP w = -Complex.I • w := by
  rw [planeJ_apply, Submodule.projection_apply_of_mem_left hP hw, ← sub_smul]
  congr 1
  ring

theorem planeJ_apply_of_mem_right {P : Submodule ℂ W} {hP : IsCompl P (conjugate R P)} {w : W}
    (hw : w ∈ conjugate R P) : planeJ R P hP w = Complex.I • w := by
  rw [planeJ_apply, Submodule.projection_apply_of_mem_right hP hw, smul_zero, sub_zero]

theorem planeJ_sub_I_smul_mem (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (w : W) :
    planeJ R P hP w - Complex.I • w ∈ P := by
  rw [planeJ_apply, sub_sub_cancel_left]
  exact P.neg_mem (P.smul_mem _ (Submodule.projection_apply_mem hP w))

theorem planeJ_planeJ (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (w : W) :
    planeJ R P hP (planeJ R P hP w) = -w := by
  obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_of_isCompl hP w
  rw [map_add, planeJ_apply_of_mem_left R hp, planeJ_apply_of_mem_right R hq, map_add, map_smul,
    map_smul, planeJ_apply_of_mem_left R hp, planeJ_apply_of_mem_right R hq, smul_smul, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_one_smul, neg_add]

theorem conjMap_planeJ (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (w : W) :
    R.conjMap (planeJ R P hP w) = planeJ R P hP (R.conjMap w) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_of_isCompl hP w
  have hcp : R.conjMap p ∈ conjugate R P := by
    rw [mem_conjugate_iff, R.conjMap_conjMap]; exact hp
  have hcq : R.conjMap q ∈ P := hq
  rw [map_add, planeJ_apply_of_mem_left R hp, planeJ_apply_of_mem_right R hq, map_add, map_add,
    map_add, planeJ_apply_of_mem_right R hcp, planeJ_apply_of_mem_left R hcq, R.conjMap_smul,
    R.conjMap_smul, map_neg, Complex.conj_I, neg_neg]

theorem planeJ_embed (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (v : V) :
    planeJ R P hP (R.embed v) = R.embed (R.re (planeJ R P hP (R.embed v))) :=
  R.eq_embed_re_of_conjMap_eq (by rw [conjMap_planeJ, R.conjMap_embed])

theorem mem_conjugate_negativePlane (J : ComplexStructure (V := V)) (w : W) :
    w ∈ conjugate R (negativePlane R J) ↔ R.extend J.val w = Complex.I • w := by
  rw [mem_conjugate_iff, mem_negativePlane, ← R.extend_apply, ← R.conjMap_extend,
    ← R.conjMap_I_smul, R.conjMap_injective.eq_iff]

theorem isCompl_negativePlane (J : ComplexStructure (V := V)) :
    IsCompl (negativePlane R J) (conjugate R (negativePlane R J)) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
  constructor
  · intro w hw hw'
    rw [mem_negativePlane, ← R.extend_apply] at hw
    rw [mem_conjugate_negativePlane] at hw'
    have h : (Complex.I - -Complex.I) • w = 0 := by rw [sub_smul, ← hw, ← hw', sub_self]
    exact (smul_eq_zero.1 h).resolve_left I_sub_neg_I_ne_zero
  · intro w
    have hx : R.extend J.val (w + Complex.I • R.extend J.val w) =
        -Complex.I • (w + Complex.I • R.extend J.val w) := by
      rw [map_add, R.extend_I_smul, R.extend_extend J.2, smul_neg, smul_add, smul_smul, neg_mul,
        Complex.I_mul_I, neg_neg, one_smul, neg_smul, add_comm]
    have hy : R.extend J.val (w - Complex.I • R.extend J.val w) =
        Complex.I • (w - Complex.I • R.extend J.val w) := by
      rw [map_sub, R.extend_I_smul, R.extend_extend J.2, smul_neg, sub_neg_eq_add, smul_sub,
        smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    refine Submodule.mem_sup.2 ⟨(1 / 2 : ℂ) • (w + Complex.I • R.extend J.val w), ?_,
      (1 / 2 : ℂ) • (w - Complex.I • R.extend J.val w), ?_, ?_⟩
    · rw [mem_negativePlane, ← R.extend_apply, R.extend_smul, hx, smul_comm]
    · rw [mem_conjugate_negativePlane, R.extend_smul, hy, smul_comm]
    · rw [← smul_add]
      have h2 : w + Complex.I • R.extend J.val w + (w - Complex.I • R.extend J.val w) =
          (2 : ℂ) • w := by
        rw [two_smul]; abel
      rw [h2, smul_smul]
      norm_num

theorem planeJ_negativePlane (J : ComplexStructure (V := V)) (w : W) :
    planeJ R (negativePlane R J) (isCompl_negativePlane R J) w = R.extend J.val w := by
  obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_of_isCompl (isCompl_negativePlane R J) w
  have hp' := hp
  have hq' := hq
  rw [mem_negativePlane, ← R.extend_apply] at hp'
  rw [mem_conjugate_negativePlane] at hq'
  rw [map_add, planeJ_apply_of_mem_left R hp, planeJ_apply_of_mem_right R hq, map_add, hp', hq']

end

section

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (R : RealForm V W)
variable [fdV : FiniteDimensional ℝ V] [fdW : FiniteDimensional ℂ W]
include fdV fdW

/-- The complex structure of a period plane: `-i` on the plane, `i` on its conjugate,
restricted to the real form. -/
def planeComplexStructure (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) :
    ComplexStructure (V := V) :=
  ⟨LinearMap.toContinuousLinearMap
      (R.re.toLinearMap ∘ₗ (planeJ R P hP).restrictScalars ℝ ∘ₗ R.embed.toLinearMap), fun v => by
    show R.re (planeJ R P hP (R.embed (R.re (planeJ R P hP (R.embed v))))) = -v
    rw [← planeJ_embed, planeJ_planeJ, map_neg, R.re_embed]⟩

theorem planeComplexStructure_apply (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P))
    (v : V) : (planeComplexStructure R P hP).val v = R.re (planeJ R P hP (R.embed v)) := rfl

theorem embed_planeComplexStructure (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P))
    (v : V) : R.embed ((planeComplexStructure R P hP).val v) = planeJ R P hP (R.embed v) := by
  rw [planeComplexStructure_apply, ← planeJ_embed]

theorem extend_planeComplexStructure (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P))
    (w : W) : R.extend (planeComplexStructure R P hP).val w = planeJ R P hP w := by
  conv_rhs => rw [← R.decompose w]
  rw [map_add, map_smul, ← embed_planeComplexStructure, ← embed_planeComplexStructure,
    ← R.extend_embed, ← R.extend_embed, ← R.extend_I_smul, ← map_add, R.decompose]

theorem negativePlane_planeComplexStructure (P : Submodule ℂ W)
    (hP : IsCompl P (conjugate R P)) :
    negativePlane R (planeComplexStructure R P hP) = P := by
  ext w
  rw [mem_negativePlane, ← R.extend_apply, extend_planeComplexStructure]
  constructor
  · intro hw
    obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_of_isCompl hP w
    rw [map_add, planeJ_apply_of_mem_left R hp, planeJ_apply_of_mem_right R hq, smul_add] at hw
    have h : (Complex.I - -Complex.I) • q = 0 := by
      rw [sub_smul, add_left_cancel hw, sub_self]
    rw [(smul_eq_zero.1 h).resolve_left I_sub_neg_I_ne_zero, add_zero]
    exact hp
  · intro hw
    exact planeJ_apply_of_mem_left R hw

def planeComplexStructureEquiv [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] :
    {P : Submodule ℂ W // IsCompl P (conjugate R P)} ≃ ComplexStructure (V := V) where
  toFun P := planeComplexStructure R P.1 P.2
  invFun J := ⟨negativePlane R J, isCompl_negativePlane R J⟩
  left_inv P := Subtype.ext (negativePlane_planeComplexStructure R P.1 P.2)
  right_inv J := Subtype.ext (ContinuousLinearMap.ext fun v => by
    rw [planeComplexStructure_apply, planeJ_negativePlane, R.extend_embed, R.re_embed])

theorem negativePlane_equiv (P : {P : Submodule ℂ W // IsCompl P (conjugate R P)}) :
    negativePlane R (planeComplexStructureEquiv R P) = P.val :=
  negativePlane_planeComplexStructure R P.1 P.2

def realQuotientEquiv (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) :
    V ≃ₗ[ℝ] (W ⧸ P) :=
  LinearEquiv.ofBijective ((P.mkQ.restrictScalars ℝ) ∘ₗ R.embed.toLinearMap) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      have h₁ : R.embed v ∈ P := (Submodule.Quotient.mk_eq_zero P).1 hv
      have h₂ : R.embed v ∈ conjugate R P := by
        rw [mem_conjugate_iff, R.conjMap_embed]; exact h₁
      have h₀ : R.embed v = 0 := (Submodule.disjoint_def.1 hP.disjoint) _ h₁ h₂
      rw [← R.re_embed v, h₀, map_zero]
    · intro x
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective P x
      obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_of_isCompl hP w
      refine ⟨(2 : ℝ) • R.re q, ?_⟩
      show P.mkQ (R.embed ((2 : ℝ) • R.re q)) = P.mkQ (p + q)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hq' : R.conjMap q ∈ P := hq
      have h : R.embed ((2 : ℝ) • R.re q) - (p + q) = -(p - R.conjMap q) := by
        rw [map_smul, two_smul, R.embed_re_add]; abel
      rw [h]
      exact P.neg_mem (P.sub_mem hp hq'))

theorem realQuotientEquiv_apply (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (v : V) :
    realQuotientEquiv R P hP v = P.mkQ (R.embed v) := rfl

theorem quotient_intertwines (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) (v : V) :
    P.mkQ (R.embed ((planeComplexStructureEquiv R ⟨P, hP⟩).val v)) =
      Complex.I • P.mkQ (R.embed v) := by
  show P.mkQ (R.embed ((planeComplexStructure R P hP).val v)) = Complex.I • P.mkQ (R.embed v)
  rw [embed_planeComplexStructure, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact planeJ_sub_I_smul_mem R P hP _

theorem plane_half_dimension (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P)) :
    Module.finrank ℝ V = 2 * Module.finrank ℂ P := by
  have hc : IsCompl (conjugate R P) (conjugate R (conjugate R P)) := by
    rw [conjugate_conjugate]; exact hP.symm
  rw [(realQuotientEquiv R _ hc).finrank_eq,
    ← (Submodule.quotientEquivOfIsCompl _ _ hP.symm).finrank_eq,
    ← Module.finrank_mul_finrank ℝ ℂ (W ⧸ conjugate R P), Complex.finrank_real_complex]

end

section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A complex-linear map `L : W → F` which is bijective on the real form is surjective, its
kernel is transverse to its conjugate, and the kernel has the dimension of `F`: a vector in the
kernel and in its conjugate has real and imaginary parts in the real kernel, which is zero. -/
theorem real_bijective_kernel_period (R : RealForm V W) (L : W →L[ℂ] F)
    (hL : Function.Bijective (fun v : V => L (R.embed v))) :
    Function.Surjective L ∧ IsCompl L.toLinearMap.ker (conjugate R L.toLinearMap.ker) ∧
    Module.finrank ℂ L.toLinearMap.ker = Module.finrank ℂ F := by
  have ht : IsCompl (L.toLinearMap.ker) (conjugate R L.toLinearMap.ker) := by
    have hc : ∀ x : W, L (R.conjMap x) = L (R.embed (R.re x)) - Complex.I • L (R.embed (R.im x)) :=
      fun x => by rw [RealForm.conjMap_apply, map_sub, map_smul]
    have hd : ∀ x : W, L x = L (R.embed (R.re x)) + Complex.I • L (R.embed (R.im x)) := fun x => by
      conv_lhs => rw [← R.decompose x]
      rw [map_add, map_smul]
    have hinj : ∀ v, L (R.embed v) = 0 → v = 0 := fun v hv =>
      hL.1 (show L (R.embed v) = L (R.embed 0) by rw [hv, map_zero, map_zero])
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      have h1' : L x = 0 := h1
      have h2' : L (R.conjMap x) = 0 := h2
      rw [hd] at h1'
      rw [hc] at h2'
      have hre : L (R.embed (R.re x)) = 0 := by
        have : (2 : ℂ) • L (R.embed (R.re x)) = 0 := by
          rw [two_smul]
          calc L (R.embed (R.re x)) + L (R.embed (R.re x))
              = (L (R.embed (R.re x)) + Complex.I • L (R.embed (R.im x))) +
                (L (R.embed (R.re x)) - Complex.I • L (R.embed (R.im x))) := by abel
            _ = 0 := by rw [h1', h2', add_zero]
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      have him : L (R.embed (R.im x)) = 0 := by
        rw [hre, zero_add, smul_eq_zero] at h1'
        exact h1'.resolve_left Complex.I_ne_zero
      rw [← R.decompose x, hinj _ hre, hinj _ him, map_zero, smul_zero, add_zero]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      obtain ⟨a, ha⟩ := hL.2 ((1 / 2 : ℂ) • L x)
      obtain ⟨b, hb⟩ := hL.2 ((-(Complex.I / 2)) • L x)
      have ha' : L (R.embed a) = (1 / 2 : ℂ) • L x := ha
      have hb' : L (R.embed b) = (-(Complex.I / 2)) • L x := hb
      have hII : Complex.I * -(Complex.I / 2) = 1 / 2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      let q : W := R.embed a + Complex.I • R.embed b
      refine Submodule.mem_sup.2 ⟨x - q, ?_, q, ?_, sub_add_cancel x q⟩
      · show L (x - q) = 0
        rw [map_sub, map_add, map_smul, ha', hb', smul_smul, hII, sub_add_eq_sub_sub,
          sub_sub, ← add_smul]
        norm_num
      · show L (R.conjMap q) = 0
        rw [map_add, R.conjMap_embed, R.conjMap_I_smul, R.conjMap_embed, map_add, map_smul, ha',
          hb', smul_smul, neg_mul, hII, neg_smul, ← sub_eq_add_neg, sub_self]
  refine ⟨fun f => ?_, ht, ?_⟩
  · obtain ⟨v, hv⟩ := hL.2 f
    exact ⟨R.embed v, hv⟩
  · have h₁ := plane_half_dimension R (L.toLinearMap.ker) ht
    let φ : V →ₗ[ℝ] F := (L.toLinearMap.restrictScalars ℝ).comp R.embed.toLinearMap
    have h₂ := (LinearEquiv.ofBijective φ hL).finrank_eq
    have h₃ := finrank_real_of_complex F
    omega

end

end ComplexGeometry

end
