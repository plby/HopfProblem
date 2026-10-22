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

Graph planes `graphPlane e A` are the complex subspaces transverse to the second summand of a
splitting `e : W ≃ D × C`; they are the graphs of linear maps `A : D → C`, uniquely so
(`graphPlane_unique`), and the graph parameters whose plane is a period plane form an open set
(`period_graph_open`): transversality to the conjugate plane is the bijectivity of a real-linear
map depending continuously on the parameter.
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

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {D : Type u} [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {C : Type v} [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- The graph of `A : D → C` as a complex subspace of `W`, through the splitting `e`. -/
def graphPlane (e : W ≃L[ℂ] (D × C)) (A : D →L[ℂ] C) : Submodule ℂ W :=
  (((LinearMap.id : D →ₗ[ℂ] D).prod A.toLinearMap).range).map e.symm.toLinearMap

theorem graphPlane_mem (e : W ≃L[ℂ] (D × C)) (A : D →L[ℂ] C) (w : W) :
    w ∈ graphPlane e A ↔ (e w).2 = A (e w).1 := by
  simp only [graphPlane, Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨y, ⟨d, rfl⟩, rfl⟩
    simp
  · intro h
    exact ⟨e w, ⟨(e w).1, by show ((e w).1, A (e w).1) = e w; rw [← h]⟩, e.symm_apply_apply w⟩

theorem graphPlane_unique [FiniteDimensional ℂ W] [FiniteDimensional ℂ D] [FiniteDimensional ℂ C]
    (e : W ≃L[ℂ] (D × C)) (P : Submodule ℂ W)
    (h : Function.Bijective (fun w : P => (e w.val).1)) :
    ∃! A : D →L[ℂ] C, graphPlane e A = P := by
  let f : P →ₗ[ℂ] D :=
    { toFun := fun w : P => (e w.val).1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let g : P ≃ₗ[ℂ] D := LinearEquiv.ofBijective f h
  let A₀ : D →ₗ[ℂ] C :=
    { toFun := fun d => (e (g.symm d).val).2
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let A : D →L[ℂ] C := LinearMap.toContinuousLinearMap A₀
  have hA : ∀ d, A d = (e (g.symm d).val).2 := fun d => rfl
  have hg : ∀ d, (e (g.symm d).val).1 = d := fun d => g.apply_symm_apply d
  have hgw : ∀ w : P, g.symm (e w.val).1 = w := fun w => g.symm_apply_apply w
  refine ⟨A, ?_, ?_⟩
  · ext w
    rw [graphPlane_mem]
    constructor
    · intro hw
      have h₁ : (e (g.symm (e w).1).val).1 = (e w).1 := hg _
      have h₂ : (e (g.symm (e w).1).val).2 = (e w).2 := by rw [hw, hA]
      have h₃ : (g.symm (e w).1).val = w := e.injective (Prod.ext h₁ h₂)
      rw [← h₃]
      exact (g.symm (e w).1).2
    · intro hw
      rw [hA, hgw ⟨w, hw⟩]
  · intro A' hA'
    ext d
    have hmem : (g.symm d).val ∈ graphPlane e A' := hA' ▸ (g.symm d).2
    rw [graphPlane_mem, hg] at hmem
    rw [hA]
    exact hmem.symm

theorem period_graph_open [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ D] [FiniteDimensional ℂ C]
    (R : RealForm V W) (e : W ≃L[ℂ] (D × C)) :
    IsOpen {A : D →L[ℂ] C | IsCompl (graphPlane e A) (conjugate R (graphPlane e A))} := by
  -- the section of the graph plane over the first summand
  let s : (D →L[ℂ] C) → (D →L[ℂ] W) := fun A =>
    (e.symm : D × C →L[ℂ] W).comp ((ContinuousLinearMap.id ℂ D).prod A)
  have hs_apply : ∀ A u, s A u = e.symm (u, A u) := fun A u => rfl
  have hs_mem : ∀ A u, s A u ∈ graphPlane e A := by
    intro A u
    rw [graphPlane_mem, hs_apply]
    simp
  have hs_fst : ∀ A u, (e (s A u)).1 = u := by
    intro A u
    rw [hs_apply]
    simp
  have hs_inj : ∀ A, Function.Injective (s A) := fun A u u' huu' => by
    rw [← hs_fst A u, huu', hs_fst]
  have hmem : ∀ A w, w ∈ graphPlane e A ↔ ∃ u, s A u = w := by
    intro A w
    constructor
    · intro hw
      refine ⟨(e w).1, ?_⟩
      rw [graphPlane_mem] at hw
      rw [hs_apply, ← hw]
      simp
    · rintro ⟨u, rfl⟩
      exact hs_mem A u
  -- the real-linear map `(u, u') ↦ s_A u + conj (s_A u')`, bijective exactly for period planes
  let Φ : (D →L[ℂ] C) → (D × D →L[ℝ] W) := fun A =>
    ((s A).restrictScalars ℝ).coprod (R.conjMap.comp ((s A).restrictScalars ℝ))
  have hΦ_apply : ∀ A u u', Φ A (u, u') = s A u + R.conjMap (s A u') := fun A u u' => rfl
  have hΦ_cont : Continuous Φ := by
    rw [continuous_clm_apply]
    rintro ⟨u, u'⟩
    simp only [hΦ_apply, hs_apply]
    have h₁ : Continuous fun A : D →L[ℂ] C => A u := (ContinuousLinearMap.apply ℂ C u).continuous
    have h₂ : Continuous fun A : D →L[ℂ] C => A u' :=
      (ContinuousLinearMap.apply ℂ C u').continuous
    exact (e.symm.continuous.comp (continuous_const.prodMk h₁)).add
      (R.conjMap.continuous.comp (e.symm.continuous.comp (continuous_const.prodMk h₂)))
  have key : ∀ A, IsCompl (graphPlane e A) (conjugate R (graphPlane e A)) ↔
      Function.Bijective (Φ A) := by
    intro A
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
    constructor
    · rintro ⟨hdisj, hsup⟩
      constructor
      · rw [injective_iff_map_eq_zero]
        rintro ⟨u, u'⟩ huu'
        rw [hΦ_apply] at huu'
        have h₁ : s A u ∈ conjugate R (graphPlane e A) := by
          rw [mem_conjugate_iff, eq_neg_of_add_eq_zero_left huu', map_neg, R.conjMap_conjMap]
          exact (graphPlane e A).neg_mem (hs_mem A u')
        have h₀ : s A u = 0 := hdisj _ (hs_mem A u) h₁
        have hu : u = 0 := hs_inj A (by rw [h₀, map_zero])
        rw [hu, map_zero, zero_add] at huu'
        have hu' : u' = 0 := by
          apply hs_inj A
          rw [map_zero]
          apply R.conjMap_injective
          rw [huu', map_zero]
        exact Prod.mk_eq_zero.2 ⟨hu, hu'⟩
      · intro w
        obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hsup w)
        obtain ⟨u, rfl⟩ := (hmem A p).1 hp
        obtain ⟨u', hu'⟩ := (hmem A _).1 ((mem_conjugate_iff R _ q).1 hq)
        exact ⟨(u, u'), by rw [hΦ_apply, hu', R.conjMap_conjMap]⟩
    · rintro ⟨hinj, hsurj⟩
      constructor
      · intro w hw hw'
        obtain ⟨u, rfl⟩ := (hmem A w).1 hw
        obtain ⟨u', hu'⟩ := (hmem A _).1 ((mem_conjugate_iff R _ _).1 hw')
        have h₀ : Φ A (u, -u') = 0 := by
          rw [hΦ_apply, map_neg, map_neg, hu', R.conjMap_conjMap, add_neg_cancel]
        have h₁ : (u, -u') = (0 : D × D) := hinj (h₀.trans (map_zero _).symm)
        rw [Prod.mk_eq_zero] at h₁
        rw [h₁.1, map_zero]
      · intro w
        obtain ⟨⟨u, u'⟩, rfl⟩ := hsurj w
        rw [hΦ_apply]
        exact Submodule.add_mem_sup (hs_mem A u)
          ((mem_conjugate_iff R _ _).2 (by rw [R.conjMap_conjMap]; exact hs_mem A u'))
  have hset : {A : D →L[ℂ] C | IsCompl (graphPlane e A) (conjugate R (graphPlane e A))} =
      Φ ⁻¹' {f : D × D →L[ℝ] W | Function.Bijective f} := by
    ext A
    exact key A
  rw [hset]
  refine hΦ_cont.isOpen_preimage _ ?_
  convert ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := D × D) (F := W) using 1
  ext f
  constructor
  · intro hf
    exact ⟨(LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  · rintro ⟨g, rfl⟩
    exact g.bijective

end

end ComplexGeometry

end
