/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Unused.Lib.RepresentationTheory.CyclicFreeProductPositive
public import Lib.GroupTheory.AffineLatticeExtension.Basic

/-!
# Affine lattice extensions of a free product of two cyclic groups of positive order

The construction of `Lib.GroupTheory.AffineLatticeExtension.Basic` for orders `m_i ≥ 1` instead of
`m_i ≥ 2`. Automorphisms `A_i` of a lattice `K` with `A_i^{m_i} = 1` and invariant vectors `v_i`
define an affine action of `ℤ/m₀ * ℤ/m₁` on the torus `(ℝ ⊗ K)/K` whose generators act by
`[x] ↦ [A_i x + v_i / m_i]` (`affine_action_formulas`). The deck group `Deck D` is an extension of
the free product by `K` (`deckExtension`) with the presentation by translations `t_k` and lifts
`r_i` subject to `t_k t_l = t_{k+l}`, `r_i t_k r_i⁻¹ = t_{A_i k}`, `r_i^{m_i} = t_{v_i}`
(`deckPresentation`), finite on a basis of `K` (`finiteDeckPresentation`), and the normal form
`t_k · (lifted reduced word)` (`deck_normal_form`). An order-one factor is trivial; its lift `r_i`
equals the translation `t_{v_i}`.

Nothing in the project uses these declarations; the file is moved verbatim from `Lib.GroupTheory.AffineLatticeExtension.PositiveOrder`
(receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`, "Amendment 2026-10-27").
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MarkedLatticeExtension.PositiveOrder
section
universe u
open _root_.MarkedLatticeExtension
open scoped BigOperators TensorProduct
variable {K : Type u} [AddCommGroup K]

/-- Data of an affine action: positive orders `m_i`, automorphisms `A_i` with `A_i^{m_i} = 1` and
`A_i`-invariant vectors `v_i`. -/
structure FiniteAffineData (K : Type u) [AddCommGroup K] where
  order : Fin 2 → ℕ
  order_pos : ∀ i, 0 < order i
  linear : Fin 2 → Aut K
  power : ∀ i, linear i ^ order i = 1
  vector : Fin 2 → K
  fixed : ∀ i, linear i (vector i) = vector i

/-- Induction over `ℤ/m₀ * ℤ/m₁` along the two generators, for positive orders. -/
theorem cyclicFreeProduct_induction_pos {m : Fin 2 → ℕ} (hm : ∀ i, 0 < m i)
    {P : CyclicFreeProduct m → Prop} (h1 : P 1) (hgen : ∀ i, P (cyclicGenerator m i))
    (hmul : ∀ x y, P x → P y → P (x * y)) (g : CyclicFreeProduct m) : P g := by
  induction g using Monoid.CoprodI.induction_on with
  | one => exact h1
  | of i a =>
    have : NeZero (m i) := ⟨(hm i).ne'⟩
    rw [of_eq_cyclicGenerator_pow]
    induction (Multiplicative.toAdd a).val with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih (hgen i)
  | mul x y hx hy => exact hmul x y hx hy

/-- The representation of `ℤ/m₀ * ℤ/m₁` on `K` with generators acting by `A_i`. -/
def latticeAction [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : CyclicFreeProduct D.order →* Aut K :=
  Monoid.CoprodI.lift fun i => cyclicLift (D.order i) (D.linear i) (D.power i)

/-- The real-linear extension of the representation on `K`. -/
def realAction [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (g : CyclicFreeProduct D.order) :
    RealSpace K ≃ₗ[ℝ] RealSpace K := realEquiv (latticeAction D g).toAddEquiv

/-- The induced linear action on the torus `(ℝ ⊗ K) / K`. -/
def torusLinearAction [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    CyclicFreeProduct D.order →* Aut (LatticeTorus K) :=
  torusAutHom.comp (latticeAction D)

/-- The fractional shift `v_i / m_i` of the `i`-th affine generator. -/
def affineShift [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) : RealSpace K :=
  (D.order i : ℝ)⁻¹ • latticeInclusion (D.vector i)

/-- The affine transformation `[x] ↦ [A_i x + v_i / m_i]` of the torus. -/
def affineGenerator [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) :
    Equiv.Perm (LatticeTorus K) :=
  (torusAut (D.linear i)).toEquiv.trans (Equiv.addRight (torusMk (affineShift D i)))

theorem affineGenerator_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) (y : LatticeTorus K) :
    affineGenerator D i y = torusAut (D.linear i) y + torusMk (affineShift D i) := rfl

theorem realEquiv_affineShift [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) : realEquiv (D.linear i).toAddEquiv (affineShift D i) = affineShift D i := by
  rw [affineShift, map_smul, realEquiv_latticeInclusion]
  congr 2
  exact D.fixed i

theorem affineGenerator_pow_mk [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) (j : ℕ) (x : RealSpace K) :
    (affineGenerator D i ^ j) (torusMk x) =
      torusMk (realEquiv (D.linear i ^ j).toAddEquiv x + (j : ℝ) • affineShift D i) := by
  induction j with
  | zero => simp [realEquiv_one_apply]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, affineGenerator_apply, torusAut_mk, ← map_add]
    congr 1
    rw [map_add, map_smul, realEquiv_affineShift, pow_succ', realEquiv_mul_apply]
    push_cast
    rw [add_smul, one_smul, add_assoc]

theorem affineGenerator_pow_order [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) : affineGenerator D i ^ D.order i = 1 := by
  ext y
  obtain ⟨x, rfl⟩ := torusMk_surjective y
  have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_pos i; positivity
  rw [affineGenerator_pow_mk, D.power, realEquiv_one_apply, affineShift, smul_smul,
    mul_inv_cancel₀ h0, one_smul, map_add, torusMk_latticeInclusion, add_zero]
  rfl

/-- The affine action of `ℤ/m₀ * ℤ/m₁` on the torus. -/
def affineTorusAction [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    CyclicFreeProduct D.order →* Equiv.Perm (LatticeTorus K) :=
  Monoid.CoprodI.lift fun i => cyclicLift (D.order i) (affineGenerator D i)
    (affineGenerator_pow_order D i)

/-- The translation part `b_g = f_g(0)` of the affine action. -/
def affineCocycle [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (g : CyclicFreeProduct D.order) :
    LatticeTorus K := affineTorusAction D g 0

theorem latticeAction_generator [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) : latticeAction D (cyclicGenerator D.order i) = D.linear i := by
  rw [latticeAction, cyclicGenerator, Monoid.CoprodI.lift_of, cyclicLift_generator]

theorem affineTorusAction_generator [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : FiniteAffineData K) (i : Fin 2) :
    affineTorusAction D (cyclicGenerator D.order i) = affineGenerator D i := by
  rw [affineTorusAction, cyclicGenerator, Monoid.CoprodI.lift_of, cyclicLift_generator]

theorem torusLinearAction_mk [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (g : CyclicFreeProduct D.order) (x : RealSpace K) :
    torusLinearAction D g (torusMk x) = torusMk (realAction D g x) := rfl

theorem affineTorusAction_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (g : CyclicFreeProduct D.order) (y : LatticeTorus K) :
    affineTorusAction D g y = torusLinearAction D g y + affineCocycle D g := by
  induction g using cyclicFreeProduct_induction_pos D.order_pos generalizing y with
  | h1 => simp [affineCocycle]
  | hgen i =>
    rw [affineCocycle, affineTorusAction_generator, affineGenerator_apply, affineGenerator_apply,
      map_zero, zero_add]
    simp only [torusLinearAction, MonoidHom.comp_apply, latticeAction_generator]
    rfl
  | hmul a b ha hb =>
    have hc : affineCocycle D (a * b) =
        torusLinearAction D a (affineCocycle D b) + affineCocycle D a := by
      rw [affineCocycle, map_mul, Equiv.Perm.mul_apply, ha]
      rfl
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha, hc, map_add, map_mul, LinearEquiv.mul_apply]
    abel

theorem affineCocycle_mul [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (g h : CyclicFreeProduct D.order) :
    affineCocycle D (g*h) = affineCocycle D g + torusLinearAction D g (affineCocycle D h) := by
  rw [affineCocycle, map_mul, Equiv.Perm.mul_apply, affineTorusAction_apply, add_comm]
  rfl

theorem affine_action_formulas [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    (∀ i, latticeAction D (cyclicGenerator D.order i) = D.linear i) ∧
    (∀ g x, torusLinearAction D g (torusMk x) = torusMk (realAction D g x)) ∧
    (∀ i x, affineTorusAction D (cyclicGenerator D.order i) (torusMk x) =
      torusMk (realEquiv (D.linear i).toAddEquiv x + affineShift D i)) ∧
    (∀ g x, affineTorusAction D g x = torusLinearAction D g x + affineCocycle D g) ∧
    (∀ g h, affineCocycle D (g*h) = affineCocycle D g + torusLinearAction D g (affineCocycle D h)) :=
  ⟨latticeAction_generator D, torusLinearAction_mk D, fun i x => by
    rw [affineTorusAction_generator, affineGenerator_apply, torusAut_mk, map_add],
    affineTorusAction_apply D, affineCocycle_mul D⟩




/-- The deck group: pairs `(g, c)` of a free-product element and a real vector whose class in the
torus is the affine cocycle `b_g`. -/
structure Deck [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) where
  base : CyclicFreeProduct D.order
  shift : RealSpace K
  compatible : torusMk shift = affineCocycle D base

theorem deck_ext [Module.Free ℤ K] [Module.Finite ℤ K] {D : FiniteAffineData K} {x y : Deck D}
    (h1 : x.base = y.base) (h2 : x.shift = y.shift) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

theorem realAction_mul_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (g h : CyclicFreeProduct D.order) (x : RealSpace K) :
    realAction D (g * h) x = realAction D g (realAction D h x) := by
  rw [realAction, map_mul, realEquiv_mul_apply]
  rfl

theorem realAction_one_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (x : RealSpace K) : realAction D 1 x = x := by
  rw [realAction, map_one, realEquiv_one_apply]

theorem realAction_latticeInclusion [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : FiniteAffineData K) (g : CyclicFreeProduct D.order) (k : K) :
    realAction D g (latticeInclusion k) = latticeInclusion (latticeAction D g k) :=
  realEquiv_latticeInclusion _ k

theorem affineCocycle_generator [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) : affineCocycle D (cyclicGenerator D.order i) = torusMk (affineShift D i) := by
  rw [affineCocycle, affineTorusAction_generator, affineGenerator_apply, map_zero, zero_add]

theorem affineCocycle_one [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    affineCocycle D 1 = 0 := by
  rw [affineCocycle, map_one]
  rfl

theorem affineCocycle_inv [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (g : CyclicFreeProduct D.order) :
    affineCocycle D g⁻¹ = -torusLinearAction D g⁻¹ (affineCocycle D g) := by
  have h := affineCocycle_mul D g⁻¹ g
  rw [inv_mul_cancel, affineCocycle_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The group law `(g, c)(h, d) = (gh, c + A_g d)` of the deck group. -/
instance deckGroup [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : Group (Deck D) where
  mul x y := ⟨x.base * y.base, x.shift + realAction D x.base y.shift, by
    rw [map_add, ← torusLinearAction_mk, x.compatible, y.compatible, affineCocycle_mul]⟩
  one := ⟨1, 0, by rw [map_zero, affineCocycle_one]⟩
  inv x := ⟨x.base⁻¹, -realAction D x.base⁻¹ x.shift, by
    rw [map_neg, ← torusLinearAction_mk, x.compatible, affineCocycle_inv]⟩
  mul_assoc x y z := by
    apply deck_ext
    · exact mul_assoc x.base y.base z.base
    · change (x.shift + realAction D x.base y.shift) + realAction D (x.base * y.base) z.shift =
        x.shift + realAction D x.base (y.shift + realAction D y.base z.shift)
      rw [realAction_mul_apply, map_add, add_assoc]
  one_mul x := by
    apply deck_ext
    · exact one_mul x.base
    · change 0 + realAction D 1 x.shift = x.shift
      rw [zero_add, realAction_one_apply]
  mul_one x := by
    apply deck_ext
    · exact mul_one x.base
    · change x.shift + realAction D x.base 0 = x.shift
      rw [map_zero, add_zero]
  inv_mul_cancel x := by
    apply deck_ext
    · exact inv_mul_cancel x.base
    · change -realAction D x.base⁻¹ x.shift + realAction D x.base⁻¹ x.shift = 0
      rw [neg_add_cancel]

/-- The projection `(g, c) ↦ g` of the deck group onto the free product. -/
def deckProjection [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : Deck D →* CyclicFreeProduct D.order where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The lattice translations `t_k = (1, k)`. -/
def translation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : Multiplicative K →* Deck D where
  toFun k := ⟨1, latticeInclusion (Multiplicative.toAdd k), by
    rw [torusMk_latticeInclusion, affineCocycle_one]⟩
  map_one' := deck_ext rfl (map_zero latticeInclusion)
  map_mul' a b := by
    apply deck_ext
    · exact (one_mul 1).symm
    · change latticeInclusion (Multiplicative.toAdd (a * b)) =
        latticeInclusion (Multiplicative.toAdd a) +
          realAction D 1 (latticeInclusion (Multiplicative.toAdd b))
      rw [realAction_one_apply, toAdd_mul, map_add]

/-- The specified lift `r_i = (a_i, v_i / m_i)` of the `i`-th generator. -/
def finiteLift [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) : Deck D :=
  ⟨cyclicGenerator D.order i, affineShift D i, by
    rw [affineCocycle, affineTorusAction_generator, affineGenerator_apply, map_zero, zero_add]⟩

/-- The deck group as an extension of the free product by the lattice. -/
def deckExtension [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)  :
    GroupExtension (Multiplicative K) (Deck D) (CyclicFreeProduct D.order) where
  inl := translation D
  rightHom := deckProjection D
  inl_injective a b h :=
    Multiplicative.toAdd.injective (latticeInclusion_injective (congrArg Deck.shift h))
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      rfl
    · intro hx
      have hx' : x.base = 1 := hx
      have h := x.compatible
      rw [hx', affineCocycle_one] at h
      obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
      exact ⟨Multiplicative.ofAdd k, deck_ext hx'.symm hk⟩
  rightHom_surjective g := by
    obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D g)
    exact ⟨⟨g, c, hc⟩, rfl⟩

theorem deck_coordinate_laws [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (x y : Deck D) :
    (x*y).base = x.base*y.base ∧
    (x*y).shift = x.shift + realAction D x.base y.shift ∧
    (1 : Deck D).base = 1 ∧ (1 : Deck D).shift = 0 ∧
    x⁻¹.base = x.base⁻¹ ∧ x⁻¹.shift = -realAction D x.base⁻¹ x.shift :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem deck_conjugation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (x : Deck D) (k : K) :
    x * translation D (Multiplicative.ofAdd k) * x⁻¹ =
      translation D (Multiplicative.ofAdd (latticeAction D x.base k)) := by
  apply deck_ext
  · change x.base * 1 * x.base⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  · change (x.shift + realAction D x.base (latticeInclusion k)) +
      realAction D (x.base * 1) (-realAction D x.base⁻¹ x.shift) =
        latticeInclusion (latticeAction D x.base k)
    rw [mul_one, map_neg, ← realAction_mul_apply, mul_inv_cancel, realAction_one_apply,
      realAction_latticeInclusion]
    abel

theorem finiteLift_coordinates [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) :
    (finiteLift D i).base = cyclicGenerator D.order i ∧
    (finiteLift D i).shift = affineShift D i :=
  ⟨rfl, rfl⟩

theorem translation_coordinates [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (k : K) :
    (translation D (Multiplicative.ofAdd k)).base = 1 ∧
    (translation D (Multiplicative.ofAdd k)).shift = latticeInclusion k :=
  ⟨rfl, rfl⟩

theorem deckProjection_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (x : Deck D) :
    deckProjection D x = x.base := rfl

theorem deckExtension_maps [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)  :
    (deckExtension D).inl = translation D ∧ (deckExtension D).rightHom = deckProjection D :=
  ⟨rfl, rfl⟩

/-- The relations `t_k t_l = t_{k+l}`, `r_i t_k r_i⁻¹ = t_{A_i k}` and `r_i^{m_i} = t_{v_i}`. -/
def deckRelators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : Set (FreeGroup (K ⊕ Fin 2)) :=
  {r | (∃ k l : K, r = FreeGroup.of (.inl k) * FreeGroup.of (.inl l) *
    (FreeGroup.of (.inl (k+l)))⁻¹) ∨
    (∃ i k, r = FreeGroup.of (.inr i) * FreeGroup.of (.inl k) *
      (FreeGroup.of (.inr i))⁻¹ * (FreeGroup.of (.inl (D.linear i k)))⁻¹) ∨
    (∃ i, r = FreeGroup.of (.inr i) ^ D.order i * (FreeGroup.of (.inl (D.vector i)))⁻¹)}

theorem realAction_generator [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) :
    realAction D (cyclicGenerator D.order i) = realEquiv (D.linear i).toAddEquiv := by
  rw [realAction, latticeAction_generator]

theorem finiteLift_pow [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) (j : ℕ) :
    (finiteLift D i ^ j).base = cyclicGenerator D.order i ^ j ∧
    (finiteLift D i ^ j).shift = (j : ℝ) • affineShift D i := by
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul]
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ']
    refine ⟨congrArg (cyclicGenerator D.order i * ·) ih.1, ?_⟩
    change affineShift D i + realAction D (cyclicGenerator D.order i) (finiteLift D i ^ j).shift = _
    rw [ih.2, map_smul, realAction_generator, realEquiv_affineShift]
    push_cast
    rw [add_smul, one_smul, add_comm]

theorem deck_power [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) :
    finiteLift D i ^ D.order i = translation D (Multiplicative.ofAdd (D.vector i)) := by
  have h := finiteLift_pow D i (D.order i)
  have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_pos i; positivity
  apply deck_ext
  · rw [h.1, cyclicGenerator_pow]
    rfl
  · rw [h.2, affineShift, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rfl

/-- The product `r_{i_1}^{j_1} ⋯ r_{i_s}^{j_s}` of the specified lifts along a reduced word. -/
def liftedReducedWord [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (w : Monoid.CoprodI.Word (CyclicFactors D.order)) : Deck D :=
  (w.toList.map (fun a => finiteLift D a.1 ^ a.2.toAdd.val)).prod

theorem liftedReducedWord_base [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (w : Monoid.CoprodI.Word (CyclicFactors D.order)) :
    (liftedReducedWord D w).base = Monoid.CoprodI.Word.equiv.symm w := by
  change deckProjection D (liftedReducedWord D w) = (w.toList.map (fun a => Monoid.CoprodI.of a.2)).prod
  rw [liftedReducedWord, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  have : NeZero (D.order a.1) := ⟨by have := D.order_pos a.1; omega⟩
  rw [Function.comp_apply, map_pow, deckProjection_apply, (finiteLift_coordinates D a.1).1,
    of_eq_cyclicGenerator_pow]

theorem deck_translation_of_base [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (x : Deck D) (h : x.base = 1) : ∃ k : K, x = translation D (Multiplicative.ofAdd k) := by
  have hx : x ∈ (deckExtension D).rightHom.ker := h
  rw [← (deckExtension D).range_inl_eq_ker_rightHom] at hx
  obtain ⟨k, hk⟩ := hx
  exact ⟨Multiplicative.toAdd k, hk.symm⟩

theorem deck_normal_form_exists [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (x : Deck D) : ∃ (k : K) (w : Monoid.CoprodI.Word (CyclicFactors D.order)),
      x = translation D (Multiplicative.ofAdd k) * liftedReducedWord D w := by
  let w := Monoid.CoprodI.Word.equiv x.base
  have hb : (liftedReducedWord D w).base = x.base := by
    rw [liftedReducedWord_base]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨k, hk⟩ := deck_translation_of_base D (x * (liftedReducedWord D w)⁻¹) (by
    change x.base * (liftedReducedWord D w).base⁻¹ = 1
    rw [hb, mul_inv_cancel])
  exact ⟨k, w, by rw [← hk, inv_mul_cancel_right]⟩

theorem deck_normal_form [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)  (x : Deck D) :
    ∃! kw : K × Monoid.CoprodI.Word (CyclicFactors D.order),
      x = translation D (Multiplicative.ofAdd kw.1) * liftedReducedWord D kw.2 := by
  obtain ⟨k, w, h⟩ := deck_normal_form_exists D x
  refine ⟨(k, w), h, ?_⟩
  rintro ⟨k', w'⟩ h'
  have e := h'.symm.trans h
  have hb := congrArg Deck.base e
  change 1 * (liftedReducedWord D w').base = 1 * (liftedReducedWord D w).base at hb
  rw [one_mul, one_mul, liftedReducedWord_base, liftedReducedWord_base] at hb
  have hw : w' = w := Monoid.CoprodI.Word.equiv.symm.injective hb
  subst hw
  have hk := (deckExtension D).inl_injective (mul_right_cancel e)
  exact Prod.ext (Multiplicative.ofAdd.injective hk) rfl

/-- The images of the generators `t_k` and `r_i` in the deck group. -/
def deckGenerators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    K ⊕ Fin 2 → Deck D :=
  Sum.elim (fun k => translation D (Multiplicative.ofAdd k)) (finiteLift D)

theorem deckGenerators_relators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    ∀ r ∈ deckRelators D, FreeGroup.lift (deckGenerators D) r = 1 := by
  rintro r (⟨k, l, rfl⟩ | ⟨i, k, rfl⟩ | ⟨i, rfl⟩)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, deckGenerators, Sum.elim_inl]
    rw [← map_mul, ← ofAdd_add, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, deckGenerators, Sum.elim_inl,
      Sum.elim_inr]
    rw [deck_conjugation, (finiteLift_coordinates D i).1, latticeAction_generator, mul_inv_cancel]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, deckGenerators, Sum.elim_inl,
      Sum.elim_inr]
    rw [deck_power, mul_inv_cancel]

/-- The homomorphism from the presented group onto the deck group. -/
def deckLift [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    PresentedGroup (deckRelators D) →* Deck D :=
  PresentedGroup.toGroup (deckGenerators_relators D)

/-- The translations `t_k` of the presented group, a homomorphism by the first relation. -/
def presentedTranslation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    Multiplicative K →* PresentedGroup (deckRelators D) :=
  MonoidHom.mk' (fun k => PresentedGroup.of (.inl (Multiplicative.toAdd k))) (fun a b => by
    have h := PresentedGroup.one_of_mem (rels := deckRelators D)
      (Or.inl ⟨Multiplicative.toAdd a, Multiplicative.toAdd b, rfl⟩)
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
    exact h.symm)

theorem presented_conjugation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) (k : K) :
    (PresentedGroup.of (.inr i) : PresentedGroup (deckRelators D)) *
      presentedTranslation D (Multiplicative.ofAdd k) * (PresentedGroup.of (.inr i))⁻¹ =
        presentedTranslation D (Multiplicative.ofAdd (D.linear i k)) := by
  have h := PresentedGroup.one_of_mem (rels := deckRelators D) (Or.inr (Or.inl ⟨i, k, rfl⟩))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h
  exact h

theorem presented_power [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) :
    (PresentedGroup.of (.inr i) : PresentedGroup (deckRelators D)) ^ D.order i =
      presentedTranslation D (Multiplicative.ofAdd (D.vector i)) := by
  have h := PresentedGroup.one_of_mem (rels := deckRelators D) (Or.inr (Or.inr ⟨i, rfl⟩))
  rw [map_mul, map_pow, map_inv, mul_inv_eq_one] at h
  exact h

/-- The translations form a normal subgroup of the presented group. -/
instance presentedTranslation_range_normal [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : FiniteAffineData K) : (presentedTranslation D).range.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨(k | i), rfl⟩
  · exact Subgroup.le_normalizer ⟨Multiplicative.ofAdd k, rfl⟩
  · rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, (presented_conjugation D i (Multiplicative.toAdd k)).symm⟩
    · rintro ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd ((D.linear i).symm (Multiplicative.toAdd k)), ?_⟩
      have e := presented_conjugation D i ((D.linear i).symm (Multiplicative.toAdd k))
      rw [LinearEquiv.apply_symm_apply] at e
      exact mul_left_cancel (mul_right_cancel (e.trans hk))

/-- The free-product quotient of the presented group by its translations. -/
def presentedBase [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    CyclicFreeProduct D.order →*
      PresentedGroup (deckRelators D) ⧸ (presentedTranslation D).range :=
  Monoid.CoprodI.lift fun i => cyclicLift (D.order i)
    (QuotientGroup.mk (PresentedGroup.of (.inr i))) (by
      rw [← QuotientGroup.mk_pow, presented_power, QuotientGroup.eq_one_iff]
      exact ⟨_, rfl⟩)

theorem presentedBase_comp [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    (presentedBase D).comp ((deckProjection D).comp (deckLift D)) = QuotientGroup.mk' _ := by
  apply PresentedGroup.ext
  rintro (k | i)
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, deckLift, PresentedGroup.toGroup.of]
    change presentedBase D 1 = _
    rw [map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨Multiplicative.ofAdd k, rfl⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, deckLift, PresentedGroup.toGroup.of]
    change presentedBase D (cyclicGenerator D.order i) = _
    rw [presentedBase, cyclicGenerator, Monoid.CoprodI.lift_of, cyclicLift_generator]
    rfl

theorem deckLift_translation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (k : Multiplicative K) : deckLift D (presentedTranslation D k) = translation D k := by
  change deckLift D (PresentedGroup.of (.inl (Multiplicative.toAdd k))) = _
  rw [deckLift, PresentedGroup.toGroup.of]
  rfl

theorem deckLift_injective [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    Function.Injective (deckLift D) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : QuotientGroup.mk' (presentedTranslation D).range g = 1 := by
    rw [← presentedBase_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, hg, map_one, map_one]
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  obtain ⟨k, rfl⟩ := h1
  rw [deckLift_translation] at hg
  have hk : k = 1 := (deckExtension D).inl_injective (hg.trans (map_one _).symm)
  rw [hk, map_one]

theorem deckLift_surjective [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    Function.Surjective (deckLift D) := by
  intro x
  have ht : ∀ k, translation D k ∈ (deckLift D).range := fun k =>
    ⟨presentedTranslation D k, deckLift_translation D k⟩
  have hr : ∀ i, finiteLift D i ∈ (deckLift D).range := fun i =>
    ⟨PresentedGroup.of (.inr i), by rw [deckLift, PresentedGroup.toGroup.of]; rfl⟩
  obtain ⟨k, w, rfl⟩ := deck_normal_form_exists D x
  refine mul_mem (ht _) (Subgroup.list_prod_mem _ ?_)
  simp only [List.mem_map]
  rintro _ ⟨a, -, rfl⟩
  exact pow_mem (hr _) _

/-- The presentation of the deck group by translations and the specified lifts. -/
def deckPresentation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)  :
    PresentedGroup (deckRelators D) ≃* Deck D :=
  MulEquiv.ofBijective (deckLift D) ⟨deckLift_injective D, deckLift_surjective D⟩

theorem deckPresentation_generators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)  :
    (∀ k, deckPresentation D (PresentedGroup.of (.inl k)) = translation D (Multiplicative.ofAdd k)) ∧
    (∀ i, deckPresentation D (PresentedGroup.of (.inr i)) = finiteLift D i) :=
  ⟨fun _ => PresentedGroup.toGroup.of (deckGenerators_relators D),
    fun _ => PresentedGroup.toGroup.of (deckGenerators_relators D)⟩

/-- The word `t_{e_1}^{c_1} ⋯ t_{e_d}^{c_d}` of a lattice vector in the coordinates of a basis. -/
def basisTranslationWord [Module.Free ℤ K] [Module.Finite ℤ K] {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (k : K) :
    FreeGroup (Fin d ⊕ Fin 2) :=
  (List.ofFn (fun j : Fin d => FreeGroup.of (.inl j) ^ (b.repr k j))).prod

/-- The finitely many relations on a basis: commutators of the translations, the `2d` conjugation
relations and the two power relations. -/
def finiteDeckRelators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) : Finset (FreeGroup (Fin d ⊕ Fin 2)) :=
  (Finset.univ.image (fun p : Fin d × Fin d => FreeGroup.of (.inl p.1) *
    FreeGroup.of (.inl p.2) * (FreeGroup.of (.inl p.1))⁻¹ * (FreeGroup.of (.inl p.2))⁻¹)) ∪
  (Finset.univ.image (fun p : Fin 2 × Fin d => FreeGroup.of (.inr p.1) *
    FreeGroup.of (.inl p.2) * (FreeGroup.of (.inr p.1))⁻¹ *
      (basisTranslationWord b (D.linear p.1 (b p.2)))⁻¹)) ∪
  (Finset.univ.image (fun i : Fin 2 => FreeGroup.of (.inr i) ^ D.order i *
    (basisTranslationWord b (D.vector i))⁻¹))

theorem hom_basisTranslationWord [Module.Free ℤ K] [Module.Finite ℤ K] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) {H : Type*} [Group H] (φ : FreeGroup (Fin d ⊕ Fin 2) →* H)
    (k : K) :
    φ (basisTranslationWord b k) =
      (List.ofFn fun j => φ (FreeGroup.of (.inl j)) ^ (b.repr k j)).prod := by
  rw [basisTranslationWord, map_list_prod, List.map_ofFn]
  congr 2
  funext j
  simp [map_zpow]

theorem ofFn_hom_zpow {H : Type*} [Group H] {d : ℕ} (φ : Multiplicative K →* H) (y : Fin d → K)
    (c : Fin d → ℤ) :
    (List.ofFn fun j => φ (Multiplicative.ofAdd (y j)) ^ c j).prod =
      φ (Multiplicative.ofAdd (∑ j, c j • y j)) := by
  have : (List.ofFn fun j => φ (Multiplicative.ofAdd (y j)) ^ c j) =
      (List.ofFn fun j => Multiplicative.ofAdd (c j • y j)).map φ := by
    rw [List.map_ofFn]
    congr 1
    funext j
    simp [ofAdd_zsmul, map_zpow]
  rw [this, ← map_list_prod, List.prod_ofFn, ofAdd_sum]

theorem ofFn_zpow_add {H : Type*} [Group H] {d : ℕ} (x : Fin d → H)
    (hx : ∀ i j, Commute (x i) (x j)) (c c' : Fin d → ℤ) :
    (List.ofFn fun j => x j ^ (c j + c' j)).prod =
      (List.ofFn fun j => x j ^ c j).prod * (List.ofFn fun j => x j ^ c' j).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun j => x j.succ) (fun i j => hx _ _) (fun j => c j.succ) (fun j => c' j.succ),
      zpow_add]
    have hc : Commute (x 0 ^ c' 0) (List.ofFn fun j => x j.succ ^ c j.succ).prod := by
      apply Commute.list_prod_right
      intro y hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      exact (hx _ _).zpow_zpow _ _
    rw [mul_assoc, mul_assoc, ← mul_assoc (x 0 ^ c' 0), hc.eq, mul_assoc]

theorem ofFn_zpow_single {H : Type*} [Group H] {d : ℕ} (x : Fin d → H) (j : Fin d) :
    (List.ofFn fun l => x l ^ (Finsupp.single j (1 : ℤ) l)).prod = x j := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    cases j using Fin.cases with
    | zero =>
      have : ∀ l : Fin d, Finsupp.single (0 : Fin (d + 1)) (1 : ℤ) l.succ = 0 := fun l =>
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero l)
      simp only [this, zpow_zero, Finsupp.single_eq_same, zpow_one]
      simp
    | succ j =>
      have : ∀ l : Fin d, Finsupp.single j.succ (1 : ℤ) l.succ = Finsupp.single j (1 : ℤ) l :=
        fun l => by simp [Finsupp.single_apply, Fin.succ_inj]
      simp only [this, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm, zpow_zero, one_mul]
      exact ih (fun l => x l.succ) j

theorem finite_relator_one [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    {d : ℕ} (b : Module.Basis (Fin d) ℤ K) {r : FreeGroup (Fin d ⊕ Fin 2)}
    (hr : r ∈ finiteDeckRelators D b) :
    PresentedGroup.mk (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))) r = 1 :=
  PresentedGroup.one_of_mem (Finset.mem_coe.2 hr)

theorem finite_commute [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) (p q : Fin d) :
    Commute (PresentedGroup.of (.inl p) :
        PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))))
      (PresentedGroup.of (.inl q)) := by
  have h := finite_relator_one D b (r := FreeGroup.of (.inl p) * FreeGroup.of (.inl q) *
    (FreeGroup.of (.inl p))⁻¹ * (FreeGroup.of (.inl q))⁻¹) (by
      simp only [finiteDeckRelators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨(p, q), rfl⟩))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

theorem finite_conjugation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) (i : Fin 2) (j : Fin d) :
    (PresentedGroup.of (.inr i) :
        PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2)))) *
      PresentedGroup.of (.inl j) * (PresentedGroup.of (.inr i))⁻¹ =
        PresentedGroup.mk _ (basisTranslationWord b (D.linear i (b j))) := by
  have h := finite_relator_one D b (r := FreeGroup.of (.inr i) * FreeGroup.of (.inl j) *
    (FreeGroup.of (.inr i))⁻¹ * (basisTranslationWord b (D.linear i (b j)))⁻¹) (by
      simp only [finiteDeckRelators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(i, j), rfl⟩))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h
  exact h

theorem finite_power [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) (i : Fin 2) :
    (PresentedGroup.of (.inr i) :
        PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2)))) ^ D.order i =
        PresentedGroup.mk _ (basisTranslationWord b (D.vector i)) := by
  have h := finite_relator_one D b (r := FreeGroup.of (.inr i) ^ D.order i *
    (basisTranslationWord b (D.vector i))⁻¹) (by
      simp only [finiteDeckRelators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨i, rfl⟩)
  rw [map_mul, map_pow, map_inv, mul_inv_eq_one] at h
  exact h

/-- The translations of the finitely presented group, a homomorphism because the basis
translations commute. -/
def finiteTranslation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) :
    Multiplicative K →* PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))) :=
  MonoidHom.mk' (fun k => PresentedGroup.mk _ (basisTranslationWord b (Multiplicative.toAdd k)))
    (fun k l => by
      rw [hom_basisTranslationWord, hom_basisTranslationWord, hom_basisTranslationWord]
      simp only [toAdd_mul, map_add, Finsupp.add_apply]
      exact ofFn_zpow_add _ (fun p q => finite_commute D b p q) _ _)

theorem finiteTranslation_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (k : K) :
    finiteTranslation D b (Multiplicative.ofAdd k) =
      (List.ofFn fun j => (PresentedGroup.of (.inl j) :
        PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2)))) ^
          (b.repr k j)).prod :=
  hom_basisTranslationWord b (PresentedGroup.mk _) k

theorem finiteTranslation_conjugation [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : FiniteAffineData K) {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (i : Fin 2) (k : K) :
    (PresentedGroup.of (.inr i) :
        PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2)))) *
      finiteTranslation D b (Multiplicative.ofAdd k) * (PresentedGroup.of (.inr i))⁻¹ =
        finiteTranslation D b (Multiplicative.ofAdd (D.linear i k)) := by
  rw [finiteTranslation_apply, ← MulAut.conj_apply, map_list_prod, List.map_ofFn]
  have e : (⇑(MulAut.conj (PresentedGroup.of (.inr i) :
        PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))))) ∘
      fun j => PresentedGroup.of (.inl j) ^ (b.repr k j)) =
      fun j => finiteTranslation D b (Multiplicative.ofAdd (D.linear i (b j))) ^ (b.repr k j) := by
    funext j
    rw [Function.comp_apply, map_zpow, MulAut.conj_apply, finite_conjugation]
    rfl
  rw [e, ofFn_hom_zpow]
  congr 2
  conv_rhs => rw [← b.sum_repr k]
  rw [map_sum]
  simp

theorem presented_basisTranslation [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : FiniteAffineData K) {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (k : K) :
    (List.ofFn fun j => (PresentedGroup.of (.inl (b j)) : PresentedGroup (deckRelators D)) ^
      (b.repr k j)).prod = PresentedGroup.of (.inl k) := by
  have := ofFn_hom_zpow (presentedTranslation D) b (b.repr k)
  rw [b.sum_repr] at this
  exact this

/-- The comparison map from the finite presentation to the full presentation. -/
def finiteToDeck [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) :
    PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))) →*
      PresentedGroup (deckRelators D) :=
  PresentedGroup.toGroup (f := Sum.elim (fun j => PresentedGroup.of (.inl (b j)))
    (fun i => PresentedGroup.of (.inr i))) (by
    intro r hr
    simp only [finiteDeckRelators, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_union, Set.mem_range] at hr
    rcases hr with ((⟨⟨p, q⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨i, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
      change presentedTranslation D (Multiplicative.ofAdd (b p)) *
        presentedTranslation D (Multiplicative.ofAdd (b q)) *
        (presentedTranslation D (Multiplicative.ofAdd (b p)))⁻¹ *
        (presentedTranslation D (Multiplicative.ofAdd (b q)))⁻¹ = 1
      have hc : ∀ a c : Multiplicative K, a * c * a⁻¹ * c⁻¹ = 1 := fun a c => by
        rw [mul_comm a c, mul_inv_cancel_right, mul_inv_cancel]
      rw [← map_inv (presentedTranslation D), ← map_inv (presentedTranslation D),
        ← map_mul (presentedTranslation D), ← map_mul (presentedTranslation D),
        ← map_mul (presentedTranslation D), hc, map_one]
    · simp only [map_mul, map_inv, hom_basisTranslationWord, FreeGroup.lift_apply_of, Sum.elim_inl,
        Sum.elim_inr, presented_basisTranslation]
      exact mul_inv_eq_one.2 (presented_conjugation D i (b j))
    · simp only [map_mul, map_inv, map_pow, hom_basisTranslationWord, FreeGroup.lift_apply_of,
        Sum.elim_inl, Sum.elim_inr, presented_basisTranslation]
      exact mul_inv_eq_one.2 (presented_power D i))

/-- The comparison map from the full presentation to the finite presentation. -/
def deckToFinite [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) :
    PresentedGroup (deckRelators D) →*
      PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))) :=
  PresentedGroup.toGroup (f := Sum.elim (fun k => finiteTranslation D b (Multiplicative.ofAdd k))
    (fun i => PresentedGroup.of (.inr i))) (by
    rintro r (⟨k, l, rfl⟩ | ⟨i, k, rfl⟩ | ⟨i, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
      rw [← map_mul, ← ofAdd_add, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      exact mul_inv_eq_one.2 (finiteTranslation_conjugation D b i k)
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      exact mul_inv_eq_one.2 (finite_power D b i))

/-- The finite and the full presentations define isomorphic groups. -/
def finiteDeckEquiv [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) :
    PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))) ≃*
      PresentedGroup (deckRelators D) :=
  MonoidHom.toMulEquiv (finiteToDeck D b) (deckToFinite D b)
    (by
      apply PresentedGroup.ext
      rintro (j | i)
      · rw [MonoidHom.comp_apply, finiteToDeck, PresentedGroup.toGroup.of, Sum.elim_inl,
          deckToFinite, PresentedGroup.toGroup.of, Sum.elim_inl, finiteTranslation_apply,
          b.repr_self, MonoidHom.id_apply]
        exact ofFn_zpow_single _ j
      · rw [MonoidHom.comp_apply, finiteToDeck, PresentedGroup.toGroup.of, Sum.elim_inr,
          deckToFinite, PresentedGroup.toGroup.of, Sum.elim_inr, MonoidHom.id_apply])
    (by
      apply PresentedGroup.ext
      rintro (k | i)
      · rw [MonoidHom.comp_apply, deckToFinite, PresentedGroup.toGroup.of, Sum.elim_inl,
          MonoidHom.id_apply]
        change FreeGroup.lift _ (basisTranslationWord b k) = _
        rw [hom_basisTranslationWord]
        simp only [FreeGroup.lift_apply_of, Sum.elim_inl]
        exact presented_basisTranslation D b k
      · rw [MonoidHom.comp_apply, deckToFinite, PresentedGroup.toGroup.of, Sum.elim_inr,
          finiteToDeck, PresentedGroup.toGroup.of, Sum.elim_inr, MonoidHom.id_apply])

/-- The finite presentation of the deck group on a basis of the lattice. -/
def finiteDeckPresentation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) : PresentedGroup (↑(finiteDeckRelators D b) : Set (FreeGroup (Fin d ⊕ Fin 2))) ≃* Deck D :=
  (finiteDeckEquiv D b).trans (deckPresentation D)

theorem finiteDeckPresentation_generators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ K) :
    (∀ j, finiteDeckPresentation D b (PresentedGroup.of (.inl j)) =
      translation D (Multiplicative.ofAdd (b j))) ∧
    (∀ i, finiteDeckPresentation D b (PresentedGroup.of (.inr i)) = finiteLift D i) := by
  constructor
  · intro j
    change deckPresentation D (finiteToDeck D b (PresentedGroup.of (.inl j))) = _
    rw [finiteToDeck, PresentedGroup.toGroup.of, Sum.elim_inl]
    exact (deckPresentation_generators D).1 (b j)
  · intro i
    change deckPresentation D (finiteToDeck D b (PresentedGroup.of (.inr i))) = _
    rw [finiteToDeck, PresentedGroup.toGroup.of, Sum.elim_inr]
    exact (deckPresentation_generators D).2 i
end
end MarkedLatticeExtension.PositiveOrder

#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData
#print axioms MarkedLatticeExtension.PositiveOrder.latticeAction
#print axioms MarkedLatticeExtension.PositiveOrder.realAction
#print axioms MarkedLatticeExtension.PositiveOrder.torusLinearAction
#print axioms MarkedLatticeExtension.PositiveOrder.affineTorusAction
#print axioms MarkedLatticeExtension.PositiveOrder.affineCocycle
#print axioms MarkedLatticeExtension.PositiveOrder.affineShift
#print axioms MarkedLatticeExtension.PositiveOrder.affine_action_formulas
#print axioms MarkedLatticeExtension.PositiveOrder.Deck
#print axioms MarkedLatticeExtension.PositiveOrder.deckGroup
#print axioms MarkedLatticeExtension.PositiveOrder.deckProjection
#print axioms MarkedLatticeExtension.PositiveOrder.translation
#print axioms MarkedLatticeExtension.PositiveOrder.finiteLift
#print axioms MarkedLatticeExtension.PositiveOrder.deckExtension
#print axioms MarkedLatticeExtension.PositiveOrder.deck_coordinate_laws
#print axioms MarkedLatticeExtension.PositiveOrder.deck_conjugation
#print axioms MarkedLatticeExtension.PositiveOrder.finiteLift_coordinates
#print axioms MarkedLatticeExtension.PositiveOrder.translation_coordinates
#print axioms MarkedLatticeExtension.PositiveOrder.deckProjection_apply
#print axioms MarkedLatticeExtension.PositiveOrder.deckExtension_maps
#print axioms MarkedLatticeExtension.PositiveOrder.deckRelators
#print axioms MarkedLatticeExtension.PositiveOrder.deckPresentation
#print axioms MarkedLatticeExtension.PositiveOrder.deckPresentation_generators
#print axioms MarkedLatticeExtension.PositiveOrder.deck_power
#print axioms MarkedLatticeExtension.PositiveOrder.liftedReducedWord
#print axioms MarkedLatticeExtension.PositiveOrder.deck_normal_form
#print axioms MarkedLatticeExtension.PositiveOrder.basisTranslationWord
#print axioms MarkedLatticeExtension.PositiveOrder.finiteDeckRelators
#print axioms MarkedLatticeExtension.PositiveOrder.finiteDeckPresentation
#print axioms MarkedLatticeExtension.PositiveOrder.finiteDeckPresentation_generators
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.mk
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.order
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.order_pos
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.linear
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.power
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.vector
#print axioms MarkedLatticeExtension.PositiveOrder.FiniteAffineData.fixed
#print axioms MarkedLatticeExtension.PositiveOrder.Deck.mk
#print axioms MarkedLatticeExtension.PositiveOrder.Deck.base
#print axioms MarkedLatticeExtension.PositiveOrder.Deck.shift
#print axioms MarkedLatticeExtension.PositiveOrder.Deck.compatible
