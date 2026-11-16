/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Center.Native.LatticeTable

/-!
# The exterior-power lattice table in degrees two and three (paper Lemma 4.3, `b = 2, 3`)

The fibre cohomology `H^b(T⁴; ℤ) = ∧^b V` carries the exterior powers of the monodromies.  In
the ordered bases

  `(γu, γw, γδ, uw, uδ, wδ)` of `∧² V`,   `(γuw, γuδ, γwδ, uwδ)` of `∧³ V`,

the induced matrices `∧² T_i` (`wedge2 T_i`, the `2 × 2` minors) and `∧³ T_i` (`wedge3 T_i`,
the `3 × 3` minors) are computed by `decide`, and the paper's table follows by integer linear
algebra:

* invariants: `(∧² V)^G = ℤ q` with `q = uw + 6 γδ`, `(∧³ V)^G = ℤ (γuw)`;
* coinvariants in degree two: the functional `φ(z) = z_{γδ} + 6 z_{uw}` kills
  `(∧²T₁ - I)∧²V + (∧²T₂ - I)∧²V`, and its kernel is exactly that sum (explicit witnesses), so
  `(∧² V)_G = ℤ [γδ]` with `[uw] = 6 [γδ]` and `[q] = 12 [γδ]` (paper (4.6)–(4.7)).

The cusp monodromy `∧² T₀` is recorded as well (`wedge2_T₀`), with the rank statement
`(∧²V)^{T₀}` of rank 4 enters the cusp specialization.
-/

namespace Center.Native

/-- The index pairs of the basis of `∧² V`. -/
def pairIndex : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The second exterior power of a `4 × 4` matrix in the basis `(γu, γw, γδ, uw, uδ, wδ)`. -/
def wedge2 (T : M4) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun a b =>
    T (pairIndex a).1 (pairIndex b).1 * T (pairIndex a).2 (pairIndex b).2 -
      T (pairIndex a).1 (pairIndex b).2 * T (pairIndex a).2 (pairIndex b).1

/-- The index triples of the basis of `∧³ V`. -/
def tripleIndex : Fin 4 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

/-- The third exterior power of a `4 × 4` matrix in the basis `(γuw, γuδ, γwδ, uwδ)`. -/
def wedge3 (T : M4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b =>
    let (i, j, k) := tripleIndex a
    let (l, m, n) := tripleIndex b
    T i l * (T j m * T k n - T j n * T k m) - T i m * (T j l * T k n - T j n * T k l) +
      T i n * (T j l * T k m - T j m * T k l)

/-! ## The explicit matrices -/

theorem wedge2_T₁ : wedge2 T₁ =
    !![-1,  1,  1, -6,  2, -8;
       -1,  0,  1, -6,  2, -6;
        0,  0,  1,  0,  0, -6;
        0,  0,  0,  1,  0,  1;
        0,  0,  0,  0, -1,  1;
        0,  0,  0,  0, -1,  0] := by decide

theorem wedge2_T₂ : wedge2 T₂ =
    !![ 0, -1,  1, -6,  6, -3;
        1,  0,  0,  0,  3,  0;
        0,  0,  1,  0,  6,  0;
        0,  0,  0,  1, -1,  0;
        0,  0,  0,  0,  0, -1;
        0,  0,  0,  0,  1,  0] := by decide

theorem wedge2_T₀ : wedge2 T₀ =
    !![ 1, -1,  0,  0, -1,  1;
        0,  1,  0,  0,  0, -1;
        0,  0,  1,  0,  0,  0;
        0,  0,  0,  1,  0,  0;
        0,  0,  0,  0,  1, -1;
        0,  0,  0,  0,  0,  1] := by decide

theorem wedge3_T₁ : wedge3 T₁ =
    !![1,  0, 1,  2;
       0, -1, 1, -6;
       0, -1, 0, -6;
       0,  0, 0,  1] := by decide

theorem wedge3_T₂ : wedge3 T₂ =
    !![1, -1,  0, -3;
       0,  0, -1, -6;
       0,  1,  0,  0;
       0,  0,  0,  1] := by decide

/-- The exterior powers of the generators are multiplicative on the group they generate
(a special case of Cauchy–Binet, checked on the generators). -/
theorem wedge2_T₁_mul_T₂ : wedge2 (T₁ * T₂) = wedge2 T₁ * wedge2 T₂ := by decide

theorem wedge2_T₁_pow_three : wedge2 T₁ ^ 3 = 1 := by rw [wedge2_T₁]; decide

theorem wedge2_T₂_pow_four : wedge2 T₂ ^ 4 = 1 := by rw [wedge2_T₂]; decide

/-! ## Explicit actions -/

/-- The class `q = uw + 6 γδ` (paper (2.8)). -/
def q : Fin 6 → ℤ := ![0, 0, 6, 1, 0, 0]

/-- The class `γ ∧ u ∧ w`. -/
def γuw : Fin 4 → ℤ := ![1, 0, 0, 0]

theorem wedge2_T₁_sub_one_mulVec (y : Fin 6 → ℤ) :
    (wedge2 T₁ - 1).mulVec y =
      ![-2 * y 0 + y 1 + y 2 - 6 * y 3 + 2 * y 4 - 8 * y 5,
        -y 0 - y 1 + y 2 - 6 * y 3 + 2 * y 4 - 6 * y 5,
        -6 * y 5, y 5, -2 * y 4 + y 5, -y 4 - y 5] := by
  rw [wedge2_T₁, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

theorem wedge2_T₂_sub_one_mulVec (y : Fin 6 → ℤ) :
    (wedge2 T₂ - 1).mulVec y =
      ![-y 0 - y 1 + y 2 - 6 * y 3 + 6 * y 4 - 3 * y 5,
        y 0 - y 1 + 3 * y 4, 6 * y 4, -y 4, -y 4 - y 5, y 4 - y 5] := by
  rw [wedge2_T₂, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

theorem wedge3_T₁_sub_one_mulVec (y : Fin 4 → ℤ) :
    (wedge3 T₁ - 1).mulVec y =
      ![y 2 + 2 * y 3, -2 * y 1 + y 2 - 6 * y 3, -y 1 - y 2 - 6 * y 3, 0] := by
  rw [wedge3_T₁, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

theorem wedge3_T₂_sub_one_mulVec (y : Fin 4 → ℤ) :
    (wedge3 T₂ - 1).mulVec y =
      ![-y 1 - 3 * y 3, -y 1 - y 2 - 6 * y 3, y 1 - y 2, 0] := by
  rw [wedge3_T₂, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-! ## Invariants -/

/-- `(∧² V)^{⟨T₁, T₂⟩} = ℤ q` (Lemma 4.3, `b = 2`). -/
theorem wedge2_invariant_iff (z : Fin 6 → ℤ) :
    ((wedge2 T₁ - 1).mulVec z = 0 ∧ (wedge2 T₂ - 1).mulVec z = 0) ↔ ∃ a : ℤ, z = a • q := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [wedge2_T₁_sub_one_mulVec] at h₁
    rw [wedge2_T₂_sub_one_mulVec] at h₂
    have a0 := congrFun h₁ 0; have a1 := congrFun h₁ 1; have a3 := congrFun h₁ 3
    have a4 := congrFun h₁ 4
    have b1 := congrFun h₂ 1; have b3 := congrFun h₂ 3
    simp at a0 a1 a3 a4 b1 b3
    refine ⟨z 3, ?_⟩
    funext i
    fin_cases i <;> simp [q] <;> omega
  · rintro ⟨a, rfl⟩
    constructor
    · rw [wedge2_T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp [q] <;> ring
    · rw [wedge2_T₂_sub_one_mulVec]; funext i; fin_cases i <;> simp [q] <;> ring

/-- `(∧³ V)^{⟨T₁, T₂⟩} = ℤ (γ ∧ u ∧ w)` (Lemma 4.3, `b = 3`). -/
theorem wedge3_invariant_iff (z : Fin 4 → ℤ) :
    ((wedge3 T₁ - 1).mulVec z = 0 ∧ (wedge3 T₂ - 1).mulVec z = 0) ↔ ∃ a : ℤ, z = a • γuw := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [wedge3_T₁_sub_one_mulVec] at h₁
    rw [wedge3_T₂_sub_one_mulVec] at h₂
    have a0 := congrFun h₁ 0
    have b0 := congrFun h₂ 0; have b2 := congrFun h₂ 2
    simp at a0 b0 b2
    refine ⟨z 0, ?_⟩
    funext i
    fin_cases i <;> simp [γuw] <;> omega
  · rintro ⟨a, rfl⟩
    constructor
    · rw [wedge3_T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp [γuw]
    · rw [wedge3_T₂_sub_one_mulVec]; funext i; fin_cases i <;> simp [γuw]

/-! ## Coinvariants in degree two -/

/-- The coinvariant functional `φ(z) = z_{γδ} + 6 z_{uw}` on `∧² V`. -/
def coinvariantFunctional (z : Fin 6 → ℤ) : ℤ := z 2 + 6 * z 3

/-- The relations defining `(∧² V)_G`. -/
def Wedge2CoinvariantRelation (z : Fin 6 → ℤ) : Prop :=
  ∃ y₁ y₂ : Fin 6 → ℤ, (wedge2 T₁ - 1).mulVec y₁ + (wedge2 T₂ - 1).mulVec y₂ = z

/-- `φ` kills every relation. -/
theorem Wedge2CoinvariantRelation.functional_eq_zero {z : Fin 6 → ℤ}
    (h : Wedge2CoinvariantRelation z) : coinvariantFunctional z = 0 := by
  obtain ⟨y₁, y₂, rfl⟩ := h
  rw [wedge2_T₁_sub_one_mulVec, wedge2_T₂_sub_one_mulVec]
  simp [coinvariantFunctional]
  ring

/-- The relations are exactly the kernel of `φ` (Lemma 4.3, coinvariants in degree two):
`(∧²T₁ - I)∧²V + (∧²T₂ - I)∧²V = ⟨γu, γw, uδ, wδ, uw - 6γδ⟩`.  The witnesses are explicit
integer combinations of the columns of `∧²T₁ - I` and `∧²T₂ - I`. -/
theorem mem_wedge2CoinvariantRelations_iff (z : Fin 6 → ℤ) :
    Wedge2CoinvariantRelation z ↔ coinvariantFunctional z = 0 := by
  refine ⟨Wedge2CoinvariantRelation.functional_eq_zero, fun h => ?_⟩
  simp only [coinvariantFunctional] at h
  refine ⟨![z 1 - 3 * z 4 + z 3, -3 * z 3, 2 * z 1 - z 4 - 2 * z 5, 0, -z 4 + z 5 + 2 * z 3, z 3],
    ![0, 0, z 0, z 5, 0, z 4 - 2 * z 5 - 3 * z 3], ?_⟩
  rw [wedge2_T₁_sub_one_mulVec, wedge2_T₂_sub_one_mulVec]
  funext i
  fin_cases i <;> simp <;> omega

/-- `[q] = 12 [γδ]`: the functional takes the value `12` on `q` (paper (4.7)). -/
theorem coinvariantFunctional_q : coinvariantFunctional q = 12 := by decide

/-- `[uw] = 6 [γδ]` (paper (4.7)). -/
theorem coinvariantFunctional_uw : coinvariantFunctional ![0, 0, 0, 1, 0, 0] = 6 := by decide

/-- `[γδ]` is the generator: the functional takes the value `1` on it. -/
theorem coinvariantFunctional_γδ : coinvariantFunctional ![0, 0, 1, 0, 0, 0] = 1 := by decide

end Center.Native

/-! ## Invariant and coinvariant coordinates (textbook P015)

The lattice computations above, packaged as coordinates on the invariant subgroups and the
coinvariant quotients of `G = ⟨T₁, T₂⟩` acting on `∧ᵇ V`:
`V^G = ℤ γ`, `(∧² V)^G = ℤ q`, `(∧³ V)^G = ℤ γuw`, `V_G = ℤ [δ]` and `(∧² V)_G = ℤ [γδ]`. -/

namespace Center.Native.ForwardLattice

open Center.Native

/-- The invariants `V^G` of `G = ⟨T₁, T₂⟩` on `V`. -/
abbrev oneInvariants : Type :=
  {x : V // (T₁).mulVec x = x ∧ (T₂).mulVec x = x}

/-- Every invariant of `V` is a multiple of `γ`, namely its `γ`-coefficient times `γ`. -/
theorem oneCoefficient_inverse (x : oneInvariants) :
    x.val = (x.val 0) • vγ := by
  obtain ⟨a, ha⟩ := (invariant_iff x.val).1 x.property
  rw [ha]
  simp [vγ]

/-- The `γ`-coefficient identifies `V^G` with `ℤ`. -/
theorem oneCoefficient_bijective :
    Function.Bijective (fun x : oneInvariants => x.val 0) := by
  refine ⟨fun x y h => Subtype.ext ?_, fun n => ?_⟩
  · rw [oneCoefficient_inverse x, oneCoefficient_inverse y]
    exact congrArg (· • vγ) h
  · exact ⟨⟨n • vγ, (invariant_iff _).2 ⟨n, rfl⟩⟩, by simp [vγ]⟩

/-- Invariance under `M` as the vanishing of `(M - 1) z`. -/
private theorem mulVec_eq_self_iff {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (z : n → ℤ) : M.mulVec z = z ↔ (M - 1).mulVec z = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- The invariants `(∧² V)^G`. -/
abbrev twoInvariants : Type :=
  {x : Fin 6 → ℤ // (wedge2 T₁).mulVec x = x ∧ (wedge2 T₂).mulVec x = x}

/-- Every invariant of `∧² V` is its `uw`-coefficient times `q = uw + 6 γδ`. -/
theorem twoCoefficient_inverse (x : twoInvariants) :
    x.val = (x.val 3) • q := by
  obtain ⟨a, ha⟩ := (wedge2_invariant_iff x.val).1
    ⟨(mulVec_eq_self_iff _ _).1 x.property.1, (mulVec_eq_self_iff _ _).1 x.property.2⟩
  rw [ha]
  simp [q]

/-- The `uw`-coefficient identifies `(∧² V)^G` with `ℤ`. -/
theorem twoCoefficient_bijective :
    Function.Bijective (fun x : twoInvariants => x.val 3) := by
  refine ⟨fun x y h => Subtype.ext ?_, fun n => ?_⟩
  · rw [twoCoefficient_inverse x, twoCoefficient_inverse y]
    exact congrArg (· • q) h
  · obtain ⟨h₁, h₂⟩ := (wedge2_invariant_iff (n • q)).2 ⟨n, rfl⟩
    exact ⟨⟨n • q, (mulVec_eq_self_iff _ _).2 h₁, (mulVec_eq_self_iff _ _).2 h₂⟩, by simp [q]⟩

/-- The invariants `(∧³ V)^G`. -/
abbrev threeInvariants : Type :=
  {x : Fin 4 → ℤ // (wedge3 T₁).mulVec x = x ∧ (wedge3 T₂).mulVec x = x}

/-- Every invariant of `∧³ V` is its `γuw`-coefficient times `γuw`. -/
theorem threeCoefficient_inverse (x : threeInvariants) :
    x.val = (x.val 0) • γuw := by
  obtain ⟨a, ha⟩ := (wedge3_invariant_iff x.val).1
    ⟨(mulVec_eq_self_iff _ _).1 x.property.1, (mulVec_eq_self_iff _ _).1 x.property.2⟩
  rw [ha]
  simp [γuw]

/-- The `γuw`-coefficient identifies `(∧³ V)^G` with `ℤ`. -/
theorem threeCoefficient_bijective :
    Function.Bijective (fun x : threeInvariants => x.val 0) := by
  refine ⟨fun x y h => Subtype.ext ?_, fun n => ?_⟩
  · rw [threeCoefficient_inverse x, threeCoefficient_inverse y]
    exact congrArg (· • γuw) h
  · obtain ⟨h₁, h₂⟩ := (wedge3_invariant_iff (n • γuw)).2 ⟨n, rfl⟩
    exact ⟨⟨n • γuw, (mulVec_eq_self_iff _ _).2 h₁, (mulVec_eq_self_iff _ _).2 h₂⟩,
      by simp [γuw]⟩

/-- The relations `(T₁ - I) V + (T₂ - I) V` defining the coinvariants `V_G`. -/
def oneCoinvariantRelations : AddSubgroup V :=
  { carrier := {x | CoinvariantRelation x}
    zero_mem' := by exact ⟨0, 0, by simp⟩
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, mem_coinvariantRelations_iff] at ha hb ⊢
      simp [ha, hb]
    neg_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq, mem_coinvariantRelations_iff] at ha ⊢
      simp [ha] }

/-- The relations `(∧²T₁ - I) ∧² V + (∧²T₂ - I) ∧² V` defining the coinvariants `(∧² V)_G`. -/
def twoCoinvariantRelations : AddSubgroup (Fin 6 → ℤ) :=
  { carrier := {x | Wedge2CoinvariantRelation x}
    zero_mem' := by exact ⟨0, 0, by simp⟩
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, mem_wedge2CoinvariantRelations_iff,
        coinvariantFunctional] at ha hb ⊢
      simp only [Pi.add_apply]
      omega
    neg_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq, mem_wedge2CoinvariantRelations_iff,
        coinvariantFunctional] at ha ⊢
      simp only [Pi.neg_apply]
      omega }

/-- The `δ`-coordinate `V → ℤ` as an additive map. -/
private def deltaCoordinate : V →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 4 => ℤ) 3

private theorem oneCoinvariantRelations_eq_ker : oneCoinvariantRelations = deltaCoordinate.ker := by
  ext x
  exact mem_coinvariantRelations_iff x

private theorem deltaCoordinate_surjective : Function.Surjective deltaCoordinate :=
  fun n => ⟨n • vδ, by simp [deltaCoordinate, vδ]⟩

/-- `V_G = ℤ`, by the `δ`-coordinate. -/
noncomputable def oneCoinvariantEquiv : (V) ⧸ oneCoinvariantRelations ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq oneCoinvariantRelations_eq_ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective deltaCoordinate deltaCoordinate_surjective)

/-- The coinvariant class of `x` has coordinate `x_δ`. -/
theorem oneCoinvariantEquiv_mk (x : V) :
    oneCoinvariantEquiv (QuotientAddGroup.mk x) = x 3 :=
  rfl

/-- The coordinate `n` is the class of `n δ`. -/
theorem oneCoinvariantEquiv_symm (n : ℤ) :
    oneCoinvariantEquiv.symm n = QuotientAddGroup.mk (n • (vδ : V)) := by
  rw [AddEquiv.symm_apply_eq, oneCoinvariantEquiv_mk]
  simp [vδ]

/-- The coinvariant functional `φ(z) = z_{γδ} + 6 z_{uw}` as an additive map. -/
private def coinvariantFunctionalHom : (Fin 6 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' coinvariantFunctional fun a b => by
    simp only [coinvariantFunctional, Pi.add_apply]
    ring

private theorem twoCoinvariantRelations_eq_ker :
    twoCoinvariantRelations = coinvariantFunctionalHom.ker := by
  ext x
  exact mem_wedge2CoinvariantRelations_iff x

private theorem coinvariantFunctionalHom_surjective :
    Function.Surjective coinvariantFunctionalHom :=
  fun n => ⟨n • ![0, 0, 1, 0, 0, 0], by
    simp [coinvariantFunctionalHom, coinvariantFunctional]⟩

/-- `(∧² V)_G = ℤ`, by the coinvariant functional `φ`. -/
noncomputable def twoCoinvariantEquiv : (Fin 6 → ℤ) ⧸ twoCoinvariantRelations ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq twoCoinvariantRelations_eq_ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective coinvariantFunctionalHom
      coinvariantFunctionalHom_surjective)

/-- The coinvariant class of `x` has coordinate `φ(x)`. -/
theorem twoCoinvariantEquiv_mk (x : Fin 6 → ℤ) :
    twoCoinvariantEquiv (QuotientAddGroup.mk x) = coinvariantFunctional x :=
  rfl

/-- The coordinate `n` is the class of `n γδ`. -/
theorem twoCoinvariantEquiv_symm (n : ℤ) :
    twoCoinvariantEquiv.symm n = QuotientAddGroup.mk (n • (![0, 0, 1, 0, 0, 0] : Fin 6 → ℤ)) := by
  rw [AddEquiv.symm_apply_eq, twoCoinvariantEquiv_mk]
  simp [coinvariantFunctional]

/-- The relations `(det T₁ - 1) ℤ + (det T₂ - 1) ℤ` defining the coinvariants of the volume
line `∧⁴ V = ℤ`, on which `T_i` acts by its determinant. -/
def volumeRelations : AddSubgroup ℤ :=
  AddSubgroup.closure {z | ∃ a b : ℤ, z = (T₁.det - 1) * a + (T₂.det - 1) * b}

/-- The volume relations vanish: both monodromies have determinant one. -/
theorem volumeRelations_eq_bot : volumeRelations = ⊥ := by
  have h₁ : T₁.det = 1 := by decide
  have h₂ : T₂.det = 1 := by decide
  rw [volumeRelations, AddSubgroup.closure_eq_bot_iff]
  rintro z ⟨a, b, rfl⟩
  simp [h₁, h₂]

/-- The volume coinvariants are `ℤ`: both monodromies have determinant one. -/
noncomputable def volumeCoinvariantEquiv : ℤ ⧸ volumeRelations ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq volumeRelations_eq_bot).trans
    (QuotientAddGroup.quotientBot)

/-- The class of `n` has coordinate `n`. -/
theorem volumeCoinvariantEquiv_mk (n : ℤ) :
    volumeCoinvariantEquiv (QuotientAddGroup.mk n) = n :=
  rfl

/-- The coordinate `n` is the class of `n`. -/
theorem volumeCoinvariantEquiv_symm (n : ℤ) :
    volumeCoinvariantEquiv.symm n = QuotientAddGroup.mk n := by
  rw [AddEquiv.symm_apply_eq, volumeCoinvariantEquiv_mk]

/-! ## The parabolic numerators and denominators (textbook P020, P021)

For the middle column, `A_b = (T₁ - I) M ∩ (T₀ - I) M` and `D_b = (T₁ - I) M^{T₂}` on
`M = V` and `M = ∧² V`; both are the same line, `ℤ (2γ - u)` resp. `ℤ γu`, with the explicit
integral preimages of P020 and P021. -/

/-- The action of `T₀ - I` on `V`. -/
private theorem T₀_sub_one_mulVec (y : V) :
    (T₀ - 1).mulVec y = ![y 3, -y 2, 0, 0] := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [T₀, dotProduct, Fin.sum_univ_succ]

/-- The action of `∧² T₀ - I` on `∧² V`. -/
private theorem wedge2_T₀_sub_one_mulVec (y : Fin 6 → ℤ) :
    (wedge2 T₀ - 1).mulVec y = ![-y 1 - y 4 + y 5, -y 5, 0, 0, -y 5, 0] := by
  rw [wedge2_T₀, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i
  all_goals (simp [dotProduct, Fin.sum_univ_succ]; try ring)

/-- `A₁ = (T₁ - I) V ∩ (T₀ - I) V = ℤ (2γ - u)` (textbook P020). -/
theorem oneParabolic_numerator (x : Fin 4 → ℤ) :
    ((∃ y, x = (T₁ - 1).mulVec y) ∧ (∃ z, x = (T₀ - 1).mulVec z)) ↔
      ∃ k : ℤ, x = k • (![2, -1, 0, 0] : Fin 4 → ℤ) := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    rw [T₁_sub_one_mulVec] at hy
    rw [T₀_sub_one_mulVec] at hz
    have a0 := congrFun hy 0; have a1 := congrFun hy 1; have a2 := congrFun hy 2
    have b2 := congrFun hz 2; have b3 := congrFun hz 3; have a3 := congrFun hy 3
    simp at a0 a1 a2 a3 b2 b3
    refine ⟨-x 1, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    refine ⟨⟨![0, k, 0, k], ?_⟩, ⟨![0, 0, k, 2 * k], ?_⟩⟩
    · rw [T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp <;> ring
    · rw [T₀_sub_one_mulVec]; funext i; fin_cases i <;> simp; ring

/-- `D₁ = (T₁ - I) V^{T₂} = ℤ (2γ - u)`: the `T₂`-invariant `η₂ = u + w + 2δ` has
`(T₁ - I) η₂ = -(2γ - u)` (textbook P020). -/
theorem oneParabolic_denominator (x : Fin 4 → ℤ) :
    (∃ y, (T₂).mulVec y = y ∧ x = (T₁ - 1).mulVec y) ↔
      ∃ k : ℤ, x = k • (![2, -1, 0, 0] : Fin 4 → ℤ) := by
  constructor
  · rintro ⟨y, hfix, hy⟩
    rw [T₂_mulVec] at hfix
    rw [T₁_sub_one_mulVec] at hy
    have c1 := congrFun hfix 1; have c2 := congrFun hfix 2; have c0 := congrFun hfix 0
    have a0 := congrFun hy 0; have a1 := congrFun hy 1; have a2 := congrFun hy 2
    have a3 := congrFun hy 3
    simp at c0 c1 c2 a0 a1 a2 a3
    refine ⟨-y 1, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    refine ⟨![0, -k, -k, -2 * k], ?_, ?_⟩
    · rw [T₂_mulVec]; funext i; fin_cases i <;> simp <;> ring
    · rw [T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp <;> ring

/-- `A₂ = (∧²T₁ - I) ∧²V ∩ (∧²T₀ - I) ∧²V = ℤ γu` (textbook P021). -/
theorem twoParabolic_numerator (x : Fin 6 → ℤ) :
    ((∃ y, x = (wedge2 T₁ - 1).mulVec y) ∧ (∃ z, x = (wedge2 T₀ - 1).mulVec z)) ↔
      ∃ k : ℤ, x = k • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℤ) := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    rw [wedge2_T₁_sub_one_mulVec] at hy
    rw [wedge2_T₀_sub_one_mulVec] at hz
    have a1 := congrFun hy 1; have a2 := congrFun hy 2; have a3 := congrFun hy 3
    have a4 := congrFun hy 4; have a5 := congrFun hy 5
    have b1 := congrFun hz 1; have b2 := congrFun hz 2; have b3 := congrFun hz 3
    have b4 := congrFun hz 4; have b5 := congrFun hz 5
    simp at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    refine ⟨⟨![-k, 0, -k, 0, 0, 0], ?_⟩, ⟨![0, -k, 0, 0, 0, 0], ?_⟩⟩
    · rw [wedge2_T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp; ring
    · rw [wedge2_T₀_sub_one_mulVec]; funext i; fin_cases i <;> simp

/-- `D₂ = (∧²T₁ - I) (∧²V)^{∧²T₂} = ℤ γu`: the `∧²T₂`-invariant `γ η₂` has
`(∧²T₁ - I)(γ η₂) = γu` (textbook P021). -/
theorem twoParabolic_denominator (x : Fin 6 → ℤ) :
    (∃ y, (wedge2 T₂).mulVec y = y ∧ x = (wedge2 T₁ - 1).mulVec y) ↔
      ∃ k : ℤ, x = k • (![1, 0, 0, 0, 0, 0] : Fin 6 → ℤ) := by
  constructor
  · rintro ⟨y, hfix, hy⟩
    have hfix' : (wedge2 T₂ - 1).mulVec y = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
    rw [wedge2_T₂_sub_one_mulVec] at hfix'
    rw [wedge2_T₁_sub_one_mulVec] at hy
    have c0 := congrFun hfix' 0; have c1 := congrFun hfix' 1; have c2 := congrFun hfix' 2
    have c4 := congrFun hfix' 4
    have a0 := congrFun hy 0; have a1 := congrFun hy 1; have a2 := congrFun hy 2
    have a3 := congrFun hy 3; have a4 := congrFun hy 4; have a5 := congrFun hy 5
    simp at c0 c1 c2 c4 a0 a1 a2 a3 a4 a5
    refine ⟨y 0, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    refine ⟨![k, k, 2 * k, 0, 0, 0], ?_, ?_⟩
    · have h : (wedge2 T₂ - 1).mulVec ![k, k, 2 * k, 0, 0, 0] = 0 := by
        rw [wedge2_T₂_sub_one_mulVec]; funext i; fin_cases i <;> simp; ring
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    · rw [wedge2_T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp; ring

end Center.Native.ForwardLattice
