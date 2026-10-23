/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.RepresentationTheory.CyclicFreeProduct
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Affine lattice extensions of a free product of two cyclic groups

Let `K` be a lattice, `E = ℝ ⊗ K` and `T = E / K`. Automorphisms `A_i` of `K` with `A_i^{m_i} = 1`
and invariant vectors `v_i` define an affine action of `ℤ/m₀ * ℤ/m₁` on `T` whose generators act by
`[x] ↦ [A_i x + v_i / m_i]` (`affine_action_formulas`, `finite_affine_iterate`). The pullback of
`E → T` along the affine cocycle is the deck group `Deck D`, an extension of the free product by
`K` (`deckExtension`). It has the presentation by translations `t_k` and lifts `r_i` with
`t_k t_l = t_{k+l}`, `r_i t_k r_i⁻¹ = t_{A_i k}` and `r_i^{m_i} = t_{v_i}` (`deckPresentation`),
finite on a basis of `K` (`finiteDeckPresentation`), and a normal form `t_k · (lifted reduced word)`
(`deck_normal_form`). It acts faithfully on `H × E` whenever the free product acts faithfully on a
nonempty `H` (`deckRealization_faithful`); the base cannot be dropped
(`fibre_only_counterexample`). Changing the lifts obeys the norm law (`finite_lift_change`).
-/

@[expose] public noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The real vector space `ℝ ⊗ K` of an abelian group. -/
abbrev RealSpace (K : Type u) [AddCommGroup K] := ℝ ⊗[ℤ] K

/-- The real vector space `ℝ ⊗ K` carries its module topology. -/
instance realSpaceTopology : TopologicalSpace (RealSpace K) := moduleTopology ℝ (RealSpace K)

/-- The inclusion `k ↦ 1 ⊗ k` of `K` into `ℝ ⊗ K`. -/
def latticeInclusion : K →+ RealSpace K := (TensorProduct.mk ℤ ℝ K 1).toAddMonoidHom

/-- The real-linear extension `ℝ ⊗ K → ℝ ⊗ L` of a homomorphism `K → L`. -/
def realMap (f : K →+ L) : RealSpace K →ₗ[ℝ] RealSpace L :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℝ →ₗ[ℝ] ℝ) f.toIntLinearMap

/-- The real-linear extension `ℝ ⊗ K ≃ ℝ ⊗ L` of an isomorphism `K ≃ L`. -/
def realEquiv (f : K ≃+ L) : RealSpace K ≃ₗ[ℝ] RealSpace L :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℝ ℝ) f.toIntLinearEquiv

/-- The torus `(ℝ ⊗ K) / K`. -/
abbrev LatticeTorus (K : Type u) [AddCommGroup K] :=
  RealSpace K ⧸ (latticeInclusion (K := K)).range

/-- The projection `ℝ ⊗ K → (ℝ ⊗ K) / K`. -/
def torusMk : RealSpace K →+ LatticeTorus K :=
  QuotientAddGroup.mk' (latticeInclusion (K := K)).range

/-- Finite affine data on a lattice: two automorphisms `A_i` of finite orders dividing `m_i ≥ 2`
with invariant vectors `v_i`. -/
structure FiniteAffineData (K : Type u) [AddCommGroup K] where
  order : Fin 2 → ℕ
  order_ge_two : ∀ i, 2 ≤ order i
  linear : Fin 2 → Aut K
  power : ∀ i, linear i ^ order i = 1
  vector : Fin 2 → K
  fixed : ∀ i, linear i (vector i) = vector i

theorem realEquiv_apply_tmul (f : K ≃+ L) (r : ℝ) (k : K) :
    realEquiv f (r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] f k := by
  simp [realEquiv]

theorem realEquiv_latticeInclusion (f : K ≃+ L) (k : K) :
    realEquiv f (latticeInclusion k) = latticeInclusion (f k) :=
  realEquiv_apply_tmul f 1 k

theorem realEquiv_mul_apply (A B : Aut K) (x : RealSpace K) :
    realEquiv (A * B).toAddEquiv x = realEquiv A.toAddEquiv (realEquiv B.toAddEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realEquiv_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem realEquiv_one_apply (x : RealSpace K) :
    realEquiv (1 : Aut K).toAddEquiv x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realEquiv_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

theorem range_map_realEquiv (A : Aut K) :
    (latticeInclusion (K := K)).range.map (realEquiv A.toAddEquiv).toAddEquiv.toAddMonoidHom =
      (latticeInclusion (K := K)).range := by
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨A k, (realEquiv_latticeInclusion A.toAddEquiv k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨latticeInclusion (A.symm k), ⟨A.symm k, rfl⟩, ?_⟩
    change realEquiv A.toAddEquiv (latticeInclusion (A.symm k)) = _
    rw [realEquiv_latticeInclusion]
    simp

/-- The automorphism of the torus `(ℝ ⊗ K) / K` induced by an automorphism of `K`. -/
def torusAut (A : Aut K) : Aut (LatticeTorus K) :=
  (QuotientAddGroup.congr _ _ (realEquiv A.toAddEquiv).toAddEquiv
    (range_map_realEquiv A)).toIntLinearEquiv

theorem torusAut_mk (A : Aut K) (x : RealSpace K) :
    torusAut A (torusMk x) = torusMk (realEquiv A.toAddEquiv x) := rfl

theorem torusMk_surjective : Function.Surjective (torusMk (K := K)) :=
  QuotientAddGroup.mk'_surjective _

/-- The induced action of `Aut K` on the torus `(ℝ ⊗ K) / K`. -/
def torusAutHom : Aut K →* Aut (LatticeTorus K) where
  toFun := torusAut
  map_one' := by
    ext y
    obtain ⟨x, rfl⟩ := torusMk_surjective y
    rw [torusAut_mk, realEquiv_one_apply]
    rfl
  map_mul' A B := by
    ext y
    obtain ⟨x, rfl⟩ := torusMk_surjective y
    rw [torusAut_mk, realEquiv_mul_apply, LinearEquiv.mul_apply, torusAut_mk, torusAut_mk]

theorem realMap_apply_tmul (f : K →+ L) (r : ℝ) (k : K) :
    realMap f (r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] f k := by
  simp [realMap]

theorem latticeInclusion_apply (k : K) : latticeInclusion k = (1 : ℝ) ⊗ₜ[ℤ] k := rfl

theorem torusMk_latticeInclusion (k : K) : torusMk (latticeInclusion k) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨k, rfl⟩

/-- An element of a cyclic factor is a power of the generator. -/
theorem of_eq_cyclicGenerator_pow (m : Fin 2 → ℕ) (i : Fin 2) [NeZero (m i)]
    (a : CyclicFactors m i) :
    Monoid.CoprodI.of a = cyclicGenerator m i ^ (Multiplicative.toAdd a).val := by
  rw [cyclicGenerator, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  rfl

/-- Induction over the free product of two cyclic groups along its generators. -/
theorem cyclicFreeProduct_induction {m : Fin 2 → ℕ} (hm : ∀ i, 2 ≤ m i)
    {P : CyclicFreeProduct m → Prop} (h1 : P 1) (hgen : ∀ i, P (cyclicGenerator m i))
    (hmul : ∀ x y, P x → P y → P (x * y)) (g : CyclicFreeProduct m) : P g := by
  induction g using Monoid.CoprodI.induction_on with
  | one => exact h1
  | of i a =>
    have : NeZero (m i) := ⟨by have := hm i; omega⟩
    rw [of_eq_cyclicGenerator_pow]
    induction (Multiplicative.toAdd a).val with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih (hgen i)
  | mul x y hx hy => exact hmul x y hx hy

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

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
  have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_ge_two i; positivity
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
  induction g using cyclicFreeProduct_induction D.order_ge_two generalizing y with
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

theorem finite_affine_iterate [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) (j : ℕ)
    (x : RealSpace K) :
    (affineTorusAction D (cyclicGenerator D.order i) ^ j) (torusMk x) =
      torusMk (realEquiv (D.linear i ^ j).toAddEquiv x + (j : ℝ) • affineShift D i) ∧
    affineTorusAction D (cyclicGenerator D.order i) ^ D.order i = 1 :=
  ⟨by rw [affineTorusAction_generator]; exact affineGenerator_pow_mk D i j x,
    by rw [← map_pow, cyclicGenerator_pow, map_one]⟩

theorem latticeInclusion_injective [Module.Free ℤ K] [Module.Finite ℤ K]  :
    Function.Injective (latticeInclusion (K := K)) := by
  intro k k' h
  let b := Module.Free.chooseBasis ℤ K
  apply b.ext_elem
  intro j
  have := congrArg (fun z => TensorProduct.rid ℤ ℝ (TensorProduct.AlgebraTensorModule.map
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (b.coord j) z)) h
  simp only [latticeInclusion_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    TensorProduct.rid_tmul, LinearMap.id_apply, Module.Basis.coord_apply, zsmul_eq_mul,
    mul_one] at this
  exact_mod_cast this

theorem realMap_tmul [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K →+ L) (r : ℝ) (k : K) :
    realMap f (r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] f k := by
  simp [realMap]

theorem realEquiv_tmul [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K ≃+ L) (r : ℝ) (k : K) :
    realEquiv f (r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] f k :=
  realEquiv_apply_tmul f r k

theorem affineShift_def [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) :
    affineShift D i = (D.order i : ℝ)⁻¹ • latticeInclusion (D.vector i) := rfl

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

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

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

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
  have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_ge_two i; positivity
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
  have : NeZero (D.order a.1) := ⟨by have := D.order_ge_two a.1; omega⟩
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

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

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

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The action `(g, c)·(h, x) = (g h, A_g x + c)` of the deck group on `H × ℝ ⊗ K`. -/
@[instance_reducible]
def deckMulAction [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type u}
    (rho : CyclicFreeProduct D.order →* Equiv.Perm H) : MulAction (Deck D) (H × RealSpace K) where
  smul x p := (rho x.base p.1, realAction D x.base p.2 + x.shift)
  one_smul p := by
    change (rho 1 p.1, realAction D 1 p.2 + 0) = p
    rw [map_one, realAction_one_apply, add_zero]
    rfl
  mul_smul x y p := by
    change (rho (x.base * y.base) p.1,
        realAction D (x.base * y.base) p.2 + (x.shift + realAction D x.base y.shift)) =
      (rho x.base (rho y.base p.1), realAction D x.base (realAction D y.base p.2 + y.shift) + x.shift)
    rw [map_mul, Equiv.Perm.mul_apply, realAction_mul_apply, map_add]
    congr 1
    abel

/-- The realization of the deck group as transformations of `H × ℝ ⊗ K`. -/
def deckRealization [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type u}
    (rho : CyclicFreeProduct D.order →* Equiv.Perm H) :
    Deck D →* Equiv.Perm (H × RealSpace K) :=
  @MulAction.toPermHom (Deck D) (H × RealSpace K) _ (deckMulAction D rho)

theorem deckRealization_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type u}
    (rho : CyclicFreeProduct D.order →* Equiv.Perm H) (x : Deck D) (p : H × RealSpace K) :
    deckRealization D rho x p = (rho x.base p.1,realAction D x.base p.2 + x.shift) := rfl

theorem deckRealization_faithful [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type u} [Nonempty H]
    (rho : CyclicFreeProduct D.order →* Equiv.Perm H) (h : Function.Injective rho) :
    Function.Injective (deckRealization D rho) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨h0⟩ := ‹Nonempty H›
  have e : ∀ p, deckRealization D rho x p = p := fun p => by rw [hx]; rfl
  have hb : x.base = 1 := h (by
    ext y
    have := congrArg Prod.fst (e (y, 0))
    rw [deckRealization_apply] at this
    rw [map_one]
    exact this)
  have hs : x.shift = 0 := by
    have := congrArg Prod.snd (e (h0, 0))
    rw [deckRealization_apply, map_zero, zero_add] at this
    exact this
  exact deck_ext hb hs

theorem deckRealization_range [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)  {H : Type u}
    (rho : CyclicFreeProduct D.order →* Equiv.Perm H) :
    (deckRealization D rho).range = Subgroup.closure
      (Set.range (fun k : K => deckRealization D rho (translation D (Multiplicative.ofAdd k))) ∪
       Set.range (fun i => deckRealization D rho (finiteLift D i))) := by
  have htop : (⊤ : Subgroup (Deck D)) = Subgroup.closure
      (Set.range (fun k : K => translation D (Multiplicative.ofAdd k)) ∪ Set.range (finiteLift D)) := by
    rw [eq_comm, eq_top_iff]
    intro x _
    obtain ⟨k, w, rfl⟩ := deck_normal_form_exists D x
    refine mul_mem (Subgroup.subset_closure (Set.mem_union_left _ ⟨k, rfl⟩)) (Subgroup.list_prod_mem _ ?_)
    simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    exact pow_mem (Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_range_self a.1))) _
  rw [MonoidHom.range_eq_map, htop, MonoidHom.map_closure, Set.image_union, ← Set.range_comp,
    ← Set.range_comp]
  rfl

theorem fibre_only_counterexample (D : FiniteAffineData ℤ)
    (hlin : ∀ i, D.linear i = 1) (hv : ∀ i, D.vector i = 0) :
    ∃ x : Deck D, x ≠ 1 ∧
      deckRealization D (1 : CyclicFreeProduct D.order →* Equiv.Perm PUnit) x = 1 := by
  refine ⟨finiteLift D 0, ?_, ?_⟩
  · intro h
    have hb : cyclicGenerator D.order 0 = 1 := congrArg Deck.base h
    rw [cyclicGenerator] at hb
    have h1 := Monoid.CoprodI.of_injective (M := CyclicFactors D.order) 0
      (hb.trans (map_one Monoid.CoprodI.of).symm)
    have h2 : ((1 : ℕ) : ZMod (D.order 0)) = 0 := by exact_mod_cast h1
    have h3 := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 (D.order 0)).1 h2)
    have := D.order_ge_two 0
    omega
  · refine Equiv.ext fun p => Prod.ext (Subsingleton.elim _ _) ?_
    change realAction D (cyclicGenerator D.order 0) p.2 + affineShift D 0 = p.2
    rw [realAction_generator, hlin, realEquiv_one_apply, affineShift, hv, map_zero, smul_zero,
      add_zero]

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem norm_change [Module.Free ℤ K] [Module.Finite ℤ K] {J : Type u} [Group J] (t : Multiplicative K →* J)
    (r : J) (A : Aut K) (hconj : ∀ k, r * t (Multiplicative.ofAdd k) * r⁻¹ =
      t (Multiplicative.ofAdd (A k))) (k : K) (j : ℕ) :
    (t (Multiplicative.ofAdd k) * r) ^ j =
      t (Multiplicative.ofAdd (norm A j k)) * r ^ j := by
  have hr : ∀ k, r * t (Multiplicative.ofAdd k) = t (Multiplicative.ofAdd (A k)) * r := fun k => by
    rw [← hconj k, inv_mul_cancel_right]
  have hc : ∀ (j : ℕ) (k : K), r ^ j * t (Multiplicative.ofAdd k) =
      t (Multiplicative.ofAdd ((A ^ j) k)) * r ^ j := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      rw [pow_succ, mul_assoc, hr, ← mul_assoc, ih, mul_assoc, pow_succ, LinearEquiv.mul_apply]
  induction j with
  | zero => simp [norm]
  | succ j ih =>
    calc (t (Multiplicative.ofAdd k) * r) ^ (j + 1)
        = t (Multiplicative.ofAdd (norm A j k)) * (r ^ j * t (Multiplicative.ofAdd k)) * r := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = t (Multiplicative.ofAdd (norm A j k + (A ^ j) k)) * r ^ (j + 1) := by
          rw [hc, ofAdd_add, map_mul, pow_succ]; simp only [mul_assoc]
      _ = t (Multiplicative.ofAdd (norm A (j + 1) k)) * r ^ (j + 1) := by
          rw [norm_apply, norm_apply, Finset.sum_range_succ]

theorem finite_lift_change [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) (k l : K) :
    (translation D (Multiplicative.ofAdd k) * finiteLift D i) ^ D.order i =
      translation D (Multiplicative.ofAdd (D.vector i + norm (D.linear i) (D.order i) k)) ∧
    translation D (Multiplicative.ofAdd l) * (translation D (Multiplicative.ofAdd k) * finiteLift D i) =
      translation D (Multiplicative.ofAdd (k+l)) * finiteLift D i := by
  constructor
  · rw [norm_change (translation D) (finiteLift D i) (D.linear i) (fun k => by
      rw [deck_conjugation, (finiteLift_coordinates D i).1, latticeAction_generator]) k (D.order i),
      deck_power, ← map_mul, ← ofAdd_add, add_comm]
  · rw [← mul_assoc, ← map_mul, ← ofAdd_add, add_comm l k]

end MarkedLatticeExtension
