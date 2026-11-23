/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib
public import Lib.AlgebraicTopology.SingularCochains.CapProduct.Relative
public import Lib.AlgebraicTopology.SingularCochains.Generators

/-!
# The cup product on singular cohomology

The cup product `H^k(X; ℤ) × H^l(X; ℤ) → H^m(X; ℤ)`, `k + l = m`, descended from the chain-level
`cupChain` of M3 through the Leibniz formula `δ(φ ∪ ψ) = δφ ∪ ψ + (-1)^k φ ∪ δψ`
(Hatcher §3.2): the cup of two cocycles is a cocycle, and it changes by a coboundary when either
factor does.  The cochains of `Lib`'s dual complex (`(complex X ℤ).X k`, additive maps) and the
linear cochains `Cochain X k` of M3 are identified by `toCochain`/`ofCochain`.

## Main definitions and results

* `SingularCapProduct.toCochain`, `ofCochain`, `toCochain_d`.
* `SingularCapProduct.cupCocycle`, `SingularCapProduct.cupProduct X k l m h :
    SingularCohomology X k →+ (SingularCohomology X l →+ SingularCohomology X m)`.
* `SingularCapProduct.cupProduct_cocycleClass` (the value on representatives).
* `AlgebraicTopology.SingularCochains.cup`: the front/back cup product
  `(u ⌣ v)(σ) = u(σ|[0, …, b]) v(σ|[b, …, b + d])` of additive integral cochains, natural under
  pullback, with `cohomologyCup` the induced bilinear map on `integralCohomology`; both agree with
  the linear-cochain cup product above (`cup_eq_library`, `cohomologyCup_eq_library`).
* `SingularIntegralCohomology.Coh X n = Hⁿ(X; ℤ)` and its bilinear cup product
  `SingularIntegralCohomology.cup`, built from `cupProduct` above; the unit class `unitClass`
  of the `0`-cochain `unitCochain` (value `1` on every `0`-simplex) and the left unit law `unitClass_cup : 1 ⌣ a = a`
  (from the cochain law `unitCochain_cup`).

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.2 (the cup product)

## Tags

cup product, singular cohomology
-/

open Set Function CategoryTheory

@[expose] public noncomputable section

namespace SingularCapProduct

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation
open CochainCocycle

variable {X : Type} [TopologicalSpace X]

/-! ### Additive and linear cochains -/

/-- The linear cochain underlying a cochain of the dual complex. -/
def toCochain (k : ℕ) (ψ : (complex X intCoeff).X k) : Cochain X k where
  toFun c := cochainAddHom intCoeff (chains X) k ψ c
  map_add' c d := map_add _ c d
  map_smul' r c := by
    simp only [RingHom.id_apply]
    exact (cochainLinear intCoeff (chains X) k ψ).map_smul r c

theorem toCochain_apply (k : ℕ) (ψ : (complex X intCoeff).X k) (c : Chains X k) :
    toCochain k ψ c = cochainAddHom intCoeff (chains X) k ψ c := rfl

/-- A linear cochain as a cochain of the dual complex. -/
def ofCochain (k : ℕ) (φ : Cochain X k) : (complex X intCoeff).X k :=
  linearCochain intCoeff (chains X) k φ

theorem cochainAddHom_ofCochain (k : ℕ) (φ : Cochain X k) (c : Chains X k) :
    cochainAddHom intCoeff (chains X) k (ofCochain k φ) c = φ c := rfl

@[simp]
theorem toCochain_ofCochain (k : ℕ) (φ : Cochain X k) : toCochain k (ofCochain k φ) = φ :=
  LinearMap.ext fun _ => rfl

@[simp]
theorem ofCochain_toCochain (k : ℕ) (ψ : (complex X intCoeff).X k) : ofCochain k (toCochain k ψ) = ψ :=
  AddMonoidHom.ext fun _ => rfl

theorem toCochain_zero (k : ℕ) : toCochain (X := X) k 0 = 0 := LinearMap.ext fun _ => rfl

theorem toCochain_add (k : ℕ) (ψ ψ' : (complex X intCoeff).X k) :
    toCochain k (ψ + ψ') = toCochain k ψ + toCochain k ψ' := LinearMap.ext fun _ => rfl

theorem ofCochain_add (k : ℕ) (φ φ' : Cochain X k) :
    ofCochain k (φ + φ') = ofCochain k φ + ofCochain k φ' := AddMonoidHom.ext fun _ => rfl

theorem ofCochain_zsmul (k : ℕ) (r : ℤ) (φ : Cochain X k) :
    ofCochain k (r • φ) = r • ofCochain k φ := AddMonoidHom.ext fun _ => rfl

theorem ofCochain_neg (k : ℕ) (φ : Cochain X k) : ofCochain k (-φ) = -ofCochain k φ :=
  AddMonoidHom.ext fun _ => rfl

/-- The differential of the dual complex is the coboundary. -/
theorem toCochain_d (k : ℕ) (ψ : (complex X intCoeff).X k) :
    toCochain (k + 1) ((complex X intCoeff).d k (k + 1) ψ) = coboundary k (toCochain k ψ) :=
  LinearMap.ext fun c => by
    rw [toCochain_apply, coboundary_apply, toCochain_apply]
    exact dualComplex_d_apply_apply intCoeff (chains X) k (k + 1) ψ c

theorem d_ofCochain (k : ℕ) (φ : Cochain X k) :
    (complex X intCoeff).d k (k + 1) (ofCochain k φ) = ofCochain (k + 1) (coboundary k φ) := by
  rw [← ofCochain_toCochain (k + 1) ((complex X intCoeff).d k (k + 1) (ofCochain k φ)), toCochain_d,
    toCochain_ofCochain]

/-- The lifted cochain of a cocycle is closed. -/
theorem coboundary_toCochain (k : ℕ) (ψ : Cocycle (complex X intCoeff) k) :
    coboundary k (toCochain k ψ.1) = 0 := by
  rw [← toCochain_d, cocycle_condition, toCochain_zero]

/-! ### Algebra of the chain-level cup -/

theorem cupChain_zero_left (k l m : ℕ) (h : k + l = m) (ψ : Cochain X l) :
    cupChain k l m h 0 ψ = 0 := by
  rw [cupChain, capChain_zero, LinearMap.comp_zero]

theorem cupChain_zero_right (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) :
    cupChain k l m h φ 0 = 0 := rfl

theorem cupChain_add_left (k l m : ℕ) (h : k + l = m) (φ φ' : Cochain X k) (ψ : Cochain X l) :
    cupChain k l m h (φ + φ') ψ = cupChain k l m h φ ψ + cupChain k l m h φ' ψ := by
  rw [cupChain, cupChain, cupChain, capChain_add, LinearMap.comp_add]

theorem cupChain_add_right (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (ψ ψ' : Cochain X l) :
    cupChain k l m h φ (ψ + ψ') = cupChain k l m h φ ψ + cupChain k l m h φ ψ' :=
  LinearMap.add_comp _ _ _

theorem cupChain_zsmul_right (k l m : ℕ) (h : k + l = m) (r : ℤ) (φ : Cochain X k) (ψ : Cochain X l) :
    cupChain k l m h φ (r • ψ) = r • cupChain k l m h φ ψ :=
  LinearMap.ext fun _ => rfl

/-- The cup product of two cocycles is a cocycle. -/
theorem coboundary_cupChain_eq_zero (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (ψ : Cochain X l)
    (hφ : coboundary k φ = 0) (hψ : coboundary l ψ = 0) :
    coboundary m (cupChain k l m h φ ψ) = 0 := by
  subst h
  rw [coboundary_cupChain, hφ, hψ, cupChain_zero_left, cupChain_zero_right, smul_zero, add_zero]

/-! ### The cup product on cohomology -/

/-- The cup of two cocycles, as a cocycle. -/
def cupCocycle (k l m : ℕ) (h : k + l = m) (φ : Cocycle (complex X intCoeff) k)
    (ψ : Cocycle (complex X intCoeff) l) : Cocycle (complex X intCoeff) m :=
  mkCocycle _ m (ofCochain m (cupChain k l m h (toCochain k φ.1) (toCochain l ψ.1))) (by
    rw [d_ofCochain, coboundary_cupChain_eq_zero k l m h _ _ (coboundary_toCochain k φ)
      (coboundary_toCochain l ψ)]
    rfl)

@[simp]
theorem cupCocycle_val (k l m : ℕ) (h : k + l = m) (φ : Cocycle (complex X intCoeff) k)
    (ψ : Cocycle (complex X intCoeff) l) :
    (cupCocycle k l m h φ ψ).1 = ofCochain m (cupChain k l m h (toCochain k φ.1) (toCochain l ψ.1)) :=
  rfl

theorem cupCocycle_add_right (k l m : ℕ) (h : k + l = m) (φ : Cocycle (complex X intCoeff) k)
    (ψ ψ' : Cocycle (complex X intCoeff) l) :
    cupCocycle k l m h φ (ψ + ψ') = cupCocycle k l m h φ ψ + cupCocycle k l m h φ ψ' := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add, cupCocycle_val, cupCocycle_val, cupCocycle_val, AddSubgroup.coe_add,
    toCochain_add, cupChain_add_right, ofCochain_add]

theorem cupCocycle_add_left (k l m : ℕ) (h : k + l = m) (φ φ' : Cocycle (complex X intCoeff) k)
    (ψ : Cocycle (complex X intCoeff) l) :
    cupCocycle k l m h (φ + φ') ψ = cupCocycle k l m h φ ψ + cupCocycle k l m h φ' ψ := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add, cupCocycle_val, cupCocycle_val, cupCocycle_val, AddSubgroup.coe_add,
    toCochain_add, cupChain_add_left, ofCochain_add]

/-- The cup of a cocycle with a coboundary is a coboundary (`φ ∪ δχ = ±δ(φ ∪ χ)`). -/
theorem cocycleClass_cupCocycle_coboundary_right (k l m : ℕ) (h : k + (l + 1) = m)
    (φ : Cocycle (complex X intCoeff) k) (χ : (complex X intCoeff).X l)
    (hb : (complex X intCoeff).d (l + 1) (l + 1 + 1) ((complex X intCoeff).d l (l + 1) χ) = 0) :
    cocycleClass _ m (cupCocycle k (l + 1) m h φ (mkCocycle _ (l + 1) ((complex X intCoeff).d l (l + 1) χ) hb)) = 0 := by
  have hm : m = k + l + 1 := by omega
  subst hm
  rw [cocycleClass_eq_zero_iff_succ]
  refine ⟨ofCochain (k + l) ((-1 : ℤ) ^ k • cupChain k l (k + l) rfl (toCochain k φ.1) (toCochain l χ)), ?_⟩
  rw [d_ofCochain, cupCocycle_val, mkCocycle_val, toCochain_d]
  congr 1
  have hL := coboundary_cupChain k l (toCochain k φ.1) (toCochain l χ)
  rw [coboundary_toCochain, cupChain_zero_left, zero_add] at hL
  have hδ : coboundary (k + l) ((-1 : ℤ) ^ k • cupChain k l (k + l) rfl (toCochain k φ.1) (toCochain l χ)) =
      (-1 : ℤ) ^ k • coboundary (k + l) (cupChain k l (k + l) rfl (toCochain k φ.1) (toCochain l χ)) :=
    LinearMap.smul_comp _ _ _
  rw [hδ, hL, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The cup of a coboundary with a cocycle is a coboundary (`δχ ∪ ψ = δ(χ ∪ ψ)`). -/
theorem cocycleClass_cupCocycle_coboundary_left (k l m : ℕ) (h : k + 1 + l = m)
    (χ : (complex X intCoeff).X k)
    (hb : (complex X intCoeff).d (k + 1) (k + 1 + 1) ((complex X intCoeff).d k (k + 1) χ) = 0)
    (ψ : Cocycle (complex X intCoeff) l) :
    cocycleClass _ m (cupCocycle (k + 1) l m h (mkCocycle _ (k + 1) ((complex X intCoeff).d k (k + 1) χ) hb) ψ) = 0 := by
  have hm : m = k + l + 1 := by omega
  subst hm
  rw [cocycleClass_eq_zero_iff_succ]
  refine ⟨ofCochain (k + l) (cupChain k l (k + l) rfl (toCochain k χ) (toCochain l ψ.1)), ?_⟩
  rw [d_ofCochain, cupCocycle_val, mkCocycle_val, toCochain_d]
  congr 1
  have hL := coboundary_cupChain k l (toCochain k χ) (toCochain l ψ.1)
  rw [coboundary_toCochain, cupChain_zero_right, smul_zero, add_zero] at hL
  exact hL

/-- The cup product with a fixed cocycle, on cohomology. -/
def cupHomology (k l m : ℕ) (h : k + l = m) (φ : Cocycle (complex X intCoeff) k) :
    SingularCohomology X l →+ SingularCohomology X m :=
  match l, h with
  | 0, h => cohomologyDescZero _
      (AddMonoidHom.mk' (fun ψ => cocycleClass _ m (cupCocycle k 0 m h φ ψ))
        (fun ψ ψ' => by rw [cupCocycle_add_right, map_add]))
  | l + 1, h => cohomologyDescSucc _ l
      (AddMonoidHom.mk' (fun ψ => cocycleClass _ m (cupCocycle k (l + 1) m h φ ψ))
        (fun ψ ψ' => by rw [cupCocycle_add_right, map_add]))
      (fun χ hb => cocycleClass_cupCocycle_coboundary_right k l m h φ χ hb)

theorem cupHomology_cocycleClass (k l m : ℕ) (h : k + l = m) (φ : Cocycle (complex X intCoeff) k)
    (ψ : Cocycle (complex X intCoeff) l) :
    cupHomology k l m h φ (cocycleClass _ l ψ) = cocycleClass _ m (cupCocycle k l m h φ ψ) := by
  cases l with
  | zero =>
    exact cohomologyDescZero_cocycleClass _
      (AddMonoidHom.mk' (fun ψ => cocycleClass _ m (cupCocycle k 0 m h φ ψ))
        (fun ψ ψ' => by rw [cupCocycle_add_right, map_add])) ψ
  | succ l =>
    exact cohomologyDescSucc_cocycleClass _ l
      (AddMonoidHom.mk' (fun ψ => cocycleClass _ m (cupCocycle k (l + 1) m h φ ψ))
        (fun ψ ψ' => by rw [cupCocycle_add_right, map_add]))
      (fun χ hb => cocycleClass_cupCocycle_coboundary_right k l m h φ χ hb) ψ

theorem cupHomology_add (k l m : ℕ) (h : k + l = m) (φ φ' : Cocycle (complex X intCoeff) k) :
    cupHomology k l m h (φ + φ') = cupHomology k l m h φ + cupHomology k l m h φ' := by
  apply cohomology_hom_ext
  intro ψ
  rw [AddMonoidHom.add_apply, cupHomology_cocycleClass, cupHomology_cocycleClass,
    cupHomology_cocycleClass, cupCocycle_add_left, map_add]

theorem cupHomology_coboundary (k l m : ℕ) (h : k + 1 + l = m) (χ : (complex X intCoeff).X k)
    (hb : (complex X intCoeff).d (k + 1) (k + 1 + 1) ((complex X intCoeff).d k (k + 1) χ) = 0) :
    cupHomology (k + 1) l m h (mkCocycle _ (k + 1) ((complex X intCoeff).d k (k + 1) χ) hb) = 0 := by
  apply cohomology_hom_ext
  intro ψ
  rw [cupHomology_cocycleClass, AddMonoidHom.zero_apply]
  exact cocycleClass_cupCocycle_coboundary_left k l m h χ hb ψ

/-- **The cup product** `H^k(X; ℤ) × H^l(X; ℤ) → H^m(X; ℤ)`, `k + l = m`. -/
def cupProduct (X : Type) [TopologicalSpace X] (k l m : ℕ) (h : k + l = m) :
    SingularCohomology X k →+ (SingularCohomology X l →+ SingularCohomology X m) :=
  match k, h with
  | 0, h => cohomologyDescZero _
      (AddMonoidHom.mk' (cupHomology 0 l m h) (cupHomology_add 0 l m h))
  | k + 1, h => cohomologyDescSucc _ k
      (AddMonoidHom.mk' (cupHomology (k + 1) l m h) (cupHomology_add (k + 1) l m h))
      (cupHomology_coboundary k l m h)

theorem cupProduct_zero (l m : ℕ) (h : 0 + l = m) :
    cupProduct X 0 l m h = cohomologyDescZero _
      (AddMonoidHom.mk' (cupHomology 0 l m h) (cupHomology_add 0 l m h)) := rfl

theorem cupProduct_succ (k l m : ℕ) (h : k + 1 + l = m) :
    cupProduct X (k + 1) l m h = cohomologyDescSucc _ k
      (AddMonoidHom.mk' (cupHomology (k + 1) l m h) (cupHomology_add (k + 1) l m h))
      (cupHomology_coboundary k l m h) := rfl

/-- The cup product on cocycle classes. -/
theorem cupProduct_cocycleClass (k l m : ℕ) (h : k + l = m) (φ : Cocycle (complex X intCoeff) k)
    (ψ : Cocycle (complex X intCoeff) l) :
    cupProduct X k l m h (cocycleClass _ k φ) (cocycleClass _ l ψ) =
      cocycleClass _ m (cupCocycle k l m h φ ψ) := by
  rw [← cupHomology_cocycleClass]
  cases k with
  | zero =>
    rw [cupProduct_zero]
    exact congrArg (fun F : SingularCohomology X l →+ SingularCohomology X m => F (cocycleClass _ l ψ))
      (cohomologyDescZero_cocycleClass (complex X intCoeff)
        (AddMonoidHom.mk' (cupHomology 0 l m h) (cupHomology_add 0 l m h)) φ)
  | succ k =>
    rw [cupProduct_succ]
    exact congrArg (fun F : SingularCohomology X l →+ SingularCohomology X m => F (cocycleClass _ l ψ))
      (cohomologyDescSucc_cocycleClass (complex X intCoeff) k
        (AddMonoidHom.mk' (cupHomology (k + 1) l m h) (cupHomology_add (k + 1) l m h))
        (cupHomology_coboundary k l m h) φ)

end SingularCapProduct

/-! ### The front/back cup product of additive cochains -/

open TopologicalSpace
open scoped ContinuousMap

universe u v w

namespace AlgebraicTopology.SingularCochains

/-- The front face `σ|[0, …, b]` of a singular `(b + d)`-simplex. -/
def frontSimplex {X : Type} [TopologicalSpace X] (b d : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex X (b + d)) :
    TopCat.SingularSmallChains.SingularSimplex X b :=
  σ.comp ⟨stdSimplex.map (fun i : Fin (b + 1) => (⟨i.val, by omega⟩ : Fin (b + d + 1))),
    stdSimplex.continuous_map _⟩

/-- The back face `σ|[b, …, b + d]` of a singular `(b + d)`-simplex. -/
def backSimplex {X : Type} [TopologicalSpace X] (b d : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex X (b + d)) :
    TopCat.SingularSmallChains.SingularSimplex X d :=
  σ.comp ⟨stdSimplex.map (fun i : Fin (d + 1) => (⟨b + i.val, by omega⟩ : Fin (b + d + 1))),
    stdSimplex.continuous_map _⟩

/-- The cup product of integral cochains, `(u ⌣ v)(σ) = u(σ|[0, …, b]) · v(σ|[b, …, b + d])`. -/
def cup {X : Type} [TopologicalSpace X] (b d : ℕ)
    (u : AlgebraicTopology.SingularCochains.Cochains X (AddCommGrpCat.of ℤ) b)
    (v : AlgebraicTopology.SingularCochains.Cochains X (AddCommGrpCat.of ℤ) d) :
    AlgebraicTopology.SingularCochains.Cochains X (AddCommGrpCat.of ℤ) (b + d) :=
  AlgebraicTopology.SingularCochains.cochainFromValues (AddCommGrpCat.of ℤ) (b + d)
    (fun σ => u (TopCat.SingularSmallChains.simplexChain X b (frontSimplex b d σ)) *
      v (TopCat.SingularSmallChains.simplexChain X d (backSimplex b d σ)))

/-- The value of a cup product on a singular simplex. -/
theorem cup_simplex {X : Type} [TopologicalSpace X] (b d : ℕ)
    (u : AlgebraicTopology.SingularCochains.Cochains X (AddCommGrpCat.of ℤ) b)
    (v : AlgebraicTopology.SingularCochains.Cochains X (AddCommGrpCat.of ℤ) d)
    (σ : TopCat.SingularSmallChains.SingularSimplex X (b + d)) :
    cup b d u v (TopCat.SingularSmallChains.simplexChain X (b + d) σ) =
      u (TopCat.SingularSmallChains.simplexChain X b (frontSimplex b d σ)) *
      v (TopCat.SingularSmallChains.simplexChain X d (backSimplex b d σ)) :=
  AlgebraicTopology.SingularCochains.cochainFromValues_simplex _ _ _ _

/-- Pullback along a continuous map commutes with the cup product of cochains. -/
theorem cup_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (b d : ℕ)
    (u : AlgebraicTopology.SingularCochains.Cochains Y (AddCommGrpCat.of ℤ) b)
    (v : AlgebraicTopology.SingularCochains.Cochains Y (AddCommGrpCat.of ℤ) d) :
    (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) f).f (b + d) (cup b d u v) =
      cup b d ((AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) f).f b u)
        ((AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) f).f d v) := by
  refine cochain_ext (AddCommGrpCat.of ℤ) (b + d) fun σ => ?_
  rw [pullback_simplex, cup_simplex]
  refine Eq.trans ?_ (cup_simplex b d _ _ σ).symm
  rw [pullback_simplex, pullback_simplex]
  rfl

/-- Integral singular cohomology `Hⁿ(X; ℤ)` of the additive cochain complex. -/
abbrev integralCohomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).homology n

/-- The cup product `Hᵇ(X; ℤ) × Hᵈ(X; ℤ) → Hᵇ⁺ᵈ(X; ℤ)` as a bilinear map. -/
def cohomologyCup (X : Type) [TopologicalSpace X] (b d : ℕ) :
    integralCohomology X b →ₗ[ℤ] integralCohomology X d →ₗ[ℤ] integralCohomology X (b + d) where
  toFun x := (SingularCapProduct.cupProduct X b d (b + d) rfl x).toIntLinearMap
  map_add' x y := by
    ext z
    exact DFunLike.congr_fun (map_add (SingularCapProduct.cupProduct X b d (b + d) rfl) x y) z
  map_smul' n x := by
    ext z
    exact DFunLike.congr_fun (map_zsmul (SingularCapProduct.cupProduct X b d (b + d) rfl) n x) z

/-- The cohomology cup product is the cup product of `SingularCapProduct`. -/
theorem cohomologyCup_eq_library (X : Type) [TopologicalSpace X] (b d : ℕ)
    (x : integralCohomology X b) (y : integralCohomology X d) :
    cohomologyCup X b d x y = SingularCapProduct.cupProduct X b d (b + d) rfl x y :=
  rfl

/-- The cup product of additive cochains is the cup product of the underlying linear cochains. -/
theorem cup_eq_library {X : Type} [TopologicalSpace X] (b d : ℕ)
    (u : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).X b)
    (v : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).X d) :
    cup b d u v = SingularCapProduct.ofCochain (b + d)
      (SingularCapProduct.cupChain b d (b + d) rfl
        (SingularCapProduct.toCochain b u) (SingularCapProduct.toCochain d v)) := by
  have h : SingularCapProduct.toCochain (b + d) (cup b d u v) =
      SingularCapProduct.cupChain b d (b + d) rfl
        (SingularCapProduct.toCochain b u) (SingularCapProduct.toCochain d v) := by
    refine TopCat.SingularSmallChains.chainMap_ext X (b + d) fun σ => ?_
    refine Eq.trans ?_ (SingularCapProduct.cupChain_simplexChain b d (b + d) rfl _ _ σ).symm
    exact cochainFromValues_simplex _ _ _ σ
  exact (SingularCapProduct.ofCochain_toCochain (b + d) (cup b d u v)).symm.trans
    (congrArg (SingularCapProduct.ofCochain (b + d)) h)

/-- A categorical cycle of the integral cochain complex as a concrete cocycle. -/
private def cycleCocycle (X : Type) [TopologicalSpace X] (p : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p) :
    CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) p :=
  CochainCocycle.mkCocycle _ p ((complex X (AddCommGrpCat.of ℤ)).iCycles p a) (by
    have h := ConcreteCategory.congr_hom ((complex X (AddCommGrpCat.of ℤ)).iCycles_d p (p + 1)) a
    rw [ConcreteCategory.comp_apply] at h
    exact h)

/-- The cocycle class of the concrete cocycle of a categorical cycle is its homology class. -/
private theorem cycleCocycle_class (X : Type) [TopologicalSpace X] (p : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p) :
    CochainCocycle.cocycleClass _ p (cycleCocycle X p a) =
      (complex X (AddCommGrpCat.of ℤ)).homologyπ p a := by
  let S := (complex X (AddCommGrpCat.of ℤ)).sc p
  have hinj : Function.Injective S.iCycles :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have h : S.abCyclesIso.inv (CochainCocycle.ofCocycle _ p (cycleCocycle X p a)) = a :=
    hinj (S.abCyclesIso_inv_apply_iCycles _)
  change S.homologyπ (S.abCyclesIso.inv (CochainCocycle.ofCocycle _ p (cycleCocycle X p a))) =
    S.homologyπ a
  rw [h]

/-- The cup product of two cohomology classes is represented by the cup product of
representing cocycles. -/
theorem cohomologyCup_cycles (X : Type) [TopologicalSpace X] (b d : ℕ)
    (u : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).cycles b)
    (v : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).cycles d)
    (w : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).cycles (b + d))
    (hw : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).iCycles (b + d) w =
      cup b d ((AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).iCycles b u)
        ((AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).iCycles d v)) :
    cohomologyCup X b d
      ((AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).homologyπ b u)
      ((AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).homologyπ d v) =
      (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).homologyπ (b + d) w := by
  rw [← cycleCocycle_class, ← cycleCocycle_class, ← cycleCocycle_class, cohomologyCup_eq_library,
    SingularCapProduct.cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  rw [SingularCapProduct.cupCocycle_val]
  exact ((cup_eq_library b d _ _).symm.trans hw.symm)

open CochainCocycle in
/-- The cup product of singular cohomology is natural under pullback. -/
theorem cohomologyCup_pullback {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z', Z)) (b d : ℕ) (x : AlgebraicTopology.SingularCochains.integralCohomology Z b)
    (y : AlgebraicTopology.SingularCochains.integralCohomology Z d) :
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) (b + d)
        (AlgebraicTopology.SingularCochains.cohomologyCup Z b d x y) =
      AlgebraicTopology.SingularCochains.cohomologyCup Z' b d
        (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) b x)
        (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) d y) := by
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ b x
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ d y
  have hm : ∀ (n : ℕ) (z : Cocycle (AlgebraicTopology.SingularCochains.complex Z (AddCommGrpCat.of ℤ)) n),
      HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) n
        (cocycleClass _ n z) =
      cocycleClass _ n (mapCocycle n (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) g) z) :=
    fun n z => cohomologyHom_cocycleClass n _ z
  rw [hm, hm, AlgebraicTopology.SingularCochains.cohomologyCup_eq_library,
    AlgebraicTopology.SingularCochains.cohomologyCup_eq_library, SingularCapProduct.cupProduct_cocycleClass,
    SingularCapProduct.cupProduct_cocycleClass, hm]
  congr 1
  apply Subtype.ext
  rw [mapCocycle_val, SingularCapProduct.cupCocycle_val, SingularCapProduct.cupCocycle_val, mapCocycle_val,
    mapCocycle_val, ← AlgebraicTopology.SingularCochains.cup_eq_library,
    ← AlgebraicTopology.SingularCochains.cup_eq_library]
  exact AlgebraicTopology.SingularCochains.cup_pullback g b d φ.1 ψ.1

end AlgebraicTopology.SingularCochains

namespace SingularIntegralCohomology

open AlgebraicTopology AlgebraicTopology.SingularCochains CochainCocycle SingularCapProduct
  RelativeSingularCohomology
open scoped ContinuousMap

/-- The integral singular cohomology `Hⁿ(X; ℤ)`. -/
abbrev Coh (X : TopCat.{0}) (n : ℕ) : Type :=
  (SingularCochains.complex X (AddCommGrpCat.of ℤ)).homology n

/-- The cup product `Hᵖ(X) × Hᑫ(X) → Hᵖ⁺ᑫ(X)`. -/
def cup (X : TopCat.{0}) (p q : ℕ) : Coh X p →ₗ[ℤ] Coh X q →ₗ[ℤ] Coh X (p + q) :=
  (addMonoidHomLequivInt ℤ).toLinearMap.comp
    (SingularCapProduct.cupProduct X p q (p + q) rfl).toIntLinearMap

/-- The front face `Δᵖ → Δᵖ⁺ᑫ` on the first `p + 1` vertices. -/
def frontFace (p q : ℕ) : C(stdSimplex ℝ (Fin (p+1)),stdSimplex ℝ (Fin (p+q+1))) :=
  ⟨stdSimplex.map (fun j : Fin (p+1) => (⟨j.val,by omega⟩ : Fin (p+q+1))), stdSimplex.continuous_map _⟩

/-- The back face `Δᑫ → Δᵖ⁺ᑫ` on the last `q + 1` vertices. -/
def backFace (p q : ℕ) : C(stdSimplex ℝ (Fin (q+1)),stdSimplex ℝ (Fin (p+q+1))) :=
  ⟨stdSimplex.map (fun j : Fin (q+1) => (⟨p+j.val,by omega⟩ : Fin (p+q+1))), stdSimplex.continuous_map _⟩

/-- The cup product of cochains, `(a ∪ b)(σ) = a(σ|front) b(σ|back)`. -/
def cupCochain (X : TopCat.{0}) (p q : ℕ)
    (a : SingularCochains.Cochains X (AddCommGrpCat.of ℤ) p)
    (b : SingularCochains.Cochains X (AddCommGrpCat.of ℤ) q) :
    SingularCochains.Cochains X (AddCommGrpCat.of ℤ) (p+q) :=
  SingularCochains.cochainFromValues (AddCommGrpCat.of ℤ) (p+q) (fun σ =>
    a (TopCat.SingularSmallChains.simplexChain X p (σ.comp (frontFace p q))) *
    b (TopCat.SingularSmallChains.simplexChain X q (σ.comp (backFace p q))))

/-- The cup product of cochains is the cup product of the underlying linear cochains. -/
theorem cupCochain_toCochain (X : TopCat.{0}) (p q : ℕ)
    (a : Cochains X (AddCommGrpCat.of ℤ) p)
    (b : Cochains X (AddCommGrpCat.of ℤ) q) :
    SingularCapProduct.toCochain (p+q) (cupCochain X p q a b) =
      SingularCapProduct.cupChain p q (p+q) rfl
        (SingularCapProduct.toCochain p a) (SingularCapProduct.toCochain q b) := by
  refine SingularChains.chainMap_ext X (p+q) fun σ => ?_
  rw [SingularCapProduct.cupChain_simplexChain]
  exact cochainFromValues_simplex _ _ _ σ

/-- The dual-complex cochain of the linear cup product is the cup product of cochains. -/
theorem ofCochain_cupChain (X : TopCat.{0}) (p q : ℕ)
    (a : Cochains X (AddCommGrpCat.of ℤ) p)
    (b : Cochains X (AddCommGrpCat.of ℤ) q) :
    SingularCapProduct.ofCochain (p+q) (SingularCapProduct.cupChain p q (p+q) rfl
        (SingularCapProduct.toCochain p a) (SingularCapProduct.toCochain q b)) =
      cupCochain X p q a b :=
  (congrArg (SingularCapProduct.ofCochain (p+q)) (cupCochain_toCochain X p q a b)).symm.trans
    (SingularCapProduct.ofCochain_toCochain (p+q) (cupCochain X p q a b))

/-- The front face is the affine simplex map of its vertex map. -/
theorem frontFace_eq_simplexMap (p q : ℕ) :
    frontFace p q = SingularCapProduct.simplexMap
      (fun j : Fin (p+1) => (⟨j.val, by omega⟩ : Fin (p+q+1))) := rfl

/-- The back face is the affine simplex map of its vertex map. -/
theorem backFace_eq_simplexMap (p q : ℕ) :
    backFace p q = SingularCapProduct.simplexMap
      (fun j : Fin (q+1) => (⟨p + j.val, by omega⟩ : Fin (p+q+1))) := rfl

/-- The value of a cup product of cochains on a singular simplex. -/
theorem cupCochain_simplex (X : TopCat.{0}) (p q : ℕ)
    (a : Cochains X (AddCommGrpCat.of ℤ) p) (b : Cochains X (AddCommGrpCat.of ℤ) q)
    (σ : TopCat.SingularSmallChains.SingularSimplex X (p+q)) :
    cupCochain X p q a b (TopCat.SingularSmallChains.simplexChain X (p+q) σ) =
      a (TopCat.SingularSmallChains.simplexChain X p (σ.comp (frontFace p q))) *
        b (TopCat.SingularSmallChains.simplexChain X q (σ.comp (backFace p q))) :=
  cochainFromValues_simplex _ _ _ σ

/-- Transporting a cochain along an equality of degrees evaluates it on the reindexed
simplex. -/
theorem cast_cochain_simplex (X : TopCat.{0}) {m m' : ℕ} (h : m = m')
    (c : Cochains X (AddCommGrpCat.of ℤ) m)
    (σ : TopCat.SingularSmallChains.SingularSimplex X m') :
    (h ▸ c) (TopCat.SingularSmallChains.simplexChain X m' σ) =
      c (TopCat.SingularSmallChains.simplexChain X m
        (σ.comp (SingularCapProduct.simplexMap (Fin.cast (by omega))))) := by
  subst h
  have hf : (Fin.cast (rfl : m + 1 = m + 1)) = id := funext fun _ => rfl
  rw [hf, SingularCapProduct.simplexMap_id]
  rfl

/-- Composing with the affine map of a vertex map depends only on that vertex map. -/
theorem simplexChain_comp_simplexMap_congr (X : TopCat.{0}) {k m : ℕ}
    (σ : TopCat.SingularSmallChains.SingularSimplex X m) (f g : Fin (k+1) → Fin (m+1))
    (h : ∀ i, (f i).val = (g i).val) :
    TopCat.SingularSmallChains.simplexChain X k (σ.comp (SingularCapProduct.simplexMap f)) =
      TopCat.SingularSmallChains.simplexChain X k (σ.comp (SingularCapProduct.simplexMap g)) := by
  rw [show f = g from funext fun i => Fin.ext (h i)]

/-- The constant unit `0`-cochain, taking the value `1` on every point. -/
def unitCochain (X : TopCat.{0}) : Cochains X (AddCommGrpCat.of ℤ) 0 :=
  cochainFromValues (AddCommGrpCat.of ℤ) 0 (fun _ => 1)

/-- The unit cochain takes the value `1` on every point. -/
theorem unitCochain_simplex (X : TopCat.{0})
    (σ : TopCat.SingularSmallChains.SingularSimplex X 0) :
    unitCochain X (TopCat.SingularSmallChains.simplexChain X 0 σ) = 1 :=
  cochainFromValues_simplex _ _ _ σ

/-- The unit cochain is closed: on an edge its coboundary is `1 - 1`. -/
theorem unitCochain_closed (X : TopCat.{0}) :
    (complex X (AddCommGrpCat.of ℤ)).d 0 1 (unitCochain X) = 0 := by
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) 1 fun σ => ?_
  change unitCochain X (((chains X).d 1 0).hom (TopCat.SingularSmallChains.simplexChain X 1 σ)) = 0
  have hb := SingularChains.boundary_simplex X 0 σ
  erw [hb, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, unitCochain_simplex,
    unitCochain_simplex]
  simp

/-- The unit class `1 ∈ H⁰(X)`. -/
def unitClass (X : TopCat.{0}) : Coh X 0 :=
  CochainCocycle.cocycleClass _ 0
    (CochainCocycle.mkCocycle _ 0 (unitCochain X) (unitCochain_closed X))

/-- The unit cochain is a left unit for the cup product of cochains. -/
theorem unitCochain_cup (X : TopCat.{0}) (p : ℕ)
    (a : Cochains X (AddCommGrpCat.of ℤ) p) :
    (Nat.zero_add p ▸ cupCochain X 0 p (unitCochain X) a) = a := by
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) p fun σ => ?_
  rw [cast_cochain_simplex, cupCochain_simplex]
  simp only [frontFace_eq_simplexMap, backFace_eq_simplexMap,
    SingularCapProduct.comp_simplexMap_comp_simplexMap]
  rw [unitCochain_simplex, one_mul]
  have h := simplexChain_comp_simplexMap_congr X σ
    ((Fin.cast (by omega) : Fin (0+p+1) → Fin (p+1)) ∘
      (fun j : Fin (p+1) => (⟨0 + j.val, by omega⟩ : Fin (0+p+1)))) id
    (fun i => by simp)
  rw [h, SingularCapProduct.simplexMap_id]
  rfl

/-- The cup product of two cocycles is a cocycle. -/
theorem cupCochain_cocycle_closed (X : TopCat.{0}) (p q : ℕ)
    (φ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) p)
    (ψ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) q) :
    (complex X (AddCommGrpCat.of ℤ)).d (p+q) (p+q+1) (cupCochain X p q φ.1 ψ.1) = 0 := by
  have h := (SingularCapProduct.cupCocycle p q (p+q) rfl φ ψ).2
  rw [SingularCapProduct.cupCocycle_val, AddMonoidHom.mem_ker] at h
  exact (congrArg (fun x => (complex X (AddCommGrpCat.of ℤ)).d (p+q) (p+q+1) x)
    (ofCochain_cupChain X p q φ.1 ψ.1)).symm.trans h

/-- The cup product of two cocycles, as a cocycle. -/
def cupCocycleOf (X : TopCat.{0}) (p q : ℕ)
    (φ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) p)
    (ψ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) q) :
    CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) (p+q) :=
  CochainCocycle.mkCocycle _ (p+q) (cupCochain X p q φ.1 ψ.1) (cupCochain_cocycle_closed X p q φ ψ)

/-- The cup product of two cocycle classes is the class of the cup product of cocycles. -/
theorem cup_cocycleClass (X : TopCat.{0}) (p q : ℕ)
    (φ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) p)
    (ψ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) q) :
    cup X p q (CochainCocycle.cocycleClass _ p φ) (CochainCocycle.cocycleClass _ q ψ) =
      CochainCocycle.cocycleClass _ (p+q) (cupCocycleOf X p q φ ψ) := by
  change SingularCapProduct.cupProduct X p q (p+q) rfl _ _ = _
  rw [SingularCapProduct.cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  rw [SingularCapProduct.cupCocycle_val]
  exact ofCochain_cupChain X p q φ.1 ψ.1

/-- Transport of a cocycle class along an equality of degrees. -/
theorem cast_cocycleClass (X : TopCat.{0}) {m m' : ℕ} (h : m = m')
    (z : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) m) :
    (h ▸ CochainCocycle.cocycleClass _ m z : Coh X m') =
      CochainCocycle.cocycleClass _ m' (h ▸ z) := by
  subst h; rfl

/-- The underlying cochain of a transported cocycle. -/
theorem cast_cocycle_val (X : TopCat.{0}) {m m' : ℕ} (h : m = m')
    (z : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) m) :
    ((h ▸ z : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) m').1 :
      Cochains X (AddCommGrpCat.of ℤ) m') = h ▸ (z.1 : Cochains X (AddCommGrpCat.of ℤ) m) := by
  subst h; rfl

/-- The unit class is a left unit. -/
theorem unitClass_cup (X : TopCat.{0}) (p : ℕ) (a : Coh X p) :
    (Nat.zero_add p ▸ cup X 0 p (unitClass X) a) = a := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ p a
  rw [unitClass, cup_cocycleClass, cast_cocycleClass]
  congr 1
  apply Subtype.ext
  rw [cast_cocycle_val]
  exact unitCochain_cup X p φ.1

end SingularIntegralCohomology
