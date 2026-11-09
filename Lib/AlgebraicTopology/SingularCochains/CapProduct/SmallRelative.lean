/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularCochains.CapProduct.Relative
public import Lib.AlgebraicTopology.SingularCochains.RelativeMayerVietoris

/-!
# The cap product on quotients by face-closed subcomplexes

Let `S ⊆ C(X)` be a chain subcomplex spanned in every degree by the singular simplices with a
property `P` closed under taking faces.  Then front faces of `P`-simplices are again
`P`-simplices, so a cochain vanishing on `S` caps every chain of `S` to zero, and the cap product
descends to

  `H^k((C(X)/S)^∨) × H_m(C(X)/S) → H_l(X)`,  `k + l = m`

(`faceClosedCap`), exactly as the relative cap product of `CapProduct/Relative.lean` does for
`S = C(A)` (the accepted textbook P22a).  The case of interest is `S = C(A) + C(B)`, the chains
small for the cover `{A, B}` of `A ∪ B`: `smallRelativeCap` is compared with the relative cap
product of `(X, A ∪ B)` through the comparison isomorphisms `C(X)/(C(A) + C(B)) → C(X, A ∪ B)`
(`smallRelativeCap_comparison`).

## Main definitions and results

* `SingularCapProduct.faceClosedCap`.
* `SingularCapProduct.smallRelativeHomologyClass`, `smallRelativeHomologyClass_comparison`.
* `SingularCapProduct.smallRelativeCap`, `smallRelativeCap_apply`,
  `smallRelativeCap_comparison`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3 (cap product), Lemma 3.36

## Tags

cap product, small chains, relative homology
-/

open Set Function CategoryTheory

@[expose] public noncomputable section

namespace SingularCapProduct

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation
open CochainCocycle

variable {X : Type} [TopologicalSpace X]

/-! ### Front faces of face-closed families -/

section FaceClosed

variable (S : ChainSubmodule (singularComplex X)) (P : ∀ j, SingularSimplex X j → Prop)

/-- A face-closed family of simplices is closed under front faces. -/
theorem front_of_faceClosed
    (hface : ∀ j (σ : SingularSimplex X (j + 1)), P (j + 1) σ →
      ∀ i : Fin (j + 2), P j (σ.comp (TopCat.SingularSmallChains.simplexFace j i))) :
    ∀ (l k m : ℕ) (h : k + l = m) (σ : SingularSimplex X m), P m σ →
      P k (σ.comp (frontFace k l m h)) := by
  intro l
  induction l with
  | zero =>
    intro k m h σ hσ
    have hm : m = k := by omega
    subst hm
    rw [frontFace_top]
    exact hσ
  | succ l ih =>
    intro k m h σ hσ
    have hm : m = k + l + 1 := by omega
    subst hm
    have h₁ := ih (k + 1) (k + l + 1) (by omega) σ hσ
    have h₂ := hface k _ h₁ (Fin.last (k + 1))
    have key := comp_frontFace_comp_simplexFace_last σ (show k + 1 + l = k + l + 1 by omega)
    change P k ((σ.comp (frontFace (k + 1) l (k + l + 1) (by omega))).comp
      (simplexFace k (Fin.last (k + 1)))) at h₂
    rw [key] at h₂
    exact h₂

variable {S P}

/-- A chain of a face-closed spanned subcomplex caps to zero against a cochain vanishing on
the subcomplex. -/
theorem capChain_eq_zero_of_mem_faceClosed (hspan : ∀ j, IsSpannedBy S j (P j))
    (hface : ∀ j (σ : SingularSimplex X (j + 1)), P (j + 1) σ →
      ∀ i : Fin (j + 2), P j (σ.comp (TopCat.SingularSmallChains.simplexFace j i)))
    (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (hφ : ∀ a ∈ S.carrier k, φ a = 0)
    (c : Chains X m) (hc : c ∈ S.carrier m) : capChain k l m h φ c = 0 := by
  rw [hspan m] at hc
  refine LinearMap.eqOn_span (R := ℤ) (f := capChain k l m h φ) (g := 0) ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  change capChain k l m h φ (simplexChain X m σ) = 0
  rw [capChain_simplexChain, capSimplex, hφ, zero_smul]
  rw [hspan k]
  exact Submodule.subset_span ⟨_, front_of_faceClosed P hface l k m h σ hσ, rfl⟩

/-- The cap of a cycle of `C(X)/S` with a cocycle of `(C(X)/S)^∨` is a cycle. -/
theorem capChain_isCycle_faceClosed (hspan : ∀ j, IsSpannedBy S j (P j))
    (hface : ∀ j (σ : SingularSimplex X (j + 1)), P (j + 1) σ →
      ∀ i : Fin (j + 2), P j (σ.comp (TopCat.SingularSmallChains.simplexFace j i)))
    (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (hφ : ∀ a ∈ S.carrier k, φ a = 0)
    (hδ : coboundary k φ = 0) (c : Chains X m)
    (hc : ((singularComplex X).d m (m - 1)).hom c ∈ S.carrier (m - 1)) :
    ((singularComplex X).d l (l - 1)).hom (capChain k l m h φ c) = 0 := by
  cases l with
  | zero =>
    rw [(singularComplex X).shape 0 (0 - 1) (by simp)]
    rfl
  | succ l =>
    have hm : m = k + l + 1 := by omega
    subst hm
    have hc' : ((singularComplex X).d (k + l + 1) (k + l)).hom c ∈ S.carrier (k + l) := hc
    change ((singularComplex X).d (l + 1) l).hom (capChain k (l + 1) (k + l + 1) rfl φ c) = 0
    rw [boundary_capChain, hδ, capChain_zero, LinearMap.zero_apply, sub_zero,
      capChain_eq_zero_of_mem_faceClosed hspan hface k l (k + l) rfl φ hφ _ hc', zsmul_zero]

end FaceClosed

/-! ### Cochains of the quotient as cochains vanishing on the subcomplex -/

section Quotient

variable (S : ChainSubmodule (singularComplex X))

/-- The cochain on `X` underlying a cochain of `C(X)/S`. -/
def quotientLiftedCochain (k : ℕ) (ψ : (dualComplex intCoeff S.quotientComplex).X k) :
    Cochain X k where
  toFun c := cochainAddHom intCoeff S.quotientComplex k ψ ((S.π.f k).hom c)
  map_add' c d := by rw [map_add, map_add]
  map_smul' r c := by
    simp only [RingHom.id_apply]
    have h := (cochainLinear intCoeff S.quotientComplex k ψ).map_smul r
      (Submodule.Quotient.mk c : S.quotientComplex.X k)
    rw [← Submodule.Quotient.mk_smul] at h
    exact h

theorem quotientComplex_d_mk (i j : ℕ) (c : Chains X i) :
    (S.quotientComplex.d i j).hom (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (((singularComplex X).d i j).hom c) :=
  ChainSubmodule.quotientDifferential_mk _ i j c

theorem quotientLiftedCochain_apply (k : ℕ) (ψ : (dualComplex intCoeff S.quotientComplex).X k)
    (c : Chains X k) :
    quotientLiftedCochain S k ψ c = cochainAddHom intCoeff S.quotientComplex k ψ ((S.π.f k).hom c) :=
  rfl

theorem quotientLiftedCochain_zero (k : ℕ) : quotientLiftedCochain S k 0 = 0 :=
  LinearMap.ext fun _ => rfl

theorem quotientLiftedCochain_add (k : ℕ) (ψ ψ' : (dualComplex intCoeff S.quotientComplex).X k) :
    quotientLiftedCochain S k (ψ + ψ') = quotientLiftedCochain S k ψ + quotientLiftedCochain S k ψ' :=
  LinearMap.ext fun _ => rfl

theorem quotientLiftedCochain_eq_zero_of_mem (k : ℕ)
    (ψ : (dualComplex intCoeff S.quotientComplex).X k) (a : Chains X k) (ha : a ∈ S.carrier k) :
    quotientLiftedCochain S k ψ a = 0 := by
  rw [quotientLiftedCochain_apply, ChainSubmodule.π_f_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr ha, map_zero]

theorem quotientLiftedCochain_d (k : ℕ) (ψ : (dualComplex intCoeff S.quotientComplex).X k) :
    quotientLiftedCochain S (k + 1) ((dualComplex intCoeff S.quotientComplex).d k (k + 1) ψ) =
      coboundary k (quotientLiftedCochain S k ψ) := by
  apply LinearMap.ext
  intro c
  rw [quotientLiftedCochain_apply, coboundary_apply, quotientLiftedCochain_apply,
    dualComplex_d_apply_apply, ChainSubmodule.π_f_apply, ChainSubmodule.π_f_apply]
  exact congrArg (cochainAddHom intCoeff S.quotientComplex k ψ)
    (ChainSubmodule.quotientDifferential_mk S (k + 1) k c)

theorem coboundary_quotientLiftedCochain (k : ℕ)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k) :
    coboundary k (quotientLiftedCochain S k ψ.1) = 0 := by
  rw [← quotientLiftedCochain_d, cocycle_condition, quotientLiftedCochain_zero]

end Quotient

/-! ### The cap product on the quotient -/

section Cap

variable (S : ChainSubmodule (singularComplex X)) (P : ∀ j, SingularSimplex X j → Prop)
  (hspan : ∀ j, IsSpannedBy S j (P j))
  (hface : ∀ j (σ : SingularSimplex X (j + 1)), P (j + 1) σ →
    ∀ i : Fin (j + 2), P j (σ.comp (TopCat.SingularSmallChains.simplexFace j i)))

/-- The cap with a cochain vanishing on `S`, on chains of `C(X)/S`. -/
def capQuot (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (hφ : ∀ a ∈ S.carrier k, φ a = 0) :
    S.quotientComplex.X m →ₗ[ℤ] Chains X l :=
  Submodule.liftQ (S.carrier m) (capChain k l m h φ) fun c hc => by
    rw [LinearMap.mem_ker]
    exact capChain_eq_zero_of_mem_faceClosed hspan hface k l m h φ hφ c hc

theorem capQuot_mk (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (hφ) (c : Chains X m) :
    capQuot S P hspan hface k l m h φ hφ (Submodule.Quotient.mk c) = capChain k l m h φ c := rfl

/-- The boundary of a chain representing a cycle of `C(X)/S` lies in `S`. -/
theorem boundary_mem_of_quotientCycle (m : ℕ) (z : ModuleHomology.Cycle S.quotientComplex m)
    (c : Chains X m) (hc : (Submodule.Quotient.mk c : S.quotientComplex.X m) = z.1) :
    ((singularComplex X).d m (m - 1)).hom c ∈ S.carrier (m - 1) := by
  have hz := ModuleHomology.cycle_condition S.quotientComplex m z
  rw [← hc] at hz
  change ((S.quotientComplex.d m (m - 1)).hom (Submodule.Quotient.mk c)) = 0 at hz
  rw [quotientComplex_d_mk] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

/-- The module structure on the cycles of the quotient complex. -/
instance quotientCycleModule (m : ℕ) : Module ℤ (ModuleHomology.Cycle S.quotientComplex m) :=
  ModuleHomology.cycleModule _ _

/-- The cap of a cycle of `C(X)/S` with a cocycle of `(C(X)/S)^∨`, as a cycle of `X`. -/
def capCycleQuot (k l m : ℕ) (h : k + l = m)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k) :
    ModuleHomology.Cycle S.quotientComplex m →ₗ[ℤ] ModuleHomology.Cycle (singularComplex X) l :=
  ((capQuot S P hspan hface k l m h (quotientLiftedCochain S k ψ.1)
      (quotientLiftedCochain_eq_zero_of_mem S k ψ.1)).comp
    (ModuleHomology.Cycle S.quotientComplex m).subtype).codRestrict _ fun z => by
      obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (S.carrier m) z.1
      change ((singularComplex X).d l ((ComplexShape.down ℕ).next l)).hom
        (capQuot S P hspan hface k l m h (quotientLiftedCochain S k ψ.1)
          (quotientLiftedCochain_eq_zero_of_mem S k ψ.1) z.1) = 0
      rw [ModuleHomology.next_nat, ← hc, capQuot_mk]
      exact capChain_isCycle_faceClosed hspan hface k l m h _
        (quotientLiftedCochain_eq_zero_of_mem S k ψ.1) (coboundary_quotientLiftedCochain S k ψ) c
        (boundary_mem_of_quotientCycle S m z c hc)

@[simp]
theorem capCycleQuot_val (k l m : ℕ) (h : k + l = m)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k)
    (z : ModuleHomology.Cycle S.quotientComplex m) :
    (capCycleQuot S P hspan hface k l m h ψ z).1 =
      capQuot S P hspan hface k l m h (quotientLiftedCochain S k ψ.1)
        (quotientLiftedCochain_eq_zero_of_mem S k ψ.1) z.1 :=
  rfl

theorem cycleClass_capCycleQuot_boundaryCycle (k l m : ℕ) (h : k + l = m)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k) (b : S.quotientComplex.X (m + 1)) :
    ModuleHomology.cycleClass (singularComplex X) l
      (capCycleQuot S P hspan hface k l m h ψ
        (ModuleHomology.boundaryCycle S.quotientComplex m b)) = 0 := by
  subst h
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective (S.carrier (k + l + 1)) b
  rw [ModuleHomology.cycleClass_eq_zero_iff]
  refine ⟨(-1 : ℤ) ^ k • capChain k (l + 1) (k + l + 1) rfl (quotientLiftedCochain S k ψ.1) e, ?_⟩
  rw [capCycleQuot_val, map_zsmul]
  change (-1 : ℤ) ^ k • ((singularComplex X).d (l + 1) l).hom
      (capChain k (l + 1) (k + l + 1) rfl (quotientLiftedCochain S k ψ.1) e) =
    capQuot S P hspan hface k l (k + l) rfl _ _
      ((S.quotientComplex.d (k + l + 1) (k + l)).hom (Submodule.Quotient.mk e))
  rw [boundary_capChain, coboundary_quotientLiftedCochain, capChain_zero, LinearMap.zero_apply,
    sub_zero, quotientComplex_d_mk, capQuot_mk, ← mul_zsmul, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]

/-- The cap with a fixed cocycle of `(C(X)/S)^∨`, on the homology of `C(X)/S`. -/
def capHomologyQuot (k l m : ℕ) (h : k + l = m)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k) :
    S.quotientComplex.homology m →ₗ[ℤ] SingularHomology X l :=
  SingularHomology.homologyDesc S.quotientComplex m
    ((ModuleHomology.cycleClass (singularComplex X) l).comp (capCycleQuot S P hspan hface k l m h ψ))
    (cycleClass_capCycleQuot_boundaryCycle S P hspan hface k l m h ψ)

theorem capHomologyQuot_cycleClass (k l m : ℕ) (h : k + l = m)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k)
    (z : ModuleHomology.Cycle S.quotientComplex m) :
    capHomologyQuot S P hspan hface k l m h ψ (ModuleHomology.cycleClass _ m z) =
      ModuleHomology.cycleClass (singularComplex X) l (capCycleQuot S P hspan hface k l m h ψ z) :=
  SingularHomology.homologyDesc_cycleClass _ m _ _ z

theorem capHomologyQuot_add (k l m : ℕ) (h : k + l = m)
    (ψ ψ' : Cocycle (dualComplex intCoeff S.quotientComplex) k) :
    capHomologyQuot S P hspan hface k l m h (ψ + ψ') =
      capHomologyQuot S P hspan hface k l m h ψ + capHomologyQuot S P hspan hface k l m h ψ' := by
  apply SingularHomology.homologyLinearMap_ext
  intro z
  rw [LinearMap.add_apply, capHomologyQuot_cycleClass, capHomologyQuot_cycleClass,
    capHomologyQuot_cycleClass, ← map_add]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_add, capCycleQuot_val, capCycleQuot_val, capCycleQuot_val]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (S.carrier m) z.1
  rw [← hc, capQuot_mk, capQuot_mk, capQuot_mk, AddSubgroup.coe_add, quotientLiftedCochain_add,
    capChain_add, LinearMap.add_apply]

theorem capHomologyQuot_coboundary (k l m : ℕ) (h : k + 1 + l = m)
    (χ : (dualComplex intCoeff S.quotientComplex).X k)
    (hb : (dualComplex intCoeff S.quotientComplex).d (k + 1) (k + 1 + 1)
      ((dualComplex intCoeff S.quotientComplex).d k (k + 1) χ) = 0) :
    capHomologyQuot S P hspan hface (k + 1) l m h
      (mkCocycle _ (k + 1) ((dualComplex intCoeff S.quotientComplex).d k (k + 1) χ) hb) = 0 := by
  have hm : m = k + l + 1 := by omega
  subst hm
  apply SingularHomology.homologyLinearMap_ext
  intro z
  rw [capHomologyQuot_cycleClass, LinearMap.zero_apply, ModuleHomology.cycleClass_eq_zero_iff]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (S.carrier (k + l + 1)) z.1
  have hc' : ((singularComplex X).d (k + l + 1) (k + l)).hom c ∈ S.carrier (k + l) :=
    boundary_mem_of_quotientCycle S _ z c hc
  refine ⟨-((-1 : ℤ) ^ k • capChain k (l + 1) (k + l + 1) rfl (quotientLiftedCochain S k χ) c), ?_⟩
  rw [capCycleQuot_val, ← hc, capQuot_mk, mkCocycle_val, quotientLiftedCochain_d, map_neg, map_zsmul,
    boundary_capChain, capChain_eq_zero_of_mem_faceClosed hspan hface k l (k + l) rfl _
      (quotientLiftedCochain_eq_zero_of_mem S k χ) _ hc', zero_sub]
  simp only [zsmul_neg, neg_neg]
  rw [← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]

/-- **The cap product on the quotient by a face-closed subcomplex**:
`H^k((C(X)/S)^∨) × H_m(C(X)/S) → H_l(X)`, `k + l = m`. -/
def faceClosedCap {X : Type} [TopologicalSpace X] (S : ChainSubmodule (singularComplex X))
    (P : ∀ j, SingularSimplex X j → Prop) (hspan : ∀ j, IsSpannedBy S j (P j))
    (hface : ∀ j (σ : SingularSimplex X (j + 1)), P (j + 1) σ →
      ∀ i : Fin (j + 2), P j (σ.comp (TopCat.SingularSmallChains.simplexFace j i)))
    (k l m : ℕ) (h : k + l = m) :
    (dualComplex intCoeff S.quotientComplex).homology k →+
      (S.quotientComplex.homology m →ₗ[ℤ] SingularHomology X l) :=
  match k, h with
  | 0, h => cohomologyDescZero (dualComplex intCoeff S.quotientComplex)
      (AddMonoidHom.mk' (capHomologyQuot S P hspan hface 0 l m h)
        (capHomologyQuot_add S P hspan hface 0 l m h))
  | k + 1, h => cohomologyDescSucc (dualComplex intCoeff S.quotientComplex) k
      (AddMonoidHom.mk' (capHomologyQuot S P hspan hface (k + 1) l m h)
        (capHomologyQuot_add S P hspan hface (k + 1) l m h))
      (capHomologyQuot_coboundary S P hspan hface k l m h)

theorem faceClosedCap_cocycleClass (k l m : ℕ) (h : k + l = m)
    (ψ : Cocycle (dualComplex intCoeff S.quotientComplex) k) :
    faceClosedCap S P hspan hface k l m h (cocycleClass _ k ψ) =
      capHomologyQuot S P hspan hface k l m h ψ := by
  cases k with
  | zero =>
    exact cohomologyDescZero_cocycleClass _
      (AddMonoidHom.mk' (capHomologyQuot S P hspan hface 0 l m h)
        (capHomologyQuot_add S P hspan hface 0 l m h)) ψ
  | succ k =>
    exact cohomologyDescSucc_cocycleClass _ k
      (AddMonoidHom.mk' (capHomologyQuot S P hspan hface (k + 1) l m h)
        (capHomologyQuot_add S P hspan hface (k + 1) l m h))
      (capHomologyQuot_coboundary S P hspan hface k l m h) ψ

end Cap

/-! ### Chains small for a cover by two sets -/

section Small

/-- Simplices lying in `A` or in `B` are closed under faces. -/
theorem twoCover_faceClosed (A B : Set X) (j : ℕ) (σ : SingularSimplex X (j + 1))
    (hσ : Set.range σ ⊆ A ∨ Set.range σ ⊆ B) (i : Fin (j + 2)) :
    Set.range (σ.comp (TopCat.SingularSmallChains.simplexFace j i)) ⊆ A ∨
      Set.range (σ.comp (TopCat.SingularSmallChains.simplexFace j i)) ⊆ B := by
  have hsub : Set.range (σ.comp (TopCat.SingularSmallChains.simplexFace j i)) ⊆ Set.range σ := by
    rw [ContinuousMap.coe_comp]
    exact Set.range_comp_subset_range _ _
  rcases hσ with h | h
  · exact Or.inl (hsub.trans h)
  · exact Or.inr (hsub.trans h)

theorem relativeClass_sup_d (A B : Set X) (m : ℕ) (c : Chains X m)
    (hc : ((singularComplex X).d m (m - 1)).hom c ∈
      supportedChainSubmodule A (m - 1) ⊔ supportedChainSubmodule B (m - 1)) :
    (((supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex.d m (m - 1)).hom
      (Submodule.Quotient.mk c)) = 0 := by
  rw [quotientComplex_d_mk]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hc

/-- The class in `H_m(C(X)/(C(A) + C(B)))` of a chain whose boundary lies in `C(A) + C(B)`. -/
def smallRelativeHomologyClass {X : Type} [TopologicalSpace X] (A B : Set X) (m : ℕ)
    (c : Chains X m)
    (hc : ((singularComplex X).d m (m - 1)).hom c ∈
      supportedChainSubmodule A (m - 1) ⊔ supportedChainSubmodule B (m - 1)) :
    ((supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex).homology m :=
  ModuleHomology.cycleClass _ m
    (ModuleHomology.mkCycle _ m (Submodule.Quotient.mk c) (relativeClass_sup_d A B m c hc))

/-- The comparison `C(X)/(C(A) + C(B)) → C(X, A ∪ B)` carries the small class of `c` to its
relative class. -/
theorem smallRelativeHomologyClass_comparison {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (m : ℕ) (c : Chains X m)
    (hc : ((singularComplex X).d m (m - 1)).hom c ∈
      supportedChainSubmodule A (m - 1) ⊔ supportedChainSubmodule B (m - 1))
    (hcunion : ((singularComplex X).d m (m - 1)).hom c ∈ supportedChainSubmodule (A ∪ B) (m - 1)) :
    unionComparisonEquiv A B hA hB m (smallRelativeHomologyClass A B m c hc) =
      relativeHomologyClass (A ∪ B) m c hcunion := by
  rw [← LinearEquiv.coe_toLinearMap, unionComparisonEquiv_toLinearMap, smallRelativeHomologyClass]
  change (HomologicalComplex.homologyMap (unionComparison A B) m).hom
    (ModuleHomology.cycleClass _ m _) = _
  rw [ModuleHomology.homologyMap_cycleClass, relativeHomologyClass]
  congr 1
  exact Subtype.ext (by rw [ModuleHomology.mapCycles_val, relativeCycle_val]; rfl)

/-- **The cap product on chains small for `{A, B}`**:
`H^k((C(X)/(C(A) + C(B)))^∨) × H_m(C(X)/(C(A) + C(B))) → H_l(X)`. -/
def smallRelativeCap {X : Type} [TopologicalSpace X] (A B : Set X) (k l m : ℕ) (h : k + l = m) :
    SupQuotientCohomology A B k →+
      (((supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex).homology m →ₗ[ℤ]
        SingularHomology X l) :=
  faceClosedCap (supportedSubmodule A ⊔ supportedSubmodule B)
    (fun _ σ => Set.range σ ⊆ A ∨ Set.range σ ⊆ B) (isSpannedBy_sup A B)
    (twoCover_faceClosed A B) k l m h

/-- The small cap product on representatives. -/
theorem smallRelativeCap_apply {X : Type} [TopologicalSpace X] (A B : Set X) (k l m : ℕ)
    (h : k + l = m)
    (ψ : CochainCocycle.Cocycle (dualComplex intCoeff
      (supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex) k)
    (φ : Cochain X k)
    (hφ : ∀ c : Chains X k, φ c = cochainAddHom intCoeff
      (supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex k ψ.1
        (((supportedSubmodule A ⊔ supportedSubmodule B).π.f k) c))
    (c : Chains X m)
    (hc : ((singularComplex X).d m (m - 1)).hom c ∈
      supportedChainSubmodule A (m - 1) ⊔ supportedChainSubmodule B (m - 1))
    (hz : ((singularComplex X).d l (l - 1)).hom (capChain k l m h φ c) = 0) :
    smallRelativeCap A B k l m h (CochainCocycle.cocycleClass _ k ψ)
        (smallRelativeHomologyClass A B m c hc) =
      ModuleHomology.cycleClass (singularComplex X) l
        (ModuleHomology.mkCycle (singularComplex X) l (capChain k l m h φ c) hz) := by
  have hφ' : φ = quotientLiftedCochain (supportedSubmodule A ⊔ supportedSubmodule B) k ψ.1 :=
    LinearMap.ext hφ
  subst hφ'
  show faceClosedCap (supportedSubmodule A ⊔ supportedSubmodule B)
      (fun _ σ => Set.range σ ⊆ A ∨ Set.range σ ⊆ B) (isSpannedBy_sup A B)
      (twoCover_faceClosed A B) k l m h
      (CochainCocycle.cocycleClass (dualComplex intCoeff
        (supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex) k ψ)
      (smallRelativeHomologyClass A B m c hc) = _
  rw [faceClosedCap_cocycleClass, smallRelativeHomologyClass, capHomologyQuot_cycleClass]
  rfl

/-- **Comparison with the relative cap product** of `(X, A ∪ B)`. -/
theorem smallRelativeCap_comparison {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (k l m : ℕ) (h : k + l = m)
    (α : RelativeCohomology X (A ∪ B) k)
    (z : ((supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex).homology m) :
    smallRelativeCap A B k l m h (unionComparisonCohomologyEquiv A B hA hB k α) z =
      relativeCap (A ∪ B) k l m h α (unionComparisonEquiv A B hA hB m z) := by
  obtain ⟨ζ, rfl⟩ := cocycleClass_surjective _ k α
  obtain ⟨w, rfl⟩ := ModuleHomology.cycleClass_surjective _ m z
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ w.1
  have hbd : ((singularComplex X).d m (m - 1)).hom c ∈
      supportedChainSubmodule A (m - 1) ⊔ supportedChainSubmodule B (m - 1) :=
    boundary_mem_of_quotientCycle _ m w c hc
  have hw : w = ModuleHomology.mkCycle _ m (Submodule.Quotient.mk c) (relativeClass_sup_d A B m c hbd) :=
    Subtype.ext hc.symm
  subst hw
  have hbu : ((singularComplex X).d m (m - 1)).hom c ∈ supportedChainSubmodule (A ∪ B) (m - 1) :=
    sup_le_supportedSubmodule_union A B (m - 1) hbd
  change smallRelativeCap A B k l m h (unionComparisonCohomologyEquiv A B hA hB k
      (cocycleClass _ k ζ)) (smallRelativeHomologyClass A B m c hbd) =
    relativeCap (A ∪ B) k l m h (cocycleClass _ k ζ)
      (unionComparisonEquiv A B hA hB m (smallRelativeHomologyClass A B m c hbd))
  rw [smallRelativeHomologyClass_comparison A B hA hB m c hbd hbu, relativeCap_apply,
    unionComparisonCohomologyEquiv_apply, cohomologyHom_cocycleClass]
  exact smallRelativeCap_apply A B k l m h _ (liftedCochain (A ∪ B) k ζ.1) (fun _ => rfl) c hbd _

end Small

end SingularCapProduct
