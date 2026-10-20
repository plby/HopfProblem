/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Lib.AlgebraicTopology.SingularCochains.Generators
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup

/-!
# The integral cohomology ring of the torus

The unit torus `Tⁿ = (ℝ/ℤ)ⁿ` as an object of `TopCat`, and the integral singular cohomology ring
of a space with its marking on the torus: the degree-one classes dual to the coordinate circles
and their cup products.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open AlgebraicTopology
open scoped DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology

/-- The unit torus `Tⁿ = (ℝ/ℤ)ⁿ` as a topological space. -/
abbrev torus (n : ℕ) : TopCat.{0} :=
  TopCat.of (Fin n → AddCircle (1 : ℝ))

/-- The map `Tⁿ → Tᵐ` induced by an integer matrix. -/
def torusMap {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) : torus n ⟶ torus m :=
  TopCat.ofHom (PeriodTorusHigherHomology.torusMatrixMap L)

theorem torusMap_apply {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → AddCircle (1 : ℝ))
    (i : Fin m) : torusMap L x i = ∑ j, L i j • x j :=
  rfl

theorem torusMap_coe {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) :
    (⇑(torusMap L) : (Fin n → AddCircle (1 : ℝ)) → (Fin m → AddCircle (1 : ℝ))) =
      PeriodTorusHigherHomology.torusMatrixMap L :=
  rfl

theorem torusMap_add {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n → AddCircle (1 : ℝ)) :
    torusMap L (x + y) = torusMap L x + torusMap L y :=
  map_add (PeriodTorusHigherHomology.torusMatrixLinearMap L) x y

theorem torusMap_sub {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n → AddCircle (1 : ℝ)) :
    torusMap L (x - y) = torusMap L x - torusMap L y :=
  map_sub (PeriodTorusHigherHomology.torusMatrixLinearMap L) x y

/-- The affine map `x ↦ L x + a` of tori, for a real translation vector `a`. -/
def affineTorusMap {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ) : torus n ⟶ torus m :=
  TopCat.ofHom ⟨fun x => torusMap L x + fun j => (a j : AddCircle (1 : ℝ)),
    (torusMap L).hom.continuous.add continuous_const⟩

theorem affineTorusMap_apply {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ)
    (x : Fin n → AddCircle (1 : ℝ)) (i : Fin m) :
    affineTorusMap L a x i = torusMap L x i + (a i : AddCircle (1 : ℝ)) :=
  rfl

/-! ## Integral cohomology and homology, pullback and pushforward, evaluation, cup product -/

open AlgebraicTopology.SingularCochains CochainCocycle SingularCapProduct RelativeSingularCohomology

/-- The integral singular cohomology `Hⁿ(X; ℤ)`. -/
abbrev Coh (X : TopCat.{0}) (n : ℕ) : Type :=
  (SingularCochains.complex X (AddCommGrpCat.of ℤ)).homology n

/-- The integral singular homology `Hₙ(X; ℤ)`. -/
abbrev Hom (X : TopCat.{0}) (n : ℕ) : Type :=
  (SingularCochains.chains X).homology n

/-- The pullback `f^* : Hⁿ(Y) → Hⁿ(X)`. -/
def pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : Coh Y n →ₗ[ℤ] Coh X n :=
  (HomologicalComplex.homologyMap (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) n).hom.toIntLinearMap

/-- The pushforward `f_* : Hₙ(X) → Hₙ(Y)`. -/
def pushforward {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : Hom X n →ₗ[ℤ] Hom Y n :=
  (HomologicalComplex.homologyMap (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f) n).hom

/-- The linear functional on chains underlying a cochain. -/
def cochainFunctional (X : TopCat.{0}) (n : ℕ) (φ : (SingularCochains.complex X intCoeff).X n) :
    (SingularCochains.chains X).X n →ₗ[ℤ] intCoeff :=
  toCochain n φ

theorem cochainFunctional_apply (X : TopCat.{0}) (n : ℕ)
    (φ : (SingularCochains.complex X intCoeff).X n) (c : (SingularCochains.chains X).X n) :
    cochainFunctional X n φ c = DualEvaluation.cochainAddHom intCoeff (SingularCochains.chains X) n φ c :=
  rfl

theorem cochainFunctional_zero (X : TopCat.{0}) (n : ℕ) : cochainFunctional X n 0 = 0 :=
  LinearMap.ext fun _ => rfl

theorem cochainFunctional_add (X : TopCat.{0}) (n : ℕ)
    (φ ψ : (SingularCochains.complex X intCoeff).X n) :
    cochainFunctional X n (φ + ψ) = cochainFunctional X n φ + cochainFunctional X n ψ :=
  LinearMap.ext fun _ => rfl

theorem cochainFunctional_sub (X : TopCat.{0}) (n : ℕ)
    (φ ψ : (SingularCochains.complex X intCoeff).X n) :
    cochainFunctional X n (φ - ψ) = cochainFunctional X n φ - cochainFunctional X n ψ :=
  LinearMap.ext fun _ => rfl

/-- Two cochains with the same values are equal. -/
theorem cochain_ext (X : TopCat.{0}) (n : ℕ) {φ ψ : (SingularCochains.complex X intCoeff).X n}
    (h : ∀ c, cochainFunctional X n φ c = cochainFunctional X n ψ c) : φ = ψ :=
  AddMonoidHom.ext h

/-- A cocycle is a closed functional on chains. -/
theorem isClosedFunctional_cochainFunctional (X : TopCat.{0}) (n : ℕ)
    (φ : Cocycle (SingularCochains.complex X intCoeff) n) :
    DualEvaluation.IsClosedFunctional intCoeff (SingularCochains.chains X) n
      (cochainFunctional X n φ.1) := by
  intro b
  have h := coboundary_toCochain n φ
  exact LinearMap.congr_fun h b

/-- Evaluation of a cocycle on integral homology. -/
def cocycleEvaluation (X : TopCat.{0}) (n : ℕ) :
    Cocycle (SingularCochains.complex X intCoeff) n →+ (Hom X n →ₗ[ℤ] ℤ) where
  toFun φ := DualEvaluation.evaluationOfClosed intCoeff (SingularCochains.chains X) n
    (cochainFunctional X n φ.1) (isClosedFunctional_cochainFunctional X n φ)
  map_zero' := by
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ n z
    rw [DualEvaluation.evaluationOfClosed_cycleClass, LinearMap.zero_apply]
    show cochainFunctional X n 0 c.1 = 0
    rw [cochainFunctional_zero, LinearMap.zero_apply]
  map_add' φ ψ := by
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ n z
    rw [LinearMap.add_apply, DualEvaluation.evaluationOfClosed_cycleClass,
      DualEvaluation.evaluationOfClosed_cycleClass, DualEvaluation.evaluationOfClosed_cycleClass]
    show cochainFunctional X n (φ.1 + ψ.1) c.1 = _
    rw [cochainFunctional_add, LinearMap.add_apply]

theorem cocycleEvaluation_cycleClass (X : TopCat.{0}) (n : ℕ)
    (φ : Cocycle (SingularCochains.complex X intCoeff) n)
    (c : HomologicalComplex.ChainCycleLift.Cycle (SingularCochains.chains X) n) :
    cocycleEvaluation X n φ (HomologicalComplex.ChainCycleLift.cycleClass _ n c) =
      cochainFunctional X n φ.1 c.1 :=
  DualEvaluation.evaluationOfClosed_cycleClass _ _ _ _ (isClosedFunctional_cochainFunctional X n φ) c

/-- A coboundary evaluates to zero on homology. -/
theorem cocycleEvaluation_coboundary (X : TopCat.{0}) (n : ℕ)
    (b : (SingularCochains.complex X intCoeff).X n)
    (hb : (SingularCochains.complex X intCoeff).d (n + 1) (n + 1 + 1)
      ((SingularCochains.complex X intCoeff).d n (n + 1) b) = 0) :
    cocycleEvaluation X (n + 1) (mkCocycle _ (n + 1) ((SingularCochains.complex X intCoeff).d n (n + 1) b) hb) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ (n + 1) z
  rw [cocycleEvaluation_cycleClass, mkCocycle_val, LinearMap.zero_apply]
  have hc : ((SingularCochains.chains X).d (n + 1) n).hom c.1 = 0 :=
    HomologicalComplex.ChainCycleLift.cycle_condition _ (n + 1) c
  show DualEvaluation.cochainAddHom intCoeff (SingularCochains.chains X) (n + 1)
    ((SingularCochains.complex X intCoeff).d n (n + 1) b) c.1 = 0
  rw [DualEvaluation.dualComplex_d_apply_apply, hc, map_zero]

/-- The Kronecker evaluation `Hⁿ(X; ℤ) × Hₙ(X; ℤ) → ℤ`. -/
def evaluation (X : TopCat.{0}) (n : ℕ) : Coh X n →ₗ[ℤ] Hom X n →ₗ[ℤ] ℤ :=
  match n with
  | 0 => (cohomologyDescZero _ (cocycleEvaluation X 0)).toIntLinearMap
  | n + 1 => (cohomologyDescSucc _ n (cocycleEvaluation X (n + 1))
      (cocycleEvaluation_coboundary X n)).toIntLinearMap

/-- The evaluation of a cocycle class on a cycle class is the value of the cochain on the cycle. -/
theorem evaluation_cocycleClass (X : TopCat.{0}) (n : ℕ)
    (φ : Cocycle (SingularCochains.complex X intCoeff) n)
    (c : HomologicalComplex.ChainCycleLift.Cycle (SingularCochains.chains X) n) :
    evaluation X n (cocycleClass _ n φ) (HomologicalComplex.ChainCycleLift.cycleClass _ n c) =
      cochainFunctional X n φ.1 c.1 := by
  cases n with
  | zero =>
    show cohomologyDescZero _ (cocycleEvaluation X 0) (cocycleClass _ 0 φ) _ = _
    rw [cohomologyDescZero_cocycleClass, cocycleEvaluation_cycleClass]
  | succ n =>
    show cohomologyDescSucc _ n (cocycleEvaluation X (n + 1)) (cocycleEvaluation_coboundary X n)
      (cocycleClass _ (n + 1) φ) _ = _
    rw [cohomologyDescSucc_cocycleClass, cocycleEvaluation_cycleClass]

/-- The cup product `Hᵖ(X) × Hᑫ(X) → Hᵖ⁺ᑫ(X)`. -/
def cup (X : TopCat.{0}) (p q : ℕ) : Coh X p →ₗ[ℤ] Coh X q →ₗ[ℤ] Coh X (p + q) :=
  (addMonoidHomLequivInt ℤ).toLinearMap.comp
    (SingularCapProduct.cupProduct X p q (p + q) rfl).toIntLinearMap

/-- The total cohomology `⨁ₙ Hⁿ(X; ℤ)`. -/
abbrev Total (X : TopCat.{0}) : Type :=
  ⨁ n : ℕ, Coh X n

/-- The circle `ℝ/ℤ`. -/
abbrev circle : TopCat.{0} :=
  TopCat.of (AddCircle (1 : ℝ))

/-- The character `Tⁿ → S¹` of an integer vector, `x ↦ ∑ vⱼ xⱼ`. -/
def character {n : ℕ} (v : Fin n → ℤ) : torus n ⟶ circle :=
  TopCat.ofHom ⟨fun x => ∑ j, v j • x j, continuous_finsetSum _ fun j _ => (continuous_apply j).zsmul _⟩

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

/-! ## The cap product `Hʳ(X) × Hₙ(X) → Hₙ₋ᵣ(X)` -/

section Cap

open HomologicalComplex.ChainCycleLift

/-- The cap of a cycle with a closed cochain has zero boundary. -/
theorem boundary_capChain_of_cycle (X : TopCat.{0}) (k l : ℕ) (φ : Cochain X k)
    (hφ : coboundary k φ = 0) (c : SingularChains.Chains X (k + l + 1))
    (hc : ((SingularChains.singularComplex X).d (k + l + 1) (k + l)).hom c = 0) :
    ((SingularChains.singularComplex X).d (l + 1) l).hom (capChain k (l + 1) (k + l + 1) rfl φ c) = 0 := by
  rw [boundary_capChain, hφ, capChain_zero, LinearMap.zero_apply, sub_zero, hc, map_zero]
  exact zsmul_zero _

/-- For a closed cochain, `∂b ⌢ φ = ∂((-1)ᵏ b ⌢ φ)`. -/
theorem boundary_capChain_of_closed (X : TopCat.{0}) (k l : ℕ) (φ : Cochain X k)
    (hφ : coboundary k φ = 0) (b : SingularChains.Chains X (k + l + 1)) :
    ((SingularChains.singularComplex X).d (l + 1) l).hom
        ((-1 : ℤ) ^ k • capChain k (l + 1) (k + l + 1) rfl φ b) =
      capChain k l (k + l) rfl φ (((SingularChains.singularComplex X).d (k + l + 1) (k + l)).hom b) := by
  rw [map_zsmul, boundary_capChain, hφ, capChain_zero, LinearMap.zero_apply, sub_zero,
    ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]

/-- For a cycle `c`, `c ⌢ δχ = ∂(-(-1)ᵏ c ⌢ χ)`. -/
theorem boundary_capChain_coboundary (X : TopCat.{0}) (k l : ℕ) (h : k + 1 + l = k + l + 1)
    (χ : Cochain X k) (c : SingularChains.Chains X (k + l + 1))
    (hc : ((SingularChains.singularComplex X).d (k + l + 1) (k + l)).hom c = 0) :
    ((SingularChains.singularComplex X).d (l + 1) l).hom
        (-((-1 : ℤ) ^ k • capChain k (l + 1) (k + l + 1) rfl χ c)) =
      capChain (k + 1) l (k + l + 1) h (coboundary k χ) c := by
  rw [map_neg, map_zsmul, boundary_capChain, hc, map_zero, zero_sub]
  simp only [neg_neg, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul]

/-- The cap of a cycle with a cocycle is a cycle (Leibniz: `∂(c ⌢ φ) = ±(∂c ⌢ φ - c ⌢ δφ)`). -/
theorem capChain_cycle (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m) (φ : Cochain X k)
    (hφ : coboundary k φ = 0) (c : Cycle (SingularCochains.chains X) m) :
    ((SingularCochains.chains X).d l (l - 1)).hom (capChain k l m h φ c.1) = 0 := by
  cases l with
  | zero =>
    rw [(SingularCochains.chains X).shape 0 (0 - 1) (by simp)]
    rfl
  | succ l =>
    obtain rfl : m = k + l + 1 := by omega
    exact boundary_capChain_of_cycle X k l φ hφ c.1 (cycle_condition _ (k + l + 1) c)

/-- The cap with a cocycle, on cycles. -/
def capCycleMap (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ : Cocycle (SingularCochains.complex X intCoeff) k) :
    Cycle (SingularCochains.chains X) m →ₗ[ℤ] Cycle (SingularCochains.chains X) l :=
  ((capChain k l m h (toCochain k φ.1)).comp (Cycle (SingularCochains.chains X) m).subtype).codRestrict
    _ fun c => by
      change ((SingularCochains.chains X).d l ((ComplexShape.down ℕ).next l)).hom _ = 0
      rw [next_nat]
      exact capChain_cycle X k l m h _ (coboundary_toCochain k φ) c

@[simp]
theorem capCycleMap_val (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ : Cocycle (SingularCochains.complex X intCoeff) k) (c : Cycle (SingularCochains.chains X) m) :
    (capCycleMap X k l m h φ c).1 = capChain k l m h (toCochain k φ.1) c.1 :=
  rfl

/-- The cap of a boundary with a cocycle is a boundary: `∂b ⌢ φ = (-1)ᵏ ∂(b ⌢ φ)`. -/
theorem cycleClass_capCycleMap_boundary (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ : Cocycle (SingularCochains.complex X intCoeff) k) (b : (SingularCochains.chains X).X (m + 1)) :
    cycleClass (SingularCochains.chains X) l
      (capCycleMap X k l m h φ
        (SingularMayerVietoris.ModuleHomology.boundaryCycle (SingularCochains.chains X) m b)) = 0 := by
  subst h
  rw [cycleClass_eq_zero_iff]
  exact ⟨(-1 : ℤ) ^ k • capChain k (l + 1) (k + l + 1) rfl (toCochain k φ.1) b,
    boundary_capChain_of_closed X k l _ (coboundary_toCochain k φ) b⟩

/-- The cap with a fixed cocycle, on homology. -/
def capCocycleHom (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ : Cocycle (SingularCochains.complex X intCoeff) k) : Hom X m →ₗ[ℤ] Hom X l :=
  SingularHomology.homologyDesc (SingularCochains.chains X) m
    ((cycleClass (SingularCochains.chains X) l).comp (capCycleMap X k l m h φ))
    (cycleClass_capCycleMap_boundary X k l m h φ)

theorem capCocycleHom_cycleClass (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ : Cocycle (SingularCochains.complex X intCoeff) k) (c : Cycle (SingularCochains.chains X) m) :
    capCocycleHom X k l m h φ (cycleClass _ m c) = cycleClass _ l (capCycleMap X k l m h φ c) :=
  SingularHomology.homologyDesc_cycleClass _ m _ _ c

theorem capCocycleHom_add (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ φ' : Cocycle (SingularCochains.complex X intCoeff) k) :
    capCocycleHom X k l m h (φ + φ') = capCocycleHom X k l m h φ + capCocycleHom X k l m h φ' := by
  apply SingularHomology.homologyLinearMap_ext
  intro c
  change capCocycleHom X k l m h (φ + φ') (cycleClass _ m c) =
    capCocycleHom X k l m h φ (cycleClass _ m c) + capCocycleHom X k l m h φ' (cycleClass _ m c)
  rw [capCocycleHom_cycleClass, capCocycleHom_cycleClass, capCocycleHom_cycleClass, ← map_add]
  congr 1
  apply Subtype.ext
  change capChain k l m h (toCochain k (φ.1 + φ'.1)) c.1 =
    capChain k l m h (toCochain k φ.1) c.1 + capChain k l m h (toCochain k φ'.1) c.1
  rw [toCochain_add, capChain_add]
  rfl

/-- The cap with a coboundary vanishes on homology: `c ⌢ δχ = ±∂(c ⌢ χ)` for a cycle `c`. -/
theorem capCocycleHom_coboundary (X : TopCat.{0}) (k l m : ℕ) (h : k + 1 + l = m)
    (χ : (SingularCochains.complex X intCoeff).X k)
    (hb : (SingularCochains.complex X intCoeff).d (k + 1) (k + 1 + 1)
      ((SingularCochains.complex X intCoeff).d k (k + 1) χ) = 0) :
    capCocycleHom X (k + 1) l m h
      (mkCocycle _ (k + 1) ((SingularCochains.complex X intCoeff).d k (k + 1) χ) hb) = 0 := by
  obtain rfl : m = k + l + 1 := by omega
  apply SingularHomology.homologyLinearMap_ext
  intro c
  change capCocycleHom X (k + 1) l (k + l + 1) h _ (cycleClass _ _ c) = 0
  rw [capCocycleHom_cycleClass, cycleClass_eq_zero_iff]
  have hc : ((SingularCochains.chains X).d (k + l + 1) (k + l)).hom c.1 = 0 :=
    cycle_condition _ (k + l + 1) c
  refine ⟨-((-1 : ℤ) ^ k • capChain k (l + 1) (k + l + 1) rfl (toCochain k χ) c.1), ?_⟩
  rw [capCycleMap_val, mkCocycle_val, toCochain_d]
  exact boundary_capChain_coboundary X k l h (toCochain k χ) c.1 hc

/-- The cap product `Hᵏ(X) × Hₘ(X) → Hₗ(X)` for `k + l = m`, as an additive map. -/
def capCohomology (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m) :
    Coh X k →+ (Hom X m →ₗ[ℤ] Hom X l) :=
  match k, h with
  | 0, h => cohomologyDescZero _
      (AddMonoidHom.mk' (capCocycleHom X 0 l m h) (capCocycleHom_add X 0 l m h))
  | k + 1, h => cohomologyDescSucc _ k
      (AddMonoidHom.mk' (capCocycleHom X (k + 1) l m h) (capCocycleHom_add X (k + 1) l m h))
      (capCocycleHom_coboundary X k l m h)

theorem capCohomology_cocycleClass (X : TopCat.{0}) (k l m : ℕ) (h : k + l = m)
    (φ : Cocycle (SingularCochains.complex X intCoeff) k) :
    capCohomology X k l m h (cocycleClass _ k φ) = capCocycleHom X k l m h φ := by
  cases k with
  | zero =>
    exact cohomologyDescZero_cocycleClass _
      (AddMonoidHom.mk' (capCocycleHom X 0 l m h) (capCocycleHom_add X 0 l m h)) φ
  | succ k =>
    exact cohomologyDescSucc_cocycleClass _ k
      (AddMonoidHom.mk' (capCocycleHom X (k + 1) l m h) (capCocycleHom_add X (k + 1) l m h))
      (capCocycleHom_coboundary X k l m h) φ

/-- The cap product `Hʳ(X; ℤ) × Hₙ(X; ℤ) → Hₙ₋ᵣ(X; ℤ)`, `[φ] ⌢ [c] = [c ⌢ φ]` with
`σ ⌢ φ = φ(σ|front) · σ|back`; it is zero for `r > n`. -/
def cap (X : TopCat.{0}) (r n : ℕ) : Coh X r →ₗ[ℤ] Hom X n →ₗ[ℤ] Hom X (n-r) :=
  if hr : r ≤ n then (capCohomology X r (n - r) n (by omega)).toIntLinearMap else 0

theorem cap_of_le (X : TopCat.{0}) (r n : ℕ) (hr : r ≤ n) (a : Coh X r) :
    cap X r n a = capCohomology X r (n - r) n (by omega) a := by
  rw [cap, dif_pos hr]
  rfl

/-- Transport of the cap product along an equation of the complementary degree. -/
theorem cast_capCohomology (X : TopCat.{0}) (k l l' m : ℕ) (e : l = l') (h : k + l = m)
    (h' : k + l' = m) (a : Coh X k) (z : Hom X m) :
    cast (congrArg (Hom X) e) (capCohomology X k l m h a z) = capCohomology X k l' m h' a z := by
  subst e
  rfl

/-- The cap product is dual to the cup product: `⟨a ∪ b, z⟩ = ⟨b, a ⌢ z⟩`. -/
theorem cap_cup_evaluation (X : TopCat.{0}) (r s : ℕ) (a : Coh X r) (b : Coh X s)
    (z : Hom X (r+s)) :
    evaluation X (r+s) (cup X r s a b) z =
      evaluation X s b (cast (by congr 1; omega) (cap X r (r+s) a z)) := by
  rw [cap_of_le X r (r + s) (by omega) a, cast_capCohomology X r (r + s - r) s (r + s) (by omega) _ rfl]
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ r a
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ s b
  obtain ⟨c, rfl⟩ := cycleClass_surjective _ (r + s) z
  rw [capCohomology_cocycleClass, capCocycleHom_cycleClass, evaluation_cocycleClass]
  have hcup : cup X r s (cocycleClass _ r φ) (cocycleClass _ s ψ) =
      cocycleClass _ (r + s) (cupCocycle r s (r + s) rfl φ ψ) :=
    cupProduct_cocycleClass r s (r + s) rfl φ ψ
  rw [hcup, evaluation_cocycleClass]
  rfl

end Cap

/-! ## Naturality of the evaluation and of the cup product -/

section Naturality

open HomologicalComplex.ChainCycleLift

theorem pullback_cocycleClass {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : Cocycle (SingularCochains.complex Y intCoeff) n) :
    pullback f n (cocycleClass _ n φ) =
      cocycleClass _ n (mapCocycle n (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) φ) :=
  cohomologyHom_cocycleClass n _ φ

theorem pushforward_cycleClass {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : Cycle (SingularCochains.chains X) n) :
    pushforward f n (cycleClass _ n c) =
      cycleClass _ n (mapCycles (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f) n c) :=
  homologyMap_cycleClass _ n c

/-- Naturality of the Kronecker evaluation: `⟨f^* a, z⟩ = ⟨a, f_* z⟩`. -/
theorem evaluation_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (a : Coh Y n) (z : Hom X n) :
    evaluation X n (pullback f n a) z = evaluation Y n a (pushforward f n z) := by
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ n a
  obtain ⟨c, rfl⟩ := cycleClass_surjective _ n z
  rw [pullback_cocycleClass, pushforward_cycleClass, evaluation_cocycleClass, evaluation_cocycleClass,
    mapCycles_val]
  rfl

/-- Naturality of the cup product: `f^* a ∪ f^* b = f^* (a ∪ b)`. -/
theorem cup_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (r s : ℕ) (a : Coh Y r) (b : Coh Y s) :
    cup X r s (pullback f r a) (pullback f s b) = pullback f (r + s) (cup Y r s a b) := by
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ r a
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ s b
  rw [pullback_cocycleClass, pullback_cocycleClass]
  have h₁ : cup X r s (cocycleClass _ r (mapCocycle r (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) φ))
      (cocycleClass _ s (mapCocycle s (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) ψ)) =
      cocycleClass _ (r + s) (cupCocycle r s (r + s) rfl
        (mapCocycle r (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) φ)
        (mapCocycle s (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) ψ)) :=
    cupProduct_cocycleClass r s (r + s) rfl _ _
  have h₂ : cup Y r s (cocycleClass _ r φ) (cocycleClass _ s ψ) =
      cocycleClass _ (r + s) (cupCocycle r s (r + s) rfl φ ψ) :=
    cupProduct_cocycleClass r s (r + s) rfl φ ψ
  rw [h₁, h₂, pullback_cocycleClass]
  congr 1
  apply Subtype.ext
  apply cochain_ext
  intro c
  have hp : ∀ k (χ : (SingularCochains.complex Y intCoeff).X k),
      toCochain k ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f k χ) =
        SingularCapProduct.pullback f.hom k (toCochain k χ) := fun _ _ => LinearMap.ext fun _ => rfl
  change toCochain (r + s) (ofCochain (r + s) (cupChain r s (r + s) rfl
      (toCochain r ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f r φ.1))
      (toCochain s ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f s ψ.1)))) c =
    toCochain (r + s) ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f (r + s)
      (ofCochain (r + s) (cupChain r s (r + s) rfl (toCochain r φ.1) (toCochain s ψ.1)))) c
  rw [hp, hp, hp, ← pullback_cupChain, toCochain_ofCochain, toCochain_ofCochain]

end Naturality

end SingularIntegralCohomology

end
