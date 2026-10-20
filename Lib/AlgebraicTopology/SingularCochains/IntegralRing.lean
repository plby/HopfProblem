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
import Lib.AlgebraicTopology.SingularCochains.Vanishing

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

/-! ## Naturality of evaluation, functoriality and homotopy invariance of pullback -/

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- Pullback sends the class of a cocycle to the class of the pulled-back cocycle. -/
theorem pullback_cocycleClass {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (φ : CochainCocycle.Cocycle (complex Y (AddCommGrpCat.of ℤ)) r) :
    pullback f r (CochainCocycle.cocycleClass _ r φ) =
      CochainCocycle.cocycleClass _ r
        (CochainCocycle.mapCocycle r (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) φ) :=
  CochainCocycle.cohomologyHom_cocycleClass r _ φ

/-- Pushforward sends the class of a cycle to the class of the pushed-forward cycle. -/
theorem pushforward_cycleClass {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (c : HomologicalComplex.ChainCycleLift.Cycle (chains X) r) :
    pushforward f r (HomologicalComplex.ChainCycleLift.cycleClass _ r c) =
      HomologicalComplex.ChainCycleLift.cycleClass _ r
        (HomologicalComplex.ChainCycleLift.mapCycles
          (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ ℤ)).map f) r c) :=
  HomologicalComplex.ChainCycleLift.homologyMap_cycleClass _ r c

/-- Kronecker evaluation is natural: `⟨f^* a, z⟩ = ⟨a, f_* z⟩`. -/
theorem evaluation_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (a : Coh Y r) (z : Hom X r) :
    evaluation X r (pullback f r a) z = evaluation Y r a (pushforward f r z) := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ r a
  obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ r z
  rw [pullback_cocycleClass, pushforward_cycleClass, evaluation_cocycleClass,
    evaluation_cocycleClass, HomologicalComplex.ChainCycleLift.mapCycles_val]
  rfl

/-- In positive degree the Kronecker evaluation is the local universal-coefficient
evaluation. -/
theorem evaluation_eq_localUCT (X : TopCat.{0}) (k : ℕ)
    (a : Coh X (k+1)) (z : Hom X (k+1)) :
    evaluation X (k+1) a z =
      DualEvaluation.LocalUCT.cohomologyEvaluationLinear (chains X) k a z := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ (k+1) a
  obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ (k+1) z
  rw [evaluation_cocycleClass, DualEvaluation.LocalUCT.cohomologyEvaluationLinear_apply]
  change _ = DualEvaluation.cohomologyEvaluation (AddCommGrpCat.of ℤ) (chains X) k
    (DualEvaluation.positiveCocycleClass _ k (CochainCocycle.ofCocycle _ (k+1) φ))
      (HomologicalComplex.ChainCycleLift.cycleClass _ (k+1) c)
  rw [DualEvaluation.cohomologyEvaluation_cocycle_cycle,
    DualEvaluation.positiveCocycleValue_eq_literal_val]
  rfl

/-- Homotopic maps induce the same pullback on integral cohomology. -/
theorem pullback_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) (r : ℕ) :
    pullback f r = pullback g r := by
  unfold pullback
  rw [SingularCochains.homologyMap_eq_of_homotopy (AddCommGrpCat.of ℤ) H r]

/-- Pullback along the identity is the identity. -/
theorem pullback_id (X : TopCat.{0}) (r : ℕ) : pullback (𝟙 X) r = LinearMap.id := by
  apply LinearMap.ext
  intro a
  change (HomologicalComplex.homologyMap
    (SingularCochains.pullback (AddCommGrpCat.of ℤ) (ContinuousMap.id X)) r).hom a = a
  rw [SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
  rfl

/-- Pullback along a composite is the composite of the pullbacks in the opposite order. -/
theorem pullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (r : ℕ) :
    pullback (f ≫ g) r = (pullback f r).comp (pullback g r) := by
  apply LinearMap.ext
  intro a
  change (HomologicalComplex.homologyMap
    (SingularCochains.pullback (AddCommGrpCat.of ℤ) (g.hom.comp f.hom)) r).hom a = _
  rw [SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- The integral cohomology of a point vanishes in positive degrees. -/
theorem pointCohSucc_subsingleton (r : ℕ) : Subsingleton (Coh (TopCat.of PUnit) (r+1)) :=
  SingularCochains.pointCohomology_subsingleton (AddCommGrpCat.of ℤ) (r+1) (Nat.succ_ne_zero r)

/-- Pushforward on integral homology is the singular homology map. -/
theorem pushforward_eq_singularHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) :
    pushforward f r = SingularMayerVietoris.singularHomologyMap f.hom r := rfl

end SingularIntegralCohomology

/-! ## Cup descent and categorical representatives -/

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- A categorical cycle of the cochain complex as a concrete cocycle. -/
def categoricalCocycle (X : TopCat.{0}) (p : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p) :
    CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) p :=
  CochainCocycle.mkCocycle _ p ((complex X (AddCommGrpCat.of ℤ)).iCycles p a) (by
    have h := ConcreteCategory.congr_hom ((complex X (AddCommGrpCat.of ℤ)).iCycles_d p (p+1)) a
    rw [ConcreteCategory.comp_apply] at h
    exact h)

theorem categoricalCocycle_val (X : TopCat.{0}) (p : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p) :
    (categoricalCocycle X p a).val = (complex X (AddCommGrpCat.of ℤ)).iCycles p a := rfl

/-- The class of the concrete cocycle of a categorical cycle is its categorical homology
class. -/
theorem categoricalCocycle_class (X : TopCat.{0}) (p : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p) :
    CochainCocycle.cocycleClass _ p (categoricalCocycle X p a) =
      (complex X (AddCommGrpCat.of ℤ)).homologyπ p a := by
  let S := (complex X (AddCommGrpCat.of ℤ)).sc p
  have hinj : Function.Injective S.iCycles :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have h : S.abCyclesIso.inv (CochainCocycle.ofCocycle _ p (categoricalCocycle X p a)) = a :=
    hinj (S.abCyclesIso_inv_apply_iCycles _)
  change S.homologyπ (S.abCyclesIso.inv (CochainCocycle.ofCocycle _ p (categoricalCocycle X p a))) =
    S.homologyπ a
  rw [h]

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

/-- The cup product of two cocycles is a cocycle. -/
theorem cupCochain_closed (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p)
    (b : (complex X (AddCommGrpCat.of ℤ)).cycles q) :
    (complex X (AddCommGrpCat.of ℤ)).d (p+q) (p+q+1)
      (cupCochain X p q ((complex X (AddCommGrpCat.of ℤ)).iCycles p a)
        ((complex X (AddCommGrpCat.of ℤ)).iCycles q b)) = 0 := by
  have h := (SingularCapProduct.cupCocycle p q (p+q) rfl (categoricalCocycle X p a)
    (categoricalCocycle X q b)).2
  rw [SingularCapProduct.cupCocycle_val, AddMonoidHom.mem_ker] at h
  refine (congrArg (fun x => (complex X (AddCommGrpCat.of ℤ)).d (p+q) (p+q+1) x)
    (ofCochain_cupChain X p q ((complex X (AddCommGrpCat.of ℤ)).iCycles p a)
      ((complex X (AddCommGrpCat.of ℤ)).iCycles q b))).symm.trans h

/-- The cup product of two categorical cocycles, as a categorical cocycle. -/
def cupCycle (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p)
    (b : (complex X (AddCommGrpCat.of ℤ)).cycles q) :
    (complex X (AddCommGrpCat.of ℤ)).cycles (p+q) :=
  ((complex X (AddCommGrpCat.of ℤ)).sc (p+q)).abCyclesIso.inv
    (CochainCocycle.ofCocycle _ (p+q) (CochainCocycle.mkCocycle _ (p+q)
      (cupCochain X p q ((complex X (AddCommGrpCat.of ℤ)).iCycles p a)
        ((complex X (AddCommGrpCat.of ℤ)).iCycles q b)) (cupCochain_closed X p q a b)))

theorem cupCycle_cochain (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p)
    (b : (complex X (AddCommGrpCat.of ℤ)).cycles q) :
    (complex X (AddCommGrpCat.of ℤ)).iCycles (p+q) (cupCycle X p q a b) =
      cupCochain X p q ((complex X (AddCommGrpCat.of ℤ)).iCycles p a)
        ((complex X (AddCommGrpCat.of ℤ)).iCycles q b) :=
  ((complex X (AddCommGrpCat.of ℤ)).sc (p+q)).abCyclesIso_inv_apply_iCycles _

/-- The cup product of two classes is represented by the cup product of representatives. -/
theorem cup_representative (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of ℤ)).cycles p)
    (b : (complex X (AddCommGrpCat.of ℤ)).cycles q) :
    cup X p q ((complex X (AddCommGrpCat.of ℤ)).homologyπ p a)
      ((complex X (AddCommGrpCat.of ℤ)).homologyπ q b) =
    (complex X (AddCommGrpCat.of ℤ)).homologyπ (p+q) (cupCycle X p q a b) := by
  rw [← categoricalCocycle_class, ← categoricalCocycle_class, ← categoricalCocycle_class]
  change SingularCapProduct.cupProduct X p q (p+q) rfl _ _ = _
  rw [SingularCapProduct.cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  rw [SingularCapProduct.cupCocycle_val]
  exact (ofCochain_cupChain X p q _ _).trans (cupCycle_cochain X p q a b).symm

theorem cup_eq_cupProduct (X : TopCat.{0}) (p q : ℕ) :
    cup X p q = (addMonoidHomLequivInt ℤ).toLinearMap.comp
      (SingularCapProduct.cupProduct X p q (p+q) rfl).toIntLinearMap := rfl

end SingularIntegralCohomology

/-! ## Associativity and the constant unit -/

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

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

theorem unitClass_representative (X : TopCat.{0}) :
    unitClass X = CochainCocycle.cocycleClass _ 0
      (CochainCocycle.mkCocycle _ 0 (unitCochain X) (unitCochain_closed X)) := rfl

/-- Associativity of the cup product of cochains: both sides evaluate a simplex on its
consecutive front, middle and back faces. -/
theorem cupCochain_assoc (X : TopCat.{0}) (p q r : ℕ)
    (a : Cochains X (AddCommGrpCat.of ℤ) p)
    (b : Cochains X (AddCommGrpCat.of ℤ) q)
    (c : Cochains X (AddCommGrpCat.of ℤ) r) :
    (Nat.add_assoc p q r ▸ cupCochain X (p+q) r (cupCochain X p q a b) c) =
      cupCochain X p (q+r) a (cupCochain X q r b c) := by
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) (p+(q+r)) fun σ => ?_
  rw [cast_cochain_simplex, cupCochain_simplex, cupCochain_simplex, cupCochain_simplex,
    cupCochain_simplex, mul_assoc]
  simp only [frontFace_eq_simplexMap, backFace_eq_simplexMap,
    SingularCapProduct.comp_simplexMap_comp_simplexMap]
  congr 2
  all_goals
    apply congrArg
    apply simplexChain_comp_simplexMap_congr
    intro i
    simp
    try omega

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

/-- The unit cochain is a right unit for the cup product of cochains. -/
theorem cup_unitCochain (X : TopCat.{0}) (p : ℕ)
    (a : Cochains X (AddCommGrpCat.of ℤ) p) :
    cupCochain X p 0 a (unitCochain X) = a := by
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) p fun σ => ?_
  refine (cupCochain_simplex X p 0 a (unitCochain X) σ).trans ?_
  rw [unitCochain_simplex, mul_one, frontFace_eq_simplexMap]
  have h := simplexChain_comp_simplexMap_congr X σ
    (fun j : Fin (p+1) => (⟨j.val, by omega⟩ : Fin (p+0+1))) id (fun i => rfl)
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

/-- A transported cup product of cochains is the linear cup product in the target degree. -/
theorem toCochain_cast_cupCochain (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (a : Cochains X (AddCommGrpCat.of ℤ) p) (b : Cochains X (AddCommGrpCat.of ℤ) q) :
    SingularCapProduct.toCochain n (h ▸ cupCochain X p q a b) =
      SingularCapProduct.cupChain p q n h (SingularCapProduct.toCochain p a)
        (SingularCapProduct.toCochain q b) := by
  subst h
  exact cupCochain_toCochain X p q a b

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

/-- Associativity of the cup product on cohomology. -/
theorem cup_assoc (X : TopCat.{0}) (p q r : ℕ)
    (a : Coh X p) (b : Coh X q) (c : Coh X r) :
    (Nat.add_assoc p q r ▸ cup X (p+q) r (cup X p q a b) c) =
      cup X p (q+r) a (cup X q r b c) := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ p a
  obtain ⟨ψ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ q b
  obtain ⟨χ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ r c
  rw [cup_cocycleClass, cup_cocycleClass, cup_cocycleClass, cup_cocycleClass, cast_cocycleClass]
  congr 1
  apply Subtype.ext
  rw [cast_cocycle_val]
  exact cupCochain_assoc X p q r φ.1 ψ.1 χ.1

/-- The unit class is a left unit. -/
theorem unitClass_cup (X : TopCat.{0}) (p : ℕ) (a : Coh X p) :
    (Nat.zero_add p ▸ cup X 0 p (unitClass X) a) = a := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ p a
  rw [unitClass, cup_cocycleClass, cast_cocycleClass]
  congr 1
  apply Subtype.ext
  rw [cast_cocycle_val]
  exact unitCochain_cup X p φ.1

/-- The unit class is a right unit. -/
theorem cup_unitClass (X : TopCat.{0}) (p : ℕ) (a : Coh X p) :
    cup X p 0 a (unitClass X) = a := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ p a
  rw [unitClass, cup_cocycleClass]
  congr 1
  apply Subtype.ext
  exact cup_unitCochain X p φ.1

/-- Pullback of cochains commutes with the cup product of cochains. -/
theorem pullback_cupCochain {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : Cochains Y (AddCommGrpCat.of ℤ) p) (b : Cochains Y (AddCommGrpCat.of ℤ) q) :
    ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f (p+q) (cupCochain Y p q a b) :
      Cochains X (AddCommGrpCat.of ℤ) (p+q)) =
      cupCochain X p q ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f p a)
        ((SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom).f q b) := by
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) (p+q) fun σ => ?_
  rw [SingularCochains.pullback_simplex, cupCochain_simplex]
  refine Eq.trans ?_ (cupCochain_simplex X p q _ _ σ).symm
  rw [SingularCochains.pullback_simplex, SingularCochains.pullback_simplex,
    ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]

/-- Pullback is multiplicative on cohomology. -/
theorem pullback_cup {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : Coh Y p) (b : Coh Y q) :
    pullback f (p+q) (cup Y p q a b) = cup X p q (pullback f p a) (pullback f q b) := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ p a
  obtain ⟨ψ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ q b
  rw [cup_cocycleClass, pullback_cocycleClass, pullback_cocycleClass, pullback_cocycleClass,
    cup_cocycleClass]
  congr 1
  apply Subtype.ext
  exact pullback_cupCochain f p q φ.1 ψ.1

/-- Pullback preserves the unit class. -/
theorem pullback_unitClass {X Y : TopCat.{0}} (f : X ⟶ Y) :
    pullback f 0 (unitClass Y) = unitClass X := by
  rw [unitClass, unitClass, pullback_cocycleClass]
  congr 1
  apply Subtype.ext
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) 0 fun σ => ?_
  exact (SingularCochains.pullback_simplex _ _ 0 (unitCochain Y) σ).trans
    ((unitCochain_simplex Y _).trans (unitCochain_simplex X σ).symm)

/-- The unit class takes the value `1` on every point class. -/
theorem unitClass_period (X : TopCat.{0}) (x : X) :
    evaluation X 0 (unitClass X) (SingularHomology.pointClass x) = 1 :=
  (evaluation_cocycleClass X 0 _ (SingularHomology.pointCycle x)).trans
    (unitCochain_simplex X _)

end SingularIntegralCohomology

/-! ## The total cup ring and its pullback algebra maps -/

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- A class transported along an equality of degrees is heterogeneously equal to itself. -/
theorem cast_coh_heq (X : TopCat.{0}) {m m' : ℕ} (h : m = m') (a : Coh X m) :
    HEq (h ▸ a : Coh X m') a := by
  subst h; rfl

/-- The cup product makes `⨁ᵣ Hʳ(X; ℤ)` a graded ring with unit the unit class. -/
instance gradedRing (X : TopCat.{0}) : DirectSum.GRing (fun n => Coh X n) where
  mul {i j} a b := cup X i j a b
  one := unitClass X
  mul_zero {i j} a := (cup X i j a).map_zero
  zero_mul {i j} b := LinearMap.congr_fun (cup X i j).map_zero b
  mul_add {i j} a b c := (cup X i j a).map_add b c
  add_mul {i j} a b c := LinearMap.congr_fun ((cup X i j).map_add a b) c
  one_mul a := Sigma.ext (zero_add _)
    ((cast_coh_heq X (Nat.zero_add a.1) _).symm.trans (heq_of_eq (unitClass_cup X a.1 a.2)))
  mul_one a := Sigma.ext (add_zero _) (heq_of_eq (cup_unitClass X a.1 a.2))
  mul_assoc a b c := Sigma.ext (add_assoc _ _ _)
    ((cast_coh_heq X (Nat.add_assoc a.1 b.1 c.1) _).symm.trans
      (heq_of_eq (cup_assoc X a.1 b.1 c.1 a.2 b.2 c.2)))
  gnpow n {i} a := @GradedMonoid.GMonoid.gnpowRec ℕ (fun n => Coh X n) _
    ⟨fun a b => cup X _ _ a b⟩ ⟨unitClass X⟩ n i a
  gnpow_zero' a := @GradedMonoid.GMonoid.gnpowRec_zero ℕ (fun n => Coh X n) _
    ⟨fun a b => cup X _ _ a b⟩ ⟨unitClass X⟩ a
  gnpow_succ' n a := @GradedMonoid.GMonoid.gnpowRec_succ ℕ (fun n => Coh X n) _
    ⟨fun a b => cup X _ _ a b⟩ ⟨unitClass X⟩ n a
  natCast n := n • unitClass X
  natCast_zero := zero_smul ℕ (unitClass X)
  natCast_succ n := succ_nsmul (unitClass X) n
  intCast z := z • unitClass X
  intCast_ofNat n := natCast_zsmul (unitClass X) n
  intCast_negSucc_ofNat n := negSucc_zsmul (unitClass X) n

theorem gradedRing_mul (X : TopCat.{0}) (p q : ℕ) (a : Coh X p) (b : Coh X q) :
    GradedMonoid.GMul.mul a b = cup X p q a b := rfl

theorem gradedRing_one (X : TopCat.{0}) :
    (1 : Total X) = DirectSum.of (fun r => Coh X r) 0 (unitClass X) := rfl

theorem gradedRing_intCast (X : TopCat.{0}) (z : ℤ) :
    (z : Total X) = DirectSum.of (fun r => Coh X r) 0 (z • unitClass X) := rfl

/-- Pullback preserves the unit of the total cup ring. -/
theorem totalPullback_one {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (fun n => (DirectSum.of (fun n => Coh X n) n).comp (pullback f n).toAddMonoidHom) 0
      (GradedMonoid.GOne.one : Coh Y 0) = 1 := by
  change DirectSum.of (fun n => Coh X n) 0 (pullback f 0 (unitClass Y)) = 1
  rw [pullback_unitClass]
  rfl

/-- Pullback is multiplicative on homogeneous elements of the total cup ring. -/
theorem totalPullback_mul {X Y : TopCat.{0}} (f : X ⟶ Y) {i j : ℕ} (a : Coh Y i) (b : Coh Y j) :
    (fun n => (DirectSum.of (fun n => Coh X n) n).comp (pullback f n).toAddMonoidHom) (i + j)
      (GradedMonoid.GMul.mul a b) =
    (fun n => (DirectSum.of (fun n => Coh X n) n).comp (pullback f n).toAddMonoidHom) i a *
      (fun n => (DirectSum.of (fun n => Coh X n) n).comp (pullback f n).toAddMonoidHom) j b := by
  change DirectSum.of (fun n => Coh X n) (i + j) (pullback f (i + j) (cup Y i j a b)) =
    DirectSum.of (fun n => Coh X n) i (pullback f i a) *
      DirectSum.of (fun n => Coh X n) j (pullback f j b)
  rw [DirectSum.of_mul_of, pullback_cup]
  rfl

/-- Pullback along `f : X → Y` as a homomorphism of integral algebras `H*(Y) → H*(X)`. -/
def totalPullback {X Y : TopCat.{0}} (f : X ⟶ Y) : Total Y →ₐ[ℤ] Total X :=
  (DirectSum.toSemiring
    (fun n => (DirectSum.of (fun n => Coh X n) n).comp (pullback f n).toAddMonoidHom)
    (totalPullback_one f) (fun a b => totalPullback_mul f a b)).toIntAlgHom

theorem totalPullback_of {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (x : Coh Y n) :
    totalPullback f (DirectSum.of (fun n => Coh Y n) n x) =
      DirectSum.of (fun n => Coh X n) n (pullback f n x) := by
  unfold totalPullback
  rw [RingHom.toIntAlgHom_apply, DirectSum.toSemiring_of]
  rfl

theorem totalPullback_id (X : TopCat.{0}) : totalPullback (𝟙 X) = AlgHom.id ℤ (Total X) := by
  apply AlgHom.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a => rw [totalPullback_of, pullback_id]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem totalPullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalPullback (f ≫ g) = (totalPullback f).comp (totalPullback g) := by
  apply AlgHom.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
    rw [AlgHom.comp_apply, totalPullback_of, totalPullback_of, totalPullback_of, pullback_comp]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end SingularIntegralCohomology

/-! ## Canonical evaluation isomorphisms -/

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- A degree-zero cocycle of the additive dual is a closed functional on chains. -/
theorem zeroCocycle_isClosed (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (a : CochainCocycle.Cocycle (dualComplex (AddCommGrpCat.of ℤ) K) 0) :
    DualEvaluation.IsClosedFunctional (AddCommGrpCat.of ℤ) K 0
      (DualEvaluation.cochainLinear (AddCommGrpCat.of ℤ) K 0 a.1) := by
  intro b
  have h := congrArg (fun φ => DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ) K 1 φ b)
    (CochainCocycle.cocycle_condition _ 0 a)
  simp only [DualEvaluation.dualComplex_d_apply_apply] at h
  exact h

/-- Evaluation of degree-zero cocycles on degree-zero homology. -/
def zeroCocycleEvaluation (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    CochainCocycle.Cocycle (dualComplex (AddCommGrpCat.of ℤ) K) 0 →+ Module.Dual ℤ (K.homology 0) where
  toFun a := DualEvaluation.evaluationOfClosed (AddCommGrpCat.of ℤ) K 0
    (DualEvaluation.cochainLinear (AddCommGrpCat.of ℤ) K 0 a.1) (zeroCocycle_isClosed K a)
  map_zero' := by
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective K 0 z
    rw [DualEvaluation.evaluationOfClosed_cycleClass]
    rfl
  map_add' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective K 0 z
    rw [LinearMap.add_apply, DualEvaluation.evaluationOfClosed_cycleClass,
      DualEvaluation.evaluationOfClosed_cycleClass, DualEvaluation.evaluationOfClosed_cycleClass]
    rfl

/-- The degree-zero evaluation map `H⁰(Hom(K, ℤ)) → Hom(H₀(K), ℤ)`. -/
def dualEvaluationZeroHom (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    (dualComplex (AddCommGrpCat.of ℤ) K).homology 0 →ₗ[ℤ] Module.Dual ℤ (K.homology 0) :=
  (CochainCocycle.cohomologyDescZero _ (zeroCocycleEvaluation K)).toIntLinearMap

theorem dualEvaluationZeroHom_class (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (a : CochainCocycle.Cocycle (dualComplex (AddCommGrpCat.of ℤ) K) 0)
    (z : HomologicalComplex.ChainCycleLift.Cycle K 0) :
    dualEvaluationZeroHom K (CochainCocycle.cocycleClass _ 0 a)
      (HomologicalComplex.ChainCycleLift.cycleClass K 0 z) =
      DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ) K 0 a.val z.val := by
  change CochainCocycle.cohomologyDescZero _ (zeroCocycleEvaluation K)
    (CochainCocycle.cocycleClass _ 0 a) (HomologicalComplex.ChainCycleLift.cycleClass K 0 z) = _
  rw [CochainCocycle.cohomologyDescZero_cocycleClass]
  exact DualEvaluation.evaluationOfClosed_cycleClass _ _ _ _ (zeroCocycle_isClosed K a) z

/-- Every degree-zero chain is a cycle. -/
def zeroCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (c : K.X 0) :
    HomologicalComplex.ChainCycleLift.Cycle K 0 :=
  HomologicalComplex.ChainCycleLift.mkCycle K 0 c (by rw [K.shape 0 (0-1) (by simp)]; rfl)

/-- Degree-zero evaluation is bijective: a degree-zero cocycle is a functional on chains killing
boundaries, which is the same as a functional on `H₀`. -/
theorem dualEvaluationZeroHom_bijective (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    Function.Bijective (dualEvaluationZeroHom K) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := CochainCocycle.cocycleClass_surjective _ 0 x
    rw [CochainCocycle.cocycleClass_eq_zero_iff_zero]
    apply AddMonoidHom.ext
    intro c
    have h := LinearMap.congr_fun hx (HomologicalComplex.ChainCycleLift.cycleClass K 0 (zeroCycle K c))
    rw [dualEvaluationZeroHom_class] at h
    exact h
  · intro f
    let g : K.X 0 →+ ℤ :=
      { toFun := fun c => f (HomologicalComplex.ChainCycleLift.cycleClass K 0 (zeroCycle K c))
        map_zero' := by
          have e : zeroCycle K 0 = 0 := Subtype.ext rfl
          rw [e, map_zero, map_zero]
        map_add' := fun c c' => by
          have e : zeroCycle K (c + c') = zeroCycle K c + zeroCycle K c' := Subtype.ext rfl
          rw [e, map_add, map_add] }
    let φ0 : (dualComplex (AddCommGrpCat.of ℤ) K).X 0 := by
      change ((K.X 0 : Type) →+ ℤ)
      exact g
    have hclosed : (dualComplex (AddCommGrpCat.of ℤ) K).d 0 1 φ0 = 0 := by
      apply AddMonoidHom.ext
      intro b
      change f (HomologicalComplex.ChainCycleLift.cycleClass K 0 (zeroCycle K ((K.d 1 0).hom b))) = 0
      rw [(HomologicalComplex.ChainCycleLift.cycleClass_eq_zero_iff K 0 _).mpr ⟨b, rfl⟩, map_zero]
    refine ⟨CochainCocycle.cocycleClass _ 0 (CochainCocycle.mkCocycle _ 0 _ hclosed), ?_⟩
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective K 0 z
    rw [dualEvaluationZeroHom_class]
    change f (HomologicalComplex.ChainCycleLift.cycleClass K 0 (zeroCycle K c.1)) = _
    congr 2

/-- The degree-zero evaluation isomorphism `H⁰(Hom(K, ℤ)) ≅ Hom(H₀(K), ℤ)`. -/
def dualEvaluationZero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    (dualComplex (AddCommGrpCat.of ℤ) K).homology 0 ≃ₗ[ℤ] Module.Dual ℤ (K.homology 0) :=
  LinearEquiv.ofBijective (dualEvaluationZeroHom K) (dualEvaluationZeroHom_bijective K)

theorem dualEvaluationZero_representative (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (a : CochainCocycle.Cocycle (dualComplex (AddCommGrpCat.of ℤ) K) 0)
    (z : HomologicalComplex.ChainCycleLift.Cycle K 0) :
    dualEvaluationZero K (CochainCocycle.cocycleClass _ 0 a)
      (HomologicalComplex.ChainCycleLift.cycleClass K 0 z) =
      DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ) K 0 a.val z.val :=
  dualEvaluationZeroHom_class K a z

/-- The degree-zero Kronecker evaluation of a space is an isomorphism. -/
def evaluationZeroEquiv (X : TopCat.{0}) : Coh X 0 ≃ₗ[ℤ] Module.Dual ℤ (Hom X 0) :=
  dualEvaluationZero (chains X)

theorem evaluationZeroEquiv_apply (X : TopCat.{0}) (a : Coh X 0) :
    evaluationZeroEquiv X a = evaluation X 0 a := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ 0 a
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ 0 z
  rw [evaluation_cocycleClass]
  exact dualEvaluationZero_representative (chains X) φ c

/-- In positive degree the Kronecker evaluation is an isomorphism when the homology one degree
lower is free (the zero-`Ext` case of the universal coefficient theorem). -/
theorem evaluation_succ_bijective (X : TopCat.{0}) (k : ℕ) [Module.Free ℤ (Hom X k)] :
    Function.Bijective (evaluation X (k+1)) := by
  have : ∀ n, Module.Free ℤ ((chains X).X n) :=
    fun n => DualEvaluation.LocalUCT.singularChains_free X n
  have : Module.Projective ℤ ((chains X).homology k) := Module.Projective.of_free
  have hiso := DualEvaluation.LocalUCT.cohomologyEvaluationLinear_isIso_of_free_of_projective
    (chains X) k
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp hiso
  have heq : ⇑(evaluation X (k+1)) =
      ⇑(DualEvaluation.LocalUCT.cohomologyEvaluationLinear (chains X) k) := by
    funext a
    exact LinearMap.ext fun z => evaluation_eq_localUCT X k a z
  rw [heq]
  exact hb

def evaluationSuccEquiv (X : TopCat.{0}) (k : ℕ) [Module.Free ℤ (Hom X k)] :
    Coh X (k+1) ≃ₗ[ℤ] Module.Dual ℤ (Hom X (k+1)) :=
  LinearEquiv.ofBijective (evaluation X (k+1)) (evaluation_succ_bijective X k)

theorem evaluationSuccEquiv_apply (X : TopCat.{0}) (k : ℕ) [Module.Free ℤ (Hom X k)]
    (a : Coh X (k+1)) : evaluationSuccEquiv X k a = evaluation X (k+1) a := rfl

/-- The Kronecker evaluation of the torus is an isomorphism in every degree, since all torus
homology groups are free. -/
def torusEvaluationEquiv (n r : ℕ) :
    Coh (torus n) r ≃ₗ[ℤ] Module.Dual ℤ (Hom (torus n) r) :=
  match r with
  | 0 => evaluationZeroEquiv (torus n)
  | k + 1 =>
    haveI : Module.Free ℤ (Hom (torus n) k) := PeriodTorusHigherHomology.productTorus_homology_free n k
    evaluationSuccEquiv (torus n) k

theorem torusEvaluationEquiv_apply (n r : ℕ) (a : Coh (torus n) r) :
    torusEvaluationEquiv n r a = evaluation (torus n) r a := by
  cases r with
  | zero => exact evaluationZeroEquiv_apply (torus n) a
  | succ k => rfl

end SingularIntegralCohomology

/-! ## The positive circle generator -/

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- The one-dimensional torus is the circle. -/
def circleTorusOne : torus 1 ≃ₜ circle where
  toFun x := x 0
  invFun x := fun _ => x
  left_inv x := by ext j; exact congrArg x (Fin.eq_zero j).symm
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ => continuous_id

theorem circleTorusOne_positiveLoop :
    pushforward (TopCat.ofHom ⟨circleTorusOne, circleTorusOne.continuous⟩) 1
      (PeriodTorusHigherHomology.coordinateH1 1 (fun _ => 1)) =
      SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop := by
  have hv : (fun _ : Fin 1 => (1 : ℤ)) = (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) := by
    funext i
    rw [Fin.eq_zero i, Pi.single_eq_same]
  rw [hv, PeriodTorusHigherHomology.coordinateH1_single,
    ← PeriodTorusHigherHomology.coordinateCircleMap_positiveHomology]
  change SingularMayerVietoris.singularHomologyMap ⟨circleTorusOne, circleTorusOne.continuous⟩ 1
    (SingularMayerVietoris.singularHomologyMap
      (PeriodTorusHigherHomology.coordinateCircleMap (Pi.single (0 : Fin 1) (1 : ℤ))) 1
      (SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop)) = _
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp]
  have hid : (⟨circleTorusOne, circleTorusOne.continuous⟩ :
      C(PeriodTorusHigherHomology.ProductTorus 1, AddCircle (1 : ℝ))).comp
      (PeriodTorusHigherHomology.coordinateCircleMap (Pi.single (0 : Fin 1) (1 : ℤ))) =
        ContinuousMap.id _ := by
    ext x
    change (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0 • x = x
    rw [Pi.single_eq_same, one_zsmul]
  rw [hid, SingularHomology.singularHomologyMap_id]
  rfl

/-- The positive loop class generates `H₁(S¹)`: it corresponds to `1` under `H₁(S¹) ≅ ℤ`. -/
theorem circleHomologyOneEquiv_positiveLoop :
    SingularHomology.circleHomologyOneEquiv
      (SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop) = 1 := by
  rw [SingularHomology.circleHomologyOneEquiv_apply,
    ← PeriodTorusHigherHomology.positiveCircleCross_pointClass,
    PeriodTorusHigherHomology.circleBoundary_positiveCircleCross]
  exact SingularHomology.connectedHomologyZeroEquiv_pointClass ()

/-- A functional on `H₁(S¹)` is determined by its value on the positive loop class. -/
theorem circle_dual_apply (f : Module.Dual ℤ (Hom circle 1)) (z : Hom circle 1) :
    f z = SingularHomology.circleHomologyOneEquiv z *
      f (SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop) := by
  let e := SingularHomology.circleHomologyOneEquiv
  let g : ℤ →ₗ[ℤ] ℤ := f.comp e.symm.toLinearMap
  have hg : ∀ k : ℤ, g k = k * g 1 := fun k => by
    conv_lhs => rw [← mul_one k, ← smul_eq_mul]
    rw [map_smul, smul_eq_mul]
  have h1 : e.symm 1 =
      SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop :=
    (LinearEquiv.symm_apply_eq e).mpr circleHomologyOneEquiv_positiveLoop.symm
  have hz : f z = g (e z) := by
    exact congrArg f (LinearEquiv.symm_apply_apply e z).symm
  rw [hz, hg]
  change e z * f (e.symm 1) = _
  rw [h1]

instance circle_homology_zero_free : Module.Free ℤ (Hom circle 0) :=
  Module.Free.of_equiv (SingularHomology.connectedHomologyZeroEquiv (AddCircle (1 : ℝ))).symm

instance circle_homology_one_free : Module.Free ℤ (Hom circle 1) :=
  Module.Free.of_equiv SingularHomology.circleHomologyOneEquiv.symm

/-- The coordinate functional `H₁(S¹) ≅ ℤ`. -/
def circleH1Functional : Module.Dual ℤ (Hom circle 1) :=
  SingularHomology.circleHomologyOneEquiv.toLinearMap

/-- The class `e ∈ H¹(S¹)` dual to the positive loop. -/
def circleGenerator : Coh circle 1 :=
  (evaluationSuccEquiv circle 0).symm circleH1Functional

theorem circleGenerator_period : evaluation circle 1 circleGenerator
    (SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop) = 1 := by
  have h := LinearEquiv.apply_symm_apply (evaluationSuccEquiv circle 0) circleH1Functional
  exact (LinearMap.congr_fun h _).trans circleHomologyOneEquiv_positiveLoop

theorem circleGenerator_unique (a : Coh circle 1)
    (ha : evaluation circle 1 a
      (SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop) = 1) :
    a = circleGenerator := by
  apply (evaluationSuccEquiv circle 0).injective
  apply LinearMap.ext
  intro z
  change evaluation circle 1 a z = evaluation circle 1 circleGenerator z
  rw [circle_dual_apply (evaluation circle 1 a), circle_dual_apply (evaluation circle 1 circleGenerator),
    ha, circleGenerator_period]

theorem circleCoh_two_subsingleton : Subsingleton (Coh circle 2) := by
  have : Subsingleton (Hom circle 2) := SingularHomology.circle_homology_subsingleton 0
  have : Subsingleton (Module.Dual ℤ (Hom circle 2)) := by
    constructor
    intro f g
    apply LinearMap.ext
    intro z
    rw [Subsingleton.elim z 0, map_zero, map_zero]
  exact (evaluationSuccEquiv circle 1).injective.subsingleton

theorem circleGenerator_sq : cup circle 1 1 circleGenerator circleGenerator = 0 :=
  @Subsingleton.elim _ circleCoh_two_subsingleton _ _

end SingularIntegralCohomology

end
