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

end
