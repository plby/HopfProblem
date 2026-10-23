/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization

/-!
# Coefficient presentations of the integral cohomology ring

For a ring `R` with a ring isomorphism `θ : R ≃+* ℤ`, postcomposing cochains with `θ` identifies
`H*(X; R)` with `H*(X; ℤ)` in every degree; the identification carries the `R`-valued
front–back cup product, unit, pullback and evaluation to the integral ones and is natural.  The
case `R = ULift ℤ` is the small coefficient group of the universal-coefficient interface.
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- Singular cohomology with coefficients in `R`. -/
abbrev CoefficientCoh (R : Type) [Ring R] (X : TopCat.{0}) (r : ℕ) : Type :=
  (complex X (AddCommGrpCat.of R)).homology r

/-- Postcomposition of cochains with `θ`, in one degree. -/
def coefficientCochainEquiv {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ) :
    Cochains X (AddCommGrpCat.of R) r ≃+ Cochains X (AddCommGrpCat.of ℤ) r where
  toFun a := (θ.toAddEquiv.toAddMonoidHom).comp a
  invFun b := (θ.symm.toAddEquiv.toAddMonoidHom).comp b
  left_inv a := by ext c; exact θ.symm_apply_apply (a c)
  right_inv b := by ext c; exact θ.apply_symm_apply (b c)
  map_add' a b := by ext c; exact map_add θ (a c) (b c)

/-- The cochain-complex isomorphism `C*(X; R) ≅ C*(X; ℤ)` induced by `θ`. -/
def coefficientComplexIso {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    complex X (AddCommGrpCat.of R) ≅ complex X (AddCommGrpCat.of ℤ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => (coefficientCochainEquiv θ X r).toAddCommGrpIso)
    (by
      intro i j _
      ext a
      rfl)

theorem coefficientComplexIso_apply {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : Cochains X (AddCommGrpCat.of R) r) (c : (chains X).X r) :
    DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ) (chains X) r
      ((coefficientComplexIso θ X).hom.f r a) c = θ (a c) := rfl

/-- The coefficient comparison `H^r(X; R) ≅ H^r(X; ℤ)`. -/
def coefficientEquiv {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ) :
    CoefficientCoh R X r ≃ₗ[ℤ] Coh X r :=
  ((HomologicalComplex.homologyFunctor _ _ r).mapIso (coefficientComplexIso θ X)).addCommGroupIsoToAddEquiv.toIntLinearEquiv

theorem coefficientEquiv_apply {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ)
    (a : CoefficientCoh R X r) :
    coefficientEquiv θ X r a =
      HomologicalComplex.homologyMap (coefficientComplexIso θ X).hom r a := rfl

theorem coefficientEquiv_representative {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : (complex X (AddCommGrpCat.of R)).cycles r) :
    coefficientEquiv θ X r ((complex X (AddCommGrpCat.of R)).homologyπ r a) =
      (complex X (AddCommGrpCat.of ℤ)).homologyπ r
        (HomologicalComplex.cyclesMap (coefficientComplexIso θ X).hom r a) := by
  rw [coefficientEquiv_apply, ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]

theorem coefficientEquiv_cocycleClass {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ)
    (a : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of R)) r) :
    coefficientEquiv θ X r (CochainCocycle.cocycleClass _ r a) =
      CochainCocycle.cocycleClass _ r (CochainCocycle.mapCocycle r (coefficientComplexIso θ X).hom a) :=
  CochainCocycle.cohomologyHom_cocycleClass r _ a

theorem coefficientComplexIso_hom_f {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ)
    (a : Cochains X (AddCommGrpCat.of R) r) :
    (coefficientComplexIso θ X).hom.f r a = coefficientCochainEquiv θ X r a := rfl

theorem coefficientCochainEquiv_d {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ)
    (a : Cochains X (AddCommGrpCat.of R) r) :
    (coefficientComplexIso θ X).hom.f (r+1) ((complex X (AddCommGrpCat.of R)).d r (r+1) a) =
      (complex X (AddCommGrpCat.of ℤ)).d r (r+1) ((coefficientComplexIso θ X).hom.f r a) := rfl

theorem iCycles_cyclesMap_coefficient {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ)
    (a : (complex X (AddCommGrpCat.of R)).cycles r) :
    (complex X (AddCommGrpCat.of ℤ)).iCycles r
        (HomologicalComplex.cyclesMap (coefficientComplexIso θ X).hom r a) =
      (coefficientComplexIso θ X).hom.f r ((complex X (AddCommGrpCat.of R)).iCycles r a) := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]

/-- The `R`-valued front–back cup product of cochains. -/
def coefficientCupCochain {R : Type} [Ring R] (X : TopCat.{0}) (p q : ℕ)
    (a : Cochains X (AddCommGrpCat.of R) p) (b : Cochains X (AddCommGrpCat.of R) q) :
    Cochains X (AddCommGrpCat.of R) (p+q) :=
  cochainFromValues (AddCommGrpCat.of R) (p+q) (fun σ =>
    a (TopCat.SingularSmallChains.simplexChain X p (σ.comp (frontFace p q))) *
    b (TopCat.SingularSmallChains.simplexChain X q (σ.comp (backFace p q))))

/-- `θ` carries the `R`-valued cup product of cochains to the integral one. -/
theorem coefficientCochainEquiv_cupCochain {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0})
    (p q : ℕ) (a : Cochains X (AddCommGrpCat.of R) p) (b : Cochains X (AddCommGrpCat.of R) q) :
    coefficientCochainEquiv θ X (p+q) (coefficientCupCochain X p q a b) =
      cupCochain X p q (coefficientCochainEquiv θ X p a) (coefficientCochainEquiv θ X q b) := by
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) (p+q) fun σ => ?_
  rw [cupCochain_simplex]
  change θ (coefficientCupCochain X p q a b (TopCat.SingularSmallChains.simplexChain X (p+q) σ)) = _
  rw [coefficientCupCochain, cochainFromValues_simplex, map_mul]
  rfl

theorem coefficientCupCochain_closed {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of R)).cycles p)
    (b : (complex X (AddCommGrpCat.of R)).cycles q) :
    (complex X (AddCommGrpCat.of R)).d (p+q) (p+q+1)
      (coefficientCupCochain X p q ((complex X (AddCommGrpCat.of R)).iCycles p a)
        ((complex X (AddCommGrpCat.of R)).iCycles q b)) = 0 := by
  apply (coefficientCochainEquiv θ X (p+q+1)).injective
  have h := cupCochain_closed X p q (HomologicalComplex.cyclesMap (coefficientComplexIso θ X).hom p a)
    (HomologicalComplex.cyclesMap (coefficientComplexIso θ X).hom q b)
  rw [iCycles_cyclesMap_coefficient, iCycles_cyclesMap_coefficient] at h
  have ec := coefficientCochainEquiv_cupCochain θ X p q
    ((complex X (AddCommGrpCat.of R)).iCycles p a) ((complex X (AddCommGrpCat.of R)).iCycles q b)
  exact (coefficientCochainEquiv_d θ X (p+q) _).trans
    ((congrArg (fun x => (complex X (AddCommGrpCat.of ℤ)).d (p+q) (p+q+1) x) ec).trans
      (h.trans (map_zero (coefficientCochainEquiv θ X (p+q+1))).symm))

/-- The `R`-valued cup product of two cocycles. -/
def coefficientCupCycle {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of R)).cycles p)
    (b : (complex X (AddCommGrpCat.of R)).cycles q) :
    (complex X (AddCommGrpCat.of R)).cycles (p+q) :=
  ((complex X (AddCommGrpCat.of R)).sc (p+q)).abCyclesIso.inv
    (CochainCocycle.ofCocycle _ (p+q) (CochainCocycle.mkCocycle _ (p+q)
      (coefficientCupCochain X p q ((complex X (AddCommGrpCat.of R)).iCycles p a)
        ((complex X (AddCommGrpCat.of R)).iCycles q b)) (coefficientCupCochain_closed θ X p q a b)))

theorem coefficientCupCycle_cochain {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of R)).cycles p)
    (b : (complex X (AddCommGrpCat.of R)).cycles q) :
    (complex X (AddCommGrpCat.of R)).iCycles (p+q) (coefficientCupCycle θ X p q a b) =
      coefficientCupCochain X p q ((complex X (AddCommGrpCat.of R)).iCycles p a)
        ((complex X (AddCommGrpCat.of R)).iCycles q b) :=
  ((complex X (AddCommGrpCat.of R)).sc (p+q)).abCyclesIso_inv_apply_iCycles _

/-- The cup product with coefficients in `R`, transported from the integral one. -/
def coefficientCup {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (p q : ℕ)
    (a : CoefficientCoh R X p) (b : CoefficientCoh R X q) : CoefficientCoh R X (p+q) :=
  (coefficientEquiv θ X (p+q)).symm (cup X p q (coefficientEquiv θ X p a) (coefficientEquiv θ X q b))

theorem coefficientEquiv_cup {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (p q : ℕ) (a : CoefficientCoh R X p) (b : CoefficientCoh R X q) :
    coefficientEquiv θ X (p+q) (coefficientCup θ X p q a b) =
      cup X p q (coefficientEquiv θ X p a) (coefficientEquiv θ X q b) :=
  LinearEquiv.apply_symm_apply _ _

theorem coefficientCup_representative {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (p q : ℕ)
    (a : (complex X (AddCommGrpCat.of R)).cycles p)
    (b : (complex X (AddCommGrpCat.of R)).cycles q) :
    coefficientCup θ X p q ((complex X (AddCommGrpCat.of R)).homologyπ p a)
      ((complex X (AddCommGrpCat.of R)).homologyπ q b) =
      (complex X (AddCommGrpCat.of R)).homologyπ (p+q) (coefficientCupCycle θ X p q a b) := by
  apply (coefficientEquiv θ X (p+q)).injective
  rw [coefficientEquiv_cup, coefficientEquiv_representative, coefficientEquiv_representative,
    coefficientEquiv_representative, cup_representative]
  congr 1
  apply (AddCommGrpCat.mono_iff_injective ((complex X (AddCommGrpCat.of ℤ)).iCycles (p+q))).mp
    inferInstance
  rw [cupCycle_cochain, iCycles_cyclesMap_coefficient, iCycles_cyclesMap_coefficient,
    iCycles_cyclesMap_coefficient, coefficientCupCycle_cochain]
  exact (coefficientCochainEquiv_cupCochain θ X p q _ _).symm

/-- Pullback with coefficients in `R`. -/
def coefficientPullback {R : Type} [Ring R] {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) :
    CoefficientCoh R Y r →ₗ[ℤ] CoefficientCoh R X r :=
  (HomologicalComplex.homologyMap (SingularCochains.pullback (AddCommGrpCat.of R) f.hom) r).hom.toIntLinearMap

theorem coefficientEquiv_pullback {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) (a : CoefficientCoh R Y r) :
    coefficientEquiv θ X r (coefficientPullback f r a) = pullback f r (coefficientEquiv θ Y r a) := by
  have h : SingularCochains.pullback (AddCommGrpCat.of R) f.hom ≫ (coefficientComplexIso θ X).hom =
      (coefficientComplexIso θ Y).hom ≫ SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom := by
    ext n a
    rfl
  change HomologicalComplex.homologyMap (coefficientComplexIso θ X).hom r
      (HomologicalComplex.homologyMap (SingularCochains.pullback (AddCommGrpCat.of R) f.hom) r a) =
    HomologicalComplex.homologyMap (SingularCochains.pullback (AddCommGrpCat.of ℤ) f.hom) r
      (HomologicalComplex.homologyMap (coefficientComplexIso θ Y).hom r a)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

/-- Evaluation with coefficients in `R`. -/
def coefficientEvaluation {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (r : ℕ)
    (a : CoefficientCoh R X r) (z : Hom X r) : R :=
  θ.symm (evaluation X r (coefficientEquiv θ X r a) z)

theorem coefficientEquiv_evaluation {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : CoefficientCoh R X r) (z : Hom X r) :
    evaluation X r (coefficientEquiv θ X r a) z = θ (coefficientEvaluation θ X r a z) :=
  (θ.apply_symm_apply _).symm

theorem coefficientEvaluation_representative {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of R)) r)
    (z : HomologicalComplex.ChainCycleLift.Cycle (chains X) r) :
    coefficientEvaluation θ X r (CochainCocycle.cocycleClass _ r a)
      (HomologicalComplex.ChainCycleLift.cycleClass _ r z) = DualEvaluation.cochainAddHom (AddCommGrpCat.of R) (chains X) r a.val z.val := by
  rw [coefficientEvaluation, coefficientEquiv_cocycleClass, evaluation_cocycleClass]
  exact θ.symm_apply_apply _

/-- The unit class with coefficients in `R`. -/
def coefficientUnit {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    CoefficientCoh R X 0 := (coefficientEquiv θ X 0).symm (unitClass X)

theorem coefficientEquiv_unit {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    coefficientEquiv θ X 0 (coefficientUnit θ X) = unitClass X :=
  LinearEquiv.apply_symm_apply _ _

theorem coefficientUnit_representative {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (a : (complex X (AddCommGrpCat.of R)).cycles 0)
    (ha : (complex X (AddCommGrpCat.of R)).iCycles 0 a =
      cochainFromValues (AddCommGrpCat.of R) 0 (fun _ => 1)) :
    (complex X (AddCommGrpCat.of R)).homologyπ 0 a = coefficientUnit θ X := by
  apply (coefficientEquiv θ X 0).injective
  rw [coefficientEquiv_unit, coefficientEquiv_representative, ← categoricalCocycle_class, unitClass]
  congr 1
  apply Subtype.ext
  rw [categoricalCocycle_val, iCycles_cyclesMap_coefficient, ha]
  refine SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) 0 fun σ => ?_
  change θ (cochainFromValues (AddCommGrpCat.of R) 0 (fun _ => 1)
    (TopCat.SingularSmallChains.simplexChain X 0 σ)) = _
  rw [cochainFromValues_simplex, map_one]
  exact (unitCochain_simplex X σ).symm

/-! ## The coefficient graded ring and its total algebra -/

theorem coefficient_heq_of {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) {m m' : ℕ}
    (h : m = m') (a : CoefficientCoh R X m) (b : CoefficientCoh R X m')
    (hab : HEq (coefficientEquiv θ X m a) (coefficientEquiv θ X m' b)) : HEq a b := by
  subst h
  exact heq_of_eq ((coefficientEquiv θ X m).injective (eq_of_heq hab))

theorem coefficientUnit_cup {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (p : ℕ)
    (a : CoefficientCoh R X p) :
    HEq (coefficientCup θ X 0 p (coefficientUnit θ X) a) a :=
  coefficient_heq_of θ X (Nat.zero_add p) _ _ (by
    rw [coefficientEquiv_cup, coefficientEquiv_unit]
    exact (cast_coh_heq X (Nat.zero_add p) _).symm.trans (heq_of_eq (unitClass_cup X p _)))

theorem coefficientCup_unit {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (p : ℕ)
    (a : CoefficientCoh R X p) :
    coefficientCup θ X p 0 a (coefficientUnit θ X) = a := by
  apply (coefficientEquiv θ X p).injective
  refine (coefficientEquiv_cup θ X p 0 a _).trans ?_
  rw [coefficientEquiv_unit]
  exact cup_unitClass X p _

theorem coefficientCup_assoc {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) (p q r : ℕ)
    (a : CoefficientCoh R X p) (b : CoefficientCoh R X q) (c : CoefficientCoh R X r) :
    HEq (coefficientCup θ X (p+q) r (coefficientCup θ X p q a b) c)
      (coefficientCup θ X p (q+r) a (coefficientCup θ X q r b c)) :=
  coefficient_heq_of θ X (Nat.add_assoc p q r) _ _ (by
    rw [coefficientEquiv_cup, coefficientEquiv_cup, coefficientEquiv_cup, coefficientEquiv_cup]
    exact (cast_coh_heq X (Nat.add_assoc p q r) _).symm.trans (heq_of_eq (cup_assoc X p q r _ _ _)))

/-- The cup product makes `⨁ᵣ Hʳ(X; R)` a graded ring, transported from the integral one. -/
@[instance_reducible]
def coefficientGradedRing {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    DirectSum.GRing (fun r => CoefficientCoh R X r) where
  mul {i j} a b := coefficientCup θ X i j a b
  one := coefficientUnit θ X
  mul_zero {i j} a := by
    change (coefficientEquiv θ X (i+j)).symm (cup X i j _ (coefficientEquiv θ X j 0)) = 0
    rw [map_zero, map_zero, map_zero]
  zero_mul {i j} b := by
    change (coefficientEquiv θ X (i+j)).symm (cup X i j (coefficientEquiv θ X i 0) _) = 0
    rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  mul_add {i j} a b c := by
    change (coefficientEquiv θ X (i+j)).symm (cup X i j _ (coefficientEquiv θ X j (b + c))) =
      (coefficientEquiv θ X (i+j)).symm (cup X i j _ (coefficientEquiv θ X j b)) +
        (coefficientEquiv θ X (i+j)).symm (cup X i j _ (coefficientEquiv θ X j c))
    rw [map_add, map_add, map_add]
  add_mul {i j} a b c := by
    change (coefficientEquiv θ X (i+j)).symm (cup X i j (coefficientEquiv θ X i (a + b)) _) =
      (coefficientEquiv θ X (i+j)).symm (cup X i j (coefficientEquiv θ X i a) _) +
        (coefficientEquiv θ X (i+j)).symm (cup X i j (coefficientEquiv θ X i b) _)
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  one_mul a := Sigma.ext (zero_add _) (coefficientUnit_cup θ X a.1 a.2)
  mul_one a := Sigma.ext (add_zero _) (heq_of_eq (coefficientCup_unit θ X a.1 a.2))
  mul_assoc a b c := Sigma.ext (add_assoc _ _ _) (coefficientCup_assoc θ X a.1 b.1 c.1 a.2 b.2 c.2)
  gnpow n {i} a := @GradedMonoid.GMonoid.gnpowRec ℕ (fun n => CoefficientCoh R X n) _
    ⟨fun a b => coefficientCup θ X _ _ a b⟩ ⟨coefficientUnit θ X⟩ n i a
  gnpow_zero' a := @GradedMonoid.GMonoid.gnpowRec_zero ℕ (fun n => CoefficientCoh R X n) _
    ⟨fun a b => coefficientCup θ X _ _ a b⟩ ⟨coefficientUnit θ X⟩ a
  gnpow_succ' n a := @GradedMonoid.GMonoid.gnpowRec_succ ℕ (fun n => CoefficientCoh R X n) _
    ⟨fun a b => coefficientCup θ X _ _ a b⟩ ⟨coefficientUnit θ X⟩ n a
  natCast n := n • coefficientUnit θ X
  natCast_zero := zero_smul ℕ (coefficientUnit θ X)
  natCast_succ n := succ_nsmul (coefficientUnit θ X) n
  intCast z := z • coefficientUnit θ X
  intCast_ofNat n := natCast_zsmul (coefficientUnit θ X) n
  intCast_negSucc_ofNat n := negSucc_zsmul (coefficientUnit θ X) n

/-- The total cohomology `⨁ᵣ Hʳ(X; R)`. -/
abbrev CoefficientTotal (R : Type) [Ring R] (X : TopCat.{0}) : Type :=
  ⨁ r : ℕ, CoefficientCoh R X r

/-- The degreewise comparison, as a ring homomorphism of total cohomology rings. -/
def coefficientTotalRingHom {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    letI := coefficientGradedRing θ X
    CoefficientTotal R X →+* Total X :=
  letI := coefficientGradedRing θ X
  DirectSum.toSemiring
    (fun n => (DirectSum.of (fun n => Coh X n) n).comp (coefficientEquiv θ X n).toLinearMap.toAddMonoidHom)
    (by
      change DirectSum.of (fun n => Coh X n) 0 (coefficientEquiv θ X 0 (coefficientUnit θ X)) = 1
      rw [coefficientEquiv_unit]
      rfl)
    (fun {i j} a b => by
      change DirectSum.of (fun n => Coh X n) (i + j) (coefficientEquiv θ X (i+j) (coefficientCup θ X i j a b)) =
        DirectSum.of (fun n => Coh X n) i (coefficientEquiv θ X i a) *
          DirectSum.of (fun n => Coh X n) j (coefficientEquiv θ X j b)
      rw [DirectSum.of_mul_of, coefficientEquiv_cup]
      rfl)

theorem coefficientTotalRingHom_of {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : CoefficientCoh R X r) :
    letI := coefficientGradedRing θ X
    coefficientTotalRingHom θ X (DirectSum.of (fun k => CoefficientCoh R X k) r a) =
      DirectSum.of (fun k => Coh X k) r (coefficientEquiv θ X r a) := by
  let := coefficientGradedRing θ X
  exact DirectSum.toSemiring_of _ _ _ r a

/-- The degreewise inverse comparison on total cohomology. -/
def coefficientTotalInv {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    Total X →+ CoefficientTotal R X :=
  DirectSum.toAddMonoid fun n =>
    (DirectSum.of (fun n => CoefficientCoh R X n) n).comp
      (coefficientEquiv θ X n).symm.toLinearMap.toAddMonoidHom

theorem coefficientTotalInv_of {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : Coh X r) :
    coefficientTotalInv θ X (DirectSum.of (fun k => Coh X k) r a) =
      DirectSum.of (fun k => CoefficientCoh R X k) r ((coefficientEquiv θ X r).symm a) := by
  unfold coefficientTotalInv
  rw [DirectSum.toAddMonoid_of]
  rfl

/-- The coefficient comparison `H*(X; R) ≃ H*(X; ℤ)` of total cohomology algebras. -/
def coefficientTotalEquiv {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    letI := coefficientGradedRing θ X
    CoefficientTotal R X ≃ₐ[ℤ] Total X :=
  letI := coefficientGradedRing θ X
  AlgEquiv.ofBijective (coefficientTotalRingHom θ X).toIntAlgHom (by
    refine Function.bijective_iff_has_inverse.mpr ⟨coefficientTotalInv θ X, ?_, ?_⟩
    · intro x
      induction x using DirectSum.induction_on with
      | zero => exact (congrArg (coefficientTotalInv θ X) (map_zero _)).trans (map_zero _)
      | of n a =>
        change coefficientTotalInv θ X (coefficientTotalRingHom θ X _) = _
        rw [coefficientTotalRingHom_of, coefficientTotalInv_of, LinearEquiv.symm_apply_apply]
      | add x y hx hy =>
        change coefficientTotalInv θ X (coefficientTotalRingHom θ X (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
    · intro x
      induction x using DirectSum.induction_on with
      | zero => exact (congrArg (coefficientTotalRingHom θ X) (map_zero _)).trans (map_zero _)
      | of n a =>
        change coefficientTotalRingHom θ X (coefficientTotalInv θ X _) = _
        rw [coefficientTotalInv_of, coefficientTotalRingHom_of, LinearEquiv.apply_symm_apply]
      | add x y hx hy =>
        change coefficientTotalRingHom θ X (coefficientTotalInv θ X (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy)

theorem coefficientTotalEquiv_of {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (r : ℕ) (a : CoefficientCoh R X r) :
    coefficientTotalEquiv θ X (DirectSum.of (fun k => CoefficientCoh R X k) r a) =
      DirectSum.of (fun k => Coh X k) r (coefficientEquiv θ X r a) :=
  coefficientTotalRingHom_of θ X r a

theorem coefficientGradedRing_mul {R : Type} [Ring R] (θ : R ≃+* ℤ)
    (X : TopCat.{0}) (p q : ℕ) (a : CoefficientCoh R X p) (b : CoefficientCoh R X q) :
    letI := coefficientGradedRing θ X
    GradedMonoid.GMul.mul a b = coefficientCup θ X p q a b := rfl

theorem coefficientGradedRing_one {R : Type} [Ring R] (θ : R ≃+* ℤ) (X : TopCat.{0}) :
    letI := coefficientGradedRing θ X
    (1 : CoefficientTotal R X) = DirectSum.of (fun r => CoefficientCoh R X r) 0 (coefficientUnit θ X) :=
  rfl

/-! ## The small coefficient group `ULift ℤ` -/

abbrev LiftedCoh (X : TopCat.{0}) (r : ℕ) : Type := CoefficientCoh (ULift.{0} ℤ) X r

abbrev LiftedTotal (X : TopCat.{0}) : Type := CoefficientTotal (ULift.{0} ℤ) X

def coefficientNormalization (X : TopCat.{0}) (r : ℕ) : LiftedCoh X r ≃ₗ[ℤ] Coh X r :=
  coefficientEquiv ULift.ringEquiv X r

instance liftedGradedRing (X : TopCat.{0}) : DirectSum.GRing (fun r => LiftedCoh X r) :=
  coefficientGradedRing ULift.ringEquiv X

def totalCoefficientNormalization (X : TopCat.{0}) : LiftedTotal X ≃ₐ[ℤ] Total X :=
  coefficientTotalEquiv ULift.ringEquiv X

def liftedPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) : LiftedCoh Y r →ₗ[ℤ] LiftedCoh X r :=
  coefficientPullback f r

/-- The pullback commutes with the normalization of the coefficients. -/
theorem coefficientNormalization_liftedPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (a : Coh Y r) :
    liftedPullback f r ((coefficientNormalization Y r).symm a) =
      (coefficientNormalization X r).symm (pullback f r a) := by
  apply (coefficientNormalization X r).injective
  rw [LinearEquiv.apply_symm_apply]
  have := coefficientEquiv_pullback ULift.ringEquiv f r ((coefficientNormalization Y r).symm a)
  rw [show coefficientEquiv ULift.ringEquiv Y r ((coefficientNormalization Y r).symm a) = a from
    (coefficientNormalization Y r).apply_symm_apply a] at this
  exact this

/-- The normalized cup product of normalized integral classes. -/
theorem coefficientCup_normalization (X : TopCat.{0}) (p q : ℕ) (x : Coh X p) (y : Coh X q) :
    coefficientCup ULift.ringEquiv X p q ((coefficientNormalization X p).symm x)
      ((coefficientNormalization X q).symm y) =
      (coefficientNormalization X (p+q)).symm (cup X p q x y) := by
  unfold coefficientCup
  rw [show coefficientEquiv ULift.ringEquiv X p ((coefficientNormalization X p).symm x) = x from
      (coefficientNormalization X p).apply_symm_apply x,
    show coefficientEquiv ULift.ringEquiv X q ((coefficientNormalization X q).symm y) = y from
      (coefficientNormalization X q).apply_symm_apply y]
  rfl

theorem coefficientNormalization_evaluation (X : TopCat.{0}) (k : ℕ)
    (a : LiftedCoh X (k+1)) (z : Hom X (k+1)) :
    evaluation X (k+1) (coefficientNormalization X (k+1) a) z =
      DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (chains X) k a z := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ (k+1) a
  obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ (k+1) z
  rw [coefficientNormalization, coefficientEquiv_cocycleClass, evaluation_cocycleClass,
    DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation_apply]
  change _ = (DualEvaluation.cohomologyEvaluation (AddCommGrpCat.of (ULift.{0} ℤ)) (chains X) k
    (DualEvaluation.positiveCocycleClass _ k (CochainCocycle.ofCocycle _ (k+1) φ))
      (HomologicalComplex.ChainCycleLift.cycleClass _ (k+1) c)).down
  rw [DualEvaluation.cohomologyEvaluation_cocycle_cycle,
    DualEvaluation.positiveCocycleValue_eq_literal_val]
  rfl

/-! ## Pullback of total coefficient cohomology -/

theorem coefficientPullback_unit {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    coefficientPullback f 0 (coefficientUnit θ Y) = coefficientUnit θ X := by
  apply (coefficientEquiv θ X 0).injective
  rw [coefficientEquiv_pullback, coefficientEquiv_unit, coefficientEquiv_unit, pullback_unitClass]

theorem coefficientPullback_cup {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ) (a : CoefficientCoh R Y p) (b : CoefficientCoh R Y q) :
    coefficientPullback f (p+q) (coefficientCup θ Y p q a b) =
      coefficientCup θ X p q (coefficientPullback f p a) (coefficientPullback f q b) := by
  apply (coefficientEquiv θ X (p+q)).injective
  rw [coefficientEquiv_pullback, coefficientEquiv_cup, coefficientEquiv_cup, coefficientEquiv_pullback,
    coefficientEquiv_pullback, pullback_cup]

/-- Pullback of total coefficient cohomology, as a ring homomorphism. -/
def coefficientTotalPullbackRingHom {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    letI := coefficientGradedRing θ X
    letI := coefficientGradedRing θ Y
    CoefficientTotal R Y →+* CoefficientTotal R X :=
  letI := coefficientGradedRing θ X
  letI := coefficientGradedRing θ Y
  DirectSum.toSemiring
    (fun n => (DirectSum.of (fun n => CoefficientCoh R X n) n).comp
      (coefficientPullback f n).toAddMonoidHom)
    (by
      change DirectSum.of (fun n => CoefficientCoh R X n) 0
        (coefficientPullback f 0 (coefficientUnit θ Y)) = 1
      rw [coefficientPullback_unit θ f]
      rfl)
    (fun {i j} a b => by
      change DirectSum.of (fun n => CoefficientCoh R X n) (i + j)
          (coefficientPullback f (i+j) (coefficientCup θ Y i j a b)) =
        DirectSum.of (fun n => CoefficientCoh R X n) i (coefficientPullback f i a) *
          DirectSum.of (fun n => CoefficientCoh R X n) j (coefficientPullback f j b)
      rw [DirectSum.of_mul_of, coefficientPullback_cup θ f]
      rfl)

theorem coefficientTotalPullbackRingHom_of {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) (a : CoefficientCoh R Y r) :
    letI := coefficientGradedRing θ X
    letI := coefficientGradedRing θ Y
    coefficientTotalPullbackRingHom θ f (DirectSum.of (fun k => CoefficientCoh R Y k) r a) =
      DirectSum.of (fun k => CoefficientCoh R X k) r (coefficientPullback f r a) := by
  let := coefficientGradedRing θ X
  let := coefficientGradedRing θ Y
  exact DirectSum.toSemiring_of _ _ _ r a

def coefficientTotalPullback {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    letI := coefficientGradedRing θ X
    letI := coefficientGradedRing θ Y
    CoefficientTotal R Y →ₐ[ℤ] CoefficientTotal R X :=
  letI := coefficientGradedRing θ X
  letI := coefficientGradedRing θ Y
  (coefficientTotalPullbackRingHom θ f).toIntAlgHom

theorem coefficientTotalPullback_of {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) (a : CoefficientCoh R Y r) :
    coefficientTotalPullback θ f (DirectSum.of (fun k => CoefficientCoh R Y k) r a) =
      DirectSum.of (fun k => CoefficientCoh R X k) r (coefficientPullback f r a) :=
  coefficientTotalPullbackRingHom_of θ f r a

theorem coefficientTotalEquiv_natural {R : Type} [Ring R] (θ : R ≃+* ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (a : CoefficientTotal R Y) :
    coefficientTotalEquiv θ X (coefficientTotalPullback θ f a) =
      totalPullback f (coefficientTotalEquiv θ Y a) := by
  let := coefficientGradedRing θ X
  let := coefficientGradedRing θ Y
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of n a =>
    rw [coefficientTotalPullback_of, coefficientTotalEquiv_of, coefficientTotalEquiv_of,
      totalPullback_of, coefficientEquiv_pullback]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

def liftedTotalPullback {X Y : TopCat.{0}} (f : X ⟶ Y) : LiftedTotal Y →ₐ[ℤ] LiftedTotal X :=
  coefficientTotalPullback ULift.ringEquiv f

theorem liftedTotalPullback_of {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) (a : LiftedCoh Y r) :
    liftedTotalPullback f (DirectSum.of (fun k => LiftedCoh Y k) r a) =
      DirectSum.of (fun k => LiftedCoh X k) r (liftedPullback f r a) :=
  coefficientTotalPullback_of ULift.ringEquiv f r a

theorem liftedTotalPullback_eq {X Y : TopCat.{0}} (f : X ⟶ Y) :
    liftedTotalPullback f = coefficientTotalPullback ULift.ringEquiv f := rfl

end SingularIntegralCohomology

end
