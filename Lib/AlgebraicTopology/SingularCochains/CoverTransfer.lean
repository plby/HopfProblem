/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.ExtTerm
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
import Lib.AlgebraicTopology.Hurewicz.H1Character

/-!
# The universal coefficient sequence for integral cohomology

The Kronecker evaluation `Hⁿ(X; ℤ) → Hom(Hₙ(X; ℤ), ℤ)` is surjective with kernel the `Ext` term
`Ext¹(Hₙ₋₁(X), ℤ)` of the resolution of `Hₙ₋₁(X)` by cycles and boundaries, for `n ≥ 1`
(`uct_exact`, Hatcher, Theorem 3.2 for the free singular chain complex), and it is bijective in
degree `0` (`uct_zero`): a `0`-cocycle is a functional on `0`-chains vanishing on boundaries,
i.e. a functional on `H₀(X)`.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open SingularIntegralCohomology
open AlgebraicTopology
open scoped ContinuousMap

namespace SingularCohomologyCoverTransfer

open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation
  AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT CochainCocycle SingularCapProduct
  RelativeSingularCohomology HomologicalComplex.ChainCycleLift

instance singularChains_free (X : TopCat.{0}) (k : ℕ) : Module.Free ℤ ((SingularCochains.chains X).X k) :=
  LocalUCT.singularChains_free X k

/-- The injection of the `Ext` term into cohomology, `ψ₀ ↦ [ψ₀ ∘ ∂]`. -/
def uctInjection (X : TopCat.{0}) (n : ℕ) :
    SingularCochains.DualEvaluation.LocalUCT.ExtTerm (AddCommGrpCat.of ℤ) (SingularCochains.chains X) n →+
      Coh X (n+1) :=
  @extToCohomology (AddCommGrpCat.of ℤ) (SingularCochains.chains X) n
    (outgoingImage_projective (SingularCochains.chains X) n)

/-- In positive degree the evaluation is the Kronecker evaluation of the dual complex. -/
theorem evaluation_positive (X : TopCat.{0}) (n : ℕ) (x : Coh X (n+1)) (z : Hom X (n+1)) :
    evaluation X (n+1) x z =
      SingularCochains.DualEvaluation.cohomologyEvaluation (AddCommGrpCat.of ℤ) (SingularCochains.chains X) n x z := by
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ (n + 1) x
  obtain ⟨c, rfl⟩ := cycleClass_surjective _ (n + 1) z
  rw [evaluation_cocycleClass]
  have h : cocycleClass _ (n + 1) φ =
      positiveCocycleClass (SingularCochains.complex X intCoeff) n (ofCocycle _ (n + 1) φ) := rfl
  rw [h, cohomologyEvaluation_cocycle_cycle, positiveCocycleValue_eq_literal_val]
  rfl

theorem evaluation_toAddMonoidHom_ker (X : TopCat.{0}) (n : ℕ) :
    (evaluation X (n+1)).toAddMonoidHom.ker =
      (SingularCochains.DualEvaluation.cohomologyEvaluation (AddCommGrpCat.of ℤ)
        (SingularCochains.chains X) n).hom.ker := by
  ext x
  simp only [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]
  constructor
  · intro h
    ext z
    rw [← evaluation_positive, h]
    rfl
  · intro h
    ext z
    rw [evaluation_positive, h]
    rfl

/-- The universal coefficient sequence `0 → Ext¹(Hₙ(X), ℤ) → Hⁿ⁺¹(X) → Hom(Hₙ₊₁(X), ℤ) → 0` is
exact. -/
theorem uct_exact (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (uctInjection X n) ∧
    (uctInjection X n).range = (evaluation X (n+1)).toAddMonoidHom.ker ∧
    Function.Surjective (evaluation X (n+1)) := by
  obtain ⟨h1, h2, h3⟩ := @uct_ext_exact (AddCommGrpCat.of ℤ) (SingularCochains.chains X) n _
  refine ⟨h1, ?_, ?_⟩
  · rw [evaluation_toAddMonoidHom_ker]
    exact h2
  · intro f
    obtain ⟨x, hx⟩ := h3 f.toAddMonoidHom
    refine ⟨x, ?_⟩
    ext z
    rw [evaluation_positive, hx]
    rfl

/-! ## Degree zero -/

theorem chains_d_zero_zero (X : TopCat.{0}) : (SingularCochains.chains X).d 0 0 = 0 :=
  HomologicalComplex.shape _ 0 0 (by simp)

/-- Every `0`-chain is a cycle. -/
def zeroCycle (X : TopCat.{0}) : (SingularCochains.chains X).X 0 →ₗ[ℤ] Cycle (SingularCochains.chains X) 0 where
  toFun c := mkCycle _ 0 c (by rw [chains_d_zero_zero]; rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zeroCycle_val (X : TopCat.{0}) (c : (SingularCochains.chains X).X 0) : (zeroCycle X c).1 = c :=
  rfl

/-- The class of a `0`-chain in `H₀(X)`. -/
def zeroClass (X : TopCat.{0}) : (SingularCochains.chains X).X 0 →ₗ[ℤ] Hom X 0 :=
  (cycleClass (SingularCochains.chains X) 0).comp (zeroCycle X)

theorem zeroClass_boundary (X : TopCat.{0}) (b : (SingularCochains.chains X).X 1) :
    zeroClass X (((SingularCochains.chains X).d 1 0).hom b) = 0 := by
  show cycleClass _ 0 (zeroCycle X _) = 0
  rw [cycleClass_eq_zero_iff]
  exact ⟨b, rfl⟩

/-- The evaluation in degree `0` is bijective: `H⁰(X; ℤ) ≅ Hom(H₀(X; ℤ), ℤ)`. -/
theorem uct_zero (X : TopCat.{0}) : Function.Bijective (evaluation X 0) := by
  constructor
  · intro x y hxy
    obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ 0 x
    obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ 0 y
    rw [← sub_eq_zero, ← map_sub, cocycleClass_eq_zero_iff_zero]
    have hval : ∀ c : (SingularCochains.chains X).X 0,
        cochainFunctional X 0 (φ - ψ).1 c = 0 := by
      intro c
      have h := LinearMap.congr_fun hxy (zeroClass X c)
      change evaluation X 0 (cocycleClass _ 0 φ) (cycleClass _ 0 (zeroCycle X c)) =
        evaluation X 0 (cocycleClass _ 0 ψ) (cycleClass _ 0 (zeroCycle X c)) at h
      rw [evaluation_cocycleClass, evaluation_cocycleClass] at h
      rw [AddSubgroup.coe_sub, cochainFunctional_sub, LinearMap.sub_apply]
      exact sub_eq_zero.mpr h
    exact cochain_ext X 0 fun c => by rw [hval c]; rfl
  · intro f
    -- the `0`-cochain `c ↦ f [c]`
    let φ : Cochain X 0 := f.comp (zeroClass X)
    have hφ : coboundary 0 φ = 0 := by
      apply LinearMap.ext
      intro b
      rw [coboundary_apply, LinearMap.zero_apply]
      exact (congrArg f (zeroClass_boundary X b)).trans (map_zero f)
    refine ⟨cocycleClass _ 0 (mkCocycle _ 0 (ofCochain 0 φ) ?_), ?_⟩
    · rw [d_ofCochain, hφ]
      rfl
    · ext z
      obtain ⟨c, rfl⟩ := cycleClass_surjective _ 0 z
      rw [evaluation_cocycleClass, mkCocycle_val]
      show φ c.1 = f (cycleClass _ 0 c)
      rfl

/-! ## The first Hurewicz isomorphism and its naturality -/

/-- The Hurewicz isomorphism `π₁(X)^{ab} ≃ H₁(X; ℤ)`. -/
def firstHurewicz (X : TopCat.{0}) [PathConnectedSpace X] (x : X) :
    SingularChains.AbelianPi1 X x ≃ₗ[ℤ] Hom X 1 :=
  SingularChains.firstHurewiczEquiv x

theorem firstHurewicz_loop (X : TopCat.{0}) [PathConnectedSpace X] (x : X) (p : Path x x) :
    firstHurewicz X x (SingularChains.loopClass p) = SingularChains.loopHomologyClass p :=
  SingularChains.firstHurewiczEquiv_loopClass x p

/-- The map on abelianized fundamental groups induced by a continuous map. -/
def abelianPi1Map {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    SingularChains.AbelianPi1 X x →ₗ[ℤ] SingularChains.AbelianPi1 Y (f x) :=
  (Abelianization.map (FundamentalGroup.map f.hom x)).toAdditive.toIntLinearMap

theorem abelianPi1Map_loopClass {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) (p : Path x x) :
    abelianPi1Map f x (SingularChains.loopClass p) = SingularChains.loopClass (p.map f.hom.continuous) :=
  rfl

theorem pushforward_eq_inducedHomology {X Y : TopCat.{0}} (f : X ⟶ Y) :
    pushforward f 1 = SingularChains.inducedHomology f.hom :=
  rfl

theorem firstHurewicz_natural {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) (x : X) :
    (pushforward f 1).comp (firstHurewicz X x).toLinearMap =
      (firstHurewicz Y (f x)).toLinearMap.comp (abelianPi1Map f x) := by
  apply LinearMap.ext
  intro a
  obtain ⟨p, rfl⟩ := SingularChains.loopClass_surjective a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    firstHurewicz_loop, abelianPi1Map_loopClass, firstHurewicz_loop]
  exact SingularChains.inducedHomology_loopHomologyClass f.hom x p

end SingularCohomologyCoverTransfer

end
