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

/-! ## Lifts of singular simplices along a covering and the chain transfer

The standard simplex is simply connected and locally path connected, so a singular simplex of
`Y` has exactly one lift through a covering `p : X → Y` with any prescribed value over a given
point: the lifts are in bijection with any fibre (`simplexLiftEquivFiber`), their number is the
degree, restriction to a face is a bijection of lifts (`simplexLift_face`), and the sum of all
lifts is a chain map `C_*(Y) → C_*(X)` (`chainTransfer`, Hatcher, §3.G). -/

instance simplex_simplyConnected (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  haveI := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩
  inferInstance

instance simplex_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace

/-- The lifts of a singular simplex through `p`. -/
abbrev SimplexLift {X Y : TopCat.{0}} (p : X ⟶ Y) (n : ℕ)
    (s : SingularChains.SingularSimplex Y n) : Type :=
  {t : SingularChains.SingularSimplex X n // p.hom.comp t = s}

theorem simplexLift_apply {X Y : TopCat.{0}} {p : X ⟶ Y} {n : ℕ}
    {s : SingularChains.SingularSimplex Y n} (t : SimplexLift p n s) (v : stdSimplex ℝ (Fin (n + 1))) :
    p (t.1 v) = s v :=
  DFunLike.congr_fun t.2 v

/-- A lift of a singular simplex is determined by its value at a point, which can be any point
over the image. -/
def simplexLiftEquivFiber {X Y : TopCat.{0}} (p : X ⟶ Y) (hp : IsCoveringMap p) (n : ℕ)
    (s : SingularChains.SingularSimplex Y n) (v : stdSimplex ℝ (Fin (n + 1))) :
    SimplexLift p n s ≃ {x : X // p x = s v} where
  toFun t := ⟨t.1 v, simplexLift_apply t v⟩
  invFun x := ⟨(hp.existsUnique_continuousMap_lifts s v x.1 x.2).exists.choose,
    ContinuousMap.ext fun w => congrFun (hp.existsUnique_continuousMap_lifts s v x.1 x.2).exists.choose_spec.2 w⟩
  left_inv t := by
    apply Subtype.ext
    exact (hp.existsUnique_continuousMap_lifts s v (t.1 v) (simplexLift_apply t v)).unique
      (hp.existsUnique_continuousMap_lifts s v (t.1 v) (simplexLift_apply t v)).exists.choose_spec
      ⟨rfl, funext fun w => congrArg (fun f : SingularChains.SingularSimplex Y n => f w) t.2⟩
  right_inv x := Subtype.ext (hp.existsUnique_continuousMap_lifts s v x.1 x.2).exists.choose_spec.1

theorem simplexLiftEquivFiber_apply {X Y : TopCat.{0}} (p : X ⟶ Y) (hp : IsCoveringMap p) (n : ℕ)
    (s : SingularChains.SingularSimplex Y n) (v : stdSimplex ℝ (Fin (n + 1))) (t : SimplexLift p n s) :
    (simplexLiftEquivFiber p hp n s v t).1 = t.1 v :=
  rfl

set_option linter.unusedVariables false in
/-- A singular simplex has exactly `m` lifts through a covering of degree `m`. -/
theorem simplexLift_card {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ) (s : SingularChains.SingularSimplex Y n) :
    Nat.card (SimplexLift p n s) = m := by
  rw [Nat.card_congr (simplexLiftEquivFiber p hp n s (stdSimplex.vertex 0)), hdegree]

theorem simplexLift_finite {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ)
    (s : SingularChains.SingularSimplex Y n) : Finite (SimplexLift p n s) :=
  (Nat.card_pos_iff.mp (by rw [simplexLift_card p m hm hp hdegree n s]; exact hm)).2

set_option linter.unusedVariables false in
/-- Restriction to a face is a bijection of lifts. -/
def simplexLift_face {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ)
    (s : SingularChains.SingularSimplex Y (n+1)) (j : Fin (n+2)) :
    SimplexLift p (n+1) s ≃ SimplexLift p n (s.comp (SingularChains.simplexFace n j)) :=
  Equiv.ofBijective
    (fun t => ⟨t.1.comp (SingularChains.simplexFace n j), by
      rw [← ContinuousMap.comp_assoc, t.2]⟩) (by
    set v : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
    constructor
    · intro t₁ t₂ h
      apply (simplexLiftEquivFiber p hp (n + 1) s (SingularChains.simplexFace n j v)).injective
      apply Subtype.ext
      have := congrArg (fun u : SimplexLift p n (s.comp (SingularChains.simplexFace n j)) => u.1 v) h
      exact this
    · intro u
      set e := simplexLiftEquivFiber p hp (n + 1) s (SingularChains.simplexFace n j v)
      refine ⟨e.symm ⟨u.1 v, simplexLift_apply u v⟩, ?_⟩
      apply (simplexLiftEquivFiber p hp n (s.comp (SingularChains.simplexFace n j)) v).injective
      apply Subtype.ext
      show (e.symm ⟨u.1 v, _⟩).1 (SingularChains.simplexFace n j v) = u.1 v
      have := congrArg Subtype.val (e.apply_symm_apply ⟨u.1 v, simplexLift_apply u v⟩)
      exact this)

set_option linter.unusedVariables false in
theorem simplexLift_face_val {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ)
    (s : SingularChains.SingularSimplex Y (n+1)) (j : Fin (n+2)) (t : SimplexLift p (n+1) s) :
    (simplexLift_face p m hm hp hdegree n s j t).val = t.val.comp (SingularChains.simplexFace n j) :=
  rfl

/-- The transfer in degree `n`: a simplex goes to the sum of its lifts. -/
def chainTransferDegree {X Y : TopCat.{0}} (p : X ⟶ Y) (n : ℕ) :
    SingularChains.Chains Y n →ₗ[ℤ] SingularChains.Chains X n :=
  SingularChains.chainLift Y n (fun s => ∑ᶠ t : SimplexLift p n s, SingularChains.simplexChain X n t.val)

theorem chainTransferDegree_simplex {X Y : TopCat.{0}} (p : X ⟶ Y) (n : ℕ)
    (s : SingularChains.SingularSimplex Y n) :
    chainTransferDegree p n (SingularChains.simplexChain Y n s) =
      ∑ᶠ t : SimplexLift p n s, SingularChains.simplexChain X n t.val :=
  SingularChains.chainLift_simplex Y n _ s

theorem chainTransferDegree_comm {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ) :
    ((SingularChains.singularComplex X).d (n + 1) n).hom.comp (chainTransferDegree p (n + 1)) =
      (chainTransferDegree p n).comp ((SingularChains.singularComplex Y).d (n + 1) n).hom := by
  apply SingularChains.chainMap_ext Y (n + 1)
  intro s
  have := simplexLift_finite p m hm hp hdegree (n + 1) s
  have := Fintype.ofFinite (SimplexLift p (n + 1) s)
  have hfin : ∀ j : Fin (n + 2), Finite (SimplexLift p n (s.comp (SingularChains.simplexFace n j))) :=
    fun j => simplexLift_finite p m hm hp hdegree n _
  have := fun j => Fintype.ofFinite (SimplexLift p n (s.comp (SingularChains.simplexFace n j)))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainTransferDegree_simplex,
    finsum_eq_sum_of_fintype, map_sum, SingularChains.boundary_simplex, map_sum]
  simp_rw [SingularChains.boundary_simplex, map_zsmul, chainTransferDegree_simplex,
    finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := Fintype.sum_equiv (simplexLift_face p m hm hp hdegree n s j)
    (fun x => SingularChains.simplexChain X n (x.1.comp (SingularChains.simplexFace n j)))
    (fun t => SingularChains.simplexChain X n t.1) (fun _ => rfl)
  rw [← h]
  exact (map_sum (zsmulAddGroupHom ((-1 : ℤ) ^ j.val)) (fun x : SimplexLift p (n + 1) s =>
      SingularChains.simplexChain X n (x.1.comp (SingularChains.simplexFace n j))) Finset.univ).symm

/-- **The transfer chain map** `C_*(Y) → C_*(X)` of a finite covering: a simplex goes to the sum of
its lifts. -/
def chainTransfer {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) : SingularCochains.chains Y ⟶ SingularCochains.chains X where
  f n := ModuleCat.ofHom (chainTransferDegree p n)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun c => LinearMap.congr_fun (chainTransferDegree_comm p m hm hp hdegree j) c

theorem chainTransfer_simplex {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ) (s : SingularChains.SingularSimplex Y n) :
    (chainTransfer p m hm hp hdegree).f n (SingularChains.simplexChain Y n s) =
      ∑ᶠ t : SimplexLift p n s, SingularChains.simplexChain X n t.val :=
  chainTransferDegree_simplex p n s

/-! ## The cohomology transfer

The dual of the transfer chain map is the transfer `H^r(X; ℤ) → H^r(Y; ℤ)`; after the pullback it
is multiplication by the degree, and for a principal `G`-covering the pullback after the transfer
is the norm `∑_g g^*` (Hatcher, §3.G). -/

/-- The dual cohomology transfer `H^r(X; ℤ) → H^r(Y; ℤ)` of a finite covering. -/
def cohomologyTransfer {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (r : ℕ) :
    Coh X r →ₗ[ℤ] Coh Y r :=
  (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ)
    (chainTransfer p m hm hp hdegree)) r).hom.toIntLinearMap

/-- The chain map of a continuous map on the integral singular chain complexes. -/
abbrev chainMap {X Y : TopCat.{0}} (p : X ⟶ Y) :
    SingularCochains.chains X ⟶ SingularCochains.chains Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map p

theorem pullback_eq_homologyMap {X Y : TopCat.{0}} (p : X ⟶ Y) (r : ℕ) :
    pullback p r = (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ)
      (chainMap p)) r).hom.toIntLinearMap :=
  rfl

theorem chainMap_f {X Y : TopCat.{0}} (p : X ⟶ Y) (n : ℕ) :
    ((chainMap p).f n).hom = SingularChains.inducedChain p.hom n :=
  rfl

instance dualComplexFunctor_additive :
    (SingularCochains.dualComplexFunctor.{0, 0} (AddCommGrpCat.of ℤ)).Additive :=
  inferInstanceAs ((HomologicalComplex.opFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) ⋙
    (SingularCochains.moduleDual.{0, 0} (AddCommGrpCat.of ℤ)).mapHomologicalComplex
      (ComplexShape.down ℕ).symm).Additive)

theorem dualMap_add {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f g : K ⟶ L) :
    SingularCochains.dualMap (AddCommGrpCat.of ℤ) (f + g) =
      SingularCochains.dualMap (AddCommGrpCat.of ℤ) f +
        SingularCochains.dualMap (AddCommGrpCat.of ℤ) g := by
  unfold SingularCochains.dualMap
  rw [op_add]
  exact (SingularCochains.dualComplexFunctor (AddCommGrpCat.of ℤ)).map_add

theorem dualMap_zero {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} :
    SingularCochains.dualMap (AddCommGrpCat.of ℤ) (0 : K ⟶ L) = 0 := by
  unfold SingularCochains.dualMap
  have h : (0 : K ⟶ L).op = 0 := rfl
  rw [h]
  exact (SingularCochains.dualComplexFunctor (AddCommGrpCat.of ℤ)).map_zero _ _

theorem homologyMap_dualMap_nsmul_apply {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L)
    (k r : ℕ) (x : (SingularCochains.dualComplex (AddCommGrpCat.of ℤ) L).homology r) :
    (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ) (k • f)) r).hom x =
      k • (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ) f) r).hom x := by
  induction k with
  | zero =>
    rw [zero_nsmul, dualMap_zero, HomologicalComplex.homologyMap_zero, AddCommGrpCat.hom_zero,
      zero_nsmul]
    rfl
  | succ k ih =>
    rw [succ_nsmul, dualMap_add, HomologicalComplex.homologyMap_add, AddCommGrpCat.hom_add,
      AddMonoidHom.add_apply, ih, succ_nsmul]

theorem homologyMap_dualMap_sum_apply {ι : Type} (s : Finset ι)
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : ι → (K ⟶ L)) (r : ℕ)
    (x : (SingularCochains.dualComplex (AddCommGrpCat.of ℤ) L).homology r) :
    (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ) (∑ i ∈ s, f i)) r).hom x =
      ∑ i ∈ s, (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ) (f i)) r).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, dualMap_zero, HomologicalComplex.homologyMap_zero,
      AddCommGrpCat.hom_zero]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dualMap_add, HomologicalComplex.homologyMap_add,
      AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih]

theorem sum_f_apply {ι : Type} (s : Finset ι) {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (φ : ι → (K ⟶ L)) (n : ℕ) : (∑ i ∈ s, φ i).f n = ∑ i ∈ s, (φ i).f n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, HomologicalComplex.zero_f_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HomologicalComplex.add_f_apply, ih]

/-- The chain map of `p` after the transfer is multiplication by the degree. -/
theorem inducedChain_chainTransferDegree {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ) :
    (SingularChains.inducedChain p.hom n).comp (chainTransferDegree p n) = m • LinearMap.id := by
  apply SingularChains.chainMap_ext Y n
  intro s
  have := simplexLift_finite p m hm hp hdegree n s
  have := Fintype.ofFinite (SimplexLift p n s)
  rw [LinearMap.comp_apply, chainTransferDegree_simplex, finsum_eq_sum_of_fintype, map_sum]
  simp_rw [SingularChains.inducedChain_simplex]
  rw [Finset.sum_congr rfl (fun t _ => show SingularChains.simplexChain Y n (p.hom.comp t.1) =
      SingularChains.simplexChain Y n s by rw [t.2]),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    simplexLift_card p m hm hp hdegree n s, LinearMap.smul_apply, LinearMap.id_apply]

/-- The transfer followed by the chain map of `p` is multiplication by the degree. -/
theorem chainTransfer_comp_chainMap {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) :
    chainTransfer p m hm hp hdegree ≫ chainMap p = m • 𝟙 (SingularCochains.chains Y) := by
  ext n : 2
  rw [HomologicalComplex.comp_f, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    ModuleCat.hom_comp, ModuleCat.hom_nsmul, ModuleCat.hom_id, chainMap_f]
  exact inducedChain_chainTransferDegree p m hm hp hdegree n

/-- The transfer after the pullback is multiplication by the degree. -/
theorem transfer_degree {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (r : ℕ) :
    (cohomologyTransfer p m hm hp hdegree r).comp (pullback p r) = m • LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, pullback_eq_homologyMap,
    cohomologyTransfer]
  change (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ) (chainMap p)) r ≫
    HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ)
      (chainTransfer p m hm hp hdegree)) r).hom x = _
  rw [← HomologicalComplex.homologyMap_comp, ← SingularCochains.dualMap_comp,
    chainTransfer_comp_chainMap, homologyMap_dualMap_nsmul_apply, SingularCochains.dualMap_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- For a principal `G`-covering the lifts of `p ∘ σ` are the translates `g • σ`. -/
def liftEquivGroup {X Y : TopCat.{0}} (p : X ⟶ Y) (hp : IsCoveringMap p) (G : Type) [Group G]
    [MulAction G X] [ContinuousConstSMul G X] (hprincipal : IsQuotientCoveringMap p G) (n : ℕ)
    (t : SingularChains.SingularSimplex X n) : G ≃ SimplexLift p n (p.hom.comp t) :=
  Equiv.ofBijective (fun g => ⟨(⟨fun x => g • x, continuous_const_smul g⟩ : C(X, X)).comp t,
      ContinuousMap.ext fun _ => hprincipal.map_smul g⟩) (by
    have := hprincipal.isCancelSMul
    constructor
    · intro g g' h
      have hv := congrArg (fun u : SimplexLift p n (p.hom.comp t) => u.1 (stdSimplex.vertex 0)) h
      exact IsCancelSMul.right_cancel g g' _ hv
    · intro u
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (hprincipal.apply_eq_iff_mem_orbit.mp (simplexLift_apply u (stdSimplex.vertex 0)))
      refine ⟨g, ?_⟩
      apply (simplexLiftEquivFiber p hp n (p.hom.comp t) (stdSimplex.vertex 0)).injective
      exact Subtype.ext hg)

/-- The transfer after the chain map of a principal covering is the sum of the translations. -/
theorem chainTransferDegree_inducedChain {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (n : ℕ)
    (G : Type) [Group G] [Fintype G] [MulAction G X] [ContinuousConstSMul G X]
    (hprincipal : IsQuotientCoveringMap p G) :
    (chainTransferDegree p n).comp (SingularChains.inducedChain p.hom n) =
      ∑ g : G, SingularChains.inducedChain
        (⟨fun x : X => g • x, continuous_const_smul g⟩ : C(X, X)) n := by
  apply SingularChains.chainMap_ext X n
  intro t
  have := simplexLift_finite p m hm hp hdegree n (p.hom.comp t)
  have := Fintype.ofFinite (SimplexLift p n (p.hom.comp t))
  rw [LinearMap.comp_apply, SingularChains.inducedChain_simplex, chainTransferDegree_simplex,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  simp_rw [SingularChains.inducedChain_simplex]
  exact (Fintype.sum_equiv (liftEquivGroup p hp G hprincipal n t) _ _ fun _ => rfl).symm

/-- The chain map of a principal covering followed by the transfer is the sum of the
translations, as chain maps. -/
theorem chainMap_comp_chainTransfer {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m)
    (G : Type) [Group G] [Fintype G] [MulAction G X] [ContinuousConstSMul G X]
    (hprincipal : IsQuotientCoveringMap p G) :
    chainMap p ≫ chainTransfer p m hm hp hdegree =
      ∑ g : G, chainMap (TopCat.ofHom ⟨fun x : X => g • x, continuous_const_smul g⟩) := by
  ext n : 2
  rw [HomologicalComplex.comp_f, sum_f_apply, ModuleCat.hom_comp, ModuleCat.hom_sum]
  exact chainTransferDegree_inducedChain p m hm hp hdegree n G hprincipal

/-- The pullback after the transfer of a principal `G`-covering is the norm `∑_g g^*`. -/
theorem transfer_norm {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (r : ℕ) (G : Type) [Group G] [Fintype G]
    [MulAction G X] [ContinuousConstSMul G X] (hprincipal : IsQuotientCoveringMap p G) :
    (pullback p r).comp (cohomologyTransfer p m hm hp hdegree r) =
      ∑ g : G, pullback (TopCat.ofHom ⟨fun x : X => g • x, continuous_const_smul g⟩) r := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.sum_apply, pullback_eq_homologyMap, cohomologyTransfer]
  change (HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ)
      (chainTransfer p m hm hp hdegree)) r ≫
    HomologicalComplex.homologyMap (SingularCochains.dualMap (AddCommGrpCat.of ℤ) (chainMap p)) r).hom x = _
  rw [← HomologicalComplex.homologyMap_comp, ← SingularCochains.dualMap_comp,
    chainMap_comp_chainTransfer p m hm hp hdegree G hprincipal, homologyMap_dualMap_sum_apply]
  rfl

/-- The kernel of the pullback along a covering of degree `m` is `m`-torsion. -/
theorem transfer_kernel_torsion {X Y : TopCat.{0}} (p : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hp : IsCoveringMap p) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = m) (r : ℕ) (x : Coh Y r) (hx : pullback p r x = 0) : m • x = 0 := by
  have h := LinearMap.congr_fun (transfer_degree p m hm hp hdegree r) x
  rw [LinearMap.comp_apply, hx, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at h
  exact h.symm

end SingularCohomologyCoverTransfer

end
