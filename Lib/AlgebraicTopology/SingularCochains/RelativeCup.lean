/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing

/-!
# The relative cup product and homotopy invariance of relative cohomology

For a pair `(X, A)` the cup product of a relative cocycle with an absolute cocycle is again a
relative cocycle: the front face of a simplex in `A` lies in `A`, so `a ∪ b` vanishes on chains in
`A` when `a` does, and the Leibniz formula shows that it is closed. This gives the relative cup
product `H^p(X, A) ⊗ H^q(X) → H^{p+q}(X, A)` (Hatcher, *Algebraic Topology*, §3.2), natural in maps
of pairs and compatible with forgetting to absolute cohomology.

Homotopic maps of pairs induce the same map on relative cohomology (Hatcher, §3.1). The proof
compares through the cylinder: both maps factor through `[0,1] × X`, whose projection to `X`
induces an isomorphism on relative cohomology by the five lemma, so the two end inclusions induce
the same map.

## Main definitions and results

* `RelativeSingularCohomology.relativeCupCocycle`, `relativeCup`, `relativeCup_class`.
* `RelativeSingularCohomology.relativeCup_natural`, `relativeCup_forget`.
* `RelativeSingularCohomology.relativePullback_homotopy`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.1 (homotopy invariance), §3.2 (cup product)
-/

noncomputable section
universe u v w
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology

namespace RelativeSingularCohomology

open SingularMayerVietoris RelativeSingularHomology CochainCocycle SingularCapProduct
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Relative cochains as cochains vanishing on the subspace -/

/-- The relative cochain of a cochain on `X` vanishing on the chains supported in `A`. -/
def relativeCochainOf (A : Set X) (k : ℕ) (φ : Cochain X k)
    (hφ : ∀ c ∈ supportedChainSubmodule A k, φ c = 0) : (relativeCochains X A).X k :=
  linearCochain intCoeff (relativeComplex X A) k
    ((supportedChainSubmodule A k).liftQ φ (fun c hc => hφ c hc))

theorem liftedCochain_relativeCochainOf (A : Set X) (k : ℕ) (φ : Cochain X k)
    (hφ : ∀ c ∈ supportedChainSubmodule A k, φ c = 0) :
    liftedCochain A k (relativeCochainOf A k φ hφ) = φ :=
  LinearMap.ext fun _ => rfl

/-- A relative cochain is determined by its lifted cochain. -/
theorem relativeCochain_ext (A : Set X) (k : ℕ) {ψ ψ' : (relativeCochains X A).X k}
    (h : liftedCochain A k ψ = liftedCochain A k ψ') : ψ = ψ' := by
  change (relativeComplex X A).X k →+ ℤ at ψ ψ'
  apply AddMonoidHom.ext
  intro z
  obtain ⟨c, rfl⟩ := exists_relativeClass_eq A k z
  exact LinearMap.congr_fun h c

theorem liftedCochain_eq_zero_iff (A : Set X) (k : ℕ) (ψ : (relativeCochains X A).X k) :
    liftedCochain A k ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    apply relativeCochain_ext A k
    rw [h, liftedCochain_zero]
  · rintro rfl
    exact liftedCochain_zero A k

theorem liftedCochain_neg (A : Set X) (k : ℕ) (ψ : (relativeCochains X A).X k) :
    liftedCochain A k (-ψ) = -liftedCochain A k ψ :=
  LinearMap.ext fun _ => rfl

theorem liftedCochain_sub (A : Set X) (k : ℕ) (ψ ψ' : (relativeCochains X A).X k) :
    liftedCochain A k (ψ - ψ') = liftedCochain A k ψ - liftedCochain A k ψ' :=
  LinearMap.ext fun _ => rfl

theorem liftedCochain_zsmul (A : Set X) (k : ℕ) (r : ℤ) (ψ : (relativeCochains X A).X k) :
    liftedCochain A k (r • ψ) = r • liftedCochain A k ψ :=
  LinearMap.ext fun _ => rfl

/-! ### The cup of a relative and an absolute cochain -/

/-- The cup of a cochain vanishing on `A` with any cochain vanishes on `A`: the front face of a
simplex in `A` lies in `A`. -/
theorem cupChain_eq_zero_of_mem (A : Set X) (p q r : ℕ) (h : p + q = r) (φ : Cochain X p)
    (hφ : ∀ c ∈ supportedChainSubmodule A p, φ c = 0) (ψ : Cochain X q) :
    ∀ c ∈ supportedChainSubmodule A r, cupChain p q r h φ ψ c = 0 := by
  intro c hc
  have hle : supportedChainSubmodule A r ≤ LinearMap.ker (cupChain p q r h φ ψ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change cupChain p q r h φ ψ (SingularChains.simplexChain X r σ) = 0
    rw [cupChain_simplexChain]
    have hfront : Set.range (σ.comp (frontFace p q r h)) ⊆ A := by
      rintro _ ⟨s, rfl⟩
      exact hσ ⟨_, rfl⟩
    rw [hφ _ (simplexChain_mem_supported A p _ hfront), zero_mul]
  exact hle hc

/-- The lifted cochain vanishes on the chains supported in `A`. -/
theorem liftedCochain_vanishes (A : Set X) (k : ℕ) (ψ : (relativeCochains X A).X k) :
    ∀ c ∈ supportedChainSubmodule A k, liftedCochain A k ψ c = 0 :=
  fun c hc => liftedCochain_eq_zero_of_mem A k ψ c hc

/-- The relative cochain `a ∪ b` of a relative cochain `a` and an absolute cochain `b`. -/
def relativeCupCochain (A : Set X) (p q r : ℕ) (h : p + q = r) (a : (relativeCochains X A).X p)
    (b : Cochain X q) : (relativeCochains X A).X r :=
  relativeCochainOf A r (cupChain p q r h (liftedCochain A p a) b)
    (cupChain_eq_zero_of_mem A p q r h _ (liftedCochain_vanishes A p a) b)

theorem liftedCochain_relativeCupCochain (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a : (relativeCochains X A).X p) (b : Cochain X q) :
    liftedCochain A r (relativeCupCochain A p q r h a b) = cupChain p q r h (liftedCochain A p a) b :=
  liftedCochain_relativeCochainOf _ _ _ _


theorem relativeCupCochain_d (A : Set X) (p q : ℕ) (a : (relativeCochains X A).X p)
    (b : Cochain X q) :
    liftedCochain A (p + q + 1) ((relativeCochains X A).d (p + q) (p + q + 1)
        (relativeCupCochain A p q (p + q) rfl a b)) =
      cupChain (p + 1) q (p + q + 1) (by omega) (liftedCochain A (p + 1)
          ((relativeCochains X A).d p (p + 1) a)) b
        + (-1 : ℤ) ^ p • cupChain p (q + 1) (p + q + 1) rfl (liftedCochain A p a) (coboundary q b) := by
  rw [liftedCochain_d, liftedCochain_relativeCupCochain, coboundary_cupChain, liftedCochain_d]

/-- The relative cup of a relative cocycle and an absolute cocycle, as a relative cocycle. -/
def relativeCupCocycle {X : Type} [TopologicalSpace X] (A : Set X) (p q r : ℕ) (h : p+q=r)
    (a : CochainCocycle.Cocycle (relativeCochains X A) p)
    (b : CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex (TopCat.of X) intCoeff) q) :
    CochainCocycle.Cocycle (relativeCochains X A) r :=
  mkCocycle _ r (relativeCupCochain A p q r h a.1 (toCochain q b.1)) (by
    subst h
    rw [← liftedCochain_eq_zero_iff, relativeCupCochain_d, cocycle_condition, liftedCochain_zero,
      cupChain_zero_left, zero_add, coboundary_toCochain, cupChain_zero_right, smul_zero])

theorem relativeCupCocycle_lift {X : Type} [TopologicalSpace X] (A : Set X) (p q r : ℕ) (h : p+q=r)
    (a : CochainCocycle.Cocycle (relativeCochains X A) p)
    (b : CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex (TopCat.of X) intCoeff) q) :
    SingularCapProduct.liftedCochain A r (relativeCupCocycle A p q r h a b).val =
      SingularCapProduct.cupChain p q r h (SingularCapProduct.liftedCochain A p a.val)
        (SingularCapProduct.toCochain q b.val) :=
  liftedCochain_relativeCupCochain A p q r h a.1 _

theorem relativeCupCocycle_add_right (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a : Cocycle (relativeCochains X A) p) (b b' : Cocycle (complex (TopCat.of X) intCoeff) q) :
    relativeCupCocycle A p q r h a (b + b') =
      relativeCupCocycle A p q r h a b + relativeCupCocycle A p q r h a b' := by
  apply Subtype.ext
  apply relativeCochain_ext A r
  change liftedCochain A r (relativeCupCocycle A p q r h a (b + b')).1 =
    liftedCochain A r (relativeCupCocycle A p q r h a b).1 +
      liftedCochain A r (relativeCupCocycle A p q r h a b').1
  rw [relativeCupCocycle_lift, relativeCupCocycle_lift, relativeCupCocycle_lift,
    AddSubgroup.coe_add, toCochain_add, cupChain_add_right]

theorem relativeCupCocycle_add_left (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a a' : Cocycle (relativeCochains X A) p) (b : Cocycle (complex (TopCat.of X) intCoeff) q) :
    relativeCupCocycle A p q r h (a + a') b =
      relativeCupCocycle A p q r h a b + relativeCupCocycle A p q r h a' b := by
  apply Subtype.ext
  apply relativeCochain_ext A r
  change liftedCochain A r (relativeCupCocycle A p q r h (a + a') b).1 =
    liftedCochain A r (relativeCupCocycle A p q r h a b).1 +
      liftedCochain A r (relativeCupCocycle A p q r h a' b).1
  rw [relativeCupCocycle_lift, relativeCupCocycle_lift, relativeCupCocycle_lift,
    AddSubgroup.coe_add, liftedCochain_add, cupChain_add_left]

/-- The relative cup of a relative cocycle with an absolute coboundary is a relative coboundary. -/
theorem cocycleClass_relativeCupCocycle_coboundary_right (A : Set X) (p q r : ℕ)
    (h : p + (q + 1) = r) (a : Cocycle (relativeCochains X A) p)
    (χ : (complex (TopCat.of X) intCoeff).X q)
    (hb : (complex (TopCat.of X) intCoeff).d (q + 1) (q + 1 + 1)
      ((complex (TopCat.of X) intCoeff).d q (q + 1) χ) = 0) :
    cocycleClass _ r (relativeCupCocycle A p (q + 1) r h a
      (mkCocycle _ (q + 1) ((complex (TopCat.of X) intCoeff).d q (q + 1) χ) hb)) = 0 := by
  have hr : r = p + q + 1 := by omega
  subst hr
  rw [cocycleClass_eq_zero_iff_succ]
  refine ⟨(-1 : ℤ) ^ p • relativeCupCochain A p q (p + q) rfl a.1 (toCochain q χ), ?_⟩
  apply relativeCochain_ext A (p + q + 1)
  rw [map_zsmul, liftedCochain_zsmul, relativeCupCochain_d, cocycle_condition, liftedCochain_zero,
    cupChain_zero_left, zero_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul, relativeCupCocycle_lift, mkCocycle_val, toCochain_d]

/-- The relative cup of a relative coboundary with an absolute cocycle is a relative coboundary. -/
theorem cocycleClass_relativeCupCocycle_coboundary_left (A : Set X) (p q r : ℕ)
    (h : p + 1 + q = r) (ψ : (relativeCochains X A).X p)
    (hb : (relativeCochains X A).d (p + 1) (p + 1 + 1) ((relativeCochains X A).d p (p + 1) ψ) = 0)
    (b : Cocycle (complex (TopCat.of X) intCoeff) q) :
    cocycleClass _ r (relativeCupCocycle A (p + 1) q r h
      (mkCocycle _ (p + 1) ((relativeCochains X A).d p (p + 1) ψ) hb) b) = 0 := by
  have hr : r = p + q + 1 := by omega
  subst hr
  rw [cocycleClass_eq_zero_iff_succ]
  refine ⟨relativeCupCochain A p q (p + q) rfl ψ (toCochain q b.1), ?_⟩
  apply relativeCochain_ext A (p + q + 1)
  rw [relativeCupCochain_d, coboundary_toCochain, cupChain_zero_right, smul_zero, add_zero,
    relativeCupCocycle_lift, mkCocycle_val]

/-- The relative cup product with a fixed relative cocycle, on absolute cohomology. -/
def relativeCupHomology (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a : Cocycle (relativeCochains X A) p) :
    Coh (TopCat.of X) q →+ RelativeCohomology X A r :=
  match q, h with
  | 0, h => cohomologyDescZero _
      (AddMonoidHom.mk' (fun b => cocycleClass _ r (relativeCupCocycle A p 0 r h a b))
        (fun b b' => by rw [relativeCupCocycle_add_right, map_add]))
  | q + 1, h => cohomologyDescSucc _ q
      (AddMonoidHom.mk' (fun b => cocycleClass _ r (relativeCupCocycle A p (q + 1) r h a b))
        (fun b b' => by rw [relativeCupCocycle_add_right, map_add]))
      (fun χ hb => cocycleClass_relativeCupCocycle_coboundary_right A p q r h a χ hb)

theorem relativeCupHomology_cocycleClass (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a : Cocycle (relativeCochains X A) p) (b : Cocycle (complex (TopCat.of X) intCoeff) q) :
    relativeCupHomology A p q r h a (cocycleClass _ q b) =
      cocycleClass _ r (relativeCupCocycle A p q r h a b) := by
  cases q with
  | zero =>
    exact cohomologyDescZero_cocycleClass _
      (AddMonoidHom.mk' (fun b => cocycleClass _ r (relativeCupCocycle A p 0 r h a b))
        (fun b b' => by rw [relativeCupCocycle_add_right, map_add])) b
  | succ q =>
    exact cohomologyDescSucc_cocycleClass _ q
      (AddMonoidHom.mk' (fun b => cocycleClass _ r (relativeCupCocycle A p (q + 1) r h a b))
        (fun b b' => by rw [relativeCupCocycle_add_right, map_add]))
      (fun χ hb => cocycleClass_relativeCupCocycle_coboundary_right A p q r h a χ hb) b

theorem relativeCupHomology_add (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a a' : Cocycle (relativeCochains X A) p) :
    relativeCupHomology A p q r h (a + a') =
      relativeCupHomology A p q r h a + relativeCupHomology A p q r h a' := by
  apply cohomology_hom_ext
  intro b
  rw [AddMonoidHom.add_apply, relativeCupHomology_cocycleClass, relativeCupHomology_cocycleClass,
    relativeCupHomology_cocycleClass, relativeCupCocycle_add_left, map_add]

theorem relativeCupHomology_coboundary (A : Set X) (p q r : ℕ) (h : p + 1 + q = r)
    (ψ : (relativeCochains X A).X p)
    (hb : (relativeCochains X A).d (p + 1) (p + 1 + 1) ((relativeCochains X A).d p (p + 1) ψ) = 0) :
    relativeCupHomology A (p + 1) q r h (mkCocycle _ (p + 1) ((relativeCochains X A).d p (p + 1) ψ) hb) =
      0 := by
  apply cohomology_hom_ext
  intro b
  rw [relativeCupHomology_cocycleClass, AddMonoidHom.zero_apply]
  exact cocycleClass_relativeCupCocycle_coboundary_left A p q r h ψ hb b

/-- The relative cup product as a biadditive map. -/
def relativeCupHom (A : Set X) (p q r : ℕ) (h : p + q = r) :
    RelativeCohomology X A p →+ (Coh (TopCat.of X) q →+ RelativeCohomology X A r) :=
  match p, h with
  | 0, h => cohomologyDescZero _
      (AddMonoidHom.mk' (relativeCupHomology A 0 q r h) (relativeCupHomology_add A 0 q r h))
  | p + 1, h => cohomologyDescSucc _ p
      (AddMonoidHom.mk' (relativeCupHomology A (p + 1) q r h) (relativeCupHomology_add A (p + 1) q r h))
      (relativeCupHomology_coboundary A p q r h)

theorem relativeCupHom_cocycleClass (A : Set X) (p q r : ℕ) (h : p + q = r)
    (a : Cocycle (relativeCochains X A) p) (b : Cocycle (complex (TopCat.of X) intCoeff) q) :
    relativeCupHom A p q r h (cocycleClass _ p a) (cocycleClass _ q b) =
      cocycleClass _ r (relativeCupCocycle A p q r h a b) := by
  rw [← relativeCupHomology_cocycleClass]
  cases p with
  | zero =>
    exact congrArg (fun F : Coh (TopCat.of X) q →+ RelativeCohomology X A r => F (cocycleClass _ q b))
      (cohomologyDescZero_cocycleClass (relativeCochains X A)
        (AddMonoidHom.mk' (relativeCupHomology A 0 q r h) (relativeCupHomology_add A 0 q r h)) a)
  | succ p =>
    exact congrArg (fun F : Coh (TopCat.of X) q →+ RelativeCohomology X A r => F (cocycleClass _ q b))
      (cohomologyDescSucc_cocycleClass (relativeCochains X A) p
        (AddMonoidHom.mk' (relativeCupHomology A (p + 1) q r h)
          (relativeCupHomology_add A (p + 1) q r h))
        (relativeCupHomology_coboundary A p q r h) a)

/-- **The relative cup product** `H^p(X, A) × H^q(X) → H^r(X, A)`, `p + q = r`. -/
def relativeCup {X : Type} [TopologicalSpace X] (A : Set X) (p q r : ℕ) (h : p+q=r) :
    RelativeCohomology X A p →ₗ[ℤ] Coh (TopCat.of X) q →ₗ[ℤ] RelativeCohomology X A r where
  toFun a := (relativeCupHom A p q r h a).toIntLinearMap
  map_add' a a' := by
    ext b
    simp only [map_add, AddMonoidHom.coe_toIntLinearMap, LinearMap.add_apply, AddMonoidHom.add_apply]
  map_smul' n a := by
    ext b
    simp only [map_zsmul, AddMonoidHom.coe_toIntLinearMap, LinearMap.smul_apply,
      AddMonoidHom.coe_smul, Pi.smul_apply, RingHom.id_apply]

theorem relativeCup_apply (A : Set X) (p q r : ℕ) (h : p + q = r) (a : RelativeCohomology X A p)
    (b : Coh (TopCat.of X) q) : relativeCup A p q r h a b = relativeCupHom A p q r h a b := rfl

theorem relativeCup_class {X : Type} [TopologicalSpace X] (A : Set X) (p q r : ℕ) (h : p+q=r)
    (a : CochainCocycle.Cocycle (relativeCochains X A) p)
    (b : CochainCocycle.Cocycle (AlgebraicTopology.SingularCochains.complex (TopCat.of X) intCoeff) q) :
    relativeCup A p q r h (CochainCocycle.cocycleClass _ p a) (CochainCocycle.cocycleClass _ q b) =
      CochainCocycle.cocycleClass _ r (relativeCupCocycle A p q r h a b) :=
  relativeCupHom_cocycleClass A p q r h a b


/-! ### Naturality and forgetting the subspace -/

theorem liftedCochain_relativeCochainMap (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (k : ℕ) (ψ : (relativeCochains Y B).X k) :
    liftedCochain A k ((relativeCochainMap f hf).f k ψ) =
      SingularCapProduct.pullback f k (liftedCochain B k ψ) :=
  LinearMap.ext fun _ => rfl

theorem toCochain_pullback_f (f : C(X, Y)) (k : ℕ) (χ : (complex (TopCat.of Y) intCoeff).X k) :
    toCochain k ((AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
        (TopCat.ofHom f).hom).f k χ) = SingularCapProduct.pullback f k (toCochain k χ) :=
  LinearMap.ext fun _ => rfl

theorem relativeCup_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) (p q r : ℕ) (h : p+q=r)
    (a : RelativeCohomology Y B p) (b : Coh (TopCat.of Y) q) :
    relativeCohomologyMap f hf r (relativeCup B p q r h a b) =
      relativeCup A p q r h (relativeCohomologyMap f hf p a) (pullback (TopCat.ofHom f) q b) := by
  obtain ⟨a, rfl⟩ := cocycleClass_surjective _ p a
  obtain ⟨b, rfl⟩ := cocycleClass_surjective _ q b
  rw [relativeCup_class, cohomologyHom_cocycleClass, cohomologyHom_cocycleClass,
    pullback_cocycleClass, relativeCup_class]
  congr 1
  apply Subtype.ext
  apply relativeCochain_ext A r
  change liftedCochain A r ((relativeCochainMap f hf).f r (relativeCupCocycle B p q r h a b).1) =
    liftedCochain A r (relativeCupCocycle A p q r h _ _).1
  rw [liftedCochain_relativeCochainMap, relativeCupCocycle_lift, relativeCupCocycle_lift,
    mapCocycle_val, mapCocycle_val, liftedCochain_relativeCochainMap, toCochain_pullback_f,
    pullback_cupChain]

theorem toCochain_relativeProjection (A : Set X) (k : ℕ) (ψ : (relativeCochains X A).X k) :
    toCochain k ((dualMap intCoeff (relativeProjection X A)).f k ψ) = liftedCochain A k ψ :=
  LinearMap.ext fun _ => rfl

theorem relativeCup_forget {X : Type} [TopologicalSpace X] (A : Set X) (p q r : ℕ) (h : p+q=r)
    (a : RelativeCohomology X A p) (b : Coh (TopCat.of X) q) :
    cohomologyProjection A r (relativeCup A p q r h a b) =
      SingularCapProduct.cupProduct X p q r h (cohomologyProjection A p a) b := by
  obtain ⟨a, rfl⟩ := cocycleClass_surjective _ p a
  obtain ⟨b, rfl⟩ := cocycleClass_surjective _ q b
  rw [relativeCup_class]
  have h1 := cohomologyHom_cocycleClass r (dualMap intCoeff (relativeProjection X A))
    (relativeCupCocycle A p q r h a b)
  have h2 := cohomologyHom_cocycleClass p (dualMap intCoeff (relativeProjection X A)) a
  erw [h1, h2]
  refine Eq.trans ?_ (cupProduct_cocycleClass p q r h _ b).symm
  congr 1


/-! ### Functoriality of relative cohomology and the five lemma -/

variable {Z : Type} [TopologicalSpace Z]

/-- Equal maps of pairs induce equal maps on relative cohomology. -/
theorem relativeCohomologyMap_congr {f g : C(X, Y)} (hfg : f = g) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relativeCohomologyMap f hf n = relativeCohomologyMap g hg n := by
  subst hfg
  rfl

/-- Relative cohomology is contravariantly functorial. -/
theorem relativeCohomologyMap_comp (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (hgf : Set.MapsTo (g.comp f) A C) (n : ℕ) :
    relativeCohomologyMap (g.comp f) hgf n =
      (relativeCohomologyMap f hf n).comp (relativeCohomologyMap g hg n) := by
  change CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeChainMap (g.comp f) hgf)) n = _
  rw [← relativeChainMap_comp f g hf hg hgf, dualMap_comp, CohomologyLongExact.cohomologyHom_comp]

theorem relativeCohomologyMap_comp_apply (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y}
    {C : Set Z} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (hgf : Set.MapsTo (g.comp f) A C)
    (n : ℕ) (x : RelativeCohomology Z C n) :
    relativeCohomologyMap f hf n (relativeCohomologyMap g hg n x) =
      relativeCohomologyMap (g.comp f) hgf n x := by
  rw [relativeCohomologyMap_comp f g hf hg hgf]
  rfl

/-- The identity induces the identity on relative cohomology. -/
theorem relativeCohomologyMap_id {A : Set X} (hf : Set.MapsTo (ContinuousMap.id X) A A) (n : ℕ) :
    relativeCohomologyMap (ContinuousMap.id X) hf n = AddMonoidHom.id _ := by
  change CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeChainMap (ContinuousMap.id X) hf)) n = _
  rw [relativeChainMap_id, dualMap_id, CohomologyLongExact.cohomologyHom, HomologicalComplex.homologyMap_id]
  rfl

/-- **The five lemma for relative cohomology**: a map of pairs inducing quasi-isomorphisms on the
cochains of the spaces and of the subspaces induces isomorphisms on relative cohomology. -/
theorem relativeCohomologyMap_bijective (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (hX : QuasiIso (dualMap intCoeff (SingularChains.singularChainMap f)))
    (hA : QuasiIso (dualMap intCoeff (SingularChains.singularChainMap (pairRestrict f hf)))) (n : ℕ) :
    Function.Bijective (relativeCohomologyMap f hf n) := by
  have hq : QuasiIso (relativeCochainMap f hf) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₁
      (dualShortComplexMap intCoeff (pairSequenceMap f hf)) (dualPairSequence_shortExact B)
      (dualPairSequence_shortExact A) hX hA
  have := (quasiIsoAt_iff_isIso_homologyMap _ n).mp (hq.quasiIsoAt n)
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

/-- A homotopy equivalence induces a quasi-isomorphism on integral singular cochains. -/
theorem dualMap_quasiIso_of_homotopyEquiv (e : X ≃ₕ Y) :
    QuasiIso (dualMap intCoeff (SingularChains.singularChainMap e.toFun)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (homotopyEquivCohomologyIso intCoeff e n).isIso_hom

/-- The variant of `dualMap_quasiIso_of_homotopyEquiv` for a map equal to a homotopy
equivalence. -/
theorem dualMap_quasiIso_of_eq_homotopyEquiv (f : C(X, Y)) (e : X ≃ₕ Y) (hf : f = e.toFun) :
    QuasiIso (dualMap intCoeff (SingularChains.singularChainMap f)) := by
  subst hf
  exact dualMap_quasiIso_of_homotopyEquiv e

/-! ### Homotopy invariance -/

instance unitInterval_contractibleSpace : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The end inclusion `x ↦ (t, x)` of the cylinder. -/
def cylinderEnd (t : unitInterval) : C(X, unitInterval × X) :=
  (ContinuousMap.const X t).prodMk (ContinuousMap.id X)

theorem cylinderEnd_mapsTo (A : Set X) (t : unitInterval) :
    Set.MapsTo (cylinderEnd t) A ((Set.univ : Set unitInterval) ×ˢ A) :=
  fun _ hx => ⟨Set.mem_univ _, hx⟩

theorem snd_mapsTo (A : Set X) :
    Set.MapsTo (ContinuousMap.snd : C(unitInterval × X, X)) ((Set.univ : Set unitInterval) ×ˢ A) A :=
  fun _ hx => hx.2

/-- The cylinder projection induces an isomorphism on relative cohomology. -/
theorem relativeCohomologyMap_snd_bijective (A : Set X) (n : ℕ) :
    Function.Bijective (relativeCohomologyMap (ContinuousMap.snd : C(unitInterval × X, X))
      (snd_mapsTo A) n) := by
  apply relativeCohomologyMap_bijective
  · exact dualMap_quasiIso_of_homotopyEquiv
      (SingularHomology.CircleTopology.contractibleProdHomotopyEquiv unitInterval X)
  · refine dualMap_quasiIso_of_eq_homotopyEquiv _
      (((Homeomorph.Set.prod (Set.univ : Set unitInterval) A).trans
        ((Homeomorph.Set.univ unitInterval).prodCongr (Homeomorph.refl A))).toHomotopyEquiv.trans
        (SingularHomology.CircleTopology.contractibleProdHomotopyEquiv unitInterval A)) ?_
    ext p
    rfl

/-- The two end inclusions of the cylinder induce the same map on relative cohomology. -/
theorem relativeCohomologyMap_cylinderEnd (A : Set X) (s t : unitInterval) (n : ℕ) :
    relativeCohomologyMap (cylinderEnd s) (cylinderEnd_mapsTo A s) n =
      relativeCohomologyMap (cylinderEnd t) (cylinderEnd_mapsTo A t) n := by
  have key : ∀ u : unitInterval, ∀ x,
      relativeCohomologyMap (cylinderEnd u) (cylinderEnd_mapsTo A u) n
        (relativeCohomologyMap (ContinuousMap.snd : C(unitInterval × X, X)) (snd_mapsTo A) n x) = x := by
    intro u x
    rw [relativeCohomologyMap_comp_apply (cylinderEnd u) ContinuousMap.snd (cylinderEnd_mapsTo A u)
      (snd_mapsTo A) ((snd_mapsTo A).comp (cylinderEnd_mapsTo A u))]
    rw [relativeCohomologyMap_congr (f := ContinuousMap.snd.comp (cylinderEnd u))
      (g := ContinuousMap.id X) (by ext; rfl) _ (mapsTo_contId A), relativeCohomologyMap_id]
    rfl
  ext y
  obtain ⟨x, rfl⟩ := (relativeCohomologyMap_snd_bijective A n).2 y
  rw [key, key]

theorem relativePullback_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X,Y)) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (H : ContinuousMap.Homotopy f g) (hH : ∀ t : unitInterval, ∀ x ∈ A, H (t,x) ∈ B) (n : ℕ) :
    relativeCohomologyMap f hf n = relativeCohomologyMap g hg n := by
  have hHB : Set.MapsTo H.toContinuousMap ((Set.univ : Set unitInterval) ×ˢ A) B :=
    fun p hp => hH p.1 p.2 hp.2
  have hf' : f = H.toContinuousMap.comp (cylinderEnd 0) := by ext x; simp [cylinderEnd]
  have hg' : g = H.toContinuousMap.comp (cylinderEnd 1) := by ext x; simp [cylinderEnd]
  rw [relativeCohomologyMap_congr hf' hf ((hHB.comp (cylinderEnd_mapsTo A 0))),
    relativeCohomologyMap_congr hg' hg ((hHB.comp (cylinderEnd_mapsTo A 1))),
    relativeCohomologyMap_comp _ _ (cylinderEnd_mapsTo A 0) hHB,
    relativeCohomologyMap_comp _ _ (cylinderEnd_mapsTo A 1) hHB,
    relativeCohomologyMap_cylinderEnd A 0 1]

end RelativeSingularCohomology
