/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ForwardMiddle
import Center.Native.LatticeTableHigher
import Center.Native.BaseCohomology
import Lib.RepresentationTheory.ParabolicCocycles
import Lib.Topology.Sheaves.Cohomology.ShortExactDegreeOne
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Lib.AlgebraicTopology.SingularCochains.Vanishing
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The middle column of the forward page vanishes: `H¹(B, F_b) = 0` for `b = 0, 1, 2`

(textbook P020–P022a.)

* `b = 0`: the unit `ℤ_B → F_0` is an isomorphism (P022a) and `H¹(B; ℤ) = H¹(S²; ℤ) = 0`, the
  constant-sheaf cohomology of the locally contractible metrizable base being its singular
  cohomology, which vanishes in degree one since `H₀ = ℤ` is free and `H₁ = 0`.
* `b = 1, 2`: the short exact sequence `0 → F_b → j_* L_b → Q_b → 0` (the restriction unit is a
  monomorphism with cokernel `Q_b`) gives `H¹(F_b) = 0` as soon as `H¹(B, j_* L_b) = 0` and
  `Γ(B, j_* L_b) → Γ(B, Q_b)` is onto (P020a).  The first holds because
  `H¹(B, j_* L_b) ≅ Z¹_par / B¹ ≅ A_b / D_b` (the parabolic comparison and its normalization) and
  `A_b = D_b` (P020, P021: both are `ℤ (2γ - u)` resp. `ℤ γu`).

`nearbyMiddleCohomology ℓ b` is `H¹(B, j_* j^* F_b)`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native

universe u v w

namespace Center.Native.ForwardPage

/-- The first cohomology `H¹(B, j_* j^* F_b)` of the nearby extension of `F_b`. -/
def nearbyMiddleCohomology (ℓ : ℤ) (b : ℕ) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      ((TopCat.Sheaf.OpenRestriction.nearbyExtension (X := CompactBaseCat) regularOpen).obj (directImage ℓ b)) 1)
    (CategoryTheory.Sheaf.instAddCommGroupH (X := CompactBaseCat)
      ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ b)) 1)

/-- The compactified base is path connected, being homeomorphic to the two-sphere. -/
private theorem compactBase_pathConnectedSpace : PathConnectedSpace CompactBase := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  exact compactBaseHomeomorphSphere.symm.surjective.pathConnectedSpace
    compactBaseHomeomorphSphere.symm.continuous

/-- `H¹(B; ℤ) = 0`: constant-sheaf cohomology of the locally contractible metrizable base is its
singular cohomology, which vanishes in degree one (`H₀ = ℤ` free, `H₁ = 0`). -/
private theorem baseUnitSheaf_cohomologyOne_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.H.{0} baseUnitSheaf 1) := by
  have := compactBase_pathConnectedSpace
  let _ : Module.Free ℤ ((AlgebraicTopology.SingularCochains.chains CompactBase).homology 0) :=
    Module.Free.of_equiv (SingularHomology.connectedHomologyZeroEquiv CompactBase).symm
  let _ : Module.Projective ℤ ((AlgebraicTopology.SingularCochains.chains CompactBase).homology 0) :=
    Module.Projective.of_free
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    CompactBaseCat IntegralCoefficients compactBase_locallyContractibleSpace 0).mpr
    (AlgebraicTopology.SingularCochains.uliftIntCohomology_subsingleton_of_projective_of_homology
      CompactBase 0 baseHomologyOne_subsingleton)

/-- An isomorphism of sheaves transports the vanishing of `H¹`. -/
private theorem cohomologyOne_subsingleton_of_iso
    {F G : TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat} (e : F ≅ G)
    [Subsingleton (CategoryTheory.Sheaf.H.{0} F 1)] :
    Subsingleton (CategoryTheory.Sheaf.H.{0} G 1) := by
  refine ⟨fun x y => ?_⟩
  have hback : ∀ t : CategoryTheory.Sheaf.H.{0} G 1,
      t = CategoryTheory.Sheaf.H.map e.hom 1 (CategoryTheory.Sheaf.H.map e.inv 1 t) := by
    intro t
    have h := CategoryTheory.Sheaf.H.map_comp_apply (n := 1) e.inv e.hom t
    erw [e.inv_hom_id, CategoryTheory.Sheaf.H.map_id_apply] at h
    exact h
  have hx := hback x
  have hy := hback y
  rw [hx, hy, Subsingleton.elim (CategoryTheory.Sheaf.H.map e.inv 1 x)
    (CategoryTheory.Sheaf.H.map e.inv 1 y)]

/-- A parabolic quotient whose numerator lies in the residual is trivial. -/
private theorem parabolicQuotient_subsingleton {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (h : AddEquiv.Parabolic.numerator ((ρ (AddEquiv.Parabolic.punctureLoop 0)).toAdd)
        ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd) ≤
      AddEquiv.Parabolic.residual ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd)
        ((ρ (AddEquiv.Parabolic.punctureLoop 2)).toAdd)) :
    Subsingleton (AddEquiv.Parabolic.parabolicQuotient ρ) := by
  have hq : Subsingleton ((AddEquiv.Parabolic.numerator ((ρ (AddEquiv.Parabolic.punctureLoop 0)).toAdd)
        ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd)) ⧸
      (AddEquiv.Parabolic.residual ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd)
        ((ρ (AddEquiv.Parabolic.punctureLoop 2)).toAdd)).addSubgroupOf
          (AddEquiv.Parabolic.numerator ((ρ (AddEquiv.Parabolic.punctureLoop 0)).toAdd)
            ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd))) := by
    refine ⟨fun a b => ?_⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      exact h (-a + b).property
  exact (AddEquiv.Parabolic.normalizationEquiv ρ).injective.subsingleton

/-- `H¹(B, F_b) = 0` for `b = 0, 1, 2` (textbook P020, P020a, P021, P022, P022a). -/
theorem middleColumn_subsingleton (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (hmono : ∀ b : Fin 2, Mono (restrictionUnit ℓ (b.val + 1)))
    (N04c : ∀ b j : Fin 2, Nat.card (finiteCokernelStalk ℓ b j) = finiteCokernelOrder b j)
    (N04d : ∀ b j : Fin 2, addOrderOf (finiteCokernelGenerator ℓ b j) = finiteCokernelOrder b j)
    (N05a : ∀ (b : Fin 2) (y : CompactBase), y ≠ finiteBasePoint 0 → y ≠ finiteBasePoint 1 →
      IsZero ((cokernel (restrictionUnit ℓ (b.val + 1))).presheaf.stalk y))
    (ρ₁ : FreeGroup (Fin 2) →* Multiplicative ((Fin 4 → ℤ) ≃+ (Fin 4 → ℤ)))
    (ρ₂ : FreeGroup (Fin 2) →* Multiplicative ((Fin 6 → ℤ) ≃+ (Fin 6 → ℤ)))
    (hρ₁ : ∀ (j : Fin 3) (x : Fin 4 → ℤ),
      (ρ₁ (AddEquiv.Parabolic.punctureLoop j)).toAdd x =
        ((![T₀, T₁, T₂] : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ) j).mulVec x)
    (hρ₂ : ∀ (j : Fin 3) (x : Fin 6 → ℤ),
      (ρ₂ (AddEquiv.Parabolic.punctureLoop j)).toAdd x =
        (wedge2 ((![T₀, T₁, T₂] : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ) j)).mulVec x)
    (N12_one : Subsingleton (AddEquiv.Parabolic.parabolicQuotient ρ₁) →
        Subsingleton (nearbyMiddleCohomology ℓ 1))
    (N12_two : Subsingleton (AddEquiv.Parabolic.parabolicQuotient ρ₂) →
        Subsingleton (nearbyMiddleCohomology ℓ 2))
    (b : Fin 3) : Subsingleton (CategoryTheory.Sheaf.H.{0} (directImage ℓ b.val) 1) := by
  -- the middle column through the short exact sequence `0 → F_b → j_* L_b → Q_b → 0`
  have hses : ∀ b' : Fin 2,
      Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ (b'.val + 1))) 1) →
      Subsingleton (CategoryTheory.Sheaf.H.{0} (directImage ℓ (b'.val + 1)) 1) := by
    intro b' hG
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat) :=
      ShortComplex.mk (restrictionUnit ℓ (b'.val + 1)) (cokernel.π (restrictionUnit ℓ (b'.val + 1)))
        (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel (restrictionUnit ℓ (b'.val + 1))
        mono_f := hmono b' }
    have : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₂ 1) := hG
    exact (TopCat.SheafCohomology.subsingleton_hOne_iff_globalSections_surjective hS).mpr
      (quotientSectionMap_surjective_from_stalks ℓ b' (N04c b') (N04d b') (N05a b'))
  match b with
  | 0 =>
    -- `F_0 ≅ ℤ_B` and `H¹(B; ℤ) = 0`
    have hη : IsIso (degreeZeroUnit ℓ) := degreeZeroUnit_isIso ℓ C1
    have := baseUnitSheaf_cohomologyOne_subsingleton
    exact cohomologyOne_subsingleton_of_iso (asIso (degreeZeroUnit ℓ))
  | 1 =>
    -- `A₁ = D₁ = ℤ (2γ - u)`
    have hAD : AddEquiv.Parabolic.numerator ((ρ₁ (AddEquiv.Parabolic.punctureLoop 0)).toAdd)
        ((ρ₁ (AddEquiv.Parabolic.punctureLoop 1)).toAdd) ≤
      AddEquiv.Parabolic.residual ((ρ₁ (AddEquiv.Parabolic.punctureLoop 1)).toAdd)
        ((ρ₁ (AddEquiv.Parabolic.punctureLoop 2)).toAdd) := by
      rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
      have hy' : x = (T₁ - 1).mulVec y := by
        rw [← hy]
        change (ρ₁ (AddEquiv.Parabolic.punctureLoop 1)).toAdd y - y = _
        rw [hρ₁, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
      have hz' : x = (T₀ - 1).mulVec z := by
        rw [← hz]
        change (ρ₁ (AddEquiv.Parabolic.punctureLoop 0)).toAdd z - z = _
        rw [hρ₁, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
      obtain ⟨m, hfix, hm⟩ := (Center.Native.ForwardLattice.oneParabolic_denominator x).mpr
        ((Center.Native.ForwardLattice.oneParabolic_numerator x).mp ⟨⟨y, hy'⟩, ⟨z, hz'⟩⟩)
      refine ⟨m, ?_, ?_⟩
      · change (ρ₁ (AddEquiv.Parabolic.punctureLoop 2)).toAdd m - m = 0
        rw [hρ₁]
        exact sub_eq_zero.mpr hfix
      · change (ρ₁ (AddEquiv.Parabolic.punctureLoop 1)).toAdd m - m = x
        rw [hρ₁, hm, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
    have hq := parabolicQuotient_subsingleton ρ₁ hAD
    have hG : Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ 1)) 1) :=
      N12_one hq
    exact hses 0 hG
  | 2 =>
    -- `A₂ = D₂ = ℤ γu`
    have hAD : AddEquiv.Parabolic.numerator ((ρ₂ (AddEquiv.Parabolic.punctureLoop 0)).toAdd)
        ((ρ₂ (AddEquiv.Parabolic.punctureLoop 1)).toAdd) ≤
      AddEquiv.Parabolic.residual ((ρ₂ (AddEquiv.Parabolic.punctureLoop 1)).toAdd)
        ((ρ₂ (AddEquiv.Parabolic.punctureLoop 2)).toAdd) := by
      rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
      have hy' : x = (wedge2 T₁ - 1).mulVec y := by
        rw [← hy]
        change (ρ₂ (AddEquiv.Parabolic.punctureLoop 1)).toAdd y - y = _
        rw [hρ₂, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
      have hz' : x = (wedge2 T₀ - 1).mulVec z := by
        rw [← hz]
        change (ρ₂ (AddEquiv.Parabolic.punctureLoop 0)).toAdd z - z = _
        rw [hρ₂, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
      obtain ⟨m, hfix, hm⟩ := (Center.Native.ForwardLattice.twoParabolic_denominator x).mpr
        ((Center.Native.ForwardLattice.twoParabolic_numerator x).mp ⟨⟨y, hy'⟩, ⟨z, hz'⟩⟩)
      refine ⟨m, ?_, ?_⟩
      · change (ρ₂ (AddEquiv.Parabolic.punctureLoop 2)).toAdd m - m = 0
        rw [hρ₂]
        exact sub_eq_zero.mpr hfix
      · change (ρ₂ (AddEquiv.Parabolic.punctureLoop 1)).toAdd m - m = x
        rw [hρ₂, hm, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
    have hq := parabolicQuotient_subsingleton ρ₂ hAD
    have hG : Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ 2)) 1) :=
      N12_two hq
    exact hses 1 hG

end Center.Native.ForwardPage
