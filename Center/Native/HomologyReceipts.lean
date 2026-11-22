/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData
import Center.Native.LowerPage
import Center.Native.HomologyTopology
import Lib.CategoryTheory.Sites.Leray.ResolutionAbutment
import Lib.Topology.Sheaves.SingularCochainSheaf.SimplyConnected
import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions
import Center.Native.HomologyApplication
import Center.Native.ForwardMiddleColumn
import Center.Native.ForwardProducts
import Lib.Topology.Sheaves.Cohomology.Parabolic
import Lib.Topology.Sheaves.Cohomology.ThreePunctureCutLabels
import Center.Native.ForwardTargets
import Lib.Topology.Sheaves.Cohomology.CutPairing
import Center.Native.ForwardDifferentials
import Lib.Algebra.Homology.SpectralSequence.ThreeColumnProducts

/-!
# The homology receipts of the native zero member

The total groups `Aⁿ = Hⁿ(X₀; ℤ)` of the Leray page of the native projection `f : X₀ → B`, their
low-degree properties `A¹ = 0` and `A²` torsion-free (textbook P030), and the four surjective cap
maps of the closed oriented six-manifold `X₀` that feed the vanishing of `H_k(X₀; ℤ)`,
`2 ≤ k ≤ 5` (textbook P033).
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard
open Center.Native

namespace Center.Native.Homology

/-- The total group `Aⁿ` of the Leray page of `f : X₀ → B` is additively `Hⁿ(X₀; ℤ)`. -/
def totalCohomologyAddEquiv_zero (n : ℕ) :
    toricCuspCap.Total 0 n ≃+ CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) n :=
  CategoryTheory.Sheaf.Leray.resolutionPostnikovTotalCohomologyAddEquiv (toricCuspCap.projectionHom 0) (toricCuspCap.Resolution 0) n

/-- The additive equivalence is the landed abutment equivalence. -/
theorem totalCohomologyAddEquiv_zero_toEquiv (n : ℕ) :
    (totalCohomologyAddEquiv_zero n).toEquiv = toricCuspCap.totalCohomologyEquiv 0 n :=
  rfl

/-- `A¹ = 0` and `A²` is torsion-free: `X₀` is simply connected, locally contractible and
metrizable. -/
theorem independentLowTotal_zero :
    Subsingleton (toricCuspCap.Total 0 1) ∧ Module.IsTorsionFree ℤ (toricCuspCap.Total 0 2) := by
  have : SimplyConnectedSpace (toricCuspCap.Glued 0) := toric_simplyConnectedSpace_zero
  have : MetrizableSpace (toricCuspCap.Glued 0) := native_metrizableSpace_zero
  obtain ⟨h1, h2⟩ := TopCat.SingularCochainSheaf.constantSheaf_lowCohomology
    (toricCuspCap.Glued 0) native_locallyContractibleSpace_zero
  refine ⟨(totalCohomologyAddEquiv_zero 1).injective.subsingleton, ?_⟩
  exact (totalCohomologyAddEquiv_zero 2).injective.moduleIsTorsionFree
    (totalCohomologyAddEquiv_zero 2).toAddMonoidHom fun r m => map_zsmul _ r m

/-- The paths from the marked base point of the regular open to the two face centres of the fixed
cut, along a spanning tree of the cut; the regular open is path-connected as the image of the
path-connected regular locus. -/
def nativeCutPaths :
    ∀ i : Fin 2, Path (regularMkOpen nativeMarkingBasepoint)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen nativeSurfaceCut i) := by
  letI : PathConnectedSpace regularOpen :=
    isQuotientCoveringMap_regularMkOpen.surjective.pathConnectedSpace
      isQuotientCoveringMap_regularMkOpen.isCoveringMap.continuous
  exact TopCat.Sheaf.OrientedSurface.cutTreePaths regularOpen nativeSurfaceCut
    (regularMkOpen nativeMarkingBasepoint)

end Center.Native.Homology

namespace Center.Native.Homology

/-- The Euclidean charts of `X₀`: its real model is a six-dimensional real normed space, linearly
homeomorphic to `ℝ⁶`. -/
@[instance_reducible]
def nativeEuclideanChart : ChartedSpace (EuclideanSpace ℝ (Fin 6)) (closedCenter.Space 0) :=
  by
  let e : closedCenter.Model ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [closedCenter.finrank_model])
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 6)) closedCenter.Model :=
    e.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  exact ChartedSpace.comp (EuclideanSpace ℝ (Fin 6)) closedCenter.Model (closedCenter.Space 0)

/-- An integral orientation of the simply connected six-manifold `X₀`. -/
def nativeOrientation_zero :
    letI := nativeEuclideanChart
    ManifoldOrientation.Orientation (closedCenter.Space 0) 6 :=
  letI := nativeEuclideanChart
  haveI : SimplyConnectedSpace (closedCenter.Space 0) := toric_simplyConnectedSpace_zero
  Classical.choice (ManifoldOrientation.isOrientable_of_simplyConnectedSpace
    (M := closedCenter.Space 0) (by norm_num))

/-- The four cap maps `H^k(X₀) → H_{6-k}(X₀)`, `k = 1, …, 4`, are surjective (Poincaré duality). -/
theorem nativeFourCapSurjections :
    letI := nativeEuclideanChart
    Function.Surjective (PoincareDuality.absoluteDualityMap (by norm_num : 2 ≤ 6) nativeOrientation_zero 1 5 (by norm_num)) ∧
    Function.Surjective (PoincareDuality.absoluteDualityMap (by norm_num : 2 ≤ 6) nativeOrientation_zero 2 4 (by norm_num)) ∧
    Function.Surjective (PoincareDuality.absoluteDualityMap (by norm_num : 2 ≤ 6) nativeOrientation_zero 3 3 (by norm_num)) ∧
    Function.Surjective (PoincareDuality.absoluteDualityMap (by norm_num : 2 ≤ 6) nativeOrientation_zero 4 2 (by norm_num)) :=
  letI := nativeEuclideanChart
  PoincareDuality.fourCapSurjections_of_isPoincareDuality nativeOrientation_zero
    (PoincareDuality.isPoincareDuality (by norm_num) nativeOrientation_zero)

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The degree-zero and upper direct images at framing zero (textbook P017, P022) -/

/-- The degree-zero unit `ℤ_B → F₀` is an isomorphism at framing zero. -/
theorem degreeZeroUnit_zero_isIso : IsIso (ForwardPage.degreeZeroUnit 0) :=
  ForwardPage.degreeZeroUnit_isIso 0 projectionTopology_zero

/-- `Hⁿ(T⁴; ℤ) = 0` for `n > 4`. -/
private theorem torusCohomology_subsingleton (n : ℕ) (hn : 4 < n + 1) :
    Subsingleton (TorusCohomology (n + 1)) := by
  have : Subsingleton (TorusHomology (n + 1)) :=
    PeriodTorusHigherHomology.productTorus_homology_subsingleton_of_lt hn
  have : Subsingleton (Module.Dual ℤ (TorusHomology (n + 1))) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact (torusCohomologyDual n).injective.subsingleton

/-- `F_b = 0` for `b > 4` at framing zero: its stalks vanish on the regular locus (torus fibres), at
the two cone points and at the cusp. -/
theorem directImage_zero_isZero_above_four (b : ℕ) (hb : 4 < b) :
    IsZero (ForwardPage.directImage 0 b) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  apply ForwardPage.directImage_isZero_above_four 0 (n + 1) hb
  · intro y
    obtain ⟨z, rfl⟩ := isQuotientCoveringMap_regularMkOpen.surjective y
    have := torusCohomology_subsingleton n hb
    have hS := stalkMap_isIso 0 n z
    exact (AddCommGrpCat.isZero_of_subsingleton
      (AddCommGrpCat.of (TorusCohomology (n + 1)))).of_iso
      ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (ForwardPage.directImage 0 (n + 1))
        (regularMkOpen z)) ≪≫ asIso (stalkMap 0 n z))
  · intro y hy hc
    obtain ⟨j, rfl⟩ := (nativePuncturedBaseData.2.2 y).1 hy
    fin_cases j
    · exact absurd rfl hc
    · exact @AddCommGrpCat.isZero_of_subsingleton _ (finiteStalk_zero_above_four 0 (n + 1) hb)
    · exact @AddCommGrpCat.isZero_of_subsingleton _ (finiteStalk_zero_above_four 1 (n + 1) hb)
  · have := cuspStalk_zero_above_four (n + 1) hb
    exact AddCommGrpCat.isZero_of_subsingleton _

private theorem compactBase_pathConnectedSpace' : PathConnectedSpace CompactBase := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  exact compactBaseHomeomorphSphere.symm.surjective.pathConnectedSpace
    compactBaseHomeomorphSphere.symm.continuous

/-- `H¹(B; ℤ) = H¹(S²; ℤ) = 0`. -/
private theorem baseUnitSheaf_cohomologyOne_subsingleton' :
    Subsingleton (CategoryTheory.Sheaf.H.{0} baseUnitSheaf 1) := by
  have := compactBase_pathConnectedSpace'
  let _ : Module.Free ℤ ((AlgebraicTopology.SingularCochains.chains CompactBase).homology 0) :=
    Module.Free.of_equiv (SingularHomology.connectedHomologyZeroEquiv CompactBase).symm
  let _ : Module.Projective ℤ ((AlgebraicTopology.SingularCochains.chains CompactBase).homology 0) :=
    Module.Projective.of_free
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    CompactBaseCat IntegralCoefficients compactBase_locallyContractibleSpace 0).mpr
    (AlgebraicTopology.SingularCochains.uliftIntCohomology_subsingleton_of_projective_of_homology
      CompactBase 0 baseHomologyOne_subsingleton)

/-- `E₂^{1,0} = H¹(B, F₀) = 0` at framing zero. -/
theorem middleZero_zero :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 0) 1) := by
  have := degreeZeroUnit_zero_isIso
  have := baseUnitSheaf_cohomologyOne_subsingleton'
  let e := asIso (ForwardPage.degreeZeroUnit 0)
  refine ⟨fun x y => ?_⟩
  have hback : ∀ t : CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 0) 1,
      t = CategoryTheory.Sheaf.H.map e.hom 1 (CategoryTheory.Sheaf.H.map e.inv 1 t) := by
    intro t
    have h := CategoryTheory.Sheaf.H.map_comp_apply (n := 1) e.inv e.hom t
    erw [e.inv_hom_id, CategoryTheory.Sheaf.H.map_id_apply] at h
    exact h
  rw [hback x, hback y, Subsingleton.elim (CategoryTheory.Sheaf.H.map e.inv 1 x)
    (CategoryTheory.Sheaf.H.map e.inv 1 y)]

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The regular restriction of the global sections at framing zero (textbook P023, P023a) -/

/-- The stalk unit of `Rᵇ⁺¹ f_* ℤ` is bijective at the regular points. -/
private theorem stalkUnit_zero_bijective_of_mem (b : ℕ) (y : CompactBase) (hy : y ∈ regularOpen) :
    Function.Bijective (ForwardPage.stalkUnit 0 b y) := by
  have := TopCat.Sheaf.OpenRestriction.nearbyStalkUnit_isIso_of_mem regularOpen
    (ForwardPage.directImage 0 b) y hy
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

/-- Every stalk unit of `Rᵇ⁺¹ f_* ℤ`, `b = 0, 1, 2`, is injective at framing zero. -/
private theorem stalkUnit_zero_injective (i : Fin 3) (y : CompactBase) :
    Function.Injective (ForwardPage.stalkUnit 0 (i.val + 1) y) := by
  by_cases hy : y ∈ regularOpen
  · exact (stalkUnit_zero_bijective_of_mem _ y hy).1
  · obtain ⟨j, rfl⟩ := (nativePuncturedBaseData.2.2 y).1 hy
    fin_cases j
    · exact (cuspUnit_zero_bijective ⟨i.val + 1, by omega⟩).1
    · exact finiteUnit_zero_injective 0 (i.val + 1)
    · exact finiteUnit_zero_injective 1 (i.val + 1)

/-- The regular restriction `R_b : Γ(B, F_b) → Γ(B°, F_b) ≅ ℤ` is injective at framing zero. -/
theorem regularRestriction_zero_injective (i : Fin 3) :
    Function.Injective (ForwardPage.regularRestriction 0 i) :=
  ForwardPage.regularRestriction_injective 0 i (stalkUnit_zero_injective i)

/-- At a cone point the nearby integer germ `n` extends exactly when the cokernel order divides
`n`. -/
private theorem finiteIntegerGerm_mem_range_iff (j : Fin 2) (i : Fin 3) (n : ℤ) :
    ForwardPage.nearbyIntegerGerm 0 i (FinitePoint.Charts.basePoint j) n ∈
      (ForwardPage.stalkUnit 0 (i.val + 1) (FinitePoint.Charts.basePoint j)).hom.range ↔
      (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) j i : ℕ) : ℤ) ∣ n := by
  rw [← QuotientAddGroup.eq_zero_iff, ← (finiteCokernelCoordinate_zero j i).map_eq_zero_iff,
    finiteCokernelCoordinate_zero_germ, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The image of the regular restriction is `12ℤ, 2ℤ, 2ℤ` at framing zero. -/
theorem regularRestriction_zero_range (i : Fin 3) :
    (ForwardPage.regularRestriction 0 i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i) := by
  refine ForwardPage.regularRestriction_range 0 i (FinitePoint.Charts.basePoint 0)
    (FinitePoint.Charts.basePoint 1) basePoint_zero_ne_one (stalkUnit_zero_injective i)
    fun y n => ?_
  by_cases hy : y ∈ regularOpen
  · have h0 : y ≠ FinitePoint.Charts.basePoint 0 := fun h => basePoint_notMem_regularOpen 0 (h ▸ hy)
    have h1 : y ≠ FinitePoint.Charts.basePoint 1 := fun h => basePoint_notMem_regularOpen 1 (h ▸ hy)
    exact ⟨fun _ => ⟨fun h => absurd h h0, fun h => absurd h h1⟩,
      fun _ => (stalkUnit_zero_bijective_of_mem _ y hy).2 _⟩
  · obtain ⟨j, rfl⟩ := (nativePuncturedBaseData.2.2 y).1 hy
    have hc0 : cuspPoint ≠ FinitePoint.Charts.basePoint 0 :=
      nativePuncturedBaseData.2.1.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hc1 : cuspPoint ≠ FinitePoint.Charts.basePoint 1 :=
      nativePuncturedBaseData.2.1.ne (show (0 : Fin 3) ≠ 2 by decide)
    fin_cases j
    · exact ⟨fun _ => ⟨fun h => absurd h hc0, fun h => absurd h hc1⟩,
        fun _ => (cuspUnit_zero_bijective ⟨i.val + 1, by omega⟩).2 _⟩
    · change _ ∈ _ ↔ (FinitePoint.Charts.basePoint 0 = FinitePoint.Charts.basePoint 0 → _) ∧
        (FinitePoint.Charts.basePoint 0 = FinitePoint.Charts.basePoint 1 → _)
      refine (finiteIntegerGerm_mem_range_iff 0 i n).trans ?_
      have hcast : ((((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) 0 i : ℕ)) : ℤ) =
          (![3, 1, 1] : Fin 3 → ℤ) i := by fin_cases i <;> rfl
      rw [hcast]
      exact ⟨fun h => ⟨fun _ => h, fun h' => absurd h' basePoint_zero_ne_one⟩, fun h => h.1 rfl⟩
    · change _ ∈ _ ↔ (FinitePoint.Charts.basePoint 1 = FinitePoint.Charts.basePoint 0 → _) ∧
        (FinitePoint.Charts.basePoint 1 = FinitePoint.Charts.basePoint 1 → _)
      refine (finiteIntegerGerm_mem_range_iff 1 i n).trans ?_
      have hcast : ((((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) 1 i : ℕ)) : ℤ) =
          (![4, 2, 2] : Fin 3 → ℤ) i := by fin_cases i <;> rfl
      rw [hcast]
      exact ⟨fun h => ⟨fun h' => absurd h'.symm basePoint_zero_ne_one, fun _ => h⟩, fun h => h.2 rfl⟩

/-- The additive source coordinates `E₂^{0,b} ≃ ℤ` of the Leray page at framing zero. -/
def sourceCoordinates_zero (i : Fin 3) : toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ :=
  ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
    (regularRestriction_zero_range i)

/-- The page-two source generators `E₂^{0,b}` of coordinate `1` at framing zero. -/
def sourceGenerator_zero (i : Fin 3) :
    ((toricCuspCap.spectralSequence 0).page 2).X (0, i.val + 1) :=
  ForwardPage.sourcePageClass 0 regularRestriction_zero_injective regularRestriction_zero_range i

end Center.Native.Homology

namespace Center.Native.Homology

open TopCat.Sheaf.Parabolic

/-! ### The middle column at framing zero (textbook P026) -/

private theorem finiteBasePoint_eq (j : Fin 2) :
    ForwardPage.finiteBasePoint j = FinitePoint.Charts.basePoint j := by
  fin_cases j
  · change (baseMk ⟨t₁ * Complex.I, _⟩ : CompactBase) = (baseMk (FinitePoint.Charts.point 0) : CompactBase)
    congr 2
  · change (baseMk ⟨Complex.I, _⟩ : CompactBase) = (baseMk (FinitePoint.Charts.point 1) : CompactBase)
    congr 2

/-- The restriction units `F_b → j_* j^* F_b`, `b = 1, 2`, are monomorphisms at framing zero. -/
private theorem restrictionUnit_zero_mono (b : Fin 2) :
    Mono (ForwardPage.restrictionUnit 0 (b.val + 1)) := by
  have : ∀ y : CompactBase, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (ForwardPage.restrictionUnit 0 (b.val + 1)).hom) := fun y =>
    (AddCommGrpCat.mono_iff_injective _).2 (stalkUnit_zero_injective b.castSucc y)
  exact TopCat.Presheaf.mono_of_stalk_mono _

/-- The stalk of the quotient `Q_b` at a cone point, in the coordinate of the integer germs. -/
private def finiteQuotientStalkEquiv (b : Fin 2) (j : Fin 2) :
    (cokernel (ForwardPage.restrictionUnit 0 (b.val + 1))).presheaf.stalk
      (FinitePoint.Charts.basePoint j) ≃+
      ZMod ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) j b.castSucc) :=
  (TopCat.Sheaf.stalkCokernelIso (ForwardPage.restrictionUnit 0 (b.val + 1))
    (FinitePoint.Charts.basePoint j)).addCommGroupIsoToAddEquiv.trans
    ((AddCommGrpCat.cokernelIsoQuotient (ForwardPage.stalkUnit 0 (b.val + 1)
      (FinitePoint.Charts.basePoint j))).addCommGroupIsoToAddEquiv.trans
        (finiteCokernelCoordinate_zero j b.castSucc))

/-- The orders `3, 4` (degree one) and `1, 2` (degree two) of the quotient stalks at the cone
points. -/
private theorem finiteCokernelStalk_zero_card (b j : Fin 2) :
    Nat.card (ForwardPage.finiteCokernelStalk 0 b j) = ForwardPage.finiteCokernelOrder b j := by
  change Nat.card ((cokernel (ForwardPage.restrictionUnit 0 (b.val + 1))).presheaf.stalk
    (ForwardPage.finiteBasePoint j)) = _
  rw [finiteBasePoint_eq j, Nat.card_congr (finiteQuotientStalkEquiv b j).toEquiv]
  have : NeZero ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) j b.castSucc) :=
    ⟨by fin_cases j <;> fin_cases b <;> decide⟩
  rw [Nat.card_zmod]
  fin_cases j <;> fin_cases b <;> rfl

/-- The marked generators of the quotient stalks have the full orders. -/
private theorem finiteCokernelGenerator_zero_order (b j : Fin 2) :
    addOrderOf (ForwardPage.finiteCokernelGenerator 0 b j) = ForwardPage.finiteCokernelOrder b j := by
  have key : ∀ (y : CompactBase) (hy : y = FinitePoint.Charts.basePoint j),
      addOrderOf ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
        (cokernel.π (ForwardPage.restrictionUnit 0 (b.val + 1))).hom
          (ForwardPage.nearbyIntegerGerm 0 b.castSucc y 1)) =
        (![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) j b.castSucc := by
    intro y hy
    subst hy
    have h1 : finiteQuotientStalkEquiv b j ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
        (FinitePoint.Charts.basePoint j)).map (cokernel.π (ForwardPage.restrictionUnit 0 (b.val + 1))).hom
          (ForwardPage.nearbyIntegerGerm 0 b.castSucc (FinitePoint.Charts.basePoint j) 1)) = 1 := by
      have hπ := ConcreteCategory.congr_hom (TopCat.Sheaf.stalk_cokernelπ_comp_stalkCokernelIso_hom
        (ForwardPage.restrictionUnit 0 (b.val + 1)) (FinitePoint.Charts.basePoint j))
          (ForwardPage.nearbyIntegerGerm 0 b.castSucc (FinitePoint.Charts.basePoint j) 1)
      change finiteCokernelCoordinate_zero j b.castSucc
        ((AddCommGrpCat.cokernelIsoQuotient _).hom ((TopCat.Sheaf.stalkCokernelIso
          (ForwardPage.restrictionUnit 0 (b.val + 1)) (FinitePoint.Charts.basePoint j)).hom
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (FinitePoint.Charts.basePoint j)).map
              (cokernel.π (ForwardPage.restrictionUnit 0 (b.val + 1))).hom
                (ForwardPage.nearbyIntegerGerm 0 b.castSucc (FinitePoint.Charts.basePoint j) 1)))) = 1
      have hq : (AddCommGrpCat.cokernelIsoQuotient (ForwardPage.stalkUnit 0 (b.val + 1)
          (FinitePoint.Charts.basePoint j))).hom ((cokernel.π (ForwardPage.stalkUnit 0 (b.val + 1)
            (FinitePoint.Charts.basePoint j)))
              (ForwardPage.nearbyIntegerGerm 0 b.castSucc (FinitePoint.Charts.basePoint j) 1)) =
          QuotientAddGroup.mk (ForwardPage.nearbyIntegerGerm 0 b.castSucc
            (FinitePoint.Charts.basePoint j) 1) :=
        cokernel.π_desc_apply (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint j))
          _ _ _
      refine (congrArg (fun t => finiteCokernelCoordinate_zero j b.castSucc
        ((AddCommGrpCat.cokernelIsoQuotient (ForwardPage.stalkUnit 0 (b.val + 1)
          (FinitePoint.Charts.basePoint j))).hom t)) hπ).trans ?_
      refine (congrArg (finiteCokernelCoordinate_zero j b.castSucc) hq).trans ?_
      rw [finiteCokernelCoordinate_zero_germ]
      exact Int.cast_one
    refine ((finiteQuotientStalkEquiv b j).addOrderOf_eq _).symm.trans ?_
    rw [h1, ZMod.addOrderOf_one]
  refine (key _ (finiteBasePoint_eq j)).trans ?_
  fin_cases j <;> fin_cases b <;> rfl

/-- Away from the cone points the quotient stalks vanish: the stalk units are onto. -/
private theorem cokernelStalk_zero_isZero (b : Fin 2) (y : CompactBase)
    (h0 : y ≠ ForwardPage.finiteBasePoint 0) (h1 : y ≠ ForwardPage.finiteBasePoint 1) :
    IsZero ((cokernel (ForwardPage.restrictionUnit 0 (b.val + 1))).presheaf.stalk y) := by
  rw [finiteBasePoint_eq] at h0 h1
  have hsurj : Function.Surjective (ForwardPage.stalkUnit 0 (b.val + 1) y) := by
    by_cases hy : y ∈ regularOpen
    · exact (stalkUnit_zero_bijective_of_mem _ y hy).2
    · obtain ⟨j, rfl⟩ := (nativePuncturedBaseData.2.2 y).1 hy
      fin_cases j
      · exact (cuspUnit_zero_bijective ⟨b.val + 1, by omega⟩).2
      · exact absurd rfl h0
      · exact absurd rfl h1
  have : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (ForwardPage.restrictionUnit 0 (b.val + 1)).hom) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hsurj
  exact TopCat.Sheaf.stalkCokernel_isZero_of_epi (X := CompactBaseCat)
    (ForwardPage.restrictionUnit 0 (b.val + 1)) y

private theorem nativeOneApplication
    (hq : Subsingleton (AddEquiv.Parabolic.parabolicQuotient nativeParabolicOneAction)) :
    Subsingleton (ForwardPage.nearbyMiddleCohomology 0 1) := by
  let D := TwoOpenParabolicData.coefficientEquiv regularOpen (RegularSheaf 0 0) _
    nativeParabolicOneAction nativeParabolicOneCoordinate
    (fun g m => by simp [nativeParabolicOneAction, coordinateAction])
    (nativeParabolicFiniteCoverData 0)
  exact cohomologyOne_subsingleton_of_parabolicQuotient regularOpen _ (RegularSheaf 0 0) D hq

private theorem nativeTwoApplication
    (hq : Subsingleton (AddEquiv.Parabolic.parabolicQuotient nativeParabolicTwoAction)) :
    Subsingleton (ForwardPage.nearbyMiddleCohomology 0 2) := by
  let D := TwoOpenParabolicData.coefficientEquiv regularOpen (RegularSheaf 0 1) _
    nativeParabolicTwoAction nativeParabolicTwoCoordinate
    (fun g m => by simp [nativeParabolicTwoAction, coordinateAction])
    (nativeParabolicFiniteCoverData 1)
  exact cohomologyOne_subsingleton_of_parabolicQuotient regularOpen _ (RegularSheaf 0 1) D hq

/-- The middle column vanishes in fibre degrees one and two at framing zero:
`H¹(B, Rᵇ f_* ℤ) = 0` for `b = 1, 2`. -/
theorem middleColumn_zero_positive (b : Fin 2) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 (b.val + 1)) 1) :=
  ForwardPage.middleColumn_subsingleton 0 projectionTopology_zero restrictionUnit_zero_mono
    finiteCokernelStalk_zero_card finiteCokernelGenerator_zero_order cokernelStalk_zero_isZero
    nativeParabolicOneAction nativeParabolicTwoAction
    nativeParabolicOneAction_matrix nativeParabolicTwoAction_matrix
    nativeOneApplication nativeTwoApplication ⟨b.val + 1, by omega⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-- The middle column vanishes in every fibre degree at framing zero:
`H¹(B, Rᵇ f_* ℤ) = 0` for `b = 0, 1, 2`. -/
theorem middleColumn_zero_allThree (b : Fin 3) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 b.val) 1) := by
  rcases b with ⟨_ | k, hk⟩
  · exact middleZero_zero
  · exact middleColumn_zero_positive ⟨k, by omega⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The edge Leibniz rule of the native resolution differential (textbook P028) -/

/-- The page-two differential of the native Leray spectral sequence at framing zero is a
derivation of the page product on `E₂^{0,1} × E₂^{0,2}`:
`d₂(xy) = d₂(x) y - x d₂(y)` in `E₂^{2,2}`. -/
theorem literalEdgeLeibniz_zero_1_2
    (x : ((toricCuspCap.spectralSequence 0).page 2).X (0, 1))
    (y : ((toricCuspCap.spectralSequence 0).page 2).X (0, 2)) :
    ((toricCuspCap.spectralSequence 0).page 2).d (0, 3) (2, 2) (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 0 2 0 3 rfl rfl x y) =
      ForwardPage.pageProduct 0 projectionTopology_zero 2 0 0 2 2 2 rfl rfl (((toricCuspCap.spectralSequence 0).page 2).d (0, 1) (2, 0) (x)) y +
      (-1 : ℤ) ^ 1 • ForwardPage.pageProduct 0 projectionTopology_zero 0 1 2 1 2 2 rfl rfl x (((toricCuspCap.spectralSequence 0).page 2).d (0, 2) (2, 1) (y)) := by
  let _ : T2Space (ToricClosed 0) := projectionTopology_zero.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed 0), ParacompactSpace V := projectionTopology_zero.2.2.2.2.2.1
  exact CategoryTheory.Sheaf.Leray.SingularComparison.literal_d2_leibniz
    (toricCuspCap.projectionHom 0) projectionTopology_zero.2.2.2.2.1 (toricCuspCap.Resolution 0) 0 1 x y

/-- The page-two differential of the native Leray spectral sequence at framing zero is a
derivation of the page product on `E₂^{0,2} × E₂^{0,3}`:
`d₂(xy) = d₂(x) y + x d₂(y)` in `E₂^{2,4}`. -/
theorem literalEdgeLeibniz_zero_2_3
    (x : ((toricCuspCap.spectralSequence 0).page 2).X (0, 2))
    (y : ((toricCuspCap.spectralSequence 0).page 2).X (0, 3)) :
    ((toricCuspCap.spectralSequence 0).page 2).d (0, 5) (2, 4) (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 0 3 0 5 rfl rfl x y) =
      ForwardPage.pageProduct 0 projectionTopology_zero 2 1 0 3 2 4 rfl rfl (((toricCuspCap.spectralSequence 0).page 2).d (0, 2) (2, 1) (x)) y +
      (-1 : ℤ) ^ 2 • ForwardPage.pageProduct 0 projectionTopology_zero 0 2 2 2 2 4 rfl rfl x (((toricCuspCap.spectralSequence 0).page 2).d (0, 3) (2, 2) (y)) := by
  let _ : T2Space (ToricClosed 0) := projectionTopology_zero.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed 0), ParacompactSpace V := projectionTopology_zero.2.2.2.2.2.1
  exact CategoryTheory.Sheaf.Leray.SingularComparison.literal_d2_leibniz
    (toricCuspCap.projectionHom 0) projectionTopology_zero.2.2.2.2.1 (toricCuspCap.Resolution 0) 1 2 x y

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The zero-framing restriction units on `H²` (textbook P024, P025a) -/

/-- At framing zero, for each of the four target degrees `b = 0, 1, 2, 4`, the restriction unit
`F_b ⟶ j_* j^* F_b` to the regular locus is bijective on `H²`. -/
theorem restrictionUnit_H2_zero_bijective : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (ForwardPage.restrictionUnit 0 (ForwardPage.targetDegree i)) 2) :=
  fun i => ForwardPage.restrictionUnitH2_bijective 0 (ForwardPage.targetDegree i)

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The target generators in a common base orientation at framing zero (textbook P025, P039a) -/

/-- The four comparisons `H²(B, j_* j^* F_b) ≅ (H^b(T⁴; ℤ))_Γ`, `b = 0, 1, 2, 4`, at framing zero in
one common orientation of the base: the top comparison of the fixed cut `nativeSurfaceCut`, with
the paths `nativeCutPaths` from the marked regular base point to its two face centres. -/
def commonOrientationTargets_zero : ∀ i : Fin 4, ForwardPage.nearbyTargetCohomology 0 (ForwardPage.targetDegree i) ≃+ ForwardPage.targetCoinvariant i :=
  ForwardPage.nativeTopComparison 0 projectionTopology_zero nativeSurfaceCut nativeMarkingBasepoint nativeCutPaths

/-- The additive target coordinates `E₂^{2,b} = H²(B, F_b) ≃ ℤ`, `b = 0, 1, 2, 4`, at framing
zero in the common base orientation. -/
def targetCoordinates_zero (i : Fin 4) :
    CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 (ForwardPage.targetDegree i)) 2 ≃ₗ[ℤ] ℤ :=
  ForwardPage.targetCoordinate 0 i (commonOrientationTargets_zero i) (restrictionUnit_H2_zero_bijective i)

/-- The page-two target generators `E₂^{2,b}`, `b = 0, 1, 2, 4`, of coordinate `1` at framing zero
in the common base orientation. -/
def targetGenerator_zero (i : Fin 4) :
    ((toricCuspCap.spectralSequence 0).page 2).X (2, ForwardPage.targetDegree i) :=
  ForwardPage.targetPageClass 0 i (commonOrientationTargets_zero i) (restrictionUnit_H2_zero_bijective i)

/-- The four mixed products of source and target generators at framing zero (textbook P039a):
`t₀ a₂ = 24 t₂`, `a₁ t₁ = 12 t₂`, `t₁ a₃ = -2 t₄` and `a₂ t₂ = 2 t₄`. -/
theorem mixedProductIdentities_zero :
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 0 0 2 2 2 rfl rfl (targetGenerator_zero 0) (sourceGenerator_zero 1) = (24 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 2 1 2 2 rfl rfl (sourceGenerator_zero 0) (targetGenerator_zero 1) = (12 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 1 0 3 2 4 rfl rfl (targetGenerator_zero 1) (sourceGenerator_zero 2) = (-2 : ℤ) • targetGenerator_zero 3) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 2 2 2 4 rfl rfl (sourceGenerator_zero 1) (targetGenerator_zero 2) = (2 : ℤ) • targetGenerator_zero 3) :=
  ⟨ForwardPage.target_zero_cup_source_two_geometric 0 projectionTopology_zero nativeSurfaceCut
      nativeMarkingBasepoint nativeCutPaths regularRestriction_zero_injective
      regularRestriction_zero_range,
    ForwardPage.source_one_cup_target_one_geometric 0 projectionTopology_zero nativeSurfaceCut
      nativeMarkingBasepoint nativeCutPaths regularRestriction_zero_injective
      regularRestriction_zero_range,
    ForwardPage.target_one_cup_source_three_geometric 0 projectionTopology_zero nativeSurfaceCut
      nativeMarkingBasepoint nativeCutPaths regularRestriction_zero_injective
      regularRestriction_zero_range,
    ForwardPage.source_two_cup_target_two_geometric 0 projectionTopology_zero nativeSurfaceCut
      nativeMarkingBasepoint nativeCutPaths regularRestriction_zero_injective
      regularRestriction_zero_range⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-- The nearby target comparisons `H²(B, j_* j^* F_b) ≅ (H^b(T⁴; ℤ))_Γ`, `b = 0, 1, 2, 4`, at
framing zero: the comparisons in the common base orientation. -/
def nearbyTargets_zero : ∀ i : Fin 4, ForwardPage.nearbyTargetCohomology 0 (ForwardPage.targetDegree i) ≃+ ForwardPage.targetCoinvariant i :=
  commonOrientationTargets_zero

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The six page products at framing zero (textbook P039, P039a) -/

/-- The six page products of the generators at framing zero: `a₁ a₂ = 12 a₃`, `a₂ a₃ = 0` (there
is no fibre degree five), and the four mixed products `t₀ a₂ = 24 t₂`, `a₁ t₁ = 12 t₂`,
`t₁ a₃ = -2 t₄`, `a₂ t₂ = 2 t₄`. -/
theorem sixProductIdentities_zero :
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 0 2 0 3 rfl rfl (sourceGenerator_zero 0) (sourceGenerator_zero 1) = (12 : ℤ) • sourceGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 0 3 0 5 rfl rfl (sourceGenerator_zero 1) (sourceGenerator_zero 2) = 0) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 0 0 2 2 2 rfl rfl (targetGenerator_zero 0) (sourceGenerator_zero 1) = (24 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 2 1 2 2 rfl rfl (sourceGenerator_zero 0) (targetGenerator_zero 1) = (12 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 1 0 3 2 4 rfl rfl (targetGenerator_zero 1) (sourceGenerator_zero 2) = (-2 : ℤ) • targetGenerator_zero 3) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 2 2 2 4 rfl rfl (sourceGenerator_zero 1) (targetGenerator_zero 2) = (2 : ℤ) • targetGenerator_zero 3) :=
  ⟨ForwardPage.source_one_cup_two 0 projectionTopology_zero regularRestriction_zero_injective
      regularRestriction_zero_range,
    ForwardPage.degree_five_product_zero 0 (directImage_zero_isZero_above_four 5 (by norm_num))
      projectionTopology_zero _ _,
    mixedProductIdentities_zero⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The common unit of the lower differentials at framing zero (textbook P031) -/

/-- An integral bilinear map, read as a biadditive map. -/
private def biadditive {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →ₗ[ℤ] B →ₗ[ℤ] C) : A →+ B →+ C :=
  AddMonoidHom.mk' (fun x => (f x).toAddMonoidHom) fun x y => by
    ext z
    simp

/-- The source coordinate `E₂^{0,b+1} ≃ ℤ`, `b = 0, 1, 2`, of the literal page two at framing zero:
the identification with the Leray term followed by the source coordinate. -/
private def sourcePageCoordinate (i : Fin 3) : toricCuspCap.PageTwoTerm 0 0 i.succ ≃+ ℤ :=
  ((toricCuspCap.pageTwoTermEquivLeray 0 0 i.succ).trans (sourceCoordinates_zero i)).toAddEquiv

/-- The source generator is the source class of coordinate `1`. -/
private theorem sourcePageCoordinate_symm_one (i : Fin 3) :
    (sourcePageCoordinate i).symm 1 = sourceGenerator_zero i := by
  rw [AddEquiv.symm_apply_eq]
  simp [sourcePageCoordinate, sourceGenerator_zero, ForwardPage.sourcePageClass,
    sourceCoordinates_zero]

/-- The target coordinate `E₂^{2,b} ≃ ℤ`, `b = 0, 1, 2, 4`, of the page-two group at framing zero in
the common base orientation. -/
private def targetGeneratorCoordinate (j : Fin 4) :
    ((toricCuspCap.spectralSequence 0).page 2).X (2, ForwardPage.targetDegree j) ≃+ ℤ :=
  (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
    (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree j)).trans
      (targetCoordinates_zero j).toAddEquiv

/-- The target generator is the target class of coordinate `1`. -/
private theorem targetGeneratorCoordinate_symm_one (j : Fin 4) :
    (targetGeneratorCoordinate j).symm 1 = targetGenerator_zero j := by
  refine ((targetGeneratorCoordinate j).symm_apply_eq).2 ?_
  simp [targetGeneratorCoordinate, targetGenerator_zero, ForwardPage.targetPageClass,
    ForwardPage.targetClass, targetCoordinates_zero, commonOrientationTargets_zero]

/-- The literal lower target coordinate of `E₂^{2,0}` is the target coordinate. -/
private theorem literalLowerTargetCoordinate_zero_apply
    (y : toricCuspCap.PageTwoTerm 0 2 (Fin.castSucc 0)) :
    ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 0 y =
      targetGeneratorCoordinate 0 y := by
  have e₁ : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective 0 y =
      ForwardPage.lowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 0
        (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
          (toricCuspCap.Resolution 0) 2 (Fin.castSucc (0 : Fin 3)).val y) := rfl
  have e₂ : targetGeneratorCoordinate 0 y =
      ForwardPage.targetCoordinate 0 0 (nearbyTargets_zero 0) (restrictionUnit_H2_zero_bijective 0)
        (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
          (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree 0) y) := rfl
  rw [e₁, e₂]
  have hL : ForwardPage.lowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 0 =
      ForwardPage.targetCoordinate 0 0 (nearbyTargets_zero 0) (restrictionUnit_H2_zero_bijective 0) :=
    rfl
  have hE : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
      (toricCuspCap.Resolution 0) 2 (Fin.castSucc (0 : Fin 3)).val y =
      CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
        (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree 0) y := rfl
  exact congr (congrArg DFunLike.coe hL) hE

/-- The literal lower target coordinate of `E₂^{2,1}` is the target coordinate. -/
private theorem literalLowerTargetCoordinate_one_apply
    (y : toricCuspCap.PageTwoTerm 0 2 (Fin.castSucc 1)) :
    ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 1 y =
      targetGeneratorCoordinate 1 y := by
  have e₁ : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective 1 y =
      ForwardPage.lowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 1
        (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
          (toricCuspCap.Resolution 0) 2 (Fin.castSucc (1 : Fin 3)).val y) := rfl
  have e₂ : targetGeneratorCoordinate 1 y =
      ForwardPage.targetCoordinate 0 1 (nearbyTargets_zero 1) (restrictionUnit_H2_zero_bijective 1)
        (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
          (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree 1) y) := rfl
  rw [e₁, e₂]
  have hL : ForwardPage.lowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 1 =
      ForwardPage.targetCoordinate 0 1 (nearbyTargets_zero 1) (restrictionUnit_H2_zero_bijective 1) :=
    rfl
  have hE : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
      (toricCuspCap.Resolution 0) 2 (Fin.castSucc (1 : Fin 3)).val y =
      CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
        (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree 1) y := rfl
  exact congr (congrArg DFunLike.coe hL) hE

/-- The literal lower target coordinate of `E₂^{2,2}` is the target coordinate. -/
private theorem literalLowerTargetCoordinate_two_apply
    (y : toricCuspCap.PageTwoTerm 0 2 (Fin.castSucc 2)) :
    ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 2 y =
      targetGeneratorCoordinate 2 y := by
  have e₁ : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective 2 y =
      ForwardPage.lowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 2
        (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
          (toricCuspCap.Resolution 0) 2 (Fin.castSucc (2 : Fin 3)).val y) := rfl
  have e₂ : targetGeneratorCoordinate 2 y =
      ForwardPage.targetCoordinate 0 2 (nearbyTargets_zero 2) (restrictionUnit_H2_zero_bijective 2)
        (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
          (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree 2) y) := rfl
  rw [e₁, e₂]
  have hL : ForwardPage.lowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective 2 =
      ForwardPage.targetCoordinate 0 2 (nearbyTargets_zero 2) (restrictionUnit_H2_zero_bijective 2) :=
    rfl
  have hE : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
      (toricCuspCap.Resolution 0) 2 (Fin.castSucc (2 : Fin 3)).val y =
      CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
        (toricCuspCap.Resolution 0) 2 (ForwardPage.targetDegree 2) y := rfl
  exact congr (congrArg DFunLike.coe hL) hE

/-- The top target generator `t₄ ∈ E₂^{2,4}` has infinite order. -/
private theorem targetGenerator_zero_three_injective :
    Function.Injective (fun z : ℤ => z • targetGenerator_zero 3) := by
  intro a b hab
  have h := congrArg (targetGeneratorCoordinate 3) hab
  simp only [← targetGeneratorCoordinate_symm_one, map_zsmul, AddEquiv.apply_symm_apply,
    smul_eq_mul, mul_one] at h
  exact h

/-- The middle groups `E₂^{1,1}`, `E₂^{1,2}` of the page two vanish at framing zero. -/
private theorem middlePage_zero_isZero (j : Fin 2) :
    IsZero (((toricCuspCap.spectralSequence 0).page 2).X (1, j.val + 1)) := by
  have : Subsingleton (CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 (j.val + 1)) 1) :=
    middleColumn_zero_positive j
  have : Subsingleton (((toricCuspCap.spectralSequence 0).page 2).X (1, j.val + 1)) :=
    (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom 0)
      (toricCuspCap.Resolution 0) 1 (j.val + 1)).injective.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The three-column theorem at framing zero, with `R = S = 12` and `T = 2`: the three lower
differentials send the source generators to one common unit multiple of the target generators,
they are bijective, and the total groups `A²`, `A³` vanish. -/
private theorem threeColumn_zero :
    ∃ m : ℤ, (m = -1 ∨ m = 1) ∧
      ((toricCuspCap.spectralSequence 0).page 2).d (0, 1) (2, 0) (sourceGenerator_zero 0) =
        m • targetGenerator_zero 0 ∧
      ((toricCuspCap.spectralSequence 0).page 2).d (0, 2) (2, 1) (sourceGenerator_zero 1) =
        m • targetGenerator_zero 1 ∧
      ((toricCuspCap.spectralSequence 0).page 2).d (0, 3) (2, 2) (sourceGenerator_zero 2) =
        m • targetGenerator_zero 2 ∧
      (∀ i : Fin 3, Function.Bijective (toricCuspCap.lowerD₂ 0 i)) ∧
      Subsingleton (toricCuspCap.Total 0 2) ∧ Subsingleton (toricCuspCap.Total 0 3) := by
  have : (toricCuspCap.spectralObject 0).IsFirstQuadrant := by
    unfold CuspCapData.spectralObject CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralObject
    infer_instance
  obtain ⟨h1, h2⟩ := independentLowTotal_zero
  obtain ⟨p12, p23, p02, p11, p13, p22⟩ := sixProductIdentities_zero
  have hleib12 := literalEdgeLeibniz_zero_1_2 (sourceGenerator_zero 0) (sourceGenerator_zero 1)
  have hleib23 := literalEdgeLeibniz_zero_2_3 (sourceGenerator_zero 1) (sourceGenerator_zero 2)
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg] at hleib12
  rw [neg_one_sq, one_smul] at hleib23
  rw [show (24 : ℤ) = 12 + 12 by norm_num] at p02
  simp only [← sourcePageCoordinate_symm_one, ← targetGeneratorCoordinate_symm_one] at p12 p23 p02 p11 p13 p22 hleib12 hleib23
  obtain ⟨m, hm, hd₁, hd₂, hd₃, hb₁, hb₂, hb₃, hA₂, hA₃⟩ :=
    CategoryTheory.Abelian.SpectralObject.lowerDifferentials_bijective_and_lowTotal_subsingleton
      (toricCuspCap.spectralObject 0)
      (fun a b ha => toricCuspCap.pageTwo_isZero_of_three_le 0 a b ha)
      (middlePage_zero_isZero 0) (middlePage_zero_isZero 1)
      (sourcePageCoordinate 0) (sourcePageCoordinate 1) (sourcePageCoordinate 2)
      (targetGeneratorCoordinate 0) (targetGeneratorCoordinate 1) (targetGeneratorCoordinate 2)
      (targetGenerator_zero 3) targetGenerator_zero_three_injective
      (biadditive (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 0 2 0 3 rfl rfl))
      (biadditive (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 0 3 0 5 rfl rfl))
      (biadditive (ForwardPage.pageProduct 0 projectionTopology_zero 2 0 0 2 2 2 rfl rfl))
      (biadditive (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 2 1 2 2 rfl rfl))
      (biadditive (ForwardPage.pageProduct 0 projectionTopology_zero 2 1 0 3 2 4 rfl rfl))
      (biadditive (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 2 2 2 4 rfl rfl))
      12 12 2 (by norm_num) (by norm_num)
      p12 p23 p02 p11 p13 p22 hleib12 hleib23 h1 h2
  refine ⟨m, hm, ?_, ?_, ?_, fun i => ?_, hA₂, hA₃⟩
  · rw [← sourcePageCoordinate_symm_one, ← targetGeneratorCoordinate_symm_one]
    exact hd₁
  · rw [← sourcePageCoordinate_symm_one, ← targetGeneratorCoordinate_symm_one]
    exact hd₂
  · rw [← sourcePageCoordinate_symm_one, ← targetGeneratorCoordinate_symm_one]
    exact hd₃
  · fin_cases i
    · exact hb₁
    · exact hb₂
    · exact hb₃

/-- A lower differential that sends the source generator to `m` times the target generator sends
the source class of coordinate `n` to the target class of coordinate `m n`. -/
private theorem lowerD₂_coordinate (i : Fin 3) (m : ℤ)
    (hgen : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective i (toricCuspCap.lowerD₂ 0 i (sourceGenerator_zero i)) = m)
    (n : ℤ) :
    ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective i (toricCuspCap.lowerD₂ 0 i ((toricCuspCap.pageTwoTermEquivLeray 0 0 i.succ).symm
        ((ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
          (regularRestriction_zero_range i)).symm n))) = m * n := by
  have hn : (ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
      (regularRestriction_zero_range i)).symm n =
      n • (ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
        (regularRestriction_zero_range i)).symm 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [hn, map_zsmul, map_zsmul, map_zsmul]
  have hs : (toricCuspCap.pageTwoTermEquivLeray 0 0 i.succ).symm
      ((ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
        (regularRestriction_zero_range i)).symm 1) = sourceGenerator_zero i := by
    simp only [sourceGenerator_zero, ForwardPage.sourcePageClass]
  rw [hs, hgen, smul_eq_mul, mul_comm]

/-- **The common unit** at framing zero: in the source and target coordinates, the three lower
differentials `d₂ : E₂^{0,b+1} → E₂^{2,b}` are multiplication by one and the same unit `m = ±1`. -/
theorem commonUnit_exists_zero :
    ∃ m : ℤ, (m = -1 ∨ m = 1) ∧
      ∀ (i : Fin 3) (n : ℤ), ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective i (toricCuspCap.lowerD₂ 0 i ((toricCuspCap.pageTwoTermEquivLeray 0 0 i.succ).symm
        ((ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
          (regularRestriction_zero_range i)).symm n))) = m * n := by
  obtain ⟨m, hm, hd₁, hd₂, hd₃, -⟩ := threeColumn_zero
  have h₀ : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective 0 (toricCuspCap.lowerD₂ 0 0 (sourceGenerator_zero 0)) = m := by
    rw [literalLowerTargetCoordinate_zero_apply]
    change targetGeneratorCoordinate 0
      (((toricCuspCap.spectralSequence 0).page 2).d (0, 1) (2, 0) (sourceGenerator_zero 0)) = m
    rw [hd₁, map_zsmul, ← targetGeneratorCoordinate_symm_one, AddEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  have h₁ : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective 1 (toricCuspCap.lowerD₂ 0 1 (sourceGenerator_zero 1)) = m := by
    rw [literalLowerTargetCoordinate_one_apply]
    change targetGeneratorCoordinate 1
      (((toricCuspCap.spectralSequence 0).page 2).d (0, 2) (2, 1) (sourceGenerator_zero 1)) = m
    rw [hd₂, map_zsmul, ← targetGeneratorCoordinate_symm_one, AddEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  have h₂ : ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective 2 (toricCuspCap.lowerD₂ 0 2 (sourceGenerator_zero 2)) = m := by
    rw [literalLowerTargetCoordinate_two_apply]
    change targetGeneratorCoordinate 2
      (((toricCuspCap.spectralSequence 0).page 2).d (0, 3) (2, 2) (sourceGenerator_zero 2)) = m
    rw [hd₃, map_zsmul, ← targetGeneratorCoordinate_symm_one, AddEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  have h : ∀ i : Fin 3, ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero
      restrictionUnit_H2_zero_bijective i (toricCuspCap.lowerD₂ 0 i (sourceGenerator_zero i)) = m
    | ⟨0, _⟩ => h₀
    | ⟨1, _⟩ => h₁
    | ⟨2, _⟩ => h₂
  exact ⟨m, hm, fun i => lowerD₂_coordinate i m (h i)⟩

/-- The common unit `m = ±1` of the lower differentials at framing zero. -/
def commonUnit_zero : ℤ :=
  Classical.choose commonUnit_exists_zero

/-- The common unit is `±1` and the three lower differentials are multiplication by it. -/
theorem commonUnit_zero_spec :
    (commonUnit_zero = -1 ∨ commonUnit_zero = 1) ∧
      ∀ (i : Fin 3) (n : ℤ), ForwardPage.literalLowerTargetCoordinate 0 nearbyTargets_zero restrictionUnit_H2_zero_bijective i (toricCuspCap.lowerD₂ 0 i ((toricCuspCap.pageTwoTermEquivLeray 0 0 i.succ).symm
        ((ForwardPage.sourceLerayCoordinate 0 i (regularRestriction_zero_injective i)
          (regularRestriction_zero_range i)).symm n))) = commonUnit_zero * n := by
  delta commonUnit_zero
  with_reducible exact Classical.choose_spec commonUnit_exists_zero

/-- The three lower differentials `d₂ : E₂^{0,b+1} → E₂^{2,b}` are bijective at framing zero. -/
theorem lowerDifferentials_zero_bijective (i : Fin 3) :
    Function.Bijective (toricCuspCap.lowerD₂ 0 i) := by
  obtain ⟨-, -, -, -, -, hb, -⟩ := threeColumn_zero
  exact hb i

/-- `H²(X₀; ℤ) = H³(X₀; ℤ) = 0` for the constant integral sheaf. -/
theorem lowSheafCohomology_zero :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) 2) ∧
    Subsingleton (CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) 3) := by
  obtain ⟨-, -, -, -, -, -, hA₂, hA₃⟩ := threeColumn_zero
  exact ⟨(totalCohomologyAddEquiv_zero 2).symm.injective.subsingleton,
    (totalCohomologyAddEquiv_zero 3).symm.injective.subsingleton⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The low singular cohomology of the zero member (textbook P007, P030, P032) -/

/-- `H¹(X₀; ℤ) = H²(X₀; ℤ) = H³(X₀; ℤ) = 0` in singular cohomology with integer coefficients:
`H¹` from simple connectivity, `H²` and `H³` from the constant-sheaf vanishing through the
comparison of sheaf and singular cohomology of the locally contractible metrizable space `X₀`. -/
theorem singularLowCohomology_zero :
    Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 1) ∧
    Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 2) ∧
    Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 3) := by
  let Y := closedCenter.Space 0
  letI : SimplyConnectedSpace Y := nativeTopology_zero.2.2.2.1
  letI : MetrizableSpace Y := nativeTopology_zero.2.2.2.2.2
  have hLC : LocallyContractibleSpace Y := nativeTopology_zero.2.2.2.2.1
  have h1 := (PoincareDuality.simplyConnected_lowCohomology Y).1
  have transport (n : ℕ)
      (h : Subsingleton (CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) (n+1))) :
      Subsingleton (RelativeSingularCohomology.SingularCohomology Y (n+1)) := by
    letI : Subsingleton (CategoryTheory.Sheaf.H.{0}
        (TopCat.ConstantSheaf.sheaf (TopCat.of Y) (AddCommGrpCat.of (ULift.{0} ℤ))) (n+1)) := h
    let E := _root_.TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
      (TopCat.of Y) (AddCommGrpCat.of (ULift.{0} ℤ)) hLC n
    have hinj : Function.Injective E.inv :=
      ((ConcreteCategory.isIso_iff_bijective E.inv).mp (by infer_instance)).1
    letI : Subsingleton (SingularIntegralCohomology.LiftedCoh (TopCat.of Y) (n+1)) :=
      hinj.subsingleton
    exact (SingularIntegralCohomology.coefficientNormalization (TopCat.of Y) (n+1)).symm.injective.subsingleton
  exact ⟨h1, transport 1 lowSheafCohomology_zero.1, transport 2 lowSheafCohomology_zero.2⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-! ### The vanishing homology of the zero member (textbook P032–P034) -/

/-- **Theorem G.** `H_k(X₀; ℤ) = 0` for `2 ≤ k ≤ 5`: Theorem C applied to the four surjective cap
maps of the oriented closed six-manifold `X₀` and to `H¹ = H² = H³ = 0`. -/
theorem homologyTwoToFive_zero (k : ℕ) (hk1 : 1 < k) (hk6 : k < 6) :
    Subsingleton (SingularMayerVietoris.SingularHomology (closedCenter.Space 0) k) := by
  let _ := nativeEuclideanChart
  obtain ⟨h1, h2, h3⟩ := singularLowCohomology_zero
  obtain ⟨c15, c24, c33, c42⟩ := nativeFourCapSurjections
  exact PoincareDuality.homology_two_to_five_of_cap_surjective nativeOrientation_zero c15 c24 c33 c42
    h1 h2 h3 k hk1 hk6

end Center.Native.Homology

namespace Center.Native

/-! ### The homology receipts of the native closed center (textbook P034) -/

/-- The native closed center has the homology receipts: `H_k(X₀; ℤ) = 0` for `2 ≤ k ≤ 5`. -/
theorem closedCenter_homologyReceipts : closedCenter.HomologyReceipts :=
  ⟨Homology.homologyTwoToFive_zero⟩

end Center.Native
