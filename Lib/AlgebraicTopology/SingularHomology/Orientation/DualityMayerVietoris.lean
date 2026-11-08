/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris
public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityRepresentatives
public import Lib.AlgebraicTopology.SingularHomology.CirclePaths
public import Lib.AlgebraicTopology.SingularSmallChains.Barycentric

/-!
# The duality maps and the compact-support Mayer–Vietoris sequence

The limit duality maps `D_M : H^k_c(M) → H_{n-k}(M)` of oriented manifolds are natural for open
embeddings `f : X → Y` along which the orientations correspond: `D_Y ∘ f_! = f_* ∘ D_X`
(`limitDualityMap_compactSupportMap`; the accepted textbook P29, Hatcher, the commutativity of the
first two squares in the proof of Lemma 3.36).  The ingredients are the naturality of the
relative cap product (`relativeCap_relativeCohomologyMap`) and of the relative fundamental
classes (`relativeHomologyMap_compactClass`).  For an open subset `U ⊆ M` with the restricted
orientation this is `limitDualityMap_extend`.

## Main results

* `PoincareDuality.relativeCap_relativeCohomologyMap`, `relativeHomologyMap_compactClass`.
* `PoincareDuality.limitDualityMap_compactSupportMap`, `PoincareDuality.limitDualityMap_extend`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3, Lemma 3.36

## Tags

Poincaré duality, cap product, compact support, naturality
-/

open Set Function CategoryTheory Topology

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-! ### Naturality of the relative cap product -/

section Cap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem liftedCochain_relativeCochainMap (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (k : ℕ) (ψ : (relativeCochains Y B).X k) :
    liftedCochain A k ((relativeCochainMap f hf).f k ψ) = pullback f k (liftedCochain B k ψ) := rfl

/-- **Naturality of the relative cap product**: for a map of pairs `f : (X, A) → (Y, B)`,
`f_*(f^* ψ ⌢ α) = ψ ⌢ f_* α`. -/
theorem relativeCap_relativeCohomologyMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (k l m : ℕ) (h : k + l = m) (ψ : RelativeCohomology Y B k)
    (α : RelativeHomology X A m) :
    singularHomologyMap f l (relativeCap A k l m h (relativeCohomologyMap f hf k ψ) α) =
      relativeCap B k l m h ψ (relativeHomologyMap f hf m α) := by
  obtain ⟨z, rfl⟩ := cocycleClass_surjective _ k ψ
  obtain ⟨c, hc, rfl⟩ := relativeHomologyClass_surjective A m α
  rw [relativeHomologyMap_relativeHomologyClass, cohomologyHom_cocycleClass, relativeCap_apply,
    relativeCap_apply]
  change (HomologicalComplex.homologyMap (singularChainMap f) l).hom
    (ModuleHomology.cycleClass _ l _) = _
  rw [ModuleHomology.homologyMap_cycleClass]
  apply congrArg
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  exact inducedChain_capChain f k l m h (liftedCochain B k z.1) c

end Cap

/-! ### Naturality of the relative fundamental classes -/

section Classes

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]

/-- Along an open embedding with corresponding orientations, the relative fundamental class of a
compact `J` maps to that of `f(J)`. -/
theorem relativeHomologyMap_compactClass (hn : 2 ≤ n) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (μX : Orientation X n) (μY : Orientation Y n)
    (hμ : ∀ x, localPull f hf x n (μX.cls x) = μY.cls (f x)) {J : Set X} {K : Set Y}
    (hJ : IsCompact J) (hK : IsCompact K) (hJK : f '' J = K) (hmap : MapsTo f Jᶜ Kᶜ) :
    relativeHomologyMap f hmap n (compactClass hn μX hJ) = compactClass hn μY hK := by
  apply compactClass_unique
  intro y hy
  have hyK : y ∈ K := not_not.mp hy
  rw [← hJK] at hyK
  obtain ⟨x, hx, rfl⟩ := hyK
  have hnat := LinearMap.congr_fun (restriction_comp_relativeHomologyMap f
    (subset_compl_singleton_of_notMem (show x ∉ Jᶜ from not_not.mpr hx))
    (subset_compl_singleton_of_notMem hy) hmap
    (mapsTo_compl_singleton_of_injective hf.injective x) n) (compactClass hn μX hJ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnat
  change pointRestriction hy n _ = _
  rw [pointRestriction, hnat, ← pointRestriction, pointRestriction_compactClass, ← hμ x]
  · rfl
  · exact not_not.mpr hx

/-- Along an open embedding with corresponding orientations, the duality maps are natural:
`D_{f(J)} φ = f_* D_J (f^* φ)`. -/
theorem dualityMap_relativeCohomologyMap (hn : 2 ≤ n) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (μX : Orientation X n) (μY : Orientation Y n)
    (hμ : ∀ x, localPull f hf x n (μX.cls x) = μY.cls (f x)) {J : Set X} {K : Set Y}
    (hJ : IsCompact J) (hK : IsCompact K) (hJK : f '' J = K) (hmap : MapsTo f Jᶜ Kᶜ)
    (k l : ℕ) (h : k + l = n) (φ : RelativeCohomology Y Kᶜ k) :
    dualityMap hn μY hK k l h φ =
      singularHomologyMap f l (dualityMap hn μX hJ k l h (relativeCohomologyMap f hmap k φ)) := by
  rw [dualityMap_apply, dualityMap_apply, relativeCap_relativeCohomologyMap,
    relativeHomologyMap_compactClass hn f hf μX μY hμ hJ hK hJK]

/-- **Naturality of the limit duality map** for an open embedding with corresponding
orientations: `D_Y ∘ f_! = f_* ∘ D_X`. -/
theorem limitDualityMap_compactSupportMap (hn : 2 ≤ n) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (μX : Orientation X n) (μY : Orientation Y n)
    (hμ : ∀ x, localPull f hf x n (μX.cls x) = μY.cls (f x)) (k l : ℕ) (h : k + l = n)
    (α : CompactlySupportedCohomology X k) :
    limitDualityMap hn μY k l h (compactSupportMap f hf k α) =
      singularHomologyMap f l (limitDualityMap hn μX k l h α) := by
  obtain ⟨J, ψ, rfl⟩ := exists_ofCompact_eq X k α
  have hmap : MapsTo f (J : Set X)ᶜ ((J.map f f.continuous : Compacts Y) : Set Y)ᶜ :=
    mapsTo_compl_image hf.injective _
  obtain ⟨φ, rfl⟩ := (relCohomologyMap_bijective_of_isOpenEmbedding
    (L := ((J.map f f.continuous : Compacts Y) : Set Y)) f hf rfl
    (J.map f f.continuous).isCompact.isClosed hmap k).surjective ψ
  rw [compactSupportMap_ofCompact f hf J (J.map f f.continuous) rfl hmap, limitDualityMap_ofCompact,
    limitDualityMap_ofCompact]
  exact dualityMap_relativeCohomologyMap hn f hf μX μY hμ J.isCompact _ rfl hmap k l h φ

end Classes

/-- The restricted orientation corresponds to the given one along the inclusion. -/
theorem localPull_restrictOrientation {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (μ : Orientation M n)
    (U : TopologicalSpace.Opens M) (x : U) :
    localPull (subtypeInclusion (U : Set M)) U.isOpen.isOpenEmbedding_subtypeVal x n
      ((restrictOrientation μ U).cls x) = μ.cls x.val :=
  (localPull _ U.isOpen.isOpenEmbedding_subtypeVal x n).apply_symm_apply _

/-- **The duality maps commute with extension from an open subset**:
`D_M (j_! α) = j_* D_U α` for the restricted orientation. -/
theorem limitDualityMap_extend {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (hn : 2 ≤ n) (μ : Orientation M n)
    (U : TopologicalSpace.Opens M) (k l : ℕ) (h : k + l = n) (α : CompactlySupportedCohomology U k) :
    limitDualityMap hn μ k l h (extendCompactSupport U k α) =
      singularHomologyMap (subtypeInclusion (U : Set M)) l
        (limitDualityMap hn (restrictOrientation μ U) k l h α) :=
  limitDualityMap_compactSupportMap hn _ U.isOpen.isOpenEmbedding_subtypeVal _ μ
    (localPull_restrictOrientation μ U) k l h α

/-! ### The cohomological connecting map on representatives -/

section ConnectingRepresentative

/-- The identity functor as the forgetful functor of abelian groups to abelian groups (used only
to read connecting homomorphisms on elements). -/
@[reducible] def abSelfForget : HasForget₂ AddCommGrpCat.{0} AddCommGrpCat.{0} where
  forget₂ := 𝟭 _
  forget_comp := rfl

attribute [local instance] abSelfForget

theorem abSelfForget_additive : (forget₂ AddCommGrpCat.{0} AddCommGrpCat.{0}).Additive :=
  inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive

attribute [local instance] abSelfForget_additive

theorem abSelfForget_preservesHomology :
    (forget₂ AddCommGrpCat.{0} AddCommGrpCat.{0}).PreservesHomology :=
  inferInstanceAs (𝟭 AddCommGrpCat.{0}).PreservesHomology

attribute [local instance] abSelfForget_preservesHomology

theorem cocycleClass_eq_homologyπ' (L : CochainComplex AddCommGrpCat.{0} ℕ) (q : ℕ)
    (z : Cocycle L q) :
    cocycleClass L q z =
      (L.homologyπ q) (L.cyclesMk (C := AddCommGrpCat.{0}) z.1 (q + 1) (by simp) z.2) := by
  rw [cocycleClass_apply]
  unfold ShortComplex.shortCycleClass
  congr 1
  apply (AddCommGrpCat.mono_iff_injective (L.sc q).iCycles).mp inferInstance
  rw [(L.sc q).abCyclesIso_inv_apply_iCycles]
  exact (HomologicalComplex.i_cyclesMk L (C := AddCommGrpCat.{0}) z.1 (q + 1) (by simp) z.2).symm

/-- The connecting homomorphism of a short exact sequence of cochain complexes on
representatives: lift, differentiate, and pull back. -/
theorem connectingHom_cocycleClass' {S : ShortComplex (CochainComplex AddCommGrpCat.{0} ℕ)}
    (hS : S.ShortExact) (n : ℕ) (z₃ : Cocycle S.X₃ n) (x₂ : S.X₂.X n) (hx₂ : S.g.f n x₂ = z₃.1)
    (z₁ : Cocycle S.X₁ (n + 1)) (hx₁ : S.f.f (n + 1) z₁.1 = S.X₂.d n (n + 1) x₂) :
    CohomologyLongExact.connectingHom hS n (cocycleClass _ n z₃) = cocycleClass _ (n + 1) z₁ := by
  rw [cocycleClass_eq_homologyπ', cocycleClass_eq_homologyπ']
  exact hS.δ_apply n (n + 1) (by simp) z₃.1 z₃.2 x₂ hx₂ z₁.1 hx₁ (n + 1 + 1) (by simp)

/-- **The relative Mayer–Vietoris connecting map on representatives** (the accepted textbook
P30a): a cocycle `φ` of `(X, A ∩ B)` is the difference `φ_A - φ_B` of cochains vanishing on
`C(A)` and on `C(B)`, `δφ_A` vanishes on `C(A) + C(B)`, and it represents the image of `[φ]` in
the cohomology of `(C(X)/(C(A) + C(B)))^∨`. -/
theorem exists_connecting_representative {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (q : ℕ) (φ' : Cocycle (relativeCochains X (A ∩ B)) q) :
    ∃ (φA : (relativeCochains X A).X q) (φB : (relativeCochains X B).X q)
      (χ : Cocycle (dualComplex intCoeff
        (supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex) (q + 1)),
      liftedCochain (A ∩ B) q φ'.1 = liftedCochain A q φA - liftedCochain B q φB ∧
      quotientLiftedCochain (supportedSubmodule A ⊔ supportedSubmodule B) (q + 1) χ.1 =
        coboundary q (liftedCochain A q φA) ∧
      unionComparisonCohomologyEquiv A B hA hB (q + 1)
        (cohomologyMVConnecting A B hA hB q (cocycleClass _ q φ')) = cocycleClass _ (q + 1) χ := by
  set S := dualShortComplex intCoeff (relativeChainSequence A B) with hSdef
  have hS : S.ShortExact := dualRelativeChainSequence_shortExact A B
  have hdeg := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hS
  have hsurj : Function.Surjective (S.g.f q) := by
    have := (hdeg q).epi_g
    exact (AddCommGrpCat.epi_iff_surjective _).mp this
  obtain ⟨x₂, hx₂⟩ := hsurj φ'.1
  have hd : S.g.f (q + 1) (S.X₂.d q (q + 1) x₂) = 0 := by
    have hcomm := S.g.comm q (q + 1)
    have h1 : S.g.f (q + 1) (S.X₂.d q (q + 1) x₂) = S.X₃.d q (q + 1) (S.g.f q x₂) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hcomm]
    rw [h1, hx₂]
    exact φ'.2
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : S.X₁.X (q + 1), S.f.f (q + 1) x₁ = S.X₂.d q (q + 1) x₂ :=
    (ShortComplex.ab_exact_iff _).mp (hdeg (q + 1)).exact _ hd
  have hx₁cyc : S.X₁.d (q + 1) (q + 1 + 1) x₁ = 0 := by
    have hinj : Function.Injective (S.f.f (q + 1 + 1)) := by
      have := (hdeg (q + 1 + 1)).mono_f
      exact (AddCommGrpCat.mono_iff_injective _).mp this
    apply hinj
    have h1 : S.f.f (q + 1 + 1) (S.X₁.d (q + 1) (q + 1 + 1) x₁) =
        S.X₂.d (q + 1) (q + 1 + 1) (S.f.f (q + 1) x₁) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, S.f.comm]
    rw [h1, hx₁, map_zero]
    exact congrArg (fun F => F x₂) (congrArg ConcreteCategory.hom (S.X₂.d_comp_d q (q + 1) (q + 1 + 1)))
  set χ : Cocycle (dualComplex intCoeff
    (supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex) (q + 1) := mkCocycle _ (q + 1) x₁ hx₁cyc
  refine ⟨(dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
      relativeComplex X A ⊞ relativeComplex X B)).f q x₂,
    (dualMap intCoeff (Limits.biprod.inr : relativeComplex X B ⟶
      relativeComplex X A ⊞ relativeComplex X B)).f q x₂, χ, ?_, ?_, ?_⟩
  · have hmor : S.g = dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
          relativeComplex X A ⊞ relativeComplex X B) ≫ dualMap intCoeff (interToLeft A B) -
        dualMap intCoeff (Limits.biprod.inr : relativeComplex X B ⟶
          relativeComplex X A ⊞ relativeComplex X B) ≫ dualMap intCoeff (interToRight A B) := by
      change dualMap intCoeff (Limits.biprod.lift (interToLeft A B) (-interToRight A B)) = _
      rw [Limits.biprod.lift_eq, dualMap_add, dualMap_comp, dualMap_comp, dualMap_neg,
        Preadditive.comp_neg, sub_eq_add_neg]
    have hg : φ'.1 = (dualMap intCoeff (interToLeft A B)).f q
          ((dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
            relativeComplex X A ⊞ relativeComplex X B)).f q x₂) -
        (dualMap intCoeff (interToRight A B)).f q
          ((dualMap intCoeff (Limits.biprod.inr : relativeComplex X B ⟶
            relativeComplex X A ⊞ relativeComplex X B)).f q x₂) := by
      rw [← hx₂, hmor]
      rfl
    apply LinearMap.ext
    intro c
    rw [liftedCochain_apply, hg]
    rfl
  · have hf1 : (dualMap intCoeff (leftToSup A B)).f (q + 1) x₁ = (relativeCochains X A).d q (q + 1)
        ((dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
          relativeComplex X A ⊞ relativeComplex X B)).f q x₂) := by
      have e1 := congrArg ((dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
          relativeComplex X A ⊞ relativeComplex X B)).f (q + 1)) hx₁
      have hm : S.f ≫ dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
          relativeComplex X A ⊞ relativeComplex X B) = dualMap intCoeff (leftToSup A B) := by
        change dualMap intCoeff (Limits.biprod.desc (leftToSup A B) (rightToSup A B)) ≫
          dualMap intCoeff Limits.biprod.inl = _
        rw [← dualMap_comp, Limits.biprod.inl_desc]
      have e2 : (dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
          relativeComplex X A ⊞ relativeComplex X B)).f (q + 1) (S.f.f (q + 1) x₁) =
          (dualMap intCoeff (leftToSup A B)).f (q + 1) x₁ :=
        congrArg (fun F : S.X₁ ⟶ relativeCochains X A => F.f (q + 1) x₁) hm
      have e3 : (dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
          relativeComplex X A ⊞ relativeComplex X B)).f (q + 1) (S.X₂.d q (q + 1) x₂) =
          (relativeCochains X A).d q (q + 1) ((dualMap intCoeff (Limits.biprod.inl :
            relativeComplex X A ⟶ relativeComplex X A ⊞ relativeComplex X B)).f q x₂) :=
        (congrArg (fun F : S.X₂.X q ⟶ (relativeCochains X A).X (q + 1) => F x₂)
          ((dualMap intCoeff (Limits.biprod.inl :
          relativeComplex X A ⟶ relativeComplex X A ⊞ relativeComplex X B)).comm q (q + 1))).symm
      rw [← e2, e1, e3]
    apply LinearMap.ext
    intro c
    rw [← liftedCochain_d, ← hf1]
    rfl
  · change unionComparisonCohomologyEquiv A B hA hB (q + 1)
      ((unionComparisonCohomologyEquiv A B hA hB (q + 1)).symm
        (CohomologyLongExact.connectingHom hS q (cocycleClass _ q φ'))) = _
    rw [AddEquiv.apply_symm_apply]
    exact connectingHom_cocycleClass' hS q φ' x₂ hx₂ χ hx₁

/-- The chain map `C(Y)/(C(A') + C(B')) → C(X)/(C(A) + C(B))` of a map `f` with `f(A') ⊆ A`,
`f(B') ⊆ B`. -/
def supQuotientMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, X))
    {A' B' : Set Y} {A B : Set X} (hfA : MapsTo f A' A) (hfB : MapsTo f B' B) :
    (supportedSubmodule A' ⊔ supportedSubmodule B').quotientComplex ⟶
      (supportedSubmodule A ⊔ supportedSubmodule B).quotientComplex :=
  ChainSubmodule.quotientMapOfChainMap (singularChainMap f) (fun n c hc => by
    rcases Submodule.mem_sup.mp hc with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (inducedChain_mem_supported_of_mapsTo f hfA n a ha)
      (inducedChain_mem_supported_of_mapsTo f hfB n b hb))

/-- The comparison `H^*(X, A ∪ B) ≅ H^*((C(X)/(C(A) + C(B)))^∨)` is natural in the map. -/
theorem unionComparisonCohomologyEquiv_relCohomologyMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(Y, X)) {A' B' : Set Y} {A B : Set X} (hA'o : IsOpen A')
    (hB'o : IsOpen B') (hAo : IsOpen A) (hBo : IsOpen B) (hfA : MapsTo f A' A)
    (hfB : MapsTo f B' B) (hfAB : MapsTo f (A' ∪ B') (A ∪ B)) (q : ℕ)
    (x : RelativeCohomology X (A ∪ B) q) :
    unionComparisonCohomologyEquiv A' B' hA'o hB'o q (relativeCohomologyMap f hfAB q x) =
      CohomologyLongExact.cohomologyHom (dualMap intCoeff (supQuotientMap f hfA hfB)) q
        (unionComparisonCohomologyEquiv A B hAo hBo q x) := by
  have hmor : unionComparison A' B' ≫ relativeChainMap f hfAB =
      supQuotientMap f hfA hfB ≫ unionComparison A B :=
    ChainSubmodule.quotientComplex_hom_ext fun _ _ => rfl
  rw [unionComparisonCohomologyEquiv_apply, unionComparisonCohomologyEquiv_apply]
  exact (cohomologyHom_comp_apply _ _ q x).symm.trans
    ((congrArg (fun F => CohomologyLongExact.cohomologyHom F q x)
      (by rw [← dualMap_comp, ← dualMap_comp, hmor])).trans (cohomologyHom_comp_apply _ _ q x))

end ConnectingRepresentative

/-! ### Small representatives by barycentric subdivision -/

section Subdivision

variable {X : Type} [TopologicalSpace X]

/-- Chains small for the one-set cover `{A}` are the chains supported in `A`. -/
theorem mem_submodule_const_iff (A : Set X) (n : ℕ) (c : Chains X n) :
    c ∈ TopCat.SingularSmallChains.submodule (fun _ : Unit => A) n ↔
      c ∈ supportedChainSubmodule A n := by
  have hset : {σ : SingularSimplex X n | ∃ _ : Unit, Set.range σ ⊆ A} =
      {σ : SingularSimplex X n | Set.range σ ⊆ A} :=
    Set.ext fun σ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  change c ∈ Submodule.span ℤ (simplexChain X n '' {σ | ∃ _ : Unit, Set.range σ ⊆ A}) ↔
    c ∈ Submodule.span ℤ (simplexChain X n '' {σ | Set.range σ ⊆ A})
  rw [hset]

/-- A chain small for a cover by three sets is a sum of chains supported in the three sets. -/
theorem exists_decomposition_of_mem_small (W : Fin 3 → Set X) (n : ℕ) (c : Chains X n)
    (hc : c ∈ TopCat.SingularSmallChains.submodule W n) :
    ∃ a b d : Chains X n, c = a + b + d ∧ a ∈ supportedChainSubmodule (W 0) n ∧
      b ∈ supportedChainSubmodule (W 1) n ∧ d ∈ supportedChainSubmodule (W 2) n := by
  have hc' : c ∈ Submodule.span ℤ (simplexChain X n '' {σ | ∃ i, Set.range σ ⊆ W i}) := hc
  have hle : Submodule.span ℤ (simplexChain X n '' {σ | ∃ i, Set.range σ ⊆ W i}) ≤
      supportedChainSubmodule (W 0) n ⊔ supportedChainSubmodule (W 1) n ⊔
        supportedChainSubmodule (W 2) n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨i, hi⟩, rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (simplexChain_mem_supported _ n σ hi))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (simplexChain_mem_supported _ n σ hi))
    · exact Submodule.mem_sup_right (simplexChain_mem_supported _ n σ hi)
  obtain ⟨ab, hab, d, hd, rfl⟩ := Submodule.mem_sup.mp (hle hc')
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hab
  exact ⟨a, b, d, rfl, ha, hb, hd⟩

/-- **Small representatives of relative classes**: for an open cover `W` of `X`, every relative
class of `(X, A)` is represented by a `W`-small chain (iterated barycentric subdivision, which
preserves supports, and its carrier-preserving homotopy). -/
theorem exists_small_relative_representative {I : Type} (W : I → Set X) (hW : ∀ i, IsOpen (W i))
    (hcover : (⋃ i, W i) = univ) (A : Set X) (n : ℕ) (c₀ : Chains X (n + 1))
    (hc₀ : ((singularComplex X).d (n + 1) (n + 1 - 1)).hom c₀ ∈ supportedChainSubmodule A (n + 1 - 1)) :
    ∃ (c : Chains X (n + 1)) (hc : ((singularComplex X).d (n + 1) (n + 1 - 1)).hom c ∈
        supportedChainSubmodule A (n + 1 - 1)),
      c ∈ TopCat.SingularSmallChains.submodule W (n + 1) ∧
        relativeHomologyClass A (n + 1) c₀ hc₀ = relativeHomologyClass A (n + 1) c hc := by
  obtain ⟨N, hN⟩ := TopCat.SingularSmallChains.Barycentric.eventually_subdivision_mem_small W hW
    hcover (n + 1) c₀
  set Sc : Chains X (n + 1) := TopCat.SingularSmallChains.Barycentric.subdivision X N (n + 1) c₀
  have hbd : ((singularComplex X).d (n + 1) n).hom Sc =
      TopCat.SingularSmallChains.Barycentric.subdivision X N n
        (((singularComplex X).d (n + 1) n).hom c₀) :=
    TopCat.SingularSmallChains.Barycentric.subdivision_boundary N n c₀
  have hc₀' : ((singularComplex X).d (n + 1) n).hom c₀ ∈
      TopCat.SingularSmallChains.submodule (fun _ : Unit => A) n :=
    (mem_submodule_const_iff A n _).mpr hc₀
  have hS : ((singularComplex X).d (n + 1) n).hom Sc ∈ supportedChainSubmodule A n := by
    rw [hbd]
    exact (mem_submodule_const_iff A n _).mp
      (TopCat.SingularSmallChains.Barycentric.subdivision_mem_small _ N n _ hc₀')
  refine ⟨Sc, hS, hN N le_rfl, ?_⟩
  set T₀ : Chains X (n + 1) := TopCat.SingularSmallChains.Barycentric.subdivisionHomotopy X N n
    (((singularComplex X).d (n + 1) n).hom c₀)
  set T₁ : Chains X (n + 1 + 1) :=
    TopCat.SingularSmallChains.Barycentric.subdivisionHomotopy X N (n + 1) c₀
  have hT : T₀ ∈ supportedChainSubmodule A (n + 1) :=
    (mem_submodule_const_iff A (n + 1) _).mp
      (TopCat.SingularSmallChains.Barycentric.subdivisionHomotopy_mem_small _ N n _ hc₀')
  have hb : ((singularComplex X).d (n + 1 + 1) (n + 1)).hom T₁ + T₀ = c₀ - Sc :=
    TopCat.SingularSmallChains.Barycentric.subdivisionHomotopy_boundary N n c₀
  unfold relativeHomologyClass
  rw [ModuleHomology.cycleClass_eq_iff]
  refine ⟨relativeClass A (n + 1 + 1) T₁, ?_⟩
  rw [relativeComplex_d_relativeClass, relativeCycle_val, relativeCycle_val]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk c₀ - Submodule.Quotient.mk Sc
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  have : ((singularComplex X).d (n + 1 + 1) (n + 1)).hom T₁ - (c₀ - Sc) = -T₀ := by
    rw [← hb]
    abel
  rw [this]
  exact Submodule.neg_mem _ hT

end Subdivision

/-! ### Chain-level identities for the connecting square -/

section ChainIdentities

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem boundary_inducedChain (f : C(X, Y)) (n : ℕ) (c : Chains X (n + 1)) :
    ((singularComplex Y).d (n + 1) n).hom (inducedChain f (n + 1) c) =
      inducedChain f n (((singularComplex X).d (n + 1) n).hom c) :=
  congrArg (fun g : Chains X (n + 1) ⟶ Chains Y n => g.hom c) ((singularChainMap f).comm (n + 1) n)

theorem pullback_coboundary (f : C(X, Y)) (k : ℕ) (ψ : Cochain Y k) :
    pullback f (k + 1) (coboundary k ψ) = coboundary k (pullback f k ψ) := by
  apply LinearMap.ext
  intro c
  rw [pullback_apply, coboundary_apply, coboundary_apply, pullback_apply, boundary_inducedChain]

theorem coboundary_coboundary (k : ℕ) (φ : Cochain X k) :
    coboundary (k + 1) (coboundary k φ) = 0 := by
  apply LinearMap.ext
  intro c
  rw [coboundary_apply, coboundary_apply, LinearMap.zero_apply]
  have hdd := congrArg (fun g => g.hom c) ((singularComplex X).d_comp_d (k + 1 + 1) (k + 1) k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hdd
  rw [hdd, map_zero]

/-- The cap product preserves supports. -/
theorem capChain_mem_supported (W : Set X) (k l m : ℕ) (h : k + l = m) (φ : Cochain X k)
    (c : Chains X m) (hc : c ∈ supportedChainSubmodule W m) :
    capChain k l m h φ c ∈ supportedChainSubmodule W l := by
  have hle : supportedChainSubmodule W m ≤ (supportedChainSubmodule W l).comap (capChain k l m h φ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change capChain k l m h φ (simplexChain X m σ) ∈ supportedChainSubmodule W l
    rw [capChain_simplexChain, capSimplex]
    apply (supportedChainSubmodule W l).toAddSubgroup.zsmul_mem
    apply simplexChain_mem_supported
    rw [ContinuousMap.coe_comp]
    exact (Set.range_comp_subset_range _ _).trans hσ
  exact hle hc

theorem capChain_sub (k l m : ℕ) (h : k + l = m) (φ φ' : Cochain X k) :
    capChain k l m h (φ - φ') = capChain k l m h φ - capChain k l m h φ' := by
  have h1 := capChain_add k l m h (φ - φ') φ'
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

/-- **The boundary of the first piece** (the accepted textbook P30b): for `φ = φ_A - φ_B` closed,
`φ_A`, `φ_B` vanishing on `C(A)`, `C(B)`, a chain `a` with `∂a ∈ C(B)` and a chain `e` with
`∂a + ∂e ∈ C(A)`: `∂(a ⌢ φ) = (-1)^{q+1} (∂e ⌢ φ_A)`. -/
theorem boundary_capChain_piece (A B : Set X) (q l : ℕ) (φA φB : Cochain X q)
    (hφA : ∀ x ∈ supportedChainSubmodule A q, φA x = 0)
    (hφB : ∀ x ∈ supportedChainSubmodule B q, φB x = 0) (hδ : coboundary q (φA - φB) = 0)
    (a e : Chains X (q + l + 1))
    (ha : ((singularComplex X).d (q + l + 1) (q + l)).hom a ∈ supportedChainSubmodule B (q + l))
    (hae : ((singularComplex X).d (q + l + 1) (q + l)).hom a +
      ((singularComplex X).d (q + l + 1) (q + l)).hom e ∈ supportedChainSubmodule A (q + l)) :
    ((singularComplex X).d (l + 1) l).hom (capChain q (l + 1) (q + l + 1) rfl (φA - φB) a) =
      (-1 : ℤ) ^ (q + 1) • capChain q l (q + l) rfl φA
        (((singularComplex X).d (q + l + 1) (q + l)).hom e) := by
  rw [boundary_capChain, hδ, capChain_zero, LinearMap.zero_apply, sub_zero, capChain_sub,
    LinearMap.sub_apply, capChain_eq_zero_of_mem B q l (q + l) rfl φB hφB _ ha, sub_zero]
  have hzero := capChain_eq_zero_of_mem A q l (q + l) rfl φA hφA _ hae
  rw [map_add] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero, zsmul_neg, pow_succ, mul_neg_one, neg_zsmul]

/-- **Leibniz in homology**: `[b ⌢ δψ] = [∂b ⌢ ψ]` when both caps are cycles. -/
theorem cycleClass_capChain_coboundary (q l : ℕ) (ψ : Cochain X q) (b : Chains X (q + l + 1))
    (h₁ : ((singularComplex X).d l (l - 1)).hom
      (capChain (q + 1) l (q + l + 1) (by omega) (coboundary q ψ) b) = 0)
    (h₂ : ((singularComplex X).d l (l - 1)).hom
      (capChain q l (q + l) rfl ψ (((singularComplex X).d (q + l + 1) (q + l)).hom b)) = 0) :
    ModuleHomology.cycleClass (singularComplex X) l (ModuleHomology.mkCycle _ l
      (capChain (q + 1) l (q + l + 1) (by omega) (coboundary q ψ) b) h₁) =
      ModuleHomology.cycleClass (singularComplex X) l (ModuleHomology.mkCycle _ l
        (capChain q l (q + l) rfl ψ (((singularComplex X).d (q + l + 1) (q + l)).hom b)) h₂) := by
  rw [ModuleHomology.cycleClass_eq_iff]
  refine ⟨-((-1 : ℤ) ^ q • capChain q (l + 1) (q + l + 1) rfl ψ b), ?_⟩
  rw [map_neg, map_zsmul, boundary_capChain, ModuleHomology.mkCycle, ModuleHomology.mkCycle]
  simp only
  rw [← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul, neg_sub]

end ChainIdentities

/-! ### The sign of the connecting square -/

/-- **The connecting square of the duality ladder commutes up to `(-1)^{q+1}`** (Hatcher, Lemma
3.36; the accepted textbook (6), P30–P30b): `∂_{MV} ∘ D_M = (-1)^{q+1} D_{U ∩ V} ∘ δ` on
`H^q_c(M)`. -/
theorem duality_connecting {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (q l : ℕ)
    (h : q + (l + 1) = n) (hnext : (q + 1) + l = n) (α : CompactlySupportedCohomology M q) :
    connectingHomomorphism (U : Set M) (V : Set M) U.isOpen V.isOpen hcover l
        (limitDualityMap hn μ q (l + 1) h α) =
      (-1 : ℤ) ^ (q + 1) • limitDualityMap hn (restrictOrientation μ (U ⊓ V)) (q + 1) l hnext
        (compactSupportConnecting U V hcover q α) := by
  obtain ⟨C, ψ₀, rfl⟩ := exists_ofCompact_eq M q α
  obtain ⟨K, L, hKU, hLV, hKL⟩ := exists_compacts_decomposition U V hcover C
  subst hKL
  have hAo : IsOpen (K : Set M)ᶜ := K.isCompact.isClosed.isOpen_compl
  have hBo : IsOpen (L : Set M)ᶜ := L.isCompact.isClosed.isOpen_compl
  obtain ⟨φ', hφ'⟩ := cocycleClass_surjective _ q
    (cohomologyRestriction (compl_inter_subset_of_sup_eq (rfl : K ⊔ L = K ⊔ L)) q ψ₀)
  have hψ₀ : ψ₀ = cohomologyRestriction (Set.compl_union (K : Set M) (L : Set M)).subset q
      (cocycleClass _ q φ') := by
    rw [hφ', cohomologyRestriction_trans, cohomologyRestriction_refl]
    rfl
  have hJ := image_compactsIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV)
  have hmap : MapsTo (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
      ((compactsIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV) : Compacts ↥(U ⊓ V)) :
        Set ↥(U ⊓ V))ᶜ ((K : Set M)ᶜ ∪ (L : Set M)ᶜ) := fun x hx =>
    (compl_inter (K : Set M) L).subset (mapsTo_compactsIn _ _ _ hx)
  rw [hψ₀, compactSupportConnecting_ofCompact U V hcover K L hKU hLV _ hJ hmap q,
    limitDualityMap_ofCompact, limitDualityMap_ofCompact]
  subst h
  obtain ⟨φA, φB, χ, hsplit, hχ, he⟩ := exists_connecting_representative _ _ hAo hBo q φ'
  -- a small representative of the relative fundamental class of `K ∪ L`
  set W : Fin 3 → Set M := ![(U : Set M) \ (L : Set M), (U : Set M) ∩ (V : Set M),
    (V : Set M) \ (K : Set M)] with hWdef
  have hW : ∀ i, IsOpen (W i) := by
    intro i
    fin_cases i
    · exact U.isOpen.sdiff L.isCompact.isClosed
    · exact U.isOpen.inter V.isOpen
    · exact V.isOpen.sdiff K.isCompact.isClosed
  have hWcover : (⋃ i, W i) = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_iUnion]
    by_cases hxU : x ∈ (U : Set M)
    · by_cases hxV : x ∈ (V : Set M)
      · exact ⟨1, hxU, hxV⟩
      · exact ⟨0, hxU, fun hxL => hxV (hLV hxL)⟩
    · have hxV : x ∈ (V : Set M) := by
        have : x ∈ (U : Set M) ∪ (V : Set M) := by rw [hcover]; trivial
        exact this.resolve_left hxU
      exact ⟨2, hxV, fun hxK => hxU (hKU hxK)⟩
  obtain ⟨c₀, hc₀, hc₀class⟩ := relativeHomologyClass_surjective (↑(K ⊔ L) : Set M)ᶜ (q + (l + 1))
    (compactClass hn μ (K ⊔ L).isCompact)
  obtain ⟨c, hc, hcsmall, hcclass⟩ := exists_small_relative_representative W hW hWcover _ (q + l)
    c₀ hc₀
  obtain ⟨a, b', d, hcabd, ha, hb', hd⟩ := exists_decomposition_of_mem_small W _ c hcsmall
  have hb'' : b' ∈ LinearMap.range (inducedChain (subtypeInclusion
      (((U ⊓ V : TopologicalSpace.Opens M)) : Set M)) (q + l + 1)) := by
    rw [subtypeInclusion_chain_range]
    exact hb'
  obtain ⟨b, rfl⟩ := hb''
  -- the pieces in the intersection
  have hA' : IsOpen (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) := isOpen_trace hAo _
  have hB' : IsOpen (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) := isOpen_trace hBo _
  have hcomp : ((compactsIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV) : Compacts ↥(U ⊓ V)) :
      Set ↥(U ⊓ V))ᶜ = trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M) ∪ trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M) := by
    ext y
    simp only [coe_compactsIn, Compacts.coe_inf, mem_compl_iff, mem_preimage, mem_inter_iff,
      mem_union, not_and_or]
    exact Iff.rfl
  have hcb : ((singularComplex M).d (q + l + 1) (q + l)).hom c ∈
      supportedChainSubmodule ((K : Set M) ∪ (L : Set M))ᶜ (q + l) := by
    have := hc
    rw [Compacts.coe_sup] at this
    exact this
  have hbM := intersection_boundary_support (U : Set M) (V : Set M) K L (q + l) a
    (inducedChain (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M)) (q + l + 1) b)
    d c hcabd ha hb' hd hcb
  have hbY : ((singularComplex ↥(((U ⊓ V : TopologicalSpace.Opens M)) : Set M)).d (q + l + 1)
      (q + l)).hom b ∈
      supportedChainSubmodule (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) (q + l) ⊔
        supportedChainSubmodule (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) (q + l) := by
    change ((singularComplex M).d (q + l + 1) (q + l)).hom (inducedChain (subtypeInclusion
      (((U ⊓ V : TopologicalSpace.Opens M)) : Set M)) (q + l + 1) b) ∈
      supportedChainSubmodule ((K : Set M)ᶜ ∩ (((U ⊓ V : TopologicalSpace.Opens M)) : Set M)) (q + l) ⊔
        supportedChainSubmodule ((L : Set M)ᶜ ∩ (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
          (q + l) at hbM
    rw [boundary_inducedChain, supportedChainSubmodule_inter_eq_map,
      supportedChainSubmodule_inter_eq_map, ← Submodule.map_sup] at hbM
    obtain ⟨x, hx, hxe⟩ := hbM
    have hxb := subtypeInclusion_chain_injective _ _ hxe
    rw [← hxb]
    exact hx
  have hclass : relativeHomologyClass (↑(K ⊔ L) : Set M)ᶜ (q + (l + 1)) c hc =
      compactClass hn μ (K ⊔ L).isCompact := hcclass.symm.trans hc₀class
  -- the right side through the representative in the intersection
  rw [← intersection_cap_representative hn μ U V K L hKU hLV _ hJ hcomp hA' hB' a d c b hcabd ha hd
    hc hclass hbY (q + 1) l hnext]
  have hfA : MapsTo (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
      (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) (K : Set M)ᶜ := fun _ hx => hx
  have hfB : MapsTo (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
      (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) (L : Set M)ᶜ := fun _ hx => hx
  have hfAB : MapsTo (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
      (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M) ∪ trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))
      ((K : Set M)ᶜ ∪ (L : Set M)ᶜ) := fun _ hx => hx
  rw [cohomologyRestriction_relCohomologyMap _ hcomp.symm.subset (subset_refl _) hfAB hmap,
    cohomologyRestriction_refl, AddMonoidHom.id_apply,
    unionComparisonCohomologyEquiv_relCohomologyMap _ hA' hB' hAo hBo hfA hfB hfAB, he,
    cohomologyHom_cocycleClass, cohomologyHom_cocycleClass]
  set phA : Cochain M q := liftedCochain (K : Set M)ᶜ q φA with hphA
  set ψY : Cochain ↥(U ⊓ V) (q + 1) :=
    pullback (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M)) (q + 1)
      (coboundary q phA) with hψYdef
  have hψY : ∀ x : Chains ↥(U ⊓ V) (q + 1), ψY x = cochainAddHom intCoeff
      (supportedSubmodule (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) ⊔
        supportedSubmodule (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))).quotientComplex (q + 1)
      (mapCocycle (q + 1) (dualMap intCoeff (supQuotientMap _ hfA hfB)) χ).1
      (((supportedSubmodule (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) ⊔
        supportedSubmodule (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))).π.f (q + 1)) x) := by
    intro x
    rw [mapCocycle_val, hψYdef, pullback_apply, ← hχ]
    rfl
  have hψYvan : ∀ x ∈ (supportedSubmodule (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) ⊔
      supportedSubmodule (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))).carrier (q + 1), ψY x = 0 := by
    intro x hx
    rw [hψY, ChainSubmodule.π_f_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  have hψYclosed : coboundary (q + 1) ψY = 0 := by
    rw [hψYdef, pullback_coboundary, coboundary_coboundary]
  have hz := capChain_isCycle_faceClosed (isSpannedBy_sup (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
    (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))) (twoCover_faceClosed _ _) (q + 1) l (q + (l + 1))
    hnext ψY hψYvan hψYclosed b hbY
  erw [smallRelativeCap_apply _ _ (q + 1) l (q + (l + 1)) hnext _ ψY hψY b hbY hz]
  -- the left side on representatives
  set phB : Cochain M q := liftedCochain (L : Set M)ᶜ q φB with hphB
  have hphi : liftedCochain (↑(K ⊔ L) : Set M)ᶜ q
      (mapCocycle q (cochainRestrictionMap (Set.compl_union (K : Set M) (L : Set M)).subset) φ').1 =
      phA - phB := by
    rw [mapCocycle_val, liftedCochain_cochainRestrictionMap]
    exact hsplit
  have hδ : coboundary q (phA - phB) = 0 := by
    rw [← hsplit]
    exact coboundary_liftedCochain _ q φ'
  rw [dualityMap_apply, ← hclass]
  erw [relativeCap_apply]
  rw [cycleClass_mkCycle_congr (show capChain q (l + 1) (q + (l + 1)) (by omega)
      (liftedCochain (↑(K ⊔ L) : Set M)ᶜ q
        (mapCocycle q (cochainRestrictionMap (Set.compl_union (K : Set M) (L : Set M)).subset) φ').1) c =
      capChain q (l + 1) (q + l + 1) rfl (phA - phB) c by rw [hphi]; rfl) _
    (by
      have := capChain_isCycle (↑(K ⊔ L) : Set M)ᶜ q (l + 1) (q + l + 1) rfl (phA - phB)
        (fun x hx => by
          rw [← hsplit]
          apply liftedCochain_eq_zero_of_mem
          rw [Compacts.coe_sup, compl_union] at hx
          exact hx) hδ c hc
      exact this)]
  -- the chains on `U` and on `V`
  have hvanA : ∀ x ∈ supportedChainSubmodule (K : Set M)ᶜ q, phA x = 0 :=
    liftedCochain_eq_zero_of_mem _ q φA
  have hvanB : ∀ x ∈ supportedChainSubmodule (L : Set M)ᶜ q, phB x = 0 :=
    liftedCochain_eq_zero_of_mem _ q φB
  have haU : a ∈ supportedChainSubmodule (U : Set M) (q + l + 1) :=
    supportedChainSubmodule_mono sdiff_subset _ ha
  have hbdV : inducedChain (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
      (q + l + 1) b + d ∈ supportedChainSubmodule (V : Set M) (q + l + 1) :=
    Submodule.add_mem _ (supportedChainSubmodule_mono inter_subset_right _ hb')
      (supportedChainSubmodule_mono sdiff_subset _ hd)
  obtain ⟨a', ha'⟩ : capChain q (l + 1) (q + l + 1) rfl (phA - phB) a ∈
      LinearMap.range (inducedChain (subtypeInclusion (U : Set M)) (l + 1)) := by
    rw [subtypeInclusion_chain_range]
    exact capChain_mem_supported _ q (l + 1) (q + l + 1) rfl _ a haU
  obtain ⟨b'', hb''⟩ : capChain q (l + 1) (q + l + 1) rfl (phA - phB)
      (inducedChain (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
        (q + l + 1) b + d) ∈
      LinearMap.range (inducedChain (subtypeInclusion (V : Set M)) (l + 1)) := by
    rw [subtypeInclusion_chain_range]
    exact capChain_mem_supported _ q (l + 1) (q + l + 1) rfl _ _ hbdV
  -- the boundary of the first piece lies in the intersection
  set incl := subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M) with hincl
  set X₀ : Chains ↥(U ⊓ V) l := capChain q l (q + l) rfl (pullback incl q phA)
    (((singularComplex ↥(((U ⊓ V : TopologicalSpace.Opens M)) : Set M)).d (q + l + 1) (q + l)).hom b)
    with hX₀
  set zc : Chains ↥(U ⊓ V) l := (-1 : ℤ) ^ (q + 1) • X₀ with hzc
  have haB : ((singularComplex M).d (q + l + 1) (q + l)).hom a ∈
      supportedChainSubmodule (L : Set M)ᶜ (q + l) :=
    supportedChainSubmodule_mono (fun _ hx => hx.2) _ (boundary_mem_supported _ _ a ha)
  have hae : ((singularComplex M).d (q + l + 1) (q + l)).hom a +
      ((singularComplex M).d (q + l + 1) (q + l)).hom (inducedChain incl (q + l + 1) b) ∈
      supportedChainSubmodule (K : Set M)ᶜ (q + l) := by
    have hcK : ((singularComplex M).d (q + l + 1) (q + l)).hom c ∈
        supportedChainSubmodule (K : Set M)ᶜ (q + l) :=
      supportedChainSubmodule_mono (compl_subset_compl.mpr subset_union_left) _ hcb
    have hdK : ((singularComplex M).d (q + l + 1) (q + l)).hom d ∈
        supportedChainSubmodule (K : Set M)ᶜ (q + l) :=
      supportedChainSubmodule_mono (fun _ hx => hx.2) _ (boundary_mem_supported _ _ d hd)
    have hsum : ((singularComplex M).d (q + l + 1) (q + l)).hom a +
        ((singularComplex M).d (q + l + 1) (q + l)).hom (inducedChain incl (q + l + 1) b) =
        ((singularComplex M).d (q + l + 1) (q + l)).hom c -
          ((singularComplex M).d (q + l + 1) (q + l)).hom d := by
      rw [hcabd, map_add, map_add]
      abel
    rw [hsum]
    exact Submodule.sub_mem _ hcK hdK
  have hbd_a : ((singularComplex M).d (l + 1) l).hom
      (capChain q (l + 1) (q + l + 1) rfl (phA - phB) a) = inducedChain incl l zc := by
    rw [boundary_capChain_piece _ _ q l phA phB hvanA hvanB hδ a _ haB hae, boundary_inducedChain,
      ← inducedChain_capChain, hzc, map_zsmul]
  -- the cycle in the intersection
  have hzcyc : ((singularComplex ↥((U : Set M) ∩ (V : Set M))).d l (l - 1)).hom zc = 0 := by
    refine ModuleHomology.cycle_of_boundary_relation (singularChainMap incl) l
      (subtypeInclusion_chain_injective _ (l - 1)) 0
      (by rw [map_zero]) zc (-(capChain q (l + 1) (q + l + 1) rfl (phA - phB) a)) ?_
    rw [map_neg, zero_sub]
    change -(((singularComplex M).d (l + 1) l).hom
      (capChain q (l + 1) (q + l + 1) rfl (phA - phB) a)) = -(inducedChain incl l zc)
    rw [hbd_a]
  set z : ModuleHomology.Cycle (singularComplex ↥((U : Set M) ∩ (V : Set M))) l :=
    ModuleHomology.mkCycle _ l zc hzcyc
  have hincU : (subtypeInclusion (U : Set M)).comp
      (ContinuousMap.inclusion (inter_subset_left : (U : Set M) ∩ (V : Set M) ⊆ U)) = incl := by
    ext; rfl
  have hincV : (subtypeInclusion (V : Set M)).comp
      (ContinuousMap.inclusion (inter_subset_right : (U : Set M) ∩ (V : Set M) ⊆ V)) = incl := by
    ext; rfl
  have ha'cond : ((singularComplex ↥(U : Set M)).d (l + 1) l).hom a' =
      inducedChain (ContinuousMap.inclusion (inter_subset_left : (U : Set M) ∩ (V : Set M) ⊆ U))
        l z.1 := by
    apply subtypeInclusion_chain_injective (U : Set M) l
    rw [← boundary_inducedChain, ha', hbd_a, ← LinearMap.comp_apply, ← inducedChain_comp, hincU]
    rfl
  have hcyc : ((singularComplex M).d (l + 1) l).hom
      (capChain q (l + 1) (q + l + 1) rfl (phA - phB) c) = 0 :=
    capChain_isCycle (↑(K ⊔ L) : Set M)ᶜ q (l + 1) (q + l + 1) rfl (phA - phB)
      (fun x hx => by
        rw [← hsplit]
        apply liftedCochain_eq_zero_of_mem
        rw [Compacts.coe_sup, compl_union] at hx
        exact hx) hδ c hc
  have hsplitc : capChain q (l + 1) (q + l + 1) rfl (phA - phB) c =
      inducedChain (subtypeInclusion (U : Set M)) (l + 1) a' +
        inducedChain (subtypeInclusion (V : Set M)) (l + 1) b'' := by
    rw [ha', hb'', ← map_add]
    exact congrArg _ (by rw [hcabd, add_assoc a _ d])
  have hb''cond : ((singularComplex ↥(V : Set M)).d (l + 1) l).hom b'' =
      -inducedChain (ContinuousMap.inclusion (inter_subset_right : (U : Set M) ∩ (V : Set M) ⊆ V))
        l z.1 := by
    apply subtypeInclusion_chain_injective (V : Set M) l
    have h0 : ((singularComplex M).d (l + 1) l).hom
        (inducedChain (subtypeInclusion (U : Set M)) (l + 1) a') +
        ((singularComplex M).d (l + 1) l).hom
          (inducedChain (subtypeInclusion (V : Set M)) (l + 1) b'') = 0 := by
      rw [← map_add, ← hsplitc]
      exact hcyc
    have eU : inducedChain (subtypeInclusion (U : Set M)) l
        (inducedChain (ContinuousMap.inclusion (inter_subset_left :
          (U : Set M) ∩ (V : Set M) ⊆ U)) l z.1) = inducedChain incl l zc := by
      rw [← LinearMap.comp_apply, ← inducedChain_comp, hincU]
      rfl
    have eV : inducedChain (subtypeInclusion (V : Set M)) l
        (inducedChain (ContinuousMap.inclusion (inter_subset_right :
          (U : Set M) ∩ (V : Set M) ⊆ V)) l z.1) = inducedChain incl l zc := by
      rw [← LinearMap.comp_apply, ← inducedChain_comp, hincV]
      rfl
    calc inducedChain (subtypeInclusion (V : Set M)) l (((singularComplex ↥(V : Set M)).d (l + 1) l).hom b'')
        = ((singularComplex M).d (l + 1) l).hom
            (inducedChain (subtypeInclusion (V : Set M)) (l + 1) b'') :=
          (boundary_inducedChain _ _ _).symm
      _ = -((singularComplex M).d (l + 1) l).hom
            (inducedChain (subtypeInclusion (U : Set M)) (l + 1) a') :=
          eq_neg_of_add_eq_zero_right h0
      _ = -inducedChain incl l zc := by rw [boundary_inducedChain, ha'cond, eU]
      _ = inducedChain (subtypeInclusion (V : Set M)) l
            (-inducedChain (ContinuousMap.inclusion (inter_subset_right :
              (U : Set M) ∩ (V : Set M) ⊆ V)) l z.1) := by rw [map_neg, eV]
  -- the Mayer–Vietoris connecting map on the cap
  rw [show ModuleHomology.cycleClass (singularComplex M) (l + 1) (ModuleHomology.mkCycle _ (l + 1)
      (capChain q (l + 1) (q + l + 1) rfl (phA - phB) c) hcyc) =
      ModuleHomology.cycleClass (singularComplex M) (l + 1)
        (ModuleHomology.mapCycles (smallInclusion (U : Set M) (V : Set M)) (l + 1)
          (PeriodTorusHigherHomology.twoChainSmallCycle (U : Set M) (V : Set M) l a' b'' z ha'cond
            hb''cond)) by
    congr 1
    apply Subtype.ext
    rw [PeriodTorusHigherHomology.twoChainSmallCycle_ambient_val]
    exact hsplitc,
    PeriodTorusHigherHomology.connectingHomomorphism_twoChain]
  -- the right side by the Leibniz formula
  have hψY' : ψY = coboundary q (pullback incl q phA) := by rw [hψYdef, pullback_coboundary]
  have h1 : ((singularComplex ↥(U ⊓ V)).d l (l - 1)).hom
      (capChain (q + 1) l (q + l + 1) (by omega) (coboundary q (pullback incl q phA)) b) = 0 := by
    have := hz
    rw [hψY'] at this
    exact this
  have h2 : ((singularComplex ↥(U ⊓ V)).d l (l - 1)).hom X₀ = 0 := by
    have h := hzcyc
    change ((singularComplex ↥(U ⊓ V)).d l (l - 1)).hom ((-1 : ℤ) ^ (q + 1) • X₀) = 0 at h
    rw [map_zsmul] at h
    have h' : (-1 : ℤ) ^ (q + 1) • ((-1 : ℤ) ^ (q + 1) •
        ((singularComplex ↥(U ⊓ V)).d l (l - 1)).hom X₀) = (-1 : ℤ) ^ (q + 1) • 0 := by
      rw [h]
    rw [zsmul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_zsmul] at h'
    exact h'
  rw [cycleClass_mkCycle_congr (show capChain (q + 1) l (q + (l + 1)) hnext ψY b =
      capChain (q + 1) l (q + l + 1) (by omega) (coboundary q (pullback incl q phA)) b by
        rw [hψY']; rfl) hz h1]
  erw [cycleClass_capChain_coboundary q l (pullback incl q phA) b h1 h2, ← map_zsmul]
  rfl

end PoincareDuality
