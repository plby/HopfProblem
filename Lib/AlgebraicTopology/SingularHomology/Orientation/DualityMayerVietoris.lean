/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris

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

end PoincareDuality
