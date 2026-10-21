/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.AlgebraicTopology.SingularHomology.ComplexProjectivePlane
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.RelativePairs
import Lib.Geometry.Toric.A2.Surface

/-!
# The projective plane minus three coordinate balls

Remove the open coordinate polydiscs of radius `1/2` around the three coordinate points of `ℙ²`
and call the remainder `A`.  Each closed polydisc is the image of a cube (a square-to-disc
reparametrization in each complex coordinate), and the three cubes map onto `ℙ²` relative to `A`
homeomorphically off their boundaries.  The cell lemma (good pairs on both sides, collapses
homeomorphic) identifies `H_*(ℙ², A)` with the relative homology of three cubes, which the pair
sequences compute: `ℤ³` in degree four and zero otherwise.  The coordinates are the restrictions to
`(ℙ², ℙ² - Bᵢ)`, each normalized on the top class; the complement of a ball deformation retracts
onto the opposite line, so each restriction of the top class generates, and the three cells give a
surjection onto `ℤ³`, hence an isomorphism.  The pair sequence of `(ℙ², A)` then gives `H_*(A)`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-! ### Collars on sums -/

section SumCollar

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

/-- The open set `U ⊔ T` of `X ⊕ T`. -/
def sumSet (U : Set X) : Set (X ⊕ T) := Sum.inl '' U ∪ Set.range Sum.inr

/-- `U ⊕ T` onto `U ⊔ T`. -/
def sumOf (U : Set X) : U ⊕ T → sumSet (T := T) U :=
  Sum.elim (fun u => ⟨Sum.inl u.1, Or.inl ⟨u.1, u.2, rfl⟩⟩) (fun y => ⟨Sum.inr y, Or.inr ⟨y, rfl⟩⟩)

theorem sumOf_isEmbedding {U : Set X} (hU : IsOpen U) : IsEmbedding (sumOf (T := T) U) := by
  refine (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨?_, ?_, ?_⟩).isEmbedding
  · exact Continuous.sumElim ((continuous_inl.comp continuous_subtype_val).subtype_mk _)
      (continuous_inr.subtype_mk _)
  · intro a b h
    have h' := congrArg Subtype.val h
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [sumOf, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h'
    · exact congrArg Sum.inl (Subtype.ext h')
    · exact congrArg Sum.inr h'
  · apply IsOpenMap.sumElim
    · intro s hs
      have : (fun u : U => (⟨Sum.inl u.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ : sumSet (T := T) U)) '' s =
          Subtype.val ⁻¹' (Sum.inl '' (Subtype.val '' s)) := by
        ext ⟨w, hw⟩
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨u, hu, he⟩
          have he' := congrArg Subtype.val he
          exact ⟨u.1, ⟨u, hu, rfl⟩, he'⟩
        · rintro ⟨x, ⟨u, hu, rfl⟩, he⟩; exact ⟨u, hu, Subtype.ext he⟩
      rw [this]
      exact (isOpenMap_inl _ (hU.isOpenMap_subtype_val s hs)).preimage continuous_subtype_val
    · intro s hs
      have : (fun y : T => (⟨Sum.inr y, Or.inr ⟨y, rfl⟩⟩ : sumSet (T := T) U)) '' s =
          Subtype.val ⁻¹' (Sum.inr '' s) := by
        ext ⟨w, hw⟩
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨y, hy, he⟩; exact ⟨y, hy, congrArg Subtype.val he⟩
        · rintro ⟨y, hy, he⟩; exact ⟨y, hy, Subtype.ext he⟩
      rw [this]
      exact (isOpenMap_inr _ hs).preimage continuous_subtype_val

omit [TopologicalSpace X] [TopologicalSpace T] in
theorem sumOf_surjective (U : Set X) : Function.Surjective (sumOf (T := T) U) := by
  rintro ⟨w, (⟨x, hx, rfl⟩ | ⟨y, rfl⟩)⟩
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · exact ⟨Sum.inr y, rfl⟩

/-- A collar of `A` in `X` and all of `T` give a collar in `X ⊕ T`. -/
theorem collar_sum {A U : Set X} {G : unitInterval × U → U} (hG : IsCollar A U G) :
    ∃ G' : unitInterval × sumSet (T := T) U → sumSet (T := T) U,
      IsCollar (Sum.inl '' A ∪ Set.range Sum.inr) (sumSet (T := T) U) G' := by
  obtain ⟨hU, hAU, hc, h1, h0, hfix⟩ := hG
  let e : U ⊕ T ≃ₜ sumSet (T := T) U := (sumOf_isEmbedding hU).toHomeomorphOfSurjective (sumOf_surjective U)
  have he : ∀ s, (e s : sumSet (T := T) U) = sumOf U s := fun _ => rfl
  let M : unitInterval × (U ⊕ T) → U ⊕ T := fun p => Sum.elim (fun u => Sum.inl (G (p.1, u))) Sum.inr p.2
  have hM : Continuous M := by
    have : M = (Sum.elim (fun q : unitInterval × U => (Sum.inl (G q) : U ⊕ T))
        (fun q : unitInterval × T => (Sum.inr q.2 : U ⊕ T))) ∘ Homeomorph.prodSumDistrib := by
      funext ⟨t, s⟩; cases s <;> rfl
    rw [this]
    exact (Continuous.sumElim (continuous_inl.comp hc) (continuous_inr.comp continuous_snd)).comp
      Homeomorph.prodSumDistrib.continuous
  refine ⟨fun p => e (M (p.1, e.symm p.2)), (isOpenMap_inl _ hU).union isOpen_range_inr,
    fun w hw => ?_, ?_, fun w => ?_, fun w => ?_, fun t w hw => ?_⟩
  · rcases hw with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, hAU hx, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  · exact e.continuous.comp (hM.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · obtain ⟨s, rfl⟩ := e.surjective w
    show e (M (1, e.symm (e s))) = e s
    rw [e.symm_apply_apply]
    cases s with
    | inl u => show e (Sum.inl (G (1, u))) = e (Sum.inl u); rw [h1]
    | inr y => rfl
  · obtain ⟨s, rfl⟩ := e.surjective w
    show (e (M (0, e.symm (e s))) : X ⊕ T) ∈ _
    rw [e.symm_apply_apply]
    cases s with
    | inl u => exact Or.inl ⟨_, h0 u, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  · obtain ⟨s, rfl⟩ := e.surjective w
    show e (M (t, e.symm (e s))) = e s
    rw [e.symm_apply_apply]
    cases s with
    | inl u =>
      show e (Sum.inl (G (t, u))) = e (Sum.inl u)
      have hu : u.1 ∈ A := by
        rcases hw with ⟨x, hx, hxu⟩ | ⟨y, hy⟩
        · have : x = u.1 := Sum.inl_injective hxu
          rw [← this]; exact hx
        · exact absurd hy (by simp [he, sumOf])
      rw [hfix t u hu]
    | inr y => rfl

end SumCollar

/-! ### Cells -/

section Cells

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map collapsing `A` onto `B` and homeomorphic off `A` identifies the collapses. -/
def quotientCellHomeo [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (A : Set X)
    (B : Set Y) (hB : IsClosed B) (hpre : f ⁻¹' B = A) (hA : A.Nonempty)
    (hcov : ∀ y, y ∉ B → ∃ x, f x = y) (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ B) :
    QuotientPair A ≃ₜ QuotientPair B :=
  haveI : Fact (IsClosed B) := ⟨hB⟩
  have hmaps : Set.MapsTo f A B := fun x hx => by rw [← hpre] at hx; exact hx
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (quotientPairMap f A B hmaps)
      ⟨fun w w' e => by
        obtain ⟨x, rfl⟩ := quotientProjection_surjective w
        obtain ⟨x', rfl⟩ := quotientProjection_surjective w'
        have e' : f x = f x' ∨ f x ∈ B ∧ f x' ∈ B := (quotientProjection_eq_iff (f x) (f x')).mp e
        apply (quotientProjection_eq_iff x x').mpr
        have hx : f x ∈ B → x ∈ A := fun h => by rw [← hpre]; exact h
        have hx' : f x' ∈ B → x' ∈ A := fun h => by rw [← hpre]; exact h
        rcases e' with e' | ⟨h1, h2⟩
        · rcases hinj x x' e' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hx h, hx' (e' ▸ h)⟩
        · exact Or.inr ⟨hx h1, hx' h2⟩,
       fun w => by
        obtain ⟨y, rfl⟩ := quotientProjection_surjective w
        by_cases hy : y ∈ B
        · refine ⟨quotientProjection A hA.some, ?_⟩
          show quotientProjection B (f hA.some) = quotientProjection B y
          exact (quotientProjection_eq_iff _ _).mpr (Or.inr ⟨hmaps hA.some_mem, hy⟩)
        · obtain ⟨x, rfl⟩ := hcov y hy
          exact ⟨quotientProjection A x, rfl⟩⟩)
    (quotientPairMap f A B hmaps).continuous

/-- **Cells.** A map of good pairs collapsing `A` onto `B` and homeomorphic off `A` is an isomorphism
on relative homology. -/
theorem relativeMap_bijective_of_cell [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y))
    (A : Set X) (B : Set Y) (hA : GoodPair A) (hB : GoodPair B) (hpre : f ⁻¹' B = A)
    (hcov : ∀ y, y ∉ B → ∃ x, f x = y) (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ B)
    (h : Set.MapsTo f A B) (n : ℕ) :
    Function.Bijective (relativeMap f A B h n) := by
  have hn := goodPairReducedEquiv_natural f A B hA hB h n
  have hR : Function.Bijective (RHmap (quotientPairMap f A B h) n) :=
    RHmap_bijective_of_homeomorph _ (quotientCellHomeo f A B hB.1 hpre hA.2.1 hcov hinj) (fun w => by
      obtain ⟨x, rfl⟩ := quotientProjection_surjective w
      rfl) n
  have : (relativeMap f A B h n) =
      (goodPairReducedEquiv _ hB n).symm ∘ (RHmap (quotientPairMap f A B h) n) ∘
        (goodPairReducedEquiv _ hA n) := by
    funext a
    simp only [Function.comp_apply]
    rw [← hn, LinearEquiv.symm_apply_apply]
  rw [this]
  exact (goodPairReducedEquiv _ hB n).symm.bijective.comp (hR.comp (goodPairReducedEquiv _ _ n).bijective)

/-- A closed set onto whose complement a collared compact space maps homeomorphically off the
collared set is a good pair. -/
theorem goodPair_of_cell [T2Space X] {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    {B₀ V₀ : Set Z} {G₀ : unitInterval × V₀ → V₀} (hG : IsCollar B₀ V₀ G₀) (f : C(Z, X)) (A : Set X)
    (hA : IsClosed A) (hne : A.Nonempty) (hpre : f ⁻¹' A = B₀) (hcov : ∀ y, y ∉ A → ∃ x, f x = y)
    (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ A) : GoodPair A := by
  let π : Z ⊕ A → X := Sum.elim f Subtype.val
  have hπc : Continuous π := f.continuous.sumElim continuous_subtype_val
  have hπs : Function.Surjective π := fun y => by
    by_cases hy : y ∈ A
    · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := hcov y hy
      exact ⟨Sum.inl x, rfl⟩
  have hπq : IsQuotientMap π :=
    IsClosedMap.isQuotientMap ((f.continuous.isClosedMap).sumElim hA.isClosedMap_subtype_val) hπc hπs
  obtain ⟨G', hG'⟩ := collar_sum (T := A) hG
  have hpre' : π ⁻¹' A = Sum.inl '' B₀ ∪ Set.range Sum.inr := by
    ext z
    cases z with
    | inl x =>
      simp only [mem_preimage, mem_union, mem_image, Sum.inl.injEq, exists_eq_right, mem_range,
        reduceCtorEq, exists_false, or_false]
      show f x ∈ A ↔ x ∈ B₀
      rw [← hpre]; rfl
    | inr a => simp only [mem_preimage, mem_union, mem_range, Sum.inr.injEq, exists_eq, or_true,
        iff_true]; exact a.2
  obtain ⟨U, G, hGc⟩ := collar_descend hπq hpre' hG' (fun z z' e => by
    cases z with
    | inl x =>
      cases z' with
      | inl x' =>
        rcases hinj x x' e with h | h
        · exact Or.inl (congrArg Sum.inl h)
        · exact Or.inr h
      | inr a =>
        have e' : f x = a.1 := e
        exact Or.inr (show f x ∈ A by rw [e']; exact a.2)
    | inr a => exact Or.inr a.2)
  exact goodPair_of_collar hA hne hGc

end Cells

/-! ### Degree-zero relative homology -/

section DegreeZero

variable {X : Type} [TopologicalSpace X] (A : Set X)

theorem pair_zero_subsingleton (h : Function.Surjective (Hmap (inclusion A) 0)) :
    Subsingleton (HR A 0) := by
  have hS := relativeSequence_shortExact A
  have hsurj := homologyLinearMap_second_zero_surjective hS
  refine ⟨fun a b => ?_⟩
  have hz : ∀ c : HR A 0, c = 0 := fun c => by
    obtain ⟨y, rfl⟩ := hsurj c
    obtain ⟨b, rfl⟩ := h y
    exact (pair_exact' A 0 _).mpr ⟨b, rfl⟩
  rw [hz a, hz b]

theorem pair_one_subsingleton (h1 : Subsingleton (H X 1)) (h0 : Function.Injective (Hmap (inclusion A) 0)) :
    Subsingleton (HR A 1) := by
  have hS := relativeSequence_shortExact A
  have hδ : ∀ a, connectingMap hS 0 a = 0 := fun a => by
    have hm : connectingMap hS 0 a ∈ LinearMap.ker (homologyLinearMap (relativeSequence A).f 0) := by
      rw [← exact_at_leftHomology hS 0]; exact ⟨a, rfl⟩
    rw [LinearMap.mem_ker] at hm
    exact h0 (hm.trans (map_zero _).symm)
  have hsurj : Function.Surjective (pairProjection A 1) := by
    rw [← LinearMap.range_eq_top]
    show LinearMap.range (homologyLinearMap (relativeSequence A).g (0+1)) = ⊤
    rw [exact_at_rightHomology hS 0]
    ext a
    simp [hδ a]
  exact hsurj.subsingleton

/-- In a path-connected space any nonempty subset carries `H₀`. -/
theorem inclusion_zero_surjective [PathConnectedSpace X] (hA : A.Nonempty) :
    Function.Surjective (Hmap (inclusion A) 0) := fun y => by
  refine ⟨SingularHomology.connectedHomologyZeroEquiv X y • SingularHomology.pointClass ⟨hA.some, hA.some_mem⟩, ?_⟩
  rw [map_zsmul, SingularHomology.singularHomologyMap_pointClass]
  exact (SingularHomology.eq_zsmul_pointClass hA.some y).symm

end DegreeZero

/-! ### Three copies of a space -/

section ThreeCopies

variable (Y : Type) [TopologicalSpace Y]

/-- The `i`-th copy `y ↦ (y, i)`. -/
def copyIncl (i : Fin 3) : C(Y, Y × Fin 3) := ⟨fun y => (y, i), continuous_id.prodMk continuous_const⟩

/-- `Y × Fin 3 ≅ Σ _ : Fin 3, Y`. -/
def copySigmaHomeo : (Σ _ : Fin 3, Y) ≃ₜ Y × Fin 3 where
  toFun p := (p.2, p.1)
  invFun p := ⟨p.2, p.1⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := continuous_sigma fun i => continuous_id.prodMk continuous_const
  continuous_invFun := continuous_prod_of_discrete_right.mpr fun i => by
    exact @continuous_sigmaMk (Fin 3) (fun _ => Y) _ i

/-- The sum of the classes of the three copies. -/
def copySum (n : ℕ) : (Fin 3 → H Y n) →+ H (Y × Fin 3) n :=
  ∑ i : Fin 3, (Hmap (copyIncl Y i) n).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Fin 3 => H Y n) i)

theorem copySum_apply (n : ℕ) (f : Fin 3 → H Y n) : copySum Y n f = ∑ i, Hmap (copyIncl Y i) n (f i) := by
  simp [copySum]

theorem copySum_bijective (n : ℕ) : Function.Bijective (copySum Y n) := by
  have h : ⇑(copySum Y n) = ⇑(SingularHomology.homeomorphHomologyEquiv (copySigmaHomeo Y) n) ∘
      ⇑(Coproduct.sigmaHomologyEquiv (fun _ : Fin 3 => Y) n).symm := by
    funext f
    rw [Function.comp_apply, Coproduct.sigmaHomologyEquiv_symm_apply, map_sum, copySum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SingularHomology.homeomorphHomologyEquiv_apply, ← LinearMap.comp_apply,
      ← SingularHomology.singularHomologyMap_comp]
    congr 2
  rw [h]
  exact (SingularHomology.homeomorphHomologyEquiv _ n).bijective.comp (LinearEquiv.bijective _)

/-- `H_n(Y × Fin 3) ≅ H_n(Y)³`. -/
def copyEquiv (n : ℕ) : (Fin 3 → H Y n) ≃+ H (Y × Fin 3) n := AddEquiv.ofBijective _ (copySum_bijective Y n)

variable {Y}

theorem copySum_natural {Y' : Type} [TopologicalSpace Y'] (g : C(Y, Y')) (n : ℕ) (f : Fin 3 → H Y n) :
    Hmap (g.prodMap (ContinuousMap.id (Fin 3))) n (copySum Y n f) = copySum Y' n (fun i => Hmap g n (f i)) := by
  rw [copySum_apply, copySum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, ← LinearMap.comp_apply,
    ← SingularHomology.singularHomologyMap_comp]
  rfl

theorem copy_subsingleton (n : ℕ) (h : Subsingleton (H Y n)) : Subsingleton (H (Y × Fin 3) n) :=
  (copyEquiv Y n).symm.injective.subsingleton

/-- The boundary copies `∂Y × Fin 3`. -/
def copySubHomeo (B : Set Y) : (Prod.fst ⁻¹' B : Set (Y × Fin 3)) ≃ₜ B × Fin 3 where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

theorem copySub_inclusion (B : Set Y) :
    (inclusion (Prod.fst ⁻¹' B : Set (Y × Fin 3))).comp ((copySubHomeo B).symm : C(B × Fin 3, _)) =
      (inclusion B).prodMap (ContinuousMap.id (Fin 3)) := by
  ext p <;> rfl

/-- On three copies, the inclusion of the boundary copies is the copywise inclusion. -/
theorem copy_inclusion_apply (B : Set Y) (n : ℕ) (f : Fin 3 → H B n) :
    Hmap (inclusion (Prod.fst ⁻¹' B : Set (Y × Fin 3))) n
      (Hmap ((copySubHomeo B).symm : C(B × Fin 3, _)) n (copySum B n f)) =
      copySum Y n (fun i => Hmap (inclusion B) n (f i)) := by
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, copySub_inclusion,
    copySum_natural]

theorem copy_inclusion_injective (B : Set Y) (n : ℕ) (h : Function.Injective (Hmap (inclusion B) n)) :
    Function.Injective (Hmap (inclusion (Prod.fst ⁻¹' B : Set (Y × Fin 3))) n) := by
  intro a b e
  obtain ⟨f, rfl⟩ := (SingularHomology.homeomorphHomologyEquiv (copySubHomeo B).symm n).surjective.comp
    (copySum_bijective B n).2 a
  obtain ⟨g, rfl⟩ := (SingularHomology.homeomorphHomologyEquiv (copySubHomeo B).symm n).surjective.comp
    (copySum_bijective B n).2 b
  simp only [Function.comp_apply, SingularHomology.homeomorphHomologyEquiv_apply] at e ⊢
  rw [copy_inclusion_apply, copy_inclusion_apply] at e
  have := (copySum_bijective Y n).1 e
  have hfg : f = g := funext fun i => h (congrFun this i)
  rw [hfg]

theorem copy_inclusion_surjective (B : Set Y) (n : ℕ) (h : Function.Surjective (Hmap (inclusion B) n)) :
    Function.Surjective (Hmap (inclusion (Prod.fst ⁻¹' B : Set (Y × Fin 3))) n) := by
  intro y
  obtain ⟨f, rfl⟩ := (copySum_bijective Y n).2 y
  choose g hg using fun i => h (f i)
  refine ⟨Hmap ((copySubHomeo B).symm : C(B × Fin 3, _)) n (copySum B n g), ?_⟩
  rw [copy_inclusion_apply]
  exact congrArg _ (funext hg)

end ThreeCopies

/-! ### Pairs with acyclic total space -/

section AcyclicPair

variable {X : Type} [TopologicalSpace X] (A : Set X)

/-- `H_{n+1}(X, A) ≅ H_n(A)` when `H_{n+1}(X) = H_n(X) = 0`. -/
def pairBoundaryEquiv (n : ℕ) (h1 : Subsingleton (H X (n+1))) (h0 : Subsingleton (H X n)) :
    HR A (n+1) ≃ₗ[ℤ] H A n := by
  have hS := relativeSequence_shortExact A
  refine LinearEquiv.ofBijective (relativeBoundary A n) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    show LinearMap.ker (connectingMap hS n) = ⊥
    rw [← exact_at_rightHomology hS n, LinearMap.range_eq_bot]
    have : Subsingleton ((relativeSequence A).X₂.homology (n+1)) := h1
    exact LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero]; rfl
  · rw [← LinearMap.range_eq_top]
    show LinearMap.range (connectingMap hS n) = ⊤
    rw [exact_at_leftHomology hS n]
    have : Subsingleton ((relativeSequence A).X₂.homology n) := h0
    ext a
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _

theorem pairBoundaryEquiv_apply (n : ℕ) (h1) (h0) (a : HR A (n+1)) :
    pairBoundaryEquiv A n h1 h0 a = relativeBoundary A n a := rfl

end AcyclicPair

/-! ### The four-cube and three cubes -/

section Cubes

/-- The four-cube. -/
abbrev Cube4 := Fin 4 → unitInterval

instance contractibleSpace_cube4 : ContractibleSpace Cube4 := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - p.1.1) * (p.2 i).1 + p.1.1 * (1 / 2), ?_⟩
      continuous_toFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => by funext i; apply Subtype.ext; simp
      map_one_left := fun x => by funext i; apply Subtype.ext; simp }
  have := (p.2 i).2.1; have := (p.2 i).2.2; have := p.1.2.1; have := p.1.2.2
  constructor <;> nlinarith

theorem cube4_subsingleton (n : ℕ) (hn : n ≠ 0) : Subsingleton (H Cube4 n) :=
  SingularHomology.contractible_homology_subsingleton _ n hn

instance pathConnectedSpace_sphereFour : PathConnectedSpace (SphereHomology.UnitSphere 4) :=
  (SphereCube.quotient_surjective (by norm_num : 0 < 4)).pathConnectedSpace (SphereCube.quotient 4).continuous

theorem spherePoint_relative_subsingleton (n : ℕ) (hn : n ≠ 4) :
    Subsingleton (HR ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) n) := by
  rcases n with _ | _ | k
  · exact pair_zero_subsingleton _ (inclusion_zero_surjective _ ⟨_, rfl⟩)
  · exact point_relative_one _ (SphereHomology.unitSphere_homology_subsingleton 3 1 (by norm_num) (by norm_num))
  · have := SphereHomology.unitSphere_homology_subsingleton 3 (k + 2) (by omega) hn
    exact (pointProjectionEquiv (SphereCube.point 4) k).symm.injective.subsingleton

theorem cubeQuotient_mapsTo :
    Set.MapsTo (SphereCube.quotient 4) (Cube.boundary (Fin 4)) {SphereCube.point 4} := fun x hx =>
  (sphereQuotient_eq_point_iff 3 x).mpr hx

/-- `H_n(I⁴, ∂I⁴) ≅ H_n(S⁴, pt)`. -/
def cubeRelEquiv (n : ℕ) : HR (Cube.boundary (Fin 4)) n ≃ₗ[ℤ]
    HR ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) n :=
  LinearEquiv.ofBijective _ (relativeMap_bijective_of_collapse (SphereCube.quotient 4) _ _
    (cubeBoundary_goodPair (n := 3)) (spherePoint_goodPair 3)
    (by ext x; exact sphereQuotient_eq_point_iff 3 x) (SphereCube.quotient_surjective (by norm_num))
    (fun x x' e => by
      rcases (SphereCube.quotient_eq_iff 4 x x').mp e with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr ((sphereQuotient_eq_point_iff 3 x).mpr h))
    cubeQuotient_mapsTo n)

theorem cubeRel_subsingleton (n : ℕ) (hn : n ≠ 4) : Subsingleton (HR (Cube.boundary (Fin 4)) n) :=
  have := spherePoint_relative_subsingleton n hn
  (cubeRelEquiv n).injective.subsingleton

/-- `H₄(I⁴, ∂I⁴) ≅ ℤ`. -/
def cubeRelTop : HR (Cube.boundary (Fin 4)) 4 ≃ₗ[ℤ] ℤ :=
  (cubeRelEquiv 4).trans (sphereTopEquiv.symm.trans (SphereHomology.unitSphereHomologyTopEquiv 3))

theorem cubeBoundary_subsingleton (n : ℕ) (h0 : n ≠ 0) (h3 : n ≠ 3) :
    Subsingleton (H (Cube.boundary (Fin 4)) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := cubeRel_subsingleton (m + 1 + 1) (by omega)
  exact (pairBoundaryEquiv _ (m + 1) (cube4_subsingleton _ (by omega)) (cube4_subsingleton _ (by omega))).symm.injective.subsingleton

/-- `H₃(∂I⁴) ≅ ℤ`. -/
def cubeBoundaryThree : H (Cube.boundary (Fin 4)) 3 ≃ₗ[ℤ] ℤ :=
  (pairBoundaryEquiv _ 3 (cube4_subsingleton 4 (by norm_num)) (cube4_subsingleton 3 (by norm_num))).symm.trans
    cubeRelTop

theorem cubeBoundary_inclusion_injective : Function.Injective (Hmap (inclusion (Cube.boundary (Fin 4))) 0) :=
  pairInclusion_injective _ 0 (cubeRel_subsingleton 1 (by norm_num))

theorem cubeBoundary_inclusion_surjective : Function.Surjective (Hmap (inclusion (Cube.boundary (Fin 4))) 0) :=
  fun y => (pair_exact' _ 0 y).mp (@Subsingleton.elim _ (cubeRel_subsingleton 0 (by norm_num)) _ _)

/-- Three cubes and their boundaries. -/
abbrev Cubes3 := Cube4 × Fin 3

/-- The boundaries of the three cubes. -/
abbrev cubes3Boundary : Set Cubes3 := Prod.fst ⁻¹' Cube.boundary (Fin 4)

theorem cubes3_subsingleton (n : ℕ) (hn : n ≠ 0) : Subsingleton (H Cubes3 n) :=
  copy_subsingleton n (cube4_subsingleton n hn)

theorem cubes3Boundary_subsingleton (n : ℕ) (h0 : n ≠ 0) (h3 : n ≠ 3) : Subsingleton (H cubes3Boundary n) := by
  have := copy_subsingleton (Y := Cube.boundary (Fin 4)) n (cubeBoundary_subsingleton n h0 h3)
  exact (SingularHomology.homeomorphHomologyEquiv (copySubHomeo (Cube.boundary (Fin 4))) n).injective.subsingleton

theorem cubes3Rel_subsingleton (n : ℕ) (hn : n ≠ 4) : Subsingleton (HR cubes3Boundary n) := by
  rcases n with _ | _ | k
  · exact pair_zero_subsingleton _ (copy_inclusion_surjective _ 0 cubeBoundary_inclusion_surjective)
  · exact pair_one_subsingleton _ (cubes3_subsingleton 1 (by norm_num))
      (copy_inclusion_injective _ 0 cubeBoundary_inclusion_injective)
  · have := cubes3Boundary_subsingleton (k + 1) (by omega) (by omega)
    exact (pairBoundaryEquiv _ (k + 1) (cubes3_subsingleton _ (by omega))
      (cubes3_subsingleton _ (by omega))).injective.subsingleton

/-- `H₄(three cubes, their boundaries) ≅ ℤ³`. -/
def cubes3RelTop : HR cubes3Boundary 4 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  intLinearEquiv ((pairBoundaryEquiv _ 3 (cubes3_subsingleton 4 (by norm_num))
    (cubes3_subsingleton 3 (by norm_num))).toAddEquiv.trans
    ((SingularHomology.homeomorphHomologyEquiv (copySubHomeo (Cube.boundary (Fin 4))) 3).toAddEquiv.trans
      ((copyEquiv _ 3).symm.trans (AddEquiv.piCongrRight fun _ => cubeBoundaryThree.toAddEquiv))))

theorem cubes3Boundary_goodPair : GoodPair cubes3Boundary :=
  goodPair_of_collar ((Hurewicz.CubeSphere.isClosed_cubeBoundaryN 4).preimage continuous_fst)
    ⟨(0, 0), 0, Or.inl rfl⟩ (collar_prod (Fin 3) (isCollar_cube (n := 3)))

end Cubes

/-! ### Coordinate balls -/

/-- The vector `[1 : z₀ : z₁]` placed at the chart `i`. -/
def affVec (i : Fin 3) (z : Fin 2 → ℂ) : Fin 3 → ℂ := fun j : Fin 3 => if j=i then 1 else if j=i+1 then z 0 else z 1

theorem affVec_ne_zero (i : Fin 3) (z : Fin 2 → ℂ) : affVec i z ≠ 0 := by
  intro h
  have := congrFun h i
  simp [affVec] at this

def projectiveAffine (i : Fin 3) (z : Fin 2 → ℂ) : CP 2 := Projectivization.mk ℂ ((fun j : Fin 3 => if j=i then 1 else if j=i+1 then z 0 else z 1)) (by exact affVec_ne_zero i z)
def projectiveBall (i : Fin 3) (r : ℝ) : Set (CP 2) := projectiveAffine i '' Metric.ball 0 r
def projectiveExterior (r : ℝ) : Set (CP 2) := (⋃ i, projectiveBall i r)ᶜ

theorem affVec_self (i : Fin 3) (z : Fin 2 → ℂ) : affVec i z i = 1 := by simp [affVec]
theorem affVec_one (i : Fin 3) (z : Fin 2 → ℂ) : affVec i z (i+1) = z 0 := by fin_cases i <;> simp [affVec]
theorem affVec_two (i : Fin 3) (z : Fin 2 → ℂ) : affVec i z (i+2) = z 1 := by fin_cases i <;> simp [affVec]

theorem continuous_projectiveAffine (i : Fin 3) : Continuous (projectiveAffine i) := by
  refine continuous_projMk (continuous_pi fun j => ?_) _
  by_cases h : j = i
  · simp only [h, if_true]; exact continuous_const
  · simp only [h, if_false]
    split_ifs
    · exact continuous_apply 0
    · exact continuous_apply 1

/-- A vector lies in the ball `i` when its other coordinates are less than half the `i`-th. -/
def InBall (i : Fin 3) (v : Fin 3 → ℂ) : Prop := ‖v (i+1)‖ < ‖v i‖ / 2 ∧ ‖v (i+2)‖ < ‖v i‖ / 2

theorem inBall_smul (i : Fin 3) (v : Fin 3 → ℂ) (a : ℂ) (ha : a ≠ 0) : InBall i (a • v) ↔ InBall i v := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [InBall, Pi.smul_apply, smul_eq_mul, norm_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

theorem mem_projectiveBall_iff (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ projectiveBall i (1/2) ↔ InBall i v := by
  constructor
  · rintro ⟨z, hz, e⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz' := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mp hz
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e.symm
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hv ha.symm
    rw [← ha, inBall_smul _ _ _ ha0]
    show InBall i (affVec i z)
    simp only [InBall, affVec_self, affVec_one, affVec_two, norm_one]
    exact ⟨hz' 0, hz' 1⟩
  · intro h
    have hvi : v i ≠ 0 := by
      intro h0
      have := h.1
      rw [h0, norm_zero] at this
      linarith [norm_nonneg (v (i+1))]
    refine ⟨![v (i+1) / v i, v (i+2) / v i], ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)]
      have hn : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
      intro k
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, norm_div]
        rw [div_lt_iff₀ hn]; linarith [h.1]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, norm_div]
        rw [div_lt_iff₀ hn]; linarith [h.2]
    · show Projectivization.mk ℂ (affVec i _) _ = _
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(v i)⁻¹, ?_⟩
      funext j
      fin_cases i <;> fin_cases j <;> simp [affVec] at hvi ⊢ <;> field_simp

theorem isOpen_projectiveBall (i : Fin 3) : IsOpen (projectiveBall i (1/2)) := by
  rw [isOpen_CP_iff]
  have : (Projectivization.mk' ℂ ⁻¹' projectiveBall i (1/2) : Set {v : Fin 3 → ℂ // v ≠ 0}) =
      {v | InBall i v.1} := by
    ext v
    exact mem_projectiveBall_iff i v.1 v.2
  rw [this]
  have hc : ∀ k : Fin 3, Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => ‖v.1 k‖ := fun k =>
    continuous_norm.comp ((continuous_apply k).comp continuous_subtype_val)
  exact (isOpen_lt (hc _) ((hc i).div_const 2)).inter (isOpen_lt (hc _) ((hc i).div_const 2))

theorem inBall_disjoint (i j : Fin 3) (hij : i ≠ j) (v : Fin 3 → ℂ) : ¬ (InBall i v ∧ InBall j v) := by
  rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have := norm_nonneg (v 0); have := norm_nonneg (v 1); have := norm_nonneg (v 2)
  fin_cases i <;> fin_cases j <;> simp at hij h1 h2 h3 h4 <;> linarith

theorem projectiveBall_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (projectiveBall i (1/2)) (projectiveBall j (1/2)) := by
  rw [Set.disjoint_left]
  intro p hi hj
  induction p using Projectivization.ind with
  | h v hv =>
    exact inBall_disjoint i j hij v ⟨(mem_projectiveBall_iff i v hv).mp hi, (mem_projectiveBall_iff j v hv).mp hj⟩

theorem mem_projectiveExterior_iff (p : CP 2) :
    p ∈ projectiveExterior (1/2) ↔ ∀ i, p ∉ projectiveBall i (1/2) := by
  simp [projectiveExterior]

theorem genericLine_exterior (p : CP 1) : genericLinePoint p ∈ projectiveExterior (1/2) := by
  rw [mem_projectiveExterior_iff]
  intro i h
  rw [genericLinePoint, mem_projectiveBall_iff] at h
  obtain ⟨h1, h2⟩ := h
  have t1 := norm_add_le (p.rep 0) (p.rep 1)
  have t2 := norm_sub_le (-p.rep 0) (p.rep 1)
  have t3 : ‖-p.rep 0 - p.rep 1‖ = ‖p.rep 0 + p.rep 1‖ := by rw [← norm_neg]; ring_nf
  have t4 : ‖p.rep 0‖ ≤ ‖-p.rep 0 - p.rep 1‖ + ‖p.rep 1‖ := by
    calc ‖p.rep 0‖ = ‖-(-p.rep 0 - p.rep 1) - p.rep 1‖ := by ring_nf
      _ ≤ _ := by rw [norm_sub_rev]; exact (norm_sub_le _ _).trans (by rw [norm_neg, add_comm])
  have t5 : ‖p.rep 1‖ ≤ ‖-p.rep 0 - p.rep 1‖ + ‖p.rep 0‖ := by
    calc ‖p.rep 1‖ = ‖-(-p.rep 0 - p.rep 1) - p.rep 0‖ := by ring_nf
      _ ≤ _ := by rw [norm_sub_rev]; exact (norm_sub_le _ _).trans (by rw [norm_neg, add_comm])
  fin_cases i <;> simp at h1 h2 <;> linarith

theorem exterior_closed : IsClosed (projectiveExterior (1/2)) :=
  (isOpen_iUnion fun i => isOpen_projectiveBall i).isClosed_compl

def exteriorRadius : {r : ℝ // 0<r ∧
  (∀ i j : Fin 3, i ≠ j → Disjoint (projectiveBall i r) (projectiveBall j r)) ∧
  (∀ p : CP 1, genericLinePoint p ∈ projectiveExterior r)} :=
  ⟨1/2, by norm_num, projectiveBall_disjoint, genericLine_exterior⟩

/-! ### The square and the disc -/

section SquareDisc

theorem cGauge_le_norm (w : ℂ) : cGauge w ≤ ‖w‖ := max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)

theorem cGauge_eq_zero_iff (w : ℂ) : cGauge w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h1 : |w.re| = 0 := le_antisymm (h ▸ le_max_left _ _) (abs_nonneg _)
    have h2 : |w.im| = 0 := le_antisymm (h ▸ le_max_right _ _) (abs_nonneg _)
    exact Complex.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2)
  · rintro rfl; simp [cGauge]

theorem cGauge_smul (t : ℝ) (ht : 0 ≤ t) (w : ℂ) : cGauge ((t : ℂ) * w) = t * cGauge w := by
  simp only [cGauge, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht]
  exact (mul_max_of_nonneg _ _ ht).symm

theorem continuous_cGauge : Continuous cGauge := by unfold cGauge; fun_prop

/-- The radial map of the square onto the disc. -/
def sqDisc (w : ℂ) : ℂ := ((cGauge w / ‖w‖ : ℝ) : ℂ) * w

theorem norm_sqDisc (w : ℂ) : ‖sqDisc w‖ = cGauge w := by
  by_cases hw : w = 0
  · subst hw; simp [sqDisc, cGauge]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [sqDisc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (cGauge_nonneg w) hn.le), div_mul_cancel₀ _ hn.ne']

theorem continuous_sqDisc : Continuous sqDisc := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, show sqDisc 0 = 0 by simp [sqDisc], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_sqDisc]
    have := continuous_cGauge.tendsto 0
    rwa [show cGauge 0 = 0 by simp [cGauge]] at this
  · refine ((Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_id)
    exact continuous_cGauge.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw)

theorem sqDisc_injective : Function.Injective sqDisc := by
  intro w w' e
  have hn := congrArg norm e
  rw [norm_sqDisc, norm_sqDisc] at hn
  by_cases hw : w = 0
  · subst hw
    rw [show cGauge 0 = 0 by simp [cGauge], eq_comm, cGauge_eq_zero_iff] at hn
    exact hn.symm
  have hw' : w' ≠ 0 := fun h => hw ((cGauge_eq_zero_iff w).mp (by rw [hn, h]; simp [cGauge]))
  have hc : 0 < cGauge w := lt_of_le_of_ne (cGauge_nonneg w) (fun h => hw ((cGauge_eq_zero_iff w).mp h.symm))
  have h1 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h2 : 0 < ‖w'‖ := norm_pos_iff.mpr hw'
  set l := (cGauge w / ‖w‖) / (cGauge w' / ‖w'‖) with hl
  have hl0 : 0 < l := div_pos (div_pos hc h1) (div_pos (hn ▸ hc) h2)
  have hw'w : w' = (l : ℂ) * w := by
    have e' : ((cGauge w / ‖w‖ : ℝ) : ℂ) * w = ((cGauge w' / ‖w'‖ : ℝ) : ℂ) * w' := e
    have hne : ((cGauge w' / ‖w'‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (hn ▸ hc) h2).ne'
    rw [hl, Complex.ofReal_div]
    field_simp
    linear_combination -e'
  have hg := congrArg cGauge hw'w
  rw [cGauge_smul _ hl0.le, ← hn] at hg
  have : l = 1 := by
    have := mul_right_cancel₀ hc.ne' (hg.symm.trans (one_mul _).symm)
    exact this
  rw [hw'w, this, Complex.ofReal_one, one_mul]

/-- The square point over a disc point. -/
def discSq (u : ℂ) : ℂ := ((‖u‖ / cGauge u : ℝ) : ℂ) * u

theorem cGauge_discSq (u : ℂ) : cGauge (discSq u) = ‖u‖ := by
  by_cases hu : u = 0
  · subst hu; simp [discSq, cGauge]
  have hc : 0 < cGauge u := lt_of_le_of_ne (cGauge_nonneg u) (fun h => hu ((cGauge_eq_zero_iff u).mp h.symm))
  rw [discSq, cGauge_smul _ (div_nonneg (norm_nonneg u) hc.le), div_mul_cancel₀ _ hc.ne']

theorem sqDisc_discSq (u : ℂ) : sqDisc (discSq u) = u := by
  by_cases hu : u = 0
  · subst hu; simp [discSq, sqDisc]
  have hc : 0 < cGauge u := lt_of_le_of_ne (cGauge_nonneg u) (fun h => hu ((cGauge_eq_zero_iff u).mp h.symm))
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnd : ‖discSq u‖ = ‖u‖ * ‖u‖ / cGauge u := by
    rw [discSq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn.le hc.le)]
    ring
  rw [sqDisc, cGauge_discSq, hnd, discSq, ← mul_assoc, ← Complex.ofReal_mul]
  have : ‖u‖ / (‖u‖ * ‖u‖ / cGauge u) * (‖u‖ / cGauge u) = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_mul]

end SquareDisc

/-! ### Cubes onto the balls -/

section BallMaps

/-- The two complex coordinates of a cube point. -/
def cubeW (x : Cube4) : Fin 2 → ℂ := ![cpx (cubeReal x 0) (cubeReal x 1), cpx (cubeReal x 2) (cubeReal x 3)]

theorem continuous_cubeW : Continuous cubeW := by
  have hr : ∀ i, Continuous fun x : Cube4 => cubeReal x i := fun i => by
    unfold cubeReal; fun_prop
  refine continuous_pi fun k => ?_
  fin_cases k
  · simp only [cubeW, cpx, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact (Complex.continuous_ofReal.comp (hr 0)).add ((Complex.continuous_ofReal.comp (hr 1)).mul continuous_const)
  · simp only [cubeW, cpx, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (Complex.continuous_ofReal.comp (hr 2)).add ((Complex.continuous_ofReal.comp (hr 3)).mul continuous_const)

theorem abs_cubeReal_le (x : Cube4) (i : Fin 4) : |cubeReal x i| ≤ 1 := abs_two_mul_sub_one_le (x i)

theorem cGauge_cpx (a b : ℝ) : cGauge (cpx a b) = max |a| |b| := by simp [cGauge]

theorem not_mem_cubeBoundary_iff (x : Cube4) :
    x ∉ Cube.boundary (Fin 4) ↔ cGauge (cubeW x 0) < 1 ∧ cGauge (cubeW x 1) < 1 := by
  have hb : ∀ i, |cubeReal x i| < 1 ↔ x i ≠ 0 ∧ x i ≠ 1 := fun i => by
    rw [lt_iff_le_and_ne, ← not_or, ← abs_two_mul_sub_one_eq_one]
    exact and_iff_right (abs_cubeReal_le x i)
  simp only [cubeW, Matrix.cons_val_zero, Matrix.cons_val_one, cGauge_cpx, max_lt_iff, hb]
  show (¬ ∃ i, x i = 0 ∨ x i = 1) ↔ _
  push Not
  constructor
  · intro h; exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem cGauge_cubeW_le (x : Cube4) (k : Fin 2) : cGauge (cubeW x k) ≤ 1 := by
  fin_cases k <;> simp only [cubeW, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, cGauge_cpx] <;> exact max_le (abs_cubeReal_le _ _) (abs_cubeReal_le _ _)

/-- The affine point of a cube point in a ball. -/
def ballCoord (x : Cube4) : Fin 2 → ℂ := fun k => (1 / 2 : ℂ) * sqDisc (cubeW x k)

theorem norm_ballCoord (x : Cube4) (k : Fin 2) : ‖ballCoord x k‖ = cGauge (cubeW x k) / 2 := by
  rw [ballCoord, norm_mul, norm_sqDisc]; simp; ring

/-- The cube onto the closed ball `i`. -/
def ballMap (i : Fin 3) : C(Cube4, CP 2) :=
  ⟨fun x => projectiveAffine i (ballCoord x),
    (continuous_projectiveAffine i).comp (continuous_pi fun k =>
      continuous_const.mul (continuous_sqDisc.comp ((continuous_apply k).comp continuous_cubeW)))⟩

theorem ballMap_apply (i : Fin 3) (x : Cube4) :
    ballMap i x = Projectivization.mk ℂ (affVec i (ballCoord x)) (affVec_ne_zero _ _) := rfl

theorem inBall_affVec (i : Fin 3) (z : Fin 2 → ℂ) : InBall i (affVec i z) ↔ ‖z 0‖ < 1/2 ∧ ‖z 1‖ < 1/2 := by
  simp only [InBall, affVec_self, affVec_one, affVec_two, norm_one]

theorem not_inBall_affVec (i j : Fin 3) (hij : i ≠ j) (z : Fin 2 → ℂ) (h0 : ‖z 0‖ ≤ 1/2) (h1 : ‖z 1‖ ≤ 1/2) :
    ¬ InBall j (affVec i z) := by
  rintro ⟨ha, hb⟩
  fin_cases i <;> fin_cases j <;> simp [affVec] at hij ha hb <;> linarith

theorem ballMap_mem_ball_iff (i : Fin 3) (x : Cube4) :
    ballMap i x ∈ projectiveBall i (1/2) ↔ x ∉ Cube.boundary (Fin 4) := by
  rw [ballMap_apply, mem_projectiveBall_iff, inBall_affVec, norm_ballCoord, norm_ballCoord,
    not_mem_cubeBoundary_iff]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

theorem ballMap_not_mem_ball (i j : Fin 3) (hij : i ≠ j) (x : Cube4) : ballMap i x ∉ projectiveBall j (1/2) := by
  rw [ballMap_apply, mem_projectiveBall_iff]
  refine not_inBall_affVec i j hij _ ?_ ?_ <;> rw [norm_ballCoord] <;> linarith [cGauge_cubeW_le x 0, cGauge_cubeW_le x 1]

theorem ballMap_mem_exterior_iff (i : Fin 3) (x : Cube4) :
    ballMap i x ∈ projectiveExterior (1/2) ↔ x ∈ Cube.boundary (Fin 4) := by
  rw [mem_projectiveExterior_iff]
  constructor
  · intro h; by_contra hx; exact h i ((ballMap_mem_ball_iff i x).mpr hx)
  · intro hx j
    by_cases hj : i = j
    · subst hj; exact fun h => (ballMap_mem_ball_iff i x).mp h hx
    · exact ballMap_not_mem_ball i j hj x

theorem projectiveAffine_injective (i : Fin 3) : Function.Injective (projectiveAffine i) := by
  intro z z' e
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e
  have hai := congrFun ha i
  have ha1 : a = 1 := by simpa using hai
  have ha' : affVec i z' = affVec i z := by rw [ha1, one_smul] at ha; exact ha
  have e0 := congrFun ha' (i+1)
  have e1 := congrFun ha' (i+2)
  rw [affVec_one, affVec_one] at e0
  rw [affVec_two, affVec_two] at e1
  funext k; fin_cases k
  · exact e0.symm
  · exact e1.symm

theorem cubeW_injective : Function.Injective cubeW := by
  intro x x' e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [cubeW, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have r0 := congrArg Complex.re e0; have i0 := congrArg Complex.im e0
  have r1 := congrArg Complex.re e1; have i1 := congrArg Complex.im e1
  simp only [cpx_re, cpx_im, cubeReal] at r0 i0 r1 i1
  funext j; apply Subtype.ext
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]; linarith
  · simp only [Fin.mk_one, Fin.isValue]; linarith
  · show (x 2 : ℝ) = x' 2; linarith
  · show (x 3 : ℝ) = x' 3; linarith

theorem ballMap_inj (i j : Fin 3) (x x' : Cube4) (hx : x ∉ Cube.boundary (Fin 4))
    (e : ballMap i x = ballMap j x') : i = j ∧ x = x' := by
  have hij : i = j := by
    by_contra h
    exact ballMap_not_mem_ball j i (Ne.symm h) x' (e ▸ (ballMap_mem_ball_iff i x).mpr hx)
  subst hij
  refine ⟨rfl, cubeW_injective (funext fun k => sqDisc_injective ?_)⟩
  have := congrFun (projectiveAffine_injective i e) k
  simp only [ballCoord] at this
  exact mul_left_cancel₀ (by norm_num) this

theorem half_mem' {a : ℝ} (h : |a| < 1) : (a + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have := abs_lt.mp h
  constructor <;> linarith

theorem ballMap_cover (i : Fin 3) (p : CP 2) (hp : p ∈ projectiveBall i (1/2)) :
    ∃ x, x ∉ Cube.boundary (Fin 4) ∧ ballMap i x = p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz' := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mp hz
  set w : Fin 2 → ℂ := fun k => discSq (2 * z k) with hw
  have hg : ∀ k, cGauge (w k) < 1 := fun k => by
    rw [hw, cGauge_discSq, norm_mul]; simp; linarith [hz' k]
  have hre : ∀ k, |(w k).re| < 1 := fun k => lt_of_le_of_lt (le_max_left _ _) (hg k)
  have him : ∀ k, |(w k).im| < 1 := fun k => lt_of_le_of_lt (le_max_right _ _) (hg k)
  let x : Cube4 := ![⟨_, half_mem' (hre 0)⟩, ⟨_, half_mem' (him 0)⟩, ⟨_, half_mem' (hre 1)⟩, ⟨_, half_mem' (him 1)⟩]
  have hxw : cubeW x = w := by
    funext k
    fin_cases k <;> apply Complex.ext <;>
      simp [cubeW, cubeReal, x] <;> ring
  refine ⟨x, (not_mem_cubeBoundary_iff x).mpr ⟨hxw ▸ hg 0, hxw ▸ hg 1⟩, ?_⟩
  show projectiveAffine i (ballCoord x) = projectiveAffine i z
  congr 1
  funext k
  rw [ballCoord, hxw, hw]
  simp only [sqDisc_discSq]
  ring

/-- The three cubes onto the three closed balls. -/
def cellMap : C(Cubes3, CP 2) :=
  ⟨fun p => ballMap p.2 p.1, continuous_prod_of_discrete_right.mpr fun i => (ballMap i).continuous⟩

theorem cellMap_preimage : cellMap ⁻¹' projectiveExterior (1/2) = cubes3Boundary := by
  ext ⟨x, i⟩
  exact ballMap_mem_exterior_iff i x

theorem cellMap_cover (p : CP 2) (hp : p ∉ projectiveExterior (1/2)) : ∃ q, cellMap q = p := by
  rw [mem_projectiveExterior_iff] at hp
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  obtain ⟨x, -, hx⟩ := ballMap_cover i p hi
  exact ⟨(x, i), hx⟩

theorem cellMap_inj (q q' : Cubes3) (e : cellMap q = cellMap q') :
    q = q' ∨ cellMap q ∈ projectiveExterior (1/2) := by
  by_cases hq : q.1 ∈ Cube.boundary (Fin 4)
  · exact Or.inr ((ballMap_mem_exterior_iff q.2 q.1).mpr hq)
  · obtain ⟨h1, h2⟩ := ballMap_inj q.2 q'.2 q.1 q'.1 hq e
    exact Or.inl (Prod.ext h2 h1)

theorem exterior_nonempty : (projectiveExterior (1/2)).Nonempty := ⟨_, genericLine_exterior projectiveBasePoint⟩

theorem exterior_goodPair : GoodPair (projectiveExterior (1/2)) :=
  goodPair_of_cell (collar_prod (Fin 3) (isCollar_cube (n := 3))) cellMap _ exterior_closed exterior_nonempty
    cellMap_preimage cellMap_cover cellMap_inj

theorem ballComplement_closed (i : Fin 3) : IsClosed (projectiveBall i (1/2))ᶜ := (isOpen_projectiveBall i).isClosed_compl

theorem ballMap_preimage (i : Fin 3) : ballMap i ⁻¹' (projectiveBall i (1/2))ᶜ = Cube.boundary (Fin 4) := by
  ext x
  simp only [mem_preimage, mem_compl_iff, ballMap_mem_ball_iff, not_not]

theorem ballMap_cover' (i : Fin 3) (p : CP 2) (hp : p ∉ (projectiveBall i (1/2))ᶜ) : ∃ x, ballMap i x = p := by
  simp only [mem_compl_iff, not_not] at hp
  obtain ⟨x, -, hx⟩ := ballMap_cover i p hp
  exact ⟨x, hx⟩

theorem ballMap_inj' (i : Fin 3) (x x' : Cube4) (e : ballMap i x = ballMap i x') :
    x = x' ∨ ballMap i x ∈ (projectiveBall i (1/2))ᶜ := by
  by_cases hx : x ∈ Cube.boundary (Fin 4)
  · right; rw [mem_compl_iff, ballMap_mem_ball_iff, not_not]; exact hx
  · exact Or.inl (ballMap_inj i i x x' hx e).2

theorem ballComplement_nonempty (i : Fin 3) : ((projectiveBall i (1/2))ᶜ).Nonempty :=
  ⟨_, (mem_projectiveExterior_iff _).mp (genericLine_exterior projectiveBasePoint) i⟩

theorem ballComplement_goodPair (i : Fin 3) : GoodPair (projectiveBall i (1/2))ᶜ :=
  goodPair_of_cell (isCollar_cube (n := 3)) (ballMap i) _ (ballComplement_closed i) (ballComplement_nonempty i)
    (ballMap_preimage i) (ballMap_cover' i) (ballMap_inj' i)

end BallMaps

/-! ### The complement of a ball retracts onto a line -/

section BallComplement

theorem isQuotientMap_mk' : IsQuotientMap (Projectivization.mk' ℂ : {v : Fin 3 → ℂ // v ≠ 0} → CP 2) :=
  ⟨⟨rfl⟩, fun p => ⟨⟨p.rep, p.rep_nonzero⟩, Projectivization.mk_rep p⟩⟩

/-- The other two coordinates do not both vanish. -/
def OthersNZ (i : Fin 3) (v : Fin 3 → ℂ) : Prop := v (i+1) ≠ 0 ∨ v (i+2) ≠ 0

/-- Scaling the `i`-th coordinate. -/
def scaleVec (i : Fin 3) (t : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => if j = i then (t : ℂ) * v j else v j

theorem scaleVec_other (i : Fin 3) (t : ℝ) (v : Fin 3 → ℂ) (j : Fin 3) (hj : j ≠ i) : scaleVec i t v j = v j := by
  simp [scaleVec, hj]

theorem scaleVec_self (i : Fin 3) (t : ℝ) (v : Fin 3 → ℂ) : scaleVec i t v i = (t : ℂ) * v i := by
  simp [scaleVec]

theorem ne_one (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
theorem ne_two (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide

theorem scaleVec_ne_zero (i : Fin 3) (t : ℝ) {v : Fin 3 → ℂ} (h : OthersNZ i v) : scaleVec i t v ≠ 0 := by
  intro e
  rcases h with h | h
  · exact h (by rw [← scaleVec_other i t v _ (ne_one i), e]; rfl)
  · exact h (by rw [← scaleVec_other i t v _ (ne_two i), e]; rfl)

theorem othersNZ_smul (i : Fin 3) (v : Fin 3 → ℂ) (c : ℂ) (hc : c ≠ 0) : OthersNZ i (c • v) ↔ OthersNZ i v := by
  simp [OthersNZ, hc]

theorem scaleVec_smul (i : Fin 3) (t : ℝ) (v : Fin 3 → ℂ) (c : ℂ) : scaleVec i t (c • v) = c • scaleVec i t v := by
  funext j; by_cases hj : j = i <;> simp [scaleVec, hj]; ring

/-- The complement of the ball `i` away from its centre. -/
def othersSet (i : Fin 3) : Set (CP 2) := {p | OthersNZ i p.rep}

theorem mem_othersSet_mk (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ othersSet i ↔ OthersNZ i v := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  show OthersNZ i (Projectivization.mk ℂ v hv).rep ↔ _
  rw [h, othersNZ_smul i v c hc]

theorem isOpen_othersSet (i : Fin 3) : IsOpen (othersSet i) := by
  rw [isOpen_CP_iff]
  have : (Projectivization.mk' ℂ ⁻¹' othersSet i : Set {v : Fin 3 → ℂ // v ≠ 0}) = {v | OthersNZ i v.1} := by
    ext v; exact mem_othersSet_mk i v.1 v.2
  rw [this]
  exact (isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const).union
    (isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const)

/-- The deformation scaling the `i`-th coordinate. -/
def deform (i : Fin 3) (q : unitInterval × othersSet i) : CP 2 :=
  Projectivization.mk ℂ (scaleVec i q.1 q.2.1.rep) (scaleVec_ne_zero i q.1 q.2.2)

theorem deform_mk (i : Fin 3) (t : unitInterval) (v : Fin 3 → ℂ) (hv : v ≠ 0) (h : Projectivization.mk ℂ v hv ∈ othersSet i) :
    deform i (t, ⟨_, h⟩) = Projectivization.mk ℂ (scaleVec i t v)
      (scaleVec_ne_zero i t ((mem_othersSet_mk i v hv).mp h)) := by
  obtain ⟨c, hc, hr⟩ := rep_projMk hv
  rw [deform, Projectivization.mk_eq_mk_iff']
  refine ⟨c, ?_⟩
  show c • scaleVec i t v = scaleVec i t (Projectivization.mk ℂ v hv).rep
  rw [hr, scaleVec_smul]

theorem continuous_deform (i : Fin 3) : Continuous (deform i) := by
  refine (isQuotientMap_mk'.restrictPreimage_isOpen (isOpen_othersSet i)).continuous_lift_prod_right ?_
  have : (fun p : unitInterval × (Projectivization.mk' ℂ ⁻¹' othersSet i : Set {v : Fin 3 → ℂ // v ≠ 0}) =>
      deform i (p.1, (othersSet i).restrictPreimage (Projectivization.mk' ℂ) p.2)) =
      fun p => Projectivization.mk ℂ (scaleVec i p.1 p.2.1.1)
        (scaleVec_ne_zero i p.1 ((mem_othersSet_mk i _ p.2.1.2).mp p.2.2)) := by
    funext p
    exact deform_mk i p.1 p.2.1.1 p.2.1.2 p.2.2
  rw [this]
  refine continuous_projMk (continuous_pi fun j => ?_) _
  by_cases hj : j = i
  · simp only [scaleVec, hj, if_true]
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  · simp only [scaleVec, hj, if_false]
    exact (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))

theorem ballComplement_subset_others (i : Fin 3) : (projectiveBall i (1/2))ᶜ ⊆ othersSet i := by
  intro p hp
  by_contra h
  apply hp
  rw [← projMk_rep p, mem_projectiveBall_iff]
  simp only [othersSet, Set.mem_ofPred_eq, OthersNZ, not_or, not_not] at h
  have hi : p.rep i ≠ 0 := by
    intro h0
    apply p.rep_nonzero
    funext j
    fin_cases i <;> fin_cases j <;> simp_all
  have : 0 < ‖p.rep i‖ := norm_pos_iff.mpr hi
  refine ⟨?_, ?_⟩
  · rw [h.1, norm_zero]; linarith
  · rw [h.2, norm_zero]; linarith

/-- The line opposite the centre `i`. -/
def oppLine (i : Fin 3) : Set (CP 2) := {p | p.rep i = 0}

theorem mem_oppLine_mk (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ oppLine i ↔ v i = 0 :=
  rep_projMk_eq_zero_iff hv i

theorem oppLine_subset (i : Fin 3) : oppLine i ⊆ (projectiveBall i (1/2))ᶜ := by
  intro p hp hb
  rw [← projMk_rep p, mem_projectiveBall_iff] at hb
  have h0 : p.rep i = 0 := hp
  have := hb.1
  rw [h0, norm_zero] at this
  linarith [norm_nonneg (p.rep (i+1))]

theorem deform_mem (i : Fin 3) (t : unitInterval) (p : CP 2) (hp : p ∈ (projectiveBall i (1/2))ᶜ) :
    deform i (t, ⟨p, ballComplement_subset_others i hp⟩) ∈ (projectiveBall i (1/2))ᶜ := by
  intro hb
  apply hp
  rw [deform, mem_projectiveBall_iff] at hb
  rw [← projMk_rep p, mem_projectiveBall_iff]
  obtain ⟨h1, h2⟩ := hb
  rw [scaleVec_other _ _ _ _ (ne_one i), scaleVec_self, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg t.2.1] at h1
  rw [scaleVec_other _ _ _ _ (ne_two i), scaleVec_self, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg t.2.1] at h2
  have := norm_nonneg (p.rep i); have := t.2.2
  exact ⟨by nlinarith, by nlinarith⟩

theorem deform_zero (i : Fin 3) (p : CP 2) (hp : p ∈ othersSet i) : deform i (0, ⟨p, hp⟩) ∈ oppLine i := by
  rw [deform, mem_oppLine_mk, scaleVec_self]; simp

theorem deform_one (i : Fin 3) (p : CP 2) (hp : p ∈ othersSet i) : deform i (1, ⟨p, hp⟩) = p := by
  rw [deform]
  conv_rhs => rw [← projMk_rep p]
  congr 1
  funext j; simp [scaleVec]

theorem deform_line (i : Fin 3) (t : unitInterval) (p : CP 2) (hp : p ∈ othersSet i) (hl : p ∈ oppLine i) :
    deform i (t, ⟨p, hp⟩) = p := by
  rw [deform]
  conv_rhs => rw [← projMk_rep p]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; rw [scaleVec_self, show p.rep j = 0 from hl, mul_zero]
  · exact scaleVec_other _ _ _ _ hj

/-- The line inclusion into the ball complement is a homotopy equivalence. -/
def oppLineEquiv (i : Fin 3) : oppLine i ≃ₕ ↥((projectiveBall i (1/2))ᶜ : Set (CP 2)) where
  toFun := ⟨fun p => ⟨p.1, oppLine_subset i p.2⟩, continuous_subtype_val.subtype_mk _⟩
  invFun := ⟨fun p => ⟨deform i (0, ⟨p.1, ballComplement_subset_others i p.2⟩),
      deform_zero i _ _⟩, ((continuous_deform i).comp (continuous_const.prodMk
        ((continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (oppLine i)) using 1
    ext p
    exact deform_line i 0 p.1 _ p.2
  right_inv := by
    refine ⟨{ toFun := fun q => ⟨deform i (q.1, ⟨q.2.1, ballComplement_subset_others i q.2.2⟩),
        deform_mem i q.1 q.2.1 q.2.2⟩
              continuous_toFun := ((continuous_deform i).comp (continuous_fst.prodMk
                ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _
              map_zero_left := fun p => rfl
              map_one_left := fun p => Subtype.ext (deform_one i p.1 _) }⟩

end BallComplement

/-! ### The opposite line -/

section OppositeLine

/-- `[u₀ : u₁]` on the line opposite `i`. -/
def lineVec (i : Fin 3) (u : Fin 2 → ℂ) : Fin 3 → ℂ := fun j => if j = i then 0 else if j = i+1 then u 0 else u 1

theorem lineVec_self (i : Fin 3) (u : Fin 2 → ℂ) : lineVec i u i = 0 := by simp [lineVec]
theorem lineVec_one (i : Fin 3) (u : Fin 2 → ℂ) : lineVec i u (i+1) = u 0 := by fin_cases i <;> simp [lineVec]
theorem lineVec_two (i : Fin 3) (u : Fin 2 → ℂ) : lineVec i u (i+2) = u 1 := by fin_cases i <;> simp [lineVec]

theorem lineVec_ne_zero (i : Fin 3) {u : Fin 2 → ℂ} (hu : u ≠ 0) : lineVec i u ≠ 0 := by
  intro h
  apply hu
  funext k; fin_cases k
  · simpa [lineVec_one] using congrFun h (i+1)
  · simpa [lineVec_two] using congrFun h (i+2)

theorem lineVec_smul (i : Fin 3) (c : ℂ) (u : Fin 2 → ℂ) : lineVec i (c • u) = c • lineVec i u := by
  funext j; simp only [lineVec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The line opposite `i` as a map from `ℙ¹`. -/
def lineIncl (i : Fin 3) (p : CP 1) : CP 2 := Projectivization.mk ℂ (lineVec i p.rep) (lineVec_ne_zero i p.rep_nonzero)

theorem lineIncl_mk (i : Fin 3) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    lineIncl i (Projectivization.mk ℂ u hu) = Projectivization.mk ℂ (lineVec i u) (lineVec_ne_zero i hu) := by
  obtain ⟨c, hc, h⟩ := rep_projMk hu
  rw [lineIncl, Projectivization.mk_eq_mk_iff']
  exact ⟨c, by rw [h, lineVec_smul]⟩

theorem continuous_lineIncl (i : Fin 3) : Continuous (lineIncl i) := by
  rw [continuous_CP_iff]
  have : lineIncl i ∘ Projectivization.mk' ℂ = fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
      Projectivization.mk ℂ (lineVec i v.1) (lineVec_ne_zero i v.2) := by
    funext v; exact lineIncl_mk i v.1 v.2
  rw [this]
  refine continuous_projMk (continuous_pi fun j => ?_) _
  simp only [lineVec]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply 0).comp continuous_subtype_val
  · exact (continuous_apply 1).comp continuous_subtype_val

theorem lineIncl_mem (i : Fin 3) (p : CP 1) : lineIncl i p ∈ oppLine i := by
  rw [lineIncl, mem_oppLine_mk, lineVec_self]

theorem lineIncl_injective (i : Fin 3) : Function.Injective (lineIncl i) := by
  intro p q e
  rw [lineIncl, lineIncl, Projectivization.mk_eq_mk_iff'] at e
  obtain ⟨a, ha⟩ := e
  rw [← projMk_rep p, ← projMk_rep q, Projectivization.mk_eq_mk_iff']
  refine ⟨a, funext fun k => ?_⟩
  fin_cases k
  · have := congrFun ha (i+1)
    simpa [lineVec_one] using this
  · have := congrFun ha (i+2)
    simpa [lineVec_two] using this

theorem lineIncl_surj (i : Fin 3) (p : CP 2) (hp : p ∈ oppLine i) : ∃ q, lineIncl i q = p := by
  have h0 : p.rep i = 0 := hp
  have hu : (![p.rep (i+1), p.rep (i+2)] : Fin 2 → ℂ) ≠ 0 := by
    intro e
    apply p.rep_nonzero
    have e1 := congrFun e 0; have e2 := congrFun e 1
    simp at e1 e2
    funext j
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨Projectivization.mk ℂ _ hu, ?_⟩
  rw [lineIncl_mk]
  conv_rhs => rw [← projMk_rep p]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> simp_all [lineVec]

instance compactSpace_oppLine (i : Fin 3) : CompactSpace (oppLine i) := by
  have : oppLine i = Set.range (lineIncl i) := by
    ext p; exact ⟨fun h => lineIncl_surj i p h, by rintro ⟨q, rfl⟩; exact lineIncl_mem i q⟩
  rw [this]
  exact isCompact_iff_compactSpace.mp (isCompact_range (continuous_lineIncl i))

/-- `ℙ¹` onto the line opposite `i`. -/
def oppLineHomeo (i : Fin 3) : CP 1 ≃ₜ oppLine i :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (fun p => ⟨lineIncl i p, lineIncl_mem i p⟩)
      ⟨fun p q e => lineIncl_injective i (congrArg Subtype.val e),
       fun p => by obtain ⟨q, hq⟩ := lineIncl_surj i p.1 p.2; exact ⟨q, Subtype.ext hq⟩⟩)
    ((continuous_lineIncl i).subtype_mk _)

theorem ballComplement_subsingleton (i : Fin 3) (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) :
    Subsingleton (H ((projectiveBall i (1/2))ᶜ : Set (CP 2)) n) := by
  have := SphereHomology.unitSphere_homology_subsingleton 1 n h0 h2
  have : Subsingleton (H (oppLine i) n) :=
    (SingularHomology.homeomorphHomologyEquiv ((oppLineHomeo i).symm.trans projectiveLineSphere) n).injective.subsingleton
  exact (SingularHomology.homotopyEquivHomologyEquiv (oppLineEquiv i) n).symm.injective.subsingleton

/-- `H₄(ℙ²) ≅ H₄(ℙ², ℙ² - Bᵢ)`. -/
def ballTopEquiv (i : Fin 3) : H (CP 2) 4 ≃ₗ[ℤ] HR ((projectiveBall i (1/2))ᶜ : Set (CP 2)) 4 :=
  pairProjectionEquiv _ 3 (ballComplement_subsingleton i 4 (by norm_num) (by norm_num))
    (ballComplement_subsingleton i 3 (by norm_num) (by norm_num))

/-- The local orientation coordinate at the ball `i`. -/
def ballCoordinate (i : Fin 3) : HR ((projectiveBall i (1/2))ᶜ : Set (CP 2)) 4 ≃ₗ[ℤ] ℤ :=
  (ballTopEquiv i).symm.trans planeTopCoordinate

theorem planeTopCoordinate_top : planeTopCoordinate projectiveTopClass = 1 := by
  have := projectiveHomologyCoordinates_top
  rw [projectiveHomologyCoordinates_four] at this
  have h := congrFun this (0 : Fin 1)
  simpa using h

theorem ballCoordinate_top (i : Fin 3) :
    ballCoordinate i (pairProjection _ 4 projectiveTopClass) = 1 := by
  show planeTopCoordinate ((ballTopEquiv i).symm (ballTopEquiv i projectiveTopClass)) = 1
  rw [LinearEquiv.symm_apply_apply, planeTopCoordinate_top]

end OppositeLine

/-! ### Functoriality of relative maps -/

section RelFunctor

theorem relativeComplexMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (A : Set X) (B : Set Y) (C : Set Z) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g B C) :
    relativeComplexMap f A B hf ≫ relativeComplexMap g B C hg = relativeComplexMap (g.comp f) A C (hg.comp hf) := by
  rw [← cancel_epi (cokernel.π _), reassoc_of% (relativeComplexMap_quotient f A B hf),
    relativeComplexMap_quotient, relativeComplexMap_quotient, ← Category.assoc, singularChainMap_comp]

theorem relativeMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (A : Set X) (B : Set Y) (C : Set Z) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g B C) (h : Set.MapsTo (g.comp f) A C) (n : ℕ) (a : HR A n) :
    relativeMap g B C hg n (relativeMap f A B hf n a) = relativeMap (g.comp f) A C h n a := by
  rw [show relativeMap g B C hg n (relativeMap f A B hf n a) =
    (HomologicalComplex.homologyMap (relativeComplexMap f A B hf ≫ relativeComplexMap g B C hg) n).hom a by
      rw [HomologicalComplex.homologyMap_comp]; rfl, relativeComplexMap_comp]

theorem relativeMap_projection {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) (n : ℕ) (y : H X n) :
    relativeMap (ContinuousMap.id X) A B h n (pairProjection A n y) = pairProjection B n y := by
  have hc : cokernel.π (SingularChains.singularChainMap (inclusion A)) ≫ relativeComplexMap (ContinuousMap.id X) A B h =
      cokernel.π (SingularChains.singularChainMap (inclusion B)) := by
    rw [relativeComplexMap_quotient (ContinuousMap.id X) A B h, singularChainMap_id, Category.id_comp]
  rw [show relativeMap (ContinuousMap.id X) A B h n (pairProjection A n y) =
    (HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap (inclusion A)) ≫
      relativeComplexMap (ContinuousMap.id X) A B h) n).hom y by
      rw [HomologicalComplex.homologyMap_comp]; rfl, hc]
  rfl

theorem relative_univ_subsingleton {Y : Type} [TopologicalSpace Y] (n : ℕ) :
    Subsingleton (HR (Set.univ : Set Y) n) := by
  have := relativeHomology_subsingleton_of_univ (X := Y) n
  exact (homologyEquivOfIso (relativeComplexIso (Set.univ : Set Y)) n).injective.subsingleton

/-- A map of pairs landing in the target subset is zero on relative homology. -/
theorem relativeMap_eq_zero_of_subset {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (hB : ∀ x, f x ∈ B) (n : ℕ) (a : HR A n) :
    relativeMap f A B h n a = 0 := by
  let g : C(X, B) := ⟨fun x => ⟨f x, hB x⟩, f.continuous.subtype_mk _⟩
  have hg : Set.MapsTo g A Set.univ := fun _ _ => trivial
  have hi : Set.MapsTo (inclusion B) Set.univ B := fun x _ => x.2
  have := relativeMap_comp_apply g (inclusion B) A Set.univ B hg hi h n a
  rw [show relativeMap f A B h n a = relativeMap ((inclusion B).comp g) A B h n a from rfl, ← this]
  have := relative_univ_subsingleton (Y := B) n
  rw [Subsingleton.elim (relativeMap g A Set.univ hg n a) 0, map_zero]

end RelFunctor

/-! ### The relative homology of the exterior -/

section Exterior

theorem cellMap_mapsTo : Set.MapsTo cellMap cubes3Boundary (projectiveExterior (1/2)) := fun q hq => by
  rw [← cellMap_preimage] at hq; exact hq

/-- `H_n(three cubes, boundaries) ≅ H_n(ℙ², A)`. -/
def cellEquiv (n : ℕ) : HR cubes3Boundary n ≃ₗ[ℤ] HR (projectiveExterior (1/2)) n :=
  LinearEquiv.ofBijective _ (relativeMap_bijective_of_cell cellMap _ _ cubes3Boundary_goodPair exterior_goodPair
    cellMap_preimage cellMap_cover cellMap_inj cellMap_mapsTo n)

theorem exteriorRel_subsingleton (n : ℕ) (hn : n ≠ 4) : Subsingleton (HR (projectiveExterior (1/2)) n) :=
  have := cubes3Rel_subsingleton n hn
  (cellEquiv n).symm.injective.subsingleton

theorem exterior_subset_ball (i : Fin 3) : projectiveExterior (1/2) ⊆ (projectiveBall i (1/2))ᶜ :=
  fun p hp => (mem_projectiveExterior_iff p).mp hp i

/-- The restriction to the ball `i`. -/
def restrictBall (i : Fin 3) : HR (projectiveExterior (1/2)) 4 →ₗ[ℤ] HR ((projectiveBall i (1/2))ᶜ : Set (CP 2)) 4 :=
  relativeMap (ContinuousMap.id _) _ _ (exterior_subset_ball i) 4

theorem ballMap_mapsTo (i : Fin 3) : Set.MapsTo (ballMap i) (Cube.boundary (Fin 4)) (projectiveExterior (1/2)) :=
  fun x hx => (ballMap_mem_exterior_iff i x).mpr hx

theorem ballMap_mapsTo' (i : Fin 3) : Set.MapsTo (ballMap i) (Cube.boundary (Fin 4)) (projectiveBall i (1/2))ᶜ :=
  fun x hx => by rw [← ballMap_preimage] at hx; exact hx

/-- The cell of the ball `i`. -/
def ballCell (i : Fin 3) : HR (Cube.boundary (Fin 4)) 4 →ₗ[ℤ] HR (projectiveExterior (1/2)) 4 :=
  relativeMap (ballMap i) _ _ (ballMap_mapsTo i) 4

/-- The cell of the ball `i` relative to the complement of the ball. -/
def ballCellEquiv (i : Fin 3) : HR (Cube.boundary (Fin 4)) 4 ≃ₗ[ℤ] HR ((projectiveBall i (1/2))ᶜ : Set (CP 2)) 4 :=
  LinearEquiv.ofBijective _ (relativeMap_bijective_of_cell (ballMap i) _ _ (cubeBoundary_goodPair (n := 3))
    (ballComplement_goodPair i) (ballMap_preimage i) (ballMap_cover' i) (ballMap_inj' i) (ballMap_mapsTo' i) 4)

theorem restrict_ballCell_self (i : Fin 3) (y : HR (Cube.boundary (Fin 4)) 4) :
    restrictBall i (ballCell i y) = ballCellEquiv i y :=
  (relativeMap_comp_apply (ballMap i) (ContinuousMap.id _) _ _ _ (ballMap_mapsTo i)
    (exterior_subset_ball i) (ballMap_mapsTo' i) 4 y).trans rfl

theorem restrict_ballCell_ne (i j : Fin 3) (h : i ≠ j) (y : HR (Cube.boundary (Fin 4)) 4) :
    restrictBall j (ballCell i y) = 0 :=
  (relativeMap_comp_apply (ballMap i) (ContinuousMap.id _) _ _ _ (ballMap_mapsTo i)
    (exterior_subset_ball j) (fun _ hx => exterior_subset_ball j (ballMap_mapsTo i hx)) 4 y).trans
    (relativeMap_eq_zero_of_subset _ _ _ _ (fun x => ballMap_not_mem_ball i j h x) 4 y)

/-- The three local coordinates. -/
def exteriorCoords : HR (projectiveExterior (1/2)) 4 →+ (Fin 3 → ℤ) where
  toFun x i := ballCoordinate i (restrictBall i x)
  map_zero' := by
    funext i
    show ballCoordinate i (restrictBall i 0) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    funext i
    show ballCoordinate i (restrictBall i (x + y)) = ballCoordinate i (restrictBall i x) + ballCoordinate i (restrictBall i y)
    rw [map_add, map_add]

theorem exteriorCoords_surjective : Function.Surjective exteriorCoords := by
  intro f
  refine ⟨∑ i, ballCell i ((ballCellEquiv i).symm ((ballCoordinate i).symm (f i))), ?_⟩
  funext j
  show ballCoordinate j (restrictBall j _) = f j
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => restrict_ballCell_ne i j hij _) (by simp),
    restrict_ballCell_self, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- `H₄(ℙ², A) ≅ ℤ³` abstractly. -/
def exteriorRelTop : HR (projectiveExterior (1/2)) 4 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (cellEquiv 4).symm.trans cubes3RelTop

set_option maxRecDepth 10000 in
theorem exteriorCoords_bijective : Function.Bijective exteriorCoords := by
  refine ⟨?_, exteriorCoords_surjective⟩
  let T : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) :=
    (exteriorCoords.comp (exteriorRelTop.symm.toAddEquiv : (Fin 3 → ℤ) →+ _)).toIntLinearMap
  have key : ∀ z, T (exteriorRelTop z) = exteriorCoords z := fun z => by
    simp only [T, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_comp, Function.comp_apply]
    congr 1
    exact exteriorRelTop.symm_apply_apply z
  have hT : Function.Surjective T := fun v => by
    obtain ⟨x, rfl⟩ := exteriorCoords_surjective v
    exact ⟨exteriorRelTop x, key x⟩
  have hTi := OrzechProperty.injective_of_surjective_endomorphism T hT
  intro x y e
  apply exteriorRelTop.injective
  apply hTi
  rw [key, key]; exact e

theorem exteriorCoords_top :
    exteriorCoords (pairProjection _ 4 projectiveTopClass) = ![1, 1, 1] := by
  funext i
  show ballCoordinate i (restrictBall i _) = _
  rw [restrictBall, relativeMap_projection, ballCoordinate_top]
  fin_cases i <;> rfl

end Exterior

set_option maxRecDepth 10000 in
def excisionBallCoordinates : HR (projectiveExterior exteriorRadius.1) 4 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  intLinearEquiv (AddEquiv.ofBijective exteriorCoords exteriorCoords_bijective)
set_option maxRecDepth 10000 in
theorem excisionBallOrientation :
  excisionBallCoordinates
    ((HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap
      (inclusion (projectiveExterior exteriorRadius.1)))) 4).hom projectiveTopClass) = ![1,1,1] := by
  exact exteriorCoords_top
theorem excisionBall_other_degrees (n : ℕ) (hn : n≠4) : Subsingleton (HR (projectiveExterior exteriorRadius.1) n) :=
  exteriorRel_subsingleton n hn

section ExteriorHomology

/-- The exterior of radius `1/2`. -/
abbrev Aext : Set (CP 2) := projectiveExterior (1/2)

/-- The local coordinates as a linear equivalence. -/
def exteriorCoordEquiv : HR Aext 4 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (AddEquiv.ofBijective exteriorCoords exteriorCoords_bijective).toIntLinearEquiv

theorem exteriorCoordEquiv_apply (x : HR Aext 4) : exteriorCoordEquiv x = exteriorCoords x := rfl

theorem top_generates (y : H (CP 2) 4) : y = planeTopCoordinate y • projectiveTopClass := by
  apply planeTopCoordinate.injective
  rw [map_zsmul, planeTopCoordinate_top, smul_eq_mul, mul_one]

theorem exterior_projection_injective : Function.Injective (pairProjection Aext 4) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h1 : pairProjection Aext 4 y = planeTopCoordinate y • pairProjection Aext 4 projectiveTopClass := by
    conv_lhs => rw [top_generates y]
    exact map_zsmul _ _ _
  have h2 : exteriorCoords (pairProjection Aext 4 y) = planeTopCoordinate y • (![1, 1, 1] : Fin 3 → ℤ) := by
    rw [h1, map_zsmul, exteriorCoords_top]
  rw [hy, map_zero] at h2
  have h0 := congrFun h2 0
  simp at h0
  rw [top_generates y, ← h0, zero_zsmul]

theorem exterior_boundary_surjective : Function.Surjective (relativeBoundary Aext 3) := by
  have hS := relativeSequence_shortExact Aext
  rw [← LinearMap.range_eq_top]
  show LinearMap.range (connectingMap hS 3) = ⊤
  rw [exact_at_leftHomology hS 3]
  have := plane_subsingleton 3 (by norm_num) (by norm_num) (by norm_num)
  have : Subsingleton ((relativeSequence Aext).X₂.homology 3) := this
  ext a
  simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
  exact Subsingleton.elim _ _

theorem exterior_boundary_ker :
    LinearMap.ker (relativeBoundary Aext 3) = Submodule.span ℤ {pairProjection Aext 4 projectiveTopClass} := by
  have hS := relativeSequence_shortExact Aext
  have e : LinearMap.ker (relativeBoundary Aext 3) = LinearMap.range (pairProjection Aext 4) :=
    (exact_at_rightHomology hS 3).symm
  rw [e]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : pairProjection Aext 4 y = planeTopCoordinate y • pairProjection Aext 4 projectiveTopClass := by
      conv_lhs => rw [top_generates y]
      exact map_zsmul _ _ _
    have hm : pairProjection Aext 4 projectiveTopClass ∈
        Submodule.span ℤ {pairProjection Aext 4 projectiveTopClass} := Submodule.subset_span (Set.mem_singleton _)
    show pairProjection Aext 4 y ∈ _
    rw [h1]
    exact zsmul_mem hm _
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨_, rfl⟩

theorem exterior_ker_map :
    (LinearMap.ker (relativeBoundary Aext 3)).map exteriorCoordEquiv.toLinearMap =
      Submodule.span ℤ {(![1,1,1] : Fin 3 → ℤ)} := by
  rw [exterior_boundary_ker, Submodule.map_span, Set.image_singleton]
  congr 2
  exact exteriorCoords_top

/-- `H₃(A) ≅ ℤ³/ℤ(1,1,1)`. -/
def exteriorThree : H Aext 3 ≃ₗ[ℤ] ((Fin 3 → ℤ) ⧸ Submodule.span ℤ {(![1,1,1] : Fin 3 → ℤ)}) :=
  ((relativeBoundary _ 3).quotKerEquivOfSurjective exterior_boundary_surjective).symm.trans
    (Submodule.Quotient.equiv _ _ exteriorCoordEquiv exterior_ker_map)

theorem exteriorThree_boundary (a : HR Aext 4) :
    exteriorThree (relativeBoundary Aext 3 a) = Submodule.Quotient.mk (exteriorCoords a) := by
  rw [exteriorThree, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end ExteriorHomology

set_option maxRecDepth 10000 in
def exteriorDegreeThreeCoordinates : H (projectiveExterior exteriorRadius.1) 3 ≃ₗ[ℤ]
  ((Fin 3 → ℤ) ⧸ Submodule.span ℤ {(![1,1,1] : Fin 3 → ℤ)}) := exteriorThree
set_option maxRecDepth 10000 in
theorem exteriorBoundary_coordinates (a : HR (projectiveExterior exteriorRadius.1) 4) :
  exteriorDegreeThreeCoordinates (relativeBoundary (projectiveExterior exteriorRadius.1) 3 a) =
  Submodule.Quotient.mk (excisionBallCoordinates a) := by
  exact exteriorThree_boundary a

section ExteriorDegrees

/-- `(a, b, c) ↦ (a - c, b - c)`. -/
def diagQuot : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun a := ![a 0 - a 2, a 1 - a 2]
  map_add' a b := by funext k; fin_cases k <;> simp <;> ring
  map_smul' c a := by funext k; fin_cases k <;> simp <;> ring

theorem diagQuot_surjective : Function.Surjective diagQuot := fun b =>
  ⟨![b 0, b 1, 0], by funext k; fin_cases k <;> simp [diagQuot]⟩

theorem diagQuot_ker : LinearMap.ker diagQuot = Submodule.span ℤ {(![1,1,1] : Fin 3 → ℤ)} := by
  ext a
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [diagQuot] at h0 h1
    refine ⟨a 2, ?_⟩
    funext k; fin_cases k <;> simp <;> linarith
  · rintro ⟨k, rfl⟩
    funext j; fin_cases j <;> simp [diagQuot]

/-- `ℤ³/ℤ(1,1,1) ≅ ℤ²`. -/
def diagQuotEquiv : ((Fin 3 → ℤ) ⧸ Submodule.span ℤ {(![1,1,1] : Fin 3 → ℤ)}) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ diagQuot_ker.symm).trans (diagQuot.quotKerEquivOfSurjective diagQuot_surjective)

theorem exteriorAbs_four : Subsingleton (H Aext 4) := by
  refine ⟨fun a b => ?_⟩
  have hz : ∀ y : H Aext 4, y = 0 := fun y => by
    have hp : pairProjection Aext 4 (Hmap (inclusion Aext) 4 y) = 0 := (pair_exact' Aext 4 _).mpr ⟨y, rfl⟩
    have hi : Hmap (inclusion Aext) 4 y = 0 := exterior_projection_injective (hp.trans (map_zero _).symm)
    exact pairInclusion_injective Aext 4 (exteriorRel_subsingleton 5 (by norm_num)) (hi.trans (map_zero _).symm)
  rw [hz a, hz b]

theorem exteriorAbs_high (m : ℕ) : Subsingleton (H Aext (m + 5)) := by
  have := plane_subsingleton (m + 5) (by omega) (by omega) (by omega)
  exact (pairInclusion_injective Aext (m + 5) (exteriorRel_subsingleton _ (by omega))).subsingleton

/-- The homology of the exterior. -/
def exteriorHomologyEquiv (n : ℕ) :
    H Aext n ≃ₗ[ℤ] (Fin (if n=0 ∨ n=2 then 1 else if n=3 then 2 else 0) → ℤ) :=
  match n with
  | 0 => ((pairInclusionEquiv Aext 0 (exteriorRel_subsingleton 1 (by norm_num))
      (exteriorRel_subsingleton 0 (by norm_num))).trans (SingularHomology.connectedHomologyZeroEquiv (CP 2))).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | 1 =>
    haveI : Subsingleton (H Aext 1) := by
      have := plane_subsingleton 1 (by norm_num) (by norm_num) (by norm_num)
      exact (pairInclusionEquiv Aext 1 (exteriorRel_subsingleton 2 (by norm_num))
        (exteriorRel_subsingleton 1 (by norm_num))).injective.subsingleton
    haveI : IsEmpty (Fin (if 1=0 ∨ 1=2 then 1 else if 1=3 then 2 else 0)) := by
      show IsEmpty (Fin 0); infer_instance
    LinearEquiv.ofSubsingleton _ _
  | 2 => ((pairInclusionEquiv Aext 2 (exteriorRel_subsingleton 3 (by norm_num))
      (exteriorRel_subsingleton 2 (by norm_num))).trans planeLineCoordinate).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | 3 => exteriorThree.trans diagQuotEquiv
  | 4 =>
    haveI := exteriorAbs_four
    haveI : IsEmpty (Fin (if 4=0 ∨ 4=2 then 1 else if 4=3 then 2 else 0)) := by
      show IsEmpty (Fin 0); infer_instance
    LinearEquiv.ofSubsingleton _ _
  | m + 5 =>
    haveI := exteriorAbs_high m
    haveI : IsEmpty (Fin (if m+5=0 ∨ m+5=2 then 1 else if m+5=3 then 2 else 0)) := by
      simp only [if_neg (by omega : ¬(m+5=0 ∨ m+5=2)), if_neg (by omega : ¬(m+5=3))]; exact Fin.isEmpty'
    LinearEquiv.ofSubsingleton _ _

end ExteriorDegrees

theorem projectiveExterior_homology : ∃ r : ℝ, 0 < r ∧
  (∀ i j : Fin 3, i ≠ j → Disjoint (projectiveBall i r) (projectiveBall j r)) ∧
  (∀ n, Nonempty (H (projectiveExterior r) n ≃ₗ[ℤ] (Fin (if n=0 ∨ n=2 then 1 else if n=3 then 2 else 0) → ℤ))) :=
  ⟨1/2, by norm_num, projectiveBall_disjoint, fun n => ⟨exteriorHomologyEquiv n⟩⟩

end Geometry.Toric.A2
