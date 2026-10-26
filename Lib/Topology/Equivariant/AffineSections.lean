/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.PartitionOfUnity
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Equivariant affine sections

A representation `R : G → GL(E)` and a cocycle `λ_{gh} = λ_g + R_g λ_h` define the affine action
`α_g v = R_g v + λ_g`.  Over a finite group the average of the cocycle is a fixed point, and
affine maps preserve weighted sums with total weight one.  On a space with precise slices (finite
stabilizers and invariant neighbourhoods disjoint from their other translates) the averages give
locally constant equivariant sections over the saturations of the slices, and a partition of
unity on a paracompact Hausdorff orbit space glues them to a continuous section
`h (g x) = R_g h(x) + λ_g`.  Two such sections are joined by affine interpolation.  Proper actions
of discrete groups on locally compact Hausdorff spaces have precise relatively compact slices.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace EquivariantAffine

open scoped BigOperators

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [Group G]

/-- Over a finite group the average of a cocycle is fixed by the affine action. -/
theorem finite_fixed [Fintype G] (R : G →* (E ≃L[ℝ] E)) (coc : G → E)
    (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) :
    ∀ g, R g ((Fintype.card G : ℝ)⁻¹ • ∑ h : G, coc h) + coc g =
      (Fintype.card G : ℝ)⁻¹ • ∑ h : G, coc h := by
  intro g
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [map_smul, map_sum]
  have h1 : ∑ h : G, coc (g * h) = ∑ h : G, coc h :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have h2 : ∑ h : G, coc (g * h) = ∑ h : G, R g (coc h) + (Fintype.card G : ℝ) • coc g := by
    simp only [hcoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  rw [← h1, h2, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Affine maps preserve weighted sums whose weights sum to one. -/
theorem affine_weighted_sum {ι : Type w} (s : Finset ι) (a : ι → ℝ) (x : ι → E)
    (ha : ∑ i ∈ s, a i = 1) (R : E →L[ℝ] E) (c : E) :
    R (∑ i ∈ s, a i • x i) + c = ∑ i ∈ s, a i • (R (x i) + c) := by
  rw [map_sum]
  simp only [map_smul, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, ha, one_smul]

variable {U : Type w} [TopologicalSpace U] [MulAction G U]

/-- Every point has a finite stabilizer and an open stabilizer-invariant neighbourhood disjoint
from its translates by the other group elements. -/
def PreciseSlices (G : Type v) [Group G] (U : Type w) [TopologicalSpace U] [MulAction G U] :
    Prop :=
  ∀ x : U, Finite (MulAction.stabilizer G x) ∧ ∃ V : Set U,
    IsOpen V ∧ x ∈ V ∧ (∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' V = V) ∧
    ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' V) V

/-- The saturation `G V` of a set. -/
def saturation (V : Set U) : Set U := {x | ∃ g : G, ∃ y ∈ V, g • y = x}

/-- The affine action of a cocycle composes: `α_{g g'} = α_g ∘ α_{g'}`. -/
private theorem affine_mul (R : G →* (E ≃L[ℝ] E)) (coc : G → E)
    (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) (g g' : G) (c : E) :
    R (g * g') c + coc (g * g') = R g (R g' c + coc g') + coc g := by
  rw [hcoc, map_mul, map_add]
  change R g (R g' c) + (coc g + R g (coc g')) = _
  abel

/-- Over a slice with finite stabilizer, the stabilizer average of the cocycle gives a locally
constant equivariant section on the saturation of the slice. -/
theorem local_section [ContinuousConstSMul G U] (x : U) [Fintype (MulAction.stabilizer G x)]
    (V : Set U) (hV : IsOpen V) (hx : x ∈ V)
    (hstab : ∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' V = V)
    (hdis : ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' V) V)
    (R : G →* (E ≃L[ℝ] E)) (coc : G → E) (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) :
    ∃ h : U → E, ContinuousOn h (saturation (G := G) V) ∧
      (∀ g y, y ∈ V → h (g • y) = R g
        ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ •
          ∑ k : MulAction.stabilizer G x, coc k) + coc g) ∧
      ∀ g y, y ∈ saturation (G := G) V → h (g • y) = R g (h y) + coc g := by
  classical
  set c : E := (Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ • ∑ k : MulAction.stabilizer G x, coc k
  have hfix : ∀ k : MulAction.stabilizer G x, R k c + coc k = c :=
    finite_fixed (R.comp (MulAction.stabilizer G x).subtype) (fun k : MulAction.stabilizer G x => coc k) (fun g h => hcoc g h)
  let A : G → E := fun g => R g c + coc g
  have hA : ∀ g g' y y', y ∈ V → y' ∈ V → g • y = g' • y' → A g = A g' := by
    intro g g' y y' hy hy' he
    have hk : (g'⁻¹ * g) • y = y' := by
      rw [mul_smul, he, inv_smul_smul]
    have hkS : g'⁻¹ * g ∈ MulAction.stabilizer G x := by
      by_contra hn
      exact Set.disjoint_left.mp (hdis _ hn) ⟨y, hy, hk⟩ hy'
    have : g = g' * (g'⁻¹ * g) := by group
    change R g c + coc g = R g' c + coc g'
    rw [this, affine_mul R coc hcoc, hfix ⟨_, hkS⟩]
  let h : U → E := fun u => if hu : u ∈ saturation (G := G) V then A hu.choose else 0
  have hh : ∀ g y, y ∈ V → h (g • y) = A g := by
    intro g y hy
    have hu : g • y ∈ saturation (G := G) V := ⟨g, y, hy, rfl⟩
    simp only [h, dif_pos hu]
    obtain ⟨y', hy', he⟩ := hu.choose_spec
    exact hA _ _ _ _ hy' hy he
  refine ⟨h, ?_, fun g y hy => hh g y hy, ?_⟩
  · rintro u ⟨g, y, hy, rfl⟩
    have hopen : IsOpen ((fun z => g • z) '' V) := isOpenMap_smul g V hV
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := A g)).congr
    filter_upwards [hopen.mem_nhds ⟨y, hy, rfl⟩] with z hz
    obtain ⟨y', hy', rfl⟩ := hz
    exact (hh g y' hy').symm
  · rintro g u ⟨g', y, hy, rfl⟩
    rw [← mul_smul, hh _ _ hy, hh _ _ hy]
    exact affine_mul R coc hcoc g g' c

/-- A space with precise slices and a Hausdorff paracompact orbit space carries a continuous
equivariant affine section `h (g x) = R_g h(x) + λ_g`. -/
theorem continuous_section [ContinuousConstSMul G U]
    [T2Space (MulAction.orbitRel.Quotient G U)] [ParacompactSpace (MulAction.orbitRel.Quotient G U)]
    (hs : PreciseSlices G U) (R : G →* (E ≃L[ℝ] E)) (coc : G → E)
    (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) :
    ∃ h : C(U, E), ∀ g x, h (g • x) = R g (h x) + coc g := by
  classical
  let π : U → MulAction.orbitRel.Quotient G U := Quotient.mk (MulAction.orbitRel G U)
  have hπq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := U)
  have hπo : IsOpenMap π := hπq.isOpenMap
  have hπc : Continuous π := hπq.continuous
  have hπg : ∀ (g : G) u, π (g • u) = π u := fun g u =>
    Quotient.sound (s := MulAction.orbitRel G U) ⟨g, rfl⟩
  choose hfin V hVo hxV hstab hdis using hs
  have hloc : ∀ x, ∃ h : U → E, ContinuousOn h (saturation (G := G) (V x)) ∧
      ∀ g y, y ∈ saturation (G := G) (V x) → h (g • y) = R g (h y) + coc g := fun x => by
    haveI := Fintype.ofFinite (MulAction.stabilizer G x)
    obtain ⟨h, h1, -, h3⟩ := local_section x (V x) (hVo x) (hxV x) (hstab x) (hdis x) R coc hcoc
    exact ⟨h, h1, h3⟩
  choose hl hlc hle using hloc
  let W : U → Set (MulAction.orbitRel.Quotient G U) := fun x => π '' V x
  have hWo : ∀ x, IsOpen (W x) := fun x => hπo _ (hVo x)
  have hsat : ∀ x, π ⁻¹' W x = saturation (G := G) (V x) := by
    intro x
    ext u
    constructor
    · rintro ⟨y, hy, hyu⟩
      obtain ⟨g, hg⟩ := Quotient.exact (s := MulAction.orbitRel G U) hyu
      exact ⟨g⁻¹, y, hy, by rw [← hg, inv_smul_smul]⟩
    · rintro ⟨g, y, hy, rfl⟩
      exact ⟨y, hy, (hπg g y).symm⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo (fun q _ => by
    obtain ⟨u, rfl⟩ := hπq.surjective q
    exact Set.mem_iUnion.mpr ⟨u, u, hxV u, rfl⟩)
  let ρU : PartitionOfUnity U U Set.univ :=
    { toFun := fun i => (ρ i).comp ⟨π, hπc⟩
      locallyFinite' := ρ.locallyFinite.preimage_continuous hπc
      nonneg' := fun i u => ρ.nonneg i (π u)
      sum_eq_one' := fun u _ => ρ.sum_eq_one (Set.mem_univ _)
      sum_le_one' := fun u => ρ.sum_le_one (π u) }
  have hρU : ∀ i u, ρU i u = ρ i (π u) := fun _ _ => rfl
  have hsupp : ∀ i, tsupport (ρU i) ⊆ saturation (G := G) (V i) := by
    intro i
    rw [← hsat]
    exact (tsupport_comp_subset_preimage (ρ i) hπc).trans (Set.preimage_mono (hρ i))
  have hsatopen : ∀ i, IsOpen (saturation (G := G) (V i)) := fun i => by
    rw [← hsat]; exact (hWo i).preimage hπc
  let h : U → E := fun u => ∑ᶠ i, ρU i u • hl i u
  have hcont : Continuous h := ρU.continuous_finsum_smul fun i u hu =>
    (hlc i).continuousAt ((hsatopen i).mem_nhds (hsupp i hu))
  refine ⟨⟨h, hcont⟩, fun g u => ?_⟩
  change ∑ᶠ i, ρU i (g • u) • hl i (g • u) = R g (∑ᶠ i, ρU i u • hl i u) + coc g
  have hterm : ∀ i, ρU i (g • u) • hl i (g • u) = ρU i u • (R g (hl i u) + coc g) := by
    intro i
    rw [hρU, hπg, ← hρU]
    by_cases h0 : ρU i u = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [hle i g u (hsupp i (subset_tsupport _ h0))]
  simp only [hterm]
  set t := (ρU.locallyFinite.point_finite u).toFinset
  have ht : ∀ (X : U → E), Function.support (fun i => ρU i u • X i) ⊆ (t : Set U) := by
    intro X i hi
    simp only [t, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    exact hi (by simp only [h0, zero_smul])
  have hone : ∑ i ∈ t, ρU i u = 1 := by
    rw [← finsum_eq_sum_of_support_subset (fun i => ρU i u) (by
      intro i hi
      simpa [t] using hi)]
    exact ρU.sum_eq_one (Set.mem_univ u)
  rw [finsum_eq_sum_of_support_subset _ (ht _), finsum_eq_sum_of_support_subset _ (ht _)]
  exact (affine_weighted_sum t (fun i => ρU i u) (fun i => hl i u) hone
    (R g : E →L[ℝ] E) (coc g)).symm

/-- Affine interpolation of two equivariant sections is jointly continuous and equivariant. -/
theorem interpolate (R : G →* (E ≃L[ℝ] E)) (coc : G → E) (h₀ h₁ : C(U, E))
    (he₀ : ∀ g x, h₀ (g • x) = R g (h₀ x) + coc g)
    (he₁ : ∀ g x, h₁ (g • x) = R g (h₁ x) + coc g) :
    Continuous (fun z : ℝ × U => (1 - z.1) • h₀ z.2 + z.1 • h₁ z.2) ∧
      ∀ (t : ℝ) g x, (1 - t) • h₀ (g • x) + t • h₁ (g • x) =
        R g ((1 - t) • h₀ x + t • h₁ x) + coc g := by
  refine ⟨((continuous_const.sub continuous_fst).smul (h₀.continuous.comp continuous_snd)).add
    (continuous_fst.smul (h₁.continuous.comp continuous_snd)), fun t g x => ?_⟩
  rw [he₀, he₁, map_add, map_smul, map_smul]
  module

/-- Affine interpolation of two smooth maps is jointly smooth. -/
theorem smooth_interpolation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    (h₀ h₁ : U → E) (h₀s : ContMDiff I (𝓘(ℝ, E)) ∞ h₀) (h₁s : ContMDiff I (𝓘(ℝ, E)) ∞ h₁) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, E)) ∞
      (fun z : ℝ × U => (1 - z.1) • h₀ z.2 + z.1 • h₁ z.2) := by
  intro z
  obtain ⟨c₀, d₀⟩ := contMDiffAt_iff.1 (h₀s z.2)
  obtain ⟨c₁, d₁⟩ := contMDiffAt_iff.1 (h₁s z.2)
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at d₀ d₁
  rw [contMDiffAt_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    extChartAt_prod, PartialEquiv.prod_symm, ModelWithCorners.range_prod,
    extChartAt_model_space_eq_id]
  refine ⟨((continuousAt_const.sub continuousAt_fst).smul (c₀.comp continuousAt_snd)).add
    (continuousAt_fst.smul (c₁.comp continuousAt_snd)), ?_⟩
  set p := (PartialEquiv.refl ℝ).prod (extChartAt I z.2) z
  have hs : MapsTo Prod.snd (range (𝓘(ℝ, ℝ)) ×ˢ range I) (range I) := fun y hy => hy.2
  have a₀ := d₀.comp p contDiffWithinAt_snd hs
  have a₁ := d₁.comp p contDiffWithinAt_snd hs
  have f₁ : ContDiffWithinAt ℝ ∞ (fun y : ℝ × F => y.1) (range (𝓘(ℝ, ℝ)) ×ˢ range I) p :=
    contDiffWithinAt_fst
  exact ((contDiffWithinAt_const.sub f₁).smul a₀).add (f₁.smul a₁)

open Pointwise in
/-- A proper action of a discrete group on a locally compact Hausdorff space has finite
stabilizers and arbitrarily small relatively compact precise slices. -/
theorem proper_slices [TopologicalSpace G] [DiscreteTopology G]
    [ContinuousSMul G U] [ProperSMul G U] [T2Space U] [LocallyCompactSpace U]
    (x : U) (W : Set U) (hW : W ∈ 𝓝 x) :
    Finite (MulAction.stabilizer G x) ∧ ∃ V : Set U,
      IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsCompact (closure V) ∧
      (∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' V = V) ∧
      ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' V) V := by
  classical
  obtain ⟨K, hKx, hKW, hK⟩ := local_compact_nhds hW
  set F : Set G := {g | (g • K ∩ K).Nonempty}
  have hF : F.Finite := (ProperSMul.isCompact_setOfPred_inter_nonempty hK hK).finite_of_discrete
  have hxK : x ∈ K := mem_of_mem_nhds hKx
  have hstabF : (MulAction.stabilizer G x : Set G) ⊆ F := by
    intro k hk
    have hk' : k • x = x := hk
    exact ⟨x, hk' ▸ Set.smul_mem_smul_set hxK, hxK⟩
  have hfin : (MulAction.stabilizer G x : Set G).Finite := hF.subset hstabF
  haveI : Finite (MulAction.stabilizer G x) := hfin.to_subtype
  refine ⟨inferInstance, ?_⟩
  -- separating neighbourhoods for the finitely many non-stabilizing elements of F
  have hsep : ∀ g : G, g ∉ MulAction.stabilizer G x → ∃ N : Set U, IsOpen N ∧ x ∈ N ∧
      Disjoint ((fun y => g • y) '' N) N := by
    intro g hg
    have hne : g • x ≠ x := hg
    obtain ⟨A, B, hA, hB, hxA, hgxB, hAB⟩ := t2_separation hne.symm
    refine ⟨A ∩ (fun y => g • y) ⁻¹' B, hA.inter (hB.preimage (continuous_const_smul g)),
      ⟨hxA, hgxB⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact Set.disjoint_left.mp hAB hy'.1 hy.2
  choose! N hNo hxN hNd using hsep
  set F' : Set G := F \ (MulAction.stabilizer G x : Set G)
  have hF' : F'.Finite := hF.subset Set.diff_subset
  set V₀ : Set U := interior K ∩ ⋂ g ∈ F', N g
  have hV₀o : IsOpen V₀ := isOpen_interior.inter
    (hF'.isOpen_biInter fun g hg => hNo g hg.2)
  have hxV₀ : x ∈ V₀ := ⟨mem_interior_iff_mem_nhds.mpr hKx,
    Set.mem_iInter₂.mpr fun g hg => hxN g hg.2⟩
  set V : Set U := ⋂ h : MulAction.stabilizer G x, (fun y => ((h : G))⁻¹ • y) ⁻¹' V₀
  have hVo : IsOpen V := isOpen_iInter_of_finite fun h =>
    hV₀o.preimage (continuous_const_smul _)
  have hxV : x ∈ V := Set.mem_iInter.mpr fun h => by
    have hh : ((h : G))⁻¹ • x = x := by
      have : (h : G) • x = x := h.2
      rw [inv_smul_eq_iff, this]
    simp only [Set.mem_preimage, hh, hxV₀]
  have hVV₀ : V ⊆ V₀ := fun y hy => by
    have := Set.mem_iInter.mp hy 1
    simpa using this
  have hVK : V ⊆ K := fun y hy => interior_subset (hVV₀ hy).1
  have hKc : IsClosed K := hK.isClosed
  refine ⟨V, hVo, hxV, hVK.trans hKW, hK.of_isClosed_subset isClosed_closure
    (closure_minimal hVK hKc), ?_, ?_⟩
  · have hmem : ∀ k : MulAction.stabilizer G x, ∀ y, y ∈ V → (k : G) • y ∈ V := by
      intro k y hy
      refine Set.mem_iInter.mpr fun h => ?_
      have := Set.mem_iInter.mp hy (k⁻¹ * h)
      simp only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv,
        mul_smul] at this ⊢
      exact this
    intro k
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hmem k z hz
    · intro hy
      refine ⟨((k : G))⁻¹ • y, ?_, smul_inv_smul _ _⟩
      have := hmem k⁻¹ y hy
      simpa using this
  · intro g hg
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hgy
    have hgF : g ∈ F := ⟨g • y, Set.smul_mem_smul_set (hVK hy), hVK hgy⟩
    have hgF' : g ∈ F' := ⟨hgF, hg⟩
    have hyN : y ∈ N g := Set.mem_iInter₂.mp (hVV₀ hy).2 g hgF'
    have hgyN : g • y ∈ N g := Set.mem_iInter₂.mp (hVV₀ hgy).2 g hgF'
    exact Set.disjoint_left.mp (hNd g hg) ⟨y, hyN, rfl⟩ hgyN

/-- The quotient of a Hausdorff space by a continuous action of a finite group is a proper map:
preimages of compact sets are compact. -/
theorem finite_quotient_compact_preimage {K : Type*} [Group K] [Finite K]
    {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction K X] [ContinuousConstSMul K X]
    (S : Set (MulAction.orbitRel.Quotient K X)) (hS : IsCompact S) :
    IsCompact ((Quotient.mk'' : X → MulAction.orbitRel.Quotient K X) ⁻¹' S) := by
  let π : X → MulAction.orbitRel.Quotient K X := Quotient.mk''
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := K) (T := X)
  have hproper : IsProperMap π := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨hq.continuous, fun C hC => ?_, fun y => ?_⟩
    · apply hq.isQuotientMap.isClosed_preimage.mp
      have : π ⁻¹' (π '' C) = ⋃ g : K, (g • ·) '' C :=
        MulAction.quotient_preimage_image_eq_union_mul C
      rw [this]
      exact isClosed_iUnion_of_finite fun g => (Homeomorph.smul g).isClosedMap C hC
    · obtain ⟨x, rfl⟩ := hq.surjective y
      have : π ⁻¹' {π x} = Set.range (fun g : K => g • x) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · intro h
          obtain ⟨g, hg⟩ := Quotient.exact (s := MulAction.orbitRel K X) h
          exact ⟨g, hg⟩
        · rintro ⟨g, rfl⟩
          exact Quotient.sound (s := MulAction.orbitRel K X) ⟨g, rfl⟩
      rw [this]
      exact (Set.finite_range _).isCompact
  exact hproper.isCompact_preimage hS

end EquivariantAffine

end
