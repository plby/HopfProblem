/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CompactCore
import Center.Native.CuspEnd

/-!
# The regular locus of the base and the local triviality of `X° → ℍ/Γ` over it

The projection `baseProjection : X° → ℍ/Γ` of `Center/Native/BaseProjection.lean` is a locally
trivial `T⁴`-bundle over the **regular locus** — the image of the points of `ℍ` with trivial
stabiliser in `Γ`.  This is step (i) of the left-edge coordinates of placeholder P9
(`Center/reports/native/ITEM-26.md`): the first brick of the stalk formula
`(Rᵇ f_* ℤ)_x ≅ Hᵇ(T⁴; ℤ)` over the regular locus.

* `regularLocus ⊆ ℍ`: the points with trivial stabiliser; **open**, because `Γ` acts properly
  discontinuously (`Center/Native/BaseDiscrete.lean`): a point with trivial stabiliser has a
  neighbourhood whose translates are pairwise disjoint (Mathlib's
  `ProperlyDiscontinuousSMul.exists_nhds_disjoint_image`), and every point of such a
  neighbourhood has trivial stabiliser.
* `IsFreeOpen U`: an open `U ⊆ ℍ` with `gU ∩ U = ∅` for every `g ≠ 1`.  Every point of the
  regular locus has a basis of free open neighbourhoods (`exists_isFreeOpen_subset`).
* `localTriv U : U × T⁴ → X°`, `(u, [x]) ↦ [(u, x)]`: over a free open `U` this is an open
  embedding with image `baseProjection⁻¹(baseMk '' U)`, and `baseProjection ∘ localTriv = baseMk ∘ fst`
  (`localTrivHomeo U hU : U × T⁴ ≃ₜ baseProjection ⁻¹' (baseMk '' U)`).  Injectivity: a deck
  transformation identifying two points of `U × ℝ⁴` lies over some `g ∈ Γ` with `gU ∩ U ≠ ∅`,
  so `g = 1`, and the affine lifts of `1` are the integer translations
  (`Center/Native/DeckGroupStructure.lean`, `Center/Native/DeckGroupProper.lean`); surjectivity
  onto the preimage: every `g ∈ Γ` lifts to the deck group (`Center/Native/CompactCore.lean`).
* The principal `Γ`-cover `ℍ° → B°` over the regular base (`isQuotientCoveringMap_regularMk`):
  `baseMk` restricted to the regular locus is a quotient covering map with group `Γ`.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Set
open scoped Pointwise

noncomputable section

namespace Center.Native

/-! ## The regular locus -/

/-- The regular locus of `ℍ`: the points with trivial stabiliser in `Γ`. -/
def regularLocus : Set ℍ := {z | ∀ g : Γ, g • z = z → g = 1}

theorem mem_regularLocus_iff {z : ℍ} : z ∈ regularLocus ↔ ∀ g : Γ, g • z = z → g = 1 := Iff.rfl

/-- An open subset of `ℍ` is free if its translates by the nontrivial elements of `Γ` are
disjoint from it. -/
structure IsFreeOpen (U : Set ℍ) : Prop where
  isOpen : IsOpen U
  disjoint : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' U) U

namespace IsFreeOpen

variable {U : Set ℍ} (hU : IsFreeOpen U)
include hU

/-- A free open is contained in the regular locus. -/
theorem subset_regularLocus : U ⊆ regularLocus := by
  intro z hz g hg
  by_contra h
  exact (hU.disjoint g h).le_bot ⟨⟨z, hz, hg⟩, hz⟩

/-- Two points of a free open in the same `Γ`-orbit are equal, and the element is trivial. -/
theorem eq_one_of_smul_mem {g : Γ} {z : ℍ} (hz : z ∈ U) (hgz : g • z ∈ U) : g = 1 := by
  by_contra h
  exact (hU.disjoint g h).le_bot ⟨⟨z, hz, rfl⟩, hgz⟩

/-- An open subset of a free open is free. -/
theorem mono {V : Set ℍ} (hV : IsOpen V) (hVU : V ⊆ U) : IsFreeOpen V :=
  ⟨hV, fun g hg => (hU.disjoint g hg).mono (image_mono hVU) hVU⟩

end IsFreeOpen

/-- Every point of the regular locus has a free open neighbourhood. -/
theorem exists_isFreeOpen_mem {z : ℍ} (hz : z ∈ regularLocus) :
    ∃ U, IsFreeOpen U ∧ z ∈ U := by
  obtain ⟨W, hW, hWdisj⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image Γ z
  refine ⟨interior W, ⟨isOpen_interior, fun g hg => ?_⟩, mem_interior_iff_mem_nhds.mpr hW⟩
  have hgz : g • z ≠ z := fun h => hg (hz g h)
  exact (hWdisj g hgz).mono (image_mono interior_subset) interior_subset

/-- Every neighbourhood of a point of the regular locus contains a free open neighbourhood. -/
theorem exists_isFreeOpen_subset {z : ℍ} (hz : z ∈ regularLocus) {W : Set ℍ} (hW : W ∈ 𝓝 z) :
    ∃ U, IsFreeOpen U ∧ z ∈ U ∧ U ⊆ W := by
  obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem hz
  refine ⟨U ∩ interior W, hU.mono (hU.isOpen.inter isOpen_interior) inter_subset_left,
    ⟨hzU, mem_interior_iff_mem_nhds.mpr hW⟩, inter_subset_right.trans interior_subset⟩

/-- The regular locus is open. -/
theorem isOpen_regularLocus : IsOpen regularLocus := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem hz
  exact ⟨U, hU.subset_regularLocus, hU.isOpen, hzU⟩

/-- The regular locus is `Γ`-invariant. -/
theorem smul_mem_regularLocus {z : ℍ} (hz : z ∈ regularLocus) (g : Γ) : g • z ∈ regularLocus := by
  intro h hh
  have : (g⁻¹ * h * g) • z = z := by
    rw [mul_smul, mul_smul, hh, inv_smul_smul]
  have h1 : g⁻¹ * h * g = 1 := hz _ this
  have h2 : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
  rw [h2, h1, mul_one, mul_inv_cancel]

/-- The regular part of the base orbifold, `B° = ℍ°/Γ`. -/
def regularBase : Set BaseOrbifold := baseMk '' regularLocus

theorem isOpen_regularBase : IsOpen regularBase := isOpenMap_baseMk _ isOpen_regularLocus

/-- The regular part of the base is exactly the set of classes of regular points. -/
theorem mem_regularBase_iff {z : ℍ} : baseMk z ∈ regularBase ↔ z ∈ regularLocus := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hwz
    have := smul_mem_regularLocus hw g⁻¹
    rwa [inv_smul_smul] at this
  · exact fun h => ⟨z, h, rfl⟩

/-! ## The principal cover `ℍ° → B°` -/

instance : MulAction Γ regularLocus where
  smul g z := ⟨g • z.1, smul_mem_regularLocus z.2 g⟩
  one_smul z := Subtype.ext (one_smul Γ z.1)
  mul_smul g h z := Subtype.ext (mul_smul g h z.1)

@[simp] theorem regularLocus_smul_val (g : Γ) (z : regularLocus) : ((g • z : regularLocus) : ℍ) = g • (z : ℍ) :=
  rfl

/-- The quotient map `ℍ° → B°`. -/
def regularMk (z : regularLocus) : regularBase := ⟨baseMk z.1, z.1, z.2, rfl⟩

theorem continuous_regularMk : Continuous regularMk :=
  (continuous_baseMk.comp continuous_subtype_val).subtype_mk _

theorem regularMk_surjective : Function.Surjective regularMk := by
  rintro ⟨b, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

theorem regularMk_eq_iff {z w : regularLocus} :
    regularMk z = regularMk w ↔ z ∈ MulAction.orbit Γ w := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact Subtype.ext (baseMk_smul g w.1)

theorem isOpenMap_regularMk : IsOpenMap regularMk := by
  intro V hV
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  have : regularMk '' (Subtype.val ⁻¹' V') =
      Subtype.val ⁻¹' (baseMk '' (V' ∩ regularLocus)) := by
    ext ⟨b, hb⟩
    constructor
    · rintro ⟨⟨z, hz⟩, hzV, h⟩
      exact ⟨z, ⟨hzV, hz⟩, congrArg Subtype.val h⟩
    · rintro ⟨z, ⟨hzV, hz⟩, hzb⟩
      exact ⟨⟨z, hz⟩, hzV, Subtype.ext hzb⟩
  rw [this]
  exact (isOpenMap_baseMk _ (hV'.inter isOpen_regularLocus)).preimage continuous_subtype_val

theorem isQuotientMap_regularMk : IsQuotientMap regularMk :=
  isOpenMap_regularMk.isQuotientMap continuous_regularMk regularMk_surjective

/-- `ℍ° → B°` is a quotient covering map with group `Γ` (a principal `Γ`-cover). -/
theorem isQuotientCoveringMap_regularMk : IsQuotientCoveringMap regularMk Γ where
  __ := isQuotientMap_regularMk
  continuous_const_smul g := (continuous_const_smul g |>.comp continuous_subtype_val).subtype_mk _
  apply_eq_iff_mem_orbit := regularMk_eq_iff
  disjoint z := by
    obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem z.2
    refine ⟨Subtype.val ⁻¹' U, (hU.isOpen.preimage continuous_subtype_val).mem_nhds hzU,
      fun g hg => ?_⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hgw⟩ := hg
    exact hU.eq_one_of_smul_mem hw hgw

/-! ## The local trivialisation over a free open -/

variable (U : Set ℍ)

/-- The parametrisation `U × ℝ⁴ → X°`, `(u, x) ↦ [(u, x)]`. -/
def localParam (p : U × E 4) : OpenCenter := openCenterMk (p.1.1, p.2)

theorem continuous_localParam : Continuous (localParam U) :=
  paperData.continuous_openCenterMk.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The parametrisation is invariant under integer translations of the fibre coordinate. -/
theorem localParam_add_int (u : U) (x : E 4) (l : Fin 4 → ℤ) :
    localParam U (u, x + fun i => (l i : ℝ)) = localParam U (u, x) := by
  show paperData.openCenterMk (u.1, x + fun i => (l i : ℝ)) = paperData.openCenterMk (u.1, x)
  rw [← paperData.openCenterMk_smul ⟨translationHomeo l, paperData.translationHomeo_mem l⟩ (u.1, x)]
  rfl

/-- The local trivialisation `U × T⁴ → X°`, through a chosen lift of the torus coordinate. -/
def localTriv (p : U × Torus 4) : OpenCenter :=
  localParam U (p.1, Classical.choose (toTorus_surjective p.2))

theorem localTriv_toTorus (u : U) (x : E 4) : localTriv U (u, toTorus x) = localParam U (u, x) := by
  unfold localTriv
  have h := Classical.choose_spec (toTorus_surjective (toTorus x))
  obtain ⟨l, hl⟩ := exists_int_of_toTorus_eq h
  rw [hl, localParam_add_int]

/-- The projection `U × ℝ⁴ → U × T⁴`, an open surjection. -/
def torusProjU : U × E 4 → U × Torus 4 := Prod.map id toTorus

theorem localTriv_comp_torusProjU : localTriv U ∘ torusProjU U = localParam U := by
  funext ⟨u, x⟩
  exact localTriv_toTorus U u x

theorem isOpenMap_torusProjU : IsOpenMap (torusProjU U) := IsOpenMap.id.prodMap isOpenMap_toTorus

theorem continuous_torusProjU : Continuous (torusProjU U) :=
  continuous_id.prodMap continuous_toTorus

theorem torusProjU_surjective : Function.Surjective (torusProjU U) :=
  Function.surjective_id.prodMap toTorus_surjective

theorem isQuotientMap_torusProjU : IsQuotientMap (torusProjU U) :=
  (isOpenMap_torusProjU U).isQuotientMap (continuous_torusProjU U) (torusProjU_surjective U)

theorem continuous_localTriv : Continuous (localTriv U) :=
  (isQuotientMap_torusProjU U).continuous_iff.mpr
    (by rw [localTriv_comp_torusProjU]; exact continuous_localParam U)

@[simp] theorem baseProjection_localTriv (p : U × Torus 4) :
    baseProjection (localTriv U p) = baseMk p.1.1 := rfl

theorem baseProjection_localParam (p : U × E 4) :
    baseProjection (localParam U p) = baseMk p.1.1 := rfl

/-- The parametrisation is an open map when `U` is open. -/
theorem isOpenMap_localParam (hU : IsOpen U) : IsOpenMap (localParam U) := by
  have h : localParam U = openCenterMk ∘ (fun p : U × E 4 => (p.1.1, p.2)) := rfl
  rw [h]
  exact paperData.isOpenMap_openCenterMk.comp
    (hU.isOpenEmbedding_subtypeVal.isOpenMap.prodMap IsOpenMap.id)

theorem isOpenMap_localTriv (hU : IsOpen U) : IsOpenMap (localTriv U) := by
  intro V hV
  have : localTriv U '' V = localParam U '' (torusProjU U ⁻¹' V) := by
    rw [← localTriv_comp_torusProjU, image_comp,
      image_preimage_eq _ (torusProjU_surjective U)]
  rw [this]
  exact isOpenMap_localParam U hU _ ((continuous_torusProjU U).isOpen_preimage V hV)

variable {U}

/-- Over a free open, the local trivialisation is injective. -/
theorem localTriv_injective (hU : IsFreeOpen U) : Function.Injective (localTriv U) := by
  rintro ⟨u, s⟩ ⟨v, t⟩ h
  obtain ⟨x, rfl⟩ := toTorus_surjective s
  obtain ⟨y, rfl⟩ := toTorus_surjective t
  rw [localTriv_toTorus, localTriv_toTorus] at h
  obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
  obtain ⟨g, c, hl⟩ := paperData.deckGroup_le_affineLift e.2
  rw [LatticeData.deckGroup_smul_def, hl.1] at he
  have h1 : g • v.1 = u.1 := congrArg Prod.fst he
  have hg : g = 1 := hU.eq_one_of_smul_mem v.2 (h1 ▸ u.2)
  subst hg
  have huv : u = v := Subtype.ext (by rw [← h1, one_smul])
  subst huv
  obtain ⟨m, hm⟩ := paperData.exists_int_of_isAffineLift hl paperData.isAffineLift_one
  have h2 : (paperData.linRepReal 1).mulVec y + c = x := congrArg Prod.snd he
  rw [LatticeData.linRepReal_one, Matrix.one_mulVec, hm, zero_add] at h2
  refine Prod.ext rfl ?_
  rw [← h2]
  show toTorus (y + fun i => (m i : ℝ)) = toTorus y
  rw [show toTorus (y + fun i => (m i : ℝ)) = toTorus y + toTorus fun i => (m i : ℝ) from
    funext fun i => by simp [toTorus], toTorus_intCast, add_zero]

/-- The image of the local trivialisation is the preimage of `baseMk '' U`. -/
theorem range_localTriv : Set.range (localTriv U) = baseProjection ⁻¹' (baseMk '' U) := by
  ext p
  constructor
  · rintro ⟨⟨u, s⟩, rfl⟩
    exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, hp⟩
    induction p using Quotient.inductionOn' with
    | h q =>
    obtain ⟨h, x⟩ := q
    change baseMk u = baseMk h at hp
    obtain ⟨g, hg⟩ := Quotient.exact hp
    -- `g • h = u`; lift `g` to the deck group and move the representative over `u`
    obtain ⟨e, c, he⟩ := exists_deck_lift g
    refine ⟨(⟨u, hu⟩, toTorus ((paperData.linRepReal g).mulVec x + c)), ?_⟩
    rw [localTriv_toTorus]
    change paperData.openCenterMk (u, (paperData.linRepReal g).mulVec x + c) =
      paperData.openCenterMk (h, x)
    rw [← paperData.openCenterMk_smul e (h, x), LatticeData.deckGroup_smul_def, he.1]
    exact congrArg paperData.openCenterMk (Prod.ext (show u = baseAction g h from hg.symm) rfl)

/-- The local trivialisation over an open `U` is an open embedding once it is injective. -/
theorem localTriv_isOpenEmbedding (hU : IsFreeOpen U) : IsOpenEmbedding (localTriv U) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_localTriv U)
    (localTriv_injective hU) (isOpenMap_localTriv U hU.isOpen)

/-- The local trivialisation `U × T⁴ ≃ₜ baseProjection⁻¹(baseMk '' U)` over a free open `U`. -/
def localTrivHomeo (hU : IsFreeOpen U) : U × Torus 4 ≃ₜ baseProjection ⁻¹' (baseMk '' U) :=
  ((localTriv_isOpenEmbedding hU).toHomeomorph).trans
    (Homeomorph.setCongr range_localTriv)

@[simp] theorem localTrivHomeo_apply_val (hU : IsFreeOpen U) (p : U × Torus 4) :
    (localTrivHomeo hU p : OpenCenter) = localTriv U p := rfl

theorem baseProjection_localTrivHomeo (hU : IsFreeOpen U) (p : U × Torus 4) :
    baseProjection (localTrivHomeo hU p : OpenCenter) = baseMk p.1.1 := rfl

/-- The fibre of `baseProjection` over a regular point `baseMk u`, `u ∈ U`, is the slice
`{u} × T⁴` of the trivialisation. -/
theorem localTriv_image_slice (hU : IsFreeOpen U) (u : U) :
    localTriv U '' ({u} ×ˢ univ) = baseProjection ⁻¹' {baseMk u.1} := by
  ext p
  constructor
  · rintro ⟨⟨v, s⟩, ⟨hv, -⟩, rfl⟩
    obtain rfl : v = u := hv
    rfl
  · intro hp
    have hp' : p ∈ baseProjection ⁻¹' (baseMk '' U) := ⟨u.1, u.2, hp.symm⟩
    rw [← range_localTriv] at hp'
    obtain ⟨⟨v, s⟩, rfl⟩ := hp'
    have hv : baseMk v.1 = baseMk u.1 := hp
    obtain ⟨g, hg⟩ := Quotient.exact hv
    have hg' : g • u.1 = v.1 := hg
    have hg1 : g = 1 := hU.eq_one_of_smul_mem u.2 (by rw [hg']; exact v.2)
    subst hg1
    rw [one_smul] at hg'
    exact ⟨(v, s), ⟨Subtype.ext hg'.symm, mem_univ _⟩, rfl⟩

end Center.Native

end
