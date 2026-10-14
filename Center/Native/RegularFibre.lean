/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.RegularLocus
import Center.Native.Placeholders
import Center.Native.ToricCap.CentralFibre

/-!
# The regular fibres of `X_ℓ → ℍ/Γ ∪ {cusp}`

The local trivialisation of `X° → ℍ/Γ` over a free open `U ⊆ ℍ`
(`Center/Native/RegularLocus.lean`) is transported to the toric closed family
`projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` of `Center/Native/Placeholders.lean`: the part of `X_ℓ` over
the open `baseMk '' U ⊆ ℍ/Γ ⊆ S²` lies in `X°` (a cap point projecting to a point of `ℍ/Γ` is
in the collar, `Center/Native/ToricCap/CentralFibre.lean`), so

  `closedLocalTrivHomeo ℓ hU : U × T⁴ ≃ₜ projection ℓ ⁻¹' (baseMk '' U)`

over the base, and the fibre over a regular point `[u]` is `T⁴`
(`regularFibreHomeo ℓ hU u : T⁴ ≃ₜ projection ℓ ⁻¹' {[u]}`).  This is the geometric input of
the stalk formula `(Rᵇ f_* ℤ)_{[u]} ≅ Hᵇ(T⁴; ℤ)` (step (i) of P9, `ITEM-26.md`), together with
the local contractibility of the torus: `ℝ⁴ → T⁴` is a local homeomorphism
(`isLocalHomeomorph_toTorus`), so `T⁴` is strongly locally contractible.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Set
open scoped Pointwise

noncomputable section

namespace Center.Native

/-! ## The torus is locally contractible -/

/-- The cube of side one around a point of `ℝ⁴` maps injectively to the torus. -/
theorem toTorus_injOn_cube (x₀ : E 4) :
    InjOn (toTorus : E 4 → Torus 4) {x | ∀ i, |x i - x₀ i| < 1 / 2} := by
  intro x hx y hy hxy
  obtain ⟨m, hm⟩ := exists_int_of_toTorus_eq hxy
  funext i
  have hmi : x i = y i + (m i : ℝ) := by
    have := congrFun hm i
    simpa only [Pi.add_apply] using this
  have h1 : |(m i : ℝ)| < 1 := by
    calc |(m i : ℝ)| = |(x i - x₀ i) - (y i - x₀ i)| := congrArg abs (by rw [hmi]; ring)
      _ ≤ |x i - x₀ i| + |y i - x₀ i| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hx i) (hy i)
      _ = 1 := by norm_num
  have h2 : m i = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
  rw [hmi, h2, Int.cast_zero, add_zero]

/-- The quotient map `ℝ⁴ → T⁴` is a local homeomorphism. -/
theorem isLocalHomeomorph_toTorus : IsLocalHomeomorph (toTorus : E 4 → Torus 4) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x₀
  have hopen : IsOpen {x : E 4 | ∀ i, |x i - x₀ i| < 1 / 2} := by
    have : {x : E 4 | ∀ i, |x i - x₀ i| < 1 / 2} = ⋂ i, {x : E 4 | |x i - x₀ i| < 1 / 2} := by
      ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
  refine ⟨_, hopen.mem_nhds fun i => by simp, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_toTorus.comp continuous_subtype_val) ?_ (isOpenMap_toTorus.domRestrict hopen)
  intro x y hxy
  exact Subtype.ext (toTorus_injOn_cube x₀ x.2 y.2 hxy)

/-- The torus `T⁴` is strongly locally contractible. -/
instance torus_stronglyLocallyContractibleSpace : StronglyLocallyContractibleSpace (Torus 4) :=
  letI : StronglyLocallyContractibleSpace (E 4) := normedSpaceStronglyLocallyContractible (E 4)
  isLocalHomeomorph_toTorus.stronglyLocallyContractibleSpace_of_surjective toTorus_surjective

/-- The upper half-plane is strongly locally contractible (an open subset of `ℂ`). -/
instance upperHalfPlane_stronglyLocallyContractibleSpace : StronglyLocallyContractibleSpace ℍ :=
  letI : StronglyLocallyContractibleSpace ℂ := normedSpaceStronglyLocallyContractible ℂ
  UpperHalfPlane.isOpenEmbedding_coe.stronglyLocallyContractibleSpace

/-! ## The toric closed family over the regular locus -/

/-- `X_ℓ` is Hausdorff. -/
instance toricClosed_t2Space (ℓ : ℤ) : T2Space (ToricClosed ℓ) :=
  toricCuspCap.glued_t2Space
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness) ℓ

/-- A point of `X_ℓ` projecting to a point of `ℍ/Γ` (not the cusp point) lies in `X°`: a cap
point with such a projection has nonzero height, hence lies in the collar. -/
theorem mem_range_inclusion_of_toricProjection_eq_coe {ℓ : ℤ} {z : ToricClosed ℓ}
    {b : BaseOrbifold} (h : toricProjection ℓ z = (b : CompactBase)) :
    z ∈ range (toricCuspCap.inclusion ℓ) := by
  obtain ⟨w, rfl⟩ := Glue.mk_surjective _ _ z
  rcases w with x | y
  · exact ⟨x, rfl⟩
  · change toricCuspCap.projection ℓ (toricCuspCap.capInclusion ℓ y) = _ at h
    rw [CuspCapData.projection_capInclusion] at h
    change ToricCap.capProjection (1 / 2) _ y = (b : CompactBase) at h
    have hy : y ∉ ToricCap.centralFibre := by
      intro hy
      rw [(ToricCap.capProjection_eq_cuspPoint_iff _ _ y).mpr hy] at h
      exact OnePoint.infty_ne_coe _ h
    rw [ToricCap.centralFibre_eq_compl_range_collar] at hy
    obtain ⟨q, rfl⟩ := not_not.mp hy
    change toricCuspCap.capInclusion ℓ (toricCuspCap.collar q) ∈ _
    rw [CuspCapData.capInclusion_collar]
    exact ⟨_, rfl⟩

variable (ℓ : ℤ) (U : Set ℍ)

/-- The local trivialisation `U × T⁴ → X_ℓ` over a subset `U ⊆ ℍ`, through `X°`. -/
def closedLocalTriv (p : U × Torus 4) : ToricClosed ℓ := toricCuspCap.inclusion ℓ (localTriv U p)

theorem continuous_closedLocalTriv : Continuous (closedLocalTriv ℓ U) :=
  (toricCuspCap.continuous_inclusion ℓ).comp (continuous_localTriv U)

@[simp] theorem toricProjection_closedLocalTriv (p : U × Torus 4) :
    toricProjection ℓ (closedLocalTriv ℓ U p) = (baseMk p.1.1 : CompactBase) := rfl

/-- The image of the local trivialisation is the part of `X_ℓ` over `baseMk '' U`. -/
theorem range_closedLocalTriv :
    range (closedLocalTriv ℓ U) = toricProjection ℓ ⁻¹' ((↑) '' (baseMk '' U)) := by
  ext z
  constructor
  · rintro ⟨⟨u, s⟩, rfl⟩
    exact ⟨baseMk u.1, ⟨u.1, u.2, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨u, hu, rfl⟩, hz⟩
    obtain ⟨x, rfl⟩ := mem_range_inclusion_of_toricProjection_eq_coe hz.symm
    have hx : x ∈ baseProjection ⁻¹' (baseMk '' U) :=
      ⟨u, hu, OnePoint.coe_injective (hz.trans (toricCuspCap.projection_inclusion ℓ x))⟩
    rw [← range_localTriv] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ⟨p, rfl⟩

variable {U}

theorem closedLocalTriv_isOpenEmbedding (hU : IsFreeOpen U) :
    IsOpenEmbedding (closedLocalTriv ℓ U) :=
  (toricCuspCap.inclusion_isOpenEmbedding ℓ).comp (localTriv_isOpenEmbedding hU)

/-- The regular open `baseMk '' U` of the compactified base, for an open `U ⊆ ℍ`. -/
theorem isOpen_coe_image_baseMk_image (hU : IsOpen U) :
    IsOpen ((↑) '' (baseMk '' U) : Set CompactBase) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpenMap_baseMk _ hU)

/-- The local trivialisation `U × T⁴ ≃ₜ projection ℓ ⁻¹' (baseMk '' U)` of `X_ℓ` over a free
open `U`. -/
def closedLocalTrivHomeo (hU : IsFreeOpen U) :
    U × Torus 4 ≃ₜ toricProjection ℓ ⁻¹' ((↑) '' (baseMk '' U)) :=
  ((closedLocalTriv_isOpenEmbedding ℓ hU).toHomeomorph).trans
    (Homeomorph.setCongr (range_closedLocalTriv ℓ U))

@[simp] theorem closedLocalTrivHomeo_apply_val (hU : IsFreeOpen U) (p : U × Torus 4) :
    (closedLocalTrivHomeo ℓ hU p : ToricClosed ℓ) = closedLocalTriv ℓ U p := rfl

/-- The fibre of `projection ℓ` over a regular point `[u]`, `u ∈ U`, is the slice `{u} × T⁴`. -/
theorem closedLocalTriv_image_slice (hU : IsFreeOpen U) (u : U) :
    closedLocalTriv ℓ U '' ({u} ×ˢ univ) = toricProjection ℓ ⁻¹' {(baseMk u.1 : CompactBase)} := by
  ext z
  constructor
  · rintro ⟨⟨v, s⟩, ⟨hv, -⟩, rfl⟩
    obtain rfl : v = u := hv
    rfl
  · intro hz
    have hz' : z ∈ toricProjection ℓ ⁻¹' ((↑) '' (baseMk '' U)) :=
      ⟨baseMk u.1, ⟨u.1, u.2, rfl⟩, hz.symm⟩
    rw [← range_closedLocalTriv] at hz'
    obtain ⟨⟨v, s⟩, rfl⟩ := hz'
    have hv : (baseMk v.1 : CompactBase) = baseMk u.1 := hz
    have hv' : baseMk v.1 = baseMk u.1 := OnePoint.coe_injective hv
    obtain ⟨g, hg⟩ := Quotient.exact hv'
    have hg' : g • u.1 = v.1 := hg
    have hg1 : g = 1 := hU.eq_one_of_smul_mem u.2 (by rw [hg']; exact v.2)
    subst hg1
    rw [one_smul] at hg'
    exact ⟨(v, s), ⟨Subtype.ext hg'.symm, mem_univ _⟩, rfl⟩

/-- The fibre of `projection ℓ` over a regular point `[u]` as the torus `T⁴`: the slice
`x ↦ [(u, x)]`, a continuous bijection from a compact space to a Hausdorff one. -/
def regularFibreHomeo (hU : IsFreeOpen U) (u : U) :
    Torus 4 ≃ₜ toricProjection ℓ ⁻¹' {(baseMk u.1 : CompactBase)} :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => ⟨closedLocalTriv ℓ U (u, x), rfl⟩)
      ⟨fun x y hxy => by
        have := (closedLocalTriv_isOpenEmbedding ℓ hU).injective (congrArg Subtype.val hxy)
        exact (Prod.ext_iff.mp this).2,
       fun z => by
        have hz : (z : ToricClosed ℓ) ∈ closedLocalTriv ℓ U '' ({u} ×ˢ univ) := by
          rw [closedLocalTriv_image_slice ℓ hU u]; exact z.2
        obtain ⟨⟨v, x⟩, ⟨hv, -⟩, hvx⟩ := hz
        obtain rfl : v = u := hv
        exact ⟨x, Subtype.ext hvx⟩⟩)
    ((continuous_closedLocalTriv ℓ U).comp (Continuous.prodMk continuous_const continuous_id)
      |>.subtype_mk _)

@[simp] theorem regularFibreHomeo_apply_val (hU : IsFreeOpen U) (u : U) (x : Torus 4) :
    (regularFibreHomeo ℓ hU u x : ToricClosed ℓ) = closedLocalTriv ℓ U (u, x) := rfl


/-! ## The fibre map at a point and its equivariance -/

/-- The fibre map at `z ∈ ℍ`: `x ↦ [(z, x)]`, the slice of the local trivialisation; independent
of the free open through `z`. -/
def fibreAt (z : ℍ) (x : Torus 4) : ToricClosed ℓ :=
  toricCuspCap.inclusion ℓ (localTriv univ (⟨z, mem_univ z⟩, x))

theorem fibreAt_toTorus (z : ℍ) (x : E 4) :
    fibreAt ℓ z (toTorus x) = toricCuspCap.inclusion ℓ (openCenterMk (z, x)) := by
  unfold fibreAt
  rw [localTriv_toTorus]
  rfl

theorem continuous_fibreAt (z : ℍ) : Continuous (fibreAt ℓ z) :=
  (toricCuspCap.continuous_inclusion ℓ).comp
    ((continuous_localTriv univ).comp (Continuous.prodMk continuous_const continuous_id))

@[simp] theorem toricProjection_fibreAt (z : ℍ) (x : Torus 4) :
    toricProjection ℓ (fibreAt ℓ z x) = (baseMk z : CompactBase) := rfl

theorem closedLocalTriv_eq_fibreAt (p : U × Torus 4) :
    closedLocalTriv ℓ U p = fibreAt ℓ p.1.1 p.2 := by
  obtain ⟨u, x⟩ := p
  obtain ⟨y, rfl⟩ := toTorus_surjective x
  rw [fibreAt_toTorus]
  change toricCuspCap.inclusion ℓ (localTriv U (u, toTorus y)) = _
  rw [localTriv_toTorus]
  rfl

theorem regularFibreHomeo_apply_val' (hU : IsFreeOpen U) (u : U) (x : Torus 4) :
    (regularFibreHomeo ℓ hU u x : ToricClosed ℓ) = fibreAt ℓ u.1 x :=
  closedLocalTriv_eq_fibreAt ℓ (u, x)

/-- **Equivariance of the fibre maps**: the fibre identifications at `z` and at `g • z` differ by
the torus action of `g`, `[(g z, g · x)] = [(z, x)]` — the deck lift of `g` carries `(z, x̃)` to
`(g z, A_g x̃ + c_g)`, and `x̃ ↦ A_g x̃ + c_g` descends to `torusAction g`. -/
theorem fibreAt_smul (g : Γ) (z : ℍ) (x : Torus 4) :
    fibreAt ℓ (g • z) (paperData.torusAction g x) = fibreAt ℓ z x := by
  obtain ⟨y, rfl⟩ := toTorus_surjective x
  obtain ⟨e, c, he⟩ := exists_deck_lift g
  rw [← he.2 y, fibreAt_toTorus, fibreAt_toTorus]
  congr 1
  change paperData.openCenterMk (g • z, _) = paperData.openCenterMk (z, y)
  rw [← paperData.openCenterMk_smul e (z, y), LatticeData.deckGroup_smul_def, he.1]
  rfl

/-- The fibre map at a regular point is injective. -/
theorem fibreAt_injective {z : ℍ} (hz : z ∈ regularLocus) : Function.Injective (fibreAt ℓ z) := by
  obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem hz
  intro x y hxy
  have h : closedLocalTriv ℓ U (⟨z, hzU⟩, x) = closedLocalTriv ℓ U (⟨z, hzU⟩, y) := by
    rw [closedLocalTriv_eq_fibreAt, closedLocalTriv_eq_fibreAt]
    exact hxy
  exact (Prod.ext_iff.mp ((closedLocalTriv_isOpenEmbedding ℓ hU).injective h)).2

end Center.Native

end
