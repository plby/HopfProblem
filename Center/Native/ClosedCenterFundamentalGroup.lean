/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Character
import Center.Native.ClosedCenterGluing
import Center.Native.DeckGroupCharacter

/-!
# The fundamental group of the closed center: van Kampen for `X_ℓ = X° ∪ N₀`

`X_ℓ = Glue cuspEnd (collar ∘ s_ℓ⁻¹)` is covered by the two open sets `U = X°` and `V = N₀`
with `U ∩ V = MT(g₀) × (0,1)` (the cusp end), all path connected, so `Lib`'s two-open-cover
van Kampen theorem applies at the base point `cuspEnd ([0,0], 1/2)`:

  `π₁(X_ℓ) = π₁(X°) *_{π₁(MT(g₀) × (0,1))} π₁(N₀)`.

The three groups are known: `π₁(X°) = Γ̃ᵐᵒᵖ` (the deck group, `Center/Native/CuspEndFundamentalGroup.lean`,
unconditional), `π₁(MT(g₀) × (0,1)) = ⟨ã₀, Λ⟩ᵐᵒᵖ` (the cusp subgroup, same module), and `π₁(N₀)` is
the quotient of the latter by the normal closure of `Λ_tor` and the meridian — the receipt of the
paper's Lemma 2.6, the fields `collar_surjective`, `collar_ker` of `CuspData`.  The map
`π₁(U ∩ V) → π₁(U)` is the inclusion `⟨ã₀, Λ⟩ ≤ Γ̃` (naturality of the monodromy identification) and
the map `π₁(U ∩ V) → π₁(V)` is the collar inclusion precomposed with the framing shear `s_ℓ⁻¹`,
which acts on `⟨ã₀, Λ⟩` by `shearConj (-ℓ)`.  Hence `π₁(X_ℓ)` is `Γ̃` modulo the normal closure of
`t_{w̃}`, `t_{δ̃}` and the sheared meridian `t_{ℓγ̃} ã₀` (`relationSubgroup ℓ` of
`Center/Native/DeckGroupCharacter.lean`), and the paper's Proposition 4.2 follows:

* `simplyConnectedSpace_zero` (**P5**): for the source framing the relations kill `Γ̃`
  (`relationSubgroup_zero_eq_top`), so `X_0` is simply connected;
* `ell_eq_zero_of_simplyConnected` (**P6**): the charge character descends to a surjection
  `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|` (`fundamentalGroupCharacter`), so a simply connected member has
  `|12ℓ - 1| = 1`, i.e. `ℓ = 0`.

Both are derived **forward from `p`** in the sense of the paper's §4.1: the only input beyond
the proved topology is the cap receipt of Lemma 2.6.  Everything in this module is proved.
-/

open Topology Set
open FundamentalGroup.VanKampen.Cocone

noncomputable section

namespace Center.Native

/-! ## Opposite-group bookkeeping -/

/-- A homomorphism into a commutative group, precomposed with `unop`. -/
def _root_.MonoidHom.ofOp {M N : Type*} [Monoid M] [CommMonoid N] (f : M →* N) : Mᵐᵒᵖ →* N where
  toFun x := f x.unop
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]

@[simp] theorem _root_.MonoidHom.ofOp_apply {M N : Type*} [Monoid M] [CommMonoid N] (f : M →* N)
    (x : Mᵐᵒᵖ) : f.ofOp x = f x.unop := rfl

/-- The `unop` of a normal subgroup is normal. -/
theorem _root_.Subgroup.unop_normal {G : Type*} [Group G] (H : Subgroup Gᵐᵒᵖ) [hH : H.Normal] :
    H.unop.Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_unop] at hn ⊢
  have := hH.conj_mem _ hn (MulOpposite.op g)⁻¹
  simpa [mul_assoc] using this

/-- A square of continuous maps commuting on the nose gives equal fundamental-group maps. -/
theorem _root_.FundamentalGroup.mapOfEq_mapOfEq_eq {A B B' C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] {f : C(A, B)} {g : C(B, C)}
    {f' : C(A, B')} {g' : C(B', C)} (h : g.comp f = g'.comp f') {a : A} {b : B} {b' : B'} {c : C}
    (hf : f a = b) (hg : g b = c) (hf' : f' a = b') (hg' : g' b' = c) (γ : FundamentalGroup A a) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf γ) =
      FundamentalGroup.mapOfEq g' hg' (FundamentalGroup.mapOfEq f' hf' γ) := by
  rw [FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
  exact FundamentalGroup.mapOfEq_congr h _ _ γ

theorem _root_.FundamentalGroup.map_eq_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (γ : FundamentalGroup X x) :
    FundamentalGroup.map f x γ = FundamentalGroup.mapOfEq f rfl γ := by
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]; rfl

theorem _root_.Path.Homotopic.Quotient.map_id' {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path.Homotopic.Quotient x y) : γ.map (ContinuousMap.id X) = γ := by
  induction γ using Quotient.inductionOn with
  | _ p => exact congrArg Path.Homotopic.Quotient.mk (Path.map_id p)

theorem _root_.FundamentalGroup.mapOfEq_id {X : Type*} [TopologicalSpace X] (x : X)
    (h : ContinuousMap.id X x = x) (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) h γ = γ := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).trans (Path.Homotopic.Quotient.map_id' _)

/-- Transport along a homeomorphism and back. -/
theorem _root_.FundamentalGroup.mapOfEq_symm_mapOfEq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) (hyx : h.symm y = x)
    (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (⟨h.symm, h.symm.continuous⟩ : C(Y, X)) hyx
      (FundamentalGroup.mapOfEq (⟨h, h.continuous⟩ : C(X, Y)) hxy γ) = γ := by
  rw [FundamentalGroup.mapOfEq_comp]
  have hid : (⟨h.symm, h.symm.continuous⟩ : C(Y, X)).comp ⟨h, h.continuous⟩ = ContinuousMap.id X := by
    ext z; exact h.symm_apply_apply z
  exact (FundamentalGroup.mapOfEq_congr hid (x := x) (y := x) _ rfl γ).trans
    (FundamentalGroup.mapOfEq_id x rfl γ)

/-- `mapOfEq` of a homeomorphism is surjective. -/
theorem _root_.FundamentalGroup.mapOfEq_homeomorph_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) :
    Function.Surjective (FundamentalGroup.mapOfEq (⟨h, h.continuous⟩ : C(X, Y)) hxy) := by
  intro γ
  obtain ⟨γ', hγ'⟩ := (FundamentalGroup.mulEquivOfHomeomorph h hxy).surjective γ
  exact ⟨γ', by rw [← FundamentalGroup.mulEquivOfHomeomorph_apply]; exact hγ'⟩

namespace CuspData

variable (C : CuspData)

/-- The cusp-cap data of `C`. -/
abbrev cap : CuspCapData := C.toCuspCapData

/-! ## The cover -/

/-- The lift of the base point of the cusp end to `ℍ × ℝ⁴`. -/
abbrev basePointLift : HoroTotal C.R := cuspBasePoint C.R C.R_pos

/-- The base point of the open center: the image of `([0,0], 1/2)` under the cusp end. -/
abbrev openBase : OpenCenter := openCenterMk C.basePointLift.1

theorem cuspEnd_cuspBase : C.cap.cuspEnd cuspBase = C.openBase := by
  show cuspEnd C.R C.R_pos cuspBase = _
  rw [cuspEnd, Function.comp_apply, cuspEndHomeo_symm_cuspBase]
  rfl

/-- The base point of `X_ℓ`: the image of the base point of the cusp end. -/
abbrev basePoint (ℓ : ℤ) : C.cap.Glued ℓ := C.cap.inclusion ℓ C.openBase

theorem shearedCollar_cuspBase (ℓ : ℤ) : C.cap.shearedCollar ℓ cuspBase = C.collar cuspBase := by
  show C.collar ((cuspShearHomeo ℓ).symm cuspBase.1, cuspBase.2) = _
  rw [cuspShearHomeo_symm_apply, cuspShear_cuspBase]

theorem capInclusion_collar_cuspBase (ℓ : ℤ) :
    C.cap.capInclusion ℓ (C.collar cuspBase) = C.basePoint ℓ := by
  rw [← C.shearedCollar_cuspBase ℓ]
  show Glue.inr _ _ _ = C.cap.inclusion ℓ C.openBase
  rw [← Glue.inl_eq_inr, ← C.cuspEnd_cuspBase]; rfl

theorem capInclusion_isOpenEmbedding (ℓ : ℤ) : IsOpenEmbedding (C.cap.capInclusion ℓ) :=
  Glue.isOpenEmbedding_inr C.cap.cuspEnd_isOpenEmbedding (C.cap.shearedCollar_isOpenEmbedding ℓ)

/-- The cusp end inside `X_ℓ`. -/
abbrev overlapMap (ℓ : ℤ) : MappingTorus × Collar → C.cap.Glued ℓ := C.cap.inclusion ℓ ∘ C.cap.cuspEnd

theorem overlapMap_isOpenEmbedding (ℓ : ℤ) : IsOpenEmbedding (C.overlapMap ℓ) :=
  (C.cap.inclusion_isOpenEmbedding ℓ).comp C.cap.cuspEnd_isOpenEmbedding

/-- The overlap of the two charts is the cusp end. -/
theorem range_inclusion_inter_range_capInclusion (ℓ : ℤ) :
    range (C.cap.inclusion ℓ) ∩ range (C.cap.capInclusion ℓ) = range (C.overlapMap ℓ) := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    rcases (Glue.mk_eq_mk_iff C.cap.cuspEnd_isOpenEmbedding.injective
      (C.cap.shearedCollar_isOpenEmbedding ℓ).injective).mp hy with h | ⟨q, hq, _⟩ | ⟨q, hx, _⟩
    · exact absurd h Sum.inr_ne_inl
    · exact absurd hq Sum.inr_ne_inl
    · exact ⟨q, by show C.cap.inclusion ℓ (C.cap.cuspEnd q) = _; rw [← Sum.inl_injective hx]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨C.cap.shearedCollar ℓ q, (Glue.inl_eq_inr _ _ q).symm⟩⟩

instance : PathConnectedSpace C.cap.Cap := C.pathConnectedSpace

instance : PathConnectedSpace MappingTorus :=
  Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'

instance : PathConnectedSpace (MappingTorus × Collar) := inferInstance

/-- **The two-open cover `X_ℓ = X° ∪ N₀`** for van Kampen, based at the cusp end. -/
def cover (ℓ : ℤ) : TwoOpenCover (C.cap.Glued ℓ) where
  U := ⟨range (C.cap.inclusion ℓ), (C.cap.inclusion_isOpenEmbedding ℓ).isOpen_range⟩
  V := ⟨range (C.cap.capInclusion ℓ), (C.capInclusion_isOpenEmbedding ℓ).isOpen_range⟩
  cover := by
    apply eq_univ_of_forall
    intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with x | y
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
  pathConnectedU := isPathConnected_range (C.cap.continuous_inclusion ℓ)
  pathConnectedV := isPathConnected_range (C.cap.continuous_capInclusion ℓ)
  pathConnectedIntersection := by
    show IsPathConnected (range (C.cap.inclusion ℓ) ∩ range (C.cap.capInclusion ℓ))
    rw [C.range_inclusion_inter_range_capInclusion]
    exact isPathConnected_range (C.overlapMap_isOpenEmbedding ℓ).continuous
  base := C.basePoint ℓ
  baseU := ⟨_, rfl⟩
  baseV := ⟨C.collar cuspBase, C.capInclusion_collar_cuspBase ℓ⟩

/-! ## The identifications of the three chart groups -/

/-- `X° ≃ U`. -/
def homeoU (ℓ : ℤ) : OpenCenter ≃ₜ (C.cover ℓ).U :=
  (C.cap.inclusion_isOpenEmbedding ℓ).isEmbedding.toHomeomorph

/-- `N₀ ≃ V`. -/
def homeoV (ℓ : ℤ) : C.Cap ≃ₜ (C.cover ℓ).V :=
  (C.capInclusion_isOpenEmbedding ℓ).isEmbedding.toHomeomorph

/-- `MT(g₀) × (0,1) ≃ U ∩ V`. -/
def homeoO (ℓ : ℤ) : MappingTorus × Collar ≃ₜ (C.cover ℓ).overlap :=
  (C.overlapMap_isOpenEmbedding ℓ).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (C.range_inclusion_inter_range_capInclusion ℓ).symm)

theorem homeoU_apply_coe (ℓ : ℤ) (x : OpenCenter) : (C.homeoU ℓ x : C.cap.Glued ℓ) = C.cap.inclusion ℓ x :=
  rfl

theorem homeoV_apply_coe (ℓ : ℤ) (y : C.Cap) : (C.homeoV ℓ y : C.cap.Glued ℓ) = C.cap.capInclusion ℓ y :=
  rfl

theorem homeoO_apply_coe (ℓ : ℤ) (q : MappingTorus × Collar) :
    (C.homeoO ℓ q : C.cap.Glued ℓ) = C.cap.inclusion ℓ (C.cap.cuspEnd q) := rfl

theorem homeoU_openBase (ℓ : ℤ) : C.homeoU ℓ C.openBase = (C.cover ℓ).baseUPoint := rfl

theorem homeoV_collar_cuspBase (ℓ : ℤ) : C.homeoV ℓ (C.collar cuspBase) = (C.cover ℓ).baseVPoint :=
  Subtype.ext (C.capInclusion_collar_cuspBase ℓ)

theorem homeoO_cuspBase (ℓ : ℤ) : C.homeoO ℓ cuspBase = (C.cover ℓ).baseOverlapPoint :=
  Subtype.ext (by rw [homeoO_apply_coe, C.cuspEnd_cuspBase]; rfl)

/-- The continuous maps of the identifications. -/
abbrev homeoUMap (ℓ : ℤ) : C(OpenCenter, (C.cover ℓ).U) := ⟨C.homeoU ℓ, (C.homeoU ℓ).continuous⟩
abbrev homeoVMap (ℓ : ℤ) : C(C.Cap, (C.cover ℓ).V) := ⟨C.homeoV ℓ, (C.homeoV ℓ).continuous⟩
abbrev homeoOMap (ℓ : ℤ) : C(MappingTorus × Collar, (C.cover ℓ).overlap) :=
  ⟨C.homeoO ℓ, (C.homeoO ℓ).continuous⟩

/-- The cusp end as a continuous map. -/
abbrev cuspEndMap : C(MappingTorus × Collar, OpenCenter) :=
  ⟨C.cap.cuspEnd, C.cap.cuspEnd_isOpenEmbedding.continuous⟩

/-- The collar as a continuous map. -/
abbrev collarMap : C(MappingTorus × Collar, C.Cap) := ⟨C.collar, C.collar_isOpenEmbedding.continuous⟩

/-- The collar inclusion on fundamental groups, `π₁(MT(g₀) × (0,1)) → π₁(N₀)`. -/
abbrev collarHom : FundamentalGroup (MappingTorus × Collar) cuspBase →*
    FundamentalGroup C.Cap (C.collar cuspBase) :=
  FundamentalGroup.map C.collarMap cuspBase

/-- The overlap-to-`U` map is the cusp end. -/
theorem overlapToU_comp_homeoO (ℓ : ℤ) :
    (C.cover ℓ).overlapToU.comp (C.homeoOMap ℓ) = (C.homeoUMap ℓ).comp C.cuspEndMap := by
  ext q; rfl

/-- The overlap-to-`V` map is the collar precomposed with the inverse shear. -/
theorem overlapToV_comp_homeoO (ℓ : ℤ) :
    (C.cover ℓ).overlapToV.comp (C.homeoOMap ℓ) =
      (C.homeoVMap ℓ).comp (C.collarMap.comp (shearMap (-ℓ))) := by
  ext q
  show C.cap.inclusion ℓ (C.cap.cuspEnd q) = C.cap.capInclusion ℓ (C.collar (cuspShear (-ℓ) q.1, q.2))
  exact C.cap.inclusion_cuspEnd ℓ q

/-- The identification `π₁(U) ≃ Γ̃ᵐᵒᵖ`. -/
def equivU (ℓ : ℤ) : (C.cover ℓ).UGroup ≃* DeckGroupᵐᵒᵖ :=
  (FundamentalGroup.mulEquivOfHomeomorph (C.homeoU ℓ).symm
    (by rw [Homeomorph.symm_apply_eq]; rfl)).trans (openCenterFundamentalGroupEquiv C.basePointLift.1)

/-- The identification `π₁(U ∩ V) ≃ ⟨ã₀, Λ⟩ᵐᵒᵖ`. -/
def equivO (ℓ : ℤ) : (C.cover ℓ).OverlapGroup ≃* cuspSubgroupᵐᵒᵖ :=
  (FundamentalGroup.mulEquivOfHomeomorph (C.homeoO ℓ).symm
    (by rw [Homeomorph.symm_apply_eq]; exact (C.homeoO_cuspBase ℓ).symm)).trans (collarGroupEquiv C.R C.R_pos)

/-- The identification `π₁(V) ≃ π₁(N₀)`. -/
def equivV (ℓ : ℤ) : (C.cover ℓ).VGroup ≃* FundamentalGroup C.Cap (C.collar cuspBase) :=
  FundamentalGroup.mulEquivOfHomeomorph (C.homeoV ℓ).symm
    (by rw [Homeomorph.symm_apply_eq]; exact (C.homeoV_collar_cuspBase ℓ).symm)

/-- The map `π₁(U ∩ V) → π₁(U)` is the inclusion `⟨ã₀, Λ⟩ ≤ Γ̃`. -/
theorem equivU_overlapHomU (ℓ : ℤ) (a : (C.cover ℓ).OverlapGroup) :
    C.equivU ℓ ((C.cover ℓ).overlapHomU a) =
      MulOpposite.op (cuspInclusion (C.equivO ℓ a).unop) := by
  obtain ⟨b, rfl⟩ := FundamentalGroup.mapOfEq_homeomorph_surjective (C.homeoO ℓ) (C.homeoO_cuspBase ℓ) a
  simp only [equivU, equivO, MulEquiv.trans_apply, FundamentalGroup.mulEquivOfHomeomorph_apply,
    TwoOpenCover.overlapHomU, collarGroupEquiv]
  rw [FundamentalGroup.mapOfEq_symm_mapOfEq (C.homeoO ℓ) (C.homeoO_cuspBase ℓ)]
  erw [FundamentalGroup.map_eq_mapOfEq]
  rw [FundamentalGroup.mapOfEq_mapOfEq_eq (C.overlapToU_comp_homeoO ℓ) (C.homeoO_cuspBase ℓ) rfl
      (C.cuspEnd_cuspBase) (C.homeoU_openBase ℓ)]
  erw [FundamentalGroup.mapOfEq_symm_mapOfEq (C.homeoU ℓ) (C.homeoU_openBase ℓ)]
  have hsplit : C.cuspEndMap = (cuspEndToOpenMap C.R).comp
      ⟨(cuspEndHomeo C.R C.R_pos).symm, (cuspEndHomeo C.R C.R_pos).symm.continuous⟩ := by
    ext q; rfl
  rw [FundamentalGroup.mapOfEq_congr hsplit _ (by rw [← hsplit]; exact C.cuspEnd_cuspBase),
    openCenterFundamentalGroupEquiv_apply, cuspEndFundamentalGroupEquiv_apply]
  have key := (isQuotientCoveringMap_cuspEndMk C.R).fundamentalGroupToMulOpposite_mapOfEq
    isQuotientCoveringMap_openCenterMk ⟨Subtype.val, continuous_subtype_val⟩ (cuspEndToOpenMap C.R)
    cuspInclusion (fun _ => rfl) (fun _ _ => rfl) ⟨C.basePointLift, rfl⟩ rfl ⟨C.basePointLift.1, rfl⟩ rfl
    (FundamentalGroup.mapOfEq ⟨(cuspEndHomeo C.R C.R_pos).symm, (cuspEndHomeo C.R C.R_pos).symm.continuous⟩
      (cuspEndHomeo_symm_cuspBase C.R C.R_pos) b)
  rw [FundamentalGroup.mapOfEq_comp] at key
  exact key

/-- The identification of the overlap group on the image of the collar group. -/
theorem equivO_mapOfEq_homeoO (ℓ : ℤ) (b : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    C.equivO ℓ (FundamentalGroup.mapOfEq (C.homeoOMap ℓ) (C.homeoO_cuspBase ℓ) b) =
      collarGroupEquiv C.R C.R_pos b := by
  simp only [equivO, MulEquiv.trans_apply, FundamentalGroup.mulEquivOfHomeomorph_apply]
  erw [FundamentalGroup.mapOfEq_symm_mapOfEq (C.homeoO ℓ) (C.homeoO_cuspBase ℓ)]

/-- The map `π₁(U ∩ V) → π₁(V)` is the collar inclusion after the inverse shear `s_ℓ⁻¹`. -/
theorem equivV_overlapHomV (ℓ : ℤ) (b : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    C.equivV ℓ ((C.cover ℓ).overlapHomV (FundamentalGroup.mapOfEq (C.homeoOMap ℓ) (C.homeoO_cuspBase ℓ) b)) =
      C.collarHom (FundamentalGroup.mapOfEq (shearMap (-ℓ)) (shearMap_cuspBase (-ℓ)) b) := by
  simp only [equivV, FundamentalGroup.mulEquivOfHomeomorph_apply, TwoOpenCover.overlapHomV]
  erw [FundamentalGroup.map_eq_mapOfEq]
  rw [FundamentalGroup.mapOfEq_mapOfEq_eq (C.overlapToV_comp_homeoO ℓ) (C.homeoO_cuspBase ℓ) rfl
      (by rw [ContinuousMap.comp_apply, shearMap_cuspBase]; rfl) (C.homeoV_collar_cuspBase ℓ)]
  erw [FundamentalGroup.mapOfEq_symm_mapOfEq (C.homeoV ℓ) (C.homeoV_collar_cuspBase ℓ)]
  rw [collarHom, FundamentalGroup.map_eq_mapOfEq, FundamentalGroup.mapOfEq_comp]

/-- Shearing forth and back is the identity on the collar group. -/
theorem mapOfEq_shearMap_neg_shearMap (ℓ : ℤ) (b : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    FundamentalGroup.mapOfEq (shearMap (-ℓ)) (shearMap_cuspBase (-ℓ))
      (FundamentalGroup.mapOfEq (shearMap ℓ) (shearMap_cuspBase ℓ) b) = b := by
  rw [FundamentalGroup.mapOfEq_comp]
  have hid : (shearMap (-ℓ)).comp (shearMap ℓ) = ContinuousMap.id _ := by
    ext q
    · exact cuspShear_neg_cuspShear ℓ q.1
    · rfl
  exact (FundamentalGroup.mapOfEq_congr hid (x := cuspBase) (y := cuspBase) _ rfl b).trans
    (FundamentalGroup.mapOfEq_id cuspBase rfl b)

/-! ## The characters -/

theorem shearLiftHomeo_neg (ℓ : ℤ) : shearLiftHomeo (-ℓ) = (shearLiftHomeo ℓ)⁻¹ := by
  refine Homeomorph.ext fun p => ?_
  show (p.1, p.2 + shearVector (-ℓ) _) = (p.1, p.2 - shearVector ℓ _)
  rw [shearVector_neg, sub_eq_add_neg]

theorem shearConj_shearConj_neg (ℓ : ℤ) (g : cuspSubgroup) :
    shearConj ℓ (shearConj (-ℓ) g) = g := by
  apply Subtype.ext
  rw [shearConj_coe, shearConj_coe, shearLiftHomeo_neg]
  group

/-- The character on `π₁(U) = Γ̃ᵐᵒᵖ`: the charge character modulo `|p|`. -/
def charU (ℓ : ℤ) : (C.cover ℓ).UGroup →* Multiplicative (ZMod (p ℓ).natAbs) :=
  (deckCharacterMod ℓ).ofOp.comp (C.equivU ℓ).toMonoidHom

theorem charU_surjective (ℓ : ℤ) : Function.Surjective (C.charU ℓ) := by
  intro n
  obtain ⟨d, hd⟩ := deckCharacterMod_surjective ℓ n
  exact ⟨(C.equivU ℓ).symm (MulOpposite.op d), by simp [charU, hd]⟩

/-- The character on `⟨ã₀, Λ⟩` that the cap sees: `χ̄ ∘ incl ∘ shearConj ℓ`; it kills `t_{w̃}`,
`t_{δ̃}` and sends the meridian `ã₀` to `χ̄(t_{ℓγ̃} ã₀) = p ≡ 0`. -/
def cuspCharacter (ℓ : ℤ) : cuspSubgroup →* Multiplicative (ZMod (p ℓ).natAbs) :=
  ((deckCharacterMod ℓ).comp cuspInclusion).comp (shearConj ℓ)

theorem cuspInclusion_shearConj_cTrans (ℓ : ℤ) (l : Fin 4 → ℤ) :
    cuspInclusion (shearConj ℓ (cTrans l)) = dTrans l := by
  rw [cTrans, shearConj_translation]; rfl

theorem cuspInclusion_shearConj_cLift₀ (ℓ : ℤ) :
    cuspInclusion (shearConj ℓ cLift₀) = meridianRelator ℓ := by
  rw [cLift₀, shearConj_liftHomeo₀]; rfl

theorem torusMeridianClosure_le_ker_cuspCharacter (ℓ : ℤ) :
    torusMeridianClosure ≤ (cuspCharacter ℓ).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (rfl | rfl | rfl) <;> simp only [SetLike.mem_coe, MonoidHom.mem_ker, cuspCharacter,
    MonoidHom.comp_apply]
  · rw [cuspInclusion_shearConj_cTrans]
    exact relationSubgroup_le_ker_deckCharacterMod ℓ (dTrans_ew_mem ℓ)
  · rw [cuspInclusion_shearConj_cTrans]
    exact relationSubgroup_le_ker_deckCharacterMod ℓ (dTrans_eδ_mem ℓ)
  · rw [cuspInclusion_shearConj_cLift₀]
    exact relationSubgroup_le_ker_deckCharacterMod ℓ (meridianRelator_mem ℓ)

/-- The character on the collar group. -/
def charO (ℓ : ℤ) : FundamentalGroup (MappingTorus × Collar) cuspBase →* Multiplicative (ZMod (p ℓ).natAbs) :=
  (cuspCharacter ℓ).ofOp.comp (collarGroupEquiv C.R C.R_pos).toMonoidHom

/-- The collar's kernel lies in the character's kernel (Lemma 2.6). -/
theorem collarHom_ker_le_charO_ker (ℓ : ℤ) : C.collarHom.ker ≤ (C.charO ℓ).ker := by
  intro b hb
  rw [MonoidHom.mem_ker] at hb ⊢
  exact torusMeridianClosure_le_ker_cuspCharacter ℓ ((C.collar_ker b).mp hb)

/-- **The character on `π₁(N₀)`**, lifted through the surjective collar inclusion. -/
def charCap (ℓ : ℤ) : FundamentalGroup C.Cap (C.collar cuspBase) →* Multiplicative (ZMod (p ℓ).natAbs) :=
  C.collarHom.liftOfSurjective C.collar_surjective ⟨C.charO ℓ, C.collarHom_ker_le_charO_ker ℓ⟩

theorem charCap_collarHom (ℓ : ℤ) (b : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    C.charCap ℓ (C.collarHom b) = C.charO ℓ b :=
  C.collarHom.liftOfRightInverse_comp_apply _ _ _ b

/-- The character on `π₁(V)`. -/
def charV (ℓ : ℤ) : (C.cover ℓ).VGroup →* Multiplicative (ZMod (p ℓ).natAbs) :=
  (C.charCap ℓ).comp (C.equivV ℓ).toMonoidHom

/-- **The van Kampen cocone condition**: the two characters agree on the overlap. -/
theorem compatible (ℓ : ℤ) : (C.cover ℓ).Compatible (C.charU ℓ) (C.charV ℓ) := by
  ext a
  obtain ⟨b, rfl⟩ := FundamentalGroup.mapOfEq_homeomorph_surjective (C.homeoO ℓ) (C.homeoO_cuspBase ℓ) a
  simp only [MonoidHom.comp_apply, charU, charV, MulEquiv.coe_toMonoidHom]
  rw [C.equivU_overlapHomU, C.equivV_overlapHomV, C.charCap_collarHom, C.equivO_mapOfEq_homeoO]
  simp only [charO, cuspCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.ofOp_apply,
    MulOpposite.unop_op]
  rw [collarGroupEquiv_map_shear, MulOpposite.unop_op, shearConj_shearConj_neg]

/-- **The character `π₁(X_ℓ) → ℤ/|12ℓ - 1|`** (the paper's Proposition 4.2, `π₁(X_ℓ) ↠ coker R_ℓ`). -/
def fundamentalGroupCharacter (ℓ : ℤ) :
    FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) →* Multiplicative (ZMod (p ℓ).natAbs) :=
  (C.cover ℓ).characterLift (C.charU ℓ) (C.charV ℓ) (C.compatible ℓ)

theorem fundamentalGroupCharacter_surjective (ℓ : ℤ) :
    Function.Surjective (C.fundamentalGroupCharacter ℓ) :=
  (C.cover ℓ).characterLift_surjective_of_left _ _ _ (C.charU_surjective ℓ)

instance (ℓ : ℤ) : PathConnectedSpace (C.cap.Glued ℓ) := (C.cover ℓ).pathConnectedSpace

/-- **P6** (the backward Proposition 4.2): a simply connected member has `|12ℓ - 1| = 1`, so
`ℓ = 0`. -/
theorem ell_eq_zero_of_simplyConnected (ℓ : ℤ) (h : SimplyConnectedSpace (C.cap.Glued ℓ)) : ℓ = 0 := by
  have h1 := (FundamentalGroup.simplyConnectedSpace_iff_eq_one (C.basePoint ℓ)).mp h
  have hsub : Subsingleton (FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ)) :=
    ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  have : Subsingleton (Multiplicative (ZMod (p ℓ).natAbs)) :=
    (C.fundamentalGroupCharacter_surjective ℓ).subsingleton
  exact (p_natAbs_eq_one_iff ℓ).mp (ZMod.subsingleton_iff.mp this)

/-! ## The source framing: `X_0` is simply connected -/

/-- The collar relations die in `π₁(X_ℓ)`: for `n` in the torus–meridian closure, the image of
`shearConj ℓ n` under `⟨ã₀, Λ⟩ ≤ Γ̃ = π₁(X°) → π₁(X_ℓ)` is trivial. -/
theorem inclusionHomU_eq_one_of_mem (ℓ : ℤ) (n : cuspSubgroup) (hn : n ∈ torusMeridianClosure) :
    (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op (cuspInclusion (shearConj ℓ n)))) = 1 := by
  set b := (collarGroupEquiv C.R C.R_pos).symm (MulOpposite.op n) with hb_def
  have hb : C.collarHom b = 1 := (C.collar_ker b).mpr (by simp [hb_def, hn])
  set b' := FundamentalGroup.mapOfEq (shearMap ℓ) (shearMap_cuspBase ℓ) b with hb'_def
  have hb' : collarGroupEquiv C.R C.R_pos b' = MulOpposite.op (shearConj ℓ n) := by
    rw [hb'_def, collarGroupEquiv_map_shear, hb_def, MulEquiv.apply_symm_apply, MulOpposite.unop_op]
  set a := FundamentalGroup.mapOfEq (C.homeoOMap ℓ) (C.homeoO_cuspBase ℓ) b' with ha_def
  have ha : C.equivU ℓ ((C.cover ℓ).overlapHomU a) = MulOpposite.op (cuspInclusion (shearConj ℓ n)) := by
    rw [C.equivU_overlapHomU, ha_def, C.equivO_mapOfEq_homeoO, hb', MulOpposite.unop_op]
  rw [← ha, MulEquiv.symm_apply_apply]
  have hcompat := DFunLike.congr_fun (C.cover ℓ).inclusionHom_compatible a
  simp only [MonoidHom.comp_apply] at hcompat
  rw [hcompat]
  have hV : (C.cover ℓ).overlapHomV a =
      (C.equivV ℓ).symm (C.collarHom (FundamentalGroup.mapOfEq (shearMap (-ℓ)) (shearMap_cuspBase (-ℓ)) b')) := by
    rw [ha_def, ← C.equivV_overlapHomV, MulEquiv.symm_apply_apply]
  rw [hV, hb'_def, mapOfEq_shearMap_neg_shearMap, hb, map_one, map_one]

/-- The kernel of `π₁(U) → π₁(X_ℓ)`, pulled back to `Γ̃`. -/
def inclusionKernel (ℓ : ℤ) : Subgroup DeckGroup :=
  (((C.cover ℓ).inclusionHomU.comp (C.equivU ℓ).symm.toMonoidHom).ker).unop

instance (ℓ : ℤ) : (C.inclusionKernel ℓ).Normal := Subgroup.unop_normal _

theorem mem_inclusionKernel (ℓ : ℤ) (d : DeckGroup) :
    d ∈ C.inclusionKernel ℓ ↔ (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op d)) = 1 :=
  Iff.rfl

/-- The cusp relations lie in the kernel. -/
theorem relationSubgroup_le_inclusionKernel (ℓ : ℤ) : relationSubgroup ℓ ≤ C.inclusionKernel ℓ := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, mem_inclusionKernel]
  · rw [← cuspInclusion_shearConj_cTrans ℓ]
    exact C.inclusionHomU_eq_one_of_mem ℓ _ cTrans_ew_mem_torusMeridianClosure
  · rw [← cuspInclusion_shearConj_cTrans ℓ]
    exact C.inclusionHomU_eq_one_of_mem ℓ _ cTrans_eδ_mem_torusMeridianClosure
  · rw [← cuspInclusion_shearConj_cLift₀ ℓ]
    exact C.inclusionHomU_eq_one_of_mem ℓ _ cLift₀_mem_torusMeridianClosure

/-- `π₁(U ∩ V) → π₁(V)` is onto (the collar generates `π₁(N₀)`). -/
theorem overlapHomV_surjective (ℓ : ℤ) : Function.Surjective (C.cover ℓ).overlapHomV := by
  intro v
  obtain ⟨c, hc⟩ := C.collar_surjective ((C.equivV ℓ) v)
  refine ⟨FundamentalGroup.mapOfEq (C.homeoOMap ℓ) (C.homeoO_cuspBase ℓ)
    (FundamentalGroup.mapOfEq (shearMap ℓ) (shearMap_cuspBase ℓ) c), ?_⟩
  apply (C.equivV ℓ).injective
  rw [C.equivV_overlapHomV, mapOfEq_shearMap_neg_shearMap]
  exact hc

/-- **P5** (Proposition 4.2 at `ℓ₀ = 0`): every loop of `X_0` is trivial. -/
theorem fundamentalGroup_zero_eq_one (g : FundamentalGroup (C.cap.Glued 0) (C.basePoint 0)) : g = 1 := by
  obtain ⟨u, rfl⟩ := (C.cover 0).inclusionHomU_surjective_of_overlapHomV_surjective
    (C.overlapHomV_surjective 0) g
  have hu : (C.equivU 0).symm (MulOpposite.op ((C.equivU 0) u).unop) = u := by simp
  rw [← hu]
  have hmem : ((C.equivU 0) u).unop ∈ C.inclusionKernel 0 :=
    C.relationSubgroup_le_inclusionKernel 0 (by rw [relationSubgroup_zero_eq_top]; exact Subgroup.mem_top _)
  exact (C.mem_inclusionKernel 0 _).mp hmem

/-- **P5**: the source member `X_0` is simply connected. -/
theorem simplyConnectedSpace_zero : SimplyConnectedSpace (C.cap.Glued 0) :=
  FundamentalGroup.simplyConnectedSpace_of_eq_one (C.basePoint 0) C.fundamentalGroup_zero_eq_one

end CuspData

end Center.Native
