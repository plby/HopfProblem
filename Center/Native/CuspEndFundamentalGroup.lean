/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Center.Native.CuspEnd
import Center.Native.BaseDiscrete
import Center.Native.OpenCenterFundamentalGroup
import Center.Native.CoveringNaturality
import Lib.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# The fundamental group of the cusp end: `π₁(MT(g₀) × (0,1)) ≅ ⟨ã₀, Λ⟩`

The cusp end `CuspEnd R = (B_R × ℝ⁴)/⟨ã₀, Λ⟩` of `Center/Native/CuspEnd.lean` is the quotient of the
contractible space `B_R × ℝ⁴` (horocyclic coordinates carry it onto `(ℝ⁴ × ℝ) × (0,1)`) by the
cusp subgroup `cuspSubgroup = ⟨ã₀, Λ⟩ ≤ DeckGroup`, which acts freely and properly
discontinuously because the deck group does (`Center/Native/BaseDiscrete.lean`).  Hence the
quotient map is a quotient covering map and Mathlib's monodromy identification gives

  `π₁(CuspEnd R, [p]) ≃* cuspSubgroupᵐᵒᵖ`   (`cuspEndFundamentalGroupEquiv`),

the paper's `π₁(MT(M₀)) = Λ ⋊ ℤ` (Lemma 2.6): the cusp subgroup is the group of affine lifts over
`⟨a₀⟩ ≅ ℤ`, with the lattice translations `Λ` as the lifts of `1` and `ã₀` as the lift of the
meridian `a₀`, and `ã₀ t_λ ã₀⁻¹ = t_{M₀ λ}` (`cuspLift_mul_translation`).

Two naturality statements (`Center/Native/CoveringNaturality.lean`) read the maps out of this
group:

* the inclusion of the cusp end in the open center, `cuspEndToOpen R : CuspEnd R → X°`, induces
  the inclusion `cuspSubgroup ≤ DeckGroup` on fundamental groups under the two monodromy
  identifications (`fundamentalGroupToMulOpposite_cuspEndToOpen`);
* the framing shear `s_ℓ` of `Center/Native/CuspShear.lean`, transported to the cusp end
  (`cuspEndShear ℓ`), lifts to the height-preserving homeomorphism
  `S_ℓ : (z, v) ↦ (z, v + a_ℓ(2 re w))` of `ℍ × ℝ⁴` (`shearLiftHomeo`), which normalises the cusp
  subgroup: `S_ℓ t_λ S_ℓ⁻¹ = t_λ` and `S_ℓ ã₀ S_ℓ⁻¹ = t_{ℓγ̃} ã₀` (the equivariance (2.15) of the
  shear vector), so `(s_ℓ)_*` is the conjugation `shearConj ℓ` on `cuspSubgroupᵐᵒᵖ`
  (`fundamentalGroupToMulOpposite_cuspEndShear`).  **This is where the framing enters the
  fundamental group**: the meridian `ã₀` of the sheared collar is `t_{ℓγ̃} ã₀`.

Everything in this module is proved.
-/

open Matrix UpperHalfPlane Topology

noncomputable section

namespace Center.Native

/-! ## The open-center covering, unconditional -/

/-- The quotient map `ℍ × ℝ⁴ → X°` is a quotient covering map with group `DeckGroup`
(from the discreteness of `Γ` on `ℍ`, `Center/Native/BaseDiscrete.lean`). -/
theorem isQuotientCoveringMap_openCenterMk : IsQuotientCoveringMap openCenterMk DeckGroup :=
  (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness).isQuotientCoveringMap

/-! ## The cusp-end covering -/

instance : ContractibleSpace Collar :=
  (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩

/-- `B_R × ℝ⁴` is contractible (horocyclic coordinates). -/
theorem contractibleSpace_horoTotal (R : ℝ) (hR : 0 < R) : ContractibleSpace (HoroTotal R) :=
  (horoCoord R hR).contractibleSpace

theorem simplyConnectedSpace_horoTotal (R : ℝ) (hR : 0 < R) :
    SimplyConnectedSpace (HoroTotal R) :=
  have := contractibleSpace_horoTotal R hR
  SimplyConnectedSpace.ofContractible _

theorem pathConnectedSpace_horoTotal (R : ℝ) (hR : 0 < R) :
    PathConnectedSpace (HoroTotal R) :=
  have := contractibleSpace_horoTotal R hR
  inferInstance

/-- The cusp subgroup acts on `B_R × ℝ⁴` with disjoint translates of a neighbourhood of every
point, because the deck group does on `ℍ × ℝ⁴`: the quotient map `B_R × ℝ⁴ → CuspEnd R` is a
quotient covering map with group `⟨ã₀, Λ⟩`. -/
theorem isQuotientCoveringMap_cuspEndMk (R : ℝ) :
    IsQuotientCoveringMap (cuspEndMk R) cuspSubgroup where
  __ := (isQuotientMap_quotient_mk' : IsQuotientMap (cuspEndMk R))
  __ := (inferInstance : ContinuousConstSMul cuspSubgroup (HoroTotal R))
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    obtain ⟨U, hU, hdisj⟩ := isQuotientCoveringMap_openCenterMk.disjoint e.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro g hg
    have hne : ((fun p : Total 4 => (⟨(g : Total 4 ≃ₜ Total 4), cuspSubgroup_le_deckGroup g.2⟩ :
        DeckGroup) • p) '' U ∩ U).Nonempty := by
      obtain ⟨q, ⟨r, hr, rfl⟩, hq⟩ := hg
      exact ⟨(g • r).1, ⟨r.1, hr, rfl⟩, hq⟩
    exact Subtype.ext (congrArg (fun x : DeckGroup => (x : Total 4 ≃ₜ Total 4)) (hdisj _ hne))

/-- **`π₁(CuspEnd R) ≅ ⟨ã₀, Λ⟩ᵐᵒᵖ`**: the fundamental group of the cusp end at the image of `p`
is the opposite of the cusp subgroup, by monodromy at `p`. -/
def cuspEndFundamentalGroupEquiv (R : ℝ) (hR : 0 < R) (p : HoroTotal R) :
    FundamentalGroup (CuspEnd R) (cuspEndMk R p) ≃* cuspSubgroupᵐᵒᵖ :=
  have := simplyConnectedSpace_horoTotal R hR
  (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupEquiv ⟨p, rfl⟩

theorem cuspEndFundamentalGroupEquiv_apply (R : ℝ) (hR : 0 < R) (p : HoroTotal R)
    (γ : FundamentalGroup (CuspEnd R) (cuspEndMk R p)) :
    cuspEndFundamentalGroupEquiv R hR p γ =
      (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite ⟨p, rfl⟩ γ := rfl

/-- The fundamental group of the open center at the image of `p`, by monodromy at `p`
(unconditional form of `Center/Native/OpenCenterFundamentalGroup.lean`). -/
def openCenterFundamentalGroupEquiv (p : Total 4) :
    FundamentalGroup OpenCenter (openCenterMk p) ≃* DeckGroupᵐᵒᵖ :=
  isQuotientCoveringMap_openCenterMk.fundamentalGroupEquiv ⟨p, rfl⟩

theorem openCenterFundamentalGroupEquiv_apply (p : Total 4)
    (γ : FundamentalGroup OpenCenter (openCenterMk p)) :
    openCenterFundamentalGroupEquiv p γ =
      isQuotientCoveringMap_openCenterMk.fundamentalGroupToMulOpposite ⟨p, rfl⟩ γ := rfl

/-! ## Naturality along the inclusion in the open center -/

/-- The inclusion of the cusp end in the open center, as a continuous map. -/
def cuspEndToOpenMap (R : ℝ) : C(CuspEnd R, OpenCenter) :=
  ⟨cuspEndToOpen R, continuous_cuspEndToOpen R⟩

/-- The inclusion of the cusp subgroup in the deck group. -/
def cuspInclusion : cuspSubgroup →* DeckGroup := Subgroup.inclusion cuspSubgroup_le_deckGroup

@[simp] theorem cuspInclusion_coe (g : cuspSubgroup) :
    ((cuspInclusion g : DeckGroup) : Total 4 ≃ₜ Total 4) = (g : Total 4 ≃ₜ Total 4) := rfl

/-- **Naturality**: under the monodromy identifications, the map `π₁(CuspEnd R) → π₁(X°)` induced
by the inclusion of the cusp end is the inclusion `⟨ã₀, Λ⟩ ≤ DeckGroup`. -/
theorem fundamentalGroupToMulOpposite_cuspEndToOpen (R : ℝ) (p : HoroTotal R)
    (γ : FundamentalGroup (CuspEnd R) (cuspEndMk R p)) :
    isQuotientCoveringMap_openCenterMk.fundamentalGroupToMulOpposite ⟨p.1, rfl⟩
      (FundamentalGroup.map (cuspEndToOpenMap R) (cuspEndMk R p) γ) =
    MulOpposite.op (cuspInclusion
      ((isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite ⟨p, rfl⟩ γ).unop) :=
  (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite_map
    isQuotientCoveringMap_openCenterMk ⟨Subtype.val, continuous_subtype_val⟩ (cuspEndToOpenMap R)
    cuspInclusion (fun _ => rfl) (fun _ _ => rfl) ⟨p, rfl⟩ γ

theorem openCenterFundamentalGroupEquiv_map_cuspEndToOpen (R : ℝ) (hR : 0 < R) (p : HoroTotal R)
    (γ : FundamentalGroup (CuspEnd R) (cuspEndMk R p)) :
    openCenterFundamentalGroupEquiv p.1 (FundamentalGroup.map (cuspEndToOpenMap R) (cuspEndMk R p) γ) =
      MulOpposite.op (cuspInclusion (cuspEndFundamentalGroupEquiv R hR p γ).unop) :=
  fundamentalGroupToMulOpposite_cuspEndToOpen R p γ

/-! ## The framing shear on the cusp end -/

/-- The lift `S_ℓ : (z, v) ↦ (z, v + a_ℓ(2 re w))` of the framing shear to `ℍ × ℝ⁴`, in the
horocyclic coordinate `w` of the cusp. -/
def shearLiftHomeo (ℓ : ℤ) : Total 4 ≃ₜ Total 4 where
  toFun p := (p.1, p.2 + shearVector ℓ (2 * (cuspCoord p.1).re))
  invFun p := (p.1, p.2 - shearVector ℓ (2 * (cuspCoord p.1).re))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    refine continuous_fst.prodMk (continuous_snd.add ?_)
    exact (continuous_shearVector ℓ).comp
      (continuous_const.mul (UpperHalfPlane.continuous_re.comp (cuspCoord.continuous.comp continuous_fst)))
  continuous_invFun := by
    refine continuous_fst.prodMk (continuous_snd.sub ?_)
    exact (continuous_shearVector ℓ).comp
      (continuous_const.mul (UpperHalfPlane.continuous_re.comp (cuspCoord.continuous.comp continuous_fst)))

@[simp] theorem shearLiftHomeo_apply (ℓ : ℤ) (p : Total 4) :
    shearLiftHomeo ℓ p = (p.1, p.2 + shearVector ℓ (2 * (cuspCoord p.1).re)) := rfl

theorem cuspHeight_shearLiftHomeo (ℓ : ℤ) (p : Total 4) :
    cuspHeight (shearLiftHomeo ℓ p) = cuspHeight p := rfl

/-- The shear lift acts on the horocyclic data as the framing shear `Γ_ℓ` of `T⁴ × ℝ`. -/
theorem cuspData_shearLiftHomeo (ℓ : ℤ) (p : Total 4) :
    cuspData (shearLiftHomeo ℓ p) = shearHomeo ℓ (cuspData p) := by
  simp only [cuspData, shearLiftHomeo_apply, shearHomeo_apply, toTorus_add]

/-- The shear lift commutes with the lattice translations. -/
theorem shearLiftHomeo_mul_translationHomeo (ℓ : ℤ) (l : Fin 4 → ℤ) :
    shearLiftHomeo ℓ * translationHomeo l = translationHomeo l * shearLiftHomeo ℓ := by
  refine Homeomorph.ext fun p => ?_
  show (p.1, p.2 + realVec l + shearVector ℓ (2 * (cuspCoord p.1).re)) =
    (p.1, p.2 + shearVector ℓ (2 * (cuspCoord p.1).re) + realVec l)
  rw [add_right_comm]

/-- The lattice vector `ℓ γ̃` as a real vector. -/
theorem realVec_smul_eγ (ℓ : ℤ) : realVec (ℓ • eγ) = fun i => ((ℓ • eγ) i : ℝ) := rfl

/-- **The shear lift conjugates the cusp lift to `t_{ℓγ̃} ã₀`** (the equivariance (2.15) of the
shear vector, `a_ℓ(s+1) - M₀ a_ℓ(s) = ℓ γ̃`): `S_ℓ ∘ ã₀ = t_{ℓγ̃} ∘ ã₀ ∘ S_ℓ`. -/
theorem shearLiftHomeo_mul_liftHomeo₀ (ℓ : ℤ) :
    shearLiftHomeo ℓ * liftHomeo₀ = translationHomeo (ℓ • eγ) * liftHomeo₀ * shearLiftHomeo ℓ := by
  refine Homeomorph.ext fun p => ?_
  show shearLiftHomeo ℓ (liftHomeo₀ p) = translationHomeo (ℓ • eγ) (liftHomeo₀ (shearLiftHomeo ℓ p))
  rw [liftHomeo₀_apply, shearLiftHomeo_apply, translationHomeo_apply, liftHomeo₀_apply,
    shearLiftHomeo_apply]
  simp only
  refine Prod.ext rfl ?_
  show M₀ℝ.mulVec p.2 + paperData.cuspShift + shearVector ℓ (2 * (cuspCoord (baseAction a₀ p.1)).re) =
    M₀ℝ.mulVec (p.2 + shearVector ℓ (2 * (cuspCoord p.1).re)) + paperData.cuspShift + realVec (ℓ • eγ)
  have h : 2 * (cuspCoord (baseAction a₀ p.1)).re = 2 * (cuspCoord p.1).re + 1 := by
    rw [re_cuspCoord_ell₀]; ring
  rw [h, Matrix.mulVec_add]
  have hs := shearVector_succ ℓ (2 * (cuspCoord p.1).re)
  rw [sub_eq_iff_eq_add] at hs
  rw [hs, realVec_smul_eγ]
  abel

/-- The shear lift normalises the cusp subgroup. -/
theorem shearLiftHomeo_conj_mem (ℓ : ℤ) {g : Total 4 ≃ₜ Total 4} (hg : g ∈ cuspSubgroup) :
    shearLiftHomeo ℓ * g * (shearLiftHomeo ℓ)⁻¹ ∈ cuspSubgroup := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨l, rfl⟩
    · rw [shearLiftHomeo_mul_liftHomeo₀, mul_inv_cancel_right]
      exact mul_mem (translationHomeo_mem_cuspSubgroup _) liftHomeo₀_mem_cuspSubgroup
    · rw [shearLiftHomeo_mul_translationHomeo, mul_inv_cancel_right]
      exact translationHomeo_mem_cuspSubgroup l
  | one => simp
  | mul x y _ _ hx hy =>
    have : shearLiftHomeo ℓ * (x * y) * (shearLiftHomeo ℓ)⁻¹ =
        (shearLiftHomeo ℓ * x * (shearLiftHomeo ℓ)⁻¹) * (shearLiftHomeo ℓ * y * (shearLiftHomeo ℓ)⁻¹) := by
      group
    rw [this]; exact mul_mem hx hy
  | inv x _ hx =>
    have : shearLiftHomeo ℓ * x⁻¹ * (shearLiftHomeo ℓ)⁻¹ =
        (shearLiftHomeo ℓ * x * (shearLiftHomeo ℓ)⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hx

/-- Conjugation by the shear lift, as an endomorphism of the cusp subgroup: the action of the
framing shear on `π₁(MT(g₀))`. -/
def shearConj (ℓ : ℤ) : cuspSubgroup →* cuspSubgroup :=
  ((MulAut.conj (shearLiftHomeo ℓ)).toMonoidHom.comp cuspSubgroup.subtype).codRestrict cuspSubgroup
    fun g => shearLiftHomeo_conj_mem ℓ g.2

@[simp] theorem shearConj_coe (ℓ : ℤ) (g : cuspSubgroup) :
    (shearConj ℓ g : Total 4 ≃ₜ Total 4) = shearLiftHomeo ℓ * g * (shearLiftHomeo ℓ)⁻¹ := rfl

theorem shearConj_translation (ℓ : ℤ) (l : Fin 4 → ℤ) :
    shearConj ℓ ⟨translationHomeo l, translationHomeo_mem_cuspSubgroup l⟩ =
      ⟨translationHomeo l, translationHomeo_mem_cuspSubgroup l⟩ := by
  apply Subtype.ext
  rw [shearConj_coe, shearLiftHomeo_mul_translationHomeo, mul_inv_cancel_right]

/-- The meridian of the sheared collar: `σ_ℓ(ã₀) = t_{ℓγ̃} ã₀`. -/
theorem shearConj_liftHomeo₀ (ℓ : ℤ) :
    shearConj ℓ ⟨liftHomeo₀, liftHomeo₀_mem_cuspSubgroup⟩ =
      ⟨translationHomeo (ℓ • eγ) * liftHomeo₀,
        mul_mem (translationHomeo_mem_cuspSubgroup _) liftHomeo₀_mem_cuspSubgroup⟩ := by
  apply Subtype.ext
  rw [shearConj_coe, shearLiftHomeo_mul_liftHomeo₀, mul_inv_cancel_right]

/-- The equivariance of the shear lift along `shearConj`. -/
theorem shearLiftHomeo_smul (ℓ : ℤ) (g : cuspSubgroup) (p : Total 4) :
    shearLiftHomeo ℓ ((g : Total 4 ≃ₜ Total 4) p) =
      (shearConj ℓ g : Total 4 ≃ₜ Total 4) (shearLiftHomeo ℓ p) := by
  rw [shearConj_coe]
  show shearLiftHomeo ℓ ((g : Total 4 ≃ₜ Total 4) p) =
    shearLiftHomeo ℓ ((g : Total 4 ≃ₜ Total 4) ((shearLiftHomeo ℓ)⁻¹ (shearLiftHomeo ℓ p)))
  rw [show (shearLiftHomeo ℓ)⁻¹ (shearLiftHomeo ℓ p) = p from (shearLiftHomeo ℓ).symm_apply_apply p]

/-- The shear lift restricted to the horoball part (it preserves the height). -/
def shearLiftHoro (ℓ : ℤ) (R : ℝ) : HoroTotal R ≃ₜ HoroTotal R where
  toFun p := ⟨shearLiftHomeo ℓ p.1, p.2⟩
  invFun p := ⟨(shearLiftHomeo ℓ).symm p.1, by
    have : ((shearLiftHomeo ℓ).symm p.1).1 = p.1.1 := rfl
    show R < (cuspCoord ((shearLiftHomeo ℓ).symm p.1).1).im
    rw [this]; exact p.2⟩
  left_inv p := Subtype.ext ((shearLiftHomeo ℓ).symm_apply_apply p.1)
  right_inv p := Subtype.ext ((shearLiftHomeo ℓ).apply_symm_apply p.1)
  continuous_toFun := ((shearLiftHomeo ℓ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((shearLiftHomeo ℓ).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem shearLiftHoro_val (ℓ : ℤ) (R : ℝ) (p : HoroTotal R) :
    (shearLiftHoro ℓ R p).1 = shearLiftHomeo ℓ p.1 := rfl

theorem shearLiftHoro_smul (ℓ : ℤ) (R : ℝ) (g : cuspSubgroup) (p : HoroTotal R) :
    shearLiftHoro ℓ R (g • p) = shearConj ℓ g • shearLiftHoro ℓ R p :=
  Subtype.ext (shearLiftHomeo_smul ℓ g p.1)

/-- The framing shear on the cusp end. -/
def cuspEndShear (ℓ : ℤ) (R : ℝ) : CuspEnd R → CuspEnd R :=
  Quotient.map' (shearLiftHoro ℓ R) fun p q hpq => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hpq
    exact MulAction.mem_orbit_iff.mpr ⟨shearConj ℓ g, by rw [← hg, shearLiftHoro_smul]⟩

theorem cuspEndShear_mk (ℓ : ℤ) (R : ℝ) (p : HoroTotal R) :
    cuspEndShear ℓ R (cuspEndMk R p) = cuspEndMk R (shearLiftHoro ℓ R p) := rfl

theorem continuous_cuspEndShear (ℓ : ℤ) (R : ℝ) : Continuous (cuspEndShear ℓ R) :=
  (shearLiftHoro ℓ R).continuous.quotient_map' _

/-- The framing shear on the cusp end, as a continuous map. -/
def cuspEndShearMap (ℓ : ℤ) (R : ℝ) : C(CuspEnd R, CuspEnd R) :=
  ⟨cuspEndShear ℓ R, continuous_cuspEndShear ℓ R⟩

/-- Under the identification `CuspEnd R ≃ MT(g₀) × (0,1)`, the shear of the cusp end is the
framing shear `s_ℓ = cuspShear ℓ × id`. -/
theorem cuspEndHomeo_cuspEndShear (ℓ : ℤ) (R : ℝ) (hR : 0 < R) (x : CuspEnd R) :
    cuspEndHomeo R hR (cuspEndShear ℓ R x) =
      (cuspShearHomeo ℓ (cuspEndHomeo R hR x).1, (cuspEndHomeo R hR x).2) := by
  obtain ⟨p, rfl⟩ := cuspEndMk_surjective R x
  rw [cuspEndShear_mk, cuspEndHomeo_apply, cuspEndHomeo_apply, cuspEndParamQuot_mk,
    cuspEndParamQuot_mk, cuspEndParam_apply, cuspEndParam_apply]
  refine Prod.ext ?_ (Subtype.ext rfl)
  show (Quotient.mk'' (cuspData (shearLiftHomeo ℓ p.1)) : MappingTorus) = cuspShear ℓ (Quotient.mk'' (cuspData p.1))
  rw [cuspData_shearLiftHomeo, cuspShear_mk]

/-- **Naturality for the shear**: under the monodromy identifications at `p` and `S_ℓ p`, the
map `(s_ℓ)_*` on `π₁(CuspEnd R)` is the conjugation `shearConj ℓ`. -/
theorem fundamentalGroupToMulOpposite_cuspEndShear (ℓ : ℤ) (R : ℝ) (p : HoroTotal R)
    (γ : FundamentalGroup (CuspEnd R) (cuspEndMk R p)) :
    (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite ⟨shearLiftHoro ℓ R p, rfl⟩
      (FundamentalGroup.map (cuspEndShearMap ℓ R) (cuspEndMk R p) γ) =
    MulOpposite.op (shearConj ℓ
      ((isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite ⟨p, rfl⟩ γ).unop) :=
  (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite_map
    (isQuotientCoveringMap_cuspEndMk R) ⟨shearLiftHoro ℓ R, (shearLiftHoro ℓ R).continuous⟩
    (cuspEndShearMap ℓ R)
    (shearConj ℓ) (fun _ => rfl) (shearLiftHoro_smul ℓ R) ⟨p, rfl⟩ γ

/-! ## The base point of the cusp end -/

/-- The base point `(w = i R/(1/2), v = 0)` of `B_R × ℝ⁴`: horocyclic data `(0, 0)`, collar
coordinate `1/2`.  It is fixed by every shear lift. -/
def cuspBasePoint (R : ℝ) (hR : 0 < R) : HoroTotal R :=
  horoCoordInv R hR ((0, 0), ⟨1 / 2, by norm_num, by norm_num⟩)

theorem re_cuspCoord_cuspBasePoint (R : ℝ) (hR : 0 < R) :
    (cuspCoord (cuspBasePoint R hR).1.1).re = 0 := by
  show (cuspCoord (horoPoint R hR 0 _)).re = 0
  rw [re_cuspCoord_horoPoint]; simp

theorem cuspBasePoint_snd (R : ℝ) (hR : 0 < R) : (cuspBasePoint R hR).1.2 = 0 := rfl

theorem shearLiftHoro_cuspBasePoint (ℓ : ℤ) (R : ℝ) (hR : 0 < R) :
    shearLiftHoro ℓ R (cuspBasePoint R hR) = cuspBasePoint R hR := by
  apply Subtype.ext
  rw [shearLiftHoro_val, shearLiftHomeo_apply, re_cuspCoord_cuspBasePoint]
  simp only [mul_zero, shearVector_zero, add_zero]

/-- The horocyclic data of the base point: `([0, 0], 1/2)`. -/
theorem cuspEndHomeo_cuspBasePoint (R : ℝ) (hR : 0 < R) :
    cuspEndHomeo R hR (cuspEndMk R (cuspBasePoint R hR)) =
      ((Quotient.mk'' (0, 0) : MappingTorus), ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [cuspEndHomeo_apply, cuspEndParamQuot_mk, cuspEndParam, Function.comp_apply, cuspBasePoint,
    show horoCoord R hR (horoCoordInv R hR _) = _ from horoCoordFun_horoCoordInv R hR _]
  show (Quotient.mk'' (toTorus 0, 0), _) = _
  rw [show toTorus (0 : E 4) = 0 from by funext i; simp [toTorus]]
  rfl

/-- The shear of the cusp end fixes the base point. -/
theorem cuspEndShear_cuspBasePoint (ℓ : ℤ) (R : ℝ) (hR : 0 < R) :
    cuspEndShear ℓ R (cuspEndMk R (cuspBasePoint R hR)) = cuspEndMk R (cuspBasePoint R hR) := by
  rw [cuspEndShear_mk, shearLiftHoro_cuspBasePoint]

/-- `(s_ℓ)_*` at the base point is `shearConj ℓ`, under the single identification at the base
point. -/
theorem cuspEndFundamentalGroupEquiv_map_shear (ℓ : ℤ) (R : ℝ) (hR : 0 < R)
    (γ : FundamentalGroup (CuspEnd R) (cuspEndMk R (cuspBasePoint R hR))) :
    cuspEndFundamentalGroupEquiv R hR (cuspBasePoint R hR)
      (FundamentalGroup.mapOfEq (cuspEndShearMap ℓ R) (cuspEndShear_cuspBasePoint ℓ R hR) γ) =
    MulOpposite.op (shearConj ℓ (cuspEndFundamentalGroupEquiv R hR (cuspBasePoint R hR) γ).unop) :=
  (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite_mapOfEq
    (isQuotientCoveringMap_cuspEndMk R) ⟨shearLiftHoro ℓ R, (shearLiftHoro ℓ R).continuous⟩
    (cuspEndShearMap ℓ R) (shearConj ℓ) (fun _ => rfl) (shearLiftHoro_smul ℓ R) ⟨_, rfl⟩
    (cuspEndShear_cuspBasePoint ℓ R hR) ⟨_, rfl⟩ (shearLiftHoro_cuspBasePoint ℓ R hR).symm γ

/-! ## The collar group `π₁(MT(g₀) × (0,1))` and the torus–meridian closure -/

/-- A homeomorphism induces an isomorphism of fundamental groups at corresponding base points. -/
def _root_.FundamentalGroup.mulEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y := by
  subst hxy
  exact FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv x

theorem _root_.FundamentalGroup.mulEquivOfHomeomorph_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) (γ : FundamentalGroup X x) :
    FundamentalGroup.mulEquivOfHomeomorph h hxy γ =
      FundamentalGroup.mapOfEq (⟨h, h.continuous⟩ : C(X, Y)) hxy γ := by
  subst hxy
  rw [FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- Functoriality of `mapOfEq`. -/
theorem _root_.FundamentalGroup.mapOfEq_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hg : g y = z) (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf γ) =
      FundamentalGroup.mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) γ := by
  subst hf; subst hg
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

theorem _root_.FundamentalGroup.mapOfEq_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (hff' : f = f') {x : X} {y : Y} (hf : f x = y) (hf' : f' x = y)
    (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf γ = FundamentalGroup.mapOfEq f' hf' γ := by
  subst hff'; rfl

/-- The base point `([0, 0], 1/2)` of `MT(g₀) × (0,1)`. -/
def cuspBase : MappingTorus × Collar := ((Quotient.mk'' (0, 0) : MappingTorus), ⟨1 / 2, by norm_num, by norm_num⟩)

theorem cuspEndHomeo_symm_cuspBase (R : ℝ) (hR : 0 < R) :
    (cuspEndHomeo R hR).symm cuspBase = cuspEndMk R (cuspBasePoint R hR) := by
  rw [Homeomorph.symm_apply_eq, cuspEndHomeo_cuspBasePoint]; rfl

/-- The base point is fixed by every framing shear. -/
theorem toTorus_zero : toTorus (0 : E 4) = 0 := funext fun i => by simp [toTorus]

theorem cuspShear_cuspBase (ℓ : ℤ) : cuspShear ℓ cuspBase.1 = cuspBase.1 := by
  show cuspShear ℓ (Quotient.mk'' (0, 0)) = Quotient.mk'' (0, 0)
  rw [cuspShear_mk, shearHomeo_apply, shearVector_zero, toTorus_zero, add_zero]

/-- The framing shear `s_ℓ = cuspShear ℓ × id` of `MT(g₀) × (0,1)`, as a continuous map. -/
def shearMap (ℓ : ℤ) : C(MappingTorus × Collar, MappingTorus × Collar) :=
  ⟨fun q => (cuspShear ℓ q.1, q.2), ((continuous_cuspShear ℓ).comp continuous_fst).prodMk continuous_snd⟩

@[simp] theorem shearMap_apply (ℓ : ℤ) (q : MappingTorus × Collar) :
    shearMap ℓ q = (cuspShear ℓ q.1, q.2) := rfl

theorem shearMap_cuspBase (ℓ : ℤ) : shearMap ℓ cuspBase = cuspBase :=
  Prod.ext (cuspShear_cuspBase ℓ) rfl

/-- The identification of the cusp end with `MT(g₀) × (0,1)` intertwines the two shears. -/
theorem cuspEndHomeo_symm_comp_shearMap (ℓ : ℤ) (R : ℝ) (hR : 0 < R) :
    (⟨(cuspEndHomeo R hR).symm, (cuspEndHomeo R hR).symm.continuous⟩ : C(_, _)).comp (shearMap ℓ) =
      (cuspEndShearMap ℓ R).comp ⟨(cuspEndHomeo R hR).symm, (cuspEndHomeo R hR).symm.continuous⟩ := by
  ext q
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, shearMap_apply, cuspEndShearMap]
  apply (cuspEndHomeo R hR).injective
  rw [Homeomorph.apply_symm_apply, cuspEndHomeo_cuspEndShear, Homeomorph.apply_symm_apply]
  rfl

/-- **The collar group**: `π₁(MT(g₀) × (0,1), cuspBase) ≅ ⟨ã₀, Λ⟩ᵐᵒᵖ`, through the cusp end of
radius `R`. -/
def collarGroupEquiv (R : ℝ) (hR : 0 < R) :
    FundamentalGroup (MappingTorus × Collar) cuspBase ≃* cuspSubgroupᵐᵒᵖ :=
  (FundamentalGroup.mulEquivOfHomeomorph (cuspEndHomeo R hR).symm (cuspEndHomeo_symm_cuspBase R hR)).trans
    (cuspEndFundamentalGroupEquiv R hR (cuspBasePoint R hR))

/-- A lattice translation as an element of the cusp subgroup. -/
def cTrans (l : Fin 4 → ℤ) : cuspSubgroup := ⟨translationHomeo l, translationHomeo_mem_cuspSubgroup l⟩

/-- The cusp lift `ã₀` (the meridian of the mapping torus) as an element of the cusp subgroup. -/
def cLift₀ : cuspSubgroup := ⟨liftHomeo₀, liftHomeo₀_mem_cuspSubgroup⟩

@[simp] theorem cTrans_coe (l : Fin 4 → ℤ) : (cTrans l : Total 4 ≃ₜ Total 4) = translationHomeo l := rfl
@[simp] theorem cLift₀_coe : (cLift₀ : Total 4 ≃ₜ Total 4) = liftHomeo₀ := rfl

/-- The normal closure in `⟨ã₀, Λ⟩` of the cusp torus `Λ_tor = ⟨w̃, δ̃⟩` and of the meridian `ã₀`:
the kernel of the collar inclusion into the cusp cap (Lemma 2.6). -/
def torusMeridianClosure : Subgroup cuspSubgroup :=
  Subgroup.normalClosure {cTrans ew, cTrans eδ, cLift₀}

instance : torusMeridianClosure.Normal := Subgroup.normalClosure_normal

theorem cTrans_ew_mem_torusMeridianClosure : cTrans ew ∈ torusMeridianClosure :=
  Subgroup.subset_normalClosure (by simp)

theorem cTrans_eδ_mem_torusMeridianClosure : cTrans eδ ∈ torusMeridianClosure :=
  Subgroup.subset_normalClosure (by simp)

theorem cLift₀_mem_torusMeridianClosure : cLift₀ ∈ torusMeridianClosure :=
  Subgroup.subset_normalClosure (by simp)

/-- **The framing shear acts on the collar group as `shearConj ℓ`**: the meridian of the sheared
collar is `t_{ℓγ̃} ã₀`. -/
theorem collarGroupEquiv_map_shear (ℓ : ℤ) (R : ℝ) (hR : 0 < R)
    (γ : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    collarGroupEquiv R hR (FundamentalGroup.mapOfEq (shearMap ℓ) (shearMap_cuspBase ℓ) γ) =
    MulOpposite.op (shearConj ℓ (collarGroupEquiv R hR γ).unop) := by
  have hbase : ((cuspEndShearMap ℓ R).comp
      ⟨(cuspEndHomeo R hR).symm, (cuspEndHomeo R hR).symm.continuous⟩) cuspBase =
      cuspEndMk R (cuspBasePoint R hR) := by
    show cuspEndShear ℓ R ((cuspEndHomeo R hR).symm cuspBase) = _
    rw [cuspEndHomeo_symm_cuspBase]
    exact cuspEndShear_cuspBasePoint ℓ R hR
  simp only [collarGroupEquiv, MulEquiv.trans_apply, FundamentalGroup.mulEquivOfHomeomorph_apply]
  rw [FundamentalGroup.mapOfEq_comp,
    FundamentalGroup.mapOfEq_congr (cuspEndHomeo_symm_comp_shearMap ℓ R hR) _ hbase,
    ← FundamentalGroup.mapOfEq_comp (hf := cuspEndHomeo_symm_cuspBase R hR)
      (hg := cuspEndShear_cuspBasePoint ℓ R hR)]
  exact cuspEndFundamentalGroupEquiv_map_shear ℓ R hR _

end Center.Native
