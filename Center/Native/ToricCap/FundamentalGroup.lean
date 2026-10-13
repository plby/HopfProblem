/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricCap.SimplyConnected
import Center.Native.ToricCap.Collar
import Center.Native.CapFundamentalGroup

/-!
# The collar on fundamental groups: Lemma 2.6 for the toric cap

The collar `MT(g₀) × (0,1) → N₀` lifts to the universal covers: the map
`F : B_R × ℝ⁴ → Y_{<1}`, `(z, v) ↦ collarTube (v, 2 re w, R / im w)` (horocyclic coordinates),
covers `collar ∘ cuspEndHomeo R : CuspEnd R → N₀` and is equivariant along the homomorphism

  `collarChar : ⟨ã₀, Λ⟩ →* Λ̄`,   `t_l ↦ (-l₁, l₀)`,  `ã₀ ↦ 1`,

which is the bar character of `Center/Native/CapFundamentalGroup.lean` composed with the
exchange `-B₀ : (a, b) ↦ (-b, a)` (`collarChar_eq`).  By the naturality of the monodromy
identifications (`Center/Native/CoveringNaturality.lean`) the map `π₁(MT(g₀) × (0,1)) → π₁(N₀)`
induced by the collar is `collarChar` under `collarGroupEquiv` and `capFundamentalGroupEquiv`
(`capFundamentalGroupEquiv_map_collar`).  Hence

* the collar is onto `π₁(N₀)` (`collar_surjective`), since the bar character is onto `ℤ²`;
* a collar loop dies in the cap iff its class lies in the torus–meridian closure
  (`collar_ker`), since that closure is the kernel of the bar character (`ker_barCharacter`).

These are the Lemma 2.6 fields of `CuspData`.

Everything in this module is proved.
-/

open Topology Filter Set UpperHalfPlane

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## The exchange and the collar character -/

/-- The exchange `-B₀ : (a, b) ↦ (-b, a)` on `ℤ²`, written multiplicatively. -/
def exchange : Multiplicative (ℤ × ℤ) →* Deck where
  toFun n := Multiplicative.ofAdd (-n.toAdd.2, n.toAdd.1)
  map_one' := by simp
  map_mul' n m := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, neg_add, ← ofAdd_add, Prod.mk_add_mk]

theorem exchange_injective : Function.Injective exchange := by
  intro n m h
  have h' := Multiplicative.ofAdd.injective h
  simp only [Prod.mk.injEq, neg_inj] at h'
  exact Multiplicative.toAdd.injective (Prod.ext h'.2 h'.1)

theorem exchange_surjective : Function.Surjective exchange := fun n =>
  ⟨Multiplicative.ofAdd (n.toAdd.2, -n.toAdd.1), by simp [exchange]⟩

/-- The collar character `⟨ã₀, Λ⟩ →* Λ̄`: the exchange of the bar character. -/
def collarChar : cuspSubgroup →* Deck := exchange.comp barCharacter

theorem collarChar_cTrans (l : Fin 4 → ℤ) :
    collarChar (cTrans l) = Multiplicative.ofAdd (-l 1, l 0) := by
  simp [collarChar, barCharacter_cTrans, exchange]

theorem collarChar_cLift₀ : collarChar cLift₀ = 1 := by
  simp [collarChar, barCharacter_cLift₀]

theorem collarChar_surjective : Function.Surjective collarChar :=
  exchange_surjective.comp barCharacter_surjective

theorem ker_collarChar : collarChar.ker = torusMeridianClosure := by
  rw [← ker_barCharacter]
  ext g
  simp only [MonoidHom.mem_ker, collarChar, MonoidHom.comp_apply]
  constructor
  · intro h; exact exchange_injective (h.trans (map_one exchange).symm)
  · intro h; rw [h, map_one]

/-! ## The lift of the collar to the universal covers -/

variable (R : ℝ) (hR : 0 < R)

/-- The lift `B_R × ℝ⁴ → Y_{<1}` of the collar through the horocyclic coordinates. -/
def collarLiftHoro (p : HoroTotal R) : Tube :=
  collarTube (horoCoord R hR p).1.1 (horoCoord R hR p).1.2 (horoCoord R hR p).2

theorem continuous_collarTube' :
    Continuous fun q : ((Fin 4 → ℝ) × ℝ) × Collar => collarTube q.1.1 q.1.2 q.2 := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun q : ((Fin 4 → ℝ) × ℝ) × Collar => torusMk (affineParam (paramIncl q))
  refine continuousOn_torusMk.comp_continuous ?_ fun q => affineParam_ne_zero _
  exact continuousOn_affineParam.comp_continuous continuous_paramIncl fun q => (paramIncl_mem q).1

theorem continuous_collarLiftHoro : Continuous (collarLiftHoro R hR) :=
  continuous_collarTube'.comp (horoCoord R hR).continuous

/-- The lift as a continuous map. -/
def collarLiftHoroMap : C(HoroTotal R, Tube) := ⟨collarLiftHoro R hR, continuous_collarLiftHoro R hR⟩

/-- The collar through the identification of the cusp end, as a continuous map. -/
def collarOfCuspEnd : C(CuspEnd R, Cap) :=
  ⟨collar ∘ cuspEndHomeo R hR, continuous_collar.comp (cuspEndHomeo R hR).continuous⟩

/-- The lift covers the collar. -/
theorem capMk_collarLiftHoro (p : HoroTotal R) :
    capMk (collarLiftHoro R hR p) = collarOfCuspEnd R hR (cuspEndMk R p) := by
  show capMk (collarTube _ _ _) = collar (cuspEndHomeo R hR (cuspEndMk R p))
  rw [cuspEndHomeo_apply, cuspEndParamQuot_mk, cuspEndParam, Function.comp_apply, torusProj,
    Prod.map_apply, id, collar_mk_toTorus]
  rfl

/-- The twist of a tube point by integer translations of the parameters. -/
theorem collarTube_add_int (x : Fin 4 → ℝ) (l : Fin 4 → ℤ) (s : ℝ) (r : Collar) :
    collarTube (x + fun i => (l i : ℝ)) s r =
      Multiplicative.ofAdd (-l 1, l 0) • collarTube x s r := by
  apply Subtype.ext
  show torusMk (affineParam (x + _, s, r.1)) = deckAct (-l 1, l 0) (torusMk (affineParam (x, s, r.1)))
  rw [affineParam_add_int, deckAct_torusMk _ (affineParam_ne_zero _)]

theorem collarTube_glue (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    collarTube (M₀ℝ.mulVec x + paperData.cuspShift) (s + 1) r = collarTube x s r := by
  apply Subtype.ext
  show torusMk (affineParam (_, s + 1, r.1)) = torusMk (affineParam (x, s, r.1))
  rw [affineParam_glue]

/-- The horocyclic coordinates of a translated point. -/
theorem horoCoord_translation (l : Fin 4 → ℤ) (p : HoroTotal R) :
    horoCoord R hR (cTrans l • p) = (((horoCoord R hR p).1.1 + fun i => (l i : ℝ),
      (horoCoord R hR p).1.2), (horoCoord R hR p).2) := by
  simp only [horoCoord_apply, horoCoordFun, HoroTotal.smul_val, cTrans_coe, translationHomeo_apply]
  rfl

/-- The horocyclic coordinates of the cusp lift of a point. -/
theorem horoCoord_liftHomeo₀ (p : HoroTotal R) :
    horoCoord R hR (cLift₀ • p) = ((M₀ℝ.mulVec (horoCoord R hR p).1.1 + paperData.cuspShift,
      (horoCoord R hR p).1.2 + 1), (horoCoord R hR p).2) := by
  simp only [horoCoord_apply, horoCoordFun, HoroTotal.smul_val, cLift₀_coe, liftHomeo₀_apply]
  refine Prod.ext (Prod.ext rfl ?_) (Subtype.ext ?_)
  · show 2 * (cuspCoord (baseAction a₀ p.1.1)).re = 2 * (cuspCoord p.1.1).re + 1
    rw [re_cuspCoord_ell₀]; ring
  · show R / (cuspCoord (baseAction a₀ p.1.1)).im = R / (cuspCoord p.1.1).im
    rw [im_cuspCoord_ell₀]

/-- **Equivariance**: the lift intertwines the cusp subgroup and `Λ̄` along the collar
character. -/
theorem collarLiftHoro_smul (g : cuspSubgroup) (p : HoroTotal R) :
    collarLiftHoro R hR (g • p) = collarChar g • collarLiftHoro R hR p := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction generalizing p with
  | mem e he =>
    rcases Set.mem_insert_iff.mp he with rfl | ⟨l, rfl⟩
    · show collarLiftHoro R hR (cLift₀ • p) = collarChar cLift₀ • collarLiftHoro R hR p
      rw [collarChar_cLift₀, one_smul]
      unfold collarLiftHoro
      rw [horoCoord_liftHomeo₀, collarTube_glue]
    · show collarLiftHoro R hR (cTrans l • p) = collarChar (cTrans l) • collarLiftHoro R hR p
      rw [collarChar_cTrans]
      unfold collarLiftHoro
      rw [horoCoord_translation, collarTube_add_int]
  | one =>
    show collarLiftHoro R hR ((1 : cuspSubgroup) • p) = collarChar 1 • collarLiftHoro R hR p
    rw [one_smul, map_one, one_smul]
  | mul x y hx hy ihx ihy =>
    show collarLiftHoro R hR ((⟨x, hx⟩ * ⟨y, hy⟩ : cuspSubgroup) • p) =
      collarChar (⟨x, hx⟩ * ⟨y, hy⟩) • collarLiftHoro R hR p
    rw [mul_smul, ihx, ihy, map_mul, mul_smul]
  | inv x hx ih =>
    show collarLiftHoro R hR ((⟨x, hx⟩ : cuspSubgroup)⁻¹ • p) =
      collarChar (⟨x, hx⟩ : cuspSubgroup)⁻¹ • collarLiftHoro R hR p
    have := ih ((⟨x, hx⟩ : cuspSubgroup)⁻¹ • p)
    rw [smul_inv_smul] at this
    rw [this, map_inv, inv_smul_smul]

/-! ## Naturality: the collar on fundamental groups is the collar character -/

/-- The lift of the base point `([0,0], 1/2)` to the tube. -/
def capBasePoint : Tube := collarLiftHoro R hR (cuspBasePoint R hR)

theorem capMk_capBasePoint : capMk (capBasePoint R hR) = collar cuspBase := by
  rw [capBasePoint, capMk_collarLiftHoro]
  show collar (cuspEndHomeo R hR (cuspEndMk R (cuspBasePoint R hR))) = collar cuspBase
  rw [cuspEndHomeo_cuspBasePoint]; rfl

/-- The collar as a continuous map. -/
def collarMap : C(MappingTorus × Collar, Cap) := ⟨collar, continuous_collar⟩

theorem collarOfCuspEnd_comp_symm :
    (collarOfCuspEnd R hR).comp ⟨(cuspEndHomeo R hR).symm, (cuspEndHomeo R hR).symm.continuous⟩ =
      collarMap := by
  ext q
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, collarOfCuspEnd, collarMap,
    Function.comp_apply, Homeomorph.apply_symm_apply]

/-- **`π₁(N₀, collar ([0,0], 1/2)) ≅ Λ̄ᵐᵒᵖ`** by monodromy at the lift of the base point. -/
def capEquiv : FundamentalGroup Cap (collar cuspBase) ≃* Deckᵐᵒᵖ :=
  isQuotientCoveringMap_capMk.fundamentalGroupEquiv ⟨capBasePoint R hR, capMk_capBasePoint R hR⟩

theorem collarOfCuspEnd_cuspBasePoint :
    collarOfCuspEnd R hR (cuspEndMk R (cuspBasePoint R hR)) = collar cuspBase := by
  rw [← capMk_collarLiftHoro]; exact capMk_capBasePoint R hR

/-- **The collar on `π₁` is the collar character** under the two monodromy identifications. -/
theorem capEquiv_map_collar (γ : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    capEquiv R hR (FundamentalGroup.map collarMap cuspBase γ) =
      MulOpposite.op (collarChar (collarGroupEquiv R hR γ).unop) := by
  -- factor the collar through the cusp end
  have hfac : FundamentalGroup.map collarMap cuspBase γ =
      FundamentalGroup.mapOfEq (collarOfCuspEnd R hR) (collarOfCuspEnd_cuspBasePoint R hR)
        (FundamentalGroup.mapOfEq ⟨(cuspEndHomeo R hR).symm, (cuspEndHomeo R hR).symm.continuous⟩
          (cuspEndHomeo_symm_cuspBase R hR) γ) := by
    rw [FundamentalGroup.map_eq_mapOfEq, FundamentalGroup.mapOfEq_comp]
    exact FundamentalGroup.mapOfEq_congr (collarOfCuspEnd_comp_symm R hR).symm _ _ γ
  rw [hfac]
  -- naturality of the monodromy identification
  have := (isQuotientCoveringMap_cuspEndMk R).fundamentalGroupToMulOpposite_mapOfEq
    isQuotientCoveringMap_capMk (collarLiftHoroMap R hR) (collarOfCuspEnd R hR) collarChar
    (capMk_collarLiftHoro R hR) (collarLiftHoro_smul R hR) ⟨cuspBasePoint R hR, rfl⟩
    (collarOfCuspEnd_cuspBasePoint R hR) ⟨capBasePoint R hR, capMk_capBasePoint R hR⟩ rfl
    (FundamentalGroup.mapOfEq ⟨(cuspEndHomeo R hR).symm, (cuspEndHomeo R hR).symm.continuous⟩
      (cuspEndHomeo_symm_cuspBase R hR) γ)
  show isQuotientCoveringMap_capMk.fundamentalGroupToMulOpposite
    ⟨capBasePoint R hR, capMk_capBasePoint R hR⟩ _ = _
  rw [this]
  congr 2
  rw [collarGroupEquiv, MulEquiv.trans_apply, cuspEndFundamentalGroupEquiv_apply,
    FundamentalGroup.mulEquivOfHomeomorph_apply]

/-! ## The two Lemma 2.6 fields -/

include R hR in
/-- **Lemma 2.6, first half**: the collar is onto the fundamental group of the cap. -/
theorem collar_surjective : Function.Surjective (FundamentalGroup.map collarMap cuspBase) := by
  intro δ
  obtain ⟨g, hg⟩ := collarChar_surjective (capEquiv R hR δ).unop
  obtain ⟨γ, hγ⟩ := (collarGroupEquiv R hR).surjective (MulOpposite.op g)
  refine ⟨γ, (capEquiv R hR).injective ?_⟩
  rw [capEquiv_map_collar, hγ, MulOpposite.unop_op, hg, MulOpposite.op_unop]

/-- **Lemma 2.6, second half**: a collar loop dies in the cap iff its class in `⟨ã₀, Λ⟩` lies in
the torus–meridian closure. -/
theorem collar_ker (γ : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    FundamentalGroup.map collarMap cuspBase γ = 1 ↔
      (collarGroupEquiv R hR γ).unop ∈ torusMeridianClosure := by
  rw [← ker_collarChar, MonoidHom.mem_ker]
  have h1 : capEquiv R hR (1 : FundamentalGroup Cap (collar cuspBase)) = 1 := map_one _
  constructor
  · intro h
    have := capEquiv_map_collar R hR γ
    rw [h] at this
    have h2 : (1 : Deckᵐᵒᵖ) = MulOpposite.op (collarChar (collarGroupEquiv R hR γ).unop) :=
      h1.symm.trans this
    exact (MulOpposite.op_injective (MulOpposite.op_one.trans h2)).symm
  · intro h
    apply (capEquiv R hR).injective
    rw [capEquiv_map_collar, h]
    exact MulOpposite.op_one.trans h1.symm

end Center.Native.ToricCap
