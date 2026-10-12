/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspEnd
import Center.Native.BaseProjection

/-!
# The cusp end of the base orbifold

The base orbifold `ℍ/Γ` has, over the horoball `B_R`, the end `B_R/⟨a₀⟩ ≅ S¹ × (0,1)`: in the
horocyclic coordinate `w` the cusp loop is `w ↦ w + 1/2`, so `(2 re w mod 1, R / im w)` descends.
This module defines

  `baseCuspEnd R : (ℝ/ℤ) × (0,1) → ℍ/Γ`,   `(s, t) ↦ [horoPoint s t]`,

proves it continuous and open, and proves that it is injective — an open embedding — under precise
invariance of the horoball (P3a).  The projection `mtProj : MT(g₀) → ℝ/ℤ` of the mapping torus to
its circle direction makes the diagram with the cusp end of the open center commute
(`baseProjection_cuspEnd`), and the framing shear covers the identity of the circle
(`mtProj_cuspShear`).  These are the pieces of the compactified base
`ℍ/Γ ∪ {cusp}` (`Center/Native/CompactBase.lean`).

Everything in this module is proved; P3a is an explicit hypothesis where used.
-/

open UpperHalfPlane Topology Set

noncomputable section

namespace Center.Native

/-! ## The circle direction of the mapping torus -/

/-- The circle `ℝ/ℤ`. -/
abbrev Circle₁ := AddCircle (1 : ℝ)

theorem circle₁_coe_add_int (s : ℝ) (k : ℤ) : ((s + k : ℝ) : Circle₁) = (s : Circle₁) := by
  refine (QuotientAddGroup.eq).mpr ?_
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
  simp

theorem glueHomeo_zpow_snd (k : ℤ) (p : Torus 4 × ℝ) : ((glueHomeo ^ k) p).2 = p.2 + k := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one]
    show ((glueHomeo ^ (n : ℤ)) (glueHomeo p)).2 = _
    rw [ih, glueHomeo_apply]; push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one]
    show ((glueHomeo ^ (-(n : ℤ))) (glueHomeo⁻¹ p)).2 = _
    rw [ih]
    have : (glueHomeo⁻¹ p).2 = p.2 - 1 := rfl
    rw [this]; push_cast; ring

/-- The projection of the mapping torus to its circle direction, `[(x, s)] ↦ s mod 1`. -/
def mtProj : MappingTorus → Circle₁ :=
  Quotient.lift (fun p : Torus 4 × ℝ => (p.2 : Circle₁)) fun p q hpq => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hpq
    obtain ⟨g, k, rfl⟩ := g
    simp only [glueAction, zpowersHom_apply] at hg
    change (glueHomeo ^ k.toAdd) q = p at hg
    rw [← hg, glueHomeo_zpow_snd, circle₁_coe_add_int]

theorem mtProj_mk (p : Torus 4 × ℝ) : mtProj (Quotient.mk'' p) = (p.2 : Circle₁) := rfl

theorem continuous_mtProj : Continuous mtProj :=
  (continuous_quotient_mk'.comp continuous_snd).quotient_lift _

theorem mtProj_cuspShear (ℓ : ℤ) (m : MappingTorus) : mtProj (cuspShear ℓ m) = mtProj m :=
  Quotient.inductionOn' m fun p => by rw [cuspShear_mk, mtProj_mk, mtProj_mk, shearHomeo_apply]

/-! ## Horocyclic coordinates on the horoball -/

/-- The point `horoPoint s t` as a point of the open horoball. -/
def horoPointSub (R : ℝ) (hR : 0 < R) (q : ℝ × Collar) : horoball R :=
  ⟨horoPoint R hR q.1 q.2, horoPoint_mem_horoball R hR _ _⟩

/-- Horocyclic coordinates on the horoball `B_R ≃ₜ ℝ × (0,1)`. -/
def horoBaseCoord (R : ℝ) (hR : 0 < R) : horoball R ≃ₜ ℝ × Collar where
  toFun z := (2 * (cuspCoord z).re,
    ⟨R / (cuspCoord z).im, div_pos hR (im_pos _), (div_lt_one (im_pos _)).mpr z.2⟩)
  invFun := horoPointSub R hR
  left_inv z := by
    apply Subtype.ext
    apply cuspCoord.injective
    apply UpperHalfPlane.ext_re_im
    · show (cuspCoord (horoPoint R hR (2 * (cuspCoord z).re) _)).re = _
      rw [re_cuspCoord_horoPoint]; ring
    · show (cuspCoord (horoPoint R hR (2 * (cuspCoord z).re) _)).im = _
      rw [im_cuspCoord_horoPoint]
      show R / (R / (cuspCoord z).im) = _
      exact div_div_cancel₀ hR.ne'
  right_inv q := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show 2 * (cuspCoord (horoPoint R hR q.1 q.2)).re = q.1
      rw [re_cuspCoord_horoPoint]; ring
    · show R / (cuspCoord (horoPoint R hR q.1 q.2)).im = (q.2 : ℝ)
      rw [im_cuspCoord_horoPoint]
      exact div_div_cancel₀ hR.ne'
  continuous_toFun := by
    have hc : Continuous fun z : horoball R => cuspCoord z :=
      cuspCoord.continuous.comp continuous_subtype_val
    refine (continuous_const.mul (UpperHalfPlane.continuous_re.comp hc)).prodMk ?_
    exact (continuous_const.div (UpperHalfPlane.continuous_im.comp hc)
      fun z => (im_pos _).ne').subtype_mk _
  continuous_invFun :=
    (Continuous.horoPoint R hR continuous_fst continuous_snd).subtype_mk _

theorem isOpenMap_horoPoint (R : ℝ) (hR : 0 < R) :
    IsOpenMap fun q : ℝ × Collar => horoPoint R hR q.1 q.2 := by
  have : (fun q : ℝ × Collar => horoPoint R hR q.1 q.2) =
      Subtype.val ∘ (horoBaseCoord R hR).symm := rfl
  rw [this]
  exact (isOpen_horoball R).isOpenMap_subtype_val.comp (horoBaseCoord R hR).symm.isOpenMap

/-! ## The cusp end of the base -/

/-- The cusp loop shifts the horocyclic coordinate `s` by one. -/
theorem horoPoint_add_int (R : ℝ) (hR : 0 < R) (s : ℝ) (k : ℤ) (t : Collar) :
    horoPoint R hR (s + k) t = baseAction (a₀ ^ k) (horoPoint R hR s t) := by
  apply cuspCoord.injective
  apply UpperHalfPlane.ext_re_im
  · rw [re_cuspCoord_a₀_zpow, re_cuspCoord_horoPoint, re_cuspCoord_horoPoint]; ring
  · rw [im_cuspCoord_a₀_zpow, im_cuspCoord_horoPoint, im_cuspCoord_horoPoint]

/-- The cusp end of the base on `ℝ × (0,1)`. -/
def baseCuspEndLift (R : ℝ) (hR : 0 < R) (q : ℝ × Collar) : BaseOrbifold :=
  baseMk (horoPoint R hR q.1 q.2)

theorem baseCuspEndLift_add_int (R : ℝ) (hR : 0 < R) (s : ℝ) (k : ℤ) (t : Collar) :
    baseCuspEndLift R hR (s + k, t) = baseCuspEndLift R hR (s, t) := by
  simp only [baseCuspEndLift, horoPoint_add_int]
  exact baseMk_smul (a₀ ^ k) _

/-- The cusp end of the base orbifold, `(ℝ/ℤ) × (0,1) → ℍ/Γ`. -/
def baseCuspEnd (R : ℝ) (hR : 0 < R) (q : Circle₁ × Collar) : BaseOrbifold :=
  Quotient.liftOn' q.1 (fun s => baseCuspEndLift R hR (s, q.2)) fun s s' hss' => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hss')
    have : s' = s + k := by
      have h := hk
      simp only [zsmul_eq_mul, mul_one] at h
      linarith
    rw [this, baseCuspEndLift_add_int]

theorem baseCuspEnd_coe (R : ℝ) (hR : 0 < R) (s : ℝ) (t : Collar) :
    baseCuspEnd R hR ((s : Circle₁), t) = baseMk (horoPoint R hR s t) := rfl

/-- The quotient map `ℝ × (0,1) → (ℝ/ℤ) × (0,1)`. -/
theorem isOpenQuotientMap_circleMk :
    IsOpenQuotientMap (Prod.map ((↑) : ℝ → Circle₁) (id : Collar → Collar)) :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

theorem baseCuspEnd_comp (R : ℝ) (hR : 0 < R) :
    baseCuspEnd R hR ∘ Prod.map ((↑) : ℝ → Circle₁) (id : Collar → Collar) =
      baseMk ∘ fun q : ℝ × Collar => horoPoint R hR q.1 q.2 := rfl

theorem continuous_baseCuspEnd (R : ℝ) (hR : 0 < R) : Continuous (baseCuspEnd R hR) := by
  rw [isOpenQuotientMap_circleMk.isQuotientMap.continuous_iff, baseCuspEnd_comp]
  exact continuous_baseMk.comp (Continuous.horoPoint R hR continuous_fst continuous_snd)

theorem isOpenMap_baseCuspEnd (R : ℝ) (hR : 0 < R) : IsOpenMap (baseCuspEnd R hR) := by
  intro U hU
  have : baseCuspEnd R hR '' U =
      (baseMk ∘ fun q : ℝ × Collar => horoPoint R hR q.1 q.2) ''
        (Prod.map ((↑) : ℝ → Circle₁) (id : Collar → Collar) ⁻¹' U) := by
    rw [← baseCuspEnd_comp, Set.image_comp, Set.image_preimage_eq _ isOpenQuotientMap_circleMk.surjective]
  rw [this]
  exact (isOpenMap_baseMk.comp (isOpenMap_horoPoint R hR)) _
    (hU.preimage isOpenQuotientMap_circleMk.continuous)

/-- Under precise invariance of the horoball, the cusp end of the base is injective. -/
theorem baseCuspEnd_injective {R : ℝ} (hR : 0 < R) (hP : HoroballPreciselyInvariant R) :
    Function.Injective (baseCuspEnd R hR) := by
  rintro ⟨θ, t⟩ ⟨θ', t'⟩ h
  induction θ using QuotientAddGroup.induction_on with
  | H s =>
  induction θ' using QuotientAddGroup.induction_on with
  | H s' =>
  rw [baseCuspEnd_coe, baseCuspEnd_coe] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
  rw [Γ_smul_def] at hg
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hP g _ (horoPoint_mem_horoball R hR s' t') (by rw [hg]; exact horoPoint_mem_horoball R hR s t))
  rw [← hk, ← horoPoint_add_int] at hg
  have hre := congrArg (fun z : ℍ => (cuspCoord z).re) hg
  have him := congrArg (fun z : ℍ => (cuspCoord z).im) hg
  simp only [re_cuspCoord_horoPoint, im_cuspCoord_horoPoint] at hre him
  have ht : t = t' := by
    apply Subtype.ext
    have h1 : (R / (t' : ℝ))⁻¹ = (R / (t : ℝ))⁻¹ := by rw [him]
    rw [inv_div, inv_div] at h1
    have := congrArg (fun x : ℝ => x * R) h1
    simp only [div_mul_cancel₀ _ hR.ne'] at this
    exact this.symm
  have hs : s = s' + k := by linarith
  rw [ht, hs, circle₁_coe_add_int]

/-- Under precise invariance, the cusp end of the base is an open embedding. -/
theorem baseCuspEnd_isOpenEmbedding {R : ℝ} (hR : 0 < R) (hP : HoroballPreciselyInvariant R) :
    IsOpenEmbedding (baseCuspEnd R hR) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_baseCuspEnd R hR)
    (baseCuspEnd_injective hR hP) (isOpenMap_baseCuspEnd R hR)

/-! ## Compatibility with the cusp end of the open center -/

theorem baseProjection_openCenterMk (p : Total 4) :
    paperData.baseProjection (openCenterMk p) = baseMk p.1 := rfl

/-- The cusp end of the open center lies over the cusp end of the base. -/
theorem baseProjection_cuspEnd (R : ℝ) (hR : 0 < R) (q : MappingTorus × Collar) :
    paperData.baseProjection (cuspEnd R hR q) = baseCuspEnd R hR (mtProj q.1, q.2) := by
  obtain ⟨y, rfl⟩ := (cuspEndHomeo R hR).surjective q
  induction y using Quotient.ind with
  | _ p =>
  change paperData.baseProjection (cuspEnd R hR (cuspEndHomeo R hR (cuspEndMk R p))) =
    baseCuspEnd R hR (mtProj (cuspEndHomeo R hR (cuspEndMk R p)).1,
      (cuspEndHomeo R hR (cuspEndMk R p)).2)
  rw [cuspEnd_cuspEndHomeo, baseProjection_openCenterMk, cuspEndHomeo_apply, cuspEndParamQuot_mk,
    cuspEndParam_apply]
  show baseMk p.1.1 = baseCuspEnd R hR ((2 * (cuspCoord p.1.1).re : ℝ), ⟨R / cuspHeight p.1, _⟩)
  rw [baseCuspEnd_coe]
  congr 1
  have := horoCoordInv_horoCoordFun R hR p
  exact (congrArg (fun x : HoroTotal R => x.1.1) this).symm

end Center.Native
