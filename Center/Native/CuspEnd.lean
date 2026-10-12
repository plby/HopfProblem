/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspCoordinate
import Center.Native.CuspShear
import Center.Native.DeckGroupProper

/-!
# The cusp end of the open center as a horoball quotient

Over the horoball `B_R = {im w > R}` at the cusp (`w` the horocyclic coordinate of
`Center/Native/CuspCoordinate.lean`) the open center `X° = (ℍ × ℝ⁴)/Γ̃` contains the quotient

  `CuspEnd R = (B_R × ℝ⁴) / ⟨ã₀, Λ⟩`,

where `ã₀ = (ã₁ ã₂)⁻¹` is the cusp lift (`Center/Native/CuspLift.lean`).  In horocyclic
coordinates `(z, v) ↦ ((v, 2 re w), R / im w)` the cusp lift is `(v, s, t) ↦ (M₀ v + c₀, s + 1, t)`
and `Λ` translates `v`, so the quotient is the mapping torus `MT(g₀)` of the affine cusp map
times the collar `(0, 1)` (`cuspEndHomeo`; `t = R / im w`, deep in the cusp is `t → 0`).  This
identification is **proved**, as is that the induced map `cuspEnd R : MT(g₀) × (0,1) → X°` is
continuous and open.  Its injectivity is exactly the precise invariance of the horoball under
`⟨a₀⟩ ≤ Γ` (`HoroballPreciselyInvariant R`, the hypothesis P3a): the fibre half — a deck
transformation over a power of `a₀` lies in `⟨ã₀, Λ⟩` — is proved
(`mem_cuspSubgroup_of_isAffineLift_a₀_zpow`).

Everything in this module is proved; the only hypothesis is `HoroballPreciselyInvariant R`, which
enters `cuspEnd_isOpenEmbedding` and `CuspData` (`Center/Native/CuspEndData.lean`).
-/

open Matrix UpperHalfPlane Topology

noncomputable section

namespace Center.Native

/-! ## The cusp lift in rank four -/

/-- The cusp lift `ã₀ = (ã₁ ã₂)⁻¹` of the paper's deck group. -/
abbrev liftHomeo₀ : Total 4 ≃ₜ Total 4 := paperData.liftHomeo₀

theorem paperData_linRepReal_a₀ : paperData.linRepReal a₀ = M₀ℝ := by
  simp only [LatticeData.linRepReal, paperData_linRep, M₀ℝ, realMat, homologyRep_a₀]
  rfl

theorem liftHomeo₀_apply (p : Total 4) :
    liftHomeo₀ p = (baseAction a₀ p.1, M₀ℝ.mulVec p.2 + paperData.cuspShift) := by
  rw [paperData.liftHomeo₀_isAffineLift.1 p, paperData_linRepReal_a₀]

theorem toTorus_add (x y : E 4) : toTorus (x + y) = toTorus x + toTorus y := by
  funext i; simp [toTorus]

/-- The horocyclic data of a point of `ℍ × ℝ⁴`: `(v mod Λ, 2 re w)`. -/
def cuspData (p : Total 4) : Torus 4 × ℝ := (toTorus p.2, 2 * (cuspCoord p.1).re)

/-- The horocyclic height `im w` of a point of `ℍ × ℝ⁴`. -/
def cuspHeight (p : Total 4) : ℝ := (cuspCoord p.1).im

/-- The cusp lift acts on the horocyclic data as the gluing map of the mapping torus. -/
theorem cuspData_liftHomeo₀ (p : Total 4) : cuspData (liftHomeo₀ p) = glueHomeo (cuspData p) := by
  rw [liftHomeo₀_apply]
  simp only [cuspData, glueHomeo_apply, cuspMap, cuspShiftTorus]
  refine Prod.ext ?_ ?_
  · show toTorus (M₀ℝ.mulVec p.2 + paperData.cuspShift) =
      intAct M₀ (toTorus p.2) + toTorus paperData.cuspShift
    rw [intAct_toTorus, toTorus_add]; rfl
  · show 2 * (cuspCoord (baseAction a₀ p.1)).re = 2 * (cuspCoord p.1).re + 1
    rw [re_cuspCoord_ell₀]; ring

theorem cuspData_translationHomeo (l : Fin 4 → ℤ) (p : Total 4) :
    cuspData (translationHomeo l p) = cuspData p := by
  simp only [cuspData, translationHomeo_apply]
  rw [toTorus_add, show toTorus (realVec l) = 0 from toTorus_intCast l, add_zero]

theorem cuspHeight_liftHomeo₀ (p : Total 4) : cuspHeight (liftHomeo₀ p) = cuspHeight p := by
  simp only [cuspHeight, liftHomeo₀_apply]
  exact im_cuspCoord_ell₀ _

theorem cuspHeight_translationHomeo (l : Fin 4 → ℤ) (p : Total 4) :
    cuspHeight (translationHomeo l p) = cuspHeight p := rfl

theorem cuspData_liftHomeo₀_zpow (k : ℤ) (p : Total 4) :
    cuspData ((liftHomeo₀ ^ k) p) = (glueHomeo ^ k) (cuspData p) := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one]
    show cuspData ((liftHomeo₀ ^ (n : ℤ)) (liftHomeo₀ p)) =
      (glueHomeo ^ (n : ℤ)) (glueHomeo (cuspData p))
    rw [ih, cuspData_liftHomeo₀]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one]
    show cuspData ((liftHomeo₀ ^ (-(n : ℤ))) (liftHomeo₀⁻¹ p)) =
      (glueHomeo ^ (-(n : ℤ))) (glueHomeo⁻¹ (cuspData p))
    rw [ih]
    congr 1
    apply glueHomeo.injective
    show glueHomeo (cuspData (liftHomeo₀.symm p)) = glueHomeo (glueHomeo.symm (cuspData p))
    rw [← cuspData_liftHomeo₀, glueHomeo.apply_symm_apply]
    show cuspData ((liftHomeo₀ * liftHomeo₀⁻¹) p) = cuspData p
    rw [mul_inv_cancel]; rfl

/-- The gluing map of the mapping torus does not change the class in `MT(g₀)`. -/
theorem mappingTorus_mk_glueHomeo (x : Torus 4 × ℝ) :
    (Quotient.mk'' (glueHomeo x) : MappingTorus) = Quotient.mk'' x :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr
    ⟨⟨glueHomeo, ⟨Multiplicative.ofAdd 1, by simp [glueAction]⟩⟩, rfl⟩)

/-! ## The cusp subgroup `⟨ã₀, Λ⟩` -/

/-- The cusp subgroup `⟨ã₀, Λ⟩` of the deck group: the deck transformations over the cusp
stabiliser `⟨a₀⟩`. -/
def cuspSubgroup : Subgroup (Total 4 ≃ₜ Total 4) :=
  Subgroup.closure (insert liftHomeo₀ (Set.range translationHomeo))

theorem liftHomeo₀_mem_cuspSubgroup : liftHomeo₀ ∈ cuspSubgroup :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem translationHomeo_mem_cuspSubgroup (l : Fin 4 → ℤ) : translationHomeo l ∈ cuspSubgroup :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩)

theorem cuspSubgroup_le_deckGroup : cuspSubgroup ≤ DeckGroup := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro e he
  rcases Set.mem_insert_iff.mp he with rfl | ⟨l, rfl⟩
  · exact paperData.liftHomeo₀_mem
  · exact paperData.translationHomeo_mem l

/-- The class of the horocyclic data and the height are invariant under the cusp subgroup. -/
theorem cuspData_mk_eq_of_mem {g : Total 4 ≃ₜ Total 4} (hg : g ∈ cuspSubgroup) (p : Total 4) :
    (Quotient.mk'' (cuspData (g p)) : MappingTorus) = Quotient.mk'' (cuspData p) ∧
      cuspHeight (g p) = cuspHeight p := by
  revert p
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro p
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨l, rfl⟩
    · exact ⟨by rw [cuspData_liftHomeo₀, mappingTorus_mk_glueHomeo], cuspHeight_liftHomeo₀ p⟩
    · exact ⟨by rw [cuspData_translationHomeo], cuspHeight_translationHomeo l p⟩
  | one => intro p; exact ⟨rfl, rfl⟩
  | mul x y _ _ hx hy =>
    intro p
    obtain ⟨h1, h2⟩ := hx (y p)
    obtain ⟨h3, h4⟩ := hy p
    exact ⟨h1.trans h3, h2.trans h4⟩
  | inv x _ hx =>
    intro p
    obtain ⟨h1, h2⟩ := hx (x⁻¹ p)
    have e : x (x⁻¹ p) = p := x.apply_symm_apply p
    rw [e] at h1 h2
    exact ⟨h1.symm, h2.symm⟩

/-! ## The horoball part of the total space and its quotient -/

/-- The part of `ℍ × ℝ⁴` over the horoball `B_R`. -/
abbrev HoroTotal (R : ℝ) : Type := {p : Total 4 // p.1 ∈ horoball R}

theorem HoroTotal.height_pos {R : ℝ} (p : HoroTotal R) : 0 < cuspHeight p.1 := im_pos _

theorem HoroTotal.lt_height {R : ℝ} (p : HoroTotal R) : R < cuspHeight p.1 := p.2

theorem isOpen_horoTotal (R : ℝ) : IsOpen {p : Total 4 | p.1 ∈ horoball R} :=
  (isOpen_horoball R).preimage continuous_fst

/-- The cusp subgroup acts on the horoball part. -/
instance (R : ℝ) : MulAction cuspSubgroup (HoroTotal R) where
  smul g p := ⟨(g : Total 4 ≃ₜ Total 4) p.1, by
    show R < (cuspCoord ((g : Total 4 ≃ₜ Total 4) p.1).1).im
    have h := (cuspData_mk_eq_of_mem g.2 p.1).2
    simp only [cuspHeight] at h
    rw [h]; exact p.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

theorem HoroTotal.smul_val {R : ℝ} (g : cuspSubgroup) (p : HoroTotal R) :
    (g • p).1 = (g : Total 4 ≃ₜ Total 4) p.1 := rfl

instance (R : ℝ) : ContinuousConstSMul cuspSubgroup (HoroTotal R) :=
  ⟨fun g => ((g : Total 4 ≃ₜ Total 4).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The cusp end `(B_R × ℝ⁴) / ⟨ã₀, Λ⟩`. -/
abbrev CuspEnd (R : ℝ) := MulAction.orbitRel.Quotient cuspSubgroup (HoroTotal R)

/-- The quotient map `B_R × ℝ⁴ → CuspEnd R`. -/
def cuspEndMk (R : ℝ) : HoroTotal R → CuspEnd R := Quotient.mk _

theorem continuous_cuspEndMk (R : ℝ) : Continuous (cuspEndMk R) := continuous_quotient_mk'

theorem isOpenMap_cuspEndMk (R : ℝ) : IsOpenMap (cuspEndMk R) := isOpenMap_quotient_mk'_mul

theorem cuspEndMk_surjective (R : ℝ) : Function.Surjective (cuspEndMk R) :=
  Quotient.mk_surjective

/-- A lift of an open map to a quotient is open. -/
theorem isOpenMap_quotient_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Setoid X} {f : X → Y} (hf : IsOpenMap f) (h : ∀ a b, a ≈ b → f a = f b) :
    IsOpenMap (Quotient.lift f h) := by
  intro U hU
  have : Quotient.lift f h '' U = f '' (Quotient.mk s ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Quotient.ind with
      | _ x => exact ⟨x, hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quotient.mk s x, hx, rfl⟩
  rw [this]
  exact hf _ (continuous_quotient_mk'.isOpen_preimage U hU)

/-! ## The map to the open center -/

/-- The map `CuspEnd R → X°` induced by the inclusion `B_R × ℝ⁴ ⊆ ℍ × ℝ⁴`. -/
def cuspEndToOpen (R : ℝ) : CuspEnd R → OpenCenter :=
  Quotient.lift (fun p : HoroTotal R => openCenterMk p.1) fun p q hpq => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hpq
    rw [← hg]
    exact paperData.openCenterMk_smul ⟨g, cuspSubgroup_le_deckGroup g.2⟩ q.1

theorem cuspEndToOpen_mk (R : ℝ) (p : HoroTotal R) :
    cuspEndToOpen R (cuspEndMk R p) = openCenterMk p.1 := rfl

theorem continuous_cuspEndToOpen (R : ℝ) : Continuous (cuspEndToOpen R) :=
  (paperData.continuous_openCenterMk.comp continuous_subtype_val).quotient_lift _

theorem isOpenMap_cuspEndToOpen (R : ℝ) : IsOpenMap (cuspEndToOpen R) :=
  isOpenMap_quotient_lift
    (paperData.isOpenMap_openCenterMk.comp (isOpen_horoTotal R).isOpenMap_subtype_val) _

/-- Powers of an affine lift are affine lifts. -/
theorem LatticeData.isAffineLift_zpow {n : ℕ} (D : LatticeData n) {e : Total n ≃ₜ Total n} {g : Γ}
    {c : E n} (h : D.IsAffineLift e g c) (k : ℤ) : ∃ c', D.IsAffineLift (e ^ k) (g ^ k) c' := by
  induction k using Int.induction_on with
  | zero => exact ⟨0, by simpa using D.isAffineLift_one⟩
  | succ n ih =>
    obtain ⟨c', hc'⟩ := ih
    exact ⟨_, by rw [zpow_add_one, zpow_add_one]; exact D.isAffineLift_mul hc' h⟩
  | pred n ih =>
    obtain ⟨c', hc'⟩ := ih
    exact ⟨_, by rw [zpow_sub_one, zpow_sub_one]; exact D.isAffineLift_mul hc' (D.isAffineLift_inv h)⟩

/-- An affine lift of `1` is a lattice translation. -/
theorem LatticeData.eq_translationHomeo_of_isAffineLift_one {n : ℕ} (D : LatticeData n)
    {e : Total n ≃ₜ Total n} {c : E n} (h : D.IsAffineLift e 1 c) :
    ∃ l : Fin n → ℤ, e = translationHomeo l := by
  obtain ⟨m, hm⟩ := D.exists_int_of_isAffineLift h (D.translationHomeo_isAffineLift 0)
  refine ⟨m, D.eq_of_isAffineLift h ?_⟩
  have : c = realVec m := by
    rw [hm]; funext i; simp [realVec]
  rw [this]
  exact D.translationHomeo_isAffineLift m

/-- The fibre half of embeddedness: a deck transformation over a power of the cusp loop lies in
the cusp subgroup. -/
theorem mem_cuspSubgroup_of_isAffineLift_a₀_zpow {e : Total 4 ≃ₜ Total 4} {k : ℤ} {c : E 4}
    (h : paperData.IsAffineLift e (a₀ ^ k) c) : e ∈ cuspSubgroup := by
  obtain ⟨c', hc'⟩ := paperData.isAffineLift_zpow paperData.liftHomeo₀_isAffineLift k
  have h1 := paperData.isAffineLift_mul (paperData.isAffineLift_inv hc') h
  rw [inv_mul_cancel] at h1
  obtain ⟨l, hl⟩ := paperData.eq_translationHomeo_of_isAffineLift_one h1
  have : e = liftHomeo₀ ^ k * translationHomeo l := by
    rw [← hl, mul_inv_cancel_left]
  rw [this]
  exact mul_mem (zpow_mem liftHomeo₀_mem_cuspSubgroup k) (translationHomeo_mem_cuspSubgroup l)

/-- Under precise invariance of the horoball, the cusp end embeds in the open center. -/
theorem cuspEndToOpen_injective {R : ℝ} (hR : HoroballPreciselyInvariant R) :
    Function.Injective (cuspEndToOpen R) := by
  intro x y hxy
  induction x using Quotient.ind with
  | _ p =>
  induction y using Quotient.ind with
  | _ q =>
  obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hxy)
  obtain ⟨g, c, hl⟩ := paperData.deckGroup_le_affineLift e.2
  rw [LatticeData.deckGroup_smul_def, hl.1] at he
  have hbase : baseAction g q.1.1 = p.1.1 := congrArg Prod.fst he
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hR g q.1.1 q.2 (hbase ▸ p.2))
  subst hk
  refine Quotient.sound (MulAction.mem_orbit_iff.mpr
    ⟨⟨e, mem_cuspSubgroup_of_isAffineLift_a₀_zpow hl⟩, Subtype.ext ?_⟩)
  rw [HoroTotal.smul_val, hl.1]
  exact he

/-! ## Horocyclic coordinates on the horoball part -/

/-- The unit interval parameter of the collars. -/
abbrev Collar := Set.Ioo (0 : ℝ) 1

/-- The point `z` of `ℍ` with horocyclic coordinate `w = s/2 + i R/t`. -/
def horoPoint (R : ℝ) (hR : 0 < R) (s : ℝ) (t : Collar) : ℍ :=
  cuspCoord.symm (UpperHalfPlane.mk (((s / 2 : ℝ) : ℂ) + ((R / t : ℝ) : ℂ) * Complex.I)
    (by simp; exact div_pos hR t.2.1))

theorem cuspCoord_horoPoint (R : ℝ) (hR : 0 < R) (s : ℝ) (t : Collar) :
    (cuspCoord (horoPoint R hR s t) : ℂ) = ((s / 2 : ℝ) : ℂ) + ((R / t : ℝ) : ℂ) * Complex.I := by
  simp only [horoPoint, Homeomorph.apply_symm_apply, UpperHalfPlane.coe_mk]

theorem re_cuspCoord_horoPoint (R : ℝ) (hR : 0 < R) (s : ℝ) (t : Collar) :
    (cuspCoord (horoPoint R hR s t)).re = s / 2 := by
  rw [← UpperHalfPlane.coe_re, cuspCoord_horoPoint]; simp

theorem im_cuspCoord_horoPoint (R : ℝ) (hR : 0 < R) (s : ℝ) (t : Collar) :
    (cuspCoord (horoPoint R hR s t)).im = R / t := by
  rw [← UpperHalfPlane.coe_im, cuspCoord_horoPoint]; simp

theorem horoPoint_mem_horoball (R : ℝ) (hR : 0 < R) (s : ℝ) (t : Collar) :
    horoPoint R hR s t ∈ horoball R := by
  rw [mem_horoball_iff, im_cuspCoord_horoPoint, lt_div_iff₀ t.2.1]
  exact mul_lt_of_lt_one_right hR t.2.2

theorem Continuous.horoPoint (R : ℝ) (hR : 0 < R) {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → Collar} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => horoPoint R hR (f x) (g x) := by
  refine cuspCoord.symm.continuous.comp (Continuous.upperHalfPlaneMk ?_ _)
  refine (Complex.continuous_ofReal.comp (hf.div_const 2)).add
    ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
  exact continuous_const.div (continuous_subtype_val.comp hg) fun x => (g x).2.1.ne'

/-- The horocyclic coordinates `(z, v) ↦ ((v, 2 re w), R / im w)` on the horoball part. -/
def horoCoordFun (R : ℝ) (hR : 0 < R) (p : HoroTotal R) : (E 4 × ℝ) × Collar :=
  ((p.1.2, 2 * (cuspCoord p.1.1).re),
    ⟨R / (cuspCoord p.1.1).im, div_pos hR (im_pos _), (div_lt_one (im_pos _)).mpr p.2⟩)

/-- The inverse horocyclic coordinates. -/
def horoCoordInv (R : ℝ) (hR : 0 < R) (q : (E 4 × ℝ) × Collar) : HoroTotal R :=
  ⟨(horoPoint R hR q.1.2 q.2, q.1.1), horoPoint_mem_horoball R hR _ _⟩

theorem horoCoordInv_horoCoordFun (R : ℝ) (hR : 0 < R) (p : HoroTotal R) :
    horoCoordInv R hR (horoCoordFun R hR p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply cuspCoord.injective
  apply UpperHalfPlane.ext_re_im
  · show (cuspCoord (horoPoint R hR (2 * (cuspCoord p.1.1).re) _)).re = _
    rw [re_cuspCoord_horoPoint]; ring
  · show (cuspCoord (horoPoint R hR (2 * (cuspCoord p.1.1).re) _)).im = _
    rw [im_cuspCoord_horoPoint]
    show R / (R / (cuspCoord p.1.1).im) = _
    exact div_div_cancel₀ hR.ne'

theorem horoCoordFun_horoCoordInv (R : ℝ) (hR : 0 < R) (q : (E 4 × ℝ) × Collar) :
    horoCoordFun R hR (horoCoordInv R hR q) = q := by
  refine Prod.ext (Prod.ext rfl ?_) (Subtype.ext ?_)
  · show 2 * (cuspCoord (horoPoint R hR q.1.2 q.2)).re = q.1.2
    rw [re_cuspCoord_horoPoint]; ring
  · show R / (cuspCoord (horoPoint R hR q.1.2 q.2)).im = (q.2 : ℝ)
    rw [im_cuspCoord_horoPoint]
    exact div_div_cancel₀ hR.ne'

theorem continuous_horoCoordFun (R : ℝ) (hR : 0 < R) : Continuous (horoCoordFun R hR) := by
  have h1 : Continuous fun p : HoroTotal R => p.1.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : HoroTotal R => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hc : Continuous fun p : HoroTotal R => cuspCoord p.1.1 := cuspCoord.continuous.comp h1
  refine (h2.prodMk (continuous_const.mul (UpperHalfPlane.continuous_re.comp hc))).prodMk ?_
  exact (continuous_const.div (UpperHalfPlane.continuous_im.comp hc)
    fun p => (im_pos _).ne').subtype_mk _

theorem continuous_horoCoordInv (R : ℝ) (hR : 0 < R) : Continuous (horoCoordInv R hR) :=
  Continuous.subtype_mk (Continuous.prodMk
    (Continuous.horoPoint R hR (continuous_snd.comp continuous_fst) continuous_snd)
    (continuous_fst.comp continuous_fst)) _

/-- Horocyclic coordinates on the horoball part, as a homeomorphism. -/
def horoCoord (R : ℝ) (hR : 0 < R) : HoroTotal R ≃ₜ (E 4 × ℝ) × Collar where
  toFun := horoCoordFun R hR
  invFun := horoCoordInv R hR
  left_inv := horoCoordInv_horoCoordFun R hR
  right_inv := horoCoordFun_horoCoordInv R hR
  continuous_toFun := continuous_horoCoordFun R hR
  continuous_invFun := continuous_horoCoordInv R hR

theorem horoCoord_apply (R : ℝ) (hR : 0 < R) (p : HoroTotal R) :
    horoCoord R hR p = horoCoordFun R hR p := rfl

/-! ## The identification with `MT(g₀) × (0,1)` -/

theorem isOpenMap_toTorus : IsOpenMap (toTorus : E 4 → Torus 4) :=
  IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem continuous_toTorus : Continuous (toTorus : E 4 → Torus 4) :=
  continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)

/-- The projection `(ℝ⁴ × ℝ) × (0,1) → MT(g₀) × (0,1)`. -/
def torusProj : (E 4 × ℝ) × Collar → MappingTorus × Collar :=
  Prod.map (fun q => (Quotient.mk'' (toTorus q.1, q.2) : MappingTorus)) id

theorem isOpenMap_torusProj : IsOpenMap torusProj :=
  ((isOpenMap_quotient_mk'_mul (Γ := MonoidHom.range glueAction)).comp
    (isOpenMap_toTorus.prodMap IsOpenMap.id)).prodMap IsOpenMap.id

theorem continuous_torusProj : Continuous torusProj :=
  (continuous_quotient_mk'.comp (continuous_toTorus.prodMap continuous_id)).prodMap continuous_id

/-- The parametrisation `B_R × ℝ⁴ → MT(g₀) × (0,1)`. -/
def cuspEndParam (R : ℝ) (hR : 0 < R) : HoroTotal R → MappingTorus × Collar :=
  torusProj ∘ horoCoord R hR

theorem cuspEndParam_apply (R : ℝ) (hR : 0 < R) (p : HoroTotal R) :
    cuspEndParam R hR p = (Quotient.mk'' (cuspData p.1),
      ⟨R / cuspHeight p.1, div_pos hR (im_pos _), (div_lt_one (im_pos _)).mpr p.2⟩) := rfl

theorem continuous_cuspEndParam (R : ℝ) (hR : 0 < R) : Continuous (cuspEndParam R hR) :=
  continuous_torusProj.comp (horoCoord R hR).continuous

theorem isOpenMap_cuspEndParam (R : ℝ) (hR : 0 < R) : IsOpenMap (cuspEndParam R hR) :=
  isOpenMap_torusProj.comp (horoCoord R hR).isOpenMap

theorem cuspEndParam_smul (R : ℝ) (hR : 0 < R) (g : cuspSubgroup) (p : HoroTotal R) :
    cuspEndParam R hR (g • p) = cuspEndParam R hR p := by
  obtain ⟨h1, h2⟩ := cuspData_mk_eq_of_mem g.2 p.1
  rw [cuspEndParam_apply, cuspEndParam_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact h1
  · show R / cuspHeight (g • p).1 = R / cuspHeight p.1
    rw [HoroTotal.smul_val, h2]

/-- The parametrisation descends to the cusp end. -/
def cuspEndParamQuot (R : ℝ) (hR : 0 < R) : CuspEnd R → MappingTorus × Collar :=
  Quotient.lift (cuspEndParam R hR) fun p q hpq => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hpq
    rw [← hg, cuspEndParam_smul]

theorem cuspEndParamQuot_mk (R : ℝ) (hR : 0 < R) (p : HoroTotal R) :
    cuspEndParamQuot R hR (cuspEndMk R p) = cuspEndParam R hR p := rfl

theorem continuous_cuspEndParamQuot (R : ℝ) (hR : 0 < R) : Continuous (cuspEndParamQuot R hR) :=
  (continuous_cuspEndParam R hR).quotient_lift _

theorem isOpenMap_cuspEndParamQuot (R : ℝ) (hR : 0 < R) : IsOpenMap (cuspEndParamQuot R hR) :=
  isOpenMap_quotient_lift (isOpenMap_cuspEndParam R hR) _

theorem toTorus_surjective : Function.Surjective (toTorus : E 4 → Torus 4) := by
  intro x
  have : ∀ i, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = x i := fun i => QuotientAddGroup.mk_surjective (x i)
  choose r hr using this
  exact ⟨r, funext hr⟩

theorem cuspEndParamQuot_surjective (R : ℝ) (hR : 0 < R) :
    Function.Surjective (cuspEndParamQuot R hR) := by
  rintro ⟨m, t⟩
  induction m using Quotient.ind with
  | _ x =>
  obtain ⟨v, hv⟩ := toTorus_surjective x.1
  refine ⟨cuspEndMk R ((horoCoord R hR).symm ((v, x.2), t)), ?_⟩
  rw [cuspEndParamQuot_mk, cuspEndParam, Function.comp_apply, Homeomorph.apply_symm_apply]
  show (Quotient.mk'' (toTorus v, x.2), t) = (Quotient.mk'' x, t)
  rw [hv]

theorem cuspEndParamQuot_injective (R : ℝ) (hR : 0 < R) :
    Function.Injective (cuspEndParamQuot R hR) := by
  intro x y hxy
  induction x using Quotient.ind with
  | _ p =>
  induction y using Quotient.ind with
  | _ q =>
  change cuspEndParam R hR p = cuspEndParam R hR q at hxy
  rw [cuspEndParam_apply, cuspEndParam_apply] at hxy
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg (fun z : MappingTorus × Collar => (z.2 : ℝ)) hxy
  simp only at h1 h2
  have hh : cuspHeight p.1 = cuspHeight q.1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv] at h2
    exact inv_inj.mp (mul_left_cancel₀ hR.ne' h2)
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h1)
  obtain ⟨g, k, rfl⟩ := g
  simp only [glueAction, zpowersHom_apply] at hg
  change (glueHomeo ^ k.toAdd) (cuspData q.1) = cuspData p.1 at hg
  rw [← cuspData_liftHomeo₀_zpow] at hg
  -- `q' := ã₀^k q` has the horocyclic data and the height of `p`.
  set q' : Total 4 := (liftHomeo₀ ^ k.toAdd) q.1 with hq'
  have hheight : cuspHeight q' = cuspHeight p.1 := by
    rw [hh, hq']
    exact (cuspData_mk_eq_of_mem (zpow_mem liftHomeo₀_mem_cuspSubgroup _) q.1).2
  have hbase : q'.1 = p.1.1 := by
    apply cuspCoord.injective
    apply UpperHalfPlane.ext_re_im
    · have := congrArg Prod.snd hg
      simp only [cuspData] at this
      linarith
    · exact hheight
  have hfib : toTorus q'.2 = toTorus p.1.2 := congrArg Prod.fst hg
  obtain ⟨m, hm⟩ := exists_int_of_toTorus_eq hfib.symm
  have hp : p.1 = translationHomeo m q' := by
    rw [translationHomeo_apply]
    exact Prod.ext hbase.symm hm
  refine Quotient.sound (MulAction.mem_orbit_iff.mpr
    ⟨⟨translationHomeo m * liftHomeo₀ ^ k.toAdd,
      mul_mem (translationHomeo_mem_cuspSubgroup m) (zpow_mem liftHomeo₀_mem_cuspSubgroup _)⟩,
      Subtype.ext ?_⟩)
  rw [HoroTotal.smul_val, hp]
  rfl

/-- The cusp end is `MT(g₀) × (0,1)`: the horocyclic coordinates descend to a homeomorphism. -/
def cuspEndHomeo (R : ℝ) (hR : 0 < R) : CuspEnd R ≃ₜ MappingTorus × Collar :=
  (Equiv.ofBijective (cuspEndParamQuot R hR)
    ⟨cuspEndParamQuot_injective R hR, cuspEndParamQuot_surjective R hR⟩).toHomeomorphOfContinuousOpen
    (continuous_cuspEndParamQuot R hR) (isOpenMap_cuspEndParamQuot R hR)

theorem cuspEndHomeo_apply (R : ℝ) (hR : 0 < R) (x : CuspEnd R) :
    cuspEndHomeo R hR x = cuspEndParamQuot R hR x := rfl

/-! ## The cusp end in the open center -/

/-- The cusp end `MT(g₀) × (0,1) → X°`: the paper's identification `φ₀` of the end of the
open center with the mapping torus times a collar. -/
def cuspEnd (R : ℝ) (hR : 0 < R) : MappingTorus × Collar → OpenCenter :=
  cuspEndToOpen R ∘ (cuspEndHomeo R hR).symm

theorem continuous_cuspEnd (R : ℝ) (hR : 0 < R) : Continuous (cuspEnd R hR) :=
  (continuous_cuspEndToOpen R).comp (cuspEndHomeo R hR).symm.continuous

theorem isOpenMap_cuspEnd (R : ℝ) (hR : 0 < R) : IsOpenMap (cuspEnd R hR) :=
  (isOpenMap_cuspEndToOpen R).comp (cuspEndHomeo R hR).symm.isOpenMap

theorem cuspEnd_cuspEndHomeo (R : ℝ) (hR : 0 < R) (p : HoroTotal R) :
    cuspEnd R hR (cuspEndHomeo R hR (cuspEndMk R p)) = openCenterMk p.1 := by
  rw [cuspEnd, Function.comp_apply, Homeomorph.symm_apply_apply]
  rfl

/-- Under precise invariance of the horoball, the cusp end is an open embedding (the cusp half
of the old placeholder P3). -/
theorem cuspEnd_isOpenEmbedding {R : ℝ} (hR : 0 < R) (hP : HoroballPreciselyInvariant R) :
    IsOpenEmbedding (cuspEnd R hR) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_cuspEnd R hR)
    ((cuspEndToOpen_injective hP).comp (cuspEndHomeo R hR).symm.injective) (isOpenMap_cuspEnd R hR)

/-- The inner half `t < 1/2` of the cusp end is the image of the deeper horoball `B_{2R}`. -/
theorem cuspEnd_image_inner (R : ℝ) (hR : 0 < R) :
    cuspEnd R hR '' {q | (q.2 : ℝ) < 1 / 2} = openCenterMk '' {p : Total 4 | p.1 ∈ horoball (2 * R)} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨y, rfl⟩ := (cuspEndHomeo R hR).surjective q
    induction y using Quotient.ind with
    | _ p =>
    change cuspEndHomeo R hR (cuspEndMk R p) ∈ _ at hq
    change cuspEnd R hR (cuspEndHomeo R hR (cuspEndMk R p)) ∈ _
    rw [cuspEnd_cuspEndHomeo]
    refine ⟨p.1, ?_, rfl⟩
    change R / cuspHeight p.1 < 1 / 2 at hq
    have hq' : R / cuspHeight p.1 < 1 / 2 := hq
    show 2 * R < cuspHeight p.1
    rw [div_lt_iff₀ (HoroTotal.height_pos p)] at hq'
    linarith
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1 ∈ horoball R := by
      show R < (cuspCoord p.1).im
      have : 2 * R < (cuspCoord p.1).im := hp
      linarith
    refine ⟨cuspEndHomeo R hR (cuspEndMk R ⟨p, hp'⟩), ?_, cuspEnd_cuspEndHomeo R hR ⟨p, hp'⟩⟩
    change R / cuspHeight p < 1 / 2
    have : 2 * R < cuspHeight p := hp
    rw [div_lt_iff₀ (show (0 : ℝ) < cuspHeight p from im_pos _)]
    linarith

/-- The closed inner half `t ≤ 1/2` of the cusp end is the image of the closed horoball
`{im w ≥ 2R}`. -/
theorem cuspEnd_image_inner_le (R : ℝ) (hR : 0 < R) :
    cuspEnd R hR '' {q | (q.2 : ℝ) ≤ 1 / 2} = openCenterMk '' {p : Total 4 | 2 * R ≤ cuspHeight p} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨y, rfl⟩ := (cuspEndHomeo R hR).surjective q
    induction y using Quotient.ind with
    | _ p =>
    change cuspEndHomeo R hR (cuspEndMk R p) ∈ _ at hq
    change cuspEnd R hR (cuspEndHomeo R hR (cuspEndMk R p)) ∈ _
    rw [cuspEnd_cuspEndHomeo]
    refine ⟨p.1, ?_, rfl⟩
    change R / cuspHeight p.1 ≤ 1 / 2 at hq
    show 2 * R ≤ cuspHeight p.1
    rw [div_le_iff₀ (HoroTotal.height_pos p)] at hq
    linarith
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1 ∈ horoball R := by
      show R < (cuspCoord p.1).im
      have : 2 * R ≤ cuspHeight p := hp
      change 2 * R ≤ (cuspCoord p.1).im at this
      linarith
    refine ⟨cuspEndHomeo R hR (cuspEndMk R ⟨p, hp'⟩), ?_, cuspEnd_cuspEndHomeo R hR ⟨p, hp'⟩⟩
    change R / cuspHeight p ≤ 1 / 2
    have : 2 * R ≤ cuspHeight p := hp
    rw [div_le_iff₀ (show (0 : ℝ) < cuspHeight p from im_pos _)]
    linarith

end Center.Native
