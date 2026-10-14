/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Center.Native.Smooth.OpenCenter
import Center.Native.Smooth.ToricCap
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Lib.Geometry.Manifold.ContMDiff.Descent
import Center.Native.ToricCap.CuspData

/-!
# The overlap of the open center and the toric cap is smooth: the forward direction

The closed center `X_0 = X° ∪ N₀` is glued along the cusp end `cuspEnd R : MT(g₀) × (0,1) → X°`
and the collar `collar : MT(g₀) × (0,1) → N₀`; the transition `collar ∘ cuspEnd⁻¹` from the
cusp end of `X°` to the torus part of `N₀` lifts to the universal covers as
`overlapLift = torusMk ∘ affineParam ∘ horoParam : ℍ × ℝ⁴ → Y_{<1}` (the collar through the
horocyclic coordinates, `Center/Native/ToricCap/FundamentalGroup.lean`): with `w = cuspCoord z`,
`(z, v) ↦ (v, 2 re w, R / im w) ↦ exp (logarithmic coordinates) ↦ the torus point`.  Every step
is real-analytic (`contMDiff_overlapLift`), so the transition is smooth on the cusp end
(`contMDiffOn_transitionLR`) by descent through the covering `ℍ × ℝ⁴ → X°`.

The inverse direction is `Center/Native/Smooth/OverlapInverse.lean`.
-/

open Set Function Manifold Topology Complex

open scoped ContDiff UpperHalfPlane MatrixGroups

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## The framing shear at `ℓ = 0` is the identity -/

theorem shearVector_zero (s : ℝ) : shearVector 0 s = 0 := by
  funext i
  fin_cases i <;> simp [shearVector]

theorem cuspShear_zero (m : MappingTorus) : cuspShear 0 m = m :=
  Quotient.inductionOn' m fun p => by
    rw [cuspShear_mk]
    congr 1
    rw [shearHomeo_apply, shearVector_zero]
    refine Prod.ext ?_ rfl
    show p.1 + toTorus 0 = p.1
    rw [show (0 : Fin 4 → ℝ) = 0 - 0 by simp, toTorus_sub, sub_self, add_zero]

theorem shearedCollar_zero (C : CuspData) (q : MappingTorus × Collar) :
    C.toCuspCapData.shearedCollar 0 q = C.collar q := by
  simp only [CuspCapData.shearedCollar, cuspShearHomeo_symm_apply, neg_zero, cuspShear_zero]
  rfl

/-! ## The parametrisation is smooth -/

/-- The real coordinates are smooth into `ℂ`. -/
theorem contDiff_ofReal_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem contDiffOn_logHeight :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => logHeight q.1 q.2) {q | 0 < q.2} := by
  unfold logHeight
  refine ContDiffOn.add ?_ ?_
  · refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    exact Real.contDiffOn_log.comp contDiff_snd.contDiffOn fun q hq => hq.ne'
  · exact ((contDiff_const.mul (contDiff_ofReal_comp contDiff_fst)).mul contDiff_const).contDiffOn

theorem contDiffOn_logParam : ContDiffOn ℝ ∞ logParam posRadius := by
  have hL : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ × ℝ => logHeight p.2.1 p.2.2) posRadius :=
    contDiffOn_logHeight.comp contDiff_snd.contDiffOn fun p hp => hp
  unfold logParam
  refine contDiffOn_pi.mpr fun k => ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine ContDiffOn.sub ?_ ((contDiff_ofReal_comp (by fun_prop)).contDiffOn.mul hL)
    exact ((contDiff_const.mul (contDiff_ofReal_comp (by fun_prop))).mul contDiff_const).contDiffOn
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    refine ContDiffOn.add ?_ ((contDiff_ofReal_comp (by fun_prop)).contDiffOn.mul hL)
    exact ((contDiff_const.mul (contDiff_ofReal_comp (by fun_prop))).mul contDiff_const).contDiffOn
  · simpa using hL

theorem contDiffOn_param : ContDiffOn ℝ ∞ param posRadius :=
  contDiffOn_pi.mpr fun k =>
    Complex.contDiff_exp.comp_contDiffOn ((contDiff_apply ℝ ℂ k).comp_contDiffOn contDiffOn_logParam)

theorem contDiff_isotopy : ContDiff ℝ ∞ isotopy := by
  unfold isotopy
  fun_prop

theorem contDiffOn_affineParam : ContDiffOn ℝ ∞ affineParam posRadius :=
  contDiffOn_param.comp (f := fun p : (Fin 4 → ℝ) × ℝ × ℝ => (p.1 + isotopy p.2.1, p.2.1, p.2.2))
    (ContDiff.contDiffOn (by
      refine ContDiff.prodMk (contDiff_fst.add (contDiff_isotopy.comp (contDiff_fst.comp contDiff_snd)))
        (contDiff_snd)))
    fun p hp => hp

/-! ## The torus coordinates and the torus point are smooth -/

/-- The monomial coordinates `u ↦ (χ^{dual σ i}(u))ᵢ` of `torusMk`. -/
theorem contDiffOn_monomial (m : M) :
    ContDiffOn ℝ ∞ (fun u : Fin 3 → ℂ => monomial u m) {u | ∀ k, u k ≠ 0} := by
  intro u hu
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiffAt ℂ ∞ (fun u : Fin 3 → ℂ => monomial u m) u := by
    unfold monomial
    refine contDiffAt_prod fun k _ => ?_
    exact (contDiffAt_zpow_complex (m k) (Or.inl (hu k)) ∞).comp u
      (contDiff_apply ℂ ℂ k).contDiffAt
  exact h.restrict_scalars ℝ

theorem contMDiffOn_torusMk :
    ContMDiffOn (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      torusMk {u | ∀ k, u k ≠ 0} := by
  have h : ContDiffOn ℝ ∞ (fun u : Fin 3 → ℂ => fun i => monomial u (dual baseCone i))
      {u | ∀ k, u k ≠ 0} :=
    contDiffOn_pi.mpr fun i => contDiffOn_monomial _
  exact (contMDiff_chart baseCone).comp_contMDiffOn h.contMDiffOn

/-! ## The lift of the overlap -/

variable (R : ℝ)

/-- The horocyclic parameters `(v, 2 re w, R / im w)` of a point `(z, v)`, `w = cuspCoord z`. -/
def horoParam (p : Total 4) : (Fin 4 → ℝ) × ℝ × ℝ :=
  (p.2, 2 * (cuspCoord p.1).re, R / (cuspCoord p.1).im)

/-- The lift of the overlap `collar ∘ cuspEnd⁻¹` to the universal covers,
`torusMk ∘ affineParam ∘ horoParam : ℍ × ℝ⁴ → Y`. -/
def overlapLift (p : Total 4) : Threefold := torusMk (affineParam (horoParam R p))

theorem overlapLift_eq (hR : 0 < R) (p : HoroTotal R) :
    overlapLift R p.1 = (collarLiftHoro R hR p).1 := rfl

theorem horoParam_mem_posRadius (p : Total 4) (hR : 0 < R) : horoParam R p ∈ posRadius :=
  div_pos hR (UpperHalfPlane.im_pos _)

/-- The horocyclic parameters in the chart of `ℍ × ℝ⁴`. -/
def horoParamChart (w : ModelSpace) : (Fin 4 → ℝ) × ℝ × ℝ :=
  (fibreEquiv.symm (w 1, w 2), 2 * (mobius cuspCoordMat (w 0)).re,
    R / (mobius cuspCoordMat (w 0)).im)

theorem coe_cuspCoord (z : ℍ) : (cuspCoord z : ℂ) = mobius cuspCoordMat z := by
  rw [cuspCoord_apply, coe_sl_smul]

theorem mobius_im_pos (m : SL(2, ℝ)) {w : ℂ} (hw : 0 < w.im) : 0 < (mobius m w).im := by
  have := (m • (⟨w, hw⟩ : ℍ)).im_pos
  rwa [← UpperHalfPlane.coe_im, coe_sl_smul] at this

theorem horoParam_eq (p : Total 4) : horoParam R p = horoParamChart R (totalChart p) := by
  simp only [horoParam, horoParamChart, totalChart_zero, ← UpperHalfPlane.coe_re,
    ← UpperHalfPlane.coe_im, coe_cuspCoord]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem contDiffOn_horoParamChart (hR : 0 < R) :
    ContDiffOn ℝ ∞ (horoParamChart R) (range totalChart) := by
  rw [range_totalChart]
  have hm : ContDiffOn ℝ ∞ (fun w : ModelSpace => mobius cuspCoordMat (w 0)) {w | 0 < (w 0).im} :=
    (contDiffOn_mobius cuspCoordMat).comp (contDiff_apply ℝ ℂ 0).contDiffOn fun w hw => hw
  refine ContDiffOn.prodMk (ContDiff.contDiffOn ?_) (ContDiffOn.prodMk ?_ ?_)
  · exact fibreEquiv.symm.contDiff.comp ((contDiff_apply ℝ ℂ 1).prodMk (contDiff_apply ℝ ℂ 2))
  · exact contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn hm)
  · exact contDiffOn_const.div (Complex.imCLM.contDiff.comp_contDiffOn hm)
      fun w hw => (mobius_im_pos cuspCoordMat hw).ne'

theorem contMDiff_horoParam (hR : 0 < R) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ × ℝ))
      ∞ (horoParam R) :=
  contMDiff_of_total (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ × ℝ))
    (contDiffOn_horoParamChart R hR).contMDiffOn (horoParam_eq R)

/-- **The lift of the overlap is smooth.** -/
theorem contMDiff_overlapLift (hR : 0 < R) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (overlapLift R) := by
  have h1 : ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (fun p : Total 4 => affineParam (horoParam R p)) :=
    contDiffOn_affineParam.contMDiffOn.comp_contMDiff (contMDiff_horoParam R hR)
      fun p => horoParam_mem_posRadius R p hR
  exact contMDiffOn_torusMk.comp_contMDiff h1 fun p k => affineParam_ne_zero _ k

/-! ## The forward transition is smooth -/

/-- The horoball part of `ℍ × ℝ⁴` as a set. -/
def horoSet : Set (Total 4) := {p | p.1 ∈ horoball R}

theorem isOpen_horoSet : IsOpen (horoSet R) := isOpen_horoTotal R

theorem range_cuspEnd (hR : 0 < R) : range (cuspEnd R hR) = openCenterMk '' horoSet R := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := Quotient.exists_rep ((cuspEndHomeo R hR).symm q)
    refine ⟨p.1, p.2, ?_⟩
    rw [cuspEnd, Function.comp_apply, ← hp]
    rfl
  · rintro ⟨p, hp, rfl⟩
    refine ⟨cuspEndHomeo R hR (cuspEndMk R ⟨p, hp⟩), ?_⟩
    rw [cuspEnd_cuspEndHomeo]

variable (hR : 1 / 2 ≤ R)

/-- The charted structure of the cap of the toric cusp data, as an instance on the field. -/
instance instChartedSpaceToricCap : ChartedSpace ModelSpace (toricCuspData R hR).toCuspCapData.Cap :=
  Cap.instChartedSpace

instance instIsManifoldToricCap :
    IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ (toricCuspData R hR).toCuspCapData.Cap :=
  Cap.instIsManifold

/-- The forward transition `collar ∘ cuspEnd⁻¹` of the gluing `X_0 = X° ∪ N₀`, on the lift
`ℍ × ℝ⁴ ⊇ B_R × ℝ⁴`: it is `capMk ∘ overlapLift`. -/
theorem transitionLR_openCenterMk (p : HoroTotal R) :
    Glue.transitionLR (toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding
      ((toricCuspData R hR).toCuspCapData.shearedCollar 0) (openCenterMk p.1) =
      capMk ⟨overlapLift R p.1, (collarLiftHoro R (lt_of_lt_of_le one_half_pos hR) p).2⟩ := by
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  have h1 : openCenterMk p.1 =
      (toricCuspData R hR).toCuspCapData.cuspEnd (cuspEndHomeo R hR0 (cuspEndMk R p)) :=
    (cuspEnd_cuspEndHomeo R hR0 p).symm
  rw [h1]
  simp only [Glue.transitionLR, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rw [shearedCollar_zero]
  show _ = capMk (collarLiftHoro R hR0 p)
  rw [capMk_collarLiftHoro]
  rfl

/-- The horoball part as an open subset of `ℍ × ℝ⁴`; its subtype is `HoroTotal R`. -/
def horoOpens : TopologicalSpace.Opens (Total 4) := ⟨horoSet R, isOpen_horoSet R⟩

instance HoroTotal.instChartedSpace : ChartedSpace ModelSpace (HoroTotal R) :=
  inferInstanceAs (ChartedSpace ModelSpace (horoOpens R))

/-- The lift of the collar `B_R × ℝ⁴ → Y_{<1}` is smooth. -/
theorem contMDiff_collarLiftHoro (hR : 0 < R) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (collarLiftHoro R hR) := by
  rw [contMDiff_into_tube_iff]
  have h := (contMDiff_overlapLift R hR).comp (contMDiff_subtype_val (U := horoOpens R))
  exact h.congr fun p => (overlapLift_eq R hR p).symm

/-- **The forward transition is smooth on the cusp end.** -/
theorem contMDiffOn_transitionLR :
    ContMDiffOn (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (Glue.transitionLR (toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding
        ((toricCuspData R hR).toCuspCapData.shearedCollar 0))
      (range (toricCuspData R hR).toCuspCapData.cuspEnd) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  refine CoveringQuotient.contMDiffOn_of_comp_of_image isQuotientCoveringMap_openCenterMk
    (modelWithCornersSelf ℝ ModelSpace) ∞ contMDiff_deck_smul
    (toricCuspData R hR).toCuspCapData.cuspEnd_isOpenEmbedding.isOpen_range (isOpen_horoSet R)
    (range_cuspEnd R hR0).symm ?_
  refine contMDiffOn_of_contMDiff_restriction (modelWithCornersSelf ℝ ModelSpace)
    (modelWithCornersSelf ℝ ModelSpace) ∞ (horoOpens R) _ ?_
  have h := contMDiff_capMk.comp (contMDiff_collarLiftHoro R hR0)
  refine h.congr fun p => ?_
  exact transitionLR_openCenterMk R hR p

end Center.Native.ToricCap

end
