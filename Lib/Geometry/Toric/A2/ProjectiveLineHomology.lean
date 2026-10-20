/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.DiscProduct
import Lib.Geometry.Toric.A2.Surface

/-!
# The degree of the projective line

The square map `I² → ℙ¹`, `(s, t) ↦ [z : 1 - max(|Re z|, |Im z|)]` with
`z = (2s - 1) + (2t - 1)i`, collapses the boundary of the square to `[1 : 0]` and is a bijection
elsewhere (inverse `w ↦ w / (1 + max(|Re w|, |Im w|))`).  The square collar descends to a collar
of `[1 : 0]`, the two collapses are homeomorphic, and `H₂(ℙ¹) ≅ H₂(ℙ¹, [1 : 0]) ≅ H₂(I², ∂I²) ≅ ℤ`
sends the class of the pushed fundamental square to `1`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-- The point `[1 : 0]`. -/
def lineBase : CP 1 := Projectivization.mk ℂ ![1, 0] (by simp)

/-- The square map `I² × pt → ℙ¹`. -/
def squareLineMap : C((unitInterval × unitInterval) × Unit, CP 1) :=
  squareProjectiveLine.comp (Hurewicz.DegreeTwo.squareCoordinates.comp ContinuousMap.fst)

/-- The complex coordinate of a point of the square. -/
def sqComplex (p : unitInterval × unitInterval) : ℂ :=
  ((2 * p.1.1 - 1 : ℝ) : ℂ) + ((2 * p.2.1 - 1 : ℝ) : ℂ) * Complex.I

theorem sqComplex_re (p : unitInterval × unitInterval) : (sqComplex p).re = 2 * p.1.1 - 1 := by
  simp [sqComplex]

theorem sqComplex_im (p : unitInterval × unitInterval) : (sqComplex p).im = 2 * p.2.1 - 1 := by
  simp [sqComplex]

/-- The homogeneous vector of the square map. -/
def sqVec (p : unitInterval × unitInterval) : Fin 2 → ℂ := ![sqComplex p, ((1 - sqGauge p : ℝ) : ℂ)]

theorem sqVec_ne_zero (p : unitInterval × unitInterval) : sqVec p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [sqVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hg : sqGauge p = 1 := by
    have := congrArg Complex.re h1; simp at this; linarith
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  rw [sqComplex_re] at hre; rw [sqComplex_im] at him
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  unfold sqGauge at hg
  rw [hre, him] at hg
  norm_num at hg

theorem squareLineMap_apply (p : (unitInterval × unitInterval) × Unit) :
    squareLineMap p = Projectivization.mk ℂ (sqVec p.1) (sqVec_ne_zero p.1) := by
  show Projectivization.mk ℂ _ _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [sqVec, sqComplex, sqGauge, Hurewicz.DegreeTwo.squareCoordinates_zero,
      Hurewicz.DegreeTwo.squareCoordinates_one]

theorem squareLineMap_eq_base_iff (p : (unitInterval × unitInterval) × Unit) :
    squareLineMap p = lineBase ↔ sqGauge p.1 = 1 := by
  rw [squareLineMap_apply, lineBase, projMk_eq_projMk_iff]
  constructor
  · intro h
    have h01 := h 0 1
    simp only [sqVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one] at h01
    have := congrArg Complex.re h01
    simp at this
    linarith
  · intro hg i j
    fin_cases i <;> fin_cases j <;> simp [sqVec, hg]

theorem squareLineMap_eq_north (p : (unitInterval × unitInterval) × Unit) (hg : sqGauge p.1 < 1) :
    squareLineMap p = projectiveNorth (sqComplex p.1 / ((1 - sqGauge p.1 : ℝ) : ℂ)) := by
  rw [squareLineMap_apply, projMk_eq_projectiveNorth_iff]
  refine ⟨?_, rfl⟩
  simp only [sqVec, Matrix.cons_val_one, Matrix.cons_val_zero, ne_eq, Complex.ofReal_eq_zero]
  linarith

/-- The gauge of a complex number. -/
def cGauge (w : ℂ) : ℝ := max |w.re| |w.im|

theorem cGauge_nonneg (w : ℂ) : 0 ≤ cGauge w := le_trans (abs_nonneg _) (le_max_left _ _)

theorem sqInv_mem (x G : ℝ) (hx : |x| ≤ G) : (x / (1 + G) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hG : 0 ≤ G := le_trans (abs_nonneg _) hx
  have h1 : |x / (1 + G)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + G), div_le_one (by linarith)]; linarith
  have := abs_le.mp h1
  constructor <;> linarith [this.1, this.2]

/-- The inverse of the square map off the boundary. -/
def sqInv (w : ℂ) : unitInterval × unitInterval :=
  (⟨_, sqInv_mem w.re (cGauge w) (le_max_left _ _)⟩, ⟨_, sqInv_mem w.im (cGauge w) (le_max_right _ _)⟩)

theorem sqGauge_sqInv (w : ℂ) : sqGauge (sqInv w) = cGauge w / (1 + cGauge w) := by
  have hG := cGauge_nonneg w
  have hpos : (0 : ℝ) < 1 + cGauge w := by linarith
  unfold sqGauge sqInv
  simp only
  have e1 : 2 * ((w.re / (1 + cGauge w) + 1) / 2) - 1 = w.re / (1 + cGauge w) := by ring
  have e2 : 2 * ((w.im / (1 + cGauge w) + 1) / 2) - 1 = w.im / (1 + cGauge w) := by ring
  rw [e1, e2, abs_div, abs_div, abs_of_pos hpos, max_div_div_right hpos.le]
  rfl

theorem squareLineMap_sqInv (w : ℂ) : squareLineMap (sqInv w, ()) = projectiveNorth w := by
  have hG := cGauge_nonneg w
  have hpos : (0 : ℝ) < 1 + cGauge w := by linarith
  have hg : sqGauge (sqInv w) < 1 := by
    rw [sqGauge_sqInv, div_lt_one hpos]; linarith
  rw [squareLineMap_eq_north _ hg]
  congr 1
  have h1 : (1 - sqGauge (sqInv w) : ℝ) = 1 / (1 + cGauge w) := by
    rw [sqGauge_sqInv]; field_simp; ring
  show sqComplex (sqInv w) / ((1 - sqGauge (sqInv w) : ℝ) : ℂ) = w
  have hz : sqComplex (sqInv w) = w / ((1 + cGauge w : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [sqComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.div_ofReal_re, sqInv]
      ring
    · simp only [sqComplex, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.div_ofReal_im, sqInv]
      ring
  rw [h1, hz]
  have hne : ((1 + cGauge w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Complex.ofReal_div, Complex.ofReal_one]
  field_simp

theorem sq_eq_of_ratio {p p' : unitInterval × unitInterval} (hg : sqGauge p < 1) (hg' : sqGauge p' < 1)
    (e : sqComplex p / ((1 - sqGauge p : ℝ) : ℂ) = sqComplex p' / ((1 - sqGauge p' : ℝ) : ℂ)) : p = p' := by
  set c := 1 - sqGauge p with hc
  set c' := 1 - sqGauge p' with hc'
  have hcpos : 0 < c := by linarith
  have hc'pos : 0 < c' := by linarith
  have ere := congrArg Complex.re e
  have eim := congrArg Complex.im e
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, sqComplex_re, sqComplex_re] at ere
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, sqComplex_im, sqComplex_im] at eim
  set l := c' / c with hl
  have hl0 : 0 ≤ l := div_nonneg hc'pos.le hcpos.le
  have ha : 2 * p'.1.1 - 1 = l * (2 * p.1.1 - 1) := by
    rw [hl]; field_simp at ere ⊢; linarith
  have hb : 2 * p'.2.1 - 1 = l * (2 * p.2.1 - 1) := by
    rw [hl]; field_simp at eim ⊢; linarith
  have hgl : sqGauge p' = l * sqGauge p := by
    unfold sqGauge; rw [ha, hb, abs_mul, abs_mul, abs_of_nonneg hl0, mul_max_of_nonneg _ _ hl0]
  have hlc : l * c = c' := by rw [hl]; field_simp
  have hl1 : l = 1 := by
    have : l * (c + sqGauge p) = 1 := by rw [mul_add, hlc, ← hgl, hc']; ring
    rw [hc] at this; simpa using this
  rw [hl1, one_mul] at ha hb
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> linarith

theorem squareLineMap_fibre (p p' : (unitInterval × unitInterval) × Unit)
    (e : squareLineMap p = squareLineMap p') : p = p' ∨ squareLineMap p ∈ ({lineBase} : Set (CP 1)) := by
  by_cases hg : sqGauge p.1 = 1
  · exact Or.inr ((squareLineMap_eq_base_iff p).mpr hg)
  · left
    have hg1 : sqGauge p.1 < 1 := lt_of_le_of_ne (sqGauge_le_one _) hg
    have hg' : sqGauge p'.1 < 1 := by
      refine lt_of_le_of_ne (sqGauge_le_one _) fun h => hg ?_
      rw [← squareLineMap_eq_base_iff, e, squareLineMap_eq_base_iff]; exact h
    rw [squareLineMap_eq_north _ hg1, squareLineMap_eq_north _ hg'] at e
    exact Prod.ext (sq_eq_of_ratio hg1 hg' (projectiveNorth_injective e)) rfl

theorem squareLineMap_surjective : Function.Surjective squareLineMap := by
  intro c
  by_cases hc : c = lineBase
  · refine ⟨((0, 0), ()), ?_⟩
    rw [hc, squareLineMap_eq_base_iff]
    exact (mem_squareEdge_iff _).mp (Or.inl rfl)
  · have hr : c.rep 1 ≠ 0 := by
      intro h
      apply hc
      rw [← projMk_rep c, lineBase, projMk_eq_projMk_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h]
    refine ⟨(sqInv (c.rep 0 / c.rep 1), ()), ?_⟩
    rw [squareLineMap_sqInv]
    conv_rhs => rw [← projMk_rep c]
    rw [eq_comm, projMk_eq_projectiveNorth_iff]
    exact ⟨hr, rfl⟩

theorem squareLineMap_preimage : squareLineMap ⁻¹' {lineBase} = squareBoundary Unit := by
  ext p
  rw [mem_preimage, mem_singleton_iff, squareLineMap_eq_base_iff, ← mem_squareEdge_iff]
  rfl

/-! ### Projective space is Hausdorff -/

section Hausdorff

variable {n : ℕ}

/-- The squared length of a vector. -/
def vecNormSq (v : Fin (n+1) → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem vecNormSq_pos {v : Fin (n+1) → ℂ} (hv : v ≠ 0) : 0 < vecNormSq v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
  exact lt_of_lt_of_le this (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

/-- The orthogonal projector `v v* / |v|²`. -/
def vecProjector (v : Fin (n+1) → ℂ) : Fin (n+1) → Fin (n+1) → ℂ :=
  fun i j => v i * (starRingEnd ℂ) (v j) / (vecNormSq v : ℂ)

theorem vecProjector_smul (v : Fin (n+1) → ℂ) (t : ℂ) (ht : t ≠ 0) :
    vecProjector (t • v) = vecProjector v := by
  have hn : vecNormSq (t • v) = Complex.normSq t * vecNormSq v := by
    simp [vecNormSq, Complex.normSq_mul, Finset.mul_sum]
  funext i j
  simp only [vecProjector, Pi.smul_apply, smul_eq_mul, map_mul, hn, Complex.ofReal_mul]
  rw [← Complex.mul_conj t]
  have hct : (starRingEnd ℂ) t ≠ 0 := by simpa using ht
  rcases (em ((vecNormSq v : ℂ) = 0)).symm with h | h
  · field_simp
  · rw [h]; simp

/-- The projector of a line. -/
def projector : CP n → (Fin (n+1) → Fin (n+1) → ℂ) :=
  Projectivization.lift (fun v => vecProjector v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
    have ht : t ≠ 0 := by rintro rfl; exact ha (by simp)
    exact vecProjector_smul b t ht)

theorem projector_mk (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    projector (Projectivization.mk ℂ v hv) = vecProjector v := rfl

theorem continuous_projector : Continuous (projector : CP n → _) := by
  rw [continuous_CP_iff]
  show Continuous fun v : {v : Fin (n+1) → ℂ // v ≠ 0} => vecProjector v.1
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold vecProjector
  refine Continuous.div ?_ ?_ fun v => ?_
  · exact ((continuous_apply i).comp continuous_subtype_val).mul
      (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val))
  · unfold vecNormSq
    refine Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ => ?_)
    exact Complex.continuous_normSq.comp ((continuous_apply k).comp continuous_subtype_val)
  · exact_mod_cast (vecNormSq_pos v.2).ne'

theorem projector_injective : Function.Injective (projector : CP n → _) := by
  intro x y e
  induction x using Projectivization.ind with | h v hv => ?_
  induction y using Projectivization.ind with | h w hw => ?_
  rw [projector_mk, projector_mk] at e
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hvn : (vecNormSq v : ℂ) ≠ 0 := by exact_mod_cast (vecNormSq_pos hv).ne'
  have hwn : (vecNormSq w : ℂ) ≠ 0 := by exact_mod_cast (vecNormSq_pos hw).ne'
  have hcol : ∀ i, v i * (starRingEnd ℂ) (v k) / (vecNormSq v : ℂ) =
      w i * (starRingEnd ℂ) (w k) / (vecNormSq w : ℂ) := fun i => congrFun (congrFun e i) k
  have hkk := hcol k
  have hvk : v k * (starRingEnd ℂ) (v k) ≠ 0 := by
    rw [Complex.mul_conj]; exact_mod_cast (Complex.normSq_pos.mpr hk).ne'
  have hwk : w k ≠ 0 := by
    intro h; rw [h] at hkk; simp at hkk
    rcases hkk with h' | h'
    · exact hk h'
    · exact (vecNormSq_pos hv).ne' h'
  rw [projMk_eq_projMk_iff]
  intro i j
  have hi := hcol i
  have hj := hcol j
  have hcv : (starRingEnd ℂ) (v k) ≠ 0 := by simpa using hk
  have hcw : (starRingEnd ℂ) (w k) ≠ 0 := by simpa using hwk
  field_simp at hi hj
  have : v i * w j * ((starRingEnd ℂ) (v k) * (vecNormSq w : ℂ)) =
      v j * w i * ((starRingEnd ℂ) (v k) * (vecNormSq w : ℂ)) := by
    linear_combination (w j) * hi - (w i) * hj
  exact mul_right_cancel₀ (mul_ne_zero hcv hwn) this

instance t2Space_CP : T2Space (CP n) :=
  T2Space.of_injective_continuous projector_injective continuous_projector

end Hausdorff

/-! ### The collapse of the square onto the projective line -/

theorem isQuotientMap_squareLineMap : IsQuotientMap squareLineMap :=
  IsClosedMap.isQuotientMap squareLineMap.continuous.isClosedMap squareLineMap.continuous
    squareLineMap_surjective

theorem lineBase_goodPair : GoodPair ({lineBase} : Set (CP 1)) := by
  obtain ⟨U, G, hG⟩ := collar_descend isQuotientMap_squareLineMap squareLineMap_preimage
    (collar_prod Unit isCollar_square) squareLineMap_fibre
  exact goodPair_of_collar isClosed_singleton ⟨_, rfl⟩ hG

/-- `(I² × pt)/(∂I² × pt) ≅ ℙ¹/[1 : 0]`. -/
def lineQuotientHomeo : QuotientPair (squareBoundary Unit) ≃ₜ QuotientPair ({lineBase} : Set (CP 1)) :=
  quotientPairHomeo squareLineMap _ _ isClosed_singleton squareLineMap_preimage squareLineMap_surjective
    squareLineMap_fibre

theorem squareLineMap_mapsTo : Set.MapsTo squareLineMap (squareBoundary Unit) {lineBase} := by
  intro x hx; rw [← squareLineMap_preimage] at hx; exact hx

theorem squareLine_relativeMap_bijective (n : ℕ) :
    Function.Bijective (relativeMap squareLineMap (squareBoundary Unit) {lineBase} squareLineMap_mapsTo n) := by
  have hA := squareBoundary_goodPair Unit
  have hB := lineBase_goodPair
  have hn := goodPairReducedEquiv_natural squareLineMap _ _ hA hB squareLineMap_mapsTo n
  have hR : Function.Bijective (RHmap (quotientPairMap squareLineMap (squareBoundary Unit) {lineBase}
      squareLineMap_mapsTo) n) :=
    RHmap_bijective_of_homeomorph _ lineQuotientHomeo (fun w => by
      obtain ⟨x, rfl⟩ := quotientProjection_surjective w
      rfl) n
  have : (relativeMap squareLineMap (squareBoundary Unit) {lineBase} squareLineMap_mapsTo n) =
      (goodPairReducedEquiv _ hB n).symm ∘ (RHmap (quotientPairMap squareLineMap _ _
        squareLineMap_mapsTo) n) ∘ (goodPairReducedEquiv _ hA n) := by
    funext a
    simp only [Function.comp_apply]
    rw [← hn, LinearEquiv.symm_apply_apply]
  rw [this]
  exact (goodPairReducedEquiv _ hB n).symm.bijective.comp (hR.comp (goodPairReducedEquiv _ _ n).bijective)

/-- `H₂(ℙ¹) → H₂(ℙ¹, [1 : 0])` is bijective. -/
theorem lineBase_projection_bijective :
    Function.Bijective (homologyLinearMap (relativeSequence ({lineBase} : Set (CP 1))).g 2) := by
  have hS := relativeSequence_shortExact ({lineBase} : Set (CP 1))
  have hpt : ∀ k, k ≠ 0 → Subsingleton (H ({lineBase} : Set (CP 1)) k) := fun k hk =>
    SingularHomology.contractible_homology_subsingleton _ k hk
  constructor
  · rw [← LinearMap.ker_eq_bot, ← exact_at_middleHomology hS 2, LinearMap.range_eq_bot]
    refine LinearMap.ext fun a => ?_
    have ha0 : a = 0 := @Subsingleton.elim _ (hpt 2 (by norm_num)) a 0
    rw [ha0, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.range_eq_top, exact_at_rightHomology hS (n := 1), LinearMap.ker_eq_top]
    ext a
    exact @Subsingleton.elim _ (hpt 1 (by norm_num)) _ _

/-- The degree `H₂(ℙ¹) ≅ ℤ`. -/
def lineDegree : H (CP 1) 2 ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective _ lineBase_projection_bijective).trans
    ((LinearEquiv.ofBijective _ (squareLine_relativeMap_bijective 2)).symm.trans
      ((squareRelativeEquiv Unit 0).trans (SingularHomology.connectedHomologyZeroEquiv Unit)))

theorem squareLineMap_fundamental :
    inducedChain squareProjectiveLine 2 Hurewicz.DegreeTwo.fundamentalSquareChain =
      inducedChain squareLineMap 2 (squareProductChain Unit 0 (pointChain ())) := by
  have hP : pathChain orientedInterval = Hurewicz.DegreeTwo.intervalChain :=
    pathChain_congr fun _ => rfl
  simp only [squareProductChain, intervalProductChain, LinearMap.comp_apply, hP,
    Hurewicz.DegreeTwo.crossProductEdge_point_right]
  have h1 : SingularHomology.crossProductEdge unitInterval (unitInterval × Unit) 1 Hurewicz.DegreeTwo.intervalChain
      (inducedChain (SingularHomology.crossInsertRight ()) 1 Hurewicz.DegreeTwo.intervalChain) =
      inducedChain ((ContinuousMap.id unitInterval).prodMap (SingularHomology.crossInsertRight ())) 2
        Hurewicz.DegreeTwo.productSquareChain := by
    rw [Hurewicz.DegreeTwo.productSquareChain, SingularHomology.crossProductEdge_natural, inducedChain_id]
    rfl
  rw [h1, inducedChain_comp_apply, inducedChain_comp_apply, Hurewicz.DegreeTwo.fundamentalSquareChain,
    inducedChain_comp_apply]
  rfl

theorem lineDegree_projectiveLineClass : lineDegree projectiveLineClass = 1 := by
  obtain ⟨ha, hgen⟩ := squareRelative_generator Unit 0 (SingularHomology.pointCycle ())
  have hpt : (SingularHomology.pointCycle ()).1 = pointChain () := rfl
  obtain ⟨hc', hrel⟩ := relativeMap_relativeClass squareLineMap (squareBoundary Unit) {lineBase}
    squareLineMap_mapsTo 2 _ ha
  have hproj : homologyLinearMap (relativeSequence ({lineBase} : Set (CP 1))).g 2 projectiveLineClass =
      relativeClass ({lineBase} : Set (CP 1)) 2
        (inducedChain squareLineMap 2 (squareProductChain Unit 0 (SingularHomology.pointCycle ()).1)) hc' := by
    rw [projectiveLineClass]
    show (HomologicalComplex.homologyMap (cokernel.π (singularChainMap (inclusion ({lineBase} : Set (CP 1))))) 2).hom
      (ModuleHomology.cycleClass _ 2 _) = _
    rw [ModuleHomology.homologyMap_cycleClass]
    apply congrArg
    apply Subtype.ext
    rw [ModuleHomology.mapCycles_val]
    show ((cokernel.π (singularChainMap (inclusion ({lineBase} : Set (CP 1))))).f 2).hom
      (inducedChain squareProjectiveLine 2 Hurewicz.DegreeTwo.fundamentalSquareChain) = _
    rw [squareLineMap_fundamental]
    rfl
  have key : (LinearEquiv.ofBijective _ (squareLine_relativeMap_bijective 2)).symm
      (homologyLinearMap (relativeSequence ({lineBase} : Set (CP 1))).g 2 projectiveLineClass) =
      relativeClass (squareBoundary Unit) 2 (squareProductChain Unit 0 (SingularHomology.pointCycle ()).1) ha := by
    rw [hproj, ← hrel, LinearEquiv.ofBijective_symm_apply_apply]
  show SingularHomology.connectedHomologyZeroEquiv Unit (squareRelativeEquiv Unit 0
    ((LinearEquiv.ofBijective _ (squareLine_relativeMap_bijective 2)).symm
      (homologyLinearMap (relativeSequence ({lineBase} : Set (CP 1))).g 2 projectiveLineClass))) = 1
  rw [key, hgen]
  exact SingularHomology.connectedHomologyZeroEquiv_pointClass ()

end Geometry.Toric.A2
