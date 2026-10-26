/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Compactifying a half-strip region of the upper half-plane

Let `C` be an open region of the upper half-plane whose closure `K` is carried by an embedding
`Φ : ℍ → ℂ` onto the closed half-strip `{0 ≤ re ≤ w, 0 ≤ im}` (with `C` going to the open
half-strip). Then the closure of `C` in the one-point compactification of `ℍ` is homeomorphic to
the closed unit disc, with `C` going exactly to the open disc. The proof maps `K` by
`ξ ↦ (re ξ / (w (1 + im ξ)), 1 / (1 + im ξ))` onto the closed Euclidean triangle with vertices
`0`, `I`, `1 + I` punctured at `0`, identifies both one-point compactifications, and carries the
triangle to the disc by an ambient homeomorphism of convex bodies.
-/

noncomputable section
open Set Function Filter Topology
set_option autoImplicit false

namespace ComplexGeometry

/-- An embedding of the closure of an open region `C` of the upper half-plane onto the closed
half-strip of width `width`, carrying `C` onto the open half-strip. -/
structure HalfStripStraightening (C : Set UpperHalfPlane) where
  /-- The closure of the region. -/
  closed : Set UpperHalfPlane
  /-- The straightening map. -/
  map : UpperHalfPlane → ℂ
  /-- The width of the half-strip. -/
  width : ℝ
  width_pos : 0 < width
  embedding : Topology.IsEmbedding map
  closed_iff : ∀ z, z ∈ closed ↔ 0 ≤ (map z).re ∧ (map z).re ≤ width ∧ 0 ≤ (map z).im
  open_iff : ∀ z, z ∈ C ↔ 0 < (map z).re ∧ (map z).re < width ∧ 0 < (map z).im
  surjective : ∀ ξ : ℂ, 0 ≤ ξ.re → ξ.re ≤ width → 0 ≤ ξ.im → ∃ z ∈ closed, map z = ξ
  closure_eq : closure C = closed

namespace HalfStripStraightening
variable {C : Set UpperHalfPlane} (S : HalfStripStraightening C)

/-- A bounded triangular coordinate on the closed region. -/
def pack (z : S.closed) : UpperHalfPlane :=
  ⟨((S.map z.val).re / (S.width*(1+(S.map z.val).im)) : ℝ) +
    ((1 / (1+(S.map z.val).im) : ℝ) : ℂ)*Complex.I,by
      have hi := ((S.closed_iff z.val).mp z.property).2.2
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
      positivity⟩

/-- The inverse real coordinates of the bounded triangular map. -/
def unpack (w : UpperHalfPlane) : ℂ :=
  ((S.width*(w:ℂ).re/(w:ℂ).im : ℝ) : ℂ) +
    ((1/(w:ℂ).im-1 : ℝ) : ℂ)*Complex.I

theorem pack_continuous : Continuous S.pack := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hn (z : S.closed) : 1+(S.map z.val).im ≠ 0 := by
    have hi := ((S.closed_iff z.val).mp z.property).2.2
    positivity
  have hc : Continuous (fun z : S.closed => S.map z.val) :=
    S.embedding.continuous.comp continuous_subtype_val
  change Continuous (fun z : S.closed =>
    (((S.map z.val).re / (S.width*(1+(S.map z.val).im)) : ℝ) : ℂ) +
      ((1 / (1+(S.map z.val).im) : ℝ) : ℂ)*Complex.I)
  exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hc).div
    (continuous_const.mul (continuous_const.add (Complex.continuous_im.comp hc)))
    (fun z => mul_ne_zero S.width_pos.ne' (hn z)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (Complex.continuous_im.comp hc)) hn)).mul continuous_const)

theorem unpack_continuous : Continuous S.unpack := by
  unfold unpack
  have hn (w : UpperHalfPlane) : (w:ℂ).im ≠ 0 := w.im_pos.ne'
  fun_prop

theorem unpack_pack (z : S.closed) :
    S.unpack (S.pack z) = S.map z.val := by
  have hi := ((S.closed_iff z.val).mp z.property).2.2
  have hn : 1+(S.map z.val).im ≠ 0 := by positivity
  apply Complex.ext <;>
    simp only [unpack,pack,UpperHalfPlane.coe_mk,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero] <;>
    field_simp [hn,S.width_pos.ne'] <;> ring


/-- The bounded triangular coordinate is an embedding. -/
theorem pack_embedding : Topology.IsEmbedding S.pack := by
  apply Topology.IsEmbedding.of_comp S.pack_continuous S.unpack_continuous
  convert S.embedding.comp Topology.IsEmbedding.subtypeVal using 1
  funext z
  exact S.unpack_pack z

/-- The closed Euclidean triangle with vertices `0`, `I`, and `1+I`. -/
def closedEuclideanTriangle : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ w.im ∧ w.im ≤ 1}

theorem closedEuclideanTriangle_closed : IsClosed closedEuclideanTriangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

theorem closedEuclideanTriangle_compact : IsCompact closedEuclideanTriangle := by
  apply Metric.isCompact_of_isClosed_isBounded closedEuclideanTriangle_closed
  have hb : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 2) := Metric.isBounded_closedBall
  apply hb.subset
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have h1 : 0 ≤ w.im := hw.1.trans hw.2.1
  have h2 := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1,abs_of_nonneg h1] at h2
  linarith [hw.2.1,hw.2.2]

theorem closedEuclideanTriangle_convex : Convex ℝ closedEuclideanTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x+b • y).re ∧ (a • x+b • y).re ≤ (a • x+b • y).im ∧
    (a • x+b • y).im ≤ 1
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- The three strict affine inequalities describe the triangle's interior. -/
theorem closedEuclideanTriangle_interior : interior closedEuclideanTriangle =
    {w | 0 < w.re ∧ w.re < w.im ∧ w.im < 1} := by
  have hR : IsOpenMap (fun w : ℂ => w.re) :=
    Complex.reCLM.isOpenMap (fun r => ⟨(r:ℂ),Complex.ofReal_re r⟩)
  have hI : IsOpenMap (fun w : ℂ => w.im) :=
    Complex.imCLM.isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have hD : IsOpenMap (fun w : ℂ => w.im-w.re) :=
    (Complex.imCLM-Complex.reCLM).isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have he : closedEuclideanTriangle =
      (fun w : ℂ => w.re) ⁻¹' Set.Ici 0 ∩
      ((fun w : ℂ => w.im-w.re) ⁻¹' Set.Ici 0 ∩
        (fun w : ℂ => w.im) ⁻¹' Set.Iic 1) := by
    ext w
    simp only [closedEuclideanTriangle,Set.mem_setOf_eq,Set.mem_inter_iff,
      Set.mem_preimage,Set.mem_Ici,Set.mem_Iic,sub_nonneg]
  rw [he,interior_inter,interior_inter,
    ← hR.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← hD.preimage_interior_eq_interior_preimage (Complex.continuous_im.sub Complex.continuous_re),
    ← hI.preimage_interior_eq_interior_preimage Complex.continuous_im,
    interior_Ici,interior_Iic]
  ext w
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioi,Set.mem_Iio,sub_pos]

/-- The triangle has nonempty interior. -/
theorem closedEuclideanTriangle_interior_nonempty : (interior closedEuclideanTriangle).Nonempty := by
  rw [closedEuclideanTriangle_interior]
  refine ⟨(1/4:ℂ)+(1/2:ℂ)*Complex.I,?_⟩
  norm_num

/-- The bounded triangular coordinate takes its values in the Euclidean triangle. -/
theorem pack_mem (z : S.closed) :
    (S.pack z : ℂ) ∈ closedEuclideanTriangle := by
  have hz := (S.closed_iff z.val).mp z.property
  have hn : 0 < 1+(S.map z.val).im := by linarith [hz.2.2]
  change 0 ≤ (S.pack z : ℂ).re ∧
    (S.pack z : ℂ).re ≤ (S.pack z : ℂ).im ∧
      (S.pack z : ℂ).im ≤ 1
  simp only [pack,UpperHalfPlane.coe_mk,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  refine ⟨div_nonneg hz.1 (mul_pos S.width_pos hn).le,?_,?_⟩
  · rw [div_le_div_iff₀ (mul_pos S.width_pos hn) hn]
    nlinarith [hz.2.1]
  · rw [div_le_one hn]
    linarith [hz.2.2]

/-- The bounded coordinate valued in the closed Euclidean triangle. -/
def packToTriangle (z : S.closed) : closedEuclideanTriangle :=
  ⟨S.pack z,S.pack_mem z⟩

theorem packToTriangle_embedding : Topology.IsEmbedding S.packToTriangle :=
  (UpperHalfPlane.isEmbedding_coe.comp S.pack_embedding).codRestrict _ _

/-- The inverse triangular coordinate is injective in the upper half-plane. -/
theorem unpack_injective : Function.Injective S.unpack := by
  intro w v h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [unpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
    add_zero,zero_add,sub_zero] at hr hi
  have he : (w:ℂ).im = (v:ℂ).im := by
    apply inv_injective
    simpa only [one_div] using sub_left_injective hi
  apply UpperHalfPlane.ext
  apply Complex.ext _ he
  rw [he] at hr
  have ht := (div_left_inj' (show (v:ℂ).im ≠ 0 from v.im_pos.ne')).mp hr
  exact mul_left_cancel₀ S.width_pos.ne' ht

/-- The punctured Euclidean triangle is the image of the closed region. -/
theorem packToTriangle_range : Set.range S.packToTriangle =
    {⟨0,by simp [closedEuclideanTriangle]⟩}ᶜ := by
  ext w
  simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro ⟨z,rfl⟩ he
    have hi := congrArg (fun q : closedEuclideanTriangle => q.val.im) he
    have hp : 0 < (S.pack z : ℂ).im := (S.pack z).im_pos
    change (S.pack z : ℂ).im = 0 at hi
    linarith
  · intro hw
    have hi : 0 < w.val.im := by
      have hnn := w.property.1.trans w.property.2.1
      apply lt_of_le_of_ne hnn
      intro he
      have hre : w.val.re = 0 := le_antisymm (by linarith [w.property.2.1]) w.property.1
      apply hw
      apply Subtype.ext
      exact Complex.ext hre he.symm
    let W : UpperHalfPlane := ⟨w.val,hi⟩
    have hu : 0 ≤ (S.unpack W).re ∧
        (S.unpack W).re ≤ S.width ∧ 0 ≤ (S.unpack W).im := by
      simp only [unpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
        add_zero,zero_add,sub_zero,W,UpperHalfPlane.coe_mk]
      refine ⟨div_nonneg (mul_nonneg S.width_pos.le w.property.1) hi.le,?_,?_⟩
      · rw [div_le_iff₀ hi]
        exact mul_le_mul_of_nonneg_left w.property.2.1 S.width_pos.le
      · rw [sub_nonneg,le_div_iff₀ hi,one_mul]
        exact w.property.2.2
    obtain ⟨z,hz,hze⟩ := S.surjective (S.unpack W) hu.1 hu.2.1 hu.2.2
    refine ⟨⟨z,hz⟩,?_⟩
    apply Subtype.ext
    change (S.pack ⟨z,hz⟩ : ℂ) = (W : ℂ)
    congr 1
    exact S.unpack_injective ((S.unpack_pack ⟨z,hz⟩).trans hze)

/-- The closed region is noncompact. -/
theorem closed_noncompact : ¬ IsCompact S.closed := by
  intro h
  obtain ⟨M,hM⟩ := h.bddAbove_image
    (Complex.continuous_im.comp S.embedding.continuous).continuousOn
  let t : ℝ := max M 0+1
  obtain ⟨z,hz,hze⟩ := S.surjective ((t:ℂ)*Complex.I)
    (by simp) (by simpa using S.width_pos.le) (by simp [t]; positivity)
  have ht : (S.map z).im ≤ M := hM ⟨z,hz,rfl⟩
  rw [hze] at ht
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
    Complex.I_re,mul_one,mul_zero,add_zero] at ht
  dsimp [t] at ht
  linarith [le_max_left M 0]

/-- The closed triangle in the one-point compactification of the upper half-plane. -/
abbrev compactTriangle (C : Set UpperHalfPlane) : Set (OnePoint UpperHalfPlane) :=
  closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' C)

theorem compactTriangle_finite (z : UpperHalfPlane) :
    (z : OnePoint UpperHalfPlane) ∈ compactTriangle C ↔ z ∈ S.closed := by
  change z ∈ ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) ⁻¹'
    closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' C) ↔ _
  rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image,
    S.closure_eq]

include S in
theorem compactTriangle_infty : (OnePoint.infty : OnePoint UpperHalfPlane) ∈ compactTriangle C := by
  by_contra hn
  have he : compactTriangle C =
      ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' S.closed := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hn]
    | coe z => simpa only [OnePoint.coe_injective.mem_set_image] using S.compactTriangle_finite z
  apply S.closed_noncompact
  have hc : IsClosed (compactTriangle C) := isClosed_closure
  rw [he,OnePoint.isClosed_image_coe] at hc
  exact hc.2

/-- The inclusion of the closed region into its compactification. -/
def finiteInclusion (z : S.closed) : compactTriangle C :=
  ⟨z.val,(S.compactTriangle_finite z.val).mpr z.property⟩

theorem finiteInclusion_embedding : Topology.IsEmbedding S.finiteInclusion :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _

theorem finiteInclusion_range : Set.range S.finiteInclusion =
    {⟨OnePoint.infty,S.compactTriangle_infty⟩}ᶜ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩ he
    exact OnePoint.coe_ne_infty z.val (congrArg Subtype.val he)
  · intro hx
    have hn : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    refine ⟨⟨z,(S.compactTriangle_finite z).mp (hz.symm ▸ x.property)⟩,?_⟩
    exact Subtype.ext hz

include S in
/-- The compactified region and the Euclidean triangle are both the one-point compactification
of the closed region. -/
def compactHomeomorph : compactTriangle C ≃ₜ closedEuclideanTriangle := by
  letI : CompactSpace (compactTriangle C) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace closedEuclideanTriangle := isCompact_iff_compactSpace.mp closedEuclideanTriangle_compact
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,S.compactTriangle_infty⟩
    S.finiteInclusion S.finiteInclusion_embedding
    S.finiteInclusion_range).symm.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [closedEuclideanTriangle]⟩
      S.packToTriangle S.packToTriangle_embedding S.packToTriangle_range)

theorem compactHomeomorph_finite (z : S.closed) :
    S.compactHomeomorph (S.finiteInclusion z) = S.packToTriangle z := by
  letI : CompactSpace (compactTriangle C) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace closedEuclideanTriangle := isCompact_iff_compactSpace.mp closedEuclideanTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,S.compactTriangle_infty⟩
    S.finiteInclusion S.finiteInclusion_embedding S.finiteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [closedEuclideanTriangle]⟩
    S.packToTriangle S.packToTriangle_embedding S.packToTriangle_range
  change f (e.symm (S.finiteInclusion z)) = _
  have he : e (z : OnePoint S.closed) = S.finiteInclusion z := rfl
  rw [← he,e.symm_apply_apply]
  rfl

include S in
theorem compactHomeomorph_infty :
    S.compactHomeomorph ⟨OnePoint.infty,S.compactTriangle_infty⟩ = ⟨0,by simp [closedEuclideanTriangle]⟩ := by
  letI : CompactSpace (compactTriangle C) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace closedEuclideanTriangle := isCompact_iff_compactSpace.mp closedEuclideanTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,S.compactTriangle_infty⟩
    S.finiteInclusion S.finiteInclusion_embedding S.finiteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [closedEuclideanTriangle]⟩
    S.packToTriangle S.packToTriangle_embedding S.packToTriangle_range
  change f (e.symm ⟨OnePoint.infty,S.compactTriangle_infty⟩) = _
  have he : e OnePoint.infty = ⟨OnePoint.infty,S.compactTriangle_infty⟩ := rfl
  rw [← he,e.symm_apply_apply]
  rfl

/-- An ambient homeomorphism carrying the closed triangle to the closed disk. -/
theorem closedEuclideanTriangle_disk_exists : ∃ e : ℂ ≃ₜ ℂ,
    e '' closedEuclideanTriangle = Metric.closedBall (0:ℂ) 1 ∧
      e '' interior closedEuclideanTriangle = Metric.ball (0:ℂ) 1 := by
  obtain ⟨e,hi,hc,hf⟩ := exists_homeomorph_image_eq closedEuclideanTriangle_convex
    closedEuclideanTriangle_interior_nonempty (closedEuclideanTriangle_compact.isVonNBounded ℝ)
    (convex_closedBall (0:ℂ) 1)
    (show (interior (Metric.closedBall (0:ℂ) 1)).Nonempty from
      ⟨0,Metric.ball_subset_interior_closedBall (by simp)⟩)
    ((isCompact_closedBall (0:ℂ) 1).isVonNBounded ℝ)
  exact ⟨e,by simpa only [closedEuclideanTriangle_closed.closure_eq,Metric.isClosed_closedBall.closure_eq] using hc,
    by simpa only [interior_closedBall (0:ℂ) one_ne_zero] using hi⟩

/-- The ambient triangle-to-disk homeomorphism. -/
def closedEuclideanTriangleDisk : ℂ ≃ₜ ℂ := closedEuclideanTriangle_disk_exists.choose

theorem closedEuclideanTriangleDisk_image : closedEuclideanTriangleDisk '' closedEuclideanTriangle =
    Metric.closedBall (0:ℂ) 1 := closedEuclideanTriangle_disk_exists.choose_spec.1

theorem closedEuclideanTriangleDisk_interior : closedEuclideanTriangleDisk '' interior closedEuclideanTriangle =
    Metric.ball (0:ℂ) 1 := closedEuclideanTriangle_disk_exists.choose_spec.2

include S in
/-- The closed triangle is homeomorphic to the closed unit disk. -/
def diskHomeomorph : compactTriangle C ≃ₜ Metric.closedBall (0:ℂ) 1 :=
  S.compactHomeomorph.trans (closedEuclideanTriangleDisk.subtype (by
    intro z
    rw [← closedEuclideanTriangleDisk_image,closedEuclideanTriangleDisk.injective.mem_set_image]))

/-- The bounded triangular coordinate identifies the two open interiors. -/
theorem pack_interior (z : S.closed) :
    (S.pack z : ℂ) ∈ interior closedEuclideanTriangle ↔ z.val ∈ C := by
  rw [closedEuclideanTriangle_interior,S.open_iff]
  have hz := (S.closed_iff z.val).mp z.property
  have hn : 0 < 1+(S.map z.val).im := by linarith [hz.2.2]
  simp only [Set.mem_setOf_eq,pack,UpperHalfPlane.coe_mk,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  rw [lt_div_iff₀ (mul_pos S.width_pos hn),zero_mul,
    div_lt_div_iff₀ (mul_pos S.width_pos hn) hn,div_lt_one hn]
  constructor
  · rintro ⟨h0,hp,hi⟩
    exact ⟨h0,by nlinarith,by linarith⟩
  · rintro ⟨h0,hp,hi⟩
    exact ⟨h0,by nlinarith,by linarith⟩

/-- The closed disk homeomorphism carries exactly the open chamber to the open disk. -/
theorem diskHomeomorph_interior (x : compactTriangle C) :
    ‖(S.diskHomeomorph x).val‖ < 1 ↔
      ∃ z ∈ C, (z : OnePoint UpperHalfPlane) = x.val := by
  change ‖closedEuclideanTriangleDisk (S.compactHomeomorph x).val‖ < 1 ↔ _
  have he (w : ℂ) : ‖w‖ < 1 ↔ w ∈ Metric.ball (0:ℂ) 1 := by simp only [Metric.mem_ball,dist_zero_right]
  rw [he]
  rw [← closedEuclideanTriangleDisk_interior,closedEuclideanTriangleDisk.injective.mem_set_image]
  obtain ⟨x,hx⟩ := x
  induction x using OnePoint.rec with
  | infty =>
      rw [S.compactHomeomorph_infty,closedEuclideanTriangle_interior]
      simp
  | coe z =>
      have hz := (S.compactTriangle_finite z).mp hx
      change (S.compactHomeomorph (S.finiteInclusion ⟨z,hz⟩)).val ∈
        interior closedEuclideanTriangle ↔ _
      rw [S.compactHomeomorph_finite]
      change (S.pack ⟨z,hz⟩ : ℂ) ∈ interior closedEuclideanTriangle ↔ _
      rw [S.pack_interior]
      simp

end HalfStripStraightening
end ComplexGeometry
