/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.SignedAnnulus
import Center.Native.Complex.RestrictedCover
import Center.Native.Complex.CommonHeightRegluing
import Center.Native.Complex.ClosedCuspEnd
import Lib.Topology.Gluing.EndIsotopy

/-!
# Exterior correction and common-height restriction

The local analytic data of the analytic center on the fixed carrier: the open center with its
constructed atlas, the compactified base, a small corrected cap `N_C = {|q| < δ}` with its complex
structure and holomorphic projection, a homeomorphism `H` from the small native cap `{|t| < δ}`, a
homeomorphism `K` of the open center and a biholomorphism `G : U ≃ V` between the image
`U = K(e(A_δ))` of the small native end and the image `V = H(f(A_δ))` of the small collar, with
`G K e = H f` and `p_C G = p_O` on `U`.

For a common-height comparison with attachment radius `a` such data exist. The discrepancy `Ξ_r` of
the attachment and the comparison is isotopic to the identity at one radius of the annulus, so the
end extension gives a homeomorphism `K₀` of the open center which is `Ξ_r` on small radii and the
identity outside a smaller end. Reglued along the radius change `F(r) = exp (-2π/r)`, extended by
the identity beyond a small radius, it becomes `K` with `K e(m, F(r)) = e(Ξ_r m, r)` on small radii.
For `δ = F(m/2)` below the agreement radius, `H` is the comparison restricted to `{|t| < δ}`, `U` is
the end of physical radius `m/2`, and `G` is the attachment restricted to `U`.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- Local analytic data on the fixed carrier: the open center and a small corrected cap with
their complex structures and holomorphic projections to the compactified base, a homeomorphism of
the small native cap onto the corrected cap, a homeomorphism of the open center, and a
biholomorphism between the image of the small native end and the image of the small collar,
compatible with the projections and with the native gluing. -/
structure AnalyticCenterData where
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  openAtlas : Atlas E₃ OpenCenter
  baseAtlas : Atlas ℂ CompactBase
  Cap : Type
  [topology : TopologicalSpace Cap]
  capAtlas : Atlas E₃ Cap
  projection : Cap → CompactBase
  cap_projection_holomorphic : Hol capAtlas.charts baseAtlas.charts projection
  open_projection_holomorphic : Hol openAtlas.charts baseAtlas.charts
    (fun o => (baseProjection o : CompactBase))
  H : smallCap radius ≃ₜ Cap
  K : OpenCenter ≃ₜ OpenCenter
  U : TopologicalSpace.Opens OpenCenter
  V : TopologicalSpace.Opens Cap
  U_eq : (U : Set OpenCenter)=K '' range (smallEnd radius)
  V_eq : (V : Set Cap)=H '' range (smallCollar radius)
  G : letI := openAtlas.charts; letI := capAtlas.charts
    Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) U V 1
  overlap_projection : ∀ u : U, projection (G u).val=(baseProjection u.val : CompactBase)
  attachment : ∀ q : smallOverlap radius,
    ∃ u : U, u.val=K (smallEnd radius q) ∧ (G u).val=H (smallCollar radius q)

attribute [instance] AnalyticCenterData.topology

/-- Local analytic data restricted from a common-height comparison: the constructed open atlas,
the compactified base, the corrected cap `{|q| < δ}` inside the filling with the comparison, the
attachment and the projection of the filling restricted to it, the end `U` of physical radius
`F⁻¹(δ) = -2π/log δ`, and an exterior homeomorphism agreeing with the discrepancy on the collar
reparametrised by `F` on small radii and supported in a smaller end. -/
def RestrictedComparisonSpec {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) (D : AnalyticCenterData) : Prop :=
    letI := C.attachment.filling.topology
    D.radius < C.attachment.filling.radius ∧
      D.openAtlas=Center.Native.Complex.constructedOpenAtlas c hc ∧ D.baseAtlas=markedCompactBaseAtlas ∧
      ∃ j : D.Cap → C.attachment.filling.Space, IsOpenEmbedding j ∧
        Hol D.capAtlas.charts C.attachment.filling.atlas.charts j ∧
        range j={y | ‖(C.attachment.filling.height y).val‖ < D.radius} ∧
        (∀ n : smallCap D.radius, ∃ hn,
          j (D.H n)=C.comparison ⟨n.val,hn⟩) ∧
        (∀ u : D.U, ∃ hu, j (D.G u).val=(C.attachment.map ⟨u.val,hu⟩).val) ∧
        D.projection=C.attachment.projection ∘ j ∧
        (D.U : Set OpenCenter)=range (smallEnd (-2*Real.pi/Real.log D.radius)) ∧
        ∃ b' d : ℝ, 0 < b' ∧ D.radius < Center.Native.Complex.CuspFilling.commonHeightRadius b' ∧
          b' < d ∧ d < C.attachment.radius ∧
          (∀ x (r : Ioo (0:ℝ) C.attachment.radius), r.val ≤ b' →
            D.K (toricCuspCap.cuspEnd (x,Center.Native.Complex.CuspFilling.commonHeightCollarRadius
              ⟨r.val,by exact ⟨r.property.1,r.property.2.trans C.attachment.less_one⟩⟩))=
                initialEnd C (initialDiscrepancy C r x,r)) ∧
          ∀ o ∉ toricCuspCap.cuspEnd '' {q | (q.2 : ℝ) < d}, D.K o=o

section Construction

open Center.Native.Complex.CuspFilling
attribute [local instance] Center.Native.Complex.C5CorrectedFilling.topology

variable {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c} (C : NativeFilledComparison c hc)

/-- The radius `r < a` as a collar radius. -/
private def toCollar {a : ℝ} (ha : a < 1) (r : Ioo (0:ℝ) a) : Center.Native.Collar :=
  ⟨r.val, r.2.1, r.2.2.trans ha⟩

private theorem toCollar_isOpenEmbedding {a : ℝ} (ha : a < 1) : IsOpenEmbedding (toCollar ha) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact Continuous.subtype_mk continuous_subtype_val _
  · intro x y h; exact Subtype.ext (congrArg (fun z : Center.Native.Collar => z.val) h)
  · exact isOpen_Ioo.isOpenMap_subtype_val.codRestrict _

private theorem initialEnd_isOpenEmbedding : IsOpenEmbedding (initialEnd C) :=
  toricCuspCap.cuspEnd_isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (toCollar_isOpenEmbedding C.attachment.less_one))

/-- The exterior correction: a homeomorphism of the open center which on the collar reparametrised
by `F` is the discrepancy for radii up to `m`, and the identity outside the end of radius `d < a`. -/
private theorem exterior_correction : ∃ m d : ℝ, 0 < m ∧ m < d ∧ d < C.attachment.radius ∧
    ∃ K : OpenCenter ≃ₜ OpenCenter,
      (∀ x (r : Ioo (0:ℝ) C.attachment.radius), r.val ≤ m →
        K (toricCuspCap.cuspEnd (x, commonHeightCollarRadius
          ⟨r.val, r.property.1, r.property.2.trans C.attachment.less_one⟩)) =
            initialEnd C (initialDiscrepancy C r x, r)) ∧
      ∀ o ∉ toricCuspCap.cuspEnd '' {q | (q.2 : ℝ) < d}, K o = o := by
  classical
  have ha1 : C.attachment.radius < 1 := C.attachment.less_one
  have ha0 : 0 < C.attachment.radius := C.attachment.positive
  have : CompactSpace Center.Native.MappingTorus := compact_closed_native_end.1
  -- the truncations of the end are closed
  have hclosed : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < C.attachment.radius ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
      IsClosed (initialEnd C '' {z | z.2.val ≤ d}) := by
    have hm := min_le_left C.attachment.radius (1/2)
    have hm' := min_le_right C.attachment.radius (1/2)
    have hm0 : 0 < min C.attachment.radius (1/2) := lt_min ha0 (by norm_num)
    refine ⟨min C.attachment.radius (1/2) / 2, by linarith, by linarith, fun d hd hdd => ?_⟩
    have hda : d < C.attachment.radius := by linarith
    have heq : initialEnd C '' {z | z.2.val ≤ d} =
        toricCuspCap.cuspEnd '' {q | (q.2:ℝ) ≤ d} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(z.1, toCollar ha1 z.2), hz, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, ⟨q.2.val, q.2.2.1, lt_of_le_of_lt hq hda⟩), hq, rfl⟩
    rw [heq]
    exact compact_closed_native_end.2.2.1 d hd (by linarith)
  -- the extension of the discrepancy from a small end
  obtain ⟨b, -, -, hb⟩ := initialDiscrepancy_boundary C
  obtain ⟨hΨ, hΨinv, hover, -, -⟩ := initialDiscrepancy_spec C
  obtain ⟨b'', d, hb''0, hb''b, hb''d, hda, Kx, -, hKe, hKout⟩ :=
    ComplexGeometry.CuspFilling.extend_end_isotopy C.attachment.radius ha0
      (fun x => _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge x))
      ((_root_.MappingTorus.base _).continuous.comp nativeConventionBridge.continuous)
      (initialEnd C) (initialEnd_isOpenEmbedding C) hclosed (fun _ => ()) (fun _ => ())
      (fun _ => rfl) (initialDiscrepancy C) hΨ hΨinv hover b hb
  have hba : b.val < C.attachment.radius := b.2.2
  -- the regluing at the exponential height radius
  set m0 := min b'' (1/2) with hm0
  have hm0pos : 0 < m0 := lt_min hb''0 (by norm_num)
  have hm0b : m0 ≤ b'' := min_le_left _ _
  have hm0h : m0 ≤ 1/2 := min_le_right _ _
  obtain ⟨F, hF1, hF2⟩ := commonHeightScalar_exists (m0/2) m0 (by linarith) (by linarith)
    (by linarith)
  obtain ⟨Kr, -, hKr, hKrout, -, -⟩ := native_regluing F (fun r hr => hF2 r (by linarith))
  refine ⟨m0/2, max d m0, by linarith, lt_of_lt_of_le (by linarith) (le_max_right _ _),
    max_lt hda (by linarith), Kr.trans Kx, fun x r hr => ?_, fun o ho => ?_⟩
  · have hFr : F (toCollar ha1 r) = commonHeightCollarRadius (toCollar ha1 r) := hF1 _ hr
    have hFr' : F.symm (commonHeightCollarRadius (toCollar ha1 r)) = toCollar ha1 r :=
      F.symm_apply_eq.mpr hFr.symm
    change Kx (Kr (toricCuspCap.cuspEnd (x, commonHeightCollarRadius (toCollar ha1 r)))) = _
    rw [hKr, hFr']
    exact hKe x r (by linarith)
  · have h1 : Kr o = o := by
      by_cases ho' : o ∈ toricCuspCap.cuspEnd '' {p | (p.2:ℝ) ≤ 1/2}
      · obtain ⟨p, -, rfl⟩ := ho'
        rw [hKr p]
        have hp : max d m0 ≤ (p.2:ℝ) := by
          by_contra h
          exact ho ⟨p, lt_of_not_ge h, rfl⟩
        have hFp : F p.2 = p.2 := hF2 p.2 (le_trans (le_max_right _ _) hp)
        rw [show F.symm p.2 = p.2 from F.symm_apply_eq.mpr hFp.symm]
      · exact hKrout o ho'
    change Kx (Kr o) = o
    rw [h1]
    apply hKout
    rintro ⟨z, hz, rfl⟩
    exact ho ⟨(z.1, toCollar ha1 z.2), show (z.2.val : ℝ) < max d m0 from
      lt_of_lt_of_le hz (le_max_left _ _), rfl⟩

/-- The agreement radius of the exterior correction. -/
private def exteriorRadius : ℝ := (exterior_correction C).choose

/-- The support radius of the exterior correction. -/
private def exteriorSupport : ℝ := (exterior_correction C).choose_spec.choose

/-- The exterior correction. -/
private def exteriorK : OpenCenter ≃ₜ OpenCenter :=
  (exterior_correction C).choose_spec.choose_spec.2.2.2.choose

private theorem exterior_spec : 0 < exteriorRadius C ∧ exteriorRadius C < exteriorSupport C ∧
    exteriorSupport C < C.attachment.radius ∧
    (∀ x (r : Ioo (0:ℝ) C.attachment.radius), r.val ≤ exteriorRadius C →
      exteriorK C (toricCuspCap.cuspEnd (x, commonHeightCollarRadius
        ⟨r.val, r.property.1, r.property.2.trans C.attachment.less_one⟩)) =
          initialEnd C (initialDiscrepancy C r x, r)) ∧
    ∀ o ∉ toricCuspCap.cuspEnd '' {q | (q.2 : ℝ) < exteriorSupport C}, exteriorK C o = o :=
  let h := (exterior_correction C).choose_spec.choose_spec
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.choose_spec.1, h.2.2.2.choose_spec.2⟩

/-- The height radius `δ = F(m/2)` of the corrected cap. -/
private def capRadius : ℝ := commonHeightRadius (exteriorRadius C / 2)

private theorem capRadius_pos : 0 < capRadius C := commonHeightRadius_pos _

private theorem half_lt_radius : exteriorRadius C / 2 < C.attachment.radius := by
  obtain ⟨h0, h1, h2, -⟩ := exterior_spec C
  linarith

private theorem capRadius_lt_one : capRadius C < 1 :=
  commonHeightRadius_lt_one _ (by linarith [(exterior_spec C).1])

private theorem capRadius_lt_filling : capRadius C < C.attachment.filling.radius := by
  rw [C.attachment.common_radius]
  exact commonHeightRadius_strictMono (show (0:ℝ) < exteriorRadius C / 2 by
    linarith [(exterior_spec C).1]) C.attachment.positive (half_lt_radius C)

private theorem capRadius_inv : -2*Real.pi/Real.log (capRadius C) = exteriorRadius C / 2 := by
  have h0 : 0 < exteriorRadius C / 2 := by linarith [(exterior_spec C).1]
  rw [capRadius, commonHeightRadius, Real.log_exp]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The physical radius `F⁻¹(t) = -2π/log t` of a collar height radius `t`. -/
private theorem collar_inv (t : Center.Native.Collar) :
    0 < -2*Real.pi/Real.log t ∧ commonHeightRadius (-2*Real.pi/Real.log t) = t := by
  have ht0 : 0 < (t:ℝ) := t.2.1
  have hlog : Real.log t < 0 := Real.log_neg ht0 t.2.2
  refine ⟨div_pos_of_neg_of_neg (by nlinarith [Real.pi_pos]) hlog, ?_⟩
  rw [commonHeightRadius]
  have : -2*Real.pi / (-2*Real.pi / Real.log t) = Real.log t := by
    have hpi : -2*Real.pi ≠ 0 := by nlinarith [Real.pi_pos]
    field_simp
  rw [this, Real.exp_log ht0]

/-- The sheared collar at framing zero is the collar. -/
private theorem shearedCollar_zero (q : Center.Native.MappingTorus × Center.Native.Collar) :
    toricCuspCap.shearedCollar 0 q = ToricCap.collar q := by
  change ToricCap.collar ((cuspShearHomeo 0).symm q.1, q.2) = _
  have h : (cuspShearHomeo 0).symm q.1 = q.1 := by
    rw [cuspShearHomeo_symm_apply, neg_zero]
    induction q.1 using Quotient.inductionOn' with
    | h p =>
    rw [cuspShear_mk, shearHomeo_apply]
    congr 1
    refine Prod.ext ?_ rfl
    have h0 : shearVector 0 p.2 = 0 := by
      ext i; fin_cases i <;> simp [shearVector]
    rw [h0]
    have : toTorus (0 : Fin 4 → ℝ) = 0 := by
      funext i; simp [toTorus]
    rw [this, add_zero]
  rw [h]

/-- The end point of radius `r < a` attached to the filling has height of modulus `F(r)`. -/
private theorem norm_height_map (y : Center.Native.MappingTorus) (r : Ioo (0:ℝ) C.attachment.radius)
    (h : initialEnd C (y, r) ∈ nativeEndOpen C.attachment.radius) :
    ‖(C.attachment.filling.height (C.attachment.map ⟨initialEnd C (y, r), h⟩).val).val‖ =
      commonHeightRadius r.val := by
  obtain ⟨h', he⟩ := (initialDiscrepancy_spec C).2.2.2.1 r ((initialDiscrepancy C r).symm y)
  have hw : (⟨initialEnd C (y, r), h⟩ : nativeEndOpen C.attachment.radius) = ⟨_, h'⟩ :=
    Subtype.ext (congrArg (fun z => initialEnd C (z, r))
      ((initialDiscrepancy C r).apply_symm_apply y).symm)
  rw [hw, ← he, C.height]
  change ‖ToricCap.capHeight (ToricCap.collar _)‖ = _
  rw [ToricCap.norm_capHeight_collar]
  rfl

/-- Every point of the native end of radius `a` is an end point of some radius `r < a`. -/
private theorem nativeEnd_point (x : nativeEndOpen C.attachment.radius) :
    ∃ (y : Center.Native.MappingTorus) (r : Ioo (0:ℝ) C.attachment.radius), x.val = initialEnd C (y, r) := by
  obtain ⟨q, hq, hx⟩ := x.2
  exact ⟨q.1, ⟨q.2.val, q.2.2.1, hq⟩, hx.symm⟩

/-- A point of the native end of radius `a` lies in the end of radius `m/2` exactly when its
attached point has height below `δ`. -/
private theorem mem_smallEnd_iff (x : nativeEndOpen C.attachment.radius) :
    x.val ∈ range (smallEnd (exteriorRadius C / 2)) ↔
      ‖(C.attachment.filling.height (C.attachment.map x).val).val‖ < capRadius C := by
  obtain ⟨y, r, hx⟩ := nativeEnd_point C x
  have hh : ‖(C.attachment.filling.height (C.attachment.map x).val).val‖ =
      commonHeightRadius r.val := by
    have hxe : x = ⟨initialEnd C (y, r), hx ▸ x.2⟩ := Subtype.ext hx
    rw [hxe]
    exact norm_height_map C y r _
  have hpos : (0:ℝ) < exteriorRadius C / 2 := by linarith [(exterior_spec C).1]
  rw [hh, capRadius]
  constructor
  · rintro ⟨q, hq⟩
    have heq : toricCuspCap.cuspEnd q.val = toricCuspCap.cuspEnd (y, toCollar C.attachment.less_one r) :=
      hq.trans hx
    have hq2 := congrArg (fun p => (p.2 : ℝ)) (toricCuspCap.cuspEnd_isOpenEmbedding.injective heq)
    have hlt : (r.val : ℝ) < exteriorRadius C / 2 := by
      have := q.2
      simp only at hq2
      change (q.val.2 : ℝ) < _ at this
      rw [hq2] at this
      exact this
    exact commonHeightRadius_strictMono r.2.1 hpos hlt
  · intro h
    have hlt : r.val < exteriorRadius C / 2 := by
      by_contra hc
      push Not at hc
      have := commonHeightRadius_strictMono.monotoneOn hpos r.2.1 hc
      linarith
    exact ⟨⟨(y, toCollar C.attachment.less_one r), hlt⟩, hx.symm⟩

/-- The end of radius `m/2` lies in the native end of radius `a`. -/
private theorem smallEnd_sub (o : OpenCenter) (ho : o ∈ range (smallEnd (exteriorRadius C / 2))) :
    o ∈ nativeEndOpen C.attachment.radius := by
  obtain ⟨q, rfl⟩ := ho
  exact ⟨q.val, lt_trans q.2 (half_lt_radius C), rfl⟩

/-- The exterior correction carries the small end of height radius `δ` onto the end of physical
radius `m/2`. -/
private theorem image_smallEnd :
    exteriorK C '' range (smallEnd (capRadius C)) = range (smallEnd (exteriorRadius C / 2)) := by
  obtain ⟨hm0, -, -, hagree, -⟩ := exterior_spec C
  have hpos : (0:ℝ) < exteriorRadius C / 2 := by linarith
  ext o
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨hr0, hFr⟩ := collar_inv q.val.2
    set r0 := -2*Real.pi/Real.log q.val.2
    have hr0m : r0 < exteriorRadius C / 2 := by
      by_contra hc
      push Not at hc
      have h1 := commonHeightRadius_strictMono.monotoneOn hpos hr0 hc
      have h2 : (q.val.2 : ℝ) < capRadius C := q.2
      rw [hFr] at h1
      exact absurd h2 (not_lt.mpr h1)
    let r : Ioo (0:ℝ) C.attachment.radius := ⟨r0, hr0, hr0m.trans (half_lt_radius C)⟩
    have hq : q.val = (q.val.1, commonHeightCollarRadius
        ⟨r.val, r.property.1, r.property.2.trans C.attachment.less_one⟩) :=
      Prod.ext rfl (Subtype.ext hFr.symm)
    change exteriorK C (toricCuspCap.cuspEnd q.val) ∈ _
    rw [hq, hagree _ r (by linarith)]
    exact ⟨⟨(initialDiscrepancy C r q.val.1, toCollar C.attachment.less_one r), hr0m⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    have hq2 : (q.val.2 : ℝ) < exteriorRadius C / 2 := q.2
    let r : Ioo (0:ℝ) C.attachment.radius :=
      ⟨q.val.2, q.val.2.2.1, hq2.trans (half_lt_radius C)⟩
    let y := (initialDiscrepancy C r).symm q.val.1
    have hFr : (commonHeightCollarRadius ⟨r.val, r.property.1,
        r.property.2.trans C.attachment.less_one⟩ : ℝ) < capRadius C :=
      commonHeightRadius_strictMono q.val.2.2.1 hpos hq2
    refine ⟨toricCuspCap.cuspEnd (y, commonHeightCollarRadius ⟨r.val, r.property.1,
      r.property.2.trans C.attachment.less_one⟩), ⟨⟨_, hFr⟩, rfl⟩, ?_⟩
    rw [hagree _ r (by linarith), Homeomorph.apply_symm_apply]
    rfl

private theorem continuous_fillingHeight :
    Continuous (fun x => (C.attachment.filling.height x).val) :=
  continuous_subtype_val.comp C.attachment.filling.proper_height.continuous

/-- The corrected cap `{|q| < δ}` inside the filling. -/
private def capOpen : TopologicalSpace.Opens C.attachment.filling.Space :=
  ⟨{y | ‖(C.attachment.filling.height y).val‖ < capRadius C},
    isOpen_lt (continuous_fillingHeight C).norm continuous_const⟩

/-- The punctured filling `{q ≠ 0}`. -/
private def puncturedOpen : TopologicalSpace.Opens C.attachment.filling.Space :=
  ⟨{y | (C.attachment.filling.height y).val ≠ 0}, isOpen_ne.preimage (continuous_fillingHeight C)⟩

/-- The model change `ℂ³ ≅ ℓ²(3)`. -/
private def fillingModel : (Fin 3 → ℂ) ≃L[ℂ] E₃ := (EuclideanSpace.equiv (Fin 3) ℂ).symm

/-- The complex structure of the filling in the model of the open center. -/
private def fillingAtlas : Atlas E₃ C.attachment.filling.Space :=
  ComplexGeometry.CuspFilling.changeModelAtlas fillingModel C.attachment.filling.atlas

/-- The complex structure of the corrected cap. -/
private def capAtlasOf : Atlas E₃ (capOpen C) := restrictedAtlas (fillingAtlas C) (capOpen C)

private theorem smallCap_lt (n : smallCap (capRadius C)) :
    ‖Center.Native.ToricCap.capHeight n.val‖ < C.attachment.filling.radius :=
  lt_trans (show ‖Center.Native.ToricCap.capHeight n.val‖ < capRadius C from n.2)
    (capRadius_lt_filling C)

/-- A point of the cap below the height radius `ρ`. -/
private def nbhdMk {ρ : ℝ} (y : Center.Native.ToricCap.Cap)
    (h : ‖Center.Native.ToricCap.capHeight y‖ < ρ) : NativeFilledNeighborhood ρ := ⟨y, h⟩

private theorem capH_mem (n : smallCap (capRadius C)) :
    C.comparison (nbhdMk n.val (smallCap_lt C n)) ∈ capOpen C := by
  change ‖_‖ < capRadius C
  rw [C.height]
  exact n.2

private theorem capH_symm_mem (v : capOpen C) :
    (C.comparison.symm v.val).val ∈ smallCap (capRadius C) := by
  change ‖_‖ < capRadius C
  rw [← C.height, Homeomorph.apply_symm_apply]
  exact v.2

/-- The comparison restricted to the small native cap `{|t| < δ}`. -/
private def capH : smallCap (capRadius C) ≃ₜ capOpen C where
  toFun n := ⟨C.comparison (nbhdMk n.val (smallCap_lt C n)), capH_mem C n⟩
  invFun v := ⟨(C.comparison.symm v.val).val, capH_symm_mem C v⟩
  left_inv n := Subtype.ext (by
    change (C.comparison.symm (C.comparison (nbhdMk n.val _))).val = n.val
    rw [Homeomorph.symm_apply_apply]
    rfl)
  right_inv v := Subtype.ext (by
    have h : nbhdMk (C.comparison.symm v.val).val (C.comparison.symm v.val).2 =
        C.comparison.symm v.val := rfl
    change C.comparison (nbhdMk (C.comparison.symm v.val).val _) = v.val
    rw [h, Homeomorph.apply_symm_apply])
  continuous_toFun := Continuous.subtype_mk (C.comparison.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _)) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (C.comparison.symm.continuous.comp continuous_subtype_val)) _

/-- The image `U = K(e(A_δ))` of the small native end. -/
private def endOpen : TopologicalSpace.Opens OpenCenter :=
  ⟨exteriorK C '' range (smallEnd (capRadius C)), (exteriorK C).isOpenMap _
    (smallCover (capRadius C) (capRadius_pos C) (capRadius_lt_one C)).1.isOpen_range⟩

/-- The image `V = H(f(A_δ))` of the small collar. -/
private def collarOpen : TopologicalSpace.Opens (capOpen C) :=
  ⟨capH C '' range (smallCollar (capRadius C)), (capH C).isOpenMap _
    (smallCover (capRadius C) (capRadius_pos C) (capRadius_lt_one C)).2.1.isOpen_range⟩

/-- `V` is the punctured corrected cap. -/
private theorem mem_collarOpen (v : capOpen C) :
    v ∈ collarOpen C ↔ (C.attachment.filling.height v.val).val ≠ 0 := by
  have hr := (smallCover (capRadius C) (capRadius_pos C) (capRadius_lt_one C)).2.2.2.2.2.1
  change v ∈ capH C '' range (smallCollar (capRadius C)) ↔ _
  rw [(capH C).image_eq_preimage_symm, mem_preimage, hr, Set.mem_ofPred_eq]
  have h := C.height (C.comparison.symm v.val)
  rw [Homeomorph.apply_symm_apply] at h
  change ToricCap.capHeight (C.comparison.symm v.val).val ≠ 0 ↔ _
  rw [h]

private theorem endOpen_mem (u : endOpen C) : u.val ∈ nativeEndOpen C.attachment.radius :=
  smallEnd_sub C u.val (image_smallEnd C ▸ u.2)

private theorem endOpen_height (u : endOpen C) :
    (C.attachment.map ⟨u.val, endOpen_mem C u⟩).val ∈ capOpen C :=
  (mem_smallEnd_iff C ⟨u.val, endOpen_mem C u⟩).1 (image_smallEnd C ▸ u.2)

private theorem collarOpen_ne (v : collarOpen C) : (C.attachment.filling.height v.val.val).val ≠ 0 :=
  (mem_collarOpen C v.val).1 v.2

private theorem collarOpen_back (v : collarOpen C) :
    (C.attachment.map.symm ⟨v.val.val, collarOpen_ne C v⟩).val ∈ endOpen C := by
  have h := (mem_smallEnd_iff C (C.attachment.map.symm ⟨v.val.val, collarOpen_ne C v⟩)).2 (by
    rw [Homeomorph.apply_symm_apply]
    exact v.val.2)
  change _ ∈ exteriorK C '' range (smallEnd (capRadius C))
  rw [image_smallEnd C]
  exact h

/-- The attachment restricted to `U`, onto `V`. -/
private def gHomeo : endOpen C ≃ₜ collarOpen C where
  toFun u := ⟨⟨(C.attachment.map ⟨u.val, endOpen_mem C u⟩).val, endOpen_height C u⟩,
    (mem_collarOpen C _).2 (C.attachment.map ⟨u.val, endOpen_mem C u⟩).2⟩
  invFun v := ⟨(C.attachment.map.symm ⟨v.val.val, collarOpen_ne C v⟩).val, collarOpen_back C v⟩
  left_inv u := Subtype.ext (by
    change (C.attachment.map.symm ⟨(C.attachment.map ⟨u.val, endOpen_mem C u⟩).val, _⟩).val = u.val
    rw [Subtype.coe_eta, Homeomorph.symm_apply_apply])
  right_inv v := Subtype.ext (Subtype.ext (by
    change (C.attachment.map ⟨(C.attachment.map.symm ⟨v.val.val, _⟩).val, _⟩).val = v.val.val
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]))
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
    (C.attachment.map.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (C.attachment.map.symm.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _))) _

/-- The attachment is holomorphic into the filling in the model of the open center. -/
private theorem map_hol :
    Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts
      (nativeEndOpen C.attachment.radius)) (fillingAtlas C).charts
      (fun x => (C.attachment.map x).val) := by
  have h1 := C.attachment.holomorphic.1
  have h2 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ C.attachment.filling.atlas.charts
      (puncturedOpen C)) C.attachment.filling.atlas.charts (Subtype.val : puncturedOpen C → _) := by
    let _ := C.attachment.filling.atlas.charts
    exact contMDiff_subtype_val
  have h3 := hol_comp _ _ _ (hol_comp _ _ _ h1 h2)
    (ComplexGeometry.CuspFilling.changeModelAtlas_identity fillingModel C.attachment.filling.atlas).1
  exact h3

/-- The inverse of the attachment is holomorphic into the open center. -/
private theorem mapSymm_hol :
    Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ C.attachment.filling.atlas.charts
      (puncturedOpen C)) (constructedOpenAtlas c hc).charts
      (fun y => (C.attachment.map.symm y).val) := by
  have h1 := C.attachment.holomorphic.2
  have h2 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts
      (nativeEndOpen C.attachment.radius)) (constructedOpenAtlas c hc).charts
      (Subtype.val : nativeEndOpen C.attachment.radius → _) := by
    let _ := (constructedOpenAtlas c hc).charts
    exact contMDiff_subtype_val
  have h3 := hol_comp _ _ _ h1 h2
  exact h3

private theorem gHomeo_hol :
    Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts (endOpen C))
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (capAtlasOf C).charts (collarOpen C))
      (gHomeo C) := by
  have hincl : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts
      (endOpen C)) (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts
      (nativeEndOpen C.attachment.radius))
      (fun u : endOpen C => (⟨u.val, endOpen_mem C u⟩ : nativeEndOpen C.attachment.radius)) := by
    let _ := (constructedOpenAtlas c hc).charts
    have := (constructedOpenAtlas c hc).manifold
    exact (ComplexManifold.holomorphic_into_open_iff (nativeEndOpen C.attachment.radius) _).2
      contMDiff_subtype_val
  have hc' := hol_comp _ _ _ hincl (map_hol C)
  let _ := (constructedOpenAtlas c hc).charts
  let _ := (fillingAtlas C).charts
  have := (fillingAtlas C).manifold
  unfold Hol at hc' ⊢
  have hW : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1
      (fun u : endOpen C => ((gHomeo C u).val : capOpen C)) :=
    (ComplexManifold.holomorphic_into_open_iff (capOpen C) _).2 hc'
  let _ := (capAtlasOf C).charts
  have := (capAtlasOf C).manifold
  exact (ComplexManifold.holomorphic_into_open_iff (collarOpen C) _).2 hW

private theorem gHomeo_symm_hol :
    Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (capAtlasOf C).charts (collarOpen C))
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts (endOpen C))
      (gHomeo C).symm := by
  have hv : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (capAtlasOf C).charts (collarOpen C))
      (capAtlasOf C).charts (Subtype.val : collarOpen C → capOpen C) := by
    let _ := (capAtlasOf C).charts
    exact contMDiff_subtype_val
  have hw := restriction_holomorphic (fillingAtlas C) (capOpen C)
  have hid := (ComplexGeometry.CuspFilling.changeModelAtlas_identity fillingModel C.attachment.filling.atlas).2
  have hvv := hol_comp _ _ _ (hol_comp _ _ _ hv hw) hid
  have hincl : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (capAtlasOf C).charts (collarOpen C))
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ C.attachment.filling.atlas.charts
        (puncturedOpen C))
      (fun v : collarOpen C => (⟨v.val.val, collarOpen_ne C v⟩ : puncturedOpen C)) := by
    let _ := (capAtlasOf C).charts
    let _ := C.attachment.filling.atlas.charts
    have := C.attachment.filling.atlas.manifold
    unfold Hol at hvv ⊢
    exact (ComplexManifold.holomorphic_into_open_iff (puncturedOpen C) _).2 hvv
  have hc' := hol_comp _ _ _ hincl (mapSymm_hol C)
  let _ := (capAtlasOf C).charts
  let _ := (constructedOpenAtlas c hc).charts
  have := (constructedOpenAtlas c hc).manifold
  unfold Hol at hc' ⊢
  exact (ComplexManifold.holomorphic_into_open_iff (endOpen C) _).2 hc'

/-- The attachment restricted to `U` as a biholomorphism onto `V`. -/
private def gDiffeo : letI := (constructedOpenAtlas c hc).charts; letI := (capAtlasOf C).charts
    Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) (endOpen C) (collarOpen C) 1 :=
  letI := (constructedOpenAtlas c hc).charts
  letI := (capAtlasOf C).charts
  { toEquiv := (gHomeo C).toEquiv
    contMDiff_toFun := gHomeo_hol C
    contMDiff_invFun := gHomeo_symm_hol C }

/-- On the small end the exterior correction followed by the attachment is the comparison of the
collar. -/
private theorem attachment_small (q : smallOverlap (capRadius C)) :
    (C.attachment.map ⟨exteriorK C (smallEnd (capRadius C) q),
      smallEnd_sub C _ (image_smallEnd C ▸ ⟨_, ⟨q, rfl⟩, rfl⟩)⟩).val =
      C.comparison (nbhdMk (toricCuspCap.shearedCollar 0 q.val)
        (smallCap_lt C (smallCollar (capRadius C) q))) := by
  obtain ⟨hm0, -, -, hagree, -⟩ := exterior_spec C
  have hpos : (0:ℝ) < exteriorRadius C / 2 := by linarith
  obtain ⟨hr0, hFr⟩ := collar_inv q.val.2
  set r0 := -2*Real.pi/Real.log q.val.2
  have hr0m : r0 < exteriorRadius C / 2 := by
    by_contra hc
    push Not at hc
    have h1 := commonHeightRadius_strictMono.monotoneOn hpos hr0 hc
    have h2 : (q.val.2 : ℝ) < capRadius C := q.2
    rw [hFr] at h1
    exact absurd h2 (not_lt.mpr h1)
  let r : Ioo (0:ℝ) C.attachment.radius := ⟨r0, hr0, hr0m.trans (half_lt_radius C)⟩
  have hFc : commonHeightCollarRadius ⟨r.val, r.property.1, r.property.2.trans C.attachment.less_one⟩ =
      q.val.2 := Subtype.ext hFr
  have hK : exteriorK C (smallEnd (capRadius C) q) = initialEnd C (initialDiscrepancy C r q.val.1, r) := by
    rw [← hagree q.val.1 r (by linarith), hFc]
    rfl
  obtain ⟨h', he⟩ := (initialDiscrepancy_spec C).2.2.2.1 r q.val.1
  have hw : (⟨exteriorK C (smallEnd (capRadius C) q),
      smallEnd_sub C _ (image_smallEnd C ▸ ⟨_, ⟨q, rfl⟩, rfl⟩)⟩ : nativeEndOpen C.attachment.radius) =
      ⟨initialEnd C (initialDiscrepancy C r q.val.1, r), h'⟩ := Subtype.ext hK
  rw [hw, ← he]
  congr 1
  apply Subtype.ext
  change ToricCap.collar (q.val.1, _) = toricCuspCap.shearedCollar 0 q.val
  rw [hFc, shearedCollar_zero]

/-- The local analytic data restricted from the comparison. -/
private def restrictedData (C : NativeFilledComparison c hc) : AnalyticCenterData where
  radius := capRadius C
  positive := capRadius_pos C
  less_one := capRadius_lt_one C
  openAtlas := constructedOpenAtlas c hc
  baseAtlas := markedCompactBaseAtlas
  Cap := capOpen C
  capAtlas := capAtlasOf C
  projection := C.attachment.projection ∘ Subtype.val
  cap_projection_holomorphic := by
    have hw := restriction_holomorphic (fillingAtlas C) (capOpen C)
    have hid := (ComplexGeometry.CuspFilling.changeModelAtlas_identity fillingModel
      C.attachment.filling.atlas).2
    have h := hol_comp _ _ _ (hol_comp _ _ _ hw hid) C.attachment.projection_holomorphic
    exact h
  open_projection_holomorphic :=
    hol_comp (f := baseProjection) (g := OnePoint.some) _ _ _ (markedOpen_projection c hc)
      marked_compact_inclusion
  H := capH C
  K := exteriorK C
  U := endOpen C
  V := collarOpen C
  U_eq := rfl
  V_eq := rfl
  G := gDiffeo C
  overlap_projection u := (C.attachment.over_base ⟨u.val, endOpen_mem C u⟩).symm
  attachment q := ⟨⟨exteriorK C (smallEnd (capRadius C) q), ⟨_, ⟨q, rfl⟩, rfl⟩⟩, rfl,
    Subtype.ext (attachment_small C q)⟩

end Construction

/-- A common-height comparison restricts to local analytic data on the fixed carrier. -/
theorem restrictedComparison_exists {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    ∃ D : AnalyticCenterData, RestrictedComparisonSpec C D := by
  let _ := C.attachment.filling.topology
  obtain ⟨hm0, hmd, hda, hagree, hsupp⟩ := exterior_spec C
  refine ⟨restrictedData C, capRadius_lt_filling C, rfl, rfl, Subtype.val,
    (capOpen C).isOpen.isOpenEmbedding_subtypeVal, ?_, Subtype.range_coe, fun n => ⟨_, rfl⟩,
    fun u => ⟨_, rfl⟩, rfl, ?_, exteriorRadius C, exteriorSupport C, hm0, ?_, hmd, hda, hagree,
    hsupp⟩
  · have hw := restriction_holomorphic (fillingAtlas C) (capOpen C)
    have hid := (ComplexGeometry.CuspFilling.changeModelAtlas_identity fillingModel
      C.attachment.filling.atlas).2
    have h := hol_comp _ _ _ hw hid
    exact h
  · change exteriorK C '' range (smallEnd (capRadius C)) = range (smallEnd (-2*Real.pi/Real.log (capRadius C)))
    rw [capRadius_inv, image_smallEnd]
  · exact Center.Native.Complex.CuspFilling.commonHeightRadius_strictMono
      (show (0:ℝ) < exteriorRadius C / 2 by linarith) hm0 (by linarith)

end Center.Native.Complex.FixedCarrier
end
