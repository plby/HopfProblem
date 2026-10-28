/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData
import Center.Native.Complex.Marking
import Center.Native.Complex.RelativeAttachment
import Center.Native.Complex.CuspBase
import Lib.Geometry.Complex.Cusp.Attachment
import Lib.Geometry.Complex.Cusp.Uniformization

/-!
# The native corrected analytic attachment

The native end `e(A_c × (0, δ))` of the open center is open. Every point of it has a
representative `(z, x)` in the horoball `Im ζ(z) > 1/δ`, and conversely every such representative
lies in the end; there the cusp exponential has norm `< exp (-2π/δ)`.

The native fan is a periodic fan with block `B₀`; with the correction `-C(q)` of the native
period frame its filled quotients exist on a small disc. The quotient with correction `1·C`, of
height radius `ρ = exp (-2π/δ)`, is a corrected filling: its punctured part is the part
`‖q‖ < ρ` of the corrected cusp quotient. The native end `e(A_c × (0, δ))` is biholomorphic to
it by `(z, x) ↦ [(exp (2πi L(ζ)(x - k(ζ))), exp (2πiζ))]` on horoball representatives, over the
compact base through its cusp chart. Gluing the filling to the open center along this
identification gives a complex threefold with a holomorphic projection to the compact base.
-/

noncomputable section
open Set Function Topology Manifold
namespace Center.Native.Complex.CuspFilling

/-- The native end `e(A_c × (0, δ))` of the open center. -/
def nativeEndOpen (δ : ℝ) : TopologicalSpace.Opens Center.Native.OpenCenter :=
  ⟨Center.Native.toricCuspCap.cuspEnd '' {z | (z.2:ℝ) < δ}, by
    exact Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)⟩

/-- Every point of the native end has a representative in the horoball `Im ζ > 1/δ`. -/
theorem nativeEndOpen_exists_rep (δ : ℝ) (hδ : 0 < δ)
    (y : nativeEndOpen δ) :
    ∃ (z : UpperHalfPlane) (x : Center.Native.E 4),
      1 / δ < (cuspParameter z).im ∧ Center.Native.openCenterMk (z,x) = y.val := by
  obtain ⟨q,hq,heq⟩ := y.property
  obtain ⟨p,hp⟩ := Center.Native.cuspEndMk_surjective (1/2)
    ((Center.Native.cuspEndHomeo (1/2) (by norm_num)).symm q)
  have hqeq : q = Center.Native.cuspEndHomeo (1/2) (by norm_num)
      (Center.Native.cuspEndMk (1/2) p) := by rw [hp]; simp
  refine ⟨p.val.1,p.val.2,?_,?_⟩
  · rw [hqeq] at hq
    change (1/2:ℝ) / (Center.Native.cuspCoord p.val.1).im < δ at hq
    have hi := (Center.Native.cuspCoord p.val.1).im_pos
    have he : (cuspParameter p.val.1).im = 2*(Center.Native.cuspCoord p.val.1).im := by
      simp [cuspParameter]
    rw [he,div_lt_iff₀ hδ]
    have hh := (div_lt_iff₀ hi).mp hq
    nlinarith
  · rw [← heq,hqeq]
    exact (Center.Native.cuspEnd_cuspEndHomeo (1/2) (by norm_num) p).symm

/-- A representative in the horoball `Im ζ > 1/δ` lies in the native end, for `δ < 1`. -/
theorem nativeEndOpen_mk_mem (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (z : UpperHalfPlane) (x : Center.Native.E 4)
    (hz : 1 / δ < (cuspParameter z).im) :
    Center.Native.openCenterMk (z,x) ∈ nativeEndOpen δ := by
  have he : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by
    simp [cuspParameter]
  have hi := (Center.Native.cuspCoord z).im_pos
  have hlarge : 1 < (cuspParameter z).im :=
    (one_lt_div hδ).mpr hδ1 |>.trans hz
  let p : Center.Native.HoroTotal (1/2) := ⟨(z,x),by
    change (1/2:ℝ) < (Center.Native.cuspCoord z).im
    rw [he] at hlarge; linarith⟩
  refine ⟨Center.Native.cuspEndHomeo (1/2) (by norm_num)
    (Center.Native.cuspEndMk (1/2) p),?_,?_⟩
  · change (1/2:ℝ) / (Center.Native.cuspCoord z).im < δ
    rw [div_lt_iff₀ hi]
    rw [he,div_lt_iff₀ hδ] at hz
    nlinarith
  · exact Center.Native.cuspEnd_cuspEndHomeo (1/2) (by norm_num) p

/-- On the horoball `Im ζ > 1/δ` the cusp exponential has norm `< exp (-2π/δ)`. -/
theorem cuspExponential_norm_lt (δ : ℝ) (z : UpperHalfPlane)
    (hz : 1 / δ < (cuspParameter z).im) :
    ‖cuspExponential z‖ < Real.exp (-2*Real.pi/δ) := by
  rw [cuspExponential,Complex.norm_exp]
  apply Real.exp_lt_exp.mpr
  have he : (2*Real.pi*Complex.I*cuspParameter z).re =
      -2*Real.pi*(cuspParameter z).im := by simp
  rw [he]
  have hm := mul_lt_mul_of_pos_left hz (by positivity : 0 < 2*Real.pi)
  calc -2*Real.pi*(cuspParameter z).im < -(2*Real.pi*(1/δ)) := by linarith
       _ = -2*Real.pi/δ := by ring

end Center.Native.Complex.CuspFilling
end

section
/-
# The native fan as a periodic fan

The height-one slices of the native fan are the closed triangles, edges and vertices of the
periodic `A₂` triangulation of `ℝ²`: they cover the plane, form a locally finite family, every
cone is a face of a three-dimensional triangle cone, and every cone is a translate of a face of
one of the two triangles at the origin.
-/

noncomputable section
open Set Function Topology
set_option autoImplicit false
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry ComplexGeometry.CuspFilling

/-- The index of the face `J` of the cone over `σ`. -/
private def rayIndex (σ : ToricCap.Tri) (J : Finset (Fin 3)) : NativeFanIndex :=
  ⟨nativeRayCone σ J,σ.1,σ.2.1,!σ.2.2,J,by
    rcases σ with ⟨a,b,d⟩
    simpa using nativeRayCone_faceCone a b (!d) J⟩

private theorem index_val (i : NativeFanIndex) : ∃ σ J, i.val=nativeRayCone σ J := by
  obtain ⟨a,b,d,J,h⟩ := i.property
  exact ⟨(a,b,!d),J,h.trans (nativeRayCone_faceCone a b d J).symm⟩

private theorem rayIndex_cone (σ : ToricCap.Tri) (J : Finset (Fin 3)) :
    (nativeSmoothFan.cone (rayIndex σ J)).realCone=nativeRayCone σ J :=
  nativeSmoothFan_cones _

private theorem coord_sum (σ : ToricCap.Tri) (k : Fin 3) (t : Fin 3 → ℝ) :
    nativeRayPair (ToricCap.dual σ k) (∑ i, t i • nativeRealRay σ i)=t k := by
  simp [map_sum,nativeRayDual_pair]

private theorem realRay_linearIndependent (σ : ToricCap.Tri) : LinearIndependent ℝ (nativeRealRay σ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (nativeRayPair (ToricCap.dual σ k)) hc
  rwa [coord_sum,map_zero] at h

private theorem card_lt (d : ℕ) (hd : d < 3) : Fintype.card {i : Fin 3 // i.val < d} ≤ d := by
  interval_cases d <;> decide

/-- A smooth cone with the real cone of a full triangle cone is three-dimensional. -/
private theorem dimension_eq (C : SmoothCone 3) (σ : ToricCap.Tri)
    (hC : C.realCone=nativeRayCone σ Finset.univ) : C.dimension=3 := by
  by_contra hne
  have hlt : C.dimension < 3 := lt_of_le_of_ne C.dimension_le hne
  let b : {i : Fin 3 // i.val < C.dimension} → (Fin 3 → ℝ) := fun i j => (C.basis i.val j : ℝ)
  have hsub : Submodule.span ℝ (Set.range (nativeRealRay σ)) ≤ Submodule.span ℝ (Set.range b) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have hm : nativeRealRay σ i ∈ C.realCone := by
      rw [hC]
      refine ⟨Pi.single i 1,?_,fun j hj => absurd (Finset.mem_univ j) hj,?_⟩
      · intro j
        simp only [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply,ite_smul]
    obtain ⟨t,-,hs,he⟩ := hm
    rw [he]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k.val < C.dimension
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩)
    · rw [hs k (by omega),zero_smul]
      exact Submodule.zero_mem _
  have h1 := finrank_span_eq_card (realRay_linearIndependent σ)
  have h2 := Submodule.finrank_mono hsub
  have h3 := finrank_range_le_card (R := ℝ) b
  have h4 := card_lt C.dimension hlt
  rw [Set.finrank] at h3
  simp only [Fintype.card_fin] at h1
  omega

private theorem lastCases_eq (v : Fin 2 → ℝ) : (Fin.lastCases 1 v : Fin 3 → ℝ)=![v 0,v 1,1] := by
  funext j
  fin_cases j <;> rfl

/-- Every height-one slice lies in the unit box of its triangle. -/
private theorem slice_box (σ : ToricCap.Tri) (J : Finset (Fin 3)) (v : Fin 2 → ℝ)
    (hv : (Fin.lastCases 1 v : Fin 3 → ℝ) ∈ nativeRayCone σ J) :
    (σ.1:ℝ) ≤ v 0 ∧ v 0 ≤ σ.1+1 ∧ (σ.2.1:ℝ) ≤ v 1 ∧ v 1 ≤ σ.2.1+1 := by
  obtain ⟨t,ht,-,he⟩ := hv
  rw [lastCases_eq] at he
  have e (k : Fin 3) : ![v 0,v 1,1] k=∑ i, t i*(ToricCap.ray σ i k : ℝ) := by
    rw [he]
    simp [nativeRealRay,Finset.sum_apply]
  have h2 : ∑ i, t i=1 := by
    have := e 2
    simp only [ToricCap.ray_height] at this
    simpa using this.symm
  have h0 : v 0=∑ i, t i*(ToricCap.ray σ i 0 : ℝ) := by simpa using e 0
  have h1 : v 1=∑ i, t i*(ToricCap.ray σ i 1 : ℝ) := by simpa using e 1
  have l0 : ∑ i, t i*(σ.1:ℝ) ≤ ∑ i, t i*(ToricCap.ray σ i 0 : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (ToricCap.ray_zero_bounds σ i).1) (ht i)
  have u0 : ∑ i, t i*(ToricCap.ray σ i 0 : ℝ) ≤ ∑ i, t i*((σ.1:ℝ)+1) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (ToricCap.ray_zero_bounds σ i).2) (ht i)
  have l1 : ∑ i, t i*(σ.2.1:ℝ) ≤ ∑ i, t i*(ToricCap.ray σ i 1 : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (ToricCap.ray_one_bounds σ i).1) (ht i)
  have u1 : ∑ i, t i*(ToricCap.ray σ i 1 : ℝ) ≤ ∑ i, t i*((σ.2.1:ℝ)+1) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (ToricCap.ray_one_bounds σ i).2) (ht i)
  rw [← Finset.sum_mul,h2,one_mul] at l0 u0 l1 u1
  exact ⟨h0 ▸ l0,h0 ▸ u0,h1 ▸ l1,h1 ▸ u1⟩

private theorem nativeSlice_complete : (⋃ i, fanSlice nativeSmoothFan i)=Set.univ := by
  refine Set.eq_univ_of_forall fun v => Set.mem_iUnion.2 ?_
  set a := ⌊v 0⌋
  set b := ⌊v 1⌋
  have ha := Int.floor_le (v 0)
  have ha' := Int.lt_floor_add_one (v 0)
  have hb := Int.floor_le (v 1)
  have hb' := Int.lt_floor_add_one (v 1)
  by_cases hxy : v 0-a+(v 1-b) ≤ 1
  · refine ⟨rayIndex (a,b,true) Finset.univ,?_⟩
    show (Fin.lastCases 1 v : Fin 3 → ℝ) ∈ (nativeSmoothFan.cone _).realCone
    rw [rayIndex_cone,lastCases_eq]
    refine ⟨![1-(v 0-a)-(v 1-b),v 0-a,v 1-b],?_,fun j hj => absurd (Finset.mem_univ j) hj,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext k
      fin_cases k <;> simp [nativeRealRay,ToricCap.ray,Fin.sum_univ_three] <;> ring
  · refine ⟨rayIndex (a,b,false) Finset.univ,?_⟩
    show (Fin.lastCases 1 v : Fin 3 → ℝ) ∈ (nativeSmoothFan.cone _).realCone
    rw [rayIndex_cone,lastCases_eq]
    refine ⟨![1-(v 1-b),1-(v 0-a),v 0-a+(v 1-b)-1],?_,fun j hj => absurd (Finset.mem_univ j) hj,?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · funext k
      fin_cases k <;> simp [nativeRealRay,ToricCap.ray,Fin.sum_univ_three] <;> ring

private theorem nativeSlice_locallyFinite : LocallyFinite (fanSlice nativeSmoothFan) := by
  intro x
  refine ⟨Metric.ball x 1,Metric.ball_mem_nhds x one_pos,?_⟩
  refine (((Set.finite_Icc (⌊x 0⌋-2) (⌊x 0⌋+1)).prod ((Set.finite_Icc (⌊x 1⌋-2) (⌊x 1⌋+1)).prod
    (Set.finite_univ (α := Bool × Finset (Fin 3))))).image
    (fun p : ℤ × ℤ × Bool × Finset (Fin 3) => rayIndex (p.1,p.2.1,p.2.2.1) p.2.2.2)).subset ?_
  rintro i ⟨y,hy,hyB⟩
  obtain ⟨σ,J,hi⟩ := index_val i
  have hy' : (Fin.lastCases 1 y : Fin 3 → ℝ) ∈ nativeRayCone σ J := by
    have h : (Fin.lastCases 1 y : Fin 3 → ℝ) ∈ (nativeSmoothFan.cone i).realCone := hy
    rwa [nativeSmoothFan_cones,hi] at h
  obtain ⟨b0,b0',b1,b1'⟩ := slice_box σ J y hy'
  have hd0 : |y 0-x 0| < 1 := by
    have := (dist_le_pi_dist y x 0).trans_lt (Metric.mem_ball.1 hyB)
    rwa [Real.dist_eq] at this
  have hd1 : |y 1-x 1| < 1 := by
    have := (dist_le_pi_dist y x 1).trans_lt (Metric.mem_ball.1 hyB)
    rwa [Real.dist_eq] at this
  rw [abs_lt] at hd0 hd1
  have f0 := Int.floor_le (x 0)
  have f0' := Int.lt_floor_add_one (x 0)
  have f1 := Int.floor_le (x 1)
  have f1' := Int.lt_floor_add_one (x 1)
  have i0 : ((⌊x 0⌋-2 : ℤ) : ℝ) < σ.1 := by push_cast; linarith
  have i0' : (σ.1 : ℝ) < ((⌊x 0⌋+2 : ℤ) : ℝ) := by push_cast; linarith
  have i1 : ((⌊x 1⌋-2 : ℤ) : ℝ) < σ.2.1 := by push_cast; linarith
  have i1' : (σ.2.1 : ℝ) < ((⌊x 1⌋+2 : ℤ) : ℝ) := by push_cast; linarith
  have j0 : ⌊x 0⌋-2 < σ.1 := by exact_mod_cast i0
  have j0' : σ.1 < ⌊x 0⌋+2 := by exact_mod_cast i0'
  have j1 : ⌊x 1⌋-2 < σ.2.1 := by exact_mod_cast i1
  have j1' : σ.2.1 < ⌊x 1⌋+2 := by exact_mod_cast i1'
  refine ⟨(σ.1,σ.2.1,σ.2.2,J),
    ⟨⟨show ⌊x 0⌋-2 ≤ σ.1 by omega,show σ.1 ≤ ⌊x 0⌋+1 by omega⟩,
      ⟨show ⌊x 1⌋-2 ≤ σ.2.1 by omega,show σ.2.1 ≤ ⌊x 1⌋+1 by omega⟩,Set.mem_univ _⟩,?_⟩
  exact Subtype.ext hi.symm

/-- The native fan as a periodic fan with block `B₀`. -/
def nativePeriodicFan : PeriodicFan 2 NativeFanIndex where
  positive_rank := by norm_num
  fan := nativeSmoothFan
  heightOne := nativeFanHeightOne
  block := Center.Native.B₀
  unimodular := by norm_num [Center.Native.B₀,Matrix.det_fin_two]
  shears := nativeFanShears
  complete := nativeSlice_complete
  locallyFinite := nativeSlice_locallyFinite
  pure := by
    intro i
    obtain ⟨σ,J,hi⟩ := index_val i
    exact ⟨rayIndex σ Finset.univ,dimension_eq _ σ (rayIndex_cone σ _),
      nativeRayCone_isFace σ Finset.univ J (Finset.subset_univ J) _ _ ((nativeSmoothFan_cones i).trans hi) (rayIndex_cone σ _)⟩
  finite_mod_translation := by
    classical
    refine ⟨Finset.univ.image (fun p : Bool × Finset (Fin 3) => rayIndex (0,0,p.1) p.2),?_⟩
    intro i
    obtain ⟨σ,J,hi⟩ := index_val i
    refine ⟨rayIndex (0,0,σ.2.2) J,Finset.mem_image.2 ⟨(σ.2.2,J),Finset.mem_univ _,rfl⟩,
      ![-σ.2.1,σ.1],?_⟩
    apply Subtype.ext
    change realLatticeShear Center.Native.B₀ ![-σ.2.1,σ.1] '' nativeRayCone (0,0,σ.2.2) J=i.val
    rw [nativeRayCone_shear,hi]
    congr 1
    simp [ToricCap.shift]

/-- The fan of the native periodic fan is the native fan. -/
theorem nativePeriodicFan_fan : nativePeriodicFan.fan=nativeSmoothFan := rfl

/-- The height-one condition of the native periodic fan. -/
theorem nativePeriodicFan_heightOne : nativePeriodicFan.heightOne=nativeFanHeightOne := rfl

/-- The block of the native periodic fan is `B₀`. -/
theorem nativePeriodicFan_block : nativePeriodicFan.block=Center.Native.B₀ := rfl

/-- The shears of the native periodic fan are the native shears. -/
theorem nativePeriodicFan_shears : nativePeriodicFan.shears=nativeFanShears := rfl

end Center.Native.Complex.CuspFilling
end
end

section
noncomputable section
open Set Function Filter Topology Manifold
set_option autoImplicit false

namespace Center.Native.Complex.CuspFilling
open ComplexGeometry

variable {r : ℕ}

/-- The inclusion of the smaller punctured toric domain into the larger one. -/
private def toricIncl {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (p : ToricOpen r D'.radius) : ToricOpen r D.radius :=
  ⟨p.val, ⟨p.property.1, p.property.2.1, p.property.2.2.trans_le hR⟩⟩

private theorem toricIncl_injective {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius) :
    Injective (toricIncl (D := D) (D' := D') hR) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : ToricOpen r D.radius => z.val) h)

private theorem toricIncl_continuous {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius) :
    Continuous (toricIncl (D := D) (D' := D') hR) :=
  continuous_subtype_val.subtype_mk _

/-- With opposite monodromy and correction, the action of `ℓ` on the smaller domain is the
action of `-ℓ` on the larger one. -/
private theorem toricIncl_smul {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (hmono : D'.monodromy = -D.monodromy) (hcorr : ∀ q, D'.correction q = -D.correction q)
    (ℓ : Multiplicative (Fin r → ℤ)) (p : ToricOpen r D'.radius) :
    toricIncl hR ((cuspToricAction D').toSMul.smul ℓ p) =
      (cuspToricAction D).toSMul.smul ℓ⁻¹ (toricIncl hR p) := by
  apply Subtype.ext
  apply Prod.ext
  · ext j
    change p.val.1 j * p.val.2 ^ (D'.monodromy.mulVec ℓ.toAdd j) * cuspUnit D' ℓ.toAdd p.val.2 j =
      p.val.1 j * p.val.2 ^ (D.monodromy.mulVec (-ℓ.toAdd) j) * cuspUnit D (-ℓ.toAdd) p.val.2 j
    have hn : (fun i => ((-ℓ.toAdd) i : ℂ)) = -(fun i => (ℓ.toAdd i : ℂ)) := by ext i; simp
    rw [hmono, Matrix.neg_mulVec, Matrix.mulVec_neg]
    unfold cuspUnit
    rw [hcorr, hn, Matrix.neg_mulVec, Matrix.mulVec_neg]
  · rfl

private theorem toricMk_eq_iff (D : CuspPeriodData r) (x y : ToricOpen r D.radius) :
    cuspToricMk D x = cuspToricMk D y ↔
      ∃ g : Multiplicative (Fin r → ℤ), (cuspToricAction D).toSMul.smul g y = x := by
  let _ := cuspToricAction D
  change Quotient.mk _ x = Quotient.mk _ y ↔ _
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  rfl

private theorem toricMk_surjective (D : CuspPeriodData r) : Surjective (cuspToricMk D) := by
  let _ := cuspToricAction D
  intro q
  exact Quotient.inductionOn q fun p => ⟨p, rfl⟩

private theorem toricMk_continuous (D : CuspPeriodData r) : Continuous (cuspToricMk D) := by
  let _ := cuspToricAction D
  exact continuous_quotient_mk'

/-- The map of toric quotients induced by the inclusion. -/
private def toricQuotIncl {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (hmono : D'.monodromy = -D.monodromy) (hcorr : ∀ q, D'.correction q = -D.correction q) :
    CuspToricQuotient D' → CuspToricQuotient D := by
  letI := cuspToricAction D'
  exact Quotient.lift (fun p => cuspToricMk D (toricIncl hR p)) (by
    intro p q h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    apply (toricMk_eq_iff D _ _).mpr
    refine ⟨g⁻¹, ?_⟩
    rw [← toricIncl_smul hR hmono hcorr]
    exact congrArg (toricIncl hR) hg)

private theorem toricQuotIncl_mk {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (hmono : D'.monodromy = -D.monodromy) (hcorr : ∀ q, D'.correction q = -D.correction q)
    (p : ToricOpen r D'.radius) :
    toricQuotIncl hR hmono hcorr (cuspToricMk D' p) = cuspToricMk D (toricIncl hR p) := rfl

private theorem toricQuotIncl_injective {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (hmono : D'.monodromy = -D.monodromy) (hcorr : ∀ q, D'.correction q = -D.correction q) :
    Injective (toricQuotIncl hR hmono hcorr) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := toricMk_surjective D' x
  obtain ⟨q, rfl⟩ := toricMk_surjective D' y
  rw [toricQuotIncl_mk, toricQuotIncl_mk, toricMk_eq_iff] at hxy
  obtain ⟨g, hg⟩ := hxy
  apply (toricMk_eq_iff D' _ _).mpr
  refine ⟨g⁻¹, toricIncl_injective hR ?_⟩
  rw [toricIncl_smul hR hmono hcorr, inv_inv]
  exact hg

private theorem toricQuotIncl_continuous {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (hmono : D'.monodromy = -D.monodromy) (hcorr : ∀ q, D'.correction q = -D.correction q) :
    Continuous (toricQuotIncl hR hmono hcorr) := by
  let _ := cuspToricAction D'
  exact ((toricMk_continuous D).comp (toricIncl_continuous hR)).quotient_lift _

private theorem toricIncl_isOpenMap {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius) :
    IsOpenMap (toricIncl (D := D) (D' := D') hR) :=
  (toricOpenSet r D.radius).isOpen.isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr
    (toricOpenSet r D'.radius).isOpen.isOpenMap_subtype_val

private theorem toricQuotIncl_isOpenMap {D D' : CuspPeriodData r} (hR : D'.radius ≤ D.radius)
    (hmono : D'.monodromy = -D.monodromy) (hcorr : ∀ q, D'.correction q = -D.correction q) :
    IsOpenMap (toricQuotIncl hR hmono hcorr) := by
  intro V hV
  have hmk : IsOpenMap (cuspToricMk D) := by
    let _ := (cuspToricAtlas D).charts
    exact (cuspToricMk_localBiholomorphic D).isOpenMap
  have he : toricQuotIncl hR hmono hcorr '' V =
      cuspToricMk D '' (toricIncl hR '' (cuspToricMk D' ⁻¹' V)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, rfl⟩ := toricMk_surjective D' x
      exact ⟨toricIncl hR p, ⟨p, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨cuspToricMk D' p, hp, rfl⟩
  rw [he]
  exact hmk _ (toricIncl_isOpenMap hR _ (hV.preimage (toricMk_continuous D')))

/-- If `D'` has smaller radius and opposite monodromy and correction to the native cusp period
data, the action of `ℓ` for `D'` on the smaller punctured toric domain is the native action of
`-ℓ`. Hence the inclusion of toric domains descends to a biholomorphism of the `D'`-quotient onto
the open part `‖q‖ < D'.radius` of the native toric quotient. -/
private theorem cuspToric_restriction (c : ℂ) (hc : AdmissibleConstant c) (D' : CuspPeriodData 2)
    (hR : D'.radius ≤ (nativeCuspPeriodData c hc).radius)
    (hmono : D'.monodromy = -(nativeCuspPeriodData c hc).monodromy)
    (hcorr : ∀ q, D'.correction q = -(nativeCuspPeriodData c hc).correction q) :
    ∃ K : CuspToricQuotient D' ≃ₜ {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < D'.radius},
      Bihol (E := (Fin 2 → ℂ) × ℂ) (F := (Fin 2 → ℂ) × ℂ) (cuspToricAtlas D').charts
        (by letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
            exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
              (⟨{q | ‖correctedCuspHeight hc q‖ < D'.radius},by
                have hh : Continuous (correctedCuspHeight hc) :=
                  (continuous_snd.comp continuous_subtype_val).quotient_lift _
                exact isOpen_lt hh.norm continuous_const⟩ :
                TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) K ∧
      ∀ p : ToricOpen 2 D'.radius, (K (cuspToricMk D' p)).val =
        cuspToricMk (nativeCuspPeriodData c hc) ⟨p.val, ⟨p.property.1, p.property.2.1, p.property.2.2.trans_le hR⟩⟩ := by
  set D := nativeCuspPeriodData c hc
  let F := toricQuotIncl hR hmono hcorr
  have hemb : IsOpenEmbedding F := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (toricQuotIncl_continuous hR hmono hcorr) (toricQuotIncl_injective hR hmono hcorr)
    (toricQuotIncl_isOpenMap hR hmono hcorr)
  have hrange : Set.range F = {q | ‖correctedCuspHeight hc q‖ < D'.radius} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨p, rfl⟩ := toricMk_surjective D' x
      exact p.property.2.2
    · intro hy
      obtain ⟨x, rfl⟩ := toricMk_surjective D y
      exact ⟨cuspToricMk D' ⟨x.val, ⟨x.property.1, x.property.2.1, hy⟩⟩, rfl⟩
  let U : TopologicalSpace.Opens (CuspToricQuotient D) :=
    ⟨{q | ‖correctedCuspHeight hc q‖ < D'.radius}, by
      have hh : Continuous (correctedCuspHeight hc) :=
        (continuous_snd.comp continuous_subtype_val).quotient_lift _
      exact isOpen_lt hh.norm continuous_const⟩
  let K : CuspToricQuotient D' ≃ₜ U :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let _ := (cuspToricAtlas D').charts
  let _ := (cuspToricAtlas D).charts
  let _ := (cuspToricAtlas D).manifold
  have hloc' := cuspToricMk_localBiholomorphic D'
  have hloc := cuspToricMk_localBiholomorphic D
  have hincl : ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1
      (toricIncl (D := D) (D' := D') hR) :=
    (ComplexManifold.holomorphic_into_open_iff (toricOpenSet 2 D.radius) _).mpr contMDiff_subtype_val
  refine ⟨K, ⟨?_, ?_⟩, fun p => rfl⟩
  · show ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1 (K : CuspToricQuotient D' → U)
    have hcomp : ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1
        (fun p => (K (cuspToricMk D' p) : U)) :=
      (ComplexManifold.holomorphic_into_open_iff U _).mpr (hloc.contMDiff.comp hincl)
    intro x
    obtain ⟨p, rfl⟩ := toricMk_surjective D' x
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hloc' p) (hcomp p)
  · show ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1 (K.symm : U → CuspToricQuotient D')
    intro y
    obtain ⟨x, hx⟩ := toricMk_surjective D y.val
    have hxW : ‖x.val.2‖ < D'.radius := by
      have h := y.property
      rw [← hx] at h
      exact h
    let p₀ : ToricOpen 2 D'.radius := ⟨x.val, ⟨x.property.1, x.property.2.1, hxW⟩⟩
    let j : ToricOpen 2 D.radius → ToricOpen 2 D'.radius := fun z =>
      if h : ‖z.val.2‖ < D'.radius then ⟨z.val, ⟨z.property.1, z.property.2.1, h⟩⟩ else p₀
    let W : Set (ToricOpen 2 D.radius) := {z | ‖z.val.2‖ < D'.radius}
    have hW : IsOpen W := isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const
    have hjW : ∀ z ∈ W, (j z).val = z.val := fun z hz => by
      simp only [j]
      rw [dif_pos (show ‖z.val.2‖ < D'.radius from hz)]
    have hj : ∀ z ∈ W, ContMDiffAt 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1 j z := by
      intro z hz
      have hev : (Subtype.val ∘ j) =ᶠ[𝓝 z] Subtype.val := by
        filter_upwards [hW.mem_nhds hz] with w hw
        exact hjW w hw
      have hcont : ContinuousAt j z := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        exact continuous_subtype_val.continuousAt.congr hev.symm
      exact ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
        (ComplexManifold.open_inclusion (toricOpenSet 2 D'.radius) (j z)) hcont
        (contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq hev)
    have hσ := (hloc x).localInverse_contMDiffAt
    have hσx : (hloc x).localInverse (cuspToricMk D x) = x :=
      (hloc x).localInverse_left_inv (hloc x).localInverse_mem_target
    rw [hx] at hσ hσx
    let Ψ : U → CuspToricQuotient D' := fun y' => cuspToricMk D' (j ((hloc x).localInverse y'.val))
    have hΨ : ContMDiffAt 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1 Ψ y := by
      have hσW : (hloc x).localInverse y.val ∈ W := by
        simp only [W, Set.mem_ofPred_eq, hσx]
        exact hxW
      have h1 := hj _ hσW
      exact hloc'.contMDiff.contMDiffAt.comp y (h1.comp y (hσ.comp y contMDiff_subtype_val.contMDiffAt))
    refine hΨ.congr_of_eventuallyEq ?_
    have hsrc : (hloc x).localInverse.source ∈ 𝓝 y.val := by
      have h := (hloc x).localInverse_open_source.mem_nhds (hloc x).localInverse_mem_source
      rwa [hx] at h
    have hσW : (hloc x).localInverse y.val ∈ W := by
      simp only [W, Set.mem_ofPred_eq, hσx]
      exact hxW
    have hWσ : (hloc x).localInverse ⁻¹' W ∈ 𝓝 y.val :=
      hσ.continuousAt.preimage_mem_nhds (hW.mem_nhds hσW)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.inter_mem hsrc hWσ)]
      with y' hy'
    apply K.symm_apply_eq.mpr
    apply Subtype.ext
    change y'.val = cuspToricMk D (toricIncl hR (j ((hloc x).localInverse y'.val)))
    have hi : toricIncl hR (j ((hloc x).localInverse y'.val)) = (hloc x).localInverse y'.val :=
      Subtype.ext (hjW _ hy'.2)
    rw [hi]
    exact ((hloc x).localInverse_right_inv hy'.1).symm

end Center.Native.Complex.CuspFilling
end

section
/-
# The native end is the punctured toric disc `‖h‖ < exp (-2π/δ)`

The native end `e(A_c × (0, δ))` is biholomorphic to the part `‖h‖ < exp (-2π/δ)` of the
corrected toric cusp quotient. The identification is patched from the annular identifications
with horocyclic radius `1/2` around each collar radius `r ∈ (0, δ)`: on overlaps they agree, since
each is given by the same formula `[(exp (2πi (L(s) x - g(s))), exp (2πi s))]`,
`s = θ + i/r`.
-/

noncomputable section
open Set Function Topology Manifold
set_option autoImplicit false
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry

section Patching
variable {c : ℂ} (hc : AdmissibleConstant c) {δ : ℝ} (hδ1 : δ < 1)
  (hρ : Real.exp (-2*Real.pi/δ) < (nativeCuspData c).radius)

private theorem halfPos : (0:ℝ) < 1/2 := by norm_num

/-- The annulus parameters `(r/2, (r+δ)/2)` with horocyclic radius `1/2`. -/
private def annulusAt (r : Set.Ioo (0:ℝ) δ) : NativeAnnularParameters c where
  R := 1/2
  half_le := le_rfl
  inner := r.val/2
  outer := (r.val+δ)/2
  inner_positive := by linarith [r.property.1]
  ordered := by linarith [r.property.1, r.property.2]
  outer_less_one := by linarith [r.property.2]
  disc := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1, r.property.1]
    have htδ : t < δ := by linarith [ht.2, r.property.2]
    have h1 : 2*Real.pi/δ < 2*Real.pi/t := div_lt_div_of_pos_left (by positivity) ht0 htδ
    refine lt_trans (Real.exp_lt_exp.mpr ?_) hρ
    have e1 : -4*Real.pi*(1/2)/t = -(2*Real.pi/t) := by ring
    have e2 : -2*Real.pi/δ = -(2*Real.pi/δ) := by ring
    rw [e1, e2]; linarith

private theorem annulusAt_mem (r : Set.Ioo (0:ℝ) δ) {t : ℝ} :
    t ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer ↔
      r.val/2 < t ∧ t < (r.val+δ)/2 := Iff.rfl

private theorem annulusAt_center (r : Set.Ioo (0:ℝ) δ) :
    r.val ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer := by
  rw [annulusAt_mem]
  constructor <;> linarith [r.property.1, r.property.2]

/-- Every point of the mapping torus is the class of some `(x, θ)`. -/
private theorem boundary_rep (b : Center.Native.MappingTorus) :
    ∃ θ x, b = nativeBoundaryMk θ x := by
  induction b using Quotient.inductionOn with
  | h p =>
    obtain ⟨y, θ⟩ := p
    obtain ⟨x, rfl⟩ := Center.Native.toTorus_surjective y
    exact ⟨θ, x, rfl⟩

private theorem nativeQ_half_norm (θ t : ℝ) :
    ‖nativeQ (1/2) θ t‖ = Real.exp (-2*Real.pi/t) := by
  rw [nativeQ, cuspExp_norm]
  congr 1
  have hs : nativeS (1/2) θ t = (θ:ℂ)+Complex.I*((1/t:ℝ):ℂ) := by
    simp only [nativeS]; push_cast; ring
  rw [hs]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, zero_add, one_mul]
  ring

/-- The cusp end map with horocyclic radius `1/2`. -/
private abbrev endMap := Center.Native.cuspEnd (1/2) halfPos

private theorem endMap_open : IsOpenEmbedding endMap :=
  Center.Native.cuspEnd_isOpenEmbedding halfPos (Center.Native.horoballPreciselyInvariant le_rfl)

/-- The collar part `t < δ` of `MT(g₀) × (0,1)`. -/
private abbrev EndBase (δ : ℝ) := {p : Center.Native.MappingTorus × Center.Native.Collar // (p.2:ℝ) < δ}

private theorem endBase_open (δ : ℝ) :
    IsOpenEmbedding (Subtype.val : EndBase δ → Center.Native.MappingTorus × Center.Native.Collar) :=
  (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).isOpenEmbedding_subtypeVal

private theorem endBase_range (δ : ℝ) :
    Set.range (endMap ∘ (Subtype.val : EndBase δ → _)) = (nativeEndOpen δ : Set Center.Native.OpenCenter) := by
  rw [Set.range_comp, Subtype.range_coe_subtype]
  rfl

/-- The collar coordinates of the native end. -/
private def endHomeo (δ : ℝ) : EndBase δ ≃ₜ nativeEndOpen δ :=
  (endMap_open.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (endBase_range δ))

private theorem endHomeo_val (p : EndBase δ) : ((endHomeo δ p : nativeEndOpen δ) : Center.Native.OpenCenter) =
    endMap p.val := rfl

/-- The inclusion of the boundary annulus around `r` into the collar part. -/
private def annulusIncl (r : Set.Ioo (0:ℝ) δ) :
    NativeBoundaryAnnulus (annulusAt hδ1 hρ r) → EndBase δ :=
  fun q => ⟨(q.1, ⟨q.2.val, (annulusAt hδ1 hρ r).inner_positive.trans q.2.property.1,
    q.2.property.2.trans (annulusAt hδ1 hρ r).outer_less_one⟩),
    by have h := q.2.property.2; change q.2.val < (r.val+δ)/2 at h; linarith [r.property.2]⟩

private theorem annulusIncl_open (r : Set.Ioo (0:ℝ) δ) : IsOpenEmbedding (annulusIncl hδ1 hρ r) := by
  let P := annulusAt hδ1 hρ r
  have h : IsOpenEmbedding (fun t : Set.Ioo P.inner P.outer =>
      (⟨t.val,⟨P.inner_positive.trans t.property.1,t.property.2.trans P.outer_less_one⟩⟩ :
        Center.Native.Collar)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · fun_prop
    · intro x y h; exact Subtype.ext (congrArg (fun z : Center.Native.Collar => z.val) h)
    · exact isOpen_Ioo.isOpenMap_subtype_val.codRestrict _
  exact (IsOpenEmbedding.of_comp_iff _ (endBase_open δ)).mp (IsOpenEmbedding.id.prodMap h)

private theorem annulusEmbedding_eq (r : Set.Ioo (0:ℝ) δ) (q : NativeBoundaryAnnulus (annulusAt hδ1 hρ r)) :
    nativeAnnularEmbedding (annulusAt hδ1 hρ r) q = endMap (annulusIncl hδ1 hρ r q).val := rfl

/-- The open annulus around `r` in the open center. -/
private def annulusOpen (r : Set.Ioo (0:ℝ) δ) : TopologicalSpace.Opens Center.Native.OpenCenter :=
  ⟨Set.range (nativeAnnularEmbedding (annulusAt hδ1 hρ r)),
    (endMap_open.comp ((endBase_open δ).comp (annulusIncl_open hδ1 hρ r))).isOpen_range⟩

private theorem annulusOpen_le (r : Set.Ioo (0:ℝ) δ) : annulusOpen hδ1 hρ r ≤ nativeEndOpen δ := by
  rintro _ ⟨q, rfl⟩
  exact ⟨(annulusIncl hδ1 hρ r q).val, (annulusIncl hδ1 hρ r q).property, rfl⟩

/-- The patched map on the collar part: the annular identification around the point's own
radius. -/
private def patch (p : EndBase δ) : CuspToricQuotient (nativeCuspPeriodData c hc) :=
  let r : Set.Ioo (0:ℝ) δ := ⟨p.val.2.val, p.val.2.property.1, p.property⟩
  (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc
    (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) (p.val.1, ⟨p.val.2.val, annulusAt_center hδ1 hρ r⟩))).val

/-- Two annular identifications with horocyclic radius `1/2` agree on common points. -/
private theorem annular_agree (r r' : Set.Ioo (0:ℝ) δ) (b : Center.Native.MappingTorus) (t : ℝ)
    (ht : t ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer)
    (ht' : t ∈ Set.Ioo (annulusAt hδ1 hρ r').inner (annulusAt hδ1 hρ r').outer) :
    (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc
      (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) (b, ⟨t, ht⟩))).val =
    (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r') hc
      (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r') (b, ⟨t, ht'⟩))).val := by
  obtain ⟨θ, x, rfl⟩ := boundary_rep b
  rw [nativeHolomorphicCuspIdentification_formula, nativeHolomorphicCuspIdentification_formula]
  rfl

private theorem patch_eq (r : Set.Ioo (0:ℝ) δ) (p : EndBase δ)
    (hp : (p.val.2:ℝ) ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer) :
    patch hc hδ1 hρ p = (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc
      (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) (p.val.1, ⟨p.val.2.val, hp⟩))).val :=
  annular_agree hc hδ1 hρ _ r _ _ _ hp

private theorem patch_annulusIncl (r : Set.Ioo (0:ℝ) δ) :
    patch hc hδ1 hρ ∘ annulusIncl hδ1 hρ r = Subtype.val ∘ nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc ∘
      nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) := by
  funext q
  exact patch_eq hc hδ1 hρ r _ q.2.property

/-- The explicit formula of the patched map. -/
private theorem patch_formula (θ : ℝ) (x : Center.Native.E 4) (t : Center.Native.Collar) (ht : (t:ℝ) < δ) :
    ∃ h, patch hc hδ1 hρ ⟨(nativeBoundaryMk θ x, t), ht⟩ = cuspToricMk (nativeCuspPeriodData c hc)
      ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
        (nativeLogPeriodMap c (nativeS (1/2) θ t) (realForm.embed x) j-nativeAffineGauge c (nativeS (1/2) θ t) j))),
        nativeQ (1/2) θ t), h⟩ := by
  refine ⟨⟨fun j => Complex.exp_ne_zero _, ?_, ?_⟩, ?_⟩
  · rw [nativeQ_half_norm]; exact Real.exp_pos _
  · rw [nativeQ_half_norm]
    let r : Set.Ioo (0:ℝ) δ := ⟨t.val, t.property.1, ht⟩
    have h := (annulusAt hδ1 hρ r).disc t.val
      ⟨le_of_lt (annulusAt_center hδ1 hρ r).1, le_of_lt (annulusAt_center hδ1 hρ r).2⟩
    have e : -4*Real.pi*(1/2:ℝ)/t.val = -2*Real.pi/t.val := by ring
    change Real.exp (-4*Real.pi*(1/2:ℝ)/t.val) < _ at h
    rw [e] at h
    exact h
  · simp only [patch]
    rw [nativeHolomorphicCuspIdentification_formula]
    rfl

private theorem patch_height (p : EndBase δ) :
    ‖correctedCuspHeight hc (patch hc hδ1 hρ p)‖ = Real.exp (-2*Real.pi/p.val.2) := by
  obtain ⟨⟨b, t⟩, hp⟩ := p
  obtain ⟨θ, x, rfl⟩ := boundary_rep b
  obtain ⟨h, he⟩ := patch_formula hc hδ1 hρ θ x t hp
  rw [he, correctedCuspHeight_mk]
  exact nativeQ_half_norm θ t

private theorem patch_injective : Injective (patch hc hδ1 hρ) := by
  intro p p' h
  have hh := congrArg (fun q => ‖correctedCuspHeight hc q‖) h
  simp only [patch_height] at hh
  have ht : (p.val.2:ℝ) = p'.val.2 := by
    have h1 := Real.exp_injective hh
    have h0 := p.val.2.property.1
    have h0' := p'.val.2.property.1
    field_simp at h1
    linarith
  let r : Set.Ioo (0:ℝ) δ := ⟨p.val.2.val, p.val.2.property.1, p.property⟩
  have hp' : (p'.val.2:ℝ) ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer := by
    rw [← ht]; exact annulusAt_center hδ1 hρ r
  rw [patch_eq hc hδ1 hρ r p (annulusAt_center hδ1 hρ r), patch_eq hc hδ1 hρ r p' hp'] at h
  have h2 := (nativeCuspAnnulusHomeomorph _).injective
    ((nativeHolomorphicCuspIdentification _ hc).injective (Subtype.ext h))
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg (fun q : NativeBoundaryAnnulus _ => (q.2 : ℝ)) h2
  apply Subtype.ext
  exact Prod.ext h3 (Subtype.ext h4)

private theorem patch_cover (p : EndBase δ) :
    ∃ (r : Set.Ioo (0:ℝ) δ) (q : NativeBoundaryAnnulus (annulusAt hδ1 hρ r)), annulusIncl hδ1 hρ r q = p :=
  ⟨⟨p.val.2.val, p.val.2.property.1, p.property⟩, (p.val.1, ⟨p.val.2.val, annulusAt_center hδ1 hρ _⟩), rfl⟩

private theorem patch_continuous : Continuous (patch hc hδ1 hρ) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨r, q, rfl⟩ := patch_cover hδ1 hρ p
  rw [← (annulusIncl_open hδ1 hρ r).continuousAt_iff, patch_annulusIncl]
  exact (continuous_subtype_val.comp ((nativeHolomorphicCuspIdentification _ hc).continuous.comp
    (nativeCuspAnnulusHomeomorph _).continuous)).continuousAt

private theorem height_continuous : Continuous (correctedCuspHeight hc) :=
  (continuous_snd.comp continuous_subtype_val).quotient_lift _

private theorem height_bounds (q : CuspToricQuotient (nativeCuspPeriodData c hc)) :
    0 < ‖correctedCuspHeight hc q‖ ∧ ‖correctedCuspHeight hc q‖ < (nativeCuspPeriodData c hc).radius := by
  induction q using Quotient.inductionOn with
  | h p => exact p.property.2

private theorem radius_continuous (P : NativeAnnularParameters c) : Continuous (correctedNativeRadius P hc) := by
  apply continuous_const.div
  · exact (height_continuous hc).norm.log (fun x => ne_of_gt (height_bounds hc x).1)
  · intro x
    exact ne_of_lt (Real.log_neg (height_bounds hc x).1
      ((height_bounds hc x).2.trans (nativeCuspPeriodData c hc).less_one))

/-- The corrected annulus around `r`, as an open subset of the toric quotient. -/
private def correctedOpen (r : Set.Ioo (0:ℝ) δ) :
    TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc)) :=
  ⟨{x | correctedNativeRadius (annulusAt hδ1 hρ r) hc x ∈
      Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer},
    isOpen_Ioo.preimage (radius_continuous hc _)⟩

private theorem patch_open : IsOpenMap (patch hc hδ1 hρ) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨p, hpU, rfl⟩
  obtain ⟨r, q, rfl⟩ := patch_cover hδ1 hρ p
  refine ⟨(patch hc hδ1 hρ ∘ annulusIncl hδ1 hρ r) '' (annulusIncl hδ1 hρ r ⁻¹' U), ?_, ?_, ⟨q, hpU, rfl⟩⟩
  · rintro _ ⟨q', hq', rfl⟩
    exact ⟨_, hq', rfl⟩
  · rw [patch_annulusIncl]
    have hv : IsOpenMap (Subtype.val : CorrectedAnnulus (annulusAt hδ1 hρ r) hc → _) :=
      (correctedOpen hc hδ1 hρ r).isOpen.isOpenMap_subtype_val
    exact (hv.comp ((nativeHolomorphicCuspIdentification _ hc).isOpenMap.comp
      (nativeCuspAnnulusHomeomorph _).isOpenMap)) _ (hU.preimage (annulusIncl_open hδ1 hρ r).continuous)

/-- Points of `‖h‖ < exp (-2π/δ)` and their corrected radii. -/
private theorem target_radius (hδ : 0 < δ) (q : CuspToricQuotient (nativeCuspPeriodData c hc)) :
    ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ) ↔
      0 < -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ ∧
        -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ < δ := by
  have hb := height_bounds hc q
  have hL : Real.log ‖correctedCuspHeight hc q‖ < 0 :=
    Real.log_neg hb.1 (hb.2.trans (nativeCuspPeriodData c hc).less_one)
  rw [← Real.log_lt_iff_lt_exp hb.1]
  constructor
  · intro h
    refine ⟨div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hL, ?_⟩
    rw [div_lt_iff_of_neg hL]
    have := (lt_div_iff₀ hδ).mp h
    linarith
  · rintro ⟨-, h⟩
    rw [div_lt_iff_of_neg hL] at h
    rw [lt_div_iff₀ hδ]
    linarith

private theorem correctedOpen_le (hδ : 0 < δ) (r : Set.Ioo (0:ℝ) δ) (q : CuspToricQuotient (nativeCuspPeriodData c hc))
    (hq : q ∈ correctedOpen hc hδ1 hρ r) : ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ) := by
  rw [target_radius hc hδ]
  have hq' : -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ ∈
      Set.Ioo (r.val/2) ((r.val+δ)/2) := hq
  have e : -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ =
      -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ := by ring
  rw [e] at hq'
  constructor <;> linarith [hq'.1, hq'.2, r.property.1, r.property.2]

private theorem correctedOpen_cover (hδ : 0 < δ) (q : CuspToricQuotient (nativeCuspPeriodData c hc))
    (hq : ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)) :
    ∃ r : Set.Ioo (0:ℝ) δ, q ∈ correctedOpen hc hδ1 hρ r := by
  obtain ⟨h0, h1⟩ := (target_radius hc hδ q).mp hq
  refine ⟨⟨_, h0, h1⟩, ?_⟩
  change -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ ∈
    Set.Ioo ((-2*Real.pi/Real.log ‖correctedCuspHeight hc q‖)/2)
      ((-2*Real.pi/Real.log ‖correctedCuspHeight hc q‖+δ)/2)
  have e : -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ =
      -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ := by ring
  rw [e]
  constructor <;> linarith

private theorem patch_range (hδ : 0 < δ) : Set.range (patch hc hδ1 hρ) =
    {q | ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    change ‖correctedCuspHeight hc (patch hc hδ1 hρ p)‖ < _
    rw [patch_height]
    have h0 := p.val.2.property.1
    have h1 : 2*Real.pi/δ < 2*Real.pi/p.val.2 := div_lt_div_of_pos_left (by positivity) h0 p.property
    apply Real.exp_lt_exp.mpr
    have e1 : -2*Real.pi/(p.val.2:ℝ) = -(2*Real.pi/p.val.2) := by ring
    have e2 : -2*Real.pi/δ = -(2*Real.pi/δ) := by ring
    rw [e1, e2]; linarith
  · intro hq
    obtain ⟨r, hr⟩ := correctedOpen_cover hc hδ1 hρ hδ q hq
    let w : CorrectedAnnulus (annulusAt hδ1 hρ r) hc := ⟨q, hr⟩
    obtain ⟨b, hb⟩ := (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r)).surjective
      ((nativeHolomorphicCuspIdentification _ hc).symm w)
    refine ⟨annulusIncl hδ1 hρ r b, ?_⟩
    have h : patch hc hδ1 hρ (annulusIncl hδ1 hρ r b) =
        (nativeHolomorphicCuspIdentification _ hc (nativeCuspAnnulusHomeomorph _ b)).val :=
      patch_eq hc hδ1 hρ r _ b.2.property
    rw [h, hb, Homeomorph.apply_symm_apply]

private theorem patch_openEmbedding : IsOpenEmbedding (patch hc hδ1 hρ) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (patch_continuous hc hδ1 hρ)
    (patch_injective hc hδ1 hρ) (patch_open hc hδ1 hρ)

/-- The patched homeomorphism of the native end. -/
private def endIdentification (hδ : 0 < δ) : nativeEndOpen δ ≃ₜ
    {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)} :=
  (endHomeo δ).symm.trans ((patch_openEmbedding hc hδ1 hρ).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (patch_range hc hδ1 hρ hδ)))

private theorem endIdentification_val (hδ : 0 < δ) (p : EndBase δ) :
    (endIdentification hc hδ1 hρ hδ (endHomeo δ p)).val = patch hc hδ1 hρ p := by
  simp only [endIdentification, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

/-- On each annulus the patched map is the annular identification. -/
private theorem endIdentification_annulus (hδ : 0 < δ) (r : Set.Ioo (0:ℝ) δ) (y : nativeEndOpen δ)
    (v : NativeCuspAnnulus (annulusAt hδ1 hρ r)) (h : y.val = v.val) :
    (endIdentification hc hδ1 hρ hδ y).val = (nativeHolomorphicCuspIdentification _ hc v).val := by
  obtain ⟨q, rfl⟩ := (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r)).surjective v
  have hy : endHomeo δ (annulusIncl hδ1 hρ r q) = y := Subtype.ext h.symm
  rw [← hy, endIdentification_val]
  exact congrFun (patch_annulusIncl hc hδ1 hρ r) q

private theorem endIdentification_symm_annulus (hδ : 0 < δ) (r : Set.Ioo (0:ℝ) δ)
    (q : {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)})
    (w : CorrectedAnnulus (annulusAt hδ1 hρ r) hc) (h : q.val = w.val) :
    ((endIdentification hc hδ1 hρ hδ).symm q).val = ((nativeHolomorphicCuspIdentification _ hc).symm w).val := by
  let v := (nativeHolomorphicCuspIdentification _ hc).symm w
  let y : nativeEndOpen δ := ⟨v.val, annulusOpen_le hδ1 hρ r v.property⟩
  have hy := endIdentification_annulus hc hδ1 hρ hδ r y v rfl
  rw [show nativeHolomorphicCuspIdentification _ hc v = w from Homeomorph.apply_symm_apply _ _, ← h] at hy
  rw [show q = endIdentification hc hδ1 hρ hδ y from (Subtype.ext hy).symm, Homeomorph.symm_apply_apply]

end Patching

/-- The native end `e(A_c × (0, δ))` is biholomorphic to the part `‖h‖ < exp (-2π/δ)` of the
corrected toric cusp quotient, by `[z, x] ↦ [(exp (2πi L(ζ)(x - k(ζ))), exp (2πi ζ))]` on horoball
representatives, `ζ = ζ(z)`. -/
private theorem nativeEnd_identification (c : ℂ) (hc : AdmissibleConstant c) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ : Real.exp (-2*Real.pi/δ) < (nativeCuspPeriodData c hc).radius) :
    ∃ G : nativeEndOpen δ ≃ₜ {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)},
      Bihol (E := EuclideanSpace ℂ (Fin 3)) (F := (Fin 2 → ℂ) × ℂ)
        (by letI := (constructedOpenAtlas c hc).charts
            exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3)) (nativeEndOpen δ)))
        (by letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
            exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
              (⟨{q | ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)},by
                have hh : Continuous (correctedCuspHeight hc) :=
                  (continuous_snd.comp continuous_subtype_val).quotient_lift _
                exact isOpen_lt hh.norm continuous_const⟩ :
                TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) G ∧
      ∀ (z : UpperHalfPlane) (x : Center.Native.E 4) (hz : 1 / δ < (cuspParameter z).im),
        (G ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem δ hδ hδ1 z x hz⟩).val =
          cuspToricMk (nativeCuspPeriodData c hc)
            ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
              (nativeLogPeriodMap c (cuspParameter z)
                (realForm.embed x-nativeCuspPolynomial (cuspParameter z))) j)),cuspExponential z),by
              refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
              exact (cuspExponential_norm_lt δ z hz).trans hρ⟩ := by
  let D := nativeCuspPeriodData c hc
  let G := endIdentification hc hδ1 hρ hδ
  let _ := (constructedOpenAtlas c hc).charts
  let _ := (cuspToricAtlas D).charts
  have : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 Center.Native.OpenCenter :=
    (constructedOpenAtlas c hc).manifold
  have : IsManifold 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1 (CuspToricQuotient D) := (cuspToricAtlas D).manifold
  let T : TopologicalSpace.Opens (CuspToricQuotient D) :=
    ⟨{q | ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)},
      isOpen_lt (height_continuous hc).norm continuous_const⟩
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · suffices key : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1
        (fun y : nativeEndOpen δ => (⟨(G y).val, (G y).property⟩ : T)) from key
    apply (ComplexManifold.holomorphic_into_open_iff T _).mpr
    let W : Set.Ioo (0:ℝ) δ → TopologicalSpace.Opens (nativeEndOpen δ) := fun r =>
      ⟨Subtype.val ⁻¹' (annulusOpen hδ1 hρ r : Set Center.Native.OpenCenter),
        (annulusOpen hδ1 hρ r).isOpen.preimage continuous_subtype_val⟩
    have hcov : ∀ y : nativeEndOpen δ, ∃ r, y ∈ W r := by
      intro y
      obtain ⟨p, rfl⟩ := (endHomeo δ).surjective y
      obtain ⟨r, q, rfl⟩ := patch_cover hδ1 hρ p
      exact ⟨r, q, rfl⟩
    apply (ComplexManifold.holomorphic_iff_on_openCover W hcov _).mpr
    intro r
    obtain ⟨d, hd⟩ := ComplexManifold.open_restriction_trans (E := EuclideanSpace ℂ (Fin 3)) (nativeEndOpen δ) (annulusOpen hδ1 hρ r)
      (annulusOpen_le hδ1 hρ r)
    have h1 : ContMDiff (M := annulusOpen hδ1 hρ r) (M' := correctedOpen hc hδ1 hρ r)
        𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1
        (fun v => nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc v) :=
      (nativeHolomorphicCuspIdentification_biholomorphic (annulusAt hδ1 hρ r) hc).1
    have h2 := ((contMDiff_subtype_val (I := 𝓘(ℂ, (Fin 2 → ℂ) × ℂ)) (n := 1)
      (U := correctedOpen hc hδ1 hρ r)).comp h1).comp d.symm.contMDiff
    refine (contMDiff_congr (fun w => ?_)).mpr h2
    obtain ⟨v, rfl⟩ := d.surjective w
    have e1 := endIdentification_annulus hc hδ1 hρ hδ r (d v : nativeEndOpen δ) v (hd v)
    have e2 : d.symm (d v) = v := d.symm_apply_apply v
    show (G (d v : nativeEndOpen δ)).val =
      (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc (d.symm (d v))).val
    rw [e2]
    exact e1
  · suffices key : ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (fun q : T => G.symm ⟨q.val, q.property⟩) from key
    apply (ComplexManifold.holomorphic_into_open_iff (nativeEndOpen δ) _).mpr
    let W : Set.Ioo (0:ℝ) δ → TopologicalSpace.Opens T := fun r =>
      ⟨Subtype.val ⁻¹' (correctedOpen hc hδ1 hρ r : Set (CuspToricQuotient D)),
        (correctedOpen hc hδ1 hρ r).isOpen.preimage continuous_subtype_val⟩
    have hcov : ∀ q : T, ∃ r, q ∈ W r := fun q => correctedOpen_cover hc hδ1 hρ hδ q.val q.property
    apply (ComplexManifold.holomorphic_iff_on_openCover W hcov _).mpr
    intro r
    obtain ⟨d, hd⟩ := ComplexManifold.open_restriction_trans (E := (Fin 2 → ℂ) × ℂ) T (correctedOpen hc hδ1 hρ r)
      (fun q hq => correctedOpen_le hc hδ1 hρ hδ r q hq)
    have h1 : ContMDiff (M := correctedOpen hc hδ1 hρ r) (M' := annulusOpen hδ1 hρ r)
        𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (fun w => (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc).symm w) :=
      (nativeHolomorphicCuspIdentification_biholomorphic (annulusAt hδ1 hρ r) hc).2
    have h2 := ((contMDiff_subtype_val (I := 𝓘(ℂ, EuclideanSpace ℂ (Fin 3))) (n := 1)
      (U := annulusOpen hδ1 hρ r)).comp h1).comp d.symm.contMDiff
    refine (contMDiff_congr (fun w => ?_)).mpr h2
    obtain ⟨v, rfl⟩ := d.surjective w
    have e1 := endIdentification_symm_annulus hc hδ1 hρ hδ r (d v : T) v (hd v)
    have e2 : d.symm (d v) = v := d.symm_apply_apply v
    show (G.symm (d v : T)).val =
      ((nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc).symm (d.symm (d v))).val
    rw [e2]
    exact e1
  · intro z x hz
    let θ := (cuspParameter z).re
    have hi : 0 < (cuspParameter z).im := by
      have := (Center.Native.cuspCoord z).im_pos
      have he : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by simp [cuspParameter]
      linarith
    have hlarge : 1 < (cuspParameter z).im := ((one_lt_div hδ).mpr hδ1).trans hz
    let t : Center.Native.Collar := ⟨1/(cuspParameter z).im, by positivity,
      (div_lt_one hi).mpr hlarge⟩
    have ht : (t:ℝ) < δ := by
      change 1/(cuspParameter z).im < δ
      rw [div_lt_iff₀ hi]
      rw [div_lt_iff₀ hδ] at hz
      linarith
    have he : endHomeo δ ⟨(nativeBoundaryMk θ x, t), ht⟩ =
        ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem δ hδ hδ1 z x hz⟩ := by
      apply Subtype.ext
      rw [endHomeo_val]
      have hcc : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by simp [cuspParameter]
      have hcr : (cuspParameter z).re = 2*(Center.Native.cuspCoord z).re := by simp [cuspParameter]
      let hp : Center.Native.HoroTotal (1/2) := ⟨(z,x), by
        change (1/2:ℝ) < (Center.Native.cuspCoord z).im
        linarith⟩
      have hq : ((nativeBoundaryMk θ x, t) : Center.Native.MappingTorus × Center.Native.Collar) =
          Center.Native.cuspEndHomeo (1/2) halfPos (Center.Native.cuspEndMk (1/2) hp) := by
        change _ = Center.Native.torusProj (Center.Native.horoCoordFun (1/2) halfPos hp)
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change nativeBoundaryMk θ x = nativeBoundaryMk (2*(Center.Native.cuspCoord z).re) x
          rw [← hcr]
        · change 1/(cuspParameter z).im = (1/2:ℝ)/(Center.Native.cuspCoord z).im
          rw [hcc]
          field_simp
      change endMap (nativeBoundaryMk θ x, t) = _
      rw [hq]
      exact Center.Native.cuspEnd_cuspEndHomeo (1/2) halfPos hp
    change (G ⟨Center.Native.openCenterMk (z,x), _⟩).val = _
    rw [← he]
    refine (endIdentification_val hc hδ1 hρ hδ _).trans ?_
    obtain ⟨h, hf⟩ := patch_formula hc hδ1 hρ θ x t ht
    rw [hf]
    have hs : nativeS (1/2) θ t = cuspParameter z := by
      have hne : ((cuspParameter z).im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
      change (θ:ℂ)+Complex.I*(2*(1/2:ℝ)/((1/(cuspParameter z).im:ℝ):ℂ)) = _
      push_cast
      field_simp
      rw [mul_comm]
      exact Complex.re_add_im _
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext j
      change Complex.exp (2*Real.pi*Complex.I*(nativeLogPeriodMap c (nativeS (1/2) θ t) (realForm.embed x) j -
        nativeAffineGauge c (nativeS (1/2) θ t) j)) = _
      rw [hs, nativeAffineGauge, ← nativeCuspPolynomial_eq, map_sub]
      rfl
    · change Complex.exp (2*Real.pi*Complex.I*nativeS (1/2) θ t) = cuspExponential z
      rw [hs]
      rfl

end Center.Native.Complex.CuspFilling
end

section
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry ComplexGeometry.CuspFilling

/-- The native correction `-C(q)` of the toric action, on a disc of radius `r ≤` the cusp radius. -/
def nativeCorrection (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
    (hrD : r ≤ (nativeCuspPeriodData c hc).radius) : Correction 2 where
  radius := r
  positive := hr
  less_one := hrD.trans_lt (nativeCuspPeriodData c hc).less_one
  value := nativeToricCorrection c
  holomorphic := by
    intro i j
    have h := ((nativeCuspPeriodData c hc).holomorphic i j).mono (Metric.ball_subset_ball hrD)
    exact h.neg

private theorem units_eq (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
    (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ) (hρ : ρ ≤ r) :
    nativeRestrictedUnits c hc ρ (hρ.trans hrD) =
      correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ := by
  have hv : (nativeRestrictedUnits c hc ρ (hρ.trans hrD)).value =
      (correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ).value := by
    funext ell q j
    change cuspUnit (nativeCuspPeriodData c hc) ell q j =
      Complex.exp (2*Real.pi*Complex.I*(((1:ℝ):ℂ) • nativeToricCorrection c q).mulVec (fun i => (ell i:ℂ)) j)
    rw [cuspUnit,nativeToricCorrection,Complex.ofReal_one,one_smul,Matrix.neg_mulVec]
    congr 1
    change _ = 2*Real.pi*Complex.I*-((nativeCuspPeriodData c hc).correction q).mulVec _ j
    ring
  cases h1 : nativeRestrictedUnits c hc ρ (hρ.trans hrD)
  cases h2 : correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
  rw [h1,h2] at hv
  simp only at hv
  subst hv
  rfl

private theorem action_eq (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
    (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ) (hρ : ρ ≤ r)
    (h : ρ ≤ (nativeCuspPeriodData c hc).radius) :
    nativeFilledToricAction c hc ρ h =
      correctedAction nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ := by
  apply MulAction.ext
  funext g p
  change correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
    ρ (nativeRestrictedUnits c hc ρ (hρ.trans hrD)) g.toAdd p =
    correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
    ρ (correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ) g.toAdd p
  rw [units_eq]




/-- Every point of a filled quotient has a holomorphic chart in which the height is the product
of all coordinates. -/
private theorem filled_height_charts {g : ℕ} {ι : Type*} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (x : Filled P (scaledCorrection C a) ρ hρ) :
    ∃ φ : OpenPartialHomeomorph (Filled P (scaledCorrection C a) ρ hρ) (Fin (g+1) → ℂ),
      x ∈ φ.source ∧
      HolOn (A.atlas a ha).charts (inferInstance : ChartedSpace (Fin (g+1) → ℂ) (Fin (g+1) → ℂ)) φ φ.source ∧
      HolOn (inferInstance : ChartedSpace (Fin (g+1) → ℂ) (Fin (g+1) → ℂ)) (A.atlas a ha).charts φ.symm φ.target ∧
      ∀ y ∈ φ.source, (filledHeight P (scaledCorrection C a) ρ hρ y).val = ∏ i, φ y i := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ := (A.atlas a ha).charts
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  obtain ⟨y₀, rfl⟩ : ∃ y₀, filledMk P (scaledCorrection C a) ρ hρ y₀ = x :=
    Quotient.exists_rep x
  obtain ⟨Φ, hΦs, hΦe⟩ := A.quotient_local a ha y₀
  obtain ⟨i, hi, z₀, hz₀⟩ := exists_maximalChartPoint P y₀.val
  obtain ⟨hθs, -, hθv, -, -⟩ := toricChartPartialHomeomorph_spec P.fan i
  set θ := toricChartPartialHomeomorph P.fan i
  have hU : Nonempty (toricTubeOpen P.fan P.heightOne ρ) := ⟨y₀⟩
  set θT := tubeChart P ρ i hU
  have hθTs : θT.source = Subtype.val ⁻¹' θ.source := tubeChart_source P ρ i hU
  obtain ⟨hθTh, hθTh'⟩ := tubeChart_holomorphic P ρ i hU
  have hx : filledMk P (scaledCorrection C a) ρ hρ y₀ = Φ y₀ := hΦe hΦs
  have hinv : ∀ y ∈ Φ.target, filledMk P (scaledCorrection C a) ρ hρ (Φ.symm y) = y := by
    intro y hy
    have h1 := hΦe (Φ.map_target hy)
    exact h1.trans (Φ.right_inv hy)
  refine ⟨Φ.symm.toOpenPartialHomeomorph.trans θT, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change filledMk P (scaledCorrection C a) ρ hρ y₀ ∈ Φ.target
      rw [hx]; exact Φ.map_source hΦs
    · have e1 : Φ.symm.toOpenPartialHomeomorph (filledMk P (scaledCorrection C a) ρ hρ y₀) = y₀ := by
        change Φ.toPartialEquiv.symm _ = _
        rw [hx]; exact Φ.left_inv hΦs
      change Φ.symm.toOpenPartialHomeomorph (filledMk P (scaledCorrection C a) ρ hρ y₀) ∈ θT.source
      rw [e1, hθTs]
      change y₀.val ∈ θ.source
      rw [hθs, ← hz₀]; exact Set.mem_range_self _
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 := (Φ.symm.contMDiffOn_toFun).contMDiffAt (Φ.symm.open_source.mem_nhds hy1)
    have h2 := hθTh.contMDiffAt (θT.open_source.mem_nhds hy2)
    exact (h2.comp y h1).contMDiffWithinAt
  · intro w hw
    simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] at hw
    obtain ⟨hwθ, hwΦ⟩ := hw
    have h2 := hθTh'.contMDiffAt (θT.open_target.mem_nhds hwθ)
    have h1 := (Φ.symm.contMDiffOn_invFun).contMDiffAt (Φ.symm.open_target.mem_nhds hwΦ)
    exact (h1.comp w h2).contMDiffWithinAt
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hmem : (Φ.symm y).val ∈ θ.source := by rw [hθTs] at hy2; exact hy2
    rw [hθs] at hmem
    obtain ⟨p, hp⟩ := hmem
    have hh : (filledHeight P (scaledCorrection C a) ρ hρ y).val =
        toricHeight P.fan P.heightOne (Φ.symm y).val := by
      conv_lhs => rw [← hinv y hy1]
      rfl
    have hθT : θT (Φ.symm y) = ((P.fan.cone i).coordinateHomeomorph p).val := by
      change θ (Φ.symm y).val = _
      rw [← hp, hθv]
    change _ = ∏ k, θT (Φ.symm y) k
    rw [hh, ← hp, ← maximalChartPoint_coordinates P hi p, toricHeight_maximalChartPoint, hθT]

/-- Each corrected action of a filling family is properly discontinuous. -/
private theorem filling_slice_proper {g : ℕ} {ι : Type*} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) ρ hρ
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  let _ := jointAction P C ρ hρ ε
  have hJ := A.proper_action
  let e : ToricTube P.fan P.heightOne ρ → ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) :=
    fun x => (x, ⟨a, ha⟩)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hsmul : ∀ (γ : Multiplicative (Fin g → ℤ)) x, γ • e x = e (γ • x) := fun _ _ => rfl
  refine ⟨fun {K L} hK hL => ?_⟩
  refine (hJ.finite_disjoint_inter_image (hK.image he) (hL.image he)).subset ?_
  intro γ hγ
  have hγ' : ((fun x => γ • x) '' K ∩ L).Nonempty := hγ
  obtain ⟨y, ⟨k, hk, hky⟩, hy⟩ := hγ'
  have hne : ((fun x => γ • x) '' (e '' K) ∩ e '' L).Nonempty :=
    ⟨e (γ • k), ⟨e k, ⟨k, hk, rfl⟩, hsmul γ k⟩, ⟨y, hy, by rw [← hky]⟩⟩
  exact hne

/-- Equal actions give homeomorphic orbit spaces, by the identity on representatives. -/
private def actionCongrHomeomorph {G X : Type*} [Group G] [TopologicalSpace X] {i j : MulAction G X}
    (h : i = j) :
    (letI := i; MulAction.orbitRel.Quotient G X) ≃ₜ (letI := j; MulAction.orbitRel.Quotient G X) where
  toFun := @Quotient.map' _ _ (@MulAction.orbitRel G X _ i) (@MulAction.orbitRel G X _ j) id
    (fun a b hab => by subst h; exact hab)
  invFun := @Quotient.map' _ _ (@MulAction.orbitRel G X _ j) (@MulAction.orbitRel G X _ i) id
    (fun a b hab => by subst h; exact hab)
  left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
  right_inv := fun x => Quotient.inductionOn' x fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

private theorem actionCongrHomeomorph_mk {G X : Type*} [Group G] [TopologicalSpace X] {i j : MulAction G X}
    (h : i = j) (p : X) :
    actionCongrHomeomorph h (@Quotient.mk _ (@MulAction.orbitRel G X _ i) p) =
      @Quotient.mk _ (@MulAction.orbitRel G X _ j) p := rfl

private theorem isCancelSMul_of_eq {G X : Type*} [Group G] {i j : MulAction G X} (h : i = j)
    (hj : @IsCancelSMul G X j.toSMul) : @IsCancelSMul G X i.toSMul := by
  subst h; exact hj

private theorem properlyDiscontinuous_of_eq {G X : Type*} [Group G] [TopologicalSpace X]
    {i j : MulAction G X} (h : i = j)
    (hj : @ProperlyDiscontinuousSMul G X _ j.toSMul) : @ProperlyDiscontinuousSMul G X _ i.toSMul := by
  subst h; exact hj

/-- Composition of biholomorphisms. -/
private theorem bihol_trans {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) (cZ : ChartedSpace E₃ Z)
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z} (hf : Bihol cX cY f) (hg : Bihol cY cZ g) :
    Bihol cX cZ (f.trans g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  unfold Hol at *
  exact ⟨hg1.comp hf1, hf2.comp hg2⟩

/-- The inverse of a biholomorphism. -/
private theorem bihol_symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) {f : X ≃ₜ Y} (hf : Bihol cX cY f) :
    Bihol cY cX f.symm :=
  ⟨hf.2, by simpa only [Homeomorph.symm_symm] using hf.1⟩

section Filling
variable (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
  (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ)
  (hρ : ρ ≤ (nativeCorrection c hc r hr hrD).radius) (hρ0 : 0 < ρ) (ε : ℝ)
  (A : FillingData nativePeriodicFan (nativeCorrection c hc r hr hrD) ρ hρ ε)
  (ha : (1:ℝ) ∈ Set.Icc (-ε) (1+ε))

/-- The punctured filled quotient is the part `‖q‖ < ρ` of the corrected cusp quotient. -/
private theorem filling_punctured_exists :
    ∃ e : {x : Filled nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ //
        (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ x).val ≠ 0} ≃ₜ
      {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < ρ},
      (∀ x, correctedCuspHeight hc (e x).val =
        (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ x.val).val) ∧
      Bihol (E := Fin 3 → ℂ) (F := (Fin 2 → ℂ) × ℂ)
        (by
          letI := (A.atlas 1 ha).charts
          exact inferInstanceAs (ChartedSpace (Fin 3 → ℂ)
            (⟨{x | (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ x).val ≠ 0},
              by exact isOpen_ne.preimage (A.height_holomorphic 1 ha).continuous⟩ :
              TopologicalSpace.Opens (Filled nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ))))
        (by
          letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
          exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
            (⟨{q | ‖correctedCuspHeight hc q‖ < ρ},by
              have hh : Continuous (correctedCuspHeight hc) :=
                (continuous_snd.comp continuous_subtype_val).quotient_lift _
              exact isOpen_lt hh.norm continuous_const⟩ :
              TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) e ∧
      ∀ (t : ToricOpen 2 ρ) (ht : (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
          (filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
            (denseTorusPoint nativePeriodicFan ρ t))).val ≠ 0),
        (e ⟨_, ht⟩).val = cuspToricMk (nativeCuspPeriodData c hc)
          ⟨t.val, ⟨t.property.1, t.property.2.1, t.property.2.2.trans_le (hρ.trans hrD)⟩⟩ := by
  let P := nativePeriodicFan
  let C := nativeCorrection c hc r hr hrD
  let D' := restrictedPeriods P C ρ hρ ε A 1 ha
  obtain ⟨E, hE, hEf⟩ := punctured_uniformization P C ρ hρ ε A 1 ha
  obtain ⟨K, hK, hKf⟩ := cuspToric_restriction c hc D' (hρ.trans hrD) rfl (by
    intro q
    change ((1:ℝ):ℂ) • nativeToricCorrection c q = _
    rw [Complex.ofReal_one, one_smul]; rfl)
  refine ⟨(E.symm.trans (cuspExponentiation D')).trans K, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨w, rfl⟩ := E.surjective x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep w
    have h1 := (hEf p).2
    change correctedCuspHeight hc (K (cuspExponentiation D' (E.symm (E (cuspLogMk D' p))))).val = _
    rw [E.symm_apply_apply, cuspExponentiation_mk, hKf, correctedCuspHeight_mk]
    exact h1.symm
  · let _ := (A.atlas 1 ha).charts
    exact bihol_trans _ _ _ (bihol_trans _ _ _ (bihol_symm _ _ hE) (cuspExponentiation_biholomorphic D')) hK
  · intro t ht
    obtain ⟨p, rfl⟩ := cuspExpPoint_surjective D' t
    have hx : (⟨_, ht⟩ : puncturedOpen P (scaledCorrection C 1) ρ hρ) = E (cuspLogMk D' p) :=
      Subtype.ext (hEf p).1.symm
    refine (congrArg (fun y => (((E.symm.trans (cuspExponentiation D')).trans K) y).val) hx).trans ?_
    change (K (cuspExponentiation D' (E.symm (E (cuspLogMk D' p))))).val = _
    rw [E.symm_apply_apply, cuspExponentiation_mk, hKf]

end Filling

section FillingDef
variable (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
  (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ)
  (hρ : ρ ≤ (nativeCorrection c hc r hr hrD).radius) (hρ0 : 0 < ρ) (hρr : ρ < r) (ε : ℝ)
  (A : FillingData nativePeriodicFan (nativeCorrection c hc r hr hrD) ρ hρ ε)
  (ha : (1:ℝ) ∈ Set.Icc (-ε) (1+ε))

private theorem nativeFilling_quotient_mk (h : ρ ≤ (nativeCuspPeriodData c hc).radius)
    (p : ToricTube nativeSmoothFan nativeFanHeightOne ρ) :
    actionCongrHomeomorph (action_eq c hc r hr hrD ρ hρ h)
        (@Quotient.mk _ (@MulAction.orbitRel _ _ _ (nativeFilledToricAction c hc ρ h)) p) =
      filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ p :=
  actionCongrHomeomorph_mk _ p

private theorem nativeFilling_holomorphic (h : ρ ≤ (nativeCuspPeriodData c hc).radius) :
    letI := nativeFilledToricAction c hc ρ h
    Hol (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts (A.atlas 1 ha).charts
      (fun p => actionCongrHomeomorph (action_eq c hc r hr hrD ρ hρ h) (Quotient.mk _ p)) := by
  have he := funext (nativeFilling_quotient_mk c hc r hr hrD ρ hρ h)
  exact he ▸ A.quotient_holomorphic 1 ha

private theorem nativeFilling_height (h : ρ ≤ (nativeCuspPeriodData c hc).radius) :
    letI := nativeFilledToricAction c hc ρ h
    ∀ p, (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
      (actionCongrHomeomorph (action_eq c hc r hr hrD ρ hρ h) (Quotient.mk _ p))).val =
        toricHeight nativeSmoothFan nativeFanHeightOne p.val := by
  intro p
  rw [nativeFilling_quotient_mk c hc r hr hrD ρ hρ]
  rfl

/-- The corrected filling given by the correction `1·C` of a filling family. -/
def nativeFilling : C5CorrectedFilling c hc where
  radius := ρ
  positive := hρ0
  smaller := hρr.trans_le hrD
  free := isCancelSMul_of_eq (action_eq c hc r hr hrD ρ hρ _) (A.free 1 ha)
  proper_action := properlyDiscontinuous_of_eq (action_eq c hc r hr hrD ρ hρ _)
    (filling_slice_proper nativePeriodicFan _ ρ hρ ε A 1 ha)
  Space := Filled nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
  topology := inferInstance
  hausdorff := A.hausdorff 1 ha
  secondCountable := A.countable 1 ha
  quotient := actionCongrHomeomorph (action_eq c hc r hr hrD ρ hρ _)
  atlas := A.atlas 1 ha
  quotient_holomorphic := nativeFilling_holomorphic c hc r hr hrD ρ hρ ε A ha _
  height := filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
  height_formula := nativeFilling_height c hc r hr hrD ρ hρ _
  proper_height := A.proper_height 1 ha
  holomorphic_height := A.height_holomorphic 1 ha
  height_charts := filled_height_charts nativePeriodicFan _ ρ hρ ε A 1 ha
  punctured := Classical.choose (filling_punctured_exists c hc r hr hrD ρ hρ ε A ha)
  punctured_over_disc := (Classical.choose_spec (filling_punctured_exists c hc r hr hrD ρ hρ ε A ha)).1
  punctured_biholomorphic := (Classical.choose_spec (filling_punctured_exists c hc r hr hrD ρ hρ ε A ha)).2.1

/-- On the dense torus the punctured identification of the filling is the identity of
dense-torus coordinates. -/
theorem nativeFilling_punctured (t : ToricOpen 2 ρ)
    (ht : (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
      (filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
        (denseTorusPoint nativePeriodicFan ρ t))).val ≠ 0) :
    ((nativeFilling c hc r hr hrD ρ hρ hρ0 hρr ε A ha).punctured ⟨_, ht⟩).val =
      cuspToricMk (nativeCuspPeriodData c hc)
        ⟨t.val, ⟨t.property.1, t.property.2.1, t.property.2.2.trans_le (hρ.trans hrD)⟩⟩ :=
  (Classical.choose_spec (filling_punctured_exists c hc r hr hrD ρ hρ ε A ha)).2.2 t ht

end FillingDef

end Center.Native.Complex.CuspFilling
end
end

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry ComplexGeometry.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
/-- A native corrected analytic attachment: a corrected filling of height radius
`exp (-2π/radius)` with nonempty central divisor, a biholomorphism of the native end of collar
radius `radius` onto its nonzero-height part given by the exponential formula on horoball
representatives, and a holomorphic projection to the compact base sending the divisor to the cusp
and agreeing with the base projection on the end. -/
structure NativeAttachment (c : ℂ) (hc : AdmissibleConstant c) where
  filling : C5CorrectedFilling c hc
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  common_radius : filling.radius=Real.exp (-2*Real.pi/radius)
  nonempty_divisor : ∃ x : filling.Space, (filling.height x).val=0
  map : nativeEndOpen radius ≃ₜ {x : filling.Space // (filling.height x).val ≠ 0}
  holomorphic : Bihol (E := EuclideanSpace ℂ (Fin 3)) (F := Fin 3 → ℂ)
    (by letI := (constructedOpenAtlas c hc).charts
        exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3)) (nativeEndOpen radius)))
    (by letI := filling.atlas.charts
        exact inferInstanceAs (ChartedSpace (Fin 3 → ℂ)
          (⟨{x | (filling.height x).val ≠ 0},by
            exact isOpen_ne.preimage filling.holomorphic_height.continuous⟩ : TopologicalSpace.Opens filling.Space))) map
  projection : filling.Space → Center.Native.CompactBase
  projection_holomorphic : Hol filling.atlas.charts compactBaseAtlas.charts projection
  projection_zero : ∀ x, (filling.height x).val=0 → projection x=Center.Native.cuspPoint
  over_base : ∀ x : nativeEndOpen radius,
    (Center.Native.baseProjection x.val : Center.Native.CompactBase)=projection (map x).val
  exponential : ∀ (z : UpperHalfPlane) (x : Center.Native.E 4)
    (hz : 1 / radius < (cuspParameter z).im),
    (filling.punctured (map ⟨Center.Native.openCenterMk (z,x),
      nativeEndOpen_mk_mem radius positive less_one z x hz⟩)).val =
      cuspToricMk (nativeCuspPeriodData c hc)
        ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
          (nativeLogPeriodMap c (cuspParameter z)
            (realForm.embed x-nativeCuspPolynomial (cuspParameter z))) j)),cuspExponential z),by
          refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
          exact (cuspExponential_norm_lt radius z hz).trans
            (common_radius ▸ filling.smaller)⟩
/-- The completion: the open center glued to the filling along the native end. -/
def NativeCompletion {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc) :=
  Glue (Subtype.val : nativeEndOpen A.radius → Center.Native.OpenCenter)
    (fun x : nativeEndOpen A.radius => (A.map x).val)
/-- The topology of the completion. -/
instance nativeCompletionTopology {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc) :
    TopologicalSpace (NativeCompletion A) := by unfold NativeCompletion; infer_instance
/-- The projection of the completion to the compact base. -/
def completionProjection {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc) :
    NativeCompletion A → Center.Native.CompactBase :=
  Glue.lift (fun x => (Center.Native.baseProjection x : Center.Native.CompactBase)) A.projection A.over_base

/-- The native end identification for a radius `ρ = exp (-2π/δ)` given as a variable. -/
private theorem nativeEnd_identification_at (c : ℂ) (hc : AdmissibleConstant c) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (ρ : ℝ) (hρδ : Real.exp (-2*Real.pi/δ) = ρ)
    (hρ : ρ < (nativeCuspPeriodData c hc).radius) :
    ∃ G : nativeEndOpen δ ≃ₜ {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < ρ},
      Bihol (E := EuclideanSpace ℂ (Fin 3)) (F := (Fin 2 → ℂ) × ℂ)
        (by letI := (constructedOpenAtlas c hc).charts
            exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3)) (nativeEndOpen δ)))
        (by letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
            exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
              (⟨{q | ‖correctedCuspHeight hc q‖ < ρ},by
                have hh : Continuous (correctedCuspHeight hc) :=
                  (continuous_snd.comp continuous_subtype_val).quotient_lift _
                exact isOpen_lt hh.norm continuous_const⟩ :
                TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) G ∧
      ∀ (z : UpperHalfPlane) (x : Center.Native.E 4) (hz : 1 / δ < (cuspParameter z).im),
        (G ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem δ hδ hδ1 z x hz⟩).val =
          cuspToricMk (nativeCuspPeriodData c hc)
            ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
              (nativeLogPeriodMap c (cuspParameter z)
                (realForm.embed x-nativeCuspPolynomial (cuspParameter z))) j)),cuspExponential z),by
              refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
              exact ((cuspExponential_norm_lt δ z hz).trans_eq hρδ).trans hρ⟩ := by
  subst hρδ
  exact nativeEnd_identification c hc δ hδ hδ1 hρ

/-- Every upper half-plane point is a cusp parameter. -/
private theorem cuspParameter_surjective (s : ℂ) (hs : 0 < s.im) :
    ∃ z : UpperHalfPlane, cuspParameter z = s := by
  refine ⟨nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s), ?_⟩
  change (nativeCuspHomeomorph (nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s)) : ℂ) = s
  rw [nativeCuspHomeomorph.apply_symm_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hs]

/-- Every `w` with `0 < ‖w‖ < exp (-2πT)`, `T ≥ 0`, is the cusp exponential of a point with
`Im ζ > T`. -/
private theorem cuspExponential_surjective (T : ℝ) (hT0 : 0 ≤ T) (w : ℂ) (hw : w ≠ 0)
    (hwT : ‖w‖ < Real.exp (-2*Real.pi*T)) :
    ∃ z : UpperHalfPlane, T < (cuspParameter z).im ∧ cuspExponential z = w := by
  let t : ℝ := -Real.log ‖w‖/(2*Real.pi)
  let s : ℂ := ((Complex.arg w/(2*Real.pi) : ℝ) : ℂ) + (t : ℂ)*Complex.I
  have hsim : s.im = t := by
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hlog : Real.log ‖w‖ < -2*Real.pi*T :=
    (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw)).mpr hwT
  have hT : T < s.im := by
    rw [hsim, lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨z, hz⟩ := cuspParameter_surjective s (hT0.trans_lt hT)
  refine ⟨z, hz ▸ hT, ?_⟩
  rw [cuspExponential, hz]
  have hs : 2*Real.pi*Complex.I*s = Complex.log w := by
    apply Complex.ext
    · simp only [s, t, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_re,
        Complex.re_ofNat, Complex.im_ofNat]
      field_simp
      ring
    · simp only [s, t, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_im,
        Complex.re_ofNat, Complex.im_ofNat]
      field_simp
      ring
  rw [hs, Complex.exp_log hw]


section Construction
variable (c : ℂ) (hc : AdmissibleConstant c)

/-- The holomorphic cusp chart of the compact base. -/
def cuspChart : OpenPartialHomeomorph Center.Native.CompactBase ℂ :=
  Classical.choose compactBase_compatibility.2.2

/-- The cusp chart is holomorphic with holomorphic inverse, sends the cusp to `0`, and is the
cusp exponential on high orbits. -/
theorem cuspChart_spec :
    Center.Native.cuspPoint ∈ cuspChart.source ∧ cuspChart Center.Native.cuspPoint=0 ∧
      HolOn compactBaseAtlas.charts complexCharts cuspChart cuspChart.source ∧
      HolOn complexCharts compactBaseAtlas.charts cuspChart.symm cuspChart.target ∧
      ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (cuspParameter z).im →
        (Center.Native.baseMk z : Center.Native.CompactBase) ∈ cuspChart.source ∧
        cuspChart (Center.Native.baseMk z)=cuspExponential z :=
  Classical.choose_spec compactBase_compatibility.2.2

/-- A height above which the cusp chart is the cusp exponential, at least one. -/
def cuspChartHeight : ℝ := max (Classical.choose cuspChart_spec.2.2.2.2) 1

/-- Above the chart height the cusp chart is the cusp exponential. -/
theorem cuspChartHeight_spec (z : UpperHalfPlane) (hz : cuspChartHeight < (cuspParameter z).im) :
    (Center.Native.baseMk z : Center.Native.CompactBase) ∈ cuspChart.source ∧
      cuspChart (Center.Native.baseMk z)=cuspExponential z :=
  Classical.choose_spec cuspChart_spec.2.2.2.2 z ((le_max_left _ _).trans_lt hz)

/-- The chart height is at least one. -/
theorem one_le_cuspChartHeight : 1 ≤ cuspChartHeight := le_max_right _ _

/-- The cusp chart maps a punctured neighbourhood of the cusp onto the disc of radius
`exp (-2π T)` for `T ≥` its height. -/
private theorem ball_subset_cuspChart_target (ρ : ℝ) (hρ : ρ ≤ Real.exp (-2*Real.pi*cuspChartHeight)) :
    Metric.ball (0:ℂ) ρ ⊆ cuspChart.target := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  by_cases hw0 : w = 0
  · rw [hw0, ← cuspChart_spec.2.1]
    exact cuspChart.map_source cuspChart_spec.1
  · obtain ⟨z, hz, hzw⟩ := cuspExponential_surjective cuspChartHeight
      (zero_le_one.trans one_le_cuspChartHeight) w hw0 (hw.trans_le hρ)
    obtain ⟨hs, hv⟩ := cuspChartHeight_spec z hz
    rw [← hzw, ← hv]
    exact cuspChart.map_source hs

private theorem one_mem_Icc_one : (1:ℝ) ∈ Set.Icc (-1) (1+1) := by norm_num

private theorem attachment_radius_lt {ρ : ℝ} (hρY : ρ < Real.exp (-2*Real.pi*cuspChartHeight)) :
    ρ < Real.exp (-2*Real.pi) := by
  refine hρY.trans_le (Real.exp_le_exp.mpr ?_)
  nlinarith [one_le_cuspChartHeight, Real.pi_pos]

/-- The collar radius `δ = -2π / log ρ` of the attachment, with `ρ = exp (-2π/δ)`. -/
def attachmentRadius (ρ : ℝ) : ℝ := -2*Real.pi/Real.log ρ

/-- The collar radius `δ = -2π / log ρ` lies in `(0, 1)` and `ρ = exp (-2π/δ)`. -/
theorem attachmentRadius_spec {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρY : ρ < Real.exp (-2*Real.pi*cuspChartHeight)) :
    0 < attachmentRadius ρ ∧ attachmentRadius ρ < 1 ∧
      Real.exp (-2*Real.pi/attachmentRadius ρ) = ρ := by
  have hρ1 : ρ < 1 := (attachment_radius_lt hρY).trans (Real.exp_lt_one_iff.mpr (by
    nlinarith [Real.pi_pos]))
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlog2 : Real.log ρ < -2*Real.pi :=
    (Real.log_lt_iff_lt_exp hρ0).mpr (attachment_radius_lt hρY)
  have hpi := Real.pi_pos
  refine ⟨div_pos_of_neg_of_neg (by linarith) hlog, (div_lt_one_of_neg hlog).mpr hlog2, ?_⟩
  have he : -2*Real.pi/attachmentRadius ρ = Real.log ρ := by
    rw [attachmentRadius]; field_simp
  rw [he, Real.exp_log hρ0]

private theorem attachmentRadius_height {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρY : ρ < Real.exp (-2*Real.pi*cuspChartHeight)) (z : UpperHalfPlane)
    (hz : 1 / attachmentRadius ρ < (cuspParameter z).im) :
    cuspChartHeight < (cuspParameter z).im := by
  refine lt_of_le_of_lt ?_ hz
  have hlog2 : Real.log ρ ≤ -2*Real.pi*cuspChartHeight :=
    (Real.log_le_iff_le_exp hρ0).mpr hρY.le
  rw [attachmentRadius, one_div_div, le_div_iff_of_neg (by nlinarith [Real.pi_pos])]
  nlinarith [Real.pi_pos]

end Construction


/-- A filled quotient has points of height zero. -/
private theorem filled_divisor_nonempty {g : ℕ} {ι : Type*} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (hρ0 : 0 < ρ) (i₀ : ι) :
    ∃ x : Filled P C ρ hρ, (filledHeight P C ρ hρ x).val = 0 := by
  obtain ⟨j, hj, -, -⟩ := exists_maximalChartPoint P (toricChartMap P.fan i₀ 1)
  have hp : toricHeight P.fan P.heightOne (toricChartMap P.fan j (maximalChartPoint P hj 0)) = 0 := by
    rw [toricHeight_maximalChartPoint]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) rfl
  refine ⟨filledMk P C ρ hρ ⟨toricChartMap P.fan j (maximalChartPoint P hj 0), by
    rw [hp, norm_zero]; exact hρ0⟩, ?_⟩
  exact hp

section Attach
variable (c : ℂ) (hc : AdmissibleConstant c) {r₀ : ℝ} (hr₀ : 0 < r₀)
  (hr₀D : r₀ ≤ (nativeCuspPeriodData c hc).radius) {ρ : ℝ}
  (hρ : ρ ≤ (nativeCorrection c hc r₀ hr₀ hr₀D).radius) (hρ0 : 0 < ρ) (hρr : ρ < r₀)
  (hρY : ρ < Real.exp (-2*Real.pi*cuspChartHeight))
  (A : FillingData nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1)

/-- The corrected filling of the attachment, at parameter one of the filling family. -/
def attachmentFilling : C5CorrectedFilling c hc :=
  nativeFilling c hc r₀ hr₀ hr₀D ρ hρ hρ0 hρr 1 A one_mem_Icc_one

include hρY in
private theorem attachment_end_exists :
    ∃ G : nativeEndOpen (attachmentRadius ρ) ≃ₜ {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < ρ},
      Bihol (E := EuclideanSpace ℂ (Fin 3)) (F := (Fin 2 → ℂ) × ℂ)
        (by letI := (constructedOpenAtlas c hc).charts
            exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3)) (nativeEndOpen (attachmentRadius ρ))))
        (by letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
            exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
              (⟨{q | ‖correctedCuspHeight hc q‖ < ρ},by
                have hh : Continuous (correctedCuspHeight hc) :=
                  (continuous_snd.comp continuous_subtype_val).quotient_lift _
                exact isOpen_lt hh.norm continuous_const⟩ :
                TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) G ∧
      ∀ (z : UpperHalfPlane) (x : Center.Native.E 4) (hz : 1 / attachmentRadius ρ < (cuspParameter z).im),
        (G ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem (attachmentRadius ρ)
            (attachmentRadius_spec hρ0 hρY).1 (attachmentRadius_spec hρ0 hρY).2.1 z x hz⟩).val =
          cuspToricMk (nativeCuspPeriodData c hc)
            ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
              (nativeLogPeriodMap c (cuspParameter z)
                (realForm.embed x-nativeCuspPolynomial (cuspParameter z))) j)),cuspExponential z),by
              refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
              exact ((cuspExponential_norm_lt _ z hz).trans_eq (attachmentRadius_spec hρ0 hρY).2.2).trans
                (hρr.trans_le hr₀D)⟩ :=
  nativeEnd_identification_at c hc (attachmentRadius ρ) (attachmentRadius_spec hρ0 hρY).1
    (attachmentRadius_spec hρ0 hρY).2.1 ρ (attachmentRadius_spec hρ0 hρY).2.2 (hρr.trans_le hr₀D)

/-- The identification of the native end with the punctured attached filling. -/
private def attachmentMap : nativeEndOpen (attachmentRadius ρ) ≃ₜ
    {x : (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).Space //
      ((attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).height x).val ≠ 0} :=
  (Classical.choose (attachment_end_exists c hc hr₀D hρ0 hρr hρY)).trans
    (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).punctured.symm

private theorem attachmentMap_punctured (y : nativeEndOpen (attachmentRadius ρ)) :
    (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).punctured (attachmentMap c hc hr₀ hr₀D hρ hρ0 hρr hρY A y) =
      Classical.choose (attachment_end_exists c hc hr₀D hρ0 hρr hρY) y :=
  Homeomorph.apply_symm_apply _ _

/-- The projection of the attached filling to the compact base, through the cusp chart. -/
private def attachmentProjection (x : (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).Space) :
    Center.Native.CompactBase :=
  cuspChart.symm ((attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).height x).val

/-- The native attachment built from a filling family of radius `ρ < exp (-2π T)`. -/
def nativeAttachmentOf : NativeAttachment c hc where
  filling := attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A
  radius := attachmentRadius ρ
  positive := (attachmentRadius_spec hρ0 hρY).1
  less_one := (attachmentRadius_spec hρ0 hρY).2.1
  common_radius := (attachmentRadius_spec hρ0 hρY).2.2.symm
  nonempty_divisor := filled_divisor_nonempty nativePeriodicFan
    (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ hρ0
    ⟨nativeFaceCone 0 0 false Finset.univ, ⟨0, 0, false, Finset.univ, rfl⟩⟩
  map := attachmentMap c hc hr₀ hr₀D hρ hρ0 hρr hρY A
  holomorphic := bihol_trans _ _ _ (Classical.choose_spec (attachment_end_exists c hc hr₀D hρ0 hρr hρY)).1
    (bihol_symm _ _ (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).punctured_biholomorphic)
  projection := attachmentProjection c hc hr₀ hr₀D hρ hρ0 hρr A
  projection_holomorphic := by
    have h1 : HolOn complexCharts compactBaseAtlas.charts cuspChart.symm cuspChart.target :=
      cuspChart_spec.2.2.2.1
    have h2 := (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).holomorphic_height
    unfold Hol HolOn at *
    let _ := (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).atlas.charts
    let _ := compactBaseAtlas.charts
    exact h1.comp_contMDiff h2 (fun x =>
      ball_subset_cuspChart_target ρ hρY.le ((attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).height x).property)
  projection_zero := by
    intro x hx
    change cuspChart.symm _ = _
    rw [hx, ← cuspChart_spec.2.1, cuspChart.left_inv cuspChart_spec.1]
  over_base := by
    intro y
    obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ (attachmentRadius_spec hρ0 hρY).1 y
    have hy : y = ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem (attachmentRadius ρ)
        (attachmentRadius_spec hρ0 hρY).1 (attachmentRadius_spec hρ0 hρY).2.1 z x hz⟩ :=
      Subtype.ext hzx.symm
    subst hy
    have hh : ((attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).height
        (attachmentMap c hc hr₀ hr₀D hρ hρ0 hρr hρY A ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem (attachmentRadius ρ)
        (attachmentRadius_spec hρ0 hρY).1 (attachmentRadius_spec hρ0 hρY).2.1 z x hz⟩).val).val = cuspExponential z := by
      rw [← (attachmentFilling c hc hr₀ hr₀D hρ hρ0 hρr A).punctured_over_disc, attachmentMap_punctured,
        (Classical.choose_spec (attachment_end_exists c hc hr₀D hρ0 hρr hρY)).2 z x hz]
      rfl
    change _ = cuspChart.symm _
    rw [hh]
    obtain ⟨hs, hv⟩ := cuspChartHeight_spec z (attachmentRadius_height hρ0 hρY z hz)
    rw [← hv, cuspChart.left_inv hs]
    rfl
  exponential := by
    intro z x hz
    rw [attachmentMap_punctured]
    exact (Classical.choose_spec (attachment_end_exists c hc hr₀D hρ0 hρr hρY)).2 z x hz

end Attach


/-- A native attachment exists. -/
theorem native_attachment_exists (c : ℂ) (hc : AdmissibleConstant c) :
    Nonempty (NativeAttachment c hc) := by
  let r₀ := min (nativeCuspPeriodData c hc).radius (Real.exp (-2*Real.pi*cuspChartHeight)/2)
  have hr₀ : 0 < r₀ := lt_min (nativeCuspPeriodData c hc).positive (by positivity)
  have hr₀D : r₀ ≤ (nativeCuspPeriodData c hc).radius := min_le_left _ _
  obtain ⟨ρ, hρ, hρ0, hρlt, ⟨A⟩⟩ :=
    filling_exists nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) 1 one_pos
  have hρY : ρ < Real.exp (-2*Real.pi*cuspChartHeight) :=
    (hρlt.trans_le (min_le_right _ _)).trans (half_lt_self (Real.exp_pos _))
  exact ⟨nativeAttachmentOf c hc hr₀ hr₀D hρ hρ0 hρlt hρY A⟩

section Completion
attribute [local instance] C5CorrectedFilling.topology
variable {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc)

/-- The model change `ℂ³ ≅ ℓ²(3)`. -/
private def fillingModel : (Fin 3 → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℂ).symm

/-- The complex structure of the filling in the model of the open center. -/
private def attachmentFillingAtlas : Atlas (EuclideanSpace ℂ (Fin 3)) A.filling.Space :=
  changeModelAtlas fillingModel A.filling.atlas

/-- The nonzero-height part of the filling. -/
private def attachmentPuncture : TopologicalSpace.Opens A.filling.Space :=
  ⟨{x | (A.filling.height x).val ≠ 0}, by
    let _ := A.filling.atlas.charts
    exact isOpen_ne.preimage A.filling.holomorphic_height.continuous⟩

private theorem attachment_inl : IsOpenEmbedding (Subtype.val : nativeEndOpen A.radius → Center.Native.OpenCenter) :=
  (nativeEndOpen A.radius).isOpen.isOpenEmbedding_subtypeVal

private theorem attachment_inr : IsOpenEmbedding (fun x : nativeEndOpen A.radius => (A.map x).val) :=
  (attachmentPuncture A).isOpen.isOpenEmbedding_subtypeVal.comp A.map.isOpenEmbedding

private theorem hol_comp' {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) (cZ : ChartedSpace E₃ Z)
    {f : X → Y} {g : Y → Z} (hf : Hol cX cY f) (hg : Hol cY cZ g) : Hol cX cZ (g ∘ f) := by
  unfold Hol at *
  exact hg.comp hf

/-- The identification of the end with the punctured filling is biholomorphic in the model of
the open center. -/
private theorem attachment_overlap :
    letI := (constructedOpenAtlas c hc).charts
    letI := (attachmentFillingAtlas A).charts
    ComplexManifold.overlapHolomorphic (E := EuclideanSpace ℂ (Fin 3))
      (attachment_inl A) (attachment_inr A) := by
  classical
  let _ := (constructedOpenAtlas c hc).charts
  have := (constructedOpenAtlas c hc).manifold
  let _ := (attachmentFillingAtlas A).charts
  have := (attachmentFillingAtlas A).manifold
  let U := nativeEndOpen A.radius
  let V := attachmentPuncture A
  have hid := changeModelAtlas_identity fillingModel A.filling.atlas
  have hG := A.holomorphic
  by_cases hA : Nonempty U
  · have := hA
    have : Nonempty Center.Native.OpenCenter := hA.map Subtype.val
    have : Nonempty A.filling.Space := hA.map (fun x => (A.map x).val)
    rw [ComplexManifold.overlapHolomorphic_iff]
    constructor
    · have hr : range (Subtype.val : U → Center.Native.OpenCenter) = (U : Set Center.Native.OpenCenter) :=
        Subtype.range_coe
      rw [hr, ComplexManifold.holomorphic_on_open_iff]
      have h : (fun x : U => Glue.transitionLR (attachment_inl A) (fun x : U => (A.map x).val) (x : Center.Native.OpenCenter)) =
          fun x => (A.map x).val := by
        funext x
        exact Glue.transitionLR_apply (attachment_inl A) x
      rw [h]
      have h1 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts U)
          A.filling.atlas.charts (fun x => (A.map x).val) := by
        have h2 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts U)
            (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ A.filling.atlas.charts V) A.map := hG.1
        let _ := A.filling.atlas.charts
        have := A.filling.atlas.manifold
        unfold Hol at h2 ⊢
        exact (ComplexManifold.holomorphic_into_open_iff V A.map).1 h2
      exact hol_comp' (f := fun x : U => (A.map x).val) (g := id) _ _ _ h1 hid.1
    · have hr : range (fun x : U => (A.map x).val) = (V : Set A.filling.Space) := by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          exact (A.map a).2
        · intro hy
          exact ⟨A.map.symm ⟨y, hy⟩, by simp⟩
      rw [hr, ComplexManifold.holomorphic_on_open_iff]
      have h : (fun y : V => Glue.transitionRL (attachment_inr A) (Subtype.val : U → Center.Native.OpenCenter) (y : A.filling.Space)) =
          fun y => (A.map.symm y).val := by
        funext y
        have hy : (y : A.filling.Space) = (fun x : U => (A.map x).val) (A.map.symm y) := by
          exact (congrArg Subtype.val (A.map.apply_symm_apply y)).symm
        rw [hy, Glue.transitionRL_apply (attachment_inr A)]
      rw [h]
      -- the identity of `V` from the changed model to the original model is holomorphic
      have hV : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (attachmentFillingAtlas A).charts V)
          (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ A.filling.atlas.charts V) (id : V → V) := by
        let _ := A.filling.atlas.charts
        have := A.filling.atlas.manifold
        have h2 := hid.2
        unfold Hol at h2 ⊢
        rw [ComplexManifold.holomorphic_into_open_iff]
        exact h2.comp contMDiff_subtype_val
      have h3 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ A.filling.atlas.charts V)
          (constructedOpenAtlas c hc).charts (fun y : V => (A.map.symm y).val) := by
        have h2 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ A.filling.atlas.charts V)
            (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts U)
            A.map.symm := hG.2
        let _ := A.filling.atlas.charts
        unfold Hol at h2 ⊢
        exact (ComplexManifold.holomorphic_into_open_iff U (fun y : V => A.map.symm y)).1 h2
      exact hol_comp' (f := (id : V → V)) (g := fun y : V => (A.map.symm y).val) _ _ _ hV h3
  · have : IsEmpty U := not_nonempty_iff.1 hA
    refine ⟨fun x => ?_, fun y => ?_⟩
    · exact absurd x.2 (by rintro ⟨a, -⟩; exact isEmptyElim a)
    · exact absurd y.2 (by rintro ⟨a, -⟩; exact isEmptyElim a)


/-- The complex structure of the completion, glued from the open center and the filling. -/
def completionAtlas {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc) :
    Atlas (EuclideanSpace ℂ (Fin 3)) (NativeCompletion A) := by
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  letI := (attachmentFillingAtlas A).charts
  haveI := (attachmentFillingAtlas A).manifold
  exact ⟨ComplexManifold.glueAtlas (E := EuclideanSpace ℂ (Fin 3)) (attachment_inl A) (attachment_inr A),
    (ComplexManifold.holomorphic_gluing (attachment_inl A) (attachment_inr A) (attachment_overlap A)).1⟩

/-- The completion is Hausdorff and second countable, both inclusions are holomorphic, and so
is the projection to the compact base. -/
theorem completionAtlas_spec {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc) :
    T2Space (NativeCompletion A) ∧ SecondCountableTopology (NativeCompletion A) ∧
    Hol (constructedOpenAtlas c hc).charts (completionAtlas A).charts (Glue.inl _ _) ∧
    Hol A.filling.atlas.charts (completionAtlas A).charts (Glue.inr _ _) ∧
    Hol (completionAtlas A).charts compactBaseAtlas.charts (completionProjection A) := by
  let _ := (constructedOpenAtlas c hc).charts
  have := (constructedOpenAtlas c hc).manifold
  let _ := (attachmentFillingAtlas A).charts
  have := (attachmentFillingAtlas A).manifold
  let _ := compactBaseAtlas.charts
  have := compactBaseAtlas.manifold
  have := A.filling.hausdorff
  have := A.filling.secondCountable
  have : T2Space Center.Native.OpenCenter :=
    (Center.Native.LatticeData.openCenterHypotheses_of_baseDiscreteness Center.Native.paperData
      Center.Native.baseDiscreteness).t2Space
  have he := attachment_inl A
  have hf := attachment_inr A
  have hhol := attachment_overlap A
  obtain ⟨-, hL, hR⟩ := ComplexManifold.holomorphic_gluing he hf hhol
  let _ := ComplexManifold.glueAtlas (E := EuclideanSpace ℂ (Fin 3)) he hf
  have hid := changeModelAtlas_identity fillingModel A.filling.atlas
  -- the two projections
  have hpX : Hol (constructedOpenAtlas c hc).charts compactBaseAtlas.charts
      (fun x => (Center.Native.baseProjection x : Center.Native.CompactBase)) :=
    hol_comp' (f := Center.Native.baseProjection) (g := OnePoint.some) _ _ _
      (constructedOpen_projection c hc).1 compactBase_compatibility.2.1
  have hpN : Hol (attachmentFillingAtlas A).charts compactBaseAtlas.charts A.projection :=
    hol_comp' (f := (id : A.filling.Space → A.filling.Space)) (g := A.projection) _ _ _
      hid.2 A.projection_holomorphic
  -- separation
  have hsep : Glue.Separated (Subtype.val : nativeEndOpen A.radius → Center.Native.OpenCenter)
      (fun x : nativeEndOpen A.radius => (A.map x).val) := by
    intro x _ y hy
    have hyp : A.projection y = Center.Native.cuspPoint := by
      apply A.projection_zero
      by_contra hne
      exact hy ⟨A.map.symm ⟨y, hne⟩, by simp⟩
    have hxp : (Center.Native.baseProjection x : Center.Native.CompactBase) ≠ Center.Native.cuspPoint :=
      OnePoint.coe_ne_infty _
    obtain ⟨W₁, W₂, hW₁, hW₂, hxW, hpW, hW⟩ := t2_separation hxp
    refine ⟨(fun x => (Center.Native.baseProjection x : Center.Native.CompactBase)) ⁻¹' W₁,
      hW₁.preimage hpX.continuous, hxW, A.projection ⁻¹' W₂, hW₂.preimage hpN.continuous,
      by rw [mem_preimage, hyp]; exact hpW, fun q hq hq' => ?_⟩
    have hq'' : (Center.Native.baseProjection q.val : Center.Native.CompactBase) ∈ W₂ := by
      rw [A.over_base q]; exact hq'
    exact Set.disjoint_left.1 hW hq hq''
  refine ⟨Glue.t2Space he hf hsep, Glue.secondCountableTopology he hf, hL.contMDiff,
    hol_comp' (f := (id : A.filling.Space → A.filling.Space)) (g := Glue.inr _ _) _ _ _ hid.1 hR.contMDiff,
    ComplexManifold.holomorphic_glue_lift he hf hhol _ _ A.over_base hpX hpN⟩

end Completion

end Center.Native.Complex.CuspFilling
end
