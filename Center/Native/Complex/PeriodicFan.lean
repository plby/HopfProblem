/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FixedCarrierTopology
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.PeriodicFan

/-!
# The native fan as a periodic fan with block `-B₀`

The native smooth fan is the cone over the triangulation of `ℝ²` by the unit squares cut along
their antidiagonals: its cones are spanned by the faces of the up triangles
`(a, b), (a+1, b), (a, b+1)` and the down triangles `(a+1, b), (a, b+1), (a+1, b+1)` at height one.
Its height-one slices cover `ℝ²`, form a locally finite family, every cone is a face of a
three-dimensional one, and modulo the shears of the block `-B₀` there are finitely many cones. The
shears of `-B₀` permute the cones as those of `B₀` with the opposite label. The toric space of the
fan is Hausdorff and second countable, and `-B₀` is onto `ℤ²`.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry ComplexGeometry.CuspFilling Center.Native.Complex

/-- The ray matrix of the up or down triangle at `(a, b)`. -/
private def nativeRays (a b : ℤ) (d : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if d then nativeDownRays a b else nativeUpRays a b

/-- The index of the face cone spanned by the rays `J` of the triangle `(a, b, d)`. -/
private def faceIndex (a b : ℤ) (d : Bool) (J : Finset (Fin 3)) : NativeFanIndex :=
  ⟨nativeFaceCone a b d J, a, b, d, J, rfl⟩

private theorem faceIndex_of (i : NativeFanIndex) :
    ∃ a b d J, i = faceIndex a b d J := by
  obtain ⟨a, b, d, J, h⟩ := i.property
  exact ⟨a, b, d, J, Subtype.ext h⟩

private theorem lastCases_three (v : Fin 2 → ℝ) :
    (Fin.lastCases 1 v : Fin 3 → ℝ) = ![v 0, v 1, 1] := by
  funext j
  fin_cases j <;> rfl

private theorem mem_slice (i : NativeFanIndex) (v : Fin 2 → ℝ) :
    v ∈ fanSlice nativeSmoothFan i ↔ ![v 0, v 1, 1] ∈ i.val := by
  change Fin.lastCases 1 v ∈ (nativeSmoothFan.cone i).realCone ↔ _
  rw [nativeSmoothFan_cones, lastCases_three]

/-- The slices at height one cover the plane. -/
private theorem native_complete : (⋃ i, fanSlice nativeSmoothFan i) = univ := by
  refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
  set a := ⌊v 0⌋
  set b := ⌊v 1⌋
  set s := v 0 - a
  set u := v 1 - b
  have hs0 : 0 ≤ s := sub_nonneg.2 (Int.floor_le _)
  have hu0 : 0 ≤ u := sub_nonneg.2 (Int.floor_le _)
  have hs1 : s < 1 := by have := Int.lt_floor_add_one (v 0); simp only [s]; linarith
  have hu1 : u < 1 := by have := Int.lt_floor_add_one (v 1); simp only [u]; linarith
  by_cases hsu : s + u ≤ 1
  · refine ⟨faceIndex a b false Finset.univ, (mem_slice _ _).2 ⟨![1-s-u, s, u], ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; exact absurd (Finset.mem_univ i) hi
    · funext j
      fin_cases j <;> simp [nativeUpRays, Fin.sum_univ_succ, s, u] <;> ring
  · push Not at hsu
    refine ⟨faceIndex a b true Finset.univ, (mem_slice _ _).2 ⟨![1-u, 1-s, s+u-1], ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; exact absurd (Finset.mem_univ i) hi
    · funext j
      fin_cases j <;> simp [nativeDownRays, Fin.sum_univ_succ, s, u] <;> ring

/-- A point of the slice of the triangle `(a, b)` lies in the unit square at `(a, b)`. -/
private theorem slice_bounds (a b : ℤ) (d : Bool) (J : Finset (Fin 3)) (w : Fin 2 → ℝ)
    (hw : ![w 0, w 1, 1] ∈ nativeFaceCone a b d J) :
    (a : ℝ) ≤ w 0 ∧ w 0 ≤ a + 1 ∧ (b : ℝ) ≤ w 1 ∧ w 1 ≤ b + 1 := by
  obtain ⟨t, ht, -, hv⟩ := hw
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have t0 := ht 0
  have t1 := ht 1
  have t2 := ht 2
  cases d
  · simp [nativeUpRays, Fin.sum_univ_succ] at h0 h1 h2
    have e0 : w 0 = a + t 1 := by linear_combination h0 - (a:ℝ) * h2
    have e1 : w 1 = b + t 2 := by linear_combination h1 - (b:ℝ) * h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · simp [nativeDownRays, Fin.sum_univ_succ] at h0 h1 h2
    have e0 : w 0 = a + (t 0 + t 2) := by linear_combination h0 - (a:ℝ) * h2
    have e1 : w 1 = b + (t 1 + t 2) := by linear_combination h1 - (b:ℝ) * h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The height-one slices form a locally finite family. -/
private theorem native_locallyFinite : LocallyFinite (fanSlice nativeSmoothFan) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  let S : Set (ℤ × ℤ × Bool × Finset (Fin 3)) :=
    Icc (⌊x 0⌋ - 2) (⌊x 0⌋ + 2) ×ˢ Icc (⌊x 1⌋ - 2) (⌊x 1⌋ + 2) ×ˢ univ ×ˢ univ
  have hS : S.Finite := (finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_univ.prod finite_univ))
  refine (hS.image fun p => faceIndex p.1 p.2.1 p.2.2.1 p.2.2.2).subset ?_
  rintro i ⟨w, hwi, hwx⟩
  obtain ⟨a, b, d, J, rfl⟩ := faceIndex_of i
  have hb := slice_bounds a b d J w ((mem_slice _ _).1 hwi)
  have hd0 : |w 0 - x 0| < 1 :=
    (dist_le_pi_dist w x 0).trans_lt (Metric.mem_ball.1 hwx) |>.trans_eq' (Real.dist_eq _ _).symm
  have hd1 : |w 1 - x 1| < 1 :=
    (dist_le_pi_dist w x 1).trans_lt (Metric.mem_ball.1 hwx) |>.trans_eq' (Real.dist_eq _ _).symm
  have f0 := Int.floor_le (x 0)
  have f0' := Int.lt_floor_add_one (x 0)
  have f1 := Int.floor_le (x 1)
  have f1' := Int.lt_floor_add_one (x 1)
  rw [abs_lt] at hd0 hd1
  refine ⟨(a, b, d, J), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial, trivial⟩, rfl⟩
  · have : ((⌊x 0⌋ - 2 : ℤ) : ℝ) < a + 1 := by push_cast; linarith
    exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this))
  · have : (a : ℝ) < ((⌊x 0⌋ + 2 : ℤ) : ℝ) + 1 := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  · have : ((⌊x 1⌋ - 2 : ℤ) : ℝ) < b + 1 := by push_cast; linarith
    exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this))
  · have : (b : ℝ) < ((⌊x 1⌋ + 2 : ℤ) : ℝ) + 1 := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- A smooth cone of `ℝ³` containing three linearly independent vectors has dimension three. -/
private theorem dimension_eq_three (σ : SmoothCone 3) (r : Fin 3 → Fin 3 → ℝ)
    (hr : LinearIndependent ℝ r) (hmem : ∀ k, r k ∈ σ.realCone) : σ.dimension = 3 := by
  let W := Submodule.span ℝ (range fun i : {i : Fin 3 // i.val < σ.dimension} =>
    (fun j => (σ.basis i j : ℝ)))
  have hsub : σ.realCone ⊆ W := by
    rintro v ⟨t, -, ht, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i.val < σ.dimension
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [ht i (le_of_not_gt hi), zero_smul]
      exact W.zero_mem
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← hr.span_eq_top_of_card_eq_finrank (by simp)]
    exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hsub (hmem k))
  have hle : Module.finrank ℝ W ≤ σ.dimension :=
    (finrank_range_le_card _).trans
      (Fintype.card_le_of_injective (fun i : {i : Fin 3 // i.val < σ.dimension} =>
        (⟨i.1.val, i.2⟩ : Fin σ.dimension)) fun i j h => Subtype.ext (Fin.ext (by
          simpa using congrArg Fin.val h))) |>.trans_eq (Fintype.card_fin _)
  rw [htop, finrank_top, Module.finrank_fin_fun] at hle
  exact le_antisymm σ.dimension_le hle

/-- Every native cone is a face of a three-dimensional native cone. -/
private theorem native_pure (i : NativeFanIndex) :
    ∃ j, (nativeSmoothFan.cone j).dimension = 2+1 ∧
      (nativeSmoothFan.cone i).IsFace (nativeSmoothFan.cone j) := by
  obtain ⟨a, b, d, J, rfl⟩ := faceIndex_of i
  refine ⟨faceIndex a b d Finset.univ, ?_, ?_⟩
  · refine dimension_eq_three _ ((nativeRays a b d).map (Int.cast : ℤ → ℝ)).col ?_ fun k => ?_
    · refine Matrix.linearIndependent_cols_of_det_ne_zero ?_
      rw [← Int.cast_det]
      have := nativeFan_ordered_determinants a b
      cases d <;> simp [nativeRays, this]
    · rw [nativeSmoothFan_cones]
      refine ⟨Pi.single k 1, fun i => ?_, fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
      · by_cases h : i = k <;> simp [h]
      · rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        funext j
        simp [nativeRays, Matrix.col]
  · obtain ⟨k, hki, hkj, hk⟩ := nativeSmoothFan.intersections (faceIndex a b d J)
      (faceIndex a b d Finset.univ)
    have hsub : (nativeSmoothFan.cone (faceIndex a b d J)).realCone ⊆
        (nativeSmoothFan.cone (faceIndex a b d Finset.univ)).realCone := by
      rw [nativeSmoothFan_cones, nativeSmoothFan_cones]
      rintro v ⟨t, ht, -, hv⟩
      exact ⟨t, ht, fun i hi => absurd (Finset.mem_univ i) hi, hv⟩
    rw [inter_eq_left.2 hsub] at hk
    have := nativeSmoothFan.injective hk
    subst this
    exact hkj

private theorem shear_neg (ell : Fin 2 → ℤ) :
    realLatticeShear (-Center.Native.B₀) ell = realLatticeShear Center.Native.B₀ (-ell) := by
  funext v
  unfold realLatticeShear
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- The shears of `-B₀` permute the native cones. -/
private def signedShears : ShearInvariantFan nativeSmoothFan (-Center.Native.B₀) where
  permutation := nativeFanShears.permutation.comp invMonoidHom
  cones ell i := by
    rw [shear_neg]
    exact nativeFanShears.cones (-ell) i

private theorem shear_faceCone (ell : Fin 2 → ℤ) (a b : ℤ) (d : Bool) (J : Finset (Fin 3)) :
    realLatticeShear Center.Native.B₀ ell '' nativeFaceCone a b d J =
      nativeFaceCone (a + ell 1) (b - ell 0) d J := by
  have hray : ∀ i, realShearEquiv Center.Native.B₀ ell (fun j => ((nativeRays a b d) j i : ℝ)) =
      fun j => ((nativeRays (a + ell 1) (b - ell 0) d) j i : ℝ) := by
    intro i
    ext j
    change realLatticeShear Center.Native.B₀ ell (fun j => ((nativeRays a b d) j i : ℝ)) j = _
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [realLatticeShear, Fin.lastCases_last]
      fin_cases i <;> cases d <;> simp [nativeRays, nativeUpRays, nativeDownRays]
    · simp only [realLatticeShear, Fin.lastCases_castSucc]
      fin_cases k <;> fin_cases i <;> cases d <;>
        simp [nativeRays, nativeUpRays, nativeDownRays, Center.Native.B₀, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ] <;> ring
  have hs (t : Fin 3 → ℝ) : realShearEquiv Center.Native.B₀ ell
      (∑ i, t i • fun j => ((nativeRays a b d) j i : ℝ)) =
      ∑ i, t i • fun j => ((nativeRays (a + ell 1) (b - ell 0) d) j i : ℝ) := by
    simp only [map_sum, map_smul, hray]
  ext v
  constructor
  · rintro ⟨w, ⟨t, ht, hJ, rfl⟩, rfl⟩
    exact ⟨t, ht, hJ, hs t⟩
  · rintro ⟨t, ht, hJ, rfl⟩
    exact ⟨∑ i, t i • fun j => ((nativeRays a b d) j i : ℝ), ⟨t, ht, hJ, rfl⟩, hs t⟩

/-- Modulo the shears of `-B₀` there are finitely many native cones. -/
private theorem native_finite_translation : ∃ J : Finset NativeFanIndex, ∀ i, ∃ j ∈ J,
    ∃ m : Fin 2 → ℤ, signedShears.permutation (Multiplicative.ofAdd m) j = i := by
  classical
  refine ⟨Finset.univ.image fun p : Bool × Finset (Fin 3) => faceIndex 0 0 p.1 p.2, fun i => ?_⟩
  obtain ⟨a, b, d, K, rfl⟩ := faceIndex_of i
  refine ⟨faceIndex 0 0 d K, Finset.mem_image.2 ⟨(d, K), Finset.mem_univ _, rfl⟩, ![b, -a], ?_⟩
  apply nativeSmoothFan.injective
  change (nativeSmoothFan.cone (nativeFanShears.permutation
    (Multiplicative.ofAdd (-![b, -a])) (faceIndex 0 0 d K))).realCone =
      (nativeSmoothFan.cone (faceIndex a b d K)).realCone
  rw [← nativeFanShears.cones, nativeSmoothFan_cones, nativeSmoothFan_cones]
  change realLatticeShear Center.Native.B₀ (-![b, -a]) '' nativeFaceCone 0 0 d K =
    nativeFaceCone a b d K
  rw [shear_faceCone]
  simp

/-- The native fan as a periodic fan with block `-B₀`. -/
def signedNativePeriodicFan : ComplexGeometry.CuspFilling.PeriodicFan 2 Center.Native.Complex.NativeFanIndex where
  positive_rank := two_pos
  fan := nativeSmoothFan
  heightOne := nativeFanHeightOne
  block := -Center.Native.B₀
  unimodular := by simp [Center.Native.B₀, Matrix.det_fin_two]
  shears := signedShears
  complete := native_complete
  locallyFinite := native_locallyFinite
  pure := native_pure
  finite_mod_translation := native_finite_translation

/-- The native substitutions of the periodic fan, Hausdorffness and countability of its toric
space, and surjectivity of the block on labels. -/
theorem signedNativePeriodicFan_spec :
    signedNativePeriodicFan.fan=Center.Native.Complex.nativeSmoothFan ∧
    signedNativePeriodicFan.block= -Center.Native.B₀ ∧
    T2Space (ComplexGeometry.ToricFanSpace Center.Native.Complex.nativeSmoothFan) ∧
    SecondCountableTopology (ComplexGeometry.ToricFanSpace Center.Native.Complex.nativeSmoothFan) ∧
    Surjective (fun m : Fin 2 → ℤ => (-Center.Native.B₀).mulVec m) := by
  obtain ⟨h1, h2⟩ := toricFan_hausdorff_secondCountable nativeSmoothFan
  refine ⟨rfl, rfl, h1, h2, fun j => ?_⟩
  obtain ⟨ell, hell⟩ := nativeFan_translation_full j
  exact ⟨-ell, by simpa [Matrix.neg_mulVec, Matrix.mulVec_neg] using hell⟩

end Center.Native.Complex.FixedCarrier

end
