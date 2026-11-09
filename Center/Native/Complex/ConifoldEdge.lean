/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.CompactOrbitSheet
import Lib.Geometry.Complex.Toric.OrbitStrata
import Center.Native.Complex.NativeRealization
import Lib.Geometry.Complex.Conifold.Contraction

/-!
# The conifold edge of the native filling

The signed action `T_m` of the corrected native filling is the corrected toric action of `-m`
(`signedAction`, `signedAction_original`); its units are `exp (2πi C(q) m)` with the full cusp
correction `C(q)` (`signedAction_units`), each `T_m` is a biholomorphism with inverse `T_{-m}`, the
action has finite returns between compact sets and acts freely (`correctedAction_hypotheses`).
The two cones `⟨(0,0,1), (1,0,1), (0,1,1)⟩` and `⟨(1,0,1), (0,1,1), (1,1,1)⟩` give the two-chart
threefold inside the native toric space (`nativeTwoConeMap`); the closures of the orbits of the
diagonal cones `⟨(μ₀+1, μ₁, 1), (μ₀, μ₁+1, 1)⟩` are curves in the zero height fibre, the one at
`μ = 0` is the zero section (`nativeDiagonalCurve_zero`), no fan cone contains two of them
(`nativeDiagonal_noCommonCone`), and `T_m` moves the curve of `μ` to that of `μ - B₀ m`
(`nativeDiagonal_translate`), so the zero section is disjoint from its translates
(`nativeDiagonal_disjoint`). A neighbourhood of the zero section in the tube disjoint from its
translates (`fillingSheet`) maps biholomorphically into the filling (`fillingSheetIso`), and a
closed disc bundle of the column resolution lies in its domain (`sheetRadius`); on the disc bundle
the filling height is the node height (`fillingNeighborhood_height`), and the normal bundle of the
transported zero section is `O(-1) ⊕ O(-1)` (`fillingNormalIso`). For a native filled comparison
the selected cap of its analytic data is biholomorphic onto its image in the filling
(`selectedCapIso`), and a smaller disc bundle of the sheet maps into the cap (`capSheetRadius`,
`capSheetMap`), hence holomorphically and openly into the fixed carrier with the complex structure
of the analytic data (`nativeSheetMap_spec`). There the center projection is the attachment
projection of the filling point (`nativeProjectionSquare`), and since near the divisor the marked
cusp coordinate of the attachment projection is the filling height, on a small disc bundle the
marked cusp coordinate of the center projection is the node height `a₀₀ a₁₁`
(`nativeChartRadius`).
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix Matrix.Norms.Frobenius
set_option autoImplicit false

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.Complex _root_.ComplexGeometry
 def signedAction (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc)
    (m : Fin 2 → ℤ) :
    ToricTube nativeSmoothFan nativeFanHeightOne C.radius ≃ₜ
      ToricTube nativeSmoothFan nativeFanHeightOne C.radius :=
    correctedToricAction nativeSmoothFan nativeFanHeightOne _root_.Center.Native.B₀ nativeFanShears
      C.radius (nativeRestrictedUnits c hc C.radius C.smaller.le) (-m)
 theorem signedAction_original (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) (m : Fin 2 → ℤ)
    (x : ToricTube nativeSmoothFan nativeFanHeightOne C.radius) :
    letI := nativeFilledToricAction c hc C.radius C.smaller.le
    signedAction c hc C m x = (Multiplicative.ofAdd (-m)) • x := by rfl
 theorem correctedAction_hypotheses (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) :
    (∀ m : Fin 2 → ℤ,
      Bihol (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts
        (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts (signedAction c hc C m)) ∧
    (∀ m x, (signedAction c hc C m).symm x = signedAction c hc C (-m) x) ∧
    (∀ K L : Set (ToricTube nativeSmoothFan nativeFanHeightOne C.radius),
      IsCompact K → IsCompact L →
      {m : Fin 2 → ℤ | ((signedAction c hc C m) '' K ∩ L).Nonempty}.Finite) ∧
    (∀ m x, signedAction c hc C m x = x → m = 0) := by
  let _ := nativeFilledToricAction c hc C.radius C.smaller.le
  refine ⟨fun m => correctedToricAction_biholomorphic _ _ _ _ _ _ _, fun m x => ?_, fun K L hK hL => ?_,
    fun m x hx => ?_⟩
  · show (correctedToricAction _ _ _ _ _ _ (-m)).symm x = correctedToricAction _ _ _ _ _ _ (-(-m)) x
    exact (correctedToricAction_laws _ _ _ _ _ _ (-m) 0 x).2.2.1
  · have hpd := C.proper_action
    have hfin := hpd.finite_disjoint_inter_image hK hL
    have e : {m : Fin 2 → ℤ | ((signedAction c hc C m) '' K ∩ L).Nonempty} =
        (fun m : Fin 2 → ℤ => Multiplicative.ofAdd (-m)) ⁻¹'
          {γ : Multiplicative (Fin 2 → ℤ) | ((γ • ·) '' K ∩ L).Nonempty} := by
      ext m
      simp only [mem_ofPred_eq, mem_preimage]
      have : (signedAction c hc C m : _ → _) = fun x => (Multiplicative.ofAdd (-m)) • x :=
        funext (signedAction_original c hc C m)
      rw [this]
    rw [e]
    exact hfin.preimage (fun a _ b _ h => by simpa using h)
  · have hfree := C.free
    have h1 : (Multiplicative.ofAdd (-m)) • x = (1 : Multiplicative (Fin 2 → ℤ)) • x := by
      rw [← signedAction_original, one_smul]; exact hx
    have h2 := hfree.right_cancel' _ _ x h1
    simpa using h2
 theorem signedAction_units (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) (m : Fin 2 → ℤ) (q : ℂ) (j : Fin 2) :
    (nativeRestrictedUnits c hc C.radius C.smaller.le).value (-m) q j =
      Complex.exp (2*Real.pi*Complex.I*(nativeCuspCorrection c q).mulVec
        (fun k => (m k : ℂ)) j) := by
  show cuspUnit (nativeCuspPeriodData c hc) (-m) q j = _
  rw [cuspUnit]
  have e : (fun i => (((-m) i : ℤ) : ℂ)) = -(fun k => (m k : ℂ)) := by funext i; simp
  rw [e, Matrix.mulVec_neg]
  congr 1
  show -2 * ↑Real.pi * Complex.I * -((nativeCuspCorrection c q).mulVec fun k => (m k : ℂ)) j = _
  ring
 theorem signedAction_label (m : Fin 2 → ℤ) :
    _root_.Center.Native.B₀.mulVec (-m) = -_root_.Center.Native.B₀.mulVec m := Matrix.mulVec_neg _ _
end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.Complex _root_.ComplexGeometry ComplexGeometry.Conifold

/-- The ray matrix of the cone `⟨(0,0,1), (1,0,1), (0,1,1)⟩`. -/
def nativeBasisMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,0;0,0,1;1,1,1]

theorem nativeBasisMatrix_det : nativeBasisMatrix.det = 1 := by
  simp [nativeBasisMatrix, Matrix.det_fin_three]

/-- The integral basis `(0,0,1), (1,0,1), (0,1,1)`. -/
def nativeEdgeBasis : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ) :=
  (Pi.basisFun ℤ (Fin 3)).map
    (Matrix.toLinearEquiv (Pi.basisFun ℤ (Fin 3)) nativeBasisMatrix (by rw [nativeBasisMatrix_det]; exact isUnit_one))

theorem nativeEdgeBasis_apply (i j : Fin 3) : nativeEdgeBasis i j = nativeBasisMatrix j i := by
  simp [nativeEdgeBasis, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.mulVec_single]

theorem nativeEdgeBasis_values :
    nativeEdgeBasis 0 = ![0,0,1] ∧ nativeEdgeBasis 1 = ![1,0,1] ∧ nativeEdgeBasis 2 = ![0,1,1] := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
    (rw [nativeEdgeBasis_apply]; fin_cases j <;> rfl)

/-- The up triangle at the origin as a fan index. -/
def nativePlusIndex : NativeFanIndex := ⟨nativeFaceCone 0 0 false Finset.univ, ⟨0, 0, false, Finset.univ, rfl⟩⟩

/-- The down triangle at the origin as a fan index. -/
def nativeMinusIndex : NativeFanIndex := ⟨nativeFaceCone 0 0 true Finset.univ, ⟨0, 0, true, Finset.univ, rfl⟩⟩

theorem fullCone_realCone_eq (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hB : ∀ i j, B i j = M j i) (a b : ℤ) (d : Bool)
    (hM : M = if d then nativeDownRays a b else nativeUpRays a b) :
    nativeFaceCone a b d Finset.univ = (fullCone B).realCone := by
  ext v
  rw [mem_fullCone_realCone]
  constructor
  · rintro ⟨t, ht, -, rfl⟩
    refine ⟨t, ht, Finset.sum_congr rfl fun i _ => ?_⟩
    congr 1; funext j; rw [hB, hM]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, fun i hi => absurd (Finset.mem_univ i) hi, Finset.sum_congr rfl fun i _ => ?_⟩
    congr 1; funext j; rw [hB, hM]

/-- The two adjacent native cones `⟨e₀, e₁, e₂⟩`, `⟨e₁, e₂, e₁ + e₂ - e₀⟩`. -/
def nativeTwoConeData : TwoConeData nativeSmoothFan where
  basis := nativeEdgeBasis
  plus := nativePlusIndex
  minus := nativeMinusIndex
  plus_cone := by
    rw [nativeSmoothFan_cones]
    exact fullCone_realCone_eq nativeEdgeBasis nativeBasisMatrix nativeEdgeBasis_apply 0 0 false
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  minus_cone := by
    rw [nativeSmoothFan_cones]
    obtain ⟨h0, h1, h2, -⟩ := secondRayBasis_values nativeEdgeBasis
    obtain ⟨b0, b1, b2⟩ := nativeEdgeBasis_values
    refine fullCone_realCone_eq (secondRayBasis nativeEdgeBasis) (nativeDownRays 0 0) (fun i j => ?_) 0 0 true rfl
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, b0, b1, b2, nativeDownRays]

theorem nativeTwoConeData_basis :
    nativeTwoConeData.basis 0 = ![0,0,1] ∧
    nativeTwoConeData.basis 1 = ![1,0,1] ∧
    nativeTwoConeData.basis 2 = ![0,1,1] := nativeEdgeBasis_values

/-- The two-chart threefold inside the native toric space. -/
def nativeTwoConeMap : TwoChartSpace → ToricFanSpace nativeSmoothFan :=
  ambientTwoConeMap nativeSmoothFan nativeTwoConeData

theorem nativeTwoConeMap_spec : IsOpenEmbedding nativeTwoConeMap ∧
    Hol twoChartAtlas.charts (toricFanAtlas nativeSmoothFan).charts nativeTwoConeMap ∧
    (∀ x, nativeTwoConeMap (chart₀ x) = toricChartMap nativeSmoothFan nativeTwoConeData.plus
      (firstCharacterChart _ nativeTwoConeData.basis nativeTwoConeData.plus_cone x)) ∧
    (∀ x, nativeTwoConeMap (chart₁ x) = toricChartMap nativeSmoothFan nativeTwoConeData.minus
      (secondCharacterChart _ nativeTwoConeData.basis nativeTwoConeData.minus_cone x)) :=
  ambientTwoConeMap_spec nativeSmoothFan nativeTwoConeData

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.Complex _root_.ComplexGeometry ComplexGeometry.Conifold

/-- The two rays of the diagonal cone at `μ`. -/
def diagFirst (μ : Fin 2 → ℤ) : Fin 3 → ℝ := ![(μ 0 : ℝ)+1,(μ 1 : ℝ),1]
/-- The second ray of the diagonal cone at `μ`. -/
def diagSecond (μ : Fin 2 → ℤ) : Fin 3 → ℝ := ![(μ 0 : ℝ),(μ 1 : ℝ)+1,1]

theorem diagonal_faceCone (μ : Fin 2 → ℤ) :
    nativeFaceCone (μ 0) (μ 1) false {1, 2} =
      {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x =
        a • ![(μ 0 : ℝ)+1,(μ 1 : ℝ),1] + b • ![(μ 0 : ℝ),(μ 1 : ℝ)+1,1]} := by
  ext v
  constructor
  · rintro ⟨t, ht, hJ, rfl⟩
    refine ⟨t 1, t 2, ht 1, ht 2, ?_⟩
    have h0 : t 0 = 0 := hJ 0 (by decide)
    funext j
    fin_cases j <;> simp [Fin.sum_univ_three, h0, nativeUpRays]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨![0, a, b], fun i => by fin_cases i <;> simp [ha, hb], fun i hi => ?_, ?_⟩
    · fin_cases i
      · rfl
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
    · funext j
      fin_cases j <;> simp [Fin.sum_univ_three, nativeUpRays]

/-- The diagonal cone `⟨(μ₀+1, μ₁, 1), (μ₀, μ₁+1, 1)⟩` of the native fan. -/
def nativeDiagonalCone (μ : Fin 2 → ℤ) : FanCone nativeSmoothFan :=
  ⟨{x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x =
    a • ![(μ 0 : ℝ)+1,(μ 1 : ℝ),1] + b • ![(μ 0 : ℝ),(μ 1 : ℝ)+1,1]},by
    refine ⟨⟨nativeFaceCone (μ 0) (μ 1) false {1, 2}, ⟨μ 0, μ 1, false, {1, 2}, rfl⟩⟩, ?_⟩
    exact (nativeSmoothFan_cones _).trans (diagonal_faceCone μ)⟩

/-- The closure of the orbit of the diagonal cone. -/
def nativeDiagonalCurve (μ : Fin 2 → ℤ) : Set (ToricFanSpace nativeSmoothFan) :=
  closure (orbitStratum nativeSmoothFan (nativeDiagonalCone μ))

theorem orbitClosure_eq (C : FanCone nativeSmoothFan) :
    closure (orbitStratum nativeSmoothFan C) = {y | C.val ⊆ (orbitLabel nativeSmoothFan y).val} := by
  rw [orbitStratum_closure]
  ext y
  simp only [mem_iUnion, orbitStratum, mem_preimage, mem_singleton_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨D, hCD, hy⟩ => hy ▸ hCD, fun h => ⟨orbitLabel nativeSmoothFan y, h, rfl⟩⟩

theorem nativeDiagonalCone_zero : nativeDiagonalCone 0 = commonEdge nativeSmoothFan nativeTwoConeData := by
  apply Subtype.ext
  show _ = (nativeSmoothFan.cone nativeTwoConeData.plus).realCone ∩
    (nativeSmoothFan.cone nativeTwoConeData.minus).realCone
  rw [edge_eq_inter]
  ext v
  rw [mem_edgeCone_realCone]
  obtain ⟨-, b1, b2⟩ := nativeEdgeBasis_values
  show (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ v = a • ![((0 : Fin 2 → ℤ) 0 : ℝ)+1,((0 : Fin 2 → ℤ) 1 : ℝ),1] +
    b • ![((0 : Fin 2 → ℤ) 0 : ℝ),((0 : Fin 2 → ℤ) 1 : ℝ)+1,1]) ↔ _
  have e1 : (fun j => (nativeTwoConeData.basis 1 j : ℝ)) = ![1, 0, 1] := by
    show (fun j => (nativeEdgeBasis 1 j : ℝ)) = _
    rw [b1]; funext j; fin_cases j <;> simp
  have e2 : (fun j => (nativeTwoConeData.basis 2 j : ℝ)) = ![0, 1, 1] := by
    show (fun j => (nativeEdgeBasis 2 j : ℝ)) = _
    rw [b2]; funext j; fin_cases j <;> simp
  rw [e1, e2]
  simp

theorem nativeDiagonalCurve_zero : nativeDiagonalCurve 0 = nativeTwoConeMap '' range zeroSection := by
  rw [nativeDiagonalCurve, nativeDiagonalCone_zero]
  exact (commonEdgeClosure nativeSmoothFan nativeTwoConeData).1

theorem nativeDiagonalCurve_height (μ : Fin 2 → ℤ) (x : ToricFanSpace nativeSmoothFan)
    (hx : x ∈ nativeDiagonalCurve μ) : toricHeight nativeSmoothFan nativeFanHeightOne x = 0 := by
  rw [nativeDiagonalCurve, orbitClosure_eq] at hx
  obtain ⟨k, p, rfl⟩ := toricChartMap_surjective nativeSmoothFan x
  have hv : ![(μ 0 : ℝ)+1,(μ 1 : ℝ),1] ∈ (nativeDiagonalCone μ).val :=
    ⟨1, 0, zero_le_one, le_refl 0, by simp⟩
  have hz := hx hv
  rw [orbitLabel_descends, zeroCoordinateFace_eq] at hz
  rw [toricHeight_chart]
  by_contra hne
  have := hz.2 ⟨heightCharacter 2, heightCharacter_mem nativeSmoothFan nativeFanHeightOne k⟩ hne
  simp [realPair, heightCharacter, dotProduct, Pi.single_apply] at this

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.Complex _root_.ComplexGeometry ComplexGeometry.Conifold

/-- The lattice points at height one of a native triangle. -/
def TriVertex (a b : ℤ) (d : Bool) (x y : ℤ) : Prop :=
  if d then (x = a+1 ∧ y = b) ∨ (x = a ∧ y = b+1) ∨ (x = a+1 ∧ y = b+1)
  else (x = a ∧ y = b) ∨ (x = a+1 ∧ y = b) ∨ (x = a ∧ y = b+1)

theorem triVertex_of_mem (a b : ℤ) (d : Bool) (J : Finset (Fin 3)) (x y : ℤ)
    (h : ![(x : ℝ), (y : ℝ), 1] ∈ nativeFaceCone a b d J) : TriVertex a b d x y := by
  obtain ⟨t, ht, -, he⟩ := h
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  have e2 := congrFun he 2
  cases d
  · simp [Fin.sum_univ_three, nativeUpRays] at e0 e1 e2
    have h1 : t 1 = ((x - a : ℤ) : ℝ) := by push_cast; linear_combination -e0 + (a:ℝ) * e2
    have h2 : t 2 = ((y - b : ℤ) : ℝ) := by push_cast; linear_combination -e1 + (b:ℝ) * e2
    have hp1 : (0 : ℝ) ≤ ((x - a : ℤ) : ℝ) := h1 ▸ ht 1
    have hp2 : (0 : ℝ) ≤ ((y - b : ℤ) : ℝ) := h2 ▸ ht 2
    have hs : ((x - a : ℤ) : ℝ) + ((y - b : ℤ) : ℝ) ≤ 1 := by rw [← h1, ← h2]; linarith [ht 0]
    have q1 : 0 ≤ x - a := by exact_mod_cast hp1
    have q2 : 0 ≤ y - b := by exact_mod_cast hp2
    have q3 : (x - a) + (y - b) ≤ 1 := by exact_mod_cast hs
    simp only [TriVertex, Bool.false_eq_true, if_false]
    omega
  · simp [Fin.sum_univ_three, nativeDownRays] at e0 e1 e2
    have h1 : t 1 = ((a + 1 - x : ℤ) : ℝ) := by push_cast; linear_combination e0 - ((a:ℝ) + 1) * e2
    have h0 : t 0 = ((b + 1 - y : ℤ) : ℝ) := by push_cast; linear_combination e1 - ((b:ℝ) + 1) * e2
    have hp1 : (0 : ℝ) ≤ ((a + 1 - x : ℤ) : ℝ) := h1 ▸ ht 1
    have hp0 : (0 : ℝ) ≤ ((b + 1 - y : ℤ) : ℝ) := h0 ▸ ht 0
    have hs : ((a + 1 - x : ℤ) : ℝ) + ((b + 1 - y : ℤ) : ℝ) ≤ 1 := by rw [← h1, ← h0]; linarith [ht 2]
    have q1 : 0 ≤ a + 1 - x := by exact_mod_cast hp1
    have q2 : 0 ≤ b + 1 - y := by exact_mod_cast hp0
    have q3 : (a + 1 - x) + (b + 1 - y) ≤ 1 := by exact_mod_cast hs
    simp only [TriVertex, if_true]
    omega

theorem nativeDiagonal_noCommonCone (μ ν : Fin 2 → ℤ) (h : μ ≠ ν) :
    ¬ ∃ K : FanCone nativeSmoothFan, (nativeDiagonalCone μ).val ⊆ K.val ∧ (nativeDiagonalCone ν).val ⊆ K.val := by
  rintro ⟨K, hμ, hν⟩
  obtain ⟨i, hi⟩ := K.property
  obtain ⟨a, b, d, J, hJ⟩ := i.property
  have hK : K.val = nativeFaceCone a b d J := by
    rw [← hi]; show (nativeSmoothFan.cone i).realCone = _; rw [nativeSmoothFan_cones, hJ]
  have hv : ∀ (x y : ℤ), ![(x : ℝ), (y : ℝ), 1] ∈ K.val → TriVertex a b d x y := fun x y hxy => by
    rw [hK] at hxy; exact triVertex_of_mem a b d J x y hxy
  have p1 := hv (μ 0 + 1) (μ 1) (hμ ⟨1, 0, zero_le_one, le_refl 0, by funext j; fin_cases j <;> simp⟩)
  have p2 := hv (μ 0) (μ 1 + 1) (hμ ⟨0, 1, le_refl 0, zero_le_one, by funext j; fin_cases j <;> simp⟩)
  have q1 := hv (ν 0 + 1) (ν 1) (hν ⟨1, 0, zero_le_one, le_refl 0, by funext j; fin_cases j <;> simp⟩)
  have q2 := hv (ν 0) (ν 1 + 1) (hν ⟨0, 1, le_refl 0, zero_le_one, by funext j; fin_cases j <;> simp⟩)
  apply h
  have key : μ 0 = ν 0 ∧ μ 1 = ν 1 := by
    cases d <;> simp only [TriVertex, if_true, Bool.false_eq_true, if_false] at p1 p2 q1 q2 <;> omega
  funext k; fin_cases k
  · exact key.1
  · exact key.2

theorem realLatticeShear_height_one (ell : Fin 2 → ℤ) (p q : ℝ) :
    realLatticeShear _root_.Center.Native.B₀ ell ![p, q, 1] =
      ![p + ((_root_.Center.Native.B₀.mulVec ell 0 : ℤ) : ℝ), q + ((_root_.Center.Native.B₀.mulVec ell 1 : ℤ) : ℝ), 1] := by
  funext j
  fin_cases j
  · change realLatticeShear _ ell _ (Fin.castSucc (0 : Fin 2)) = _
    simp only [realLatticeShear, Fin.lastCases_castSucc]; simp
  · change realLatticeShear _ ell _ (Fin.castSucc (1 : Fin 2)) = _
    simp only [realLatticeShear, Fin.lastCases_castSucc]; simp
  · change realLatticeShear _ ell _ (Fin.last 2) = _
    simp only [realLatticeShear, Fin.lastCases_last]; simp

theorem diagonal_shear (μ : Fin 2 → ℤ) (ell : Fin 2 → ℤ) :
    realLatticeShear _root_.Center.Native.B₀ ell '' (nativeDiagonalCone μ).val =
      (nativeDiagonalCone (μ + _root_.Center.Native.B₀.mulVec ell)).val := by
  let L := realShearEquiv _root_.Center.Native.B₀ ell
  have hL : ∀ v, realLatticeShear _root_.Center.Native.B₀ ell v = L v := fun _ => rfl
  have hu : L ![(μ 0 : ℝ)+1,(μ 1 : ℝ),1] =
      ![(((μ + _root_.Center.Native.B₀.mulVec ell) 0 : ℤ) : ℝ)+1,(((μ + _root_.Center.Native.B₀.mulVec ell) 1 : ℤ) : ℝ),1] := by
    rw [← hL, realLatticeShear_height_one]; funext j; fin_cases j <;> (simp; try ring)
  have hw : L ![(μ 0 : ℝ),(μ 1 : ℝ)+1,1] =
      ![(((μ + _root_.Center.Native.B₀.mulVec ell) 0 : ℤ) : ℝ),(((μ + _root_.Center.Native.B₀.mulVec ell) 1 : ℤ) : ℝ)+1,1] := by
    rw [← hL, realLatticeShear_height_one]; funext j; fin_cases j <;> (simp; try ring)
  ext v
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hL, map_add, map_smul, map_smul, hu, hw]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a • ![(μ 0 : ℝ)+1,(μ 1 : ℝ),1] + b • ![(μ 0 : ℝ),(μ 1 : ℝ)+1,1], ⟨a, b, ha, hb, rfl⟩, ?_⟩
    rw [hL, map_add, map_smul, map_smul, hu, hw]

theorem nativeDiagonal_translate (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) (m μ : Fin 2 → ℤ) :
    signedAction c hc C m '' (Subtype.val ⁻¹' nativeDiagonalCurve μ) =
      Subtype.val ⁻¹' nativeDiagonalCurve (μ - _root_.Center.Native.B₀.mulVec m) := by
  have hD : (nativeDiagonalCone (μ - _root_.Center.Native.B₀.mulVec m)).val =
      realLatticeShear _root_.Center.Native.B₀ (-m) '' (nativeDiagonalCone μ).val := by
    rw [diagonal_shear, Matrix.mulVec_neg, sub_eq_add_neg]
  exact correctedAction_orbitClosure nativeSmoothFan nativeFanHeightOne _ nativeFanShears C.radius
    (nativeRestrictedUnits c hc C.radius C.smaller.le) (-m) _ _ hD

theorem nativeDiagonal_disjoint (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) (m : Fin 2 → ℤ) (hm : m ≠ 0) :
    Disjoint (Subtype.val ⁻¹' nativeDiagonalCurve 0)
      (signedAction c hc C m '' (Subtype.val ⁻¹' nativeDiagonalCurve 0)) := by
  have hne : (0 : Fin 2 → ℤ) ≠ 0 - _root_.Center.Native.B₀.mulVec m := by
    intro h0
    apply hm
    have h1 : _root_.Center.Native.B₀.mulVec m = 0 := by rw [eq_comm, sub_eq_zero] at h0; exact h0.symm
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    simp [_root_.Center.Native.B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    funext k; fin_cases k
    · simpa using e1
    · simpa using e0
  have hdis : Disjoint (nativeDiagonalCurve 0) (nativeDiagonalCurve (0 - _root_.Center.Native.B₀.mulVec m)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rw [nativeDiagonalCurve, nativeDiagonalCurve, orbitClosures_intersect]
    exact nativeDiagonal_noCommonCone _ _ hne
  rw [Set.disjoint_left]
  rintro x hx1 ⟨y, hy, rfl⟩
  have h2 := (nativeDiagonal_translate c hc C m 0).subset ⟨y, hy, rfl⟩
  exact Set.disjoint_left.1 hdis hx1 h2

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold
attribute [local instance] C5CorrectedFilling.topology

/-- The height tube of the native toric space. -/
abbrev NativeTube (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc) := ToricTube nativeSmoothFan nativeFanHeightOne C.radius

/-- The column resolution inside the native toric space. -/
def nativeIncidenceMap (x : ColumnIncidence) : ToricFanSpace nativeSmoothFan := nativeTwoConeMap (incidenceComparison.val.symm x)

/-- An open neighbourhood of the zero section in the tube disjoint from its translates. -/
structure FillingSheet (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc) where
  W : TopologicalSpace.Opens (NativeTube c hc C)
  contains : (Subtype.val : NativeTube c hc C → ToricFanSpace nativeSmoothFan) ⁻¹' nativeDiagonalCurve 0 ⊆ (W : Set (NativeTube c hc C))
  inside : Subtype.val '' (W : Set (NativeTube c hc C)) ⊆ range nativeIncidenceMap
  disjoint : ∀ m : Fin 2 → ℤ, m ≠ 0 → Disjoint (W : Set (NativeTube c hc C)) (signedAction c hc C m '' W)

theorem nativeToric_t2 : T2Space (ToricFanSpace nativeSmoothFan) :=
  (toricFan_hausdorff_secondCountable nativeSmoothFan).1

theorem tube_isOpenEmbedding (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc) :
    IsOpenEmbedding (Subtype.val : NativeTube c hc C → ToricFanSpace nativeSmoothFan) :=
  (toricTubeOpen nativeSmoothFan nativeFanHeightOne C.radius).isOpen.isOpenEmbedding_subtypeVal

theorem curve_zero_compact : IsCompact (nativeDiagonalCurve 0) := by
  rw [nativeDiagonalCurve_zero, ← range_comp]
  exact isCompact_range (nativeTwoConeMap_spec.1.continuous.comp zeroSection_spec.1.continuous)

theorem curve_in_tube (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc)
    {x : ToricFanSpace nativeSmoothFan} (hx : x ∈ nativeDiagonalCurve 0) :
    ‖toricHeight nativeSmoothFan nativeFanHeightOne x‖ < C.radius := by
  rw [nativeDiagonalCurve_height 0 x hx, norm_zero]; exact C.positive

theorem curve_in_range {x : ToricFanSpace nativeSmoothFan} (hx : x ∈ nativeDiagonalCurve 0) :
    x ∈ range nativeIncidenceMap := by
  rw [nativeDiagonalCurve_zero] at hx
  obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hx
  exact ⟨incidenceComparison.val (zeroSection l), by simp [nativeIncidenceMap]⟩

theorem nativeIncidenceMap_isOpenEmbedding : IsOpenEmbedding nativeIncidenceMap :=
  nativeTwoConeMap_spec.1.comp incidenceComparison.val.symm.isOpenEmbedding

/-- A filling sheet. -/
def fillingSheet (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc) : FillingSheet c hc C := by
  classical
  letI := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
  haveI := nativeToric_t2
  haveI : T2Space (NativeTube c hc C) := inferInstanceAs (T2Space (Subtype _))
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts
  haveI : LocallyCompactSpace (NativeTube c hc C) := ChartedSpace.locallyCompactSpace (Fin 3 → ℂ) _
  haveI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ)) (NativeTube c hc C) :=
    ⟨fun g => (correctedToricAction nativeSmoothFan nativeFanHeightOne _ nativeFanShears C.radius
      (nativeRestrictedUnits c hc C.radius C.smaller.le) g.toAdd).continuous⟩
  haveI := C.proper_action
  set K : Set (NativeTube c hc C) := Subtype.val ⁻¹' nativeDiagonalCurve 0
  have hK : IsCompact K := by
    refine (tube_isOpenEmbedding c hc C).isInducing.isCompact_preimage' curve_zero_compact ?_
    intro x hx; exact ⟨⟨x, curve_in_tube c hc C hx⟩, rfl⟩
  have hd : ∀ g : Multiplicative (Fin 2 → ℤ), g ≠ 1 → Disjoint K ((g • ·) '' K) := fun g hg => by
    have hm : -Multiplicative.toAdd g ≠ 0 := by
      intro h; apply hg; rw [neg_eq_zero] at h; exact congrArg Multiplicative.ofAdd h
    have := nativeDiagonal_disjoint c hc C (-Multiplicative.toAdd g) hm
    have e : (signedAction c hc C (-Multiplicative.toAdd g) : NativeTube c hc C → NativeTube c hc C) = (g • ·) := by
      funext x; rw [signedAction_original, neg_neg]; rfl
    rw [e] at this; exact this
  have hex := exists_compactOrbitNeighborhood K hK hd
  set W₀ := hex.choose
  obtain ⟨hW₀, hKW₀, hW₀d⟩ := hex.choose_spec
  let R : Set (NativeTube c hc C) := Subtype.val ⁻¹' range nativeIncidenceMap
  have hR : IsOpen R := nativeIncidenceMap_isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  refine ⟨⟨W₀ ∩ R, hW₀.inter hR⟩, fun x hx => ⟨hKW₀ hx, curve_in_range hx⟩, ?_, fun m hm => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hx.2
  · have hg : Multiplicative.ofAdd (-m) ≠ 1 := by
      intro h; apply hm; have := congrArg Multiplicative.toAdd h; simpa using this
    have e : (signedAction c hc C m : NativeTube c hc C → NativeTube c hc C) = (Multiplicative.ofAdd (-m) • ·) :=
      funext (signedAction_original c hc C m)
    refine Set.disjoint_of_subset inter_subset_left ?_ (hW₀d _ hg)
    rw [e]
    exact Set.image_mono inter_subset_left

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold
attribute [local instance] C5CorrectedFilling.topology

theorem continuous_nativeIncidenceMap : Continuous nativeIncidenceMap :=
  nativeIncidenceMap_isOpenEmbedding.continuous

/-- The domain of a filling sheet in the column resolution. -/
def sheetDomain {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C) : TopologicalSpace.Opens ColumnIncidence :=
  ⟨{x | ∃ h : ‖toricHeight nativeSmoothFan nativeFanHeightOne (nativeIncidenceMap x)‖ < C.radius,
    (⟨nativeIncidenceMap x,h⟩ : NativeTube c hc C) ∈ W.W},by
    have : {x | ∃ h : ‖toricHeight nativeSmoothFan nativeFanHeightOne (nativeIncidenceMap x)‖ < C.radius,
        (⟨nativeIncidenceMap x,h⟩ : NativeTube c hc C) ∈ W.W} =
        nativeIncidenceMap ⁻¹' (Subtype.val '' (W.W : Set (NativeTube c hc C))) := by
      ext x
      constructor
      · rintro ⟨h, hx⟩; exact ⟨_, hx, rfl⟩
      · rintro ⟨⟨y0, hy0⟩, hy, hyx⟩
        change y0 = nativeIncidenceMap x at hyx
        subst hyx
        exact ⟨hy0, hy⟩
    rw [this]
    exact ((tube_isOpenEmbedding c hc C).isOpenMap _ W.W.isOpen).preimage continuous_nativeIncidenceMap⟩

theorem columnZero_mem_sheetDomain {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (l : Line) : columnZero l ∈ sheetDomain W := by
  have hx : nativeIncidenceMap (columnZero l) ∈ nativeDiagonalCurve 0 := by
    rw [nativeDiagonalCurve_zero, ← columnHomeo_zeroSection]
    refine ⟨zeroSection l, ⟨l, rfl⟩, ?_⟩
    show nativeTwoConeMap (zeroSection l) = nativeTwoConeMap (columnHomeo.symm (columnHomeo (zeroSection l)))
    rw [Homeomorph.symm_apply_apply]
  show ∃ h : ‖toricHeight nativeSmoothFan nativeFanHeightOne (nativeIncidenceMap (columnZero l))‖ < C.radius,
    (⟨nativeIncidenceMap (columnZero l), h⟩ : NativeTube c hc C) ∈ W.W
  exact ⟨curve_in_tube c hc C hx, W.contains hx⟩

theorem columnProjection_matrix_proper :
    IsProperMap (fun x : ColumnIncidence => (columnProjection x).val) := by
  have h2 : Topology.IsClosedEmbedding (Subtype.val : Node → Mat) :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).isClosedEmbedding_subtypeVal
  exact h2.isProperMap.comp columnProjection_proper

/-- A radius of a closed disc bundle inside the sheet domain. -/
def sheetRadius {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C) :
    {ε : ℝ // 0 < ε ∧ closedDisc false ε ⊆ sheetDomain W} := by
  have hz : (fun x : ColumnIncidence => (columnProjection x).val) ⁻¹' {0} ⊆ (sheetDomain W : Set ColumnIncidence) := by
    intro x hx
    have h0 : x.val.1.val = 0 := hx
    have : x = columnZero x.val.2 := Subtype.ext (Prod.ext (Subtype.ext h0) rfl)
    rw [this]; exact columnZero_mem_sheetDomain W _
  have hex := exists_closedBall_preimage_subset _ columnProjection_matrix_proper _ (sheetDomain W).isOpen hz
  refine ⟨hex.choose, hex.choose_spec.1, fun x hx => hex.choose_spec.2 ?_⟩
  show (columnProjection x).val ∈ Metric.closedBall (0 : Mat) hex.choose
  rw [Metric.mem_closedBall, dist_zero_right]; exact hx

/-- The quotient map of the filling. -/
def fillingQuotient {c : ℂ} {hc : AdmissibleConstant c} (C : C5CorrectedFilling c hc) (x : NativeTube c hc C) : C.Space :=
  letI := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
  C.quotient (Quotient.mk _ x)

/-- The lift of a point of the sheet domain to the tube. -/
def sheetLift {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C) (x : sheetDomain W) : NativeTube c hc C :=
  ⟨nativeIncidenceMap x.val,by obtain ⟨h, _⟩ := x.property; exact h⟩

theorem sheetLift_mem {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C)
    (x : sheetDomain W) : sheetLift W x ∈ W.W := by obtain ⟨_, h⟩ := x.property; exact h

/-- The image of the sheet in the filling. -/
def fillingImage {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C) : TopologicalSpace.Opens C.Space :=
  ⟨fillingQuotient C '' W.W,by
    let _ := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
    have : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ)) (NativeTube c hc C) :=
      ⟨fun g => (correctedToricAction nativeSmoothFan nativeFanHeightOne _ nativeFanShears C.radius
        (nativeRestrictedUnits c hc C.radius C.smaller.le) g.toAdd).continuous⟩
    have : fillingQuotient C '' W.W = C.quotient '' (Quotient.mk _ '' (W.W : Set (NativeTube c hc C))) := by
      rw [Set.image_image]; rfl
    rw [this]
    exact C.quotient.isOpenMap _ (orbitMap_isOpen _ W.W.isOpen)⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold
attribute [local instance] C5CorrectedFilling.topology

theorem columnIncidence_t2 : T2Space ColumnIncidence := by
  have := twoChartManifold.1
  exact columnHomeo.symm.isEmbedding.t2Space

theorem columnIncidence_secondCountable : SecondCountableTopology ColumnIncidence := by
  have := twoChartManifold.2.1
  exact columnHomeo.symm.secondCountableTopology

theorem nativeIncidenceMap_hol :
    Hol columnAtlas.charts (toricFanAtlas nativeSmoothFan).charts nativeIncidenceMap :=
  hol_comp _ _ _ incidenceComparison.property.1.2 nativeTwoConeMap_spec.2.1

theorem sheetLift_hol {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C) :
    letI := columnAtlas.charts
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (sheetLift W) := by
  let := columnAtlas.charts
  let := (toricFanAtlas nativeSmoothFan).charts
  have := (toricFanAtlas nativeSmoothFan).manifold
  have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun x : sheetDomain W => nativeIncidenceMap x.val) :=
    (nativeIncidenceMap_hol : ContMDiff _ _ 1 _).comp contMDiff_subtype_val
  exact (ComplexManifold.holomorphic_into_open_iff (toricTubeOpen nativeSmoothFan nativeFanHeightOne C.radius)
    (sheetLift W)).2 h1

/-- The sheet map to the filling. -/
def fillingSheetMap {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C)
    (x : sheetDomain W) : fillingImage W :=
  ⟨fillingQuotient C (sheetLift W x), ⟨sheetLift W x, sheetLift_mem W x, rfl⟩⟩

theorem fillingSheetMap_injective {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) : Function.Injective (fillingSheetMap W) := by
  let := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
  intro x y hxy
  have h1 := C.quotient.injective (congrArg Subtype.val hxy)
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact h1)
  have hgy : sheetLift W x = g • sheetLift W y := hg.symm
  by_cases hg1 : g = 1
  · subst hg1
    rw [one_smul] at hgy
    exact Subtype.ext (nativeIncidenceMap_isOpenEmbedding.injective (congrArg Subtype.val hgy))
  · exfalso
    have hm : -Multiplicative.toAdd g ≠ 0 := by
      intro h; apply hg1; rw [neg_eq_zero] at h; exact congrArg Multiplicative.ofAdd h
    have hd := W.disjoint (-Multiplicative.toAdd g) hm
    have e : signedAction c hc C (-Multiplicative.toAdd g) (sheetLift W y) = g • sheetLift W y := by
      rw [signedAction_original, neg_neg]; rfl
    exact Set.disjoint_left.1 hd (sheetLift_mem W x) ⟨_, sheetLift_mem W y, e.trans hgy.symm⟩

theorem fillingSheetMap_surjective {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) : Function.Surjective (fillingSheetMap W) := by
  rintro ⟨_, ⟨y, hy, rfl⟩⟩
  obtain ⟨x, hx⟩ := W.inside ⟨y, hy, rfl⟩
  have hxd : x ∈ sheetDomain W := by
    refine ⟨by rw [hx]; exact y.property, ?_⟩
    have : (⟨nativeIncidenceMap x, by rw [hx]; exact y.property⟩ : NativeTube c hc C) = y := Subtype.ext hx
    rw [this]; exact hy
  refine ⟨⟨x, hxd⟩, Subtype.ext ?_⟩
  show fillingQuotient C (sheetLift W ⟨x, hxd⟩) = fillingQuotient C y
  congr 1
  exact Subtype.ext hx

theorem fillingSheetMap_hol {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) :
    letI := columnAtlas.charts
    letI := C.atlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fillingSheetMap W) := by
  let := columnAtlas.charts
  let := C.atlas.charts
  let := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts
  let := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
  have := C.atlas.manifold
  have hq : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fillingQuotient C) := C.quotient_holomorphic
  exact (ComplexManifold.holomorphic_into_open_iff (fillingImage W) (fillingSheetMap W)).2
    (hq.comp (sheetLift_hol W))

/-- The sheet as a biholomorphism onto its image in the filling. -/
def fillingSheetIso {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc} (W : FillingSheet c hc C) :
    letI := columnAtlas.charts
    letI := C.atlas.charts
    {e : sheetDomain W ≃ₜ fillingImage W //
      Bihol (inferInstance : ChartedSpace (Fin 3 → ℂ) (sheetDomain W))
        (inferInstance : ChartedSpace (Fin 3 → ℂ) (fillingImage W)) e ∧
      (∀ x, (e x).val = fillingQuotient C (sheetLift W x)) ∧
      ∀ y, nativeIncidenceMap (e.symm y).val = (sheetLift W (e.symm y)).val} :=
  letI := columnAtlas.charts
  letI := C.atlas.charts
  haveI := columnIncidence_t2
  haveI := columnIncidence_secondCountable
  haveI := C.hausdorff
  haveI := C.secondCountable
  haveI := columnAtlas.manifold
  haveI := C.atlas.manifold
  let D := (localBiholomorphicInstance rfl (fillingSheetMap W) (fillingSheetMap_hol W)
    (fillingSheetMap_injective W)).diffeomorphOfBijective ⟨fillingSheetMap_injective W, fillingSheetMap_surjective W⟩
  ⟨D.toHomeomorph, ⟨D.contMDiff, D.symm.contMDiff⟩, fun _ => rfl, fun _ => rfl⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold
attribute [local instance] C5CorrectedFilling.topology

theorem openDisc_sub_sheet {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (ε : ℝ) (hW : closedDisc false ε ⊆ sheetDomain W) (x : openDisc false ε) :
    x.val ∈ sheetDomain W := hW (show incidenceNorm false x.val ≤ ε from le_of_lt x.property)

/-- The open disc bundle mapped into the filling. -/
def fillingNeighborhoodMap {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (ε : ℝ) (_hε : 0 < ε) (hW : closedDisc false ε ⊆ sheetDomain W) : openDisc false ε → C.Space :=
  fun x => (fillingSheetIso W).val ⟨x.val,openDisc_sub_sheet W ε hW x⟩

theorem fillingNeighborhoodMap_spec {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (ε : ℝ) (hε : 0 < ε) (hW : closedDisc false ε ⊆ sheetDomain W) :
    letI := (incidenceAtlas false).charts
    IsOpenEmbedding (fillingNeighborhoodMap W ε hε hW) ∧
    Hol (openDiscAtlas false ε).charts C.atlas.charts (fillingNeighborhoodMap W ε hε hW) := by
  let := columnAtlas.charts
  let := C.atlas.charts
  have := columnAtlas.manifold
  have := C.atlas.manifold
  let ι : openDisc false ε → sheetDomain W := fun x => ⟨x.val, openDisc_sub_sheet W ε hW x⟩
  have hι : IsOpenEmbedding ι := by
    refine Topology.IsOpenEmbedding.of_comp _ (sheetDomain W).isOpen.isOpenEmbedding_subtypeVal ?_
    exact (openDisc false ε).isOpen.isOpenEmbedding_subtypeVal
  have hιh : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 ι :=
    (ComplexManifold.holomorphic_into_open_iff (sheetDomain W) ι).2 contMDiff_subtype_val
  have he := (fillingSheetIso W).property.1
  refine ⟨((fillingImage W).isOpen.isOpenEmbedding_subtypeVal.comp
    (fillingSheetIso W).val.isOpenEmbedding).comp hι, ?_⟩
  show ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (Subtype.val ∘ (fillingSheetIso W).val ∘ ι)
  exact contMDiff_subtype_val.comp ((he.1 : ContMDiff _ _ 1 _).comp hιh)

/-- The image of a closed disc bundle under the sheet. -/
def sheetClosedImage {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (r : ℝ) : Set C.Space :=
  {y | ∃ x : sheetDomain W, incidenceNorm false x.val ≤ r ∧ ((fillingSheetIso W).val x).val = y}

theorem smallerDisc_in_sheet {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (ε r : ℝ) (_hr : 0 < r) (hrε : r ≤ ε)
    (hW : closedDisc false ε ⊆ sheetDomain W) : closedDisc false r ⊆ sheetDomain W :=
  fun x hx => hW (le_trans (show incidenceNorm false x ≤ r from hx) hrε)

theorem sheetClosedImage_compact {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (ε r : ℝ) (_hε : 0 < ε) (hr : 0 < r) (hrε : r ≤ ε)
    (hW : closedDisc false ε ⊆ sheetDomain W) : IsCompact (sheetClosedImage W r) := by
  have hsub := smallerDisc_in_sheet W ε r hr hrε hW
  let F : closedDisc false r → C.Space := fun x => ((fillingSheetIso W).val ⟨x.val, hsub x.property⟩).val
  have hF : Continuous F :=
    continuous_subtype_val.comp ((fillingSheetIso W).val.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  have hK : IsCompact (univ : Set (closedDisc false r)) :=
    isCompact_iff_isCompact_univ.1 (closedDisc_compact false r hr)
  convert hK.image hF using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, hx⟩, mem_univ _, rfl⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨⟨x.val, hsub x.property⟩, x.property, rfl⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold
attribute [local instance] C5CorrectedFilling.topology

/-- The sheet domain in the two-chart threefold. -/
def fillingTwoChartDomain {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) : TopologicalSpace.Opens TwoChartSpace :=
  ⟨incidenceComparison.val ⁻¹' (sheetDomain W : Set ColumnIncidence),
    (sheetDomain W).isOpen.preimage incidenceComparison.val.continuous⟩

/-- The sheet on the two-chart threefold. -/
def fillingTwoChartMap {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (x : fillingTwoChartDomain W) : C.Space :=
  ((fillingSheetIso W).val ⟨incidenceComparison.val x.val,x.property⟩).val

theorem fillingTwoChart_zero {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) : range zeroSection ⊆ fillingTwoChartDomain W := by
  rintro _ ⟨l, rfl⟩
  show incidenceComparison.val (zeroSection l) ∈ sheetDomain W
  show columnHomeo (zeroSection l) ∈ sheetDomain W
  rw [columnHomeo_zeroSection]; exact columnZero_mem_sheetDomain W l

theorem fillingTwoChartMap_embedding {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) : IsOpenEmbedding (fillingTwoChartMap W) := by
  let f : fillingTwoChartDomain W → sheetDomain W := fun x => ⟨incidenceComparison.val x.val, x.property⟩
  have hf : IsOpenEmbedding f := by
    refine Topology.IsOpenEmbedding.of_comp _ (sheetDomain W).isOpen.isOpenEmbedding_subtypeVal ?_
    exact incidenceComparison.val.isOpenEmbedding.comp
      (fillingTwoChartDomain W).isOpen.isOpenEmbedding_subtypeVal
  exact ((fillingImage W).isOpen.isOpenEmbedding_subtypeVal.comp (fillingSheetIso W).val.isOpenEmbedding).comp hf

theorem fillingTwoChartMap_hol {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) :
    Hol (restrictComplexAtlas twoChartAtlas (fillingTwoChartDomain W)).charts C.atlas.charts (fillingTwoChartMap W) := by
  let := twoChartAtlas.charts
  let := columnAtlas.charts
  let := C.atlas.charts
  have := twoChartAtlas.manifold
  have := columnAtlas.manifold
  have := C.atlas.manifold
  let f : fillingTwoChartDomain W → sheetDomain W := fun x => ⟨incidenceComparison.val x.val, x.property⟩
  have hf : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 f :=
    (ComplexManifold.holomorphic_into_open_iff (sheetDomain W) f).2
      ((incidenceComparison.property.1.1 : ContMDiff _ _ 1 _).comp contMDiff_subtype_val)
  have he := (fillingSheetIso W).property.1
  show ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (Subtype.val ∘ (fillingSheetIso W).val ∘ f)
  exact contMDiff_subtype_val.comp ((he.1 : ContMDiff _ _ 1 _).comp hf)

/-- The normal bundle of the transported zero section is `O(-1) ⊕ O(-1)`. -/
def fillingNormalIso {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) :
    {e : SectionNormalTotal C.atlas (transportedSection (fillingTwoChartDomain W) (fillingTwoChartMap W) (fillingTwoChart_zero W)) ≃ₜ TautologicalSum //
      Bihol (transportedNormalAtlas C.atlas (Module.finrank_fin_fun ℂ) (fillingTwoChartDomain W) (fillingTwoChartMap W) (fillingTwoChartMap_embedding W) (fillingTwoChartMap_hol W) (fillingTwoChart_zero W)).charts
        tautologicalSumAtlas.charts e ∧
      ∀ p, (e p).val = (p.1,(transportedNormalMap C.atlas (Module.finrank_fin_fun ℂ) (fillingTwoChartDomain W) (fillingTwoChartMap W) (fillingTwoChartMap_embedding W) (fillingTwoChartMap_hol W) (fillingTwoChart_zero W) p.1 p.2).1.val,
        (transportedNormalMap C.atlas (Module.finrank_fin_fun ℂ) (fillingTwoChartDomain W) (fillingTwoChartMap W) (fillingTwoChartMap_embedding W) (fillingTwoChartMap_hol W) (fillingTwoChart_zero W) p.1 p.2).2.val)} :=
  transportedNormalIso C.atlas (Module.finrank_fin_fun ℂ) (fillingTwoChartDomain W) (fillingTwoChartMap W)
    (fillingTwoChartMap_embedding W) (fillingTwoChartMap_hol W) (fillingTwoChart_zero W)

theorem nativeEdgeBasis_height (i : Fin 3) : nativeTwoConeData.basis i (Fin.last 2) = 1 := by
  obtain ⟨b0, b1, b2⟩ := nativeEdgeBasis_values
  fin_cases i
  · show nativeEdgeBasis 0 2 = 1; rw [b0]; rfl
  · show nativeEdgeBasis 1 2 = 1; rw [b1]; rfl
  · show nativeEdgeBasis 2 2 = 1; rw [b2]; rfl

theorem fillingNeighborhood_height {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (ε : ℝ) (hε : 0 < ε) (hW : closedDisc false ε ⊆ sheetDomain W)
    (x : openDisc false ε) :
    (C.height (fillingNeighborhoodMap W ε hε hW x)).val = nodeHeight (columnProjection x.val) := by
  let := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
  have h1 := C.height_formula (sheetLift W ⟨x.val, openDisc_sub_sheet W ε hW x⟩)
  have h2 := congrFun (toricHeightSquare nativeSmoothFan nativeFanHeightOne nativeTwoConeData nativeEdgeBasis_height)
    (incidenceComparison.val.symm x.val)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at h2
  rw [← h2]
  exact h1

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

/-- The selected cap inside the filling. -/
def selectedCapMap {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc) :
    (comparisonAnalyticCenterData A).Cap → A.attachment.filling.Space :=
  Classical.choose (comparisonAnalyticCenterData_spec A).2.2.2

theorem selectedCapMap_props {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc) :
    IsOpenEmbedding (selectedCapMap A) ∧
    Hol (comparisonAnalyticCenterData A).capAtlas.charts A.attachment.filling.atlas.charts (selectedCapMap A) ∧
    range (selectedCapMap A) = {y | ‖(A.attachment.filling.height y).val‖ < (comparisonAnalyticCenterData A).radius} ∧
    (comparisonAnalyticCenterData A).projection = A.attachment.projection ∘ selectedCapMap A := by
  have h := Classical.choose_spec (comparisonAnalyticCenterData_spec A).2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

/-- The image of the selected cap. -/
def capImage {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc) : TopologicalSpace.Opens A.attachment.filling.Space :=
  ⟨range (selectedCapMap A),(selectedCapMap_props A).1.isOpen_range⟩

/-- The selected cap map onto its image. -/
def selectedCapOnto {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (x : (comparisonAnalyticCenterData A).Cap) : capImage A :=
  ⟨selectedCapMap A x, x, rfl⟩

/-- The selected cap is biholomorphic onto its image. -/
def selectedCapIso {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc) :
    letI := A.attachment.filling.atlas.charts
    {e : (comparisonAnalyticCenterData A).Cap ≃ₜ capImage A //
      Bihol (comparisonAnalyticCenterData A).capAtlas.charts
        (inferInstance : ChartedSpace (Fin 3 → ℂ) (capImage A)) e ∧
      (∀ x, (e x).val = selectedCapMap A x) ∧
      ∀ y, selectedCapMap A (e.symm y) = y.val} :=
  letI := A.attachment.filling.atlas.charts
  letI := (comparisonAnalyticCenterData A).capAtlas.charts
  haveI := A.attachment.filling.atlas.manifold
  haveI := (comparisonAnalyticCenterData A).capAtlas.manifold
  have hhol : ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, Fin 3 → ℂ) 1 (selectedCapOnto A) :=
    (ComplexManifold.holomorphic_into_open_iff (capImage A) (selectedCapOnto A)).2 (selectedCapMap_props A).2.1
  have hinj : Function.Injective (selectedCapOnto A) := fun x y h =>
    (selectedCapMap_props A).1.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective (selectedCapOnto A) := by
    rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have hdim : Module.finrank ℂ E₃ = Module.finrank ℂ (Fin 3 → ℂ) := by simp
  let D := (isLocalDiffeomorph_of_bijective_mfderiv (selectedCapOnto A) hhol
    (bijective_mfderiv_of_injective hdim _ hhol hinj)).diffeomorphOfBijective ⟨hinj, hsurj⟩
  ⟨D.toHomeomorph, ⟨D.contMDiff, D.symm.contMDiff⟩, fun _ => rfl, fun y => by
    have : selectedCapOnto A (D.symm y) = y := D.apply_symm_apply y
    exact congrArg Subtype.val this⟩

theorem selectedCapMap_equations {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc) :
    range (selectedCapMap A) = {y | ‖(A.attachment.filling.height y).val‖ < (comparisonAnalyticCenterData A).radius} ∧
    (comparisonAnalyticCenterData A).projection = A.attachment.projection ∘ selectedCapMap A :=
  ⟨(selectedCapMap_props A).2.2.1, (selectedCapMap_props A).2.2.2⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

theorem sheet_height {c : ℂ} {hc : AdmissibleConstant c} {C : C5CorrectedFilling c hc}
    (W : FillingSheet c hc C) (x : sheetDomain W) :
    (C.height ((fillingSheetIso W).val x).val).val = nodeHeight (columnProjection x.val) := by
  let := nativeFilledToricAction c hc C.radius (le_of_lt C.smaller)
  have h1 := C.height_formula (sheetLift W x)
  have h2 := congrFun (toricHeightSquare nativeSmoothFan nativeFanHeightOne nativeTwoConeData nativeEdgeBasis_height)
    (incidenceComparison.val.symm x.val)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at h2
  rw [← h2]
  exact h1

/-- The part of the sheet domain mapped into the cap. -/
def capSheetDomain {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) : TopologicalSpace.Opens ColumnIncidence :=
  ⟨{x | ∃ hx : x ∈ sheetDomain W, ((fillingSheetIso W).val ⟨x,hx⟩).val ∈ capImage A},by
    have : {x | ∃ hx : x ∈ sheetDomain W, ((fillingSheetIso W).val ⟨x,hx⟩).val ∈ capImage A} =
        Subtype.val '' ((fun x : sheetDomain W => ((fillingSheetIso W).val x).val) ⁻¹' (capImage A : Set _)) := by
      ext x
      constructor
      · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    rw [this]
    exact (sheetDomain W).isOpen.isOpenMap_subtype_val _ ((capImage A).isOpen.preimage
      (continuous_subtype_val.comp (fillingSheetIso W).val.continuous))⟩

theorem columnZero_mem_capSheetDomain {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (l : Line) : columnZero l ∈ capSheetDomain A W := by
  refine ⟨columnZero_mem_sheetDomain W l, ?_⟩
  show _ ∈ range (selectedCapMap A)
  rw [(selectedCapMap_props A).2.2.1]
  show ‖(A.attachment.filling.height _).val‖ < _
  rw [sheet_height]
  simp [nodeHeight, columnProjection, columnZero, (comparisonAnalyticCenterData A).positive]

/-- A radius of a closed disc bundle mapped into the cap. -/
def capSheetRadius {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (ε : ℝ) (hε : 0 < ε)
    (_hW : closedDisc false ε ⊆ sheetDomain W) :
    {ε' : ℝ // 0 < ε' ∧ ε' < ε ∧ closedDisc false ε' ⊆ capSheetDomain A W} := by
  have hz : (fun x : ColumnIncidence => (columnProjection x).val) ⁻¹' {0} ⊆ (capSheetDomain A W : Set ColumnIncidence) := by
    intro x hx
    have h0 : x.val.1.val = 0 := hx
    have : x = columnZero x.val.2 := Subtype.ext (Prod.ext (Subtype.ext h0) rfl)
    rw [this]; exact columnZero_mem_capSheetDomain A W _
  have hex := exists_closedBall_preimage_subset _ columnProjection_matrix_proper _ (capSheetDomain A W).isOpen hz
  refine ⟨min hex.choose (ε / 2), lt_min hex.choose_spec.1 (half_pos hε),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε), fun x hx => hex.choose_spec.2 ?_⟩
  show (columnProjection x).val ∈ Metric.closedBall (0 : Mat) hex.choose
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_trans (show incidenceNorm false x ≤ _ from hx) (min_le_left _ _)

theorem capSheet_mem {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (x : capSheetDomain A W) : x.val ∈ sheetDomain W := by
  obtain ⟨h, _⟩ := x.property; exact h

theorem capSheet_mem_image {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (x : capSheetDomain A W) :
    ((fillingSheetIso W).val ⟨x.val, capSheet_mem A W x⟩).val ∈ capImage A := by
  obtain ⟨_, h⟩ := x.property; exact h

/-- The cap sheet map into the selected cap. -/
def capSheetMap {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (x : capSheetDomain A W) : (comparisonAnalyticCenterData A).Cap :=
  (selectedCapIso A).val.symm ⟨((fillingSheetIso W).val ⟨x.val,capSheet_mem A W x⟩).val,capSheet_mem_image A W x⟩

theorem capSheetMap_spec {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) :
    letI := columnAtlas.charts
    IsOpenEmbedding (capSheetMap A W) ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (capSheetDomain A W))
      (comparisonAnalyticCenterData A).capAtlas.charts (capSheetMap A W) := by
  let := columnAtlas.charts
  let := A.attachment.filling.atlas.charts
  let := (comparisonAnalyticCenterData A).capAtlas.charts
  have := columnAtlas.manifold
  have := A.attachment.filling.atlas.manifold
  let f : capSheetDomain A W → sheetDomain W := fun x => ⟨x.val, capSheet_mem A W x⟩
  have hf : IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_comp _ (sheetDomain W).isOpen.isOpenEmbedding_subtypeVal
      (capSheetDomain A W).isOpen.isOpenEmbedding_subtypeVal
  have hfh : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 f :=
    (ComplexManifold.holomorphic_into_open_iff (sheetDomain W) f).2 contMDiff_subtype_val
  let g : capSheetDomain A W → capImage A := fun x =>
    ⟨((fillingSheetIso W).val (f x)).val, capSheet_mem_image A W x⟩
  have hg : IsOpenEmbedding g := by
    refine Topology.IsOpenEmbedding.of_comp _ (capImage A).isOpen.isOpenEmbedding_subtypeVal ?_
    exact ((fillingImage W).isOpen.isOpenEmbedding_subtypeVal.comp (fillingSheetIso W).val.isOpenEmbedding).comp hf
  have h2 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun x => ((fillingSheetIso W).val (f x)).val) :=
    contMDiff_subtype_val.comp (((fillingSheetIso W).property.1.1 : ContMDiff _ _ 1 _).comp hfh)
  have hgh : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 g :=
    (ComplexManifold.holomorphic_into_open_iff (capImage A) g).2 h2
  refine ⟨(selectedCapIso A).val.symm.isOpenEmbedding.comp hg, ?_⟩
  exact ((selectedCapIso A).property.1.2 : ContMDiff _ _ 1 _).comp hgh

/-- The open disc bundle mapped into the cap. -/
def capNeighborhoodMap {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (ε : ℝ) (_hε : 0 < ε)
    (hW : closedDisc false ε ⊆ capSheetDomain A W) : openDisc false ε → (comparisonAnalyticCenterData A).Cap :=
  fun x => capSheetMap A W ⟨x.val,hW (show incidenceNorm false x.val ≤ ε from le_of_lt x.property)⟩

theorem selectedRestrictionSquare {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (x : capSheetDomain A W) :
    selectedCapMap A (capSheetMap A W x) = ((fillingSheetIso W).val ⟨x.val,capSheet_mem A W x⟩).val :=
  (selectedCapIso A).property.2.2 _

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

/-- The fixed carrier with the complex structure of local analytic data. -/
def fixedCarrierAtlas (D : AnalyticCenterData) : Atlas E₃ (_root_.Center.Native.closedCenter.Space 0) := ⟨D.atlas,D.manifold⟩

/-- The cap sheet map into the fixed carrier. -/
def nativeSheetMap {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) : capSheetDomain A W → _root_.Center.Native.closedCenter.Space 0 :=
  (comparisonAnalyticCenterData A).beta ∘ capSheetMap A W

theorem nativeSheetMap_spec {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) :
    letI := columnAtlas.charts
    IsOpenEmbedding (nativeSheetMap A W) ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (capSheetDomain A W))
      (comparisonAnalyticCenterData A).atlas (nativeSheetMap A W) := by
  let := columnAtlas.charts
  let := (comparisonAnalyticCenterData A).capAtlas.charts
  let := (comparisonAnalyticCenterData A).openAtlas.charts
  let := (comparisonAnalyticCenterData A).atlas
  have h := capSheetMap_spec A W
  refine ⟨(comparisonAnalyticCenterData A).parameterizations.2.1.comp h.1, ?_⟩
  have hb : ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 (comparisonAnalyticCenterData A).beta :=
    (comparisonAnalyticCenterData A).localDiffeomorph.2.contMDiff
  exact hb.comp (h.2 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, E₃) 1 (capSheetMap A W))

theorem openDisc_sub_capSheet {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (ε : ℝ) (hW : closedDisc false ε ⊆ capSheetDomain A W)
    (x : openDisc false ε) : x.val ∈ capSheetDomain A W :=
  hW (show incidenceNorm false x.val ≤ ε from le_of_lt x.property)

/-- The open disc bundle mapped into the fixed carrier. -/
def nativeNeighborhoodMap {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (ε : ℝ) (_hε : 0 < ε)
    (hW : closedDisc false ε ⊆ capSheetDomain A W) : openDisc false ε → _root_.Center.Native.closedCenter.Space 0 :=
  fun x => nativeSheetMap A W ⟨x.val,openDisc_sub_capSheet A W ε hW x⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

theorem nativeClosedImage_compact {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (ε r : ℝ) (_hε : 0 < ε) (hr : 0 < r) (hrε : r ≤ ε)
    (hW : closedDisc false ε ⊆ capSheetDomain A W) :
    IsCompact (nativeSheetMap A W '' {x | incidenceNorm false x.val ≤ r}) := by
  have hsub : closedDisc false r ⊆ capSheetDomain A W :=
    fun x hx => hW (le_trans (show incidenceNorm false x ≤ r from hx) hrε)
  let := columnAtlas.charts
  have hcont : Continuous (nativeSheetMap A W) := (nativeSheetMap_spec A W).1.continuous
  let F : closedDisc false r → _root_.Center.Native.closedCenter.Space 0 :=
    fun x => nativeSheetMap A W ⟨x.val, hsub x.property⟩
  have hF : Continuous F := hcont.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hK : IsCompact (univ : Set (closedDisc false r)) :=
    isCompact_iff_isCompact_univ.1 (closedDisc_compact false r hr)
  convert hK.image hF using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, hx⟩, mem_univ _, rfl⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨⟨x.val, hsub x.property⟩, x.property, rfl⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

theorem nativeProjectionSquare {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (x : capSheetDomain A W) :
    (comparisonAnalyticCenterData A).centerProjection (nativeSheetMap A W x) =
      A.attachment.projection (((fillingSheetIso W).val ⟨x.val,capSheet_mem A W x⟩).val) ∧
    (A.attachment.filling.height (((fillingSheetIso W).val ⟨x.val,capSheet_mem A W x⟩).val)).val = nodeHeight (columnProjection x.val) := by
  refine ⟨?_, sheet_height W _⟩
  have h1 := congrFun (comparisonAnalyticCenterData A).projection_equations.2 (capSheetMap A W x)
  refine h1.trans ?_
  rw [(selectedCapMap_props A).2.2.2, Function.comp_apply, selectedRestrictionSquare]

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

/-- The marked holomorphic coordinate of the compact base at the cusp. -/
def markedCuspCoordinate : OpenPartialHomeomorph _root_.Center.Native.CompactBase ℂ :=
  Classical.choose compactBase_compatibility.2.2

theorem markedCuspCoordinate_spec :
    _root_.Center.Native.cuspPoint ∈ markedCuspCoordinate.source ∧
      markedCuspCoordinate _root_.Center.Native.cuspPoint = 0 ∧
      ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (cuspParameter z).im →
        (_root_.Center.Native.baseMk z : _root_.Center.Native.CompactBase) ∈ markedCuspCoordinate.source ∧
        markedCuspCoordinate (_root_.Center.Native.baseMk z) = cuspExponential z := by
  obtain ⟨h1, h2, -, -, h3⟩ := Classical.choose_spec compactBase_compatibility.2.2
  exact ⟨h1, h2, h3⟩

/-- Near the divisor, the marked cusp coordinate of the projection of an attachment is the
filling height. -/
theorem markedCuspCoordinate_projection {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ‖(A.filling.height y).val‖ < ρ →
      A.projection y ∈ markedCuspCoordinate.source ∧
      markedCuspCoordinate (A.projection y) = (A.filling.height y).val := by
  obtain ⟨hs0, hq0, Y, hY⟩ := markedCuspCoordinate_spec
  refine ⟨Real.exp (-2 * Real.pi * Y), Real.exp_pos _, fun y hy => ?_⟩
  by_cases h0 : (A.filling.height y).val = 0
  · rw [A.projection_zero y h0, h0]
    exact ⟨hs0, hq0⟩
  have key : ∀ w : nativeEndOpen A.radius,
      ‖(A.filling.height (A.map w).val).val‖ < Real.exp (-2 * Real.pi * Y) →
      A.projection (A.map w).val ∈ markedCuspCoordinate.source ∧
      markedCuspCoordinate (A.projection (A.map w).val) = (A.filling.height (A.map w).val).val := by
    intro w hw
    obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ A.positive w
    have hw' : w = ⟨_root_.Center.Native.openCenterMk (z, x),
        nativeEndOpen_mk_mem A.radius A.positive A.less_one z x hz⟩ := Subtype.ext hzx.symm
    subst hw'
    have hh : (A.filling.height (A.map ⟨_root_.Center.Native.openCenterMk (z, x),
        nativeEndOpen_mk_mem A.radius A.positive A.less_one z x hz⟩).val).val = cuspExponential z := by
      rw [← A.filling.punctured_over_disc, A.exponential z x hz]
      rfl
    rw [hh] at hw ⊢
    have him : Y < (cuspParameter z).im := by
      rw [cuspExponential, Complex.norm_exp] at hw
      have he : (2 * Real.pi * Complex.I * cuspParameter z).re = -2 * Real.pi * (cuspParameter z).im := by
        simp
      rw [he, Real.exp_lt_exp] at hw
      nlinarith [Real.pi_pos]
    rw [← A.over_base]
    exact hY z him
  have hm := A.map.apply_symm_apply ⟨y, h0⟩
  have := key (A.map.symm ⟨y, h0⟩) (by rw [hm]; exact hy)
  rw [hm] at this
  exact this

/-- A radius of a closed disc bundle on which the marked cusp coordinate of the center projection
is the node height. -/
def nativeChartRadius {c : ℂ} {hc : AdmissibleConstant c} (A : NativeFilledComparison c hc)
    (W : FillingSheet c hc A.attachment.filling) (ε : ℝ) (hε : 0 < ε)
    (_hW : closedDisc false ε ⊆ capSheetDomain A W) :
    {r : ℝ // 0 < r ∧ r < ε ∧
      (∀ x : capSheetDomain A W, incidenceNorm false x.val ≤ r →
        (comparisonAnalyticCenterData A).centerProjection (nativeSheetMap A W x) ∈ markedCuspCoordinate.source ∧
        markedCuspCoordinate ((comparisonAnalyticCenterData A).centerProjection (nativeSheetMap A W x)) = nodeHeight (columnProjection x.val)) ∧
      ∀ A : nodeBall r, nodeHeight A.val ∈ markedCuspCoordinate.target} := by
  have hex : ∃ r : ℝ, 0 < r ∧ r < ε ∧
      (∀ x : capSheetDomain A W, incidenceNorm false x.val ≤ r →
        (comparisonAnalyticCenterData A).centerProjection (nativeSheetMap A W x) ∈ markedCuspCoordinate.source ∧
        markedCuspCoordinate ((comparisonAnalyticCenterData A).centerProjection (nativeSheetMap A W x)) = nodeHeight (columnProjection x.val)) ∧
      ∀ A : nodeBall r, nodeHeight A.val ∈ markedCuspCoordinate.target := by
    obtain ⟨hs0, hq0, -⟩ := markedCuspCoordinate_spec
    obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := markedCuspCoordinate_projection A.attachment
    obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 markedCuspCoordinate.open_target 0
      (by rw [← hq0]; exact markedCuspCoordinate.map_source hs0)
    have hcont : Continuous (fun M : Mat => M 0 0 * M 1 1) := by fun_prop
    obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (min ρ₀ ρ₁) (lt_min hρ₀ hρ₁)
    have hsmall : ∀ M : Node, ‖M.val‖ < r₀ → ‖nodeHeight M‖ < min ρ₀ ρ₁ := by
      intro M hM
      have := hr₀' (x := M.val) (by rw [dist_zero_right]; exact hM)
      simpa [nodeHeight] using this
    refine ⟨min (r₀ / 2) (ε / 2), lt_min (half_pos hr₀) (half_pos hε),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε), fun x hx => ?_, fun B => ?_⟩
    · have hn : ‖(columnProjection x.val).val‖ < r₀ :=
        lt_of_le_of_lt (le_trans (show incidenceNorm false x.val ≤ _ from hx) (min_le_left _ _))
          (half_lt_self hr₀)
      have hsq := nativeProjectionSquare A W x
      rw [hsq.1, ← hsq.2]
      refine hρ₀' _ ?_
      rw [hsq.2]
      exact lt_of_lt_of_le (hsmall _ hn) (min_le_left _ _)
    · have hn : ‖B.val.val‖ < r₀ :=
        lt_of_lt_of_le B.property (le_trans (min_le_left _ _) (half_le_self hr₀.le))
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le (hsmall _ hn) (min_le_right _ _)
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

end Center.Native.Complex.ConifoldEdge

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold FixedCarrier CuspFilling
attribute [local instance] C5CorrectedFilling.topology

/-- The comparison at the selected parameter. -/
def selectedComparison := initialComparison selectedParameter selectedParameter_admissible

/-- The filling sheet of the selected comparison. -/
def selectedSheet : FillingSheet selectedParameter selectedParameter_admissible selectedComparison.attachment.filling :=
  fillingSheet _ _ _

/-- A radius of a closed disc bundle mapped into the selected cap. -/
def selectedCapRadius : {ε : ℝ // 0 < ε ∧ closedDisc false ε ⊆ capSheetDomain selectedComparison selectedSheet} :=
  let r := sheetRadius selectedSheet
  let s := capSheetRadius selectedComparison selectedSheet r.val r.property.1 r.property.2
  ⟨s.val,s.property.1,s.property.2.2⟩

/-- The radius of the native conifold neighbourhood. -/
def selectedRadius : {ε : ℝ // 0 < ε ∧ closedDisc false ε ⊆ capSheetDomain selectedComparison selectedSheet} :=
  let r := nativeChartRadius selectedComparison selectedSheet selectedCapRadius.val selectedCapRadius.property.1 selectedCapRadius.property.2
  ⟨r.val,r.property.1,fun x hx => selectedCapRadius.property.2
    (le_trans (show incidenceNorm false x ≤ r.val from hx) r.property.2.1.le)⟩

theorem selectedRadius_inclusion :
    IsOpenEmbedding (fun x : openDisc false selectedRadius.val => (⟨x.val, openDisc_sub_capSheet selectedComparison
      selectedSheet selectedRadius.val selectedRadius.property.2 x⟩ : capSheetDomain selectedComparison selectedSheet)) :=
  Topology.IsOpenEmbedding.of_comp _ (capSheetDomain selectedComparison selectedSheet).isOpen.isOpenEmbedding_subtypeVal
    (openDisc false selectedRadius.val).isOpen.isOpenEmbedding_subtypeVal

theorem selectedRadius_inclusion_hol :
    Hol (openDiscAtlas false selectedRadius.val).charts
      (letI := columnAtlas.charts; (inferInstance : ChartedSpace (Fin 3 → ℂ) (capSheetDomain selectedComparison selectedSheet)))
      (fun x : openDisc false selectedRadius.val => (⟨x.val, openDisc_sub_capSheet selectedComparison
        selectedSheet selectedRadius.val selectedRadius.property.2 x⟩ : capSheetDomain selectedComparison selectedSheet)) := by
  let := columnAtlas.charts
  have := columnAtlas.manifold
  exact (ComplexManifold.holomorphic_into_open_iff _ _).2 contMDiff_subtype_val

/-- The native conifold neighbourhood of the fixed carrier. -/
def nativeNeighborhood : Neighborhood E₃ (_root_.Center.Native.closedCenter.Space 0) where
  atlas := fixedCarrierAtlas selectedAnalyticCenterData
  dimension := by simp
  radius := selectedRadius.val
  positive := selectedRadius.property.1
  j := nativeNeighborhoodMap selectedComparison selectedSheet selectedRadius.val selectedRadius.property.1 selectedRadius.property.2
  embedding := (nativeSheetMap_spec selectedComparison selectedSheet).1.comp selectedRadius_inclusion
  holomorphic := hol_comp _ _ _ selectedRadius_inclusion_hol (nativeSheetMap_spec selectedComparison selectedSheet).2

/-- The native embedded curve. -/
def nativeCurve : Line → _root_.Center.Native.closedCenter.Space 0 := nativeNeighborhood.section

theorem nativeCurve_spec : IsEmbedding nativeCurve ∧ IsCompact (range nativeCurve) ∧
    Hol (inferInstance : ChartedSpace ℂ Line) selectedAnalyticCenterData.atlas nativeCurve ∧
    ∀ l, nativeCurve l = nativeNeighborhood.j ⟨columnZero l,columnZero_mem_openDisc nativeNeighborhood.positive l⟩ := by
  have hz : Continuous (fun l : Line => (⟨columnZero l, columnZero_mem_openDisc nativeNeighborhood.positive l⟩ :
      openDisc false nativeNeighborhood.radius)) :=
    (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _).subtype_mk _
  have hc : Continuous nativeCurve := nativeNeighborhood.embedding.continuous.comp hz
  have hinj : Injective nativeCurve := fun l l' h => by
    have := nativeNeighborhood.embedding.injective h
    exact congrArg (fun x : openDisc false nativeNeighborhood.radius => x.val.val.2) this
  refine ⟨(hc.isClosedEmbedding hinj).isEmbedding, isCompact_range hc, ?_, fun _ => rfl⟩
  have h1 : Hol (inferInstance : ChartedSpace ℂ Line) (openDiscAtlas false nativeNeighborhood.radius).charts
      (fun l : Line => (⟨columnZero l, columnZero_mem_openDisc nativeNeighborhood.positive l⟩ :
        openDisc false nativeNeighborhood.radius)) := by
    let := columnAtlas.charts
    have := columnAtlas.manifold
    exact (ComplexManifold.holomorphic_into_open_iff _ _).2 columnZero_holomorphic.1
  exact hol_comp _ _ _ (g := nativeNeighborhood.j) h1 nativeNeighborhood.holomorphic


/-- The domain of the normal map in the two-chart model. -/
def nativeNormalDomain : TopologicalSpace.Opens TwoChartSpace :=
  ⟨incidenceComparison.val ⁻¹' (openDisc false nativeNeighborhood.radius : Set ColumnIncidence),
    (openDisc false nativeNeighborhood.radius).isOpen.preimage incidenceComparison.val.continuous⟩

/-- The normal map of the native curve from the two-chart model. -/
def nativeNormalMap (x : nativeNormalDomain) : _root_.Center.Native.closedCenter.Space 0 :=
  nativeNeighborhood.j ⟨incidenceComparison.val x.val,x.property⟩

theorem nativeNormal_zero : range zeroSection ⊆ nativeNormalDomain := by
  rintro _ ⟨l, rfl⟩
  show incidenceComparison.val (zeroSection l) ∈ openDisc false nativeNeighborhood.radius
  rw [show incidenceComparison.val (zeroSection l) = columnZero l from congrFun columnZero_holomorphic.2 l]
  exact columnZero_mem_openDisc nativeNeighborhood.positive l

theorem nativeNormal_inclusion :
    IsOpenEmbedding (fun x : nativeNormalDomain => (⟨incidenceComparison.val x.val, x.property⟩ :
      openDisc false nativeNeighborhood.radius)) :=
  Topology.IsOpenEmbedding.of_comp _ (openDisc false nativeNeighborhood.radius).isOpen.isOpenEmbedding_subtypeVal
    (incidenceComparison.val.isOpenEmbedding.comp nativeNormalDomain.isOpen.isOpenEmbedding_subtypeVal)

theorem nativeNormal_embedding : IsOpenEmbedding nativeNormalMap :=
  nativeNeighborhood.embedding.comp nativeNormal_inclusion

theorem nativeNormal_hol :
    Hol (restrictComplexAtlas twoChartAtlas nativeNormalDomain).charts nativeNeighborhood.atlas.charts nativeNormalMap := by
  have h : Hol (restrictComplexAtlas twoChartAtlas nativeNormalDomain).charts
      (openDiscAtlas false nativeNeighborhood.radius).charts
      (fun x : nativeNormalDomain => (⟨incidenceComparison.val x.val, x.property⟩ :
        openDisc false nativeNeighborhood.radius)) := by
    let := twoChartAtlas.charts
    have := twoChartAtlas.manifold
    let := columnAtlas.charts
    have := columnAtlas.manifold
    exact (ComplexManifold.holomorphic_into_open_iff _ _).2
      ((incidenceComparison.property.1.1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 incidenceComparison.val).comp
        contMDiff_subtype_val)
  exact hol_comp _ _ _ (g := nativeNeighborhood.j) h nativeNeighborhood.holomorphic

theorem nativeNormalSection : transportedSection nativeNormalDomain nativeNormalMap nativeNormal_zero = nativeCurve := by
  funext l
  show nativeNeighborhood.j _ = nativeNeighborhood.j _
  congr 1
  exact Subtype.ext (congrFun columnZero_holomorphic.2 l)

/-- The normal bundle of the native curve is the sum of two tautological bundles. -/
def nativeNormalIso :
    {e : SectionNormalTotal nativeNeighborhood.atlas (transportedSection nativeNormalDomain nativeNormalMap nativeNormal_zero) ≃ₜ TautologicalSum //
      Bihol (transportedNormalAtlas nativeNeighborhood.atlas nativeNeighborhood.dimension nativeNormalDomain nativeNormalMap
        nativeNormal_embedding nativeNormal_hol nativeNormal_zero).charts
        tautologicalSumAtlas.charts e ∧
      ∀ p, (e p).val = (p.1,(transportedNormalMap nativeNeighborhood.atlas nativeNeighborhood.dimension nativeNormalDomain
        nativeNormalMap nativeNormal_embedding nativeNormal_hol nativeNormal_zero p.1 p.2).1.val,
        (transportedNormalMap nativeNeighborhood.atlas nativeNeighborhood.dimension nativeNormalDomain nativeNormalMap
          nativeNormal_embedding nativeNormal_hol nativeNormal_zero p.1 p.2).2.val)} :=
  transportedNormalIso nativeNeighborhood.atlas nativeNeighborhood.dimension nativeNormalDomain nativeNormalMap
    nativeNormal_embedding nativeNormal_hol nativeNormal_zero

/-- The native contracted space. -/
abbrev NativeCollapse := Collapse nativeNeighborhood

/-- The native contraction. -/
def nativeCollapse : _root_.Center.Native.closedCenter.Space 0 → NativeCollapse := collapse nativeNeighborhood

/-- The native contracted space with its reduced structure. -/
def nativeCollapseEvaluated := collapseEvaluated nativeNeighborhood

/-- The native contraction as a holomorphic map. -/
def nativeCollapseHolomorphic : ReducedAnalytic.EvaluatedMap (ReducedAnalytic.manifoldEvaluated nativeNeighborhood.atlas)
    nativeCollapseEvaluated := collapseHolomorphic nativeNeighborhood

theorem nativeCollapse_spec : IsProperMap nativeCollapse ∧ Surjective nativeCollapse ∧
    ReducedAnalytic.IsReducedAnalytic nativeCollapseEvaluated ∧
    ReducedAnalytic.singularLocus nativeCollapseEvaluated = {collapsedPoint nativeNeighborhood} ∧
    (∀ x, nativeCollapseHolomorphic.map.base x = nativeCollapse x) ∧
    ∀ x : openDisc false nativeNeighborhood.radius,
      (collapseNodeChart nativeNeighborhood ⟨nativeCollapse (nativeNeighborhood.j x),nativeNeighborhood.j x,⟨x,rfl⟩,rfl⟩).val =
        columnProjection x.val :=
  ⟨collapse_proper nativeNeighborhood, collapse_surjective nativeNeighborhood,
    collapse_reducedAnalytic nativeNeighborhood, collapse_singular nativeNeighborhood, fun _ => rfl,
    collapseNodeChart_value nativeNeighborhood⟩


/-- The radii `ε/4 < ε/2 < 3ε/4` of the native neighbourhood. -/
def nativeRadii : Radii nativeNeighborhood.radius where
  a := nativeNeighborhood.radius/4
  r := nativeNeighborhood.radius/2
  b := 3*nativeNeighborhood.radius/4
  positive := by have := nativeNeighborhood.positive; linarith
  a_r := by have := nativeNeighborhood.positive; linarith
  r_b := by have := nativeNeighborhood.positive; linarith
  b_ε := by have := nativeNeighborhood.positive; linarith

/-- The fixed carrier as the annular exterior glued to the disc bundle. -/
def nativeOriginalReconstruction : AnnularFilling false nativeNeighborhood nativeRadii ≃ₜ
    _root_.Center.Native.closedCenter.Space 0 :=
  originalReconstruction nativeNeighborhood nativeRadii

theorem nativeOriginalReconstruction_spec :
    Bihol (originalAnnularAtlas nativeNeighborhood nativeRadii).charts nativeNeighborhood.atlas.charts nativeOriginalReconstruction ∧
    (∀ x, nativeOriginalReconstruction (annularInl false nativeNeighborhood nativeRadii x) = x.val) ∧
    ∀ y, nativeOriginalReconstruction (annularInr false nativeNeighborhood nativeRadii y) =
      nativeNeighborhood.j ⟨y.val,openDisc_b_le nativeNeighborhood nativeRadii y.property⟩ :=
  ⟨(originalReconstruction_spec nativeNeighborhood nativeRadii).1, fun _ => rfl, fun _ => rfl⟩

/-- The native contracted space as the node gluing. -/
def nativeTargetReconstruction : ReducedAnalytic.EvaluatedIso (annularNodeEvaluated nativeNeighborhood nativeRadii)
    nativeCollapseEvaluated :=
  nodeReconstructionIso nativeNeighborhood nativeRadii

theorem nativeTargetReconstruction_spec :
    (∀ x, nativeTargetReconstruction.iso.hom.base (annularNodeInl nativeNeighborhood nativeRadii x) = nativeCollapse x.val) ∧
    ∀ A, nativeTargetReconstruction.iso.hom.base (annularNodeInr nativeNeighborhood nativeRadii A) =
      ((collapseNodeChart nativeNeighborhood).symm ⟨A.val,nodeBall_b_le nativeNeighborhood nativeRadii A.property⟩).val :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The native flop. -/
abbrev NativeOpposite := AnnularFilling true nativeNeighborhood nativeRadii

/-- The native flop over the contracted space. -/
def nativeOppositeCollapse : NativeOpposite → NativeCollapse := annularOppositeCollapse nativeNeighborhood nativeRadii

theorem continuous_nativeOppositeCollapse : Continuous nativeOppositeCollapse :=
  (continuous_oppositeCollapse nativeNeighborhood).comp (oppositeReconstruction nativeNeighborhood nativeRadii).continuous

theorem nativeOpposite_pullback_hol (V : TopologicalSpace.Opens NativeCollapse) (s : collapseSectionRing nativeNeighborhood V)
    (Q : TopologicalSpace.Opens NativeOpposite) (hQ : ∀ z ∈ Q, nativeOppositeCollapse z ∈ V) :
    letI := (oppositeAnnularAtlas nativeNeighborhood nativeRadii).charts
    ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, ℂ) 1
      (fun z : Q => collapseSectionValue nativeNeighborhood V s ⟨nativeOppositeCollapse z.val, hQ z.val z.property⟩) := by
  let K := nativeNeighborhood
  let H := oppositeReconstruction K nativeRadii
  let W : TopologicalSpace.Opens (Opposite K) := ⟨oppositeCollapse K ⁻¹' (V : Set (Collapse K)),
    V.isOpen.preimage (continuous_oppositeCollapse K)⟩
  have h1 := oppositeCollapse_pullback_hol K V s W fun z hz => hz
  let φ : Q → W := fun z => ⟨H z.val, hQ z.val z.property⟩
  let := (oppositeAnnularAtlas K nativeRadii).charts
  have := (oppositeAnnularAtlas K nativeRadii).manifold
  let := (oppositeAtlas K).charts
  have := (oppositeAtlas K).manifold
  have hφ : ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 φ :=
    (ComplexManifold.holomorphic_into_open_iff _ _).2
      (((oppositeReconstruction_bihol K nativeRadii).1 : ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 H).comp contMDiff_subtype_val)
  exact h1.comp hφ

/-- The native flop over the contracted space, as a holomorphic map. -/
def nativeOppositeHolomorphic : ReducedAnalytic.EvaluatedMap
    (ReducedAnalytic.manifoldEvaluated (oppositeAnnularAtlas nativeNeighborhood nativeRadii)) nativeCollapseEvaluated :=
  ReducedAnalytic.EvaluatedMap.ofModels (ReducedAnalytic.manifoldModel (oppositeAnnularAtlas nativeNeighborhood nativeRadii))
    (collapseModel nativeNeighborhood)
    (TopCat.ofHom ⟨nativeOppositeCollapse, continuous_nativeOppositeCollapse⟩)
    (fun V s => ⟨⟨fun z => collapseSectionValue nativeNeighborhood V s ⟨nativeOppositeCollapse z.val, z.property⟩, by
        let := (oppositeAnnularAtlas nativeNeighborhood nativeRadii).charts
        have := (oppositeAnnularAtlas nativeNeighborhood nativeRadii).manifold
        exact ReducedAnalytic.contMDiff_infty_of_one (nativeOpposite_pullback_hol V s _ fun z hz => hz)⟩, rfl⟩)
    (fun y a ha => (collapseEvaluation_isUnit nativeNeighborhood y a).2 ha)

theorem nativeOpposite_spec : CompactSpace NativeOpposite ∧ IsProperMap nativeOppositeCollapse ∧
    (∀ x, nativeOppositeHolomorphic.map.base x = nativeOppositeCollapse x) ∧
    (∀ x, nativeOppositeCollapse (annularInl true nativeNeighborhood nativeRadii x) = nativeCollapse x.val) ∧
    ∀ y, nativeOppositeCollapse (annularInr true nativeNeighborhood nativeRadii y) =
      ((collapseNodeChart nativeNeighborhood).symm ⟨rowProjection y.val,
        show incidenceNorm true y.val < nativeNeighborhood.radius from lt_trans y.property nativeRadii.b_ε⟩).val := by
  have h := oppositeReconstruction_spec nativeNeighborhood nativeRadii
  exact ⟨h.2.2.2.2.2.2 inferInstance, h.2.2.2.2.2.1, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem markedCuspCoordinate_holOn :
    HolOn markedCompactBaseAtlas.charts complexCharts markedCuspCoordinate markedCuspCoordinate.source ∧
    HolOn complexCharts markedCompactBaseAtlas.charts markedCuspCoordinate.symm markedCuspCoordinate.target := by
  obtain ⟨-, -, h1, h2, -⟩ := Classical.choose_spec compactBase_compatibility.2.2
  exact ⟨h1, h2⟩

theorem markedCuspCoordinate_bihol :
    Bihol (restrictComplexAtlas markedCompactBaseAtlas ⟨markedCuspCoordinate.source,markedCuspCoordinate.open_source⟩).charts
      (inferInstance : ChartedSpace ℂ (⟨markedCuspCoordinate.target,markedCuspCoordinate.open_target⟩ : TopologicalSpace.Opens ℂ))
      markedCuspCoordinate.toHomeomorphSourceTarget := by
  let := markedCompactBaseAtlas.charts
  have := markedCompactBaseAtlas.manifold
  have h := markedCuspCoordinate_holOn
  let S : TopologicalSpace.Opens _root_.Center.Native.CompactBase := ⟨markedCuspCoordinate.source,markedCuspCoordinate.open_source⟩
  let T : TopologicalSpace.Opens ℂ := ⟨markedCuspCoordinate.target,markedCuspCoordinate.open_target⟩
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun x : S => markedCuspCoordinate x) :=
    (ComplexManifold.holomorphic_on_open_iff S _).1 h.1
  have h2 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun y : T => markedCuspCoordinate.symm y) :=
    (ComplexManifold.holomorphic_on_open_iff T _).1 h.2
  exact ⟨(ComplexManifold.holomorphic_into_open_iff T _).2 h1, (ComplexManifold.holomorphic_into_open_iff S _).2 h2⟩

theorem selected_baseAtlas : selectedAnalyticCenterData.baseAtlas = markedCompactBaseAtlas :=
  (constructedAnalyticCenterData_atlases selectedParameter selectedParameter_admissible).2

theorem selected_projection_hol :
    Hol nativeNeighborhood.atlas.charts markedCompactBaseAtlas.charts selectedAnalyticCenterData.centerProjection := by
  unfold Hol
  rw [← selected_baseAtlas]
  exact selectedAnalyticCenterData.projection_holomorphic

/-- The marked base of the native neighbourhood. -/
def nativeBaseData : BaseData nativeNeighborhood ℂ _root_.Center.Native.CompactBase where
  atlas := markedCompactBaseAtlas
  domain := ⟨markedCuspCoordinate.source,markedCuspCoordinate.open_source⟩
  range := ⟨markedCuspCoordinate.target,markedCuspCoordinate.open_target⟩
  q := markedCuspCoordinate.toHomeomorphSourceTarget
  biholomorphic := markedCuspCoordinate_bihol
  p := selectedAnalyticCenterData.centerProjection
  holomorphic := selected_projection_hol
  heightRange := (nativeChartRadius selectedComparison selectedSheet selectedCapRadius.val selectedCapRadius.property.1
    selectedCapRadius.property.2).property.2.2.2
  localValue := fun x => by
    have h := (nativeChartRadius selectedComparison selectedSheet selectedCapRadius.val selectedCapRadius.property.1
      selectedCapRadius.property.2).property.2.2.1 ⟨x.val, openDisc_sub_capSheet selectedComparison selectedSheet
        selectedRadius.val selectedRadius.property.2 x⟩ (le_of_lt x.property)
    exact ⟨h.1, h.2⟩

/-- The native contracted space over the marked base. -/
def nativeCollapsedBase := collapsedBase nativeNeighborhood nativeBaseData

/-- The native flop over the marked base. -/
def nativeOppositeBase : NativeOpposite → _root_.Center.Native.CompactBase :=
  annularOppositeBase nativeNeighborhood nativeRadii nativeBaseData

theorem nativeBase_square : nativeCollapsedBase.map.base ∘ nativeCollapse = selectedAnalyticCenterData.centerProjection ∧
    nativeOppositeBase = nativeCollapsedBase.map.base ∘ nativeOppositeCollapse ∧
    Hol (oppositeAnnularAtlas nativeNeighborhood nativeRadii).charts markedCompactBaseAtlas.charts nativeOppositeBase :=
  ⟨rfl, rfl, (oppositeBase_spec nativeNeighborhood nativeRadii nativeBaseData).2.1⟩

end Center.Native.Complex.ConifoldEdge
