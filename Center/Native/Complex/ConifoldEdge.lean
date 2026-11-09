/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.CompactOrbitSheet
import Lib.Geometry.Complex.Toric.OrbitStrata
import Center.Native.Complex.NativeRealization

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
(`nativeDiagonal_disjoint`).
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix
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
