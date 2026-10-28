/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Smooth.ClosedCenter
import Center.Native.ClosedCenterData
import Center.Native.DeckGroupCharacter
import Center.Native.Algebra.MappingTorusTranslations
import Lib.Topology.Equivariant.AffineSections
import Lib.Topology.Toric.LogarithmicShear

/-!
# The smooth filling gauge of the native center

Native applications of the smooth filling-gauge library: the cusp nilpotent `N_Λ = M₀ - I` with
`N_Λ(a, b, c, d) = (0, 0, b, -a)`, `N_Λ² = 0` and `ker N_Λ = im N_Λ = ℤ e_w ⊕ ℤ e_δ`, and the full
coinvariants `Λ / (I - M₀) Λ ≅ ℤ²`, `[(a, b, c, d)] ↦ (a, b)`, agreeing with the coordinates of the
mapping-torus translation datum.
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace Center.Native.Algebra.SmoothFillingGauge

open _root_.Center.Native

/-! ### The cusp nilpotent and the full coinvariants -/

/-- The cusp nilpotent `N_Λ = M₀ - I` on the lattice. -/
def latticeNilpotent : Λ →ₗ[ℤ] Λ := Matrix.toLin' (M₀ - 1)

private theorem latticeNilpotent_apply (x : Λ) : latticeNilpotent x = ![0, 0, x 1, -x 0] := by
  rw [latticeNilpotent, Matrix.toLin'_apply, M₀_sub_one_mulVec]

/-- `N_Λ² = 0`, and `ker N_Λ = im N_Λ` is the set of vectors with vanishing first two
coordinates. -/
theorem lattice_kernel_image (x : Λ) :
  latticeNilpotent (latticeNilpotent x) = 0 ∧
  (x ∈ LinearMap.ker latticeNilpotent ↔ x 0 = 0 ∧ x 1 = 0) ∧
  (x ∈ LinearMap.range latticeNilpotent ↔ x 0 = 0 ∧ x 1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [latticeNilpotent_apply, latticeNilpotent_apply]
    funext i; fin_cases i <;> simp
  · rw [LinearMap.mem_ker, latticeNilpotent_apply]
    constructor
    · intro h
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp at h2 h3
      exact ⟨h3, h2⟩
    · rintro ⟨h0, h1⟩
      funext i; fin_cases i <;> simp [h0, h1]
  · rw [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rw [latticeNilpotent_apply]
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨![-x 3, x 2, 0, 0], ?_⟩
      rw [latticeNilpotent_apply]
      funext i; fin_cases i <;> simp [h0, h1]

/-- The integral coinvariants `Λ / (I - M₀) Λ`. -/
abbrev integralCoinvariants := Λ ⧸ LinearMap.range (LinearMap.id - Matrix.toLin' M₀)

private theorem range_eq_ker :
    LinearMap.range (LinearMap.id - Matrix.toLin' M₀) =
      LinearMap.ker ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin 4 => ℤ) 0).prod
        (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 4 => ℤ) 1)) := by
  have hneg : (LinearMap.id - Matrix.toLin' M₀ : Λ →ₗ[ℤ] Λ) = -latticeNilpotent := by
    rw [latticeNilpotent, map_sub, Matrix.toLin'_one, neg_sub]
  ext x
  rw [hneg, LinearMap.range_neg, (lattice_kernel_image x).2.2, LinearMap.mem_ker]
  simp [Prod.ext_iff]

/-- The coordinates `[(a, b, c, d)] ↦ (a, b)` of the integral coinvariants. -/
def integralCoinvariantCoordinates : integralCoinvariants ≃ₗ[ℤ] (ℤ × ℤ) :=
  (Submodule.quotEquivOfEq _ _ range_eq_ker).trans
    (LinearMap.quotKerEquivOfSurjective _ (fun p => ⟨![p.1, p.2, 0, 0], by simp⟩))

/-- The coinvariant coordinates on representatives. -/
theorem integralCoinvariantCoordinates_mk (x : Λ) :
  integralCoinvariantCoordinates (Submodule.Quotient.mk x) = (x 0,x 1) := rfl

open _root_.Center.Native.Algebra.MappingTorusTranslations

/-- The coinvariant coordinates agree with those of the mapping-torus translation datum. -/
theorem coinvariants_native_comparison (x : Λ) :
  coinvariantCoordinates (nativeData.image.mkQ (latticeCoordinates x))=
    integralCoinvariantCoordinates (Submodule.Quotient.mk x) := by
  rw [coinvariantCoordinates_mk, integralCoinvariantCoordinates_mk]

/-! ### The native base, the retained fan and the installed end -/

/-- The triangle of the periodic `A₂` triangulation underlying a maximal cone. -/
def nativeTriangle (s : ToricCap.Tri) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (Set.range (fun i : Fin 3 =>
    ![(ToricCap.ray s i 0:ℝ),(ToricCap.ray s i 1:ℝ)]))

/-- The directed edge marks `e_w`, `e_δ - e_w`, `-e_δ`. -/
def directedEdges : Fin 3 → Λ := ![ew,eδ-ew,-eδ]

/-- The retained fan: both triangle families with all rays at height one, each cone unimodular,
and every cone a translate of one of the two cones at the origin. -/
theorem retained_fan (a b : ℤ) (s : ToricCap.Tri) :
  ToricCap.ray (a,b,true)=![![a,b,1],![a+1,b,1],![a,b+1,1]] ∧
  ToricCap.ray (a,b,false)=![![a+1,b,1],![a,b+1,1],![a+1,b+1,1]] ∧
  (∀ i, ToricCap.ray s i 2=1) ∧
  (Matrix.det (ToricCap.ray s)=1 ∨ Matrix.det (ToricCap.ray s)=-1) ∧
  s=ToricCap.shift (s.1,s.2.1) (0,0,s.2.2) := by
  refine ⟨by simp [ToricCap.ray], by simp [ToricCap.ray], ToricCap.ray_height s, ?_, ?_⟩
  · rcases s with ⟨a, b, u⟩
    cases u
    · right
      rw [show Matrix.det (ToricCap.ray (a, b, false)) =
        Matrix.det (Matrix.of ![![a + 1, b, 1], ![a, b + 1, 1], ![a + 1, b + 1, 1]]) from rfl,
        Matrix.det_fin_three]
      simp; ring
    · left
      rw [show Matrix.det (ToricCap.ray (a, b, true)) =
        Matrix.det (Matrix.of ![![a, b, 1], ![a + 1, b, 1], ![a, b + 1, 1]]) from rfl,
        Matrix.det_fin_three]
      simp; ring
  · rcases s with ⟨a, b, u⟩
    simp [ToricCap.shift]

/-- Every triangle lies in its unit box. -/
private theorem nativeTriangle_subset (s : ToricCap.Tri) :
    nativeTriangle s ⊆ {y | (s.1 : ℝ) ≤ y 0 ∧ y 0 ≤ s.1 + 1 ∧ (s.2.1 : ℝ) ≤ y 1 ∧ y 1 ≤ s.2.1 + 1} := by
  apply convexHull_min
  · rintro _ ⟨i, rfl⟩
    have h0 := ToricCap.ray_zero_bounds s i
    have h1 := ToricCap.ray_one_bounds s i
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2, by exact_mod_cast h1.1,
      by exact_mod_cast h1.2⟩
  · intro y hy z hz α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
    obtain ⟨y0l, y0u, y1l, y1u⟩ := hy
    obtain ⟨z0l, z0u, z1l, z1u⟩ := hz
    have e0 : α * (s.1 : ℝ) + β * s.1 = s.1 := by rw [← add_mul, hαβ, one_mul]
    have e1 : α * (s.2.1 : ℝ) + β * s.2.1 = s.2.1 := by rw [← add_mul, hαβ, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left y0l hα, mul_le_mul_of_nonneg_left z0l hβ]
    · linarith [mul_le_mul_of_nonneg_left y0u hα, mul_le_mul_of_nonneg_left z0u hβ]
    · linarith [mul_le_mul_of_nonneg_left y1l hα, mul_le_mul_of_nonneg_left z1l hβ]
    · linarith [mul_le_mul_of_nonneg_left y1u hα, mul_le_mul_of_nonneg_left z1u hβ]

/-- The triangles of the retained fan form a locally finite family. -/
theorem fan_locally_finite : LocallyFinite nativeTriangle := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have hA : ∀ j : Fin 2, {a : ℤ | x j - 2 < a ∧ (a : ℝ) < x j + 1}.Finite := by
    intro j
    refine (Set.finite_Icc (⌊x j⌋ - 2) (⌊x j⌋ + 1)).subset fun a ha => ?_
    have h1 := Int.floor_le (x j)
    have h2 := Int.lt_floor_add_one (x j)
    constructor
    · have : (⌊x j⌋ : ℝ) - 2 < a := by linarith [ha.1]
      exact_mod_cast (show ⌊x j⌋ - 2 ≤ a from by
        have : (⌊x j⌋ - 2 : ℤ) < a + 1 := by
          have h : ((⌊x j⌋ - 2 : ℤ) : ℝ) < a + 1 := by push_cast; linarith [ha.1]
          exact_mod_cast h
        omega)
    · have : (a : ℝ) < ⌊x j⌋ + 2 := by linarith [ha.2]
      have : a < ⌊x j⌋ + 2 := by exact_mod_cast this
      omega
  refine ((hA 0).prod ((hA 1).prod (Set.finite_univ (α := Bool)))).subset ?_
  rintro ⟨a, b, u⟩ ⟨y, hyT, hyB⟩
  have hbox := nativeTriangle_subset (a, b, u) hyT
  have hd0 : |y 0 - x 0| < 1 := by
    have := (dist_le_pi_dist y x 0).trans_lt (Metric.mem_ball.1 hyB)
    rwa [Real.dist_eq] at this
  have hd1 : |y 1 - x 1| < 1 := by
    have := (dist_le_pi_dist y x 1).trans_lt (Metric.mem_ball.1 hyB)
    rwa [Real.dist_eq] at this
  rw [abs_lt] at hd0 hd1
  simp only [Set.mem_ofPred_eq] at hbox
  exact ⟨⟨by linarith [hbox.2.1], by linarith [hbox.1]⟩,
    ⟨by linarith [hbox.2.2.2], by linarith [hbox.2.2.1]⟩, Set.mem_univ _⟩

/-- The native geometric inputs: the proper base action with precise slices and a Hausdorff
paracompact quotient, the installed smooth structures, the compact cusp section and the closed
smaller ends. -/
theorem native_geometric_inputs :
  ProperlyDiscontinuousSMul Γ UpperHalfPlane ∧
  _root_.EquivariantAffine.PreciseSlices Γ UpperHalfPlane ∧
  T2Space (MulAction.orbitRel.Quotient Γ UpperHalfPlane) ∧
  ParacompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane) ∧
  IsManifold (𝓘(ℝ,ModelSpace)) ∞ OpenCenter ∧
  IsManifold (𝓘(ℝ,ModelSpace)) ∞ ToricCap.Cap ∧
  CompactSpace MappingTorus ∧
  ∀ b : ℝ, 0 < b → b < 1 →
    IsClosed (toricCusp.toCuspCapData.cuspEnd '' {q : MappingTorus × Collar | (q.2:ℝ) ≤ b}) := by
  have hT2 : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfPlane) := inferInstance
  have hSC : SecondCountableTopology (MulAction.orbitRel.Quotient Γ UpperHalfPlane) :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := UpperHalfPlane)).isQuotientMap.secondCountableTopology
      (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := UpperHalfPlane)).isOpenMap
  have hLC : LocallyCompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane) :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := UpperHalfPlane)).locallyCompactSpace
  have hcompact : CompactSpace MappingTorus := by
    have := (MappingTorusTranslations.nativeData.total_topology paperData.cuspShift).2.2
    exact MappingTorusTranslations.nativeHomeomorph.compactSpace
  refine ⟨inferInstance, ?_, hT2, ?_, inferInstance, inferInstance, hcompact, ?_⟩
  · letI : TopologicalSpace Γ := ⊥
    haveI : DiscreteTopology Γ := ⟨rfl⟩
    haveI : ProperSMul Γ UpperHalfPlane :=
      (properlyDiscontinuousSMul_iff_properSMul).1 inferInstance
    exact _root_.EquivariantAffine.preciseSlices_of_proper
  · have _ := hSC
    have _ := hLC
    infer_instance
  · intro b hb0 hb1
    set D := toricCusp.toCuspCapData
    have hemb := D.cuspEnd_isOpenEmbedding
    rcases le_or_gt b (1 / 2) with hb | hb
    · have hset : {q : MappingTorus × Collar | (q.2:ℝ) ≤ b} =
          {q | (q.2 : ℝ) ≤ 1 / 2} \ {q | b < (q.2 : ℝ)} := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_diff, not_lt]
        constructor
        · intro h; exact ⟨h.trans hb, h⟩
        · intro h; exact h.2
      rw [hset, Set.image_diff hemb.injective]
      exact D.isClosed_inner.sdiff (hemb.isOpenMap _
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)))
    · have hset : {q : MappingTorus × Collar | (q.2:ℝ) ≤ b} =
          {q | (q.2 : ℝ) ≤ 1 / 2} ∪ (Set.univ ×ˢ {r : Collar | 1 / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ b}) := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and]
        constructor
        · intro h
          rcases le_or_gt (q.2 : ℝ) (1 / 2) with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h'.le, h⟩
        · rintro (h | h)
          · exact h.trans hb.le
          · exact h.2
      have hK : IsCompact {r : Collar | 1 / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ b} := by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
        have : ((↑) : Collar → ℝ) '' {r : Collar | 1 / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ b} =
            Set.Icc (1 / 2) b := by
          ext y
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro h; exact ⟨⟨y, by linarith [h.1], by linarith [h.2]⟩, h, rfl⟩
        rw [this]
        exact isCompact_Icc
      have _ : T2Space OpenCenter :=
        (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness).t2Space
      rw [hset, Set.image_union]
      exact D.isClosed_inner.union
        ((isCompact_univ.prod hK).image hemb.continuous).isClosed

/-! ### Admitted finite fillings and their integral lift gauge -/

/-- The vector `e_δ`. -/
def deltaVector : Λ := ![0,0,0,1]

/-- The admitted finite filling vectors `v₁ + r e_δ` and `v₂ + r e_δ`. -/
def fillingVector (i : Fin 2) (r : ℤ) : Λ :=
  (if i = 0 then v₁ else v₂) + r • deltaVector

private theorem A₁_mulVec_apply (x : Λ) :
    A₁.mulVec x = ![x 0, 6 * x 0 + x 2, -6 * x 0 - x 1 - x 2, -2 * x 0 + x 1 + x 3] := by
  funext i
  fin_cases i <;> simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem A₂_mulVec_apply (x : Λ) :
    A₂.mulVec x = ![x 0, -x 2, -6 * x 0 + x 1, 3 * x 0 + x 2 + x 3] := by
  funext i
  fin_cases i <;> simp [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem fillingVector_zero (r : ℤ) : fillingVector 0 r = ![1, 2, -4, r] := by
  funext i
  fin_cases i <;> simp [fillingVector, v₁, ε, deltaVector]

private theorem fillingVector_one (r : ℤ) : fillingVector 1 r = ![-1, -3, 3, r] := by
  funext i
  fin_cases i <;> simp [fillingVector, v₂, ε', deltaVector]

/-- The admitted filling vectors are exactly the invariant vectors of charges `+1` and `-1`. -/
theorem invariant_filling_vectors (x : Λ) :
  (A₁.mulVec x = x ∧ γ x = 1 ↔ ∃! r : ℤ, x = fillingVector 0 r) ∧
  (A₂.mulVec x = x ∧ γ x = -1 ↔ ∃! r : ℤ, x = fillingVector 1 r) := by
  have hγ : γ x = x 0 := rfl
  constructor
  · rw [A₁_mulVec_apply, hγ]
    constructor
    · rintro ⟨h, h0⟩
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp at h1 h2
      refine ⟨x 3, ?_, fun r hr => ?_⟩
      · show x = fillingVector 0 (x 3)
        rw [fillingVector_zero]
        funext i; fin_cases i <;> simp <;> omega
      · rw [hr, fillingVector_zero]; simp
    · rintro ⟨r, rfl, -⟩
      rw [fillingVector_zero]
      refine ⟨?_, by simp⟩
      funext i; fin_cases i <;> simp
  · rw [A₂_mulVec_apply, hγ]
    constructor
    · rintro ⟨h, h0⟩
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp at h1 h2
      refine ⟨x 3, ?_, fun r hr => ?_⟩
      · show x = fillingVector 1 (x 3)
        rw [fillingVector_one]
        funext i; fin_cases i <;> simp <;> omega
      · rw [hr, fillingVector_one]; simp
    · rintro ⟨r, rfl, -⟩
      rw [fillingVector_one]
      refine ⟨?_, by simp⟩
      funext i; fin_cases i <;> simp

/-- Changing the residue by a multiple of the order changes the real lift of the finite power
vector by an integral multiple of `e_δ`, and does not change the torus point. -/
theorem integral_filling_lift_change (i : Fin 2) (r n : ℤ) :
  let m : ℕ := if i = 0 then 3 else 4
  (fun j : Fin 4 => (fillingVector i (r+m*n) j : ℝ) / m) =
    (fun j : Fin 4 => (fillingVector i r j : ℝ) / m + n * (deltaVector j : ℝ)) ∧
  toTorus (fun j : Fin 4 => (fillingVector i (r+m*n) j : ℝ) / m) =
    toTorus (fun j : Fin 4 => (fillingVector i r j : ℝ) / m) := by
  intro m
  have hm : (m : ℝ) ≠ 0 := by
    simp only [m]; split_ifs <;> norm_num
  have h1 : (fun j : Fin 4 => (fillingVector i (r+m*n) j : ℝ) / m) =
      (fun j : Fin 4 => (fillingVector i r j : ℝ) / m + n * (deltaVector j : ℝ)) := by
    funext j
    simp only [fillingVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have : (fun j : Fin 4 => (fillingVector i r j : ℝ) / m + n * (deltaVector j : ℝ)) =
      (fun j : Fin 4 => (fillingVector i r j : ℝ) / m) + (fun j => ((n • deltaVector) j : ℝ)) := by
    funext j; simp
  rw [this, toTorus_add, toTorus_intCast, add_zero]

/-- The admitted vectors are fixed by their monodromies and have charges `+1`, `-1`. -/
theorem filling_fixed_charge (r₁ r₂ : ℤ) :
  A₁.mulVec (fillingVector 0 r₁)=fillingVector 0 r₁ ∧
  A₂.mulVec (fillingVector 1 r₂)=fillingVector 1 r₂ ∧
  γ (fillingVector 0 r₁)=1 ∧ γ (fillingVector 1 r₂)=-1 := by
  have h1 := (invariant_filling_vectors (fillingVector 0 r₁)).1.2 ⟨r₁, rfl, fun r hr => by
    have := congrFun hr 3; rw [fillingVector_zero, fillingVector_zero] at this; simpa using this.symm⟩
  have h2 := (invariant_filling_vectors (fillingVector 1 r₂)).2.2 ⟨r₂, rfl, fun r hr => by
    have := congrFun hr 3; rw [fillingVector_one, fillingVector_one] at this; simpa using this.symm⟩
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- The lattice datum with the admitted finite vectors of residues `r₁`, `r₂`. -/
def residueData (r₁ r₂ : ℤ) : LatticeData 4 :=
  { A₁ := A₁, A₂ := A₂, A₁_pow_three := A₁_pow_three, A₂_pow_four := A₂_pow_four,
    v₁ := fillingVector 0 r₁, v₂ := fillingVector 1 r₂,
    A₁_mulVec_v₁ := (filling_fixed_charge r₁ r₂).1,
    A₂_mulVec_v₂ := (filling_fixed_charge r₁ r₂).2.1,
    charge := γ, charge_A₁ := γ_A₁, charge_A₂ := γ_A₂,
    charge_v₁ := (filling_fixed_charge r₁ r₂).2.2.1,
    charge_v₂ := (filling_fixed_charge r₁ r₂).2.2.2 }

/-! ### All admitted residues: free proper quotients and their smooth structure -/

/-- The open-center hypotheses of the admitted residues. -/
def residueHypotheses (r₁ r₂ : ℤ) : (residueData r₁ r₂).OpenCenterHypotheses :=
  (residueData r₁ r₂).openCenterHypotheses_of_baseDiscreteness baseDiscreteness

/-- The quotient charts of the open center of the admitted residues. -/
def residueChartedSpace (r₁ r₂ : ℤ) : ChartedSpace ModelSpace (residueData r₁ r₂).OpenCenter :=
  CoveringQuotient.chartedSpace (E := ModelSpace) (residueHypotheses r₁ r₂).isQuotientCoveringMap
attribute [instance] residueChartedSpace

/-- Every deck transformation of the admitted residues is smooth on `ℍ × ℝ⁴`. -/
theorem residue_deck_smooth (r₁ r₂ : ℤ) (g : (residueData r₁ r₂).DeckGroup) :
  ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (fun x : Total 4 => g • x) := by
  obtain ⟨γ', c, hgc⟩ := (residueData r₁ r₂).deckGroup_le_affineLift g.2
  obtain ⟨m, hm⟩ := exists_sl_baseAction γ'
  rw [contMDiff_into_total_iff]
  refine contMDiff_of_total (modelWithCornersSelf ℝ ModelSpace)
    (G := affineChart m ((residueData r₁ r₂).linRepReal γ') c)
    (contDiffOn_affineChart m _ c).contMDiffOn fun p => ?_
  change totalChart ((g : Total 4 ≃ₜ Total 4) p) = _
  rw [hgc.1 p, hm]
  simp only [affineChart, totalChart, tripleEquiv_apply, slToHomeo_apply,
    UpperHalfPlane.coe_sl_smul]
  congr 2

/-- The open center of the admitted residues is a Hausdorff second-countable smooth manifold, and
the orbit projection is a local diffeomorphism. -/
theorem residue_manifold (r₁ r₂ : ℤ) :
  IsManifold (𝓘(ℝ,ModelSpace)) ∞ (residueData r₁ r₂).OpenCenter ∧
  T2Space (residueData r₁ r₂).OpenCenter ∧
  SecondCountableTopology (residueData r₁ r₂).OpenCenter ∧
  IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (residueData r₁ r₂).openCenterMk := by
  set D := residueData r₁ r₂
  have hq := (residueHypotheses r₁ r₂).isQuotientCoveringMap
  have hG := residue_deck_smooth r₁ r₂
  refine ⟨CoveringQuotient.isManifold hq ∞ hG, (residueHypotheses r₁ r₂).t2Space,
    (MulAction.isOpenQuotientMap_quotientMk (Γ := D.DeckGroup) (T := Total 4)).isQuotientMap.secondCountableTopology
      (MulAction.isOpenQuotientMap_quotientMk (Γ := D.DeckGroup) (T := Total 4)).isOpenMap, ?_⟩
  intro x
  let Φ : PartialDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) (Total 4) D.OpenCenter ∞ :=
    { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
      open_source := (CoveringQuotient.localInverse hq x).open_target
      open_target := (CoveringQuotient.localInverse hq x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
          (CoveringQuotient.localInverse hq x).symm (CoveringQuotient.localInverse hq x).target
        rw [CoveringQuotient.localInverse_symm]
        exact (CoveringQuotient.contMDiff_project hq ∞ hG).contMDiffOn
      contMDiffOn_invFun :=
        CoveringQuotient.contMDiffOn_of_comp hq (𝓘(ℝ,ModelSpace)) ∞
          (CoveringQuotient.localInverse hq x).open_source
          (CoveringQuotient.contMDiffOn_lift hq ∞ hG x) }
  refine ⟨Φ, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, ?_⟩
  intro y _
  change D.openCenterMk y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

/-! ### The native signed shear and the residue normalizer -/

/-- The shear `S_z = I - z e_δ ⊗ γ`. -/
def shearMatrix (z : ℤ) : M4 := !![1,0,0,0; 0,1,0,0; 0,0,1,0; -z,0,0,1]

/-- The conserved lattice form `Q_Λ(x, y) = 6 (x_γ y_δ - x_δ y_γ) + x_u y_w - x_w y_u`. -/
def latticeForm (x y : Λ) : ℤ := 6*(x 0*y 3-x 3*y 0)+x 1*y 2-x 2*y 1

private theorem shearMatrix_mulVec (z : ℤ) (x : Λ) :
    (shearMatrix z).mulVec x = ![x 0, x 1, x 2, x 3 - z * x 0] := by
  funext i
  fin_cases i <;> simp [shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- The shears form a one-parameter group commuting with both monodromies, have determinant one,
preserve the lattice form, and act trivially on the full coinvariants. -/
theorem native_shear (z t : ℤ) (x y : Λ) :
  shearMatrix z * shearMatrix t = shearMatrix (z+t) ∧
  shearMatrix z * A₁ = A₁ * shearMatrix z ∧
  shearMatrix z * A₂ = A₂ * shearMatrix z ∧
  (shearMatrix z).det = 1 ∧
  latticeForm ((shearMatrix z).mulVec x) ((shearMatrix z).mulVec y) = latticeForm x y ∧
  integralCoinvariantCoordinates (Submodule.Quotient.mk ((shearMatrix z).mulVec x)) =
    integralCoinvariantCoordinates (Submodule.Quotient.mk x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shearMatrix, A₁, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shearMatrix, A₂, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
  · simp [shearMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  · rw [shearMatrix_mulVec, shearMatrix_mulVec]
    simp only [latticeForm]
    simp
    ring
  · rw [integralCoinvariantCoordinates_mk, integralCoinvariantCoordinates_mk, shearMatrix_mulVec]
    simp

/-- The shear moves the residues of the admitted fillings by `(-z, +z)`. -/
theorem shear_fillings (z r₁ r₂ : ℤ) :
  (shearMatrix z).mulVec (fillingVector 0 r₁) = fillingVector 0 (r₁-z) ∧
  (shearMatrix z).mulVec (fillingVector 1 r₂) = fillingVector 1 (r₂+z) := by
  rw [shearMatrix_mulVec, shearMatrix_mulVec, fillingVector_zero, fillingVector_zero,
    fillingVector_one, fillingVector_one]
  constructor <;> (funext i; fin_cases i <;> simp)

/-- The normalizing integers of the residue pair are `4 r₁ + 3 r₂ + 12 k`. -/
theorem residue_normalizers (r₁ r₂ z : ℤ) :
  ((r₁-z : ℤ) : ZMod 3) = 0 ∧ ((r₂+z : ℤ) : ZMod 4) = 0 ↔
    ∃ k : ℤ, z = 4*r₁ + 3*r₂ + 12*k := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨(z - 4*r₁ - 3*r₂) / 12, by omega⟩
  · rintro ⟨k, rfl⟩
    constructor <;> omega

/-- The stabilizer of every residue pair is `12 ℤ`. -/
theorem residue_stabilizer (a : ZMod 3) (b : ZMod 4) (z : ℤ) :
  (a-z = a ∧ b+z = b) ↔ 12 ∣ z := by
  rw [sub_eq_self, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  omega

/-- The shear preserves the charge and the directed edge marks. -/
theorem native_shear_marks (z : ℤ) (x : Λ) :
  γ ((shearMatrix z).mulVec x)=γ x ∧
  (shearMatrix z).mulVec ew=ew ∧ (shearMatrix z).mulVec eδ=eδ ∧
  (shearMatrix z).mulVec (eδ-ew)=eδ-ew := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shearMatrix_mulVec]; rfl
  · rw [shearMatrix_mulVec]; funext i; fin_cases i <;> simp [ew]
  · rw [shearMatrix_mulVec]; funext i; fin_cases i <;> simp [eδ]
  · rw [shearMatrix_mulVec]; funext i; fin_cases i <;> simp [eδ, ew]

/-! ### Coupling to the fixed marked native period datum -/

/-- The normalized period frame `[[6μ, τ, 1, 0], [β, μ, 0, 1]]`. -/
def normalizedFrame (tau mu beta : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![6*mu,tau,1,0; beta,mu,0,1]

/-- `Π(τ, μ, β_{c+z}) S_z = Π(τ, μ, β_c)`. -/
theorem period_lift_covariance (tau mu beta c : ℂ) (z : ℤ) :
  normalizedFrame tau mu (beta+(c+z)) * (shearMatrix z).map (Int.castRingHom ℂ) =
    normalizedFrame tau mu (beta+c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedFrame, shearMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- An integral change of the logarithmic lift keeps the imaginary part, hence admissibility, and
is trivial only for `z = 0`. -/
theorem period_lift_admissibility (c : ℂ) (z : ℤ) (dmin : ℝ) :
  (c+(z:ℂ)).im=c.im ∧ ((c+(z:ℂ)).im > -dmin ↔ c.im > -dmin) ∧
    (c+(z:ℂ)=c ↔ z=0) := by
  have him : (c+(z:ℂ)).im=c.im := by simp
  refine ⟨him, by rw [him], ?_⟩
  rw [add_eq_left]
  exact_mod_cast Iff.rfl

/-- The lifts reachable from `c` while normalizing the residues are `c + 4 r₁ + 3 r₂ + 12 k`. -/
theorem normalizing_period_lifts (r₁ r₂ : ℤ) (c : ℂ) :
  {c' : ℂ | ∃ z : ℤ, ((r₁-z : ℤ):ZMod 3)=0 ∧ ((r₂+z : ℤ):ZMod 4)=0 ∧ c'=c+z} =
    {c' : ℂ | ∃ k : ℤ, c'=c+(4*r₁+3*r₂+12*k:ℤ)} := by
  ext c'
  constructor
  · rintro ⟨z, h3, h4, rfl⟩
    obtain ⟨k, rfl⟩ := (residue_normalizers r₁ r₂ z).1 ⟨h3, h4⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨h3, h4⟩ := (residue_normalizers r₁ r₂ (4*r₁+3*r₂+12*k)).2 ⟨k, rfl⟩
    exact ⟨4*r₁+3*r₂+12*k, h3, h4, rfl⟩

/-! ### The signed native framing comparison -/

open _root_.Center.Native.Algebra.MappingTorusTranslations in
/-- The framing shear has full class `(ℓ, 0)`; the cap-to-open attachment is the forward
composition with the shear, and the sheared collar is the collar after the inverse shear. -/
theorem framing_sign (ell : ℤ) (D : CuspCapData) (q : MappingTorus × Collar) :
  coinvariantCoordinates (nativeData.defect (shearSection ell))=(ell,0) ∧
  D.capInclusion ell (D.collar q)=D.inclusion ell (D.cuspEnd (cuspShear ell q.1,q.2)) ∧
  D.shearedCollar ell q=D.collar (cuspShear (-ell) q.1,q.2) :=
  ⟨shear_full_class ell, D.capInclusion_collar ell q, rfl⟩

/-! ### The literal punctured shear does not extend -/

/-- At `s = 0` the native affine untwisting vanishes. -/
theorem affine_untwisting_zero : ToricCap.isotopy 0 = 0 := by
  simp [ToricCap.isotopy]

/-- Torus points in the chart of the base cone: `(ξ₀, ξ₁, ξ₂) = (u₂ / (u₀ u₁), u₀, u₁)`. -/
private theorem torusMk_baseCone (u : Fin 3 → ℂ) :
    ToricCap.torusMk u =
      ToricCap.chart ToricCap.baseCone ![(u 0)⁻¹ * (u 1)⁻¹ * u 2, u 0, u 1] := by
  unfold ToricCap.torusMk
  congr 1
  funext i
  fin_cases i <;>
    simp [ToricCap.monomial, ToricCap.dual, ToricCap.baseCone, Fin.prod_univ_three]

/-- The collar point of the lift `(x, 0, r)` in the chart of the base cone. -/
private theorem collarTube_zero (x : Fin 4 → ℝ) (r : Collar) :
    (ToricCap.collarTube x 0 r).1 = ToricCap.chart ToricCap.baseCone
      ![Complex.exp (-(2 * Real.pi * x 2 * Complex.I - x 1 * Real.log r)) *
          Complex.exp (-(2 * Real.pi * x 3 * Complex.I + x 0 * Real.log r)) *
          Complex.exp (Real.log r),
        Complex.exp (2 * Real.pi * x 2 * Complex.I - x 1 * Real.log r),
        Complex.exp (2 * Real.pi * x 3 * Complex.I + x 0 * Real.log r)] := by
  rw [ToricCap.collarTube_val, torusMk_baseCone]
  simp only [ToricCap.affineParam, affine_untwisting_zero, add_zero, ToricCap.param,
    ToricCap.logParam, ToricCap.logHeight, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    ← Complex.exp_neg]
  rfl

/-- The paths of the logarithmic shear lemma are collar points. -/
private theorem path_eq (a : ℝ) (r : ℝ) (hr : 0 < r) (z : ℤ) :
    ![Complex.exp (-(2 * Real.pi * (0 : ℝ) * Complex.I - ((-a : ℝ)) * Real.log r)) *
          Complex.exp (-(2 * Real.pi * ((-(z : ℝ) * (1 - a) : ℝ)) * Complex.I +
            ((1 - a : ℝ)) * Real.log r)) * Complex.exp (Real.log r),
        Complex.exp (2 * Real.pi * (0 : ℝ) * Complex.I - ((-a : ℝ)) * Real.log r),
        Complex.exp (2 * Real.pi * ((-(z : ℝ) * (1 - a) : ℝ)) * Complex.I +
          ((1 - a : ℝ)) * Real.log r)] =
      ToricLogarithmicShear.imagePath z a r := by
  have hra : ((r ^ a : ℝ) : ℂ) = Complex.exp (a * Real.log r) := by
    rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp]; push_cast; ring_nf
  have hra' : ((r ^ (1 - a) : ℝ) : ℂ) = Complex.exp ((1 - a) * Real.log r) := by
    rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp]; push_cast; ring_nf
  have hph : ToricLogarithmicShear.phase z a = Complex.exp (2 * Real.pi * Complex.I * z * (1 - a)) :=
    rfl
  funext i
  fin_cases i
  · simp only [ToricLogarithmicShear.imagePath, hph]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [ToricLogarithmicShear.imagePath, hra]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    push_cast
    ring
  · simp only [ToricLogarithmicShear.imagePath, hra', hph]
    simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
    rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The fibre map `S_z = I - z e_δ ⊗ γ` on the entire punctured pure cap has no continuous
extension to its central fibre, for every nonzero integer `z`. -/
theorem whole_punctured_shear_nonextension (z : ℤ) (hz : z ≠ 0) :
  ¬ ∃ F : ToricCap.Cap → ToricCap.Cap, Continuous F ∧
    ∀ (x : Fin 4 → ℝ) (r : Collar),
      F (ToricCap.capMk (ToricCap.collarTube x 0 r)) =
        ToricCap.capMk (ToricCap.collarTube ![x 0,x 1,x 2,x 3-(z:ℝ)*x 0] 0 r) := by
  classical
  rintro ⟨F, hF, hFeq⟩
  -- the chart of the base cone, read in the cap
  have h0 : ToricCap.chart ToricCap.baseCone 0 ∈ ToricCap.tubeSet := by
    show ‖ToricCap.height _‖ < 1
    rw [ToricCap.height_chart]; simp
  let q : (Fin 3 → ℂ) → ToricCap.Cap := fun ξ =>
    if h : ToricCap.chart ToricCap.baseCone ξ ∈ ToricCap.tubeSet then ToricCap.capMk ⟨_, h⟩
    else ToricCap.capMk ⟨_, h0⟩
  have hqval : ∀ ξ (h : ToricCap.chart ToricCap.baseCone ξ ∈ ToricCap.tubeSet),
      q ξ = ToricCap.capMk ⟨_, h⟩ := fun ξ h => dif_pos h
  have hW : IsOpen {ξ : Fin 3 → ℂ | ToricCap.chart ToricCap.baseCone ξ ∈ ToricCap.tubeSet} :=
    ToricCap.isOpen_tubeSet.preimage (ToricCap.continuous_chart _)
  have hqcont : ContinuousOn q {ξ | ToricCap.chart ToricCap.baseCone ξ ∈ ToricCap.tubeSet} := by
    rw [continuousOn_iff_continuous_restrict]
    convert ToricCap.continuous_capMk.comp (Continuous.subtype_mk
      ((ToricCap.continuous_chart ToricCap.baseCone).comp continuous_subtype_val)
      (fun ξ : ({ξ | ToricCap.chart ToricCap.baseCone ξ ∈ ToricCap.tubeSet} :
        Set (Fin 3 → ℂ)) => ξ.2)) using 1
    funext ξ
    exact hqval ξ.1 ξ.2
  have hcentral : ∀ c : ℂ, ToricCap.chart ToricCap.baseCone ![c,0,0] ∈ ToricCap.tubeSet := by
    intro c
    show ‖ToricCap.height _‖ < 1
    rw [ToricCap.height_chart]; simp
  have hq : ∀ c : ℂ, c ≠ 0 → ContinuousAt q ![c,0,0] := fun c _ =>
    hqcont.continuousAt (hW.mem_nhds (hcentral c))
  have hsep : ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → q ![c,0,0] = q ![d,0,0] → c = d := by
    intro c d _ _ hcd
    rw [hqval _ (hcentral c), hqval _ (hcentral d), ToricCap.capMk_eq_iff] at hcd
    obtain ⟨g, hg⟩ := hcd
    have hg' := congrArg Subtype.val hg
    rw [ToricCap.tube_smul_val, ToricCap.deck_smul_chart, ToricCap.chart_eq_chart_iff] at hg'
    obtain ⟨hdom, hval⟩ := hg'
    set μ := g.toAdd
    have h1 := hdom 1 (by simp)
    have h2 := hdom 2 (by simp)
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    rw [ToricCap.ray_shift] at hi hj
    have hμ : μ = 0 := by
      have hi0 := congrFun hi 0
      have hi1 := congrFun hi 1
      have hj0 := congrFun hj 0
      have hj1 := congrFun hj 1
      fin_cases i <;> fin_cases j <;>
        simp [ToricCap.ray, ToricCap.baseCone, ToricCap.latticeShift] at hi0 hi1 hj0 hj1 <;>
        exact Prod.ext (by omega) (by omega)
    rw [hμ, ToricCap.shift_zero] at hval
    have := congrFun hval 0
    rw [ToricCap.transition] at this
    have hcv := ToricCap.charValue_dual (ToricCap.baseCone, ![c, 0, 0]) 0
    simp only at hcv
    rw [hcv] at this
    simpa using this.symm
  apply ToricLogarithmicShear.no_continuous_extension q hq hsep z hz
  refine ⟨F, hF, fun a ha r hr => ?_⟩
  let rc : Collar := ⟨r, hr⟩
  have hx := hFeq ![1 - a, -a, 0, 0] rc
  have hpath : ToricLogarithmicShear.path a r = ToricLogarithmicShear.imagePath 0 a r := by
    funext i
    fin_cases i <;> simp [ToricLogarithmicShear.path, ToricLogarithmicShear.imagePath,
      ToricLogarithmicShear.phase]
  have hpt : ∀ x : Fin 4 → ℝ, ∀ v : Fin 3 → ℂ,
      (ToricCap.collarTube x 0 rc).1 = ToricCap.chart ToricCap.baseCone v →
      q v = ToricCap.capMk (ToricCap.collarTube x 0 rc) := by
    intro x v hv
    have hc : ToricCap.chart ToricCap.baseCone v ∈ ToricCap.tubeSet :=
      hv ▸ (ToricCap.collarTube x 0 rc).2
    rw [hqval v hc]
    congr 1
    exact Subtype.ext hv.symm
  have hl : q (ToricLogarithmicShear.path a r) =
      ToricCap.capMk (ToricCap.collarTube ![1 - a, -a, 0, 0] 0 rc) := by
    rw [hpath]
    apply hpt
    rw [collarTube_zero, ← path_eq a r hr.1 0]
    congr 1
    funext i
    fin_cases i <;> simp [rc]
  have hr' : q (ToricLogarithmicShear.imagePath z a r) =
      ToricCap.capMk (ToricCap.collarTube ![(![1 - a, -a, 0, 0] : Fin 4 → ℝ) 0,
        (![1 - a, -a, 0, 0] : Fin 4 → ℝ) 1, (![1 - a, -a, 0, 0] : Fin 4 → ℝ) 2,
        (![1 - a, -a, 0, 0] : Fin 4 → ℝ) 3 - (z:ℝ) * (![1 - a, -a, 0, 0] : Fin 4 → ℝ) 0] 0 rc) := by
    apply hpt
    rw [collarTube_zero, ← path_eq a r hr.1 z]
    congr 1
    funext i
    fin_cases i <;> simp [rc]
  rw [hl, hr', hx]

/-! ### The residue-dependent cusp shift and its literal collar -/

/-- The cusp shift `c(r₁, r₂) = -M₀ (v₁(r₁)/3 + A₁ v₂(r₂)/4)` of the admitted residues. -/
def residueCuspShift (r₁ r₂ : ℤ) : Fin 4 → ℝ :=
  -(M₀ℝ.mulVec ((1/3:ℝ) • (fun i => (fillingVector 0 r₁ i:ℝ)) +
    (realMat A₁).mulVec ((1/4:ℝ) • (fun i => (fillingVector 1 r₂ i:ℝ)))))

private theorem realMat_A₁_mulVec (x : Fin 4 → ℝ) :
    (realMat A₁).mulVec x = ![x 0, 6 * x 0 + x 2, -6 * x 0 - x 1 - x 2, -2 * x 0 + x 1 + x 3] := by
  funext i
  fin_cases i <;> simp [realMat, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

private theorem residueCuspShift_eq (r₁ r₂ : ℤ) :
    residueCuspShift r₁ r₂ = ![-1/12, 1/12, -1/12, 1/3 - ((r₁:ℝ)/3 + (r₂:ℝ)/4)] := by
  have h0 : (fun i => (fillingVector 0 r₁ i : ℝ)) = ![1, 2, -4, (r₁:ℝ)] := by
    funext i; fin_cases i <;> simp [fillingVector, v₁, ε, deltaVector]
  have h1 : (fun i => (fillingVector 1 r₂ i : ℝ)) = ![-1, -3, 3, (r₂:ℝ)] := by
    funext i; fin_cases i <;> simp [fillingVector, v₂, ε', deltaVector]
  rw [residueCuspShift, h0, h1, realMat_A₁_mulVec, M₀ℝ_mulVec]
  funext i
  fin_cases i <;> simp <;> ring

private theorem paper_cuspShift_eq : paperData.cuspShift = ![-1/12, 1/12, -1/12, 1/3] := by
  have hs₁ : paperData.shift₁ = ![1/3,2/3,-4/3,0] := by
    ext i
    fin_cases i <;> norm_num [LatticeData.shift₁, paperData, v₁, ε, realVec]
  have hs₂ : paperData.shift₂ = ![-1/4,-3/4,3/4,0] := by
    ext i
    fin_cases i <;> norm_num [LatticeData.shift₂, paperData, v₂, ε', realVec]
  rw [LatticeData.cuspShift, LatticeData.productShift, paperData_linRepReal_a₀, paperData_A₁, hs₁,
    hs₂, realMat_A₁_mulVec, M₀ℝ_mulVec]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- The residue cusp shift is the paper's `c₀` moved along `e_δ` by `r₁/3 + r₂/4`; its charge is
`-1/12` for all residues. -/
theorem residue_cusp_shift_formula (r₁ r₂ : ℤ) :
  residueCuspShift r₁ r₂ = paperData.cuspShift -
    ((r₁:ℝ)/3+(r₂:ℝ)/4) • (fun i => (deltaVector i:ℝ)) ∧
  residueCuspShift r₁ r₂ 0 = -1/12 := by
  rw [residueCuspShift_eq, paper_cuspShift_eq]
  refine ⟨?_, by simp⟩
  funext i
  fin_cases i <;> simp [deltaVector]

/-- The shear `S_z` moves the residues `(r₁, r₂)` to `(r₁ - z, r₂ + z)`. -/
theorem residue_cusp_shift_shear (r₁ r₂ z : ℤ) :
  residueCuspShift (r₁-z) (r₂+z) = (realMat (shearMatrix z)).mulVec (residueCuspShift r₁ r₂) := by
  rw [residueCuspShift_eq, residueCuspShift_eq]
  funext i
  fin_cases i <;> simp [realMat, shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

attribute [local instance] _root_.MappingTorus.LatticeModel.Data.totalChartedSpace
open _root_.Center.Native.Algebra.MappingTorusTranslations
/-- The residue boundary `A_{M₀, c(r₁, r₂)}`. -/
abbrev ResidueBoundary (r₁ r₂ : ℤ) := nativeData.Total (residueCuspShift r₁ r₂)

/-- The charts of the residue boundary. -/
def residueBoundaryChartedSpace (r₁ r₂ : ℤ) : ChartedSpace ((Fin 4 → ℝ) × ℝ) (ResidueBoundary r₁ r₂) :=
  nativeData.totalChartedSpace (residueCuspShift r₁ r₂)
attribute [instance] residueBoundaryChartedSpace

/-- The radius `(0, 1)` as an open subset of `ℝ`. -/
def radiusChartedSpace : ChartedSpace ℝ Collar :=
  inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (0:ℝ) 1,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
attribute [instance] radiusChartedSpace
/-- The square-zero polynomial `p_d(s) = s d + (s (s - 1) / 2) N d`. -/
def cuspPolynomial (d : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  s • d + (s*(s-1)/2) • ToricCap.nilpotent d
/-- The collar lift `(x, s, r) ↦ [torusMk (param (x - p_c(s), s, r))]`. -/
def residueCollarLift (r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) : ToricCap.Cap :=
  ToricCap.collarLift (x-cuspPolynomial (residueCuspShift r₁ r₂) s-ToricCap.isotopy s) s r

private theorem cuspPolynomial_add_one (d : Fin 4 → ℝ) (s : ℝ) :
    cuspPolynomial d (s + 1) = realMonodromy (cuspPolynomial d s) + d := by
  rw [realMonodromy_apply, ToricCap.M₀ℝ_mulVec_eq]
  simp only [cuspPolynomial, ToricCap.nilpotent_add, ToricCap.nilpotent_smul,
    ToricCap.nilpotent_nilpotent, smul_zero, add_zero]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem contDiff_cuspPolynomial (d : Fin 4 → ℝ) : ContDiff ℝ ∞ (cuspPolynomial d) := by
  unfold cuspPolynomial; fun_prop

private def cuspPath (d : Fin 4 → ℝ) : C(ℝ, Fin 4 → ℝ) :=
  ⟨cuspPolynomial d, (contDiff_cuspPolynomial d).continuous⟩

private theorem isotopy_eq (s : ℝ) :
    ToricCap.isotopy s = -cuspPolynomial paperData.cuspShift s := by
  simp only [ToricCap.isotopy, cuspPolynomial, neg_add, sub_eq_add_neg]

/-- The identification `[x, s] ↦ [x - p_c(s) + p_{c₀}(s), s]` of the residue boundary with
`MT(g₀)`. -/
private def boundaryHomeomorph (r₁ r₂ : ℤ) :
    ResidueBoundary r₁ r₂ ≃ₜ _root_.Center.Native.MappingTorus :=
  (nativeData.untwist (residueCuspShift r₁ r₂) (cuspPath _)
    (fun s => cuspPolynomial_add_one _ s)).trans
    ((nativeData.untwist paperData.cuspShift (cuspPath _)
      (fun s => cuspPolynomial_add_one _ s)).symm.trans nativeHomeomorph)

/-- The literal collar of the residue boundary in the cap. -/
def residueCollar (r₁ r₂ : ℤ) : ResidueBoundary r₁ r₂ × Collar → ToricCap.Cap :=
  fun q => ToricCap.collar (boundaryHomeomorph r₁ r₂ q.1, q.2)

theorem residueCollar_point (r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
  residueCollar r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ x) s,r)=
    residueCollarLift r₁ r₂ x s r := by
  simp only [residueCollar, boundaryHomeomorph, Homeomorph.trans_apply]
  erw [MappingTorus.LatticeModel.Data.untwist_mk, MappingTorus.LatticeModel.Data.untwist_symm_mk,
    nativeHomeomorph_mk]
  have h : integerLattice.mkQ x - integerLattice.mkQ (cuspPath (residueCuspShift r₁ r₂) s) +
      integerLattice.mkQ (cuspPath paperData.cuspShift s) =
      integerLattice.mkQ (x - cuspPolynomial (residueCuspShift r₁ r₂) s - ToricCap.isotopy s) := by
    rw [isotopy_eq, sub_neg_eq_add, map_add, map_sub]; rfl
  erw [h, fibreCoordinates_mk, ToricCap.collar_mk_toTorus]
  rfl


private theorem range_collar : Set.range ToricCap.collar = ToricCap.torusPart := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ToricCap.capHeight_collar_ne_zero q
  · intro hp
    exact ToricCap.exists_collar_eq hp

/-- The ambient lift `((x, s), r) ↦ torusMk (param (x - p_c(s), s, r))` of the collar into the
tube. -/
private def tubeLift (r₁ r₂ : ℤ) (q : ((Fin 4 → ℝ) × ℝ) × Collar) : ToricCap.Tube :=
  ToricCap.collarTube (q.1.1 - cuspPolynomial (residueCuspShift r₁ r₂) q.1.2 - ToricCap.isotopy q.1.2)
    q.1.2 q.2

private theorem contMDiff_tubeLift (r₁ r₂ : ℤ) :
    ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace)) ∞ (tubeLift r₁ r₂) := by
  rw [ToricCap.contMDiff_into_tube_iff]
  have hval : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)) ∞ (Subtype.val : Collar → ℝ) :=
    contMDiff_subtype_val (U := (⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  have hin : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,((Fin 4 → ℝ) × ℝ) × ℝ)) ∞
      (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => (q.1, (q.2 : ℝ))) := by
    exact ContMDiff.prodMk_space (contMDiff_fst : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞ (Prod.fst : ((Fin 4 → ℝ) × ℝ) × Collar → (Fin 4 → ℝ) × ℝ))
      (hval.comp contMDiff_snd)
  have hG : ContDiff ℝ ∞ (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      ((q.1.1 - cuspPolynomial (residueCuspShift r₁ r₂) q.1.2 - ToricCap.isotopy q.1.2, q.1.2, q.2) :
        (Fin 4 → ℝ) × ℝ × ℝ)) := by
    have hc := contDiff_cuspPolynomial (residueCuspShift r₁ r₂)
    have hi := ToricCap.contDiff_isotopy
    fun_prop
  have h1 : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace)) ∞
      (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => ToricCap.affineParam
        (q.1.1 - cuspPolynomial (residueCuspShift r₁ r₂) q.1.2 - ToricCap.isotopy q.1.2, q.1.2,
          (q.2 : ℝ))) :=
    ToricCap.contDiffOn_affineParam.contMDiffOn.comp_contMDiff (hG.contMDiff.comp hin)
      fun q => q.2.2.1
  exact ToricCap.contMDiffOn_torusMk.comp_contMDiff h1 fun q k => ToricCap.affineParam_ne_zero _ k

private theorem residueCollar_projection (r₁ r₂ : ℤ) (q : ((Fin 4 → ℝ) × ℝ) × Collar) :
    residueCollar r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ q.1.1) q.1.2,
      q.2) = ToricCap.capMk (tubeLift r₁ r₂ q) := by
  rw [residueCollar_point]
  rfl

private theorem contMDiff_residueCollar (r₁ r₂ : ℤ) :
    ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace)) ∞ (residueCollar r₁ r₂) := by
  rintro ⟨z, r⟩
  obtain ⟨p₀, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift r₁ r₂) z
  have hloc := (nativeData.total_smooth (residueCuspShift r₁ r₂)).2 p₀
  set L := hloc.localInverse
  have hL : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
      (fun w : ResidueBoundary r₁ r₂ × Collar => (L w.1, w.2))
      (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ p₀.1) p₀.2, r) :=
    (hloc.localInverse_contMDiffAt.comp
      (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ p₀.1) p₀.2, r)
      contMDiffAt_fst).prodMk contMDiffAt_snd
  have h := ((ToricCap.contMDiff_capMk.comp (contMDiff_tubeLift r₁ r₂)).contMDiffAt).comp _ hL
  refine h.congr_of_eventuallyEq ?_
  have hmem : (L.source ×ˢ (Set.univ : Set Collar)) ∈
      𝓝 (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ p₀.1) p₀.2, r) :=
    (L.open_source.prod isOpen_univ).mem_nhds ⟨hloc.localInverse_mem_source, trivial⟩
  filter_upwards [hmem] with w hw
  obtain ⟨w₁, w₂⟩ := w
  have hw₁ := hloc.localInverse_right_inv hw.1
  simp only [Function.comp_apply]
  rw [← residueCollar_projection]
  exact congrArg (fun z => residueCollar r₁ r₂ (z, w₂)) hw₁.symm


private theorem residueCollar_isOpenEmbedding (r₁ r₂ : ℤ) : IsOpenEmbedding (residueCollar r₁ r₂) :=
  ToricCap.collar_isOpenEmbedding.comp
    ((boundaryHomeomorph r₁ r₂).prodCongr (Homeomorph.refl Collar)).isOpenEmbedding

private theorem range_residueCollar (r₁ r₂ : ℤ) :
    Set.range (residueCollar r₁ r₂) = ToricCap.torusPart := by
  rw [← range_collar]
  change Set.range (ToricCap.collar ∘
    ((boundaryHomeomorph r₁ r₂).prodCongr (Homeomorph.refl Collar))) = _
  rw [Set.range_comp, Homeomorph.range_coe, Set.image_univ]

/-- The boundary parameters `(x, s)` of the local logarithmic section near `u₀`. -/
private def localBoundary (r₁ r₂ : ℤ) (u₀ w₀ u : Fin 3 → ℂ) : (Fin 4 → ℝ) × ℝ :=
  ((ToricCap.localParam u₀ w₀ u).1 +
      cuspPolynomial (residueCuspShift r₁ r₂) (ToricCap.localParam u₀ w₀ u).2.1 +
      ToricCap.isotopy (ToricCap.localParam u₀ w₀ u).2.1,
    (ToricCap.localParam u₀ w₀ u).2.1)

private theorem contDiffAt_localBoundary (r₁ r₂ : ℤ) {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0)
    (hw₀ : ∀ k, Complex.exp (w₀ k) = u₀ k) (hu : u ∈ ToricCap.goodSet u₀) :
    ContDiffAt ℝ ∞ (localBoundary r₁ r₂ u₀ w₀) u := by
  have hp := ToricCap.contDiffAt_localParam hu₀ hu.1.1 hw₀ hu.1.2 hu.2
  have hx : ContDiffAt ℝ ∞ (fun u => (ToricCap.localParam u₀ w₀ u).1) u := contDiffAt_fst.comp u hp
  have hs : ContDiffAt ℝ ∞ (fun u => (ToricCap.localParam u₀ w₀ u).2.1) u :=
    contDiffAt_fst.comp u (contDiffAt_snd.comp u hp)
  exact ((hx.add ((contDiff_cuspPolynomial _).contDiffAt.comp u hs)).add
    (ToricCap.contDiff_isotopy.contDiffAt.comp u hs)).prodMk hs

/-- The local logarithmic section is a section of the collar. -/
private theorem residueCollar_localBoundary (r₁ r₂ : ℤ) {u₀ w₀ : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0)
    (hw₀ : ∀ k, Complex.exp (w₀ k) = u₀ k) {y : ToricCap.Tube} (hy : ToricCap.height y.1 ≠ 0)
    (hu : ToricCap.torusCoordMap y.1 ∈ ToricCap.goodSet u₀) :
    ∃ h : 0 < (ToricCap.localParam u₀ w₀ (ToricCap.torusCoordMap y.1)).2.2 ∧
        (ToricCap.localParam u₀ w₀ (ToricCap.torusCoordMap y.1)).2.2 < 1,
      residueCollar r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂)
        (integerLattice.mkQ (localBoundary r₁ r₂ u₀ w₀ (ToricCap.torusCoordMap y.1)).1)
        (localBoundary r₁ r₂ u₀ w₀ (ToricCap.torusCoordMap y.1)).2,
        ⟨_, h⟩) = ToricCap.capMk y := by
  set u := ToricCap.torusCoordMap y.1
  have hr := ToricCap.localParam_radius_eq (w₀ := w₀) hu₀ hu.1.1 hw₀
  refine ⟨⟨hr ▸ norm_pos_iff.mpr (hu.1.1 2), hr ▸ hu.1.2⟩, ?_⟩
  rw [residueCollar_point, residueCollarLift, ToricCap.collarLift]
  congr 1
  apply Subtype.ext
  rw [ToricCap.collarTube_val]
  have hx : ∀ a b c : Fin 4 → ℝ, a + b + c - b - c = a := fun a b c => by abel
  simp only [localBoundary, hx]
  rw [show ((ToricCap.localParam u₀ w₀ u).1, (ToricCap.localParam u₀ w₀ u).2.1,
      (ToricCap.localParam u₀ w₀ u).2.2) = ToricCap.localParam u₀ w₀ u from rfl,
    ToricCap.affineParam_localParam hu₀ hu.1.1 hw₀ hu.1.2, ToricCap.torusMk_torusCoordMap hy]

private theorem capMk_torusTube : ToricCap.capMk '' ToricCap.torusTube = ToricCap.torusPart := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hp
    obtain ⟨y, rfl⟩ := ToricCap.capMk_surjective p
    exact ⟨y, hp, rfl⟩

/-- The residue boundary collar is an open embedding onto the torus part of the cap and a local
diffeomorphism. -/
theorem residue_collar_geometry (r₁ r₂ : ℤ) :
  IsOpenEmbedding (residueCollar r₁ r₂) ∧
  Set.range (residueCollar r₁ r₂)=ToricCap.torusPart ∧
  IsLocalDiffeomorph ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
    (𝓘(ℝ,ModelSpace)) ∞ (residueCollar r₁ r₂) := by
  have hemb := residueCollar_isOpenEmbedding r₁ r₂
  have hrange := range_residueCollar r₁ r₂
  refine ⟨hemb, hrange, ?_⟩
  set e := hemb.toOpenPartialHomeomorph (residueCollar r₁ r₂) with he
  have hinv : ContMDiffOn (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ e.symm
      ToricCap.torusPart := by
    refine CoveringQuotient.contMDiffOn_of_comp_of_image ToricCap.isQuotientCoveringMap_capMk
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ ToricCap.contMDiff_tube_smul
      (isOpen_ne_fun ToricCap.continuous_capHeight continuous_const) ToricCap.isOpen_torusTube
      capMk_torusTube ?_
    intro y₀ hy₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨u₀, hu₀, hu₀y⟩ := ToricCap.exists_torusMk_of_height_ne_zero hy₀
    have hu₀2 : ‖u₀ 2‖ < 1 := by
      have h : ‖ToricCap.height y₀.1‖ < 1 := y₀.2
      rwa [← hu₀y, ToricCap.height_torusMk hu₀] at h
    obtain ⟨⟨x₀, s₀, r₀⟩, _, _, hp₀⟩ := ToricCap.exists_affineParam_eq hu₀ hu₀2
    set w₀ : Fin 3 → ℂ := ToricCap.logParam (x₀ + ToricCap.isotopy s₀, s₀, r₀) with hw₀def
    have hw₀ : ∀ k, Complex.exp (w₀ k) = u₀ k := fun k => by rw [← hp₀]; rfl
    have hu₀good : ToricCap.torusCoordMap y₀.1 ∈ ToricCap.goodSet u₀ := by
      rw [← hu₀y, ToricCap.torusCoordMap_torusMk hu₀]
      exact ⟨⟨hu₀, hu₀2⟩, ToricCap.self_mem_branchDom hu₀⟩
    have hval : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
        (fun y : ToricCap.Tube => ToricCap.torusCoordMap y.1) y₀ :=
      (ToricCap.contMDiffAt_torusCoordMap hy₀).comp y₀ ToricCap.contMDiff_tube_val.contMDiffAt
    have hnear : ∀ᶠ y in 𝓝 y₀, y ∈ ToricCap.torusTube ∧
        ToricCap.torusCoordMap y.1 ∈ ToricCap.goodSet u₀ :=
      Filter.Eventually.and (ToricCap.isOpen_torusTube.mem_nhds hy₀)
        (hval.continuousAt.preimage_mem_nhds ((ToricCap.isOpen_goodSet u₀).mem_nhds hu₀good))
    have hsymm : ∀ y : ToricCap.Tube, y ∈ ToricCap.torusTube →
        ToricCap.torusCoordMap y.1 ∈ ToricCap.goodSet u₀ →
        (e.symm (ToricCap.capMk y)).1 = nativeData.point (residueCuspShift r₁ r₂)
          (integerLattice.mkQ (localBoundary r₁ r₂ u₀ w₀ (ToricCap.torusCoordMap y.1)).1)
          (localBoundary r₁ r₂ u₀ w₀ (ToricCap.torusCoordMap y.1)).2 ∧
        ((e.symm (ToricCap.capMk y)).2 : ℝ) =
          (ToricCap.localParam u₀ w₀ (ToricCap.torusCoordMap y.1)).2.2 := by
      intro y hy hu
      obtain ⟨h, hcol⟩ := residueCollar_localBoundary r₁ r₂ hu₀ hw₀ hy hu
      rw [← hcol, he, hemb.toOpenPartialHomeomorph_left_inv]
      exact ⟨rfl, rfl⟩
    have h1 : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞
        (fun y => (e.symm (ToricCap.capMk y)).1) y₀ := by
      have hb := (contDiffAt_localBoundary r₁ r₂ hu₀ hw₀ hu₀good).contMDiffAt.comp y₀ hval
      refine (((nativeData.total_smooth (residueCuspShift r₁ r₂)).2.contMDiff.contMDiffAt).comp y₀
        hb).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with y hy
      exact (hsymm y hy.1 hy.2).1
    have h2 : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ℝ)) ∞
        (fun y => (e.symm (ToricCap.capMk y)).2) y₀ := by
      refine (ContMDiffAt.subtypeVal_comp_iff
        (⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)
        (fun y => (e.symm (ToricCap.capMk y)).2) y₀).mp ?_
      have hp := ToricCap.contDiffAt_localParam (w₀ := w₀) hu₀ hu₀good.1.1 hw₀ hu₀good.1.2
        hu₀good.2
      have hr : ContDiffAt ℝ ∞ (fun u => (ToricCap.localParam u₀ w₀ u).2.2)
          (ToricCap.torusCoordMap y₀.1) := contDiffAt_snd.comp _ (contDiffAt_snd.comp _ hp)
      refine (hr.contMDiffAt.comp y₀ hval).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with y hy
      exact (hsymm y hy.1 hy.2).2
    exact h1.prodMk h2
  let Φ : PartialDiffeomorph ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace))
      (ResidueBoundary r₁ r₂ × Collar) ToricCap.Cap ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_residueCollar r₁ r₂).contMDiffOn
      contMDiffOn_invFun := by
        have ht : e.target = ToricCap.torusPart := by
          rw [he, hemb.toOpenPartialHomeomorph_target, hrange]
        change ContMDiffOn _ _ ∞ e.symm e.target
        rw [ht]
        exact hinv }
  intro x
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  change x ∈ e.source
  rw [he, hemb.toOpenPartialHomeomorph_source]
  trivial

/-- Along the collar the cap height is `exp (log r + 2πi s)`. -/
theorem residue_collar_height (r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
  ToricCap.capHeight (residueCollarLift r₁ r₂ x s r)=
    Complex.exp ((Real.log (r:ℝ):ℂ)+2*Real.pi*Complex.I*s) := by
  rw [residueCollarLift, ToricCap.capHeight_collarLift, ToricCap.logHeight]
  congr 1
  ring

/-- The cusp lift of the residue datum has affine part the residue cusp shift. -/
theorem residue_lift_word (r₁ r₂ : ℤ) :
  (residueData r₁ r₂).cuspShift=residueCuspShift r₁ r₂ := by
  have h : (residueData r₁ r₂).linRepReal a₀ = M₀ℝ := paperData_linRepReal_a₀
  rw [LatticeData.cuspShift, LatticeData.productShift, h, residueCuspShift, add_comm]
  rfl

end Center.Native.Algebra.SmoothFillingGauge
