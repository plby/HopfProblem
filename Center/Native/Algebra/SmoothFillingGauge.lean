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
import Lib.Topology.Equivariant.TranslationCocycles
import Lib.GroupTheory.AffineCharge
import Lib.Geometry.Manifold.Toric.BlockShear
import Center.Native.Complex.NaturalCusp
import Center.Native.Complex.Fan
import Center.Native.Complex.PeriodicFan
import Lib.Geometry.Complex.Cusp.BlockSignReindex
import Center.Native.Complex.FilledCuspComparison
import Lib.Geometry.Manifold.Gluing.TranslationReduction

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

/-- An open embedding that is smooth with smooth inverse on its image is a local
diffeomorphism. -/
private theorem isLocalDiffeomorph_of_isOpenEmbedding {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace N] [ChartedSpace H' N] [Nonempty M] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {f : M → N} (hf : IsOpenEmbedding f)
    (hs : ContMDiff I J ∞ f) (hi : ContMDiffOn J I ∞ (hf.toOpenPartialHomeomorph f).symm
      (Set.range f)) : IsLocalDiffeomorph I J ∞ f := by
  set e := hf.toOpenPartialHomeomorph f with he
  let Φ : PartialDiffeomorph I J M N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hs.contMDiffOn
      contMDiffOn_invFun := by
        change ContMDiffOn J I ∞ e.symm e.target
        rw [he, hf.toOpenPartialHomeomorph_target]
        exact hi }
  intro x
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  change x ∈ e.source
  rw [he, hf.toOpenPartialHomeomorph_source]
  trivial

/-- A map out of the residue boundary times the collar is smooth when its lift to
`(ℝ⁴ × ℝ) × (0,1)` is. -/
private theorem contMDiff_boundary_of_lift (r₁ r₂ : ℤ) {F H N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (J : ModelWithCorners ℝ F H) (g : ResidueBoundary r₁ r₂ × Collar → N)
    (G : ((Fin 4 → ℝ) × ℝ) × Collar → N)
    (hG : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) J ∞ G)
    (hg : ∀ q : ((Fin 4 → ℝ) × ℝ) × Collar,
      g (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ q.1.1) q.1.2, q.2) = G q) :
    ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) J ∞ g := by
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
  refine ((hG.contMDiffAt).comp _ hL).congr_of_eventuallyEq ?_
  have hmem : (L.source ×ˢ (Set.univ : Set Collar)) ∈
      𝓝 (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ p₀.1) p₀.2, r) :=
    (L.open_source.prod isOpen_univ).mem_nhds ⟨hloc.localInverse_mem_source, trivial⟩
  filter_upwards [hmem] with w hw
  obtain ⟨w₁, w₂⟩ := w
  have hw₁ := hloc.localInverse_right_inv hw.1
  simp only [Function.comp_apply]
  rw [← hg]
  exact congrArg (fun z => g (z, w₂)) hw₁.symm

private theorem contMDiff_residueCollar (r₁ r₂ : ℤ) :
    ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace)) ∞ (residueCollar r₁ r₂) :=
  contMDiff_boundary_of_lift r₁ r₂ _ _ (ToricCap.capMk ∘ tubeLift r₁ r₂)
    (ToricCap.contMDiff_capMk.comp (contMDiff_tubeLift r₁ r₂)) (residueCollar_projection r₁ r₂)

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
  refine isLocalDiffeomorph_of_isOpenEmbedding hemb (contMDiff_residueCollar r₁ r₂) ?_
  rw [hrange]
  exact hinv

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

/-! ### The open shear comparison and the residue cusp end -/

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations
attribute [local instance] _root_.MappingTorus.LatticeModel.Data.totalChartedSpace

/-- The fibrewise linear map `(b, x) ↦ (b, S x)` of `ℍ × ℝ⁴`. -/
private def totalLinear (S T : M4) (hST : S * T = 1) (hTS : T * S = 1) : Total 4 ≃ₜ Total 4 :=
  (Homeomorph.refl UpperHalfPlane).prodCongr (linearHomeo S T hST hTS)

private theorem totalLinear_apply (S T : M4) (hST : S * T = 1) (hTS : T * S = 1) (p : Total 4) :
    totalLinear S T hST hTS p = (p.1, (realMat S).mulVec p.2) := rfl

private theorem totalLinear_symm_apply (S T : M4) (hST : S * T = 1) (hTS : T * S = 1)
    (p : Total 4) : (totalLinear S T hST hTS).symm p = (p.1, (realMat T).mulVec p.2) := rfl

private theorem realMat_mulVec_cancel (S T : M4) (hST : S * T = 1) (x : E 4) :
    (realMat S).mulVec ((realMat T).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, ← realMat_mul, hST, realMat_one, Matrix.one_mulVec]

private theorem realVec_nsmul (k : ℕ) (l : Fin 4 → ℤ) : realVec (k • l) = (k : ℝ) • realVec l := by
  funext i; simp [realVec]

/-- Conjugation by a fibrewise integral linear map intertwining the monodromies and moving the
finite vectors by multiples of their orders maps the deck group into the deck group. -/
private theorem conj_mem_deckGroup {D D' : LatticeData 4} (S T : M4) (hST : S * T = 1)
    (hTS : T * S = 1) (h₁ : S * D.A₁ = D'.A₁ * S) (h₂ : S * D.A₂ = D'.A₂ * S)
    (l₁ l₂ : Fin 4 → ℤ) (hv₁ : S.mulVec D.v₁ = D'.v₁ + 3 • l₁)
    (hv₂ : S.mulVec D.v₂ = D'.v₂ + 4 • l₂) {g : Total 4 ≃ₜ Total 4} (hg : g ∈ D.DeckGroup) :
    totalLinear S T hST hTS * g * (totalLinear S T hST hTS)⁻¹ ∈ D'.DeckGroup := by
  set Φ := totalLinear S T hST hTS with hΦ
  have hlift : ∀ (A A' : M4) (v v' l : Fin 4 → ℤ) (k : ℕ) (hk : (k : ℝ) ≠ 0),
      S * A = A' * S → S.mulVec v = v' + k • l → ∀ x : E 4,
      (realMat S).mulVec ((realMat A).mulVec ((realMat T).mulVec x) + (1 / (k : ℝ)) • realVec v) =
        (realMat A').mulVec x + (1 / (k : ℝ)) • realVec v' + realVec l := by
    intro A A' v v' l k hk hA hv x
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← realMat_mul, ← realMat_mul,
      hA, mul_assoc, hST, mul_one, Matrix.mulVec_smul, realMat_mulVec_realVec, hv, realVec_add,
      realVec_nsmul, smul_add, smul_smul, one_div, inv_mul_cancel₀ hk, one_smul, add_assoc]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, rfl⟩ | hx
    · have : Φ * translationHomeo l * Φ⁻¹ = translationHomeo (S.mulVec l) := by
        refine Homeomorph.ext fun p => ?_
        change Φ (translationHomeo l (Φ.symm p)) = _
        rw [hΦ, totalLinear_symm_apply, translationHomeo_apply, totalLinear_apply,
          translationHomeo_apply, Matrix.mulVec_add, realMat_mulVec_cancel S T hST,
          realMat_mulVec_realVec]
      rw [this]
      exact D'.translationHomeo_mem _
    · rcases hx with rfl | hx
      · have : Φ * D.liftHomeo₁ * Φ⁻¹ = translationHomeo l₁ * D'.liftHomeo₁ := by
          refine Homeomorph.ext fun p => ?_
          change Φ (D.liftHomeo₁ (Φ.symm p)) = translationHomeo l₁ (D'.liftHomeo₁ p)
          rw [hΦ, totalLinear_symm_apply, LatticeData.liftHomeo₁_apply, totalLinear_apply,
            LatticeData.liftHomeo₁_apply, translationHomeo_apply]
          refine Prod.ext rfl ?_
          simp only [LatticeData.shift₁]
          exact hlift _ _ _ _ _ 3 (by norm_num) h₁ hv₁ p.2
        rw [this]
        exact mul_mem (D'.translationHomeo_mem _) D'.liftHomeo₁_mem
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have : Φ * D.liftHomeo₂ * Φ⁻¹ = translationHomeo l₂ * D'.liftHomeo₂ := by
          refine Homeomorph.ext fun p => ?_
          change Φ (D.liftHomeo₂ (Φ.symm p)) = translationHomeo l₂ (D'.liftHomeo₂ p)
          rw [hΦ, totalLinear_symm_apply, LatticeData.liftHomeo₂_apply, totalLinear_apply,
            LatticeData.liftHomeo₂_apply, translationHomeo_apply]
          refine Prod.ext rfl ?_
          simp only [LatticeData.shift₂]
          exact hlift _ _ _ _ _ 4 (by norm_num) h₂ hv₂ p.2
        rw [this]
        exact mul_mem (D'.translationHomeo_mem _) D'.liftHomeo₂_mem
  | one => simp
  | mul x y _ _ hx hy =>
    have : Φ * (x * y) * Φ⁻¹ = (Φ * x * Φ⁻¹) * (Φ * y * Φ⁻¹) := by group
    rw [this]
    exact mul_mem hx hy
  | inv x _ hx =>
    have : Φ * x⁻¹ * Φ⁻¹ = (Φ * x * Φ⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem hx


/-- The map of open centers induced by a homeomorphism of `ℍ × ℝ⁴` conjugating the deck groups. -/
private def quotMap (D D' : LatticeData 4) (Φ : Total 4 ≃ₜ Total 4)
    (hconj : ∀ g ∈ D.DeckGroup, Φ * g * Φ⁻¹ ∈ D'.DeckGroup) : D.OpenCenter → D'.OpenCenter :=
  Quotient.map' Φ fun p q h => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    refine MulAction.mem_orbit_iff.mpr ⟨⟨_, hconj g g.2⟩, ?_⟩
    change (Φ * (g : Total 4 ≃ₜ Total 4) * Φ⁻¹) (Φ q) = Φ p
    rw [← hg]
    simp [LatticeData.deckGroup_smul_def]

private theorem continuous_quotMap (D D' : LatticeData 4) (Φ : Total 4 ≃ₜ Total 4)
    (hconj : ∀ g ∈ D.DeckGroup, Φ * g * Φ⁻¹ ∈ D'.DeckGroup) : Continuous (quotMap D D' Φ hconj) :=
  Φ.continuous.quotient_map' _

/-- The map of open centers induced by a fibrewise linear map conjugating the deck groups. -/
private def openMap (D D' : LatticeData 4) (S T : M4) (hST : S * T = 1) (hTS : T * S = 1)
    (hconj : ∀ g ∈ D.DeckGroup,
      totalLinear S T hST hTS * g * (totalLinear S T hST hTS)⁻¹ ∈ D'.DeckGroup) :
    D.OpenCenter → D'.OpenCenter :=
  quotMap D D' (totalLinear S T hST hTS) hconj

private theorem openMap_mk (D D' : LatticeData 4) (S T : M4) (hST : S * T = 1) (hTS : T * S = 1)
    (hconj : ∀ g ∈ D.DeckGroup,
      totalLinear S T hST hTS * g * (totalLinear S T hST hTS)⁻¹ ∈ D'.DeckGroup) (p : Total 4) :
    openMap D D' S T hST hTS hconj (D.openCenterMk p) =
      D'.openCenterMk (p.1, (realMat S).mulVec p.2) := rfl

/-- The homeomorphism of open centers induced by an invertible fibrewise linear map conjugating
the deck groups both ways. -/
private def openHomeo (D D' : LatticeData 4) (S T : M4) (hST : S * T = 1) (hTS : T * S = 1)
    (hconj : ∀ g ∈ D.DeckGroup,
      totalLinear S T hST hTS * g * (totalLinear S T hST hTS)⁻¹ ∈ D'.DeckGroup)
    (hconj' : ∀ g ∈ D'.DeckGroup,
      totalLinear T S hTS hST * g * (totalLinear T S hTS hST)⁻¹ ∈ D.DeckGroup) :
    D.OpenCenter ≃ₜ D'.OpenCenter where
  toFun := openMap D D' S T hST hTS hconj
  invFun := openMap D' D T S hTS hST hconj'
  left_inv x := by
    induction x using Quotient.inductionOn' with
    | h p =>
      change D.openCenterMk (p.1, (realMat T).mulVec ((realMat S).mulVec p.2)) = D.openCenterMk p
      rw [realMat_mulVec_cancel T S hTS]
  right_inv x := by
    induction x using Quotient.inductionOn' with
    | h p =>
      change D'.openCenterMk (p.1, (realMat S).mulVec ((realMat T).mulVec p.2)) = D'.openCenterMk p
      rw [realMat_mulVec_cancel S T hST]
  continuous_toFun := continuous_quotMap D D' _ hconj
  continuous_invFun := continuous_quotMap D' D _ hconj'

private theorem contMDiff_totalLinear (S T : M4) (hST : S * T = 1) (hTS : T * S = 1) :
    ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (totalLinear S T hST hTS) := by
  rw [contMDiff_into_total_iff]
  refine contMDiff_of_total (modelWithCornersSelf ℝ ModelSpace)
    (G := fun w => tripleEquiv (w 0, fibreEquiv ((realMat S).mulVec (fibreEquiv.symm (w 1, w 2)))))
    (ContDiff.contMDiff ?_).contMDiffOn fun p => ?_
  · refine tripleEquiv.contDiff.comp ((contDiff_apply ℝ ℂ 0).prodMk ?_)
    refine fibreEquiv.contDiff.comp ?_
    refine (Matrix.mulVecLin (realMat S)).toContinuousLinearMap.contDiff.comp ?_
    exact fibreEquiv.symm.contDiff.comp ((contDiff_apply ℝ ℂ 1).prodMk (contDiff_apply ℝ ℂ 2))
  · simp only [Function.comp_apply, totalChart, totalLinear_apply, tripleEquiv_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply]

/-- The induced map of open centers is smooth for the covering-quotient charts. -/
private theorem contMDiff_quotMap {D D' : LatticeData 4}
    (hq : IsQuotientCoveringMap D.openCenterMk D.DeckGroup)
    (hq' : IsQuotientCoveringMap D'.openCenterMk D'.DeckGroup)
    (hG' : ∀ g : D'.DeckGroup,
      ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (fun x : Total 4 => g • x))
    (Φ : Total 4 ≃ₜ Total 4) (hΦ : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ Φ)
    (hconj : ∀ g ∈ D.DeckGroup, Φ * g * Φ⁻¹ ∈ D'.DeckGroup) :
    letI := CoveringQuotient.chartedSpace (E := ModelSpace) hq
    letI := CoveringQuotient.chartedSpace (E := ModelSpace) hq'
    ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (quotMap D D' Φ hconj) := by
  let _ := CoveringQuotient.chartedSpace (E := ModelSpace) hq
  let _ := CoveringQuotient.chartedSpace (E := ModelSpace) hq'
  exact CoveringQuotient.contMDiff_of_comp hq (𝓘(ℝ,ModelSpace)) ∞
    ((CoveringQuotient.contMDiff_project hq' ∞ hG').comp hΦ)

/-- The open-center map is smooth for the covering-quotient charts. -/
private theorem contMDiff_openMap {D D' : LatticeData 4}
    (hq : IsQuotientCoveringMap D.openCenterMk D.DeckGroup)
    (hq' : IsQuotientCoveringMap D'.openCenterMk D'.DeckGroup)
    (hG' : ∀ g : D'.DeckGroup,
      ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (fun x : Total 4 => g • x))
    (S T : M4) (hST : S * T = 1) (hTS : T * S = 1)
    (hconj : ∀ g ∈ D.DeckGroup,
      totalLinear S T hST hTS * g * (totalLinear S T hST hTS)⁻¹ ∈ D'.DeckGroup) :
    letI := CoveringQuotient.chartedSpace (E := ModelSpace) hq
    letI := CoveringQuotient.chartedSpace (E := ModelSpace) hq'
    ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (openMap D D' S T hST hTS hconj) :=
  contMDiff_quotMap hq hq' hG' _ (contMDiff_totalLinear S T hST hTS) hconj

private theorem shearMatrix_mul_neg (z : ℤ) : shearMatrix z * shearMatrix (-z) = 1 := by
  rw [(native_shear z (-z) 0 0).1, add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix]

private theorem shearMatrix_neg_mul (z : ℤ) : shearMatrix (-z) * shearMatrix z = 1 := by
  simpa using shearMatrix_mul_neg (-z)

private theorem fillingVector_add_mul (i : Fin 2) (a m : ℤ) (k : ℕ) :
    fillingVector i (a + k * m) = fillingVector i a + k • (m • deltaVector) := by
  simp only [fillingVector]
  rw [add_smul, add_assoc, mul_smul, natCast_zsmul]


private theorem shear_conj (r₁ r₂ z : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData r₁ r₂).DeckGroup) :
    totalLinear (shearMatrix z) (shearMatrix (-z)) (shearMatrix_mul_neg z) (shearMatrix_neg_mul z) *
      g * (totalLinear (shearMatrix z) (shearMatrix (-z)) (shearMatrix_mul_neg z)
        (shearMatrix_neg_mul z))⁻¹ ∈ (residueData (r₁-z) (r₂+z)).DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (native_shear z 0 0 0).2.1 (native_shear z 0 0 0).2.2.1 0 0
    (by rw [smul_zero, add_zero]; exact (shear_fillings z r₁ r₂).1)
    (by rw [smul_zero, add_zero]; exact (shear_fillings z r₁ r₂).2) hg

private theorem shear_conj_symm (r₁ r₂ z : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData (r₁-z) (r₂+z)).DeckGroup) :
    totalLinear (shearMatrix (-z)) (shearMatrix z) (shearMatrix_neg_mul z) (shearMatrix_mul_neg z) *
      g * (totalLinear (shearMatrix (-z)) (shearMatrix z) (shearMatrix_neg_mul z)
        (shearMatrix_mul_neg z))⁻¹ ∈ (residueData r₁ r₂).DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (native_shear (-z) 0 0 0).2.1 (native_shear (-z) 0 0 0).2.2.1 0 0
    (by
      rw [smul_zero, add_zero]
      refine ((shear_fillings (-z) (r₁-z) (r₂+z)).1).trans ?_
      rw [sub_neg_eq_add, sub_add_cancel]; rfl)
    (by
      rw [smul_zero, add_zero]
      refine ((shear_fillings (-z) (r₁-z) (r₂+z)).2).trans ?_
      rw [add_neg_cancel_right]; rfl) hg

/-- The open shear `[b, x] ↦ [b, S_z x]` from the residues `(r₁, r₂)` to `(r₁ - z, r₂ + z)`. -/
def openShear (r₁ r₂ z : ℤ) :
  (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
    (residueData (r₁-z) (r₂+z)).OpenCenter :=
  { toEquiv := (openHomeo (residueData r₁ r₂) (residueData (r₁-z) (r₂+z)) (shearMatrix z)
      (shearMatrix (-z)) (shearMatrix_mul_neg z) (shearMatrix_neg_mul z)
      (fun _ hg => shear_conj r₁ r₂ z hg) (fun _ hg => shear_conj_symm r₁ r₂ z hg)).toEquiv
    contMDiff_toFun := contMDiff_openMap (residueHypotheses r₁ r₂).isQuotientCoveringMap
      (residueHypotheses (r₁-z) (r₂+z)).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => shear_conj r₁ r₂ z hg)
    contMDiff_invFun := contMDiff_openMap (residueHypotheses (r₁-z) (r₂+z)).isQuotientCoveringMap
      (residueHypotheses r₁ r₂).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => shear_conj_symm r₁ r₂ z hg) }

theorem openShear_point (r₁ r₂ z : ℤ) (b : UpperHalfPlane) (x : Fin 4 → ℝ) :
  openShear r₁ r₂ z ((residueData r₁ r₂).openCenterMk (b,x))=
    (residueData (r₁-z) (r₂+z)).openCenterMk (b,(realMat (shearMatrix z)).mulVec x) := rfl

private theorem normalize_conj (r₁ r₂ : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData r₁ r₂).DeckGroup) :
    totalLinear (shearMatrix (4*r₁+3*r₂)) (shearMatrix (-(4*r₁+3*r₂)))
      (shearMatrix_mul_neg _) (shearMatrix_neg_mul _) * g *
      (totalLinear (shearMatrix (4*r₁+3*r₂)) (shearMatrix (-(4*r₁+3*r₂)))
        (shearMatrix_mul_neg _) (shearMatrix_neg_mul _))⁻¹ ∈ paperData.DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (native_shear _ 0 0 0).2.1 (native_shear _ 0 0 0).2.2.1
    ((-(r₁+r₂)) • deltaVector) ((r₁+r₂) • deltaVector)
    (by
      refine ((shear_fillings _ r₁ r₂).1).trans ?_
      rw [show r₁ - (4*r₁+3*r₂) = 0 + ((3:ℕ):ℤ) * (-(r₁+r₂)) by push_cast; ring,
        fillingVector_add_mul]
      simp [fillingVector])
    (by
      refine ((shear_fillings _ r₁ r₂).2).trans ?_
      rw [show r₂ + (4*r₁+3*r₂) = 0 + ((4:ℕ):ℤ) * (r₁+r₂) by push_cast; ring,
        fillingVector_add_mul]
      simp [fillingVector]) hg

private theorem normalize_conj_symm (r₁ r₂ : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ paperData.DeckGroup) :
    totalLinear (shearMatrix (-(4*r₁+3*r₂))) (shearMatrix (4*r₁+3*r₂))
      (shearMatrix_neg_mul _) (shearMatrix_mul_neg _) * g *
      (totalLinear (shearMatrix (-(4*r₁+3*r₂))) (shearMatrix (4*r₁+3*r₂))
        (shearMatrix_neg_mul _) (shearMatrix_mul_neg _))⁻¹ ∈ (residueData r₁ r₂).DeckGroup := by
  have h₀ : ∀ i : Fin 2, (if i = 0 then v₁ else v₂) = fillingVector i 0 := fun i => by
    simp [fillingVector]
  refine conj_mem_deckGroup _ _ _ _ (native_shear _ 0 0 0).2.1 (native_shear _ 0 0 0).2.2.1
    ((r₁+r₂) • deltaVector) ((-(r₁+r₂)) • deltaVector) ?_ ?_ hg
  · refine (congrArg _ (h₀ 0)).trans (((shear_fillings _ 0 0).1).trans ?_)
    rw [show (0:ℤ) - -(4*r₁+3*r₂) = r₁ + ((3:ℕ):ℤ) * (r₁+r₂) by push_cast; ring,
      fillingVector_add_mul]
    rfl
  · refine (congrArg _ (h₀ 1)).trans (((shear_fillings _ 0 0).2).trans ?_)
    rw [show (0:ℤ) + -(4*r₁+3*r₂) = r₂ + ((4:ℕ):ℤ) * (-(r₁+r₂)) by push_cast; ring,
      fillingVector_add_mul]
    rfl

/-- The normalizing shear `[b, x] ↦ [b, S_{4r₁+3r₂} x]` onto the native open center. -/
def normalizeOpen (r₁ r₂ : ℤ) :
  (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ OpenCenter :=
  { toEquiv := (openHomeo (residueData r₁ r₂) paperData (shearMatrix (4*r₁+3*r₂))
      (shearMatrix (-(4*r₁+3*r₂))) (shearMatrix_mul_neg _) (shearMatrix_neg_mul _)
      (fun _ hg => normalize_conj r₁ r₂ hg) (fun _ hg => normalize_conj_symm r₁ r₂ hg)).toEquiv
    contMDiff_toFun := contMDiff_openMap (residueHypotheses r₁ r₂).isQuotientCoveringMap
      isQuotientCoveringMap_openCenterMk contMDiff_deck_smul _ _ _ _
      (fun _ hg => normalize_conj r₁ r₂ hg)
    contMDiff_invFun := contMDiff_openMap isQuotientCoveringMap_openCenterMk
      (residueHypotheses r₁ r₂).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => normalize_conj_symm r₁ r₂ hg) }

theorem normalizeOpen_point (r₁ r₂ : ℤ) (b : UpperHalfPlane) (x : Fin 4 → ℝ) :
  normalizeOpen r₁ r₂ ((residueData r₁ r₂).openCenterMk (b,x))=
    openCenterMk (b,(realMat (shearMatrix (4*r₁+3*r₂))).mulVec x) := rfl

/-- Both comparisons cover the identity of the base orbifold. -/
theorem open_comparisons_base (r₁ r₂ z : ℤ) :
  (∀ x, (residueData (r₁-z) (r₂+z)).baseProjection (openShear r₁ r₂ z x)=
    (residueData r₁ r₂).baseProjection x) ∧
  ∀ x, baseProjection (normalizeOpen r₁ r₂ x)=(residueData r₁ r₂).baseProjection x := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨⟨b, y⟩, rfl⟩ := Quotient.mk_surjective x
    change (residueData (r₁-z) (r₂+z)).baseProjection
      (openShear r₁ r₂ z ((residueData r₁ r₂).openCenterMk (b, y))) =
      (residueData r₁ r₂).baseProjection ((residueData r₁ r₂).openCenterMk (b, y))
    rw [openShear_point, LatticeData.baseProjection_mk, LatticeData.baseProjection_mk]
  · obtain ⟨⟨b, y⟩, rfl⟩ := Quotient.mk_surjective x
    change baseProjection (normalizeOpen r₁ r₂ ((residueData r₁ r₂).openCenterMk (b, y))) =
      (residueData r₁ r₂).baseProjection ((residueData r₁ r₂).openCenterMk (b, y))
    rw [normalizeOpen_point, LatticeData.baseProjection_mk]
    exact LatticeData.baseProjection_mk paperData _


private theorem realMat_shear_mulVec (z : ℤ) (x : Fin 4 → ℝ) :
    (realMat (shearMatrix z)).mulVec x = ![x 0, x 1, x 2, x 3 - z * x 0] := by
  funext i
  fin_cases i <;> simp [realMat, shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- The shear `S_z` as a self-intertwiner of the native lattice datum. -/
private def shearIntertwiner (z : ℤ) :
    _root_.MappingTorus.LatticeModel.Data.Intertwiner nativeData nativeData where
  realMap := LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Matrix.mulVecLin (realMat (shearMatrix z))
      invFun := (realMat (shearMatrix (-z))).mulVec
      left_inv := fun x => realMat_mulVec_cancel _ _ (shearMatrix_neg_mul z) x
      right_inv := fun x => realMat_mulVec_cancel _ _ (shearMatrix_mul_neg z) x }
  latticeMap :=
    { toFun := fun x => ⟨(realMat (shearMatrix z)).mulVec x, by
        obtain ⟨l, hl⟩ := (mem_integerLattice _).mp x.2
        have hx : (x : Fin 4 → ℝ) = realVec l := funext hl
        refine (mem_integerLattice _).mpr ⟨(shearMatrix z).mulVec l, fun i => ?_⟩
        rw [hx, realMat_mulVec_realVec]; rfl⟩
      invFun := fun x => ⟨(realMat (shearMatrix (-z))).mulVec x, by
        obtain ⟨l, hl⟩ := (mem_integerLattice _).mp x.2
        have hx : (x : Fin 4 → ℝ) = realVec l := funext hl
        refine (mem_integerLattice _).mpr ⟨(shearMatrix (-z)).mulVec l, fun i => ?_⟩
        rw [hx, realMat_mulVec_realVec]; rfl⟩
      map_add' := fun x y => Subtype.ext (by
        change (realMat (shearMatrix z)).mulVec ((x + y : integerLattice) : Fin 4 → ℝ) =
          (realMat (shearMatrix z)).mulVec x + (realMat (shearMatrix z)).mulVec y
        rw [Submodule.coe_add, Matrix.mulVec_add])
      map_smul' := fun a x => Subtype.ext (by
        change (realMat (shearMatrix z)).mulVec ((a • x : integerLattice) : Fin 4 → ℝ) =
          a • (realMat (shearMatrix z)).mulVec x
        rw [Submodule.coe_smul, Matrix.mulVec_smul])
      left_inv := fun x => Subtype.ext (realMat_mulVec_cancel _ _ (shearMatrix_neg_mul z) x)
      right_inv := fun x => Subtype.ext (realMat_mulVec_cancel _ _ (shearMatrix_mul_neg z) x) }
  latticeMap_apply := fun _ => rfl
  commute := fun x => by
    change (realMat (shearMatrix z)).mulVec (realMonodromy x) =
      realMonodromy ((realMat (shearMatrix z)).mulVec x)
    rw [realMonodromy_apply, realMonodromy_apply, M₀ℝ_mulVec, M₀ℝ_mulVec, realMat_shear_mulVec,
      realMat_shear_mulVec]
    funext i
    fin_cases i <;> simp
    ring

/-- The normalizing shear moves the residue cusp shift to `c₀`. -/
private theorem shear_residueCuspShift (r₁ r₂ : ℤ) :
    (realMat (shearMatrix (4*r₁+3*r₂))).mulVec (residueCuspShift r₁ r₂) = paperData.cuspShift := by
  rw [← residue_cusp_shift_shear, (residue_cusp_shift_formula _ _).1]
  have : (((r₁ - (4*r₁+3*r₂) : ℤ) : ℝ) / 3 + ((r₂ + (4*r₁+3*r₂) : ℤ) : ℝ) / 4) = 0 := by
    push_cast; ring
  rw [this, zero_smul, sub_zero]

private theorem boundaryShear_mem (r₁ r₂ : ℤ) :
    (shearIntertwiner (4*r₁+3*r₂)).realMap (residueCuspShift r₁ r₂) + 0 -
      nativeData.monodromy 0 - paperData.cuspShift ∈ nativeData.lattice := by
  convert zero_mem nativeData.lattice using 1
  rw [map_zero, add_zero, sub_zero]
  exact sub_eq_zero.mpr (shear_residueCuspShift r₁ r₂)

/-- The identification `[x, s] ↦ [S x, s]` of the residue boundary with `A_{M₀, c₀}`. -/
private def boundaryShear (r₁ r₂ : ℤ) :
    ResidueBoundary r₁ r₂ ≃ₜ nativeData.Total paperData.cuspShift :=
  (shearIntertwiner (4*r₁+3*r₂)).affineConjugacy (residueCuspShift r₁ r₂) paperData.cuspShift 0
    (boundaryShear_mem r₁ r₂)

private theorem cuspEnd_mk (y : Fin 4 → ℝ) (s : ℝ) (t : Collar) :
    toricCusp.toCuspCapData.cuspEnd (Quotient.mk'' (toTorus y, s), t) =
      openCenterMk (horoPoint (1/2) (by norm_num) s t, y) := by
  have h := cuspEnd_cuspEndHomeo (1/2) (by norm_num) (horoCoordInv (1/2) (by norm_num) ((y, s), t))
  rw [cuspEndHomeo_apply, cuspEndParamQuot_mk, cuspEndParam, Function.comp_apply, horoCoord_apply,
    horoCoordFun_horoCoordInv] at h
  exact h

/-- The cusp end of the residue open center. -/
def residueEnd (r₁ r₂ : ℤ) : ResidueBoundary r₁ r₂ × Collar → (residueData r₁ r₂).OpenCenter :=
  (normalizeOpen r₁ r₂).symm ∘ toricCusp.toCuspCapData.cuspEnd ∘
    ((boundaryShear r₁ r₂).trans nativeHomeomorph).prodCongr (Homeomorph.refl Collar)

theorem residueEnd_point (r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
  residueEnd r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ x) s,r)=
    (residueData r₁ r₂).openCenterMk (horoPoint (1/2) (by norm_num) s r,x) := by
  change (normalizeOpen r₁ r₂).symm (toricCusp.toCuspCapData.cuspEnd (nativeHomeomorph
    ((shearIntertwiner (4*r₁+3*r₂)).affineConjugacy (residueCuspShift r₁ r₂) paperData.cuspShift 0
      (boundaryShear_mem r₁ r₂) (nativeData.point _ (integerLattice.mkQ x) s)), r)) = _
  rw [MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk]
  rw [MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk, map_zero, add_zero]
  erw [nativeHomeomorph_mk, fibreCoordinates_mk, cuspEnd_mk]
  rw [show openCenterMk (horoPoint (1/2) (by norm_num) s r,
      (shearIntertwiner (4*r₁+3*r₂)).realMap x) =
      normalizeOpen r₁ r₂ ((residueData r₁ r₂).openCenterMk (horoPoint (1/2) (by norm_num) s r, x))
      from (normalizeOpen_point r₁ r₂ _ x).symm, Diffeomorph.symm_apply_apply]


/-- The lift `((x, s), r) ↦ (horoPoint s r, x)` of the residue end to `ℍ × ℝ⁴`. -/
private def endLift (q : ((Fin 4 → ℝ) × ℝ) × Collar) : Total 4 :=
  (horoPoint (1/2) (by norm_num) q.1.2 q.2, q.1.1)

private theorem contMDiff_endLift :
    ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace)) ∞ endLift := by
  rw [contMDiff_into_total_iff]
  have hval : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)) ∞ (Subtype.val : Collar → ℝ) :=
    contMDiff_subtype_val (U := (⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  have hin : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,((Fin 4 → ℝ) × ℝ) × ℝ)) ∞
      (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => (q.1, (q.2 : ℝ))) :=
    ContMDiff.prodMk_space (contMDiff_fst : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞ (Prod.fst : ((Fin 4 → ℝ) × ℝ) × Collar → (Fin 4 → ℝ) × ℝ))
      (hval.comp contMDiff_snd)
  have harg : ContDiffOn ℝ ∞ (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      (((q.1.2 / 2 : ℝ) : ℂ) + (((1/2) / q.2 : ℝ) : ℂ) * Complex.I)) {q | 0 < q.2} := by
    refine ContDiffOn.add (Complex.ofRealCLM.contDiff.comp ?_).contDiffOn
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_const.div contDiffOn_snd fun q hq => (ne_of_gt hq))).mul contDiffOn_const)
    exact (contDiff_snd.comp contDiff_fst).div_const _
  have hG : ContDiffOn ℝ ∞ (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
      tripleEquiv (UpperHalfPlane.mobius cuspCoordMat⁻¹
        (((q.1.2 / 2 : ℝ) : ℂ) + (((1/2) / q.2 : ℝ) : ℂ) * Complex.I), fibreEquiv q.1.1))
      {q | 0 < q.2} := by
    refine tripleEquiv.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
    · refine (UpperHalfPlane.contDiffOn_mobius cuspCoordMat⁻¹).comp harg fun q hq => ?_
      show 0 < (((q.1.2 / 2 : ℝ) : ℂ) + (((1/2) / q.2 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact div_pos (by norm_num) hq
    · exact (fibreEquiv.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  refine (hG.contMDiffOn.comp_contMDiff hin fun q => q.2.2.1).congr fun q => ?_
  simp only [Function.comp_apply, endLift, totalChart, ToricCap.coe_horoPoint]

private theorem residueEnd_isOpenEmbedding (r₁ r₂ : ℤ) : IsOpenEmbedding (residueEnd r₁ r₂) :=
  (normalizeOpen r₁ r₂).symm.toHomeomorph.isOpenEmbedding.comp
    (toricCusp.toCuspCapData.cuspEnd_isOpenEmbedding.comp
      (((boundaryShear r₁ r₂).trans nativeHomeomorph).prodCongr
        (Homeomorph.refl Collar)).isOpenEmbedding)

/-- The horocyclic coordinates of a horoball point give a section of the residue end. -/
private theorem residueEnd_horoParam (r₁ r₂ : ℤ) {p : Total 4} (hp : p.1 ∈ horoball (1/2)) :
    ∃ h : 0 < (ToricCap.horoParam (1/2) p).2.2 ∧ (ToricCap.horoParam (1/2) p).2.2 < 1,
      residueEnd r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂)
        (integerLattice.mkQ (ToricCap.horoParam (1/2) p).1) (ToricCap.horoParam (1/2) p).2.1,
        ⟨_, h⟩) = (residueData r₁ r₂).openCenterMk p := by
  refine ⟨⟨div_pos (by norm_num) (UpperHalfPlane.im_pos _),
    (div_lt_one (UpperHalfPlane.im_pos _)).mpr hp⟩, ?_⟩
  rw [residueEnd_point]
  exact congrArg _ (congrArg Subtype.val (horoCoordInv_horoCoordFun (1/2) (by norm_num) ⟨p, hp⟩))

/-- The cusp end of the residue open center is an open embedding and a local diffeomorphism,
its boundary is compact, and its smaller ends are closed. -/
theorem residue_end_geometry (r₁ r₂ : ℤ) :
  IsOpenEmbedding (residueEnd r₁ r₂) ∧
  IsLocalDiffeomorph ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
    (𝓘(ℝ,ModelSpace)) ∞ (residueEnd r₁ r₂) ∧
  CompactSpace (ResidueBoundary r₁ r₂) ∧
  ∀ b : ℝ, 0 < b → b < 1 →
    IsClosed (residueEnd r₁ r₂ '' {q : ResidueBoundary r₁ r₂ × Collar | (q.2:ℝ) ≤ b}) := by
  have hemb := residueEnd_isOpenEmbedding r₁ r₂
  have hq := (residueHypotheses r₁ r₂).isQuotientCoveringMap
  have hproj := CoveringQuotient.contMDiff_project hq ∞ (residue_deck_smooth r₁ r₂)
  have hsmooth : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ModelSpace)) ∞
      (residueEnd r₁ r₂) :=
    contMDiff_boundary_of_lift r₁ r₂ _ _ ((residueData r₁ r₂).openCenterMk ∘ endLift)
      (hproj.comp contMDiff_endLift) fun q => residueEnd_point r₁ r₂ _ _ _
  have hSU : (residueData r₁ r₂).openCenterMk '' {p : Total 4 | p.1 ∈ horoball (1/2)} =
      Set.range (residueEnd r₁ r₂) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h, hh⟩ := residueEnd_horoParam r₁ r₂ hp
      exact ⟨_, hh⟩
    · rintro ⟨⟨z, r⟩, rfl⟩
      obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift r₁ r₂) z
      exact ⟨(horoPoint (1/2) (by norm_num) s r, x), horoPoint_mem_horoball _ (by norm_num) _ _,
        (residueEnd_point r₁ r₂ x s r).symm⟩
  set e := hemb.toOpenPartialHomeomorph (residueEnd r₁ r₂) with he
  have hinv : ContMDiffOn (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ e.symm
      (Set.range (residueEnd r₁ r₂)) := by
    refine CoveringQuotient.contMDiffOn_of_comp_of_image hq
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ (residue_deck_smooth r₁ r₂) hemb.isOpen_range
      (isOpen_horoTotal (1/2)) hSU ?_
    intro p₀ hp₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hpar := ToricCap.contMDiff_horoParam (1/2) (by norm_num)
    have hsymm : ∀ p : Total 4, p.1 ∈ horoball (1/2) →
        (e.symm ((residueData r₁ r₂).openCenterMk p)).1 = nativeData.point (residueCuspShift r₁ r₂)
          (integerLattice.mkQ (ToricCap.horoParam (1/2) p).1) (ToricCap.horoParam (1/2) p).2.1 ∧
        ((e.symm ((residueData r₁ r₂).openCenterMk p)).2 : ℝ) =
          (ToricCap.horoParam (1/2) p).2.2 := by
      intro p hp
      obtain ⟨h, hh⟩ := residueEnd_horoParam r₁ r₂ hp
      rw [← hh, he, hemb.toOpenPartialHomeomorph_left_inv]
      exact ⟨rfl, rfl⟩
    have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ {p : Total 4 | p.1 ∈ horoball (1/2)} :=
      (isOpen_horoTotal (1/2)).mem_nhds hp₀
    have h1 : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞
        (fun p => (e.symm ((residueData r₁ r₂).openCenterMk p)).1) p₀ := by
      have hpair : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞
          (fun p => ((ToricCap.horoParam (1/2) p).1, (ToricCap.horoParam (1/2) p).2.1)) :=
        (ContDiff.contMDiff (by fun_prop :
          ContDiff ℝ ∞ (fun t : (Fin 4 → ℝ) × ℝ × ℝ => (t.1, t.2.1)))).comp hpar
      refine (((nativeData.total_smooth (residueCuspShift r₁ r₂)).2.contMDiff.comp
        hpair).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with p hp
      exact (hsymm p hp).1
    have h2 : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ℝ)) ∞
        (fun p => (e.symm ((residueData r₁ r₂).openCenterMk p)).2) p₀ := by
      refine (ContMDiffAt.subtypeVal_comp_iff
        (⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)
        (fun p => (e.symm ((residueData r₁ r₂).openCenterMk p)).2) p₀).mp ?_
      refine (((ContDiff.contMDiff (by fun_prop :
          ContDiff ℝ ∞ (fun t : (Fin 4 → ℝ) × ℝ × ℝ => t.2.2))).comp
        hpar).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with p hp
      exact (hsymm p hp).2
    exact h1.prodMk h2
  refine ⟨hemb, isLocalDiffeomorph_of_isOpenEmbedding hemb hsmooth hinv,
    (nativeData.total_topology (residueCuspShift r₁ r₂)).2.2, fun b hb0 hb1 => ?_⟩
  have hP : ((((boundaryShear r₁ r₂).trans nativeHomeomorph).prodCongr (Homeomorph.refl Collar)) ''
      {q : ResidueBoundary r₁ r₂ × Collar | (q.2:ℝ) ≤ b}) =
      {q : _root_.Center.Native.MappingTorus × Collar | (q.2:ℝ) ≤ b} := by
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact hq'
    · intro hq
      exact ⟨_, hq, Homeomorph.apply_symm_apply _ q⟩
  have himg : residueEnd r₁ r₂ '' {q : ResidueBoundary r₁ r₂ × Collar | (q.2:ℝ) ≤ b} =
      (normalizeOpen r₁ r₂).symm.toHomeomorph ''
        (toricCusp.toCuspCapData.cuspEnd '' {q | (q.2:ℝ) ≤ b}) := by
    rw [← hP, Set.image_image, Set.image_image]
    rfl
  rw [himg, Homeomorph.isClosed_image]
  exact native_geometric_inputs.2.2.2.2.2.2.2 b hb0 hb1

/-! ### The finite lift change has zero full defect -/

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations
attribute [local instance] _root_.MappingTorus.LatticeModel.Data.totalChartedSpace

private theorem one_mulVec_filling (i : Fin 2) (a m : ℤ) (k : ℕ) (b : ℤ) (h : a = b + k * m) :
    (1 : M4).mulVec (fillingVector i a) = fillingVector i b + k • (m • deltaVector) := by
  rw [Matrix.one_mulVec, h, fillingVector_add_mul]

private theorem lift_conj (r₁ r₂ n₁ n₂ : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData (r₁+3*n₁) (r₂+4*n₂)).DeckGroup) :
    totalLinear 1 1 (mul_one 1) (mul_one 1) * g * (totalLinear 1 1 (mul_one 1) (mul_one 1))⁻¹ ∈
      (residueData r₁ r₂).DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (by rw [one_mul, mul_one]; rfl) (by rw [one_mul, mul_one]; rfl)
    (n₁ • deltaVector) (n₂ • deltaVector)
    (one_mulVec_filling 0 _ n₁ 3 r₁ (by push_cast; ring))
    (one_mulVec_filling 1 _ n₂ 4 r₂ (by push_cast; ring)) hg

private theorem lift_conj_symm (r₁ r₂ n₁ n₂ : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData r₁ r₂).DeckGroup) :
    totalLinear 1 1 (mul_one 1) (mul_one 1) * g * (totalLinear 1 1 (mul_one 1) (mul_one 1))⁻¹ ∈
      (residueData (r₁+3*n₁) (r₂+4*n₂)).DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (by rw [one_mul, mul_one]; rfl) (by rw [one_mul, mul_one]; rfl)
    ((-n₁) • deltaVector) ((-n₂) • deltaVector)
    (one_mulVec_filling 0 _ (-n₁) 3 (r₁+3*n₁) (by push_cast; ring))
    (one_mulVec_filling 1 _ (-n₂) 4 (r₂+4*n₂) (by push_cast; ring)) hg

/-- The finite lift change: the residues `(r₁ + 3n₁, r₂ + 4n₂)` and `(r₁, r₂)` have the same deck
group, and the identity of `ℍ × ℝ⁴` descends. -/
def finiteLiftChange (r₁ r₂ n₁ n₂ : ℤ) :
  (residueData (r₁+3*n₁) (r₂+4*n₂)).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
    (residueData r₁ r₂).OpenCenter :=
  { toEquiv := (openHomeo (residueData (r₁+3*n₁) (r₂+4*n₂)) (residueData r₁ r₂) 1 1
      (mul_one 1) (mul_one 1) (fun _ hg => lift_conj r₁ r₂ n₁ n₂ hg)
      (fun _ hg => lift_conj_symm r₁ r₂ n₁ n₂ hg)).toEquiv
    contMDiff_toFun := contMDiff_openMap (residueHypotheses _ _).isQuotientCoveringMap
      (residueHypotheses r₁ r₂).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => lift_conj r₁ r₂ n₁ n₂ hg)
    contMDiff_invFun := contMDiff_openMap (residueHypotheses r₁ r₂).isQuotientCoveringMap
      (residueHypotheses _ _).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => lift_conj_symm r₁ r₂ n₁ n₂ hg) }

theorem finiteLiftChange_point (r₁ r₂ n₁ n₂ : ℤ) (p : Total 4) :
  finiteLiftChange r₁ r₂ n₁ n₂ ((residueData (r₁+3*n₁) (r₂+4*n₂)).openCenterMk p)=
    (residueData r₁ r₂).openCenterMk p := by
  change (residueData r₁ r₂).openCenterMk (p.1, (realMat 1).mulVec p.2) = _
  rw [realMat_one, Matrix.one_mulVec]

/-- The real vector `(n₁ + n₂) e_δ`. -/
private def liftShift (n₁ n₂ : ℤ) : Fin 4 → ℝ := fun i => (((n₁+n₂) • deltaVector) i : ℝ)

private theorem liftShift_fixed (n₁ n₂ : ℤ) : realMonodromy (liftShift n₁ n₂) = liftShift n₁ n₂ := by
  rw [realMonodromy_apply, M₀ℝ_mulVec]
  funext i
  fin_cases i <;> simp [liftShift, deltaVector]

private theorem residueCuspShift_lift (r₁ r₂ n₁ n₂ : ℤ) :
    residueCuspShift (r₁+3*n₁) (r₂+4*n₂) = residueCuspShift r₁ r₂ - liftShift n₁ n₂ := by
  rw [residueCuspShift_eq, residueCuspShift_eq]
  funext i
  fin_cases i <;> simp [liftShift, deltaVector]
  ring

private theorem continuous_liftShift_mk (n₁ n₂ : ℤ) :
    Continuous fun s : ℝ => integerLattice.mkQ (s • liftShift n₁ n₂) :=
  integerLattice.continuous_mkQ.comp (continuous_id.smul continuous_const)

/-- The identification `[x, s] ↦ [x + s t, s]`, `t = (n₁ + n₂) e_δ`. -/
private def boundaryLiftHomeo (r₁ r₂ n₁ n₂ : ℤ) :
    ResidueBoundary (r₁+3*n₁) (r₂+4*n₂) ≃ₜ ResidueBoundary r₁ r₂ :=
  nativeData.descend nativeData _ _
    (fun s => Homeomorph.addRight (integerLattice.mkQ (s • liftShift n₁ n₂)))
    (continuous_fst.add ((continuous_liftShift_mk n₁ n₂).comp continuous_snd))
    (by
      change Continuous (fun p : nativeData.Fibre × ℝ =>
        p.1 + -integerLattice.mkQ (p.2 • liftShift n₁ n₂))
      exact continuous_fst.add ((continuous_liftShift_mk n₁ n₂).comp continuous_snd).neg)
    (by
      intro s x
      obtain ⟨y, rfl⟩ := integerLattice.mkQ_surjective x
      change nativeData.affine _ (integerLattice.mkQ y) +
          integerLattice.mkQ ((s + 1) • liftShift n₁ n₂) =
        nativeData.affine _ (integerLattice.mkQ y + integerLattice.mkQ (s • liftShift n₁ n₂))
      rw [MappingTorus.LatticeModel.Data.affine_apply, MappingTorus.LatticeModel.Data.affine_apply,
        ← map_add, MappingTorus.LatticeModel.Data.fibreMonodromy_mk,
        MappingTorus.LatticeModel.Data.fibreMonodromy_mk]
      change integerLattice.mkQ (realMonodromy y) + integerLattice.mkQ _ +
          integerLattice.mkQ ((s + 1) • liftShift n₁ n₂) =
        integerLattice.mkQ (realMonodromy (y + s • liftShift n₁ n₂)) + integerLattice.mkQ _
      rw [← map_add, ← map_add, ← map_add]
      congr 1
      rw [residueCuspShift_lift, map_add realMonodromy, map_smul realMonodromy, liftShift_fixed,
        add_smul, one_smul]
      abel)

private theorem boundaryLiftHomeo_mk (r₁ r₂ n₁ n₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) :
    boundaryLiftHomeo r₁ r₂ n₁ n₂
      (nativeData.point (residueCuspShift (r₁+3*n₁) (r₂+4*n₂)) (integerLattice.mkQ x) s) =
    nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ (x + s • liftShift n₁ n₂)) s := by
  rw [map_add]
  rfl

private theorem boundaryLiftHomeo_symm_mk (r₁ r₂ n₁ n₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) :
    (boundaryLiftHomeo r₁ r₂ n₁ n₂).symm
      (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ x) s) =
    nativeData.point (residueCuspShift (r₁+3*n₁) (r₂+4*n₂))
      (integerLattice.mkQ (x - s • liftShift n₁ n₂)) s := by
  rw [map_sub, sub_eq_add_neg]
  rfl

/-- The boundary lift change `[x, s] ↦ [x + s (n₁ + n₂) e_δ, s]`. -/
def boundaryLiftChange (r₁ r₂ n₁ n₂ : ℤ) :
  ResidueBoundary (r₁+3*n₁) (r₂+4*n₂) ≃ₘ^∞⟮𝓘(ℝ,(Fin 4 → ℝ) × ℝ),𝓘(ℝ,(Fin 4 → ℝ) × ℝ)⟯
    ResidueBoundary r₁ r₂ :=
  { toEquiv := (boundaryLiftHomeo r₁ r₂ n₁ n₂).toEquiv
    contMDiff_toFun := by
      change ContMDiff _ _ ∞ (boundaryLiftHomeo r₁ r₂ n₁ n₂)
      apply nativeData.contMDiff_total_of_comp
      exact ((nativeData.total_smooth _).2.contMDiff.comp
        ((contDiff_fst.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd).contMDiff).congr
        fun p => boundaryLiftHomeo_mk r₁ r₂ n₁ n₂ p.1 p.2
    contMDiff_invFun := by
      change ContMDiff _ _ ∞ (boundaryLiftHomeo r₁ r₂ n₁ n₂).symm
      apply nativeData.contMDiff_total_of_comp
      exact ((nativeData.total_smooth _).2.contMDiff.comp
        ((contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd).contMDiff).congr
        fun p => boundaryLiftHomeo_symm_mk r₁ r₂ n₁ n₂ p.1 p.2 }

theorem boundaryLiftChange_point (r₁ r₂ n₁ n₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) :
  boundaryLiftChange r₁ r₂ n₁ n₂
    (nativeData.point (residueCuspShift (r₁+3*n₁) (r₂+4*n₂)) (integerLattice.mkQ x) s)=
  nativeData.point (residueCuspShift r₁ r₂)
    (integerLattice.mkQ (x+s • (fun i => (((n₁+n₂) • deltaVector) i:ℝ)))) s :=
  boundaryLiftHomeo_mk r₁ r₂ n₁ n₂ x s

/-- The collars of the two lifts agree through the boundary lift change. -/
theorem finite_lift_collar (r₁ r₂ n₁ n₂ : ℤ)
    (q : ResidueBoundary (r₁+3*n₁) (r₂+4*n₂)) (r : Collar) :
  residueCollar (r₁+3*n₁) (r₂+4*n₂) (q,r)=
    residueCollar r₁ r₂ (boundaryLiftChange r₁ r₂ n₁ n₂ q,r) := by
  obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective _ q
  change residueCollar _ _ (nativeData.point _ (integerLattice.mkQ x) s, r) =
    residueCollar _ _ (boundaryLiftChange r₁ r₂ n₁ n₂ (nativeData.point _ (integerLattice.mkQ x) s), r)
  rw [boundaryLiftChange_point, residueCollar_point, residueCollar_point, residueCollarLift,
    residueCollarLift, residueCuspShift_lift]
  congr 1
  have hN : ToricCap.nilpotent (liftShift n₁ n₂) = 0 := by
    funext i; fin_cases i <;> simp [ToricCap.nilpotent, liftShift, deltaVector]
  simp only [cuspPolynomial, ToricCap.nilpotent_add, ToricCap.nilpotent_neg, sub_eq_add_neg,
    hN, neg_zero, add_zero, smul_add, smul_neg]
  change x + -(s • residueCuspShift r₁ r₂ + -(s • liftShift n₁ n₂) +
      (s * (s + -1) / 2) • ToricCap.nilpotent (residueCuspShift r₁ r₂)) + -ToricCap.isotopy s =
    x + s • liftShift n₁ n₂ + -(s • residueCuspShift r₁ r₂ +
      (s * (s + -1) / 2) • ToricCap.nilpotent (residueCuspShift r₁ r₂)) + -ToricCap.isotopy s
  abel

/-- `e_δ = N_Λ(-e_γ)` has zero class in the full coinvariants. -/
theorem delta_class_zero :
  latticeNilpotent (-eγ)=deltaVector ∧
  (Submodule.Quotient.mk deltaVector : integralCoinvariants)=0 := by
  have h : latticeNilpotent (-eγ) = deltaVector := by
    rw [latticeNilpotent_apply]
    funext i; fin_cases i <;> simp [eγ, deltaVector]
  refine ⟨h, (Submodule.Quotient.mk_eq_zero _).mpr ⟨eγ, ?_⟩⟩
  rw [← h, map_neg]
  change eγ - (Matrix.toLin' M₀) eγ = -(Matrix.toLin' (M₀ - 1)) eγ
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, neg_sub]

/-- The extension by the identity of a smooth map, the identity off a set with closed image under
a smooth open embedding, is smooth. -/
private theorem contMDiff_extendMap_of_smooth {E H A E' H' Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace A] [ChartedSpace H A]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace Y]
    [ChartedSpace H' Y] {IA : ModelWithCorners ℝ E H} {IY : ModelWithCorners ℝ E' H'}
    (e : A → Y) (he : IsOpenEmbedding e) (hes : IsLocalDiffeomorph IA IY ∞ e) (S : Set A)
    (hS : IsClosed (e '' S)) (φ : A → A) (hφ : ContMDiff IA IA ∞ φ)
    (hs : ∀ x, x ∉ S → φ x = x) : ContMDiff IY IY ∞ (Collar.extendMap e he φ) := by
  intro y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    have hloc := hes x
    have hG : ContMDiffAt IY IY ∞ (fun y => e (φ (hloc.localInverse y))) (e x) :=
      (hes.contMDiff _).comp _ ((hφ _).comp _ hloc.localInverse_contMDiffAt)
    apply hG.congr_of_eventuallyEq
    filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
    have h1 : e (hloc.localInverse z) = z := hloc.localInverse_right_inv hz
    conv_lhs => rw [← h1]
    exact Collar.extendMap_apply e he _ _
  · have hy' : y ∉ e '' S := fun h => hy (Set.image_subset_range e S h)
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hS.isOpen_compl.mem_nhds hy'] with z hz
    exact Collar.extendMap_of_not_mem_image e he φ S hs hz

/-- The integral offset `-(n₁ + n₂) e_γ`. -/
private def liftOffset (n₁ n₂ : ℤ) : Fin 4 → ℝ := fun i => (((-(n₁+n₂)) • eγ) i : ℝ)

/-- The exactly covariant real lift `s ↦ s (n₁ + n₂) e_δ - (n₁ + n₂) e_γ` of the translation
`s ↦ [s (n₁ + n₂) e_δ]`. -/
private def liftSection (n₁ n₂ : ℤ) : C(ℝ, Fin 4 → ℝ) :=
  ⟨fun s => s • liftShift n₁ n₂ + liftOffset n₁ n₂, by fun_prop⟩

private theorem liftSection_covariant (n₁ n₂ : ℤ) (s : ℝ) :
    liftSection n₁ n₂ (s + 1) = nativeData.monodromy (liftSection n₁ n₂ s) := by
  change (s + 1) • liftShift n₁ n₂ + liftOffset n₁ n₂ =
    realMonodromy (s • liftShift n₁ n₂ + liftOffset n₁ n₂)
  rw [realMonodromy_apply, M₀ℝ_mulVec]
  funext i
  fin_cases i <;> simp [liftShift, liftOffset, deltaVector, eγ]
  ring

private theorem liftSection_mk (n₁ n₂ : ℤ) (s : ℝ) :
    integerLattice.mkQ (liftSection n₁ n₂ s) = integerLattice.mkQ (s • liftShift n₁ n₂) := by
  change integerLattice.mkQ (s • liftShift n₁ n₂ + liftOffset n₁ n₂) = _
  have h0 : integerLattice.mkQ (liftOffset n₁ n₂) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_integerLattice _).mpr
      ⟨(-(n₁+n₂)) • eγ, fun _ => rfl⟩)
  rw [map_add, h0, add_zero]

/-- On a compact annulus the boundary lift change is realized by a smooth automorphism of the
open center covering the identity of the base, translating each end fibre and supported in a
slightly larger compact annulus. -/
theorem finite_lift_exact_annulus (r₁ r₂ n₁ n₂ : ℤ) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
  ∃ H : (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
      (residueData r₁ r₂).OpenCenter,
    (∀ x, (residueData r₁ r₂).baseProjection (H x)=(residueData r₁ r₂).baseProjection x) ∧
    (∀ (s : ℝ) (r : Collar), ∃ v : nativeData.Fibre,
      ∀ x : nativeData.Fibre,
        H (residueEnd r₁ r₂
          (nativeData.point (residueCuspShift r₁ r₂) x s,r)) =
        residueEnd r₁ r₂
          (nativeData.point (residueCuspShift r₁ r₂) (x+v) s,r)) ∧
    (∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ b < b' ∧ b' < 1 ∧
      ∀ y, y ∉ residueEnd r₁ r₂ ''
        {q : ResidueBoundary r₁ r₂ × Collar |
          a' ≤ (q.2:ℝ) ∧ (q.2:ℝ) ≤ b'} → H y = y) ∧
    ∃ J : Set ℝ, IsOpen J ∧ Set.Icc a b ⊆ J ∧ J ⊆ Set.Ioo 0 1 ∧
      ∀ q (r : Collar), (r:ℝ) ∈ J →
        H (finiteLiftChange r₁ r₂ n₁ n₂ (residueEnd (r₁+3*n₁) (r₂+4*n₂) (q,r)))=
          residueEnd r₁ r₂ (boundaryLiftChange r₁ r₂ n₁ n₂ q,r) := by
  obtain ⟨hemb, hloc, hcpt, -⟩ := residue_end_geometry r₁ r₂
  have _ := hcpt
  have _ : T2Space (residueData r₁ r₂).OpenCenter := (residueHypotheses r₁ r₂).t2Space
  set c := residueCuspShift r₁ r₂
  set e := residueEnd r₁ r₂ with he
  -- the radial bump
  set m := min a (1 - b) / 2 with hm
  have hm0 : 0 < m := by
    rw [hm]; exact half_pos (lt_min ha (by linarith))
  have hma : m ≤ a / 2 := by rw [hm]; linarith [min_le_left a (1 - b)]
  have hmb : m ≤ (1 - b) / 2 := by rw [hm]; linarith [min_le_right a (1 - b)]
  set ctr := (a + b) / 2
  let ρ : ContDiffBump ctr :=
    ⟨(b - a) / 2 + m / 3, (b - a) / 2 + 2 * m / 3, by linarith, by linarith⟩
  set a' := a - m
  set b' := b + m
  let χC : C(Collar, ℝ) := ⟨fun r => ρ (r : ℝ), ρ.continuous.comp continuous_subtype_val⟩
  let χR : C(ℝ, ℝ) := ⟨fun r => ρ r, ρ.continuous⟩
  set v := liftSection n₁ n₂
  have hv := liftSection_covariant n₁ n₂
  let φ := nativeData.cutoff c v hv χC 1
  have hφmk : ∀ x s r, φ (nativeData.point c x s, r) =
      (nativeData.point c (x + integerLattice.mkQ ((1 * ρ (r : ℝ)) • v s)) s, r) :=
    fun x s r => rfl
  have hφsmk : ∀ x s r, φ.symm (nativeData.point c x s, r) =
      (nativeData.point c (x + integerLattice.mkQ ((-1 * ρ (r : ℝ)) • v s)) s, r) :=
    fun x s r => rfl
  -- smoothness of the cutoff on the collar
  have hval : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)) ∞ (Subtype.val : Collar → ℝ) :=
    contMDiff_subtype_val (U := (⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  have hvs : ContDiff ℝ ∞ v := by
    change ContDiff ℝ ∞ (fun s : ℝ => s • liftShift n₁ n₂ + liftOffset n₁ n₂)
    fun_prop
  obtain ⟨hcut, hcuts⟩ := nativeData.cutoff_smooth c v hv hvs χR ρ.contDiff
  have hin : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))) ∞
      (fun w : ResidueBoundary r₁ r₂ × Collar => ((1 : ℝ), (w.1, (w.2 : ℝ)))) :=
    contMDiff_const.prodMk (contMDiff_fst.prodMk (hval.comp contMDiff_snd))
  have hin' : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))) ∞
      (fun w : ResidueBoundary r₁ r₂ × Collar => ((-1 : ℝ), (w.1, (w.2 : ℝ)))) :=
    contMDiff_const.prodMk (contMDiff_fst.prodMk (hval.comp contMDiff_snd))
  have hφs : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ φ := by
    refine ((contMDiff_fst.comp (hcut.comp hin)).prodMk contMDiff_snd).congr fun w => ?_
    obtain ⟨z, r⟩ := w
    obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective c z
    rfl
  have hφis : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ φ.symm := by
    refine ((contMDiff_fst.comp (hcuts.comp hin)).prodMk contMDiff_snd).congr fun w => ?_
    obtain ⟨z, r⟩ := w
    obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective c z
    rfl
  -- the support
  set S : Set (ResidueBoundary r₁ r₂ × Collar) := {q | a' ≤ (q.2:ℝ) ∧ (q.2:ℝ) ≤ b'}
  have hρ0 : ∀ r : ℝ, ¬ (a' ≤ r ∧ r ≤ b') → ρ r = 0 := by
    intro r hr
    apply ρ.zero_of_le_dist
    rw [Real.dist_eq]
    change (b - a) / 2 + 2 * m / 3 ≤ |r - (a + b) / 2|
    rcases not_and_or.mp hr with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hs : ∀ w, w ∉ S → φ w = w := by
    rintro ⟨z, r⟩ hw
    obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective c z
    rw [hφmk, hρ0 r hw, mul_zero, zero_smul, map_zero, add_zero]
  have hS : IsClosed (e '' S) := by
    have hK : IsCompact {r : Collar | a' ≤ (r : ℝ) ∧ (r : ℝ) ≤ b'} := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      have : ((↑) : Collar → ℝ) '' {r : Collar | a' ≤ (r : ℝ) ∧ (r : ℝ) ≤ b'} = Set.Icc a' b' := by
        ext y
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro h; exact ⟨⟨y, by linarith [h.1], by linarith [h.2]⟩, h, rfl⟩
      rw [this]
      exact isCompact_Icc
    have hSK : S = Set.univ ×ˢ {r : Collar | a' ≤ (r : ℝ) ∧ (r : ℝ) ≤ b'} := by
      ext q; simp [S]
    rw [hSK]
    exact ((isCompact_univ.prod hK).image hemb.continuous).isClosed
  let H : (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
      (residueData r₁ r₂).OpenCenter :=
    { toEquiv := (Collar.extendHomeomorph e hemb S hS φ hs).toEquiv
      contMDiff_toFun := contMDiff_extendMap_of_smooth e hemb hloc S hS φ hφs hs
      contMDiff_invFun := contMDiff_extendMap_of_smooth e hemb hloc S hS φ.symm hφis
        (Collar.symm_apply_of_not_mem φ hs) }
  have hHe : ∀ w, H (e w) = e (φ w) := fun w => Collar.extendMap_apply e hemb φ w
  refine ⟨H, fun y => ?_, fun s r => ⟨integerLattice.mkQ ((1 * ρ (r : ℝ)) • v s), fun x => ?_⟩,
    ⟨a', b', by linarith, by linarith, by linarith, by linarith,
      fun y hy => Collar.extendMap_of_not_mem_image e hemb φ S hs hy⟩,
    Metric.ball ctr ρ.rIn, Metric.isOpen_ball, fun x hx => ?_, fun x hx => ?_, fun q r hr => ?_⟩
  · by_cases hy : y ∈ Set.range e
    · obtain ⟨⟨z, r⟩, rfl⟩ := hy
      obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective c z
      change (residueData r₁ r₂).baseProjection (H (e (nativeData.point c (integerLattice.mkQ x) s, r))) =
        (residueData r₁ r₂).baseProjection (e (nativeData.point c (integerLattice.mkQ x) s, r))
      rw [hHe, hφmk, ← map_add, he, residueEnd_point, residueEnd_point, LatticeData.baseProjection_mk,
        LatticeData.baseProjection_mk]
    · rw [show H y = y from Collar.extendMap_of_not_mem e hemb φ hy]
  · rw [hHe, hφmk]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change -((b - a) / 2 + m / 3) < x - (a + b) / 2 ∧ x - (a + b) / 2 < (b - a) / 2 + m / 3
    constructor <;> linarith [hx.1, hx.2]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    change -((b - a) / 2 + m / 3) < x - (a + b) / 2 ∧ x - (a + b) / 2 < (b - a) / 2 + m / 3 at hx
    constructor <;> linarith [hx.1, hx.2]
  · obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective _ q
    change H (finiteLiftChange r₁ r₂ n₁ n₂ (residueEnd (r₁+3*n₁) (r₂+4*n₂)
      (nativeData.point _ (integerLattice.mkQ x) s, r))) =
      residueEnd r₁ r₂ (boundaryLiftChange r₁ r₂ n₁ n₂ (nativeData.point _ (integerLattice.mkQ x) s), r)
    rw [residueEnd_point, finiteLiftChange_point, ← residueEnd_point, ← he, hHe, hφmk,
      ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hr), mul_one, one_smul, liftSection_mk,
      ← map_add, boundaryLiftChange_point]
    rfl

/-! ### Global smooth translations -/

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations
/-- A smooth lift `h : ℍ → ℝ⁴` of an equivariant torus translation, with its lattice cocycle:
`h (g b) = A_g h(b) + λ_g`. -/
structure SmoothTranslationLift where
  lift : UpperHalfPlane → Fin 4 → ℝ
  smooth : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ lift
  cocycle : Γ → Λ
  cocycle_mul : ∀ g h, cocycle (g*h)=cocycle g+(homologyRep g : M4).mulVec (cocycle h)
  equivariant : ∀ g b, lift (g • b)=
    (realMat (homologyRep g : M4)).mulVec (lift b)+(fun i => (cocycle g i:ℝ))
/-- The boundary class: the full coinvariant coordinates of the cocycle value at `a₀`. -/
def boundaryClass (h : SmoothTranslationLift) : ℤ × ℤ := (h.cocycle a₀ 0,h.cocycle a₀ 1)

/-- A continuous lattice-valued function on a preconnected space is constant. -/
private theorem lattice_const {U : Type*} [TopologicalSpace U] [PreconnectedSpace U]
    (k : U → Fin 4 → ℝ) (hk : Continuous k) (hmem : ∀ x, k x ∈ integerLattice) (x y : U) :
    k x = k y :=
  congrArg Subtype.val (PreconnectedSpace.constant (inferInstance : PreconnectedSpace U)
    (f := fun x => (⟨k x, hmem x⟩ : integerLattice)) (hk.subtype_mk hmem) (x := x) (y := y))

private theorem intCast_vec_injective {l m : Λ} (h : (fun i => (l i : ℝ)) = fun i => (m i : ℝ)) :
    l = m :=
  funext fun i => by exact_mod_cast congrFun h i

/-- Every smooth equivariant translation of the torus has a smooth lift with a lattice cocycle. -/
theorem lift_smooth_torus_translation (f : UpperHalfPlane → nativeData.Fibre)
    (hf : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ f)
    (heq : ∀ g b, fibreCoordinates (f (g • b))=
      intAct (homologyRep g : M4) (fibreCoordinates (f b))) :
  ∃ h : SmoothTranslationLift, ∀ b, integerLattice.mkQ (h.lift b)=f b := by
  have : SimplyConnectedSpace UpperHalfPlane := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace UpperHalfPlane :=
    UpperHalfPlane.isOpenEmbedding_coe.locallyPathConnectedSpace
  obtain ⟨x₀, hx₀⟩ := integerLattice.mkQ_surjective (f UpperHalfPlane.I)
  obtain ⟨b, ⟨-, hb'⟩, -⟩ := nativeData.lift_unique ⟨f, hf.continuous⟩ UpperHalfPlane.I x₀ hx₀
  have hb : ∀ y, integerLattice.mkQ (b y) = f y := hb'
  have hbs : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ b := nativeData.lift_smooth _ f b hf hb
  have hmem : ∀ (g : Γ) x, b (g • x) - (realMat (homologyRep g : M4)).mulVec (b x) ∈
      integerLattice := by
    intro g x
    apply (Submodule.Quotient.eq integerLattice).mp
    change integerLattice.mkQ (b (g • x)) =
      integerLattice.mkQ ((realMat (homologyRep g : M4)).mulVec (b x))
    apply fibreCoordinates.injective
    rw [hb, heq, ← hb, fibreCoordinates_mk, fibreCoordinates_mk, intAct_toTorus]
    rfl
  have hconst : ∀ (g : Γ) x, b (g • x) - (realMat (homologyRep g : M4)).mulVec (b x) =
      b (g • UpperHalfPlane.I) - (realMat (homologyRep g : M4)).mulVec (b UpperHalfPlane.I) :=
    fun g x => lattice_const _ ((b.continuous.comp (continuous_const_smul g)).sub
      (continuous_const.matrix_mulVec b.continuous)) (hmem g) x _
  choose c hc using fun g : Γ => (mem_integerLattice _).mp (hmem g UpperHalfPlane.I)
  have hequiv : ∀ (g : Γ) x, b (g • x) =
      (realMat (homologyRep g : M4)).mulVec (b x) + (fun i => (c g i : ℝ)) := by
    intro g x
    rw [← sub_eq_iff_eq_add', hconst g x]
    exact funext (hc g)
  refine ⟨⟨b, hbs, c, fun g h => ?_, hequiv⟩, hb⟩
  apply intCast_vec_injective
  have h1 := hequiv (g * h) UpperHalfPlane.I
  rw [mul_smul, hequiv g, hequiv h, map_mul, Units.val_mul, realMat_mul, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, add_assoc] at h1
  have h2 := add_left_cancel h1
  change (fun i => (c (g * h) i : ℝ)) = realVec (c g + (homologyRep g : M4).mulVec (c h))
  rw [realVec_add, ← realMat_mulVec_realVec]
  rw [add_comm] at h2
  exact h2.symm

/-- Two smooth lifts of the same translation have the same boundary class. -/
theorem boundaryClass_lift_independent (h k : SmoothTranslationLift)
    (heq : ∀ b, integerLattice.mkQ (h.lift b)=integerLattice.mkQ (k.lift b)) :
  boundaryClass h=boundaryClass k := by
  have hmem : ∀ x, k.lift x - h.lift x ∈ integerLattice := fun x =>
    (Submodule.Quotient.eq integerLattice).mp (heq x).symm
  have hconst := lattice_const (fun x => k.lift x - h.lift x)
    (k.smooth.continuous.sub h.smooth.continuous) hmem
  set l := k.lift UpperHalfPlane.I - h.lift UpperHalfPlane.I
  have key : (fun i => (k.cocycle a₀ i : ℝ)) - (fun i => (h.cocycle a₀ i : ℝ)) =
      l - (realMat (homologyRep a₀ : M4)).mulVec l := by
    have e1 := hconst (a₀ • UpperHalfPlane.I) UpperHalfPlane.I
    rw [k.equivariant, h.equivariant] at e1
    rw [Matrix.mulVec_sub]
    change _ = k.lift UpperHalfPlane.I - h.lift UpperHalfPlane.I - _
    rw [← e1]
    abel
  rw [homologyRep_a₀] at key
  have h0 := congrFun key 0
  have h1 := congrFun key 1
  simp only [Pi.sub_apply] at h0 h1
  have hM : ∀ v : Fin 4 → ℝ, (realMat M₀).mulVec v = M₀ℝ.mulVec v := fun v => rfl
  rw [hM, M₀ℝ_mulVec] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self] at h0 h1
  simp only [boundaryClass, Prod.mk.injEq]
  constructor
  · exact_mod_cast (sub_eq_zero.mp h0).symm
  · exact_mod_cast (sub_eq_zero.mp h1).symm

/-- Integer multiples of smooth translation lifts. -/
private def SmoothTranslationLift.zsmul (k : ℤ) (h : SmoothTranslationLift) :
    SmoothTranslationLift where
  lift b := (k : ℝ) • h.lift b
  smooth := by
    have hk : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℝ)) ∞ (fun _ : UpperHalfPlane => (k : ℝ)) := contMDiff_const
    exact hk.smul h.smooth
  cocycle g := k • h.cocycle g
  cocycle_mul g g' := by rw [h.cocycle_mul, smul_add, Matrix.mulVec_smul]
  equivariant g b := by
    rw [h.equivariant, smul_add, Matrix.mulVec_smul]
    congr 1
    funext i
    simp

/-- The action of `Γ` on `ℍ` is smooth. -/
private theorem contMDiff_baseSmul (g : Γ) :
    ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ)) ∞ (fun b : UpperHalfPlane => g • b) := by
  have : IsManifold (𝓘(ℝ,ℂ)) ∞ UpperHalfPlane :=
    UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton
  obtain ⟨m, hm⟩ := exists_sl_baseAction g
  have he : (fun b : UpperHalfPlane => g • b) =
      fun b => (Matrix.SpecialLinearGroup.mapGL ℝ m) • b := by
    funext b
    change baseAction g b = _
    rw [hm, slToHomeo_apply]
    rfl
  rw [he]
  have hc : ContMDiff (𝓘(ℂ)) (𝓘(ℂ)) ∞
      (fun z : UpperHalfPlane => (Matrix.SpecialLinearGroup.mapGL ℝ m) • z) :=
    UpperHalfPlane.contMDiff_smul (by simp)
  rw [contMDiff_iff] at hc ⊢
  exact ⟨hc.1, fun x y => (hc.2 x y).restrict_scalars ℝ⟩

/-- The real monodromy representation `g ↦ A_g` on `ℝ⁴`. -/
private def realRep : Γ →* ((Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) where
  toFun g := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (Matrix.mulVecLin (realMat (homologyRep g : M4)))
      (Matrix.mulVecLin (realMat ((homologyRep g)⁻¹ : GL (Fin 4) ℤ)))
      (LinearMap.ext fun x => by
        simp [Matrix.mulVec_mulVec, ← realMat_mul, realMat_one])
      (LinearMap.ext fun x => by
        simp [Matrix.mulVec_mulVec, ← realMat_mul, realMat_one]))
  map_one' := by
    ext x i
    change (realMat ((homologyRep 1 : GL (Fin 4) ℤ) : M4)).mulVec x i = x i
    rw [map_one, Units.val_one, realMat_one, Matrix.one_mulVec]
  map_mul' g h := by
    ext x i
    change (realMat ((homologyRep (g * h) : GL (Fin 4) ℤ) : M4)).mulVec x i =
      (realMat (homologyRep g : M4)).mulVec ((realMat (homologyRep h : M4)).mulVec x) i
    rw [map_mul, Units.val_mul, realMat_mul, Matrix.mulVec_mulVec]

private theorem realRep_apply (g : Γ) (x : Fin 4 → ℝ) :
    realRep g x = (realMat (homologyRep g : M4)).mulVec x := rfl

/-- The prescribed value `w₁ = (0, 1, -2, 0)` of the generator cocycle at `a₁`. -/
private def generatorValue : Λ := ![0, 1, -2, 0]

/-- The affine permutation `x ↦ A₁ x + w₁` of `Λ`. -/
private def generatorPerm₁ : Equiv.Perm Λ where
  toFun x := A₁.mulVec x + generatorValue
  invFun x := (A₁ ^ 2).mulVec (x - generatorValue)
  left_inv x := by
    change (A₁ ^ 2).mulVec (A₁.mulVec x + generatorValue - generatorValue) = x
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec, ← pow_succ, A₁_pow_three, Matrix.one_mulVec]
  right_inv x := by
    change A₁.mulVec ((A₁ ^ 2).mulVec (x - generatorValue)) + generatorValue = x
    rw [Matrix.mulVec_mulVec, ← pow_succ', A₁_pow_three, Matrix.one_mulVec, sub_add_cancel]

/-- The linear permutation `x ↦ A₂ x` of `Λ`. -/
private def generatorPerm₂ : Equiv.Perm Λ where
  toFun x := A₂.mulVec x
  invFun x := (A₂ ^ 3).mulVec x
  left_inv x := by
    change (A₂ ^ 3).mulVec (A₂.mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← pow_succ, A₂_pow_four, Matrix.one_mulVec]
  right_inv x := by
    change A₂.mulVec ((A₂ ^ 3).mulVec x) = x
    rw [Matrix.mulVec_mulVec, ← pow_succ', A₂_pow_four, Matrix.one_mulVec]

private theorem generatorPerm₁_pow : generatorPerm₁ ^ 3 = 1 := by
  ext x i
  change (A₁.mulVec (A₁.mulVec (A₁.mulVec x + generatorValue) + generatorValue) +
    generatorValue) i = x i
  rw [A₁_mulVec_apply, A₁_mulVec_apply, A₁_mulVec_apply]
  fin_cases i <;> simp [generatorValue] <;> ring

private theorem generatorPerm₂_pow : generatorPerm₂ ^ 4 = 1 := by
  ext x i
  change (A₂.mulVec (A₂.mulVec (A₂.mulVec (A₂.mulVec x)))) i = x i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show A₂ * A₂ * A₂ * A₂ = A₂ ^ 4 by rw [pow_succ, pow_succ, pow_succ, pow_one],
    A₂_pow_four, Matrix.one_mulVec]

/-- The affine representation of `Γ` with linear part `A_g` and `a₁ ↦ (A₁, w₁)`, `a₂ ↦ (A₂, 0)`. -/
private def generatorAction : Γ →* Equiv.Perm Λ :=
  Γ.lift generatorPerm₁ generatorPerm₂ generatorPerm₁_pow generatorPerm₂_pow

private theorem generatorAction_apply (g : Γ) :
    ∀ x : Λ, generatorAction g x = (homologyRep g : M4).mulVec x + generatorAction g 0 := by
  refine gamma_induction (P := fun g => ∀ x : Λ,
    generatorAction g x = (homologyRep g : M4).mulVec x + generatorAction g 0) ?_ ?_ ?_ ?_ g
  · intro x
    simp
  · intro x
    rw [generatorAction, Γ.lift_a₁, homologyRep_a₁, A₁gl_val]
    change A₁.mulVec x + generatorValue = A₁.mulVec x + (A₁.mulVec 0 + generatorValue)
    rw [Matrix.mulVec_zero, zero_add]
  · intro x
    rw [generatorAction, Γ.lift_a₂, homologyRep_a₂, A₂gl_val]
    change A₂.mulVec x = A₂.mulVec x + A₂.mulVec 0
    rw [Matrix.mulVec_zero, add_zero]
  · intro a b ha hb x
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb x, ha, ha (generatorAction b 0),
      map_mul, Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The generator of the global boundary classes. -/
theorem boundary_generator :
  ∃ h : SmoothTranslationLift,
    h.cocycle a₁=![0,1,-2,0] ∧ h.cocycle a₂=0 ∧
    h.cocycle a₀=![0,-1,1,0] ∧ boundaryClass h=(0,-1) := by
  set c : Γ → Λ := fun g => generatorAction g 0
  have hc : ∀ g h, c (g * h) = c g + (homologyRep g : M4).mulVec (c h) := by
    intro g h
    change generatorAction (g * h) 0 = _
    rw [map_mul, Equiv.Perm.mul_apply, generatorAction_apply g, add_comm]
  let _ : TopologicalSpace Γ := ⊥
  have _ : DiscreteTopology Γ := ⟨rfl⟩
  have _ : ProperSMul Γ UpperHalfPlane :=
    (properlyDiscontinuousSMul_iff_properSMul).1 inferInstance
  have _ : IsManifold (𝓘(ℝ,ℂ)) ∞ UpperHalfPlane :=
    UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton
  have _ := native_geometric_inputs.2.2.2.1
  obtain ⟨f, hfs, hf⟩ := EquivariantAffine.smooth_section (𝓘(ℝ,ℂ)) contMDiff_baseSmul realRep
    (fun g => fun i => (c g i : ℝ)) (fun g h => by
      change realVec (c (g * h)) = realVec (c g) + (realMat (homologyRep g : M4)).mulVec (realVec (c h))
      rw [hc g h, realVec_add, realMat_mulVec_realVec])
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [one_mul, map_one, Units.val_one, Matrix.one_mulVec] at this
    simpa using this
  have ha₁ : c a₁ = ![0,1,-2,0] := by
    change generatorAction a₁ 0 = _
    rw [generatorAction, Γ.lift_a₁]
    change A₁.mulVec 0 + generatorValue = _
    rw [Matrix.mulVec_zero, zero_add]; rfl
  have ha₂ : c a₂ = 0 := by
    change generatorAction a₂ 0 = _
    rw [generatorAction, Γ.lift_a₂]
    change A₂.mulVec 0 = 0
    exact Matrix.mulVec_zero _
  have ha₀ : c a₀ = ![0,-1,1,0] := by
    have e := hc a₀ (a₁ * a₂)
    rw [a₀, inv_mul_cancel, h1, hc, ha₁, ha₂, Matrix.mulVec_zero, add_zero,
      ← a₀, homologyRep_a₀] at e
    have e' : c a₀ = -M₀.mulVec ![0,1,-2,0] := eq_neg_of_add_eq_zero_left e.symm
    rw [e']
    funext i
    fin_cases i <;> simp [M₀]
  refine ⟨⟨f, hfs, c, hc, fun g b => by rw [hf, realRep_apply]⟩, ha₁, ha₂, ha₀, ?_⟩
  simp only [boundaryClass]
  change (c a₀ 0, c a₀ 1) = _
  rw [ha₀]
  rfl

/-- The boundary classes of global smooth translations are exactly `0 ⊕ ℤ`. -/
theorem global_boundary_image :
  Set.range boundaryClass={v : ℤ × ℤ | v.1=0} := by
  ext v
  constructor
  · rintro ⟨h, rfl⟩
    have h1 : h.cocycle 1 = 0 := by
      have := h.cocycle_mul 1 1
      rw [one_mul, map_one, Units.val_one, Matrix.one_mulVec] at this
      simpa using this
    let χ : Γ →* Multiplicative ℤ :=
      { toFun := fun g => Multiplicative.ofAdd (h.cocycle g 0)
        map_one' := by simp [h1]
        map_mul' := fun g g' => by
          rw [← ofAdd_add]
          congr 1
          rw [h.cocycle_mul, Pi.add_apply]
          congr 1
          exact γ_homologyRep g (h.cocycle g') }
    have htriv : ∀ (g : Γ) (n : ℕ), 0 < n → g ^ n = 1 → χ g = 1 := by
      intro g n hn hg
      have e : (χ g) ^ n = 1 := by rw [← map_pow, hg, map_one]
      have e' : n • (Multiplicative.toAdd (χ g)) = 0 := by
        rw [← toAdd_pow, e, toAdd_one]
      rw [nsmul_eq_mul] at e'
      have : Multiplicative.toAdd (χ g) = 0 :=
        (mul_eq_zero.mp e').resolve_left (by exact_mod_cast hn.ne')
      exact this
    have hχ : χ = 1 := Γ.hom_ext (by rw [htriv a₁ 3 (by norm_num) a₁_pow_three]; rfl)
      (by rw [htriv a₂ 4 (by norm_num) a₂_pow_four]; rfl)
    have := congrArg (fun f : Γ →* Multiplicative ℤ => Multiplicative.toAdd (f a₀)) hχ
    exact this
  · intro hv
    obtain ⟨h, -, -, -, hb⟩ := boundary_generator
    refine ⟨h.zsmul (-v.2), ?_⟩
    simp only [boundaryClass, Prod.mk.injEq] at hb
    change (((-v.2) • h.cocycle a₀) 0, ((-v.2) • h.cocycle a₀) 1) = v
    refine Prod.ext ?_ ?_
    · simp only [Pi.smul_apply, smul_eq_mul, hb.1, mul_zero]
      exact (hv : v.1 = 0).symm
    · simp only [Pi.smul_apply, smul_eq_mul, hb.2]
      ring

/-- The fibrewise translation `(b, x) ↦ (b, x + h(b))` of `ℍ × ℝ⁴`. -/
def liftedTranslation (h : SmoothTranslationLift) : Total 4 ≃ₜ Total 4 where
  toFun p := (p.1, p.2 + h.lift p.1)
  invFun p := (p.1, p.2 - h.lift p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add (h.smooth.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub (h.smooth.continuous.comp continuous_fst))

theorem liftedTranslation_apply (h : SmoothTranslationLift) (b : UpperHalfPlane) (x : Fin 4 → ℝ) :
  liftedTranslation h (b,x)=(b,x+h.lift b) := rfl

private theorem liftedTranslation_symm (h : SmoothTranslationLift) :
    (liftedTranslation h).symm = liftedTranslation (h.zsmul (-1)) := by
  refine Homeomorph.ext fun p => Prod.ext rfl ?_
  change p.2 - h.lift p.1 = p.2 + ((-1 : ℤ) : ℝ) • h.lift p.1
  rw [Int.cast_neg, Int.cast_one, neg_one_smul, sub_eq_add_neg]

private theorem liftedTranslation_translation (h : SmoothTranslationLift) (l : Fin 4 → ℤ) :
    liftedTranslation h * translationHomeo l * (liftedTranslation h)⁻¹ = translationHomeo l := by
  refine Homeomorph.ext fun p => Prod.ext rfl ?_
  change p.2 - h.lift p.1 + realVec l + h.lift p.1 = p.2 + realVec l
  abel

/-- The global translation conjugates the finite lifts to their translates by the cocycle
values, and these translates still satisfy the finite relations. -/
theorem global_translation_finite_lifts (r₁ r₂ : ℤ) (h : SmoothTranslationLift) :
  liftedTranslation h * (residueData r₁ r₂).liftHomeo₁ * (liftedTranslation h)⁻¹=
    translationHomeo (h.cocycle a₁) * (residueData r₁ r₂).liftHomeo₁ ∧
  liftedTranslation h * (residueData r₁ r₂).liftHomeo₂ * (liftedTranslation h)⁻¹=
    translationHomeo (h.cocycle a₂) * (residueData r₁ r₂).liftHomeo₂ ∧
  (translationHomeo (h.cocycle a₁) * (residueData r₁ r₂).liftHomeo₁)^3=
    translationHomeo (fillingVector 0 r₁) ∧
  (translationHomeo (h.cocycle a₂) * (residueData r₁ r₂).liftHomeo₂)^4=
    translationHomeo (fillingVector 1 r₂) := by
  have e₁ : liftedTranslation h * (residueData r₁ r₂).liftHomeo₁ * (liftedTranslation h)⁻¹ =
      translationHomeo (h.cocycle a₁) * (residueData r₁ r₂).liftHomeo₁ := by
    refine Homeomorph.ext fun p => Prod.ext rfl ?_
    have he := h.equivariant a₁ p.1
    rw [homologyRep_a₁, A₁gl_val] at he
    change (realMat A₁).mulVec (p.2 - h.lift p.1) + (residueData r₁ r₂).shift₁ +
        h.lift (a₁ • p.1) = (realMat A₁).mulVec p.2 + (residueData r₁ r₂).shift₁ + realVec (h.cocycle a₁)
    rw [he, Matrix.mulVec_sub]
    change _ = _ + _ + (fun i => (h.cocycle a₁ i : ℝ))
    abel
  have e₂ : liftedTranslation h * (residueData r₁ r₂).liftHomeo₂ * (liftedTranslation h)⁻¹ =
      translationHomeo (h.cocycle a₂) * (residueData r₁ r₂).liftHomeo₂ := by
    refine Homeomorph.ext fun p => Prod.ext rfl ?_
    have he := h.equivariant a₂ p.1
    rw [homologyRep_a₂, A₂gl_val] at he
    change (realMat A₂).mulVec (p.2 - h.lift p.1) + (residueData r₁ r₂).shift₂ +
        h.lift (a₂ • p.1) = (realMat A₂).mulVec p.2 + (residueData r₁ r₂).shift₂ + realVec (h.cocycle a₂)
    rw [he, Matrix.mulVec_sub]
    change _ = _ + _ + (fun i => (h.cocycle a₂ i : ℝ))
    abel
  refine ⟨e₁, e₂, ?_, ?_⟩
  · rw [← e₁, conj_pow, LatticeData.liftHomeo₁_pow_three, liftedTranslation_translation]
    rfl
  · rw [← e₂, conj_pow, LatticeData.liftHomeo₂_pow_four, liftedTranslation_translation]
    rfl

private theorem liftedTranslation_conj (r₁ r₂ : ℤ) (h : SmoothTranslationLift)
    {g : Total 4 ≃ₜ Total 4} (hg : g ∈ (residueData r₁ r₂).DeckGroup) :
    liftedTranslation h * g * (liftedTranslation h)⁻¹ ∈ (residueData r₁ r₂).DeckGroup := by
  set Φ := liftedTranslation h
  obtain ⟨e₁, e₂, -, -⟩ := global_translation_finite_lifts r₁ r₂ h
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, rfl⟩ | hx
    · rw [liftedTranslation_translation]
      exact (residueData r₁ r₂).translationHomeo_mem l
    · rcases hx with rfl | hx
      · rw [e₁]
        exact mul_mem ((residueData r₁ r₂).translationHomeo_mem _)
          (residueData r₁ r₂).liftHomeo₁_mem
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [e₂]
        exact mul_mem ((residueData r₁ r₂).translationHomeo_mem _)
          (residueData r₁ r₂).liftHomeo₂_mem
  | one => simp
  | mul x y _ _ hx hy =>
    have : Φ * (x * y) * Φ⁻¹ = (Φ * x * Φ⁻¹) * (Φ * y * Φ⁻¹) := by group
    rw [this]
    exact mul_mem hx hy
  | inv x _ hx =>
    have : Φ * x⁻¹ * Φ⁻¹ = (Φ * x * Φ⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem hx

/-- The first coordinate `(b, x) ↦ b` of `ℍ × ℝ⁴` is smooth. -/
private theorem contMDiff_total_fst :
    ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ℂ)) ∞ (fun p : Total 4 => p.1) := by
  intro p
  refine contMDiffAt_iff_target.mpr ⟨continuous_fst.continuousAt, ?_⟩
  have h : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ℂ)) ∞ (fun q : Total 4 => totalChart q 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).contDiff.contMDiff.comp
      contMDiff_totalChart
  exact h p

private theorem contMDiff_liftedTranslation (h : SmoothTranslationLift) :
    ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (liftedTranslation h) := by
  rw [contMDiff_into_total_iff]
  have h0 : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ℂ)) ∞ (fun q : Total 4 => totalChart q 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).contDiff.contMDiff.comp
      contMDiff_totalChart
  have h12 : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ (fun q : Total 4 => q.2) := by
    refine ((fibreEquiv.symm.contDiff.comp ((contDiff_apply ℝ ℂ 1).prodMk
      (contDiff_apply ℝ ℂ 2))).contMDiff.comp contMDiff_totalChart).congr fun q => ?_
    change q.2 = fibreEquiv.symm ((fibreEquiv q.2).1, (fibreEquiv q.2).2)
    rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  have hl := h.smooth.comp contMDiff_total_fst
  have := tripleEquiv.contDiff.contMDiff.comp (h0.prodMk_space
    (fibreEquiv.contDiff.contMDiff.comp (h12.add hl)))
  exact this

/-- The global translation of the residue open center by a smooth translation lift. -/
def globalTranslation (r₁ r₂ : ℤ) (h : SmoothTranslationLift) :
  (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
    (residueData r₁ r₂).OpenCenter :=
  { toFun := quotMap (residueData r₁ r₂) (residueData r₁ r₂) (liftedTranslation h)
      fun _ hg => liftedTranslation_conj r₁ r₂ h hg
    invFun := quotMap (residueData r₁ r₂) (residueData r₁ r₂) (liftedTranslation (h.zsmul (-1)))
      fun _ hg => liftedTranslation_conj r₁ r₂ (h.zsmul (-1)) hg
    left_inv x := by
      induction x using Quotient.inductionOn' with
      | h p =>
        change (residueData r₁ r₂).openCenterMk
          (liftedTranslation (h.zsmul (-1)) (liftedTranslation h p)) = _
        rw [← liftedTranslation_symm, Homeomorph.symm_apply_apply]
        rfl
    right_inv x := by
      induction x using Quotient.inductionOn' with
      | h p =>
        change (residueData r₁ r₂).openCenterMk
          (liftedTranslation h (liftedTranslation (h.zsmul (-1)) p)) = _
        rw [← liftedTranslation_symm, Homeomorph.apply_symm_apply]
        rfl
    contMDiff_toFun := contMDiff_quotMap (residueHypotheses r₁ r₂).isQuotientCoveringMap
      (residueHypotheses r₁ r₂).isQuotientCoveringMap (residue_deck_smooth _ _) _
      (contMDiff_liftedTranslation h) fun _ hg => liftedTranslation_conj r₁ r₂ h hg
    contMDiff_invFun := contMDiff_quotMap (residueHypotheses r₁ r₂).isQuotientCoveringMap
      (residueHypotheses r₁ r₂).isQuotientCoveringMap (residue_deck_smooth _ _) _
      (contMDiff_liftedTranslation _) fun _ hg => liftedTranslation_conj r₁ r₂ (h.zsmul (-1)) hg }

theorem globalTranslation_point (r₁ r₂ : ℤ) (h : SmoothTranslationLift) (b : UpperHalfPlane) (x : Fin 4 → ℝ) :
  globalTranslation r₁ r₂ h ((residueData r₁ r₂).openCenterMk (b,x))=
    (residueData r₁ r₂).openCenterMk (b,x+h.lift b) := rfl

/-! ### The second-coordinate normalization as an actual map -/

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations

/-- The shell between `B̄_H` and the complement of `B_R`, `H > R`, has width `log (H / R)`. -/
private theorem log_le_dist_of_mem {R H : ℝ} (hR : 0 < R) (hRH : R < H) {u v : UpperHalfPlane}
    (hu : H ≤ (cuspCoord u).im) (hv : (cuspCoord v).im ≤ R) : Real.log (H / R) ≤ dist u v := by
  have h := UpperHalfPlane.im_le_im_mul_exp_dist (cuspCoord u) (cuspCoord v)
  rw [cuspCoord_dist] at h
  have hpos := Real.exp_pos (dist u v)
  have h2 : (cuspCoord v).im * Real.exp (dist u v) ≤ R * Real.exp (dist u v) :=
    mul_le_mul_of_nonneg_right hv hpos.le
  have hexp : H / R ≤ Real.exp (dist u v) := by
    rw [div_le_iff₀ hR]; linarith
  calc Real.log (H / R) ≤ Real.log (Real.exp (dist u v)) :=
        Real.log_le_log (div_pos (hR.trans hRH) hR) hexp
    _ = dist u v := Real.log_exp _

/-- Under precise invariance of `B_R`, the translates of a deeper closed horoball `B̄_H`, `H > R`,
form a closed set. -/
private theorem isClosed_iUnion_closedHoroball {R H : ℝ} (hR : 0 < R) (hRH : R < H)
    (hP : HoroballPreciselyInvariant R) :
    IsClosed (⋃ γ : Γ, baseAction γ ⁻¹' closedHoroball H) := by
  have hlog : 0 < Real.log (H / R) := Real.log_pos ((one_lt_div hR).mpr hRH)
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose γ hγ using fun n => Set.mem_iUnion.mp (hx n)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hlog
  have key : ∀ n, N ≤ n → baseAction (γ n) z ∈ horoball R := by
    intro n hn
    by_contra hcon
    rw [mem_horoball_iff, not_lt] at hcon
    have := log_le_dist_of_mem hR hRH (hγ n) hcon
    rw [baseAction_dist] at this
    exact absurd (hN n hn) (not_lt.mpr this)
  have coset : ∀ n, N ≤ n → ∃ k : ℤ, γ n = a₀ ^ k * γ N := by
    intro n hn
    have h := hP (γ n * (γ N)⁻¹) (baseAction (γ N) z) (key N le_rfl) (by
      rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel_right]
      exact key n hn)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩
  have hmem : ∀ n, N ≤ n → x n ∈ baseAction (γ N) ⁻¹' closedHoroball H := by
    intro n hn
    obtain ⟨k, hk⟩ := coset n hn
    have h := hγ n
    rw [Set.mem_preimage, hk, map_mul, Homeomorph.mul_apply,
      baseAction_a₀_zpow_mem_closedHoroball_iff] at h
    exact h
  have hcl : IsClosed (baseAction (γ N) ⁻¹' closedHoroball H) :=
    (isClosed_closedHoroball _).preimage (baseAction (γ N)).continuous
  exact Set.mem_iUnion.mpr
    ⟨γ N, hcl.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, hmem⟩)⟩

/-- The horocyclic coordinate `w = cuspCoord z` is smooth on `ℍ`. -/
private theorem contMDiff_cuspCoord :
    ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ)) ∞ (fun z : UpperHalfPlane => (cuspCoord z : ℂ)) := by
  have hcoe : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ)) ∞ (fun z : UpperHalfPlane => (z : ℂ)) :=
    fun _ => contMDiffAt_extChartAt
  refine ((UpperHalfPlane.contDiffOn_mobius cuspCoordMat).contMDiffOn.comp_contMDiff hcoe
    fun z => z.im_pos).congr fun z => ?_
  exact ToricCap.coe_cuspCoord z

/-- The collar coordinates `s = 2 re w`, `r = (1/2) / im w`. -/
private def horoS (z : UpperHalfPlane) : ℝ := 2 * (cuspCoord z).re

private def horoR (z : UpperHalfPlane) : ℝ := (1/2) / (cuspCoord z).im

private theorem contMDiff_horoS : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℝ)) ∞ horoS :=
  contMDiff_const.mul ((Complex.reCLM.contDiff.contMDiff).comp contMDiff_cuspCoord)

private theorem contMDiff_horoR : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℝ)) ∞ horoR := by
  intro z
  have him : ContMDiffAt (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℝ)) ∞ (fun z : UpperHalfPlane => (cuspCoord z).im) z :=
    ((Complex.imCLM.contDiff.contMDiff).comp contMDiff_cuspCoord) z
  exact ((contDiffAt_const.div contDiffAt_id (UpperHalfPlane.im_pos _).ne').contMDiffAt).comp z him

private theorem horoS_a₀ (z : UpperHalfPlane) : horoS (a₀ • z) = horoS z + 1 := by
  simp only [horoS]
  change 2 * (cuspCoord (baseAction (a₀ ^ (1:ℤ)) z)).re = _
  rw [re_cuspCoord_a₀_zpow]; push_cast; ring

private theorem horoR_a₀ (z : UpperHalfPlane) : horoR (a₀ • z) = horoR z := by
  simp only [horoR]
  change (1/2) / (cuspCoord (baseAction (a₀ ^ (1:ℤ)) z)).im = _
  rw [im_cuspCoord_a₀_zpow]

/-- A cutoff correction `ψ` on `ℍ`, covariant under the cusp loop, extends by equivariance from
the horoball `B_{1/2}` to a smooth equivariant map with zero cocycle. -/
private theorem equivariant_extension (ψ : UpperHalfPlane → Fin 4 → ℝ)
    (hψs : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ ψ)
    (hψ : ∀ z, ψ (a₀ • z) = (realMat (homologyRep a₀ : M4)).mulVec (ψ z))
    (H : ℝ) (hH : 1/2 < H) (hsupp : ∀ z, ψ z ≠ 0 → z ∈ closedHoroball H) :
    ∃ ζ : UpperHalfPlane → Fin 4 → ℝ, ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ ζ ∧
      (∀ (g : Γ) z, ζ (g • z) = (realMat (homologyRep g : M4)).mulVec (ζ z)) ∧
      ∀ z, z ∈ horoball (1/2) → ζ z = ψ z := by
  classical
  have hP := horoballPreciselyInvariant (R := 1/2) le_rfl
  -- the cusp subgroup acts covariantly on `ψ`
  let S : Subgroup Γ :=
    { carrier := {g | ∀ z, ψ (g • z) = (realMat (homologyRep g : M4)).mulVec (ψ z)}
      mul_mem' := fun {g g'} hg hg' z => by
        rw [mul_smul, hg, hg', map_mul, Units.val_mul, realMat_mul, Matrix.mulVec_mulVec]
      one_mem' := fun z => by simp [realMat_one]
      inv_mem' := fun {g} hg z => by
        have h := hg (g⁻¹ • z)
        rw [smul_inv_smul] at h
        rw [h, Matrix.mulVec_mulVec, ← realMat_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one, realMat_one, Matrix.one_mulVec] }
  have hcusp : ∀ g ∈ Subgroup.zpowers a₀, ∀ z,
      ψ (g • z) = (realMat (homologyRep g : M4)).mulVec (ψ z) := by
    intro g hg
    exact (Subgroup.zpowers_le.mpr (show a₀ ∈ S from hψ)) hg
  -- the extension
  let ζ : UpperHalfPlane → Fin 4 → ℝ := fun z =>
    if hz : ∃ g : Γ, g⁻¹ • z ∈ horoball (1/2) then
      (realMat (homologyRep hz.choose : M4)).mulVec (ψ (hz.choose⁻¹ • z)) else 0
  have hwd : ∀ (g : Γ) z, g⁻¹ • z ∈ horoball (1/2) →
      ζ z = (realMat (homologyRep g : M4)).mulVec (ψ (g⁻¹ • z)) := by
    intro g z hz
    have hex : ∃ g : Γ, g⁻¹ • z ∈ horoball (1/2) := ⟨g, hz⟩
    simp only [ζ, dif_pos hex]
    set g' := hex.choose
    have hg' : g'⁻¹ • z ∈ horoball (1/2) := hex.choose_spec
    have hk : g'⁻¹ * g ∈ Subgroup.zpowers a₀ := by
      refine hP (g'⁻¹ * g) (g⁻¹ • z) hz ?_
      change (g'⁻¹ * g) • g⁻¹ • z ∈ horoball (1/2)
      rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]
      exact hg'
    have e := hcusp _ hk (g⁻¹ • z)
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one] at e
    rw [e, Matrix.mulVec_mulVec, ← realMat_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have hzero : ∀ z, (¬ ∃ g : Γ, g⁻¹ • z ∈ horoball (1/2)) → ζ z = 0 := by
    intro z hz
    simp only [ζ, dif_neg hz]
  refine ⟨ζ, ?_, ?_, ?_⟩
  · intro z₀
    by_cases hz₀ : ∃ g : Γ, g⁻¹ • z₀ ∈ horoball (1/2)
    · obtain ⟨g, hg⟩ := hz₀
      have hopen : IsOpen ((fun z : UpperHalfPlane => g⁻¹ • z) ⁻¹' horoball (1/2)) :=
        (isOpen_horoball _).preimage (continuous_const_smul _)
      have hsm : ContMDiffAt (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞
          (fun z => (realMat (homologyRep g : M4)).mulVec (ψ (g⁻¹ • z))) z₀ :=
        ((Matrix.mulVecLin (realMat (homologyRep g : M4))).toContinuousLinearMap.contDiff.contMDiff.comp
          (hψs.comp (contMDiff_baseSmul g⁻¹))) z₀
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hg] with z hz
      exact hwd g z hz
    · have hC := isClosed_iUnion_closedHoroball (by norm_num) hH hP
      have hz₀C : z₀ ∉ ⋃ γ : Γ, baseAction γ ⁻¹' closedHoroball H := by
        intro hmem
        obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hmem
        refine hz₀ ⟨γ⁻¹, ?_⟩
        rw [inv_inv]
        exact lt_of_lt_of_le hH hγ
      refine (contMDiffAt_const (c := (0 : Fin 4 → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hz₀C] with z hz
      by_cases hex : ∃ g : Γ, g⁻¹ • z ∈ horoball (1/2)
      · obtain ⟨g, hg⟩ := hex
        rw [hwd g z hg]
        by_contra hne
        have hψne : ψ (g⁻¹ • z) ≠ 0 := fun h0 => hne (by rw [h0, Matrix.mulVec_zero])
        exact hz (Set.mem_iUnion.mpr ⟨g⁻¹, hsupp _ hψne⟩)
      · exact hzero z hex
  · intro k z
    by_cases hex : ∃ g : Γ, g⁻¹ • z ∈ horoball (1/2)
    · obtain ⟨g, hg⟩ := hex
      have hg' : (k * g)⁻¹ • (k • z) ∈ horoball (1/2) := by
        rw [mul_inv_rev, mul_smul, inv_smul_smul]; exact hg
      rw [hwd (k * g) (k • z) hg', hwd g z hg, mul_inv_rev, mul_smul, inv_smul_smul, map_mul,
        Units.val_mul, realMat_mul, Matrix.mulVec_mulVec]
    · have hex' : ¬ ∃ g : Γ, g⁻¹ • (k • z) ∈ horoball (1/2) := by
        rintro ⟨g, hg⟩
        refine hex ⟨k⁻¹ * g, ?_⟩
        rw [mul_inv_rev, inv_inv, mul_smul]
        exact hg
      rw [hzero _ hex', hzero _ hex, Matrix.mulVec_zero]
  · intro z hz
    have h1 : (1 : Γ)⁻¹ • z ∈ horoball (1/2) := by rw [inv_one, one_smul]; exact hz
    rw [hwd 1 z h1, inv_one, one_smul, map_one, Units.val_one, realMat_one, Matrix.one_mulVec]

/-- A collar family of translations with zero first defect coordinate is, on a compact annulus and
up to a constant integral vector, the restriction to the horocycles of a smooth translation lift of
boundary class `(0, λ₁)`. -/
private theorem second_coordinate_lift (a b c d : ℝ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (v : ℝ × ℝ → Fin 4 → ℝ) (lambda : Λ)
    (hvs : ContDiffOn ℝ ∞ v (Set.univ ×ˢ Set.Ioo a d))
    (hv : ∀ s r, r ∈ Set.Ioo a d →
      v (s+1,r)-M₀ℝ.mulVec (v (s,r))=(fun i => (lambda i:ℝ)))
    (hl : lambda 0=0) :
    ∃ h : SmoothTranslationLift, boundaryClass h = (0, lambda 1) ∧ ∃ u : Λ, ∃ J : Set ℝ,
      IsOpen J ∧ Set.Icc b c ⊆ J ∧ J ⊆ Set.Ioo a d ∧
      ∀ (s : ℝ) (r : Collar), (r:ℝ) ∈ J →
        h.lift (horoPoint (1/2) (by norm_num) s r) = v (s, r) + fun i => (u i : ℝ) := by
  -- a global translation of the same boundary class
  obtain ⟨h, hh⟩ : ((0 : ℤ), lambda 1) ∈ Set.range boundaryClass := by
    rw [global_boundary_image]; rfl
  simp only [boundaryClass, Prod.mk.injEq] at hh
  set δ : Λ := lambda - h.cocycle a₀ with hδ
  set u : Λ := ![-δ 3, δ 2, 0, 0] with hu
  have hMu : M₀ℝ.mulVec (fun i => (u i : ℝ)) =
      (fun i => (u i : ℝ)) + (fun i => (lambda i : ℝ)) - (fun i => (h.cocycle a₀ i : ℝ)) := by
    rw [M₀ℝ_mulVec]
    funext i
    have h0 : δ 0 = 0 := by rw [hδ, Pi.sub_apply, hl, hh.1, sub_self]
    have h1 : δ 1 = 0 := by rw [hδ, Pi.sub_apply, hh.2, sub_self]
    have hδi : ∀ j, (lambda j : ℝ) - (h.cocycle a₀ j : ℝ) = (δ j : ℝ) := fun j => by
      rw [hδ, Pi.sub_apply]; push_cast; ring
    fin_cases i
    · simp [hu]; have := hδi 0; rw [h0] at this; push_cast at this ⊢; linarith
    · simp [hu]; have := hδi 1; rw [h1] at this; push_cast at this ⊢; linarith
    · simp [hu]; have := hδi 2; linarith
    · simp [hu]; have := hδi 3; linarith
  -- the radial bump
  set m := min (b - a) (d - c) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; exact half_pos (lt_min (by linarith) (by linarith))
  have hma : m ≤ (b - a) / 2 := by rw [hm]; linarith [min_le_left (b - a) (d - c)]
  have hmd : m ≤ (d - c) / 2 := by rw [hm]; linarith [min_le_right (b - a) (d - c)]
  set ctr := (b + c) / 2
  let ρ : ContDiffBump ctr :=
    ⟨(c - b) / 2 + m / 3, (c - b) / 2 + 2 * m / 3, by linarith, by linarith⟩
  have hρ0 : ∀ r : ℝ, r ≤ b - 2 * m / 3 ∨ c + 2 * m / 3 ≤ r → ρ r = 0 := by
    intro r hr
    apply ρ.zero_of_le_dist
    rw [Real.dist_eq]
    change (c - b) / 2 + 2 * m / 3 ≤ |r - (b + c) / 2|
    rcases hr with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  -- the correction on `ℍ`
  set ψ : UpperHalfPlane → Fin 4 → ℝ := fun z =>
    ρ (horoR z) • (v (horoS z, horoR z) - h.lift z + fun i => (u i : ℝ)) with hψdef
  have hψs : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ ψ := by
    intro z₀
    by_cases hz₀ : horoR z₀ ∈ Set.Ioo a d
    · have hvz : ContMDiffAt (𝓘(ℝ,ℂ)) (𝓘(ℝ,Fin 4 → ℝ)) ∞ (fun z => v (horoS z, horoR z)) z₀ :=
        ((hvs.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _, hz₀⟩)).contMDiffAt).comp
          z₀ ((contMDiff_horoS.prodMk_space contMDiff_horoR) z₀)
      exact ((ρ.contDiff.contMDiff.comp contMDiff_horoR) z₀).smul
        ((hvz.sub (h.smooth z₀)).add contMDiffAt_const)
    · have hfar : (c - b) / 2 + 2 * m / 3 < dist (horoR z₀) ctr := by
        rw [Real.dist_eq]
        change (c - b) / 2 + 2 * m / 3 < |horoR z₀ - (b + c) / 2|
        rcases not_and_or.mp hz₀ with h' | h'
        · rw [not_lt] at h'; rw [abs_of_neg (by linarith)]; linarith
        · rw [not_lt] at h'; rw [abs_of_pos (by linarith)]; linarith
      have hopen : IsOpen {z : UpperHalfPlane | (c - b) / 2 + 2 * m / 3 < dist (horoR z) ctr} :=
        isOpen_lt continuous_const (contMDiff_horoR.continuous.dist continuous_const)
      refine (contMDiffAt_const (c := (0 : Fin 4 → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hfar] with z hz
      change ρ (horoR z) • _ = 0
      rw [ρ.zero_of_le_dist hz.le, zero_smul]
  have hψ : ∀ z, ψ (a₀ • z) = (realMat (homologyRep a₀ : M4)).mulVec (ψ z) := by
    intro z
    simp only [hψdef, horoS_a₀, horoR_a₀, Matrix.mulVec_smul]
    by_cases hz : horoR z ∈ Set.Ioo a d
    · congr 1
      have hvz := hv (horoS z) (horoR z) hz
      have hhz := h.equivariant a₀ z
      rw [homologyRep_a₀] at hhz ⊢
      have hM : ∀ x : Fin 4 → ℝ, (realMat M₀).mulVec x = M₀ℝ.mulVec x := fun _ => rfl
      rw [hM] at hhz ⊢
      rw [hhz, Matrix.mulVec_add, Matrix.mulVec_sub, hMu, sub_eq_iff_eq_add'.mp hvz]
      abel
    · rcases not_and_or.mp hz with h' | h'
      · rw [hρ0 _ (Or.inl (by rw [not_lt] at h'; linarith)), zero_smul, zero_smul]
      · rw [hρ0 _ (Or.inr (by rw [not_lt] at h'; linarith)), zero_smul, zero_smul]
  have hH : (1/2 : ℝ) < (1/2) / (c + 2 * m / 3) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hsupp : ∀ z, ψ z ≠ 0 → z ∈ closedHoroball ((1/2) / (c + 2 * m / 3)) := by
    intro z hz
    have hρne : ρ (horoR z) ≠ 0 := fun h0 => hz (by simp only [hψdef, h0, zero_smul])
    have hlt : horoR z < c + 2 * m / 3 := by
      by_contra hge
      exact hρne (hρ0 _ (Or.inr (not_lt.mp hge)))
    rw [mem_closedHoroball_iff]
    have him := (cuspCoord z).im_pos
    change (1/2) / (cuspCoord z).im < c + 2 * m / 3 at hlt
    rw [div_lt_iff₀ him] at hlt
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨ζ, hζs, hζ, hζψ⟩ := equivariant_extension ψ hψs hψ _ hH hsupp
  let h' : SmoothTranslationLift :=
    { lift := fun z => h.lift z + ζ z
      smooth := h.smooth.add hζs
      cocycle := h.cocycle
      cocycle_mul := h.cocycle_mul
      equivariant := fun g z => by
        rw [h.equivariant, hζ g z, Matrix.mulVec_add]
        abel }
  refine ⟨h', Prod.ext hh.1 hh.2, u, Metric.ball ctr ρ.rIn, Metric.isOpen_ball, fun x hx => ?_,
    fun x hx => ?_, fun s r hr => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change -((c - b) / 2 + m / 3) < x - (b + c) / 2 ∧ x - (b + c) / 2 < (c - b) / 2 + m / 3
    constructor <;> linarith [hx.1, hx.2]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    change -((c - b) / 2 + m / 3) < x - (b + c) / 2 ∧ x - (b + c) / 2 < (c - b) / 2 + m / 3 at hx
    constructor <;> linarith [hx.1, hx.2]
  · set z := horoPoint (1/2) (by norm_num) s r with hzdef
    have hzB : z ∈ horoball (1/2) := horoPoint_mem_horoball _ _ _ _
    have hS : horoS z = s := by
      simp only [horoS, hzdef, re_cuspCoord_horoPoint]; ring
    have hR : horoR z = r := by
      simp only [horoR, hzdef, im_cuspCoord_horoPoint]
      exact div_div_cancel₀ (by norm_num)
    have hρ1 : ρ (r : ℝ) = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hr)
    change h.lift z + ζ z = _
    rw [hζψ z hzB]
    simp only [hψdef, hS, hR, hρ1, one_smul]
    abel

/-- A collar family of translations with zero first defect coordinate is realized exactly, on a
compact annulus, by a global smooth translation of the residue open center. -/
theorem second_coordinate_exact_annulus (r₁ r₂ : ℤ) (a b c d : ℝ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (v : ℝ × ℝ → Fin 4 → ℝ) (lambda : Λ)
    (hvs : ContDiffOn ℝ ∞ v (Set.univ ×ˢ Set.Ioo a d))
    (hv : ∀ s r, r ∈ Set.Ioo a d →
      v (s+1,r)-M₀ℝ.mulVec (v (s,r))=(fun i => (lambda i:ℝ)))
    (hl : lambda 0=0) :
  ∃ h : SmoothTranslationLift,
    let H := globalTranslation r₁ r₂ h
    (∀ x, (residueData r₁ r₂).baseProjection (H x)=(residueData r₁ r₂).baseProjection x) ∧
    ∃ J : Set ℝ, IsOpen J ∧ Set.Icc b c ⊆ J ∧ J ⊆ Set.Ioo a d ∧
      ∀ (x : Fin 4 → ℝ) (s : ℝ) (r : Collar), (r:ℝ) ∈ J →
        H (residueEnd r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ x) s,r))=
          residueEnd r₁ r₂
            (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ (x+v (s,r))) s,r) := by
  obtain ⟨h, -, u, J, hJ, hbcJ, hJad, hlift⟩ :=
    second_coordinate_lift a b c d ha hab hbc hcd hd v lambda hvs hv hl
  refine ⟨h, fun x => ?_, J, hJ, hbcJ, hJad, fun x s r hr => ?_⟩
  · obtain ⟨⟨z, y⟩, rfl⟩ := Quotient.mk_surjective x
    change (residueData r₁ r₂).baseProjection
      (globalTranslation r₁ r₂ h ((residueData r₁ r₂).openCenterMk (z, y))) =
      (residueData r₁ r₂).baseProjection ((residueData r₁ r₂).openCenterMk (z, y))
    rw [globalTranslation_point, LatticeData.baseProjection_mk, LatticeData.baseProjection_mk]
  · rw [residueEnd_point, globalTranslation_point, ← residueEnd_point, hlift s r hr]
    congr 3
    have hu0 : integerLattice.mkQ (fun i => (u i : ℝ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((mem_integerLattice _).mpr ⟨u, fun _ => rfl⟩)
    rw [← add_assoc, map_add _ (x + v (s, r)), hu0, add_zero]

/-! ### The signed charge of every admitted attachment -/

open _root_.Center.Native

/-- The lattice translation `t_λ` in the residue deck group. -/
def residueTranslation (r₁ r₂ : ℤ) (lambda : Λ) : (residueData r₁ r₂).DeckGroup :=
  ⟨translationHomeo lambda,(residueData r₁ r₂).translationHomeo_mem lambda⟩
/-- The lift `ã₁` in the residue deck group. -/
def residueLiftOne (r₁ r₂ : ℤ) : (residueData r₁ r₂).DeckGroup :=
  ⟨(residueData r₁ r₂).liftHomeo₁,(residueData r₁ r₂).liftHomeo₁_mem⟩
/-- The lift `ã₂` in the residue deck group. -/
def residueLiftTwo (r₁ r₂ : ℤ) : (residueData r₁ r₂).DeckGroup :=
  ⟨(residueData r₁ r₂).liftHomeo₂,(residueData r₁ r₂).liftHomeo₂_mem⟩
/-- The cusp lift `ã₀ = (ã₁ ã₂)⁻¹` in the residue deck group. -/
def residueLiftZero (r₁ r₂ : ℤ) : (residueData r₁ r₂).DeckGroup :=
  (residueLiftOne r₁ r₂ * residueLiftTwo r₁ r₂)⁻¹

/-- The charge `γ` of the affine part is additive on affine lifts of the residue datum. -/
private theorem affinePart_zero_mul (r₁ r₂ : ℤ) {e₁ e₂ : Total 4 ≃ₜ Total 4}
    (h₁ : e₁ ∈ (residueData r₁ r₂).AffineLift) (h₂ : e₂ ∈ (residueData r₁ r₂).AffineLift) :
    affinePart (e₁ * e₂) 0 = affinePart e₁ 0 + affinePart e₂ 0 := by
  obtain ⟨g₁, c₁, h₁⟩ := h₁
  obtain ⟨g₂, c₂, h₂⟩ := h₂
  have hpart : ∀ {e : Total 4 ≃ₜ Total 4} {g : Γ} {c : E 4},
      (residueData r₁ r₂).IsAffineLift e g c → affinePart e = c := fun h => by
    simp [affinePart, h.1]
  rw [hpart ((residueData r₁ r₂).isAffineLift_mul h₁ h₂), hpart h₁, hpart h₂, Pi.add_apply]
  have := chargeReal_linRepReal g₁ c₂
  rw [chargeReal_γ, chargeReal_γ] at this
  exact (congrArg (· + c₁ 0) this).trans (add_comm _ _)

/-- The charge of the affine part is an integer character of the residue deck group, by its
values `12 γ(λ)`, `4`, `-3` on the generators. -/
private theorem residue_character_exists (r₁ r₂ : ℤ) :
    ∃ chi : (residueData r₁ r₂).DeckGroup →* Multiplicative ℤ,
      (∀ g, ((chi g).toAdd:ℝ)=12*(LinearMap.id : ℝ →ₗ[ℝ] ℝ) (affinePart g.1 0)) ∧
      (∀ g h, chi (h*g*h⁻¹)=chi g) ∧
      ∀ g v, affinePart g.1 0=v → ((chi g).toAdd:ℝ)=12*(LinearMap.id : ℝ →ₗ[ℝ] ℝ) v := by
  set D := residueData r₁ r₂
  refine AffineCharge.integer_character_on_generators (G := D.DeckGroup) (E := ℝ) 1
    (fun g => affinePart g.1 0) (fun g h => ?_) LinearMap.id (fun _ _ => rfl) 12
    (Subtype.val ⁻¹' D.generators) (Subgroup.closure_closure_coe_preimage) ?_
  · rw [Subgroup.coe_mul, affinePart_zero_mul r₁ r₂ (D.deckGroup_le_affineLift g.2)
      (D.deckGroup_le_affineLift h.2)]
    rfl
  · rintro ⟨e, he⟩ hg
    simp only [Set.mem_preimage, LatticeData.generators, Set.mem_union, Set.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with ⟨l, rfl⟩ | rfl | rfl
    · exact ⟨12 * l 0, by simp [affinePart, realVec]⟩
    · refine ⟨4, ?_⟩
      have h0 : (fillingVector 0 r₁ 0 : ℝ) = 1 := by
        exact_mod_cast (filling_fixed_charge r₁ r₂).2.2.1
      simp [affinePart, LatticeData.shift₁, realVec, D, residueData, h0]
      norm_num
    · refine ⟨-3, ?_⟩
      have h0 : (fillingVector 1 r₂ 0 : ℝ) = -1 := by
        exact_mod_cast (filling_fixed_charge r₁ r₂).2.2.2
      simp [affinePart, LatticeData.shift₂, realVec, D, residueData, h0]
      norm_num

/-- The charge character `g ↦ 12 γ(c_g)` of the residue deck group. -/
def residueCharacter (r₁ r₂ : ℤ) : (residueData r₁ r₂).DeckGroup →* Multiplicative ℤ :=
  (residue_character_exists r₁ r₂).choose

/-- The charge character is the real charge `12 γ(c_g)` of the affine part. -/
theorem residueCharacter_real (r₁ r₂ : ℤ) (g : (residueData r₁ r₂).DeckGroup) :
  ((residueCharacter r₁ r₂ g).toAdd:ℝ)=deckChargeReal g.1 :=
  (residue_character_exists r₁ r₂).choose_spec.1 g

private theorem residueCharacter_eq (r₁ r₂ : ℤ) {g : (residueData r₁ r₂).DeckGroup} {z : ℤ}
    (h : deckChargeReal g.1 = z) : residueCharacter r₁ r₂ g = Multiplicative.ofAdd z := by
  apply Multiplicative.toAdd.injective
  exact_mod_cast (residueCharacter_real r₁ r₂ g).trans h

/-- The charge character on the generators: `t_λ ↦ 12 γ(λ)`, `ã₁ ↦ 4`, `ã₂ ↦ -3`, `ã₀ ↦ -1`. -/
theorem residue_character_generators (r₁ r₂ : ℤ) (lambda : Λ) :
  residueCharacter r₁ r₂ (residueTranslation r₁ r₂ lambda)=Multiplicative.ofAdd (12*γ lambda) ∧
  residueCharacter r₁ r₂ (residueLiftOne r₁ r₂)=Multiplicative.ofAdd 4 ∧
  residueCharacter r₁ r₂ (residueLiftTwo r₁ r₂)=Multiplicative.ofAdd (-3) ∧
  residueCharacter r₁ r₂ (residueLiftZero r₁ r₂)=Multiplicative.ofAdd (-1) := by
  have h1 : residueCharacter r₁ r₂ (residueLiftOne r₁ r₂)=Multiplicative.ofAdd 4 := by
    apply residueCharacter_eq
    have h0 : (fillingVector 0 r₁ 0 : ℝ) = 1 := by
      exact_mod_cast (filling_fixed_charge r₁ r₂).2.2.1
    simp [residueLiftOne, deckChargeReal, affinePart, LatticeData.shift₁, realVec, residueData, h0]
    norm_num
  have h2 : residueCharacter r₁ r₂ (residueLiftTwo r₁ r₂)=Multiplicative.ofAdd (-3) := by
    apply residueCharacter_eq
    have h0 : (fillingVector 1 r₂ 0 : ℝ) = -1 := by
      exact_mod_cast (filling_fixed_charge r₁ r₂).2.2.2
    simp [residueLiftTwo, deckChargeReal, affinePart, LatticeData.shift₂, realVec, residueData, h0]
    norm_num
  refine ⟨?_, h1, h2, ?_⟩
  · apply residueCharacter_eq
    simp [residueTranslation, deckChargeReal, affinePart, realVec, γ]
  · rw [residueLiftZero, map_inv, map_mul, h1, h2, ← ofAdd_add, ← ofAdd_neg]
    norm_num

/-- The translated meridian `t_λ ã₀`. -/
def translatedMeridian (r₁ r₂ : ℤ) (lambda : Λ) : (residueData r₁ r₂).DeckGroup :=
  residueTranslation r₁ r₂ lambda * residueLiftZero r₁ r₂

/-- The positive meridian `s ↦ (z(s), p_c(s) + b(s))` of a lift `b` of class `λ` ends at the image
of its start under `t_λ ã₀`; both ends give the same point of the open center. -/
theorem positive_meridian_endpoints (r₁ r₂ : ℤ) (lambda : Λ) (b : ℝ → Fin 4 → ℝ)
    (hb : ∀ s, b (s+1)-M₀ℝ.mulVec (b s)=(fun i => (lambda i:ℝ))) (r : Collar) :
  let path := fun s : ℝ => (horoPoint (1/2) (by norm_num) s r,
    cuspPolynomial (residueCuspShift r₁ r₂) s+b s)
  path 1=(translatedMeridian r₁ r₂ lambda).1 (path 0) ∧
  (residueData r₁ r₂).openCenterMk (path 1)=(residueData r₁ r₂).openCenterMk (path 0) := by
  intro path
  have hend : path 1=(translatedMeridian r₁ r₂ lambda).1 (path 0) := by
    have hl := ((residueData r₁ r₂).liftHomeo₀_isAffineLift).1 (path 0)
    have ha : (residueData r₁ r₂).linRepReal a₀ = M₀ℝ := paperData_linRepReal_a₀
    rw [ha, residue_lift_word] at hl
    have hb1 : b 1 = M₀ℝ.mulVec (b 0) + (fun i => (lambda i:ℝ)) := by
      rw [← hb 0, zero_add]; abel
    change path 1 = translationHomeo lambda ((residueData r₁ r₂).liftHomeo₀ (path 0))
    rw [hl, translationHomeo_apply]
    simp only [path, cuspPolynomial]
    refine Prod.ext ?_ ?_
    · have := horoPoint_add_int (1/2) (by norm_num) 0 1 r
      simpa using this
    · rw [hb1]
      simp only [zero_smul, add_zero, zero_add, one_smul, sub_self, mul_zero, zero_mul, zero_div]
      unfold realVec
      abel
  refine ⟨hend, ?_⟩
  rw [hend]
  exact (residueData r₁ r₂).openCenterMk_smul (translatedMeridian r₁ r₂ lambda) (path 0)

/-- The translated meridian of a lift of class `λ` has charge `12 λ₀ - 1`; it is a unit only for
`λ₀ = 0`, where it is `-1`, never `+1`, and it does not depend on the lattice lift. -/
theorem signed_attachment_charge (r₁ r₂ : ℤ) (lambda : Λ) :
  residueCharacter r₁ r₂ (translatedMeridian r₁ r₂ lambda)=Multiplicative.ofAdd (12*lambda 0-1) ∧
  (12*lambda 0-1=-1 ↔ lambda 0=0) ∧
  ((12*lambda 0-1).natAbs=1 ↔ lambda 0=0) ∧
  12*lambda 0-1 ≠ 1 ∧
  ∀ mu : Λ, 12*(lambda+mu-M₀.mulVec mu) 0-1=12*lambda 0-1 := by
  obtain ⟨ht, -, -, h0⟩ := residue_character_generators r₁ r₂ lambda
  refine ⟨?_, by omega, by omega, by omega, fun mu => ?_⟩
  · rw [translatedMeridian, map_mul, ht, h0, ← ofAdd_add]
    rfl
  · have := γ_M₀ mu
    simp only [γ, LinearMap.proj_apply] at this
    simp only [Pi.add_apply, Pi.sub_apply, this]
    ring

/-- At the native residues the charge of `t_{ℓ e_γ} ã₀` is the native deck character of the
meridian relator, `p(ℓ) = 12 ℓ - 1`. -/
theorem native_meridian_character (ell : ℤ) :
  residueCharacter 0 0 (translatedMeridian 0 0 (ell • eγ))=
    deckCharacter (meridianRelator ell) ∧
  12*ell-1=p ell := by
  have hp : 12*ell-1=p ell := (p_eq ell).symm
  refine ⟨?_, hp⟩
  rw [(signed_attachment_charge 0 0 (ell • eγ)).1, deckCharacter_meridianRelator, ← hp]
  simp [eγ]

/-! ### The admitted native truncated assembly -/

/-- A smooth map out of the residue boundary times the collar is smooth at a point when a lift of
it to `(ℝ⁴ × ℝ) × (0,1)` is smooth near a lift of the point. -/
private theorem contMDiffAt_boundary_of_lift (r₁ r₂ : ℤ) {F H N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (J : ModelWithCorners ℝ F H) (g : ResidueBoundary r₁ r₂ × Collar → N)
    (G : ((Fin 4 → ℝ) × ℝ) × Collar → N) (p₀ : (Fin 4 → ℝ) × ℝ) (r₀ : Collar)
    (hG : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) J ∞ G (p₀, r₀))
    (hg : ∀ᶠ q in 𝓝 (p₀, r₀),
      g (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ q.1.1) q.1.2, q.2) = G q) :
    ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) J ∞ g
      (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ p₀.1) p₀.2, r₀) := by
  have hloc := (nativeData.total_smooth (residueCuspShift r₁ r₂)).2 p₀
  set L := hloc.localInverse
  set w₀ : ResidueBoundary r₁ r₂ × Collar :=
    (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ p₀.1) p₀.2, r₀)
  have hLx : L w₀.1 = p₀ := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hL : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
      (fun w : ResidueBoundary r₁ r₂ × Collar => (L w.1, w.2)) w₀ :=
    (hloc.localInverse_contMDiffAt.comp w₀ contMDiffAt_fst).prodMk contMDiffAt_snd
  have hG' : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) J ∞ G (L w₀.1, w₀.2) := by
    rw [hLx]; exact hG
  refine (hG'.comp w₀ hL).congr_of_eventuallyEq ?_
  have htend : Filter.Tendsto (fun w : ResidueBoundary r₁ r₂ × Collar => (L w.1, w.2)) (𝓝 w₀)
      (𝓝 (p₀, r₀)) := by
    have := hL.continuousAt.tendsto
    rwa [hLx] at this
  have hsrc : ∀ᶠ w in 𝓝 w₀, w.1 ∈ L.source :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (L.open_source.mem_nhds hloc.localInverse_mem_source)
  filter_upwards [htend.eventually hg, hsrc] with w hw hws
  have h1 := hloc.localInverse_right_inv hws
  simp only [Function.comp_apply]
  rw [← hw]
  exact congrArg (fun z => g (z, w.2)) h1.symm

/-- An open-embedding composite into an open subset is an open embedding into it. -/
private theorem isOpenEmbedding_codRestrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set Y} (F : X → U) (hF : IsOpenEmbedding (fun x => (F x : Y))) : IsOpenEmbedding F := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hF.continuous.subtype_mk _) (fun x y h => hF.injective (congrArg Subtype.val h)) ?_
  intro V hV
  have : F '' V = Subtype.val ⁻¹' ((fun x => (F x : Y)) '' V) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, Subtype.ext hxy⟩
  rw [this]
  exact (hF.isOpenMap V hV).preimage continuous_subtype_val

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations
/-- An annular attachment datum of the residues `(r₁, r₂)`: a smooth translation family `v` on
the collar annulus `a < r < b` with constant defect `λ`, and the gluing annulus `lo < r < hi`. -/
structure AnnularAttachment where
  r₁ : ℤ
  r₂ : ℤ
  a : ℝ
  lo : ℝ
  hi : ℝ
  b : ℝ
  a_pos : 0 < a
  a_lo : a < lo
  lo_hi : lo < hi
  hi_b : hi < b
  b_one : b < 1
  lift : ℝ × ℝ → Fin 4 → ℝ
  smooth : ContDiffOn ℝ ∞ lift (Set.univ ×ˢ Set.Ioo a b)
  lambda : Λ
  equivariant : ∀ s r, r ∈ Set.Ioo a b →
    lift (s+1,r)-M₀ℝ.mulVec (lift (s,r))=(fun i => (lambda i:ℝ))
namespace AnnularAttachment
/-- The full defect class of the attachment. -/
def sigma (D : AnnularAttachment) : integralCoinvariants := Submodule.Quotient.mk D.lambda
theorem sigma_coordinates (D : AnnularAttachment) :
  integralCoinvariantCoordinates D.sigma=(D.lambda 0,D.lambda 1) :=
  integralCoinvariantCoordinates_mk D.lambda
/-- The open piece: the open center minus the closed end `r ≤ lo`. -/
def openSet (D : AnnularAttachment) : Set (residueData D.r₁ D.r₂).OpenCenter :=
  (residueEnd D.r₁ D.r₂ '' {q : ResidueBoundary D.r₁ D.r₂ × Collar | (q.2:ℝ) ≤ D.lo})ᶜ
/-- The cap piece `|t| < hi`. -/
def capSet (D : AnnularAttachment) : Set ToricCap.Cap := {x | ‖ToricCap.capHeight x‖ < D.hi}
theorem openSet_open (D : AnnularAttachment) : IsOpen D.openSet :=
  ((residue_end_geometry D.r₁ D.r₂).2.2.2 D.lo (D.a_pos.trans D.a_lo)
    (D.lo_hi.trans (D.hi_b.trans D.b_one))).isOpen_compl
theorem capSet_open (D : AnnularAttachment) : IsOpen D.capSet :=
  isOpen_lt ToricCap.continuous_capHeight.norm continuous_const
/-- The open piece as an open subset. -/
def openPart (D : AnnularAttachment) : TopologicalSpace.Opens (residueData D.r₁ D.r₂).OpenCenter :=
  ⟨D.openSet,D.openSet_open⟩
/-- The cap piece as an open subset. -/
def capPart (D : AnnularAttachment) : TopologicalSpace.Opens ToricCap.Cap := ⟨D.capSet,D.capSet_open⟩
/-- The gluing annulus `lo < r < hi`. -/
abbrev Overlap (D : AnnularAttachment) :=
  {q : ResidueBoundary D.r₁ D.r₂ × Collar // D.lo < (q.2:ℝ) ∧ (q.2:ℝ) < D.hi}

private theorem lift_continuous (D : AnnularAttachment) {r : ℝ} (hr : r ∈ Set.Ioo D.a D.b) :
    Continuous fun s : ℝ => D.lift (s, r) :=
  D.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    fun _ => ⟨Set.mem_univ _, hr⟩

/-- The translation section `s ↦ [ε v(s, r)]`, `ε ∈ ℤ`, of a radius `r` of the annulus. -/
private def annSection (D : AnnularAttachment) (ε : ℤ) {r : ℝ} (hr : r ∈ Set.Ioo D.a D.b) :
    nativeData.Section :=
  ⟨⟨fun s => integerLattice.mkQ ((ε : ℝ) • D.lift (s, r)), integerLattice.continuous_mkQ.comp
    ((D.lift_continuous hr).const_smul (ε : ℝ))⟩, fun s => by
      change integerLattice.mkQ ((ε : ℝ) • D.lift (s + 1, r)) =
        nativeData.fibreMonodromy (integerLattice.mkQ ((ε : ℝ) • D.lift (s, r)))
      have h0 : integerLattice.mkQ ((ε : ℝ) • fun i => (D.lambda i : ℝ)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ((mem_integerLattice _).mpr
          ⟨ε • D.lambda, fun i => by simp⟩)
      rw [MappingTorus.LatticeModel.Data.fibreMonodromy_mk,
        sub_eq_iff_eq_add'.mp (D.equivariant s r hr), smul_add, map_add, h0, add_zero]
      change _ = integerLattice.mkQ (realMonodromy _)
      rw [realMonodromy_apply, Matrix.mulVec_smul]⟩

private theorem annSection_apply (D : AnnularAttachment) (ε : ℤ) {r : ℝ}
    (hr : r ∈ Set.Ioo D.a D.b) (s : ℝ) :
    (D.annSection ε hr).1 s = integerLattice.mkQ ((ε : ℝ) • D.lift (s, r)) := rfl

/-- The shift `([x, s], r) ↦ ([x + ε v(s, r)], s], r)` on the annulus `a < r < b`, the identity
elsewhere. -/
private def shift (D : AnnularAttachment) (ε : ℤ) (w : ResidueBoundary D.r₁ D.r₂ × Collar) :
    ResidueBoundary D.r₁ D.r₂ × Collar :=
  if h : (w.2 : ℝ) ∈ Set.Ioo D.a D.b then
    (nativeData.translation (residueCuspShift D.r₁ D.r₂) (D.annSection ε h) w.1, w.2) else w

private theorem shift_snd (D : AnnularAttachment) (ε : ℤ) (w : ResidueBoundary D.r₁ D.r₂ × Collar) :
    (D.shift ε w).2 = w.2 := by
  unfold shift; split_ifs <;> rfl

private theorem shift_point (D : AnnularAttachment) (ε : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar)
    (hr : (r : ℝ) ∈ Set.Ioo D.a D.b) :
    D.shift ε (nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s, r) =
      (nativeData.point (residueCuspShift D.r₁ D.r₂)
        (integerLattice.mkQ (x + (ε : ℝ) • D.lift (s, r))) s, r) := by
  simp only [shift, dif_pos hr]
  rw [MappingTorus.LatticeModel.Data.translation_mk, annSection_apply, map_add]

private theorem shift_neg_shift (D : AnnularAttachment) (ε : ℤ)
    (w : ResidueBoundary D.r₁ D.r₂ × Collar) : D.shift (-ε) (D.shift ε w) = w := by
  obtain ⟨z, r⟩ := w
  by_cases hr : (r : ℝ) ∈ Set.Ioo D.a D.b
  · obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) z
    change D.shift (-ε) (D.shift ε (nativeData.point _ (integerLattice.mkQ x) s, r)) =
      (nativeData.point _ (integerLattice.mkQ x) s, r)
    rw [D.shift_point ε x s r hr, D.shift_point (-ε) _ s r hr]
    congr 3
    push_cast
    rw [neg_smul, add_neg_cancel_right]
  · simp only [shift, dif_neg hr]

private theorem contMDiffAt_shift (D : AnnularAttachment) (ε : ℤ)
    (w : ResidueBoundary D.r₁ D.r₂ × Collar) (hw : (w.2 : ℝ) ∈ Set.Ioo D.a D.b) :
    ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ (D.shift ε) w := by
  obtain ⟨z, r⟩ := w
  obtain ⟨⟨x₀, s₀⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) z
  have hval : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)) ∞ (Subtype.val : Collar → ℝ) :=
    contMDiff_subtype_val (U := (⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  set G : ((Fin 4 → ℝ) × ℝ) × Collar → ResidueBoundary D.r₁ D.r₂ × Collar := fun q =>
    (nativeData.point (residueCuspShift D.r₁ D.r₂)
      (integerLattice.mkQ (q.1.1 + (ε : ℝ) • D.lift (q.1.2, q.2))) q.1.2, q.2)
  have hliftAt : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,Fin 4 → ℝ)) ∞
      (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => D.lift (q.1.2, (q.2 : ℝ))) ((x₀, s₀), r) := by
    have h1 : ContDiffAt ℝ ∞ D.lift (s₀, (r : ℝ)) :=
      D.smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _, hw⟩)
    have h2 : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ℝ × ℝ)) ∞
        (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => (q.1.2, (q.2 : ℝ))) :=
      ContMDiff.prodMk_space ((contDiff_snd.contMDiff).comp contMDiff_fst) (hval.comp contMDiff_snd)
    exact h1.contMDiffAt.comp ((x₀, s₀), r) (h2 ((x₀, s₀), r))
  have hG : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ G ((x₀, s₀), r) := by
    have hc : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ℝ)) ∞
        (fun _ : ((Fin 4 → ℝ) × ℝ) × Collar => (ε : ℝ)) ((x₀, s₀), r) := contMDiffAt_const
    have hin : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞
        (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => (q.1.1 + (ε : ℝ) • D.lift (q.1.2, q.2), q.1.2))
        ((x₀, s₀), r) :=
      ContMDiffAt.prodMk_space ((((contDiff_fst.contMDiff).comp contMDiff_fst).contMDiffAt).add
        (hc.smul hliftAt))
        (((contDiff_snd.contMDiff).comp contMDiff_fst).contMDiffAt)
    exact (((nativeData.total_smooth _).2.contMDiff.contMDiffAt).comp _ hin).prodMk
      contMDiffAt_snd
  refine contMDiffAt_boundary_of_lift D.r₁ D.r₂ _ (D.shift ε) G (x₀, s₀) r hG ?_
  have hopen : IsOpen {q : ((Fin 4 → ℝ) × ℝ) × Collar | (q.2 : ℝ) ∈ Set.Ioo D.a D.b} :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  filter_upwards [hopen.mem_nhds hw] with q hq
  exact D.shift_point ε q.1.1 q.1.2 q.2 hq

private theorem mem_Ioo_of_overlap (D : AnnularAttachment) (q : D.Overlap) :
    (q.1.2 : ℝ) ∈ Set.Ioo D.a D.b :=
  ⟨D.a_lo.trans q.2.1, q.2.2.trans D.hi_b⟩

private theorem isOpen_overlap (D : AnnularAttachment) :
    IsOpen {q : ResidueBoundary D.r₁ D.r₂ × Collar | D.lo < (q.2:ℝ) ∧ (q.2:ℝ) < D.hi} :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- The translated cusp end on the gluing annulus. -/
def translatedEnd (D : AnnularAttachment) : D.Overlap → (residueData D.r₁ D.r₂).OpenCenter :=
  fun q => residueEnd D.r₁ D.r₂ (D.shift 1 q.1)
theorem translatedEnd_point (D : AnnularAttachment) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar)
    (hr : D.lo < (r:ℝ) ∧ (r:ℝ) < D.hi) :
  D.translatedEnd ⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s,r),hr⟩=
    residueEnd D.r₁ D.r₂
      (nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ (x+D.lift (s,r))) s,r) := by
  simp only [translatedEnd]
  rw [D.shift_point 1 x s r ⟨D.a_lo.trans hr.1, hr.2.trans D.hi_b⟩, Int.cast_one, one_smul]
theorem translatedEnd_mem (D : AnnularAttachment) (q : D.Overlap) : D.translatedEnd q ∈ D.openSet := by
  rintro ⟨w, hw, hwq⟩
  have h := congrArg (fun w : ResidueBoundary D.r₁ D.r₂ × Collar => (w.2 : ℝ))
    ((residue_end_geometry D.r₁ D.r₂).1.injective hwq)
  simp only [shift_snd] at h
  have hw' : (w.2 : ℝ) ≤ D.lo := hw
  linarith [q.2.1]
private theorem norm_capHeight_residueCollar (D : AnnularAttachment)
    (w : ResidueBoundary D.r₁ D.r₂ × Collar) :
    ‖ToricCap.capHeight (residueCollar D.r₁ D.r₂ w)‖ = (w.2 : ℝ) := by
  obtain ⟨z, r⟩ := w
  obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) z
  change ‖ToricCap.capHeight (residueCollar D.r₁ D.r₂
    (nativeData.point _ (integerLattice.mkQ x) s, r))‖ = r
  rw [residueCollar_point, residue_collar_height, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
    Complex.re_ofNat, Complex.im_ofNat, sub_self]
  rw [Real.exp_log r.2.1]
theorem collar_mem (D : AnnularAttachment) (q : D.Overlap) : residueCollar D.r₁ D.r₂ q.1 ∈ D.capSet := by
  change ‖ToricCap.capHeight (residueCollar D.r₁ D.r₂ q.1)‖ < D.hi
  rw [D.norm_capHeight_residueCollar]
  exact q.2.2
/-- The open-piece attachment map. -/
def left (D : AnnularAttachment) (q : D.Overlap) : D.openPart := ⟨D.translatedEnd q,D.translatedEnd_mem q⟩
/-- The cap-piece attachment map. -/
def right (D : AnnularAttachment) (q : D.Overlap) : D.capPart := ⟨residueCollar D.r₁ D.r₂ q.1,D.collar_mem q⟩

private theorem continuous_shift (D : AnnularAttachment) (ε : ℤ) :
    Continuous fun q : D.Overlap => D.shift ε q.1 :=
  continuous_iff_continuousAt.mpr fun q =>
    ((D.contMDiffAt_shift ε q.1 (D.mem_Ioo_of_overlap q)).continuousAt).comp
      continuous_subtype_val.continuousAt

/-- The shift is a homeomorphism of the gluing annulus. -/
private def overlapHomeo (D : AnnularAttachment) : D.Overlap ≃ₜ D.Overlap where
  toFun q := ⟨D.shift 1 q.1, by rw [shift_snd]; exact q.2⟩
  invFun q := ⟨D.shift (-1) q.1, by rw [shift_snd]; exact q.2⟩
  left_inv q := Subtype.ext (D.shift_neg_shift 1 q.1)
  right_inv q := Subtype.ext (by simpa using D.shift_neg_shift (-1) q.1)
  continuous_toFun := (D.continuous_shift 1).subtype_mk _
  continuous_invFun := (D.continuous_shift (-1)).subtype_mk _

theorem left_openEmbedding (D : AnnularAttachment) : IsOpenEmbedding D.left :=
  isOpenEmbedding_codRestrict _ ((residue_end_geometry D.r₁ D.r₂).1.comp
    ((D.isOpen_overlap.isOpenEmbedding_subtypeVal).comp D.overlapHomeo.isOpenEmbedding))
theorem right_openEmbedding (D : AnnularAttachment) : IsOpenEmbedding D.right :=
  isOpenEmbedding_codRestrict _ ((residue_collar_geometry D.r₁ D.r₂).1.comp
    D.isOpen_overlap.isOpenEmbedding_subtypeVal)

/-- The truncated assembly: the open piece and the cap piece glued along the annulus. -/
abbrev Space (D : AnnularAttachment) := _root_.Glue D.left D.right
/-- The charts of the truncated assembly. -/
def charts (D : AnnularAttachment) : ChartedSpace ModelSpace D.Space :=
  _root_.Glue.gluingCharts D.left D.right D.left_openEmbedding D.right_openEmbedding
attribute [instance] charts

private theorem overlap_nonempty (D : AnnularAttachment) : Nonempty D.Overlap :=
  ⟨⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) 0 0,
    ⟨(D.lo + D.hi) / 2, by linarith [D.a_pos, D.a_lo, D.lo_hi],
      by linarith [D.lo_hi, D.hi_b, D.b_one]⟩),
    ⟨by change D.lo < (D.lo + D.hi) / 2; linarith [D.lo_hi],
      by change (D.lo + D.hi) / 2 < D.hi; linarith [D.lo_hi]⟩⟩⟩

/-- The open-to-cap transition is smooth. -/
private theorem contMDiffOn_transitionLR (D : AnnularAttachment) [Nonempty D.Overlap] :
    ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionLR D.left_openEmbedding D.right) (Set.range D.left) := by
  have : Nonempty D.openPart := ⟨D.left (Classical.arbitrary D.Overlap)⟩
  have : Nonempty D.capPart := ⟨D.right (Classical.arbitrary D.Overlap)⟩
  rintro _ ⟨q₀, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hres := residue_end_geometry D.r₁ D.r₂
  set w₀ := D.shift 1 q₀.1
  have hw₀ : D.lo < (w₀.2 : ℝ) ∧ (w₀.2 : ℝ) < D.hi := by rw [shift_snd]; exact q₀.2
  have hloc := hres.2.1 w₀
  set L := hloc.localInverse
  have hLw : L (residueEnd D.r₁ D.r₂ w₀) = w₀ :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hval : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun y : D.openPart => (y : (residueData D.r₁ D.r₂).OpenCenter)) (D.left q₀) :=
    contMDiff_subtype_val.contMDiffAt
  have hL : ContMDiffAt (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
      (fun y : D.openPart => L y.1) (D.left q₀) :=
    hloc.localInverse_contMDiffAt.comp (D.left q₀) hval
  have hsh : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ (D.shift (-1)) (L (D.left q₀).1) := by
    change ContMDiffAt _ _ ∞ (D.shift (-1)) (L (residueEnd D.r₁ D.r₂ w₀))
    rw [hLw]
    exact D.contMDiffAt_shift (-1) w₀ ⟨D.a_lo.trans hw₀.1, hw₀.2.trans D.hi_b⟩
  have hG : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun y : D.openPart => residueCollar D.r₁ D.r₂ (D.shift (-1) (L y.1))) (D.left q₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
        (fun y : D.openPart => D.shift (-1) (L y.1)) (D.left q₀) := hsh.comp (D.left q₀) hL
    exact (contMDiff_residueCollar D.r₁ D.r₂).contMDiffAt.comp (D.left q₀) h1
  refine (ContMDiffAt.subtypeVal_comp_iff D.capPart _ _).mp (hG.congr_of_eventuallyEq ?_)
  have hsrc : ∀ᶠ y : D.openPart in 𝓝 (D.left q₀), y.1 ∈ L.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (L.open_source.mem_nhds hloc.localInverse_mem_source)
  have hW : ∀ᶠ y : D.openPart in 𝓝 (D.left q₀), L y.1 ∈
      {q : ResidueBoundary D.r₁ D.r₂ × Collar | D.lo < (q.2:ℝ) ∧ (q.2:ℝ) < D.hi} := by
    refine hL.continuousAt.preimage_mem_nhds (D.isOpen_overlap.mem_nhds ?_)
    change L (residueEnd D.r₁ D.r₂ w₀) ∈ _
    rw [hLw]; exact hw₀
  filter_upwards [hsrc, hW] with y hy hyW
  have hq : D.lo < ((D.shift (-1) (L y.1)).2 : ℝ) ∧ ((D.shift (-1) (L y.1)).2 : ℝ) < D.hi := by
    rw [shift_snd]; exact hyW
  have hleft : D.left ⟨D.shift (-1) (L y.1), hq⟩ = y := by
    apply Subtype.ext
    change residueEnd D.r₁ D.r₂ (D.shift 1 (D.shift (-1) (L y.1))) = y.1
    have := D.shift_neg_shift (-1) (L y.1)
    rw [neg_neg] at this
    rw [this]
    exact hloc.localInverse_right_inv hy
  have e := Glue.transitionLR_apply (he := D.left_openEmbedding) (f := D.right)
    (⟨D.shift (-1) (L y.1), hq⟩ : D.Overlap)
  rw [hleft] at e
  simp only [Function.comp_apply]
  rw [e]
  rfl

/-- The cap-to-open transition is smooth. -/
private theorem contMDiffOn_transitionRL (D : AnnularAttachment) [Nonempty D.Overlap] :
    ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionRL D.right_openEmbedding D.left) (Set.range D.right) := by
  have : Nonempty D.openPart := ⟨D.left (Classical.arbitrary D.Overlap)⟩
  have : Nonempty D.capPart := ⟨D.right (Classical.arbitrary D.Overlap)⟩
  rintro _ ⟨q₀, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hcol := residue_collar_geometry D.r₁ D.r₂
  have hloc := hcol.2.2 q₀.1
  set L := hloc.localInverse
  have hLw : L (residueCollar D.r₁ D.r₂ q₀.1) = q₀.1 :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hval : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun y : D.capPart => (y : ToricCap.Cap)) (D.right q₀) :=
    contMDiff_subtype_val.contMDiffAt
  have hL : ContMDiffAt (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
      (fun y : D.capPart => L y.1) (D.right q₀) :=
    hloc.localInverse_contMDiffAt.comp (D.right q₀) hval
  have hsh : ContMDiffAt ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ (D.shift 1) (L (D.right q₀).1) := by
    change ContMDiffAt _ _ ∞ (D.shift 1) (L (residueCollar D.r₁ D.r₂ q₀.1))
    rw [hLw]
    exact D.contMDiffAt_shift 1 q₀.1 (D.mem_Ioo_of_overlap q₀)
  have hG : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun y : D.capPart => residueEnd D.r₁ D.r₂ (D.shift 1 (L y.1))) (D.right q₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
        (fun y : D.capPart => D.shift 1 (L y.1)) (D.right q₀) := hsh.comp (D.right q₀) hL
    exact (residue_end_geometry D.r₁ D.r₂).2.1.contMDiff.contMDiffAt.comp (D.right q₀) h1
  refine (ContMDiffAt.subtypeVal_comp_iff D.openPart _ _).mp (hG.congr_of_eventuallyEq ?_)
  have hsrc : ∀ᶠ y : D.capPart in 𝓝 (D.right q₀), y.1 ∈ L.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (L.open_source.mem_nhds hloc.localInverse_mem_source)
  have hW : ∀ᶠ y : D.capPart in 𝓝 (D.right q₀), L y.1 ∈
      {q : ResidueBoundary D.r₁ D.r₂ × Collar | D.lo < (q.2:ℝ) ∧ (q.2:ℝ) < D.hi} := by
    refine hL.continuousAt.preimage_mem_nhds (D.isOpen_overlap.mem_nhds ?_)
    change L (residueCollar D.r₁ D.r₂ q₀.1) ∈ _
    rw [hLw]; exact q₀.2
  filter_upwards [hsrc, hW] with y hy hyW
  have hright : D.right ⟨L y.1, hyW⟩ = y :=
    Subtype.ext (hloc.localInverse_right_inv hy)
  have e := Glue.transitionRL_apply (hf := D.right_openEmbedding) (e := D.left)
    (⟨L y.1, hyW⟩ : D.Overlap)
  rw [hright] at e
  simp only [Function.comp_apply]
  rw [e]
  rfl

theorem manifold (D : AnnularAttachment) :
  T2Space D.Space ∧ SecondCountableTopology D.Space ∧ IsManifold (𝓘(ℝ,ModelSpace)) ∞ D.Space ∧
  IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (_root_.Glue.inl D.left D.right) ∧
  IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (_root_.Glue.inr D.left D.right) := by
  have hne := D.overlap_nonempty
  have : Nonempty D.openPart := ⟨D.left (Classical.arbitrary D.Overlap)⟩
  have : Nonempty D.capPart := ⟨D.right (Classical.arbitrary D.Overlap)⟩
  obtain ⟨hman, hT2O, hSCO, -⟩ := residue_manifold D.r₁ D.r₂
  have hl := D.left_openEmbedding
  have hr := D.right_openEmbedding
  have hLR := D.contMDiffOn_transitionLR
  have hRL := D.contMDiffOn_transitionRL
  -- separation
  have hsep : Glue.Separated D.left D.right := by
    intro x hx y hy
    set m := (D.lo + D.hi) / 2 with hm
    have hm0 : 0 < m := by linarith [D.a_pos, D.a_lo, D.lo_hi]
    have hm1 : m < 1 := by linarith [D.lo_hi, D.hi_b, D.b_one]
    have hcl := (residue_end_geometry D.r₁ D.r₂).2.2.2 m hm0 hm1
    refine ⟨{x : D.openPart | x.1 ∉ residueEnd D.r₁ D.r₂ '' {q | (q.2:ℝ) ≤ m}},
      hcl.isOpen_compl.preimage continuous_subtype_val, ?_,
      {y : D.capPart | ‖ToricCap.capHeight y.1‖ < m},
      isOpen_lt (ToricCap.continuous_capHeight.norm.comp continuous_subtype_val) continuous_const,
      ?_, ?_⟩
    · rintro ⟨w, hw, hwx⟩
      have hlo : D.lo < (w.2 : ℝ) := by
        by_contra hle
        exact x.2 ⟨w, not_lt.mp hle, hwx⟩
      have hw' : (w.2 : ℝ) ≤ m := hw
      apply hx
      refine ⟨⟨D.shift (-1) w, by rw [shift_snd]; exact ⟨hlo, by linarith [D.lo_hi]⟩⟩,
        Subtype.ext ?_⟩
      change residueEnd D.r₁ D.r₂ (D.shift 1 (D.shift (-1) w)) = x.1
      have := D.shift_neg_shift (-1) w
      rw [neg_neg] at this
      rw [this, hwx]
    · by_contra hge
      have hge' : m ≤ ‖ToricCap.capHeight y.1‖ := not_lt.mp hge
      have hne0 : ToricCap.capHeight y.1 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hge'; linarith
      obtain ⟨w, hw⟩ : y.1 ∈ Set.range (residueCollar D.r₁ D.r₂) := by
        rw [(residue_collar_geometry D.r₁ D.r₂).2.1]; exact hne0
      have hnorm := D.norm_capHeight_residueCollar w
      rw [hw] at hnorm
      have hyhi : ‖ToricCap.capHeight y.1‖ < D.hi := y.2
      apply hy
      exact ⟨⟨w, ⟨by linarith [D.lo_hi], by linarith⟩⟩, Subtype.ext hw⟩
    · intro q hqU hqV
      apply hqU
      refine ⟨D.shift 1 q.1, ?_, rfl⟩
      change ((D.shift 1 q.1).2 : ℝ) ≤ m
      rw [shift_snd]
      have hqV' : ‖ToricCap.capHeight (residueCollar D.r₁ D.r₂ q.1)‖ < m := hqV
      rw [D.norm_capHeight_residueCollar] at hqV'
      exact hqV'.le
  -- the manifold structure
  have hcs : D.charts = Glue.chartedSpace (E := ModelSpace) hl hr := by
    unfold charts Glue.gluingCharts
    rw [dif_pos hne]
  have hM : IsManifold (𝓘(ℝ,ModelSpace)) ∞ D.Space := by
    have h := Glue.isManifold hl hr ∞ hLR hRL
    rwa [← hcs] at h
  -- pulled-back charts on the gluing annulus
  let R : TopologicalSpace.Opens D.openPart := ⟨Set.range D.left, hl.isOpen_range⟩
  have : Nonempty R := ⟨⟨D.left (Classical.arbitrary D.Overlap), Set.mem_range_self _⟩⟩
  let φ : D.Overlap ≃ₜ R := hl.isEmbedding.toHomeomorph
  let cB : ChartedSpace ModelSpace D.Overlap := φ.symm.chartedSpace
  obtain ⟨hφsymm, hφs⟩ := Glue.pushed_homeomorph_smooth (I := 𝓘(ℝ,ModelSpace)) φ.symm
  let Δ : R ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ D.Overlap :=
    { toEquiv := φ.symm.toEquiv
      contMDiff_toFun := hφsymm.contMDiff
      contMDiff_invFun := hφs }
  have hφ : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ φ :=
    Δ.symm.isLocalDiffeomorph
  have hRe : IsOpenEmbedding (Subtype.val : R → D.openPart) := R.isOpen.isOpenEmbedding_subtypeVal
  have hval : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Subtype.val : R → D.openPart) := by
    refine isLocalDiffeomorph_of_isOpenEmbedding hRe contMDiff_subtype_val ?_
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    apply (ContMDiffAt.subtypeVal_comp_iff R _ y).mp
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hRe.isOpen_range.mem_nhds hy] with z hz
    obtain ⟨z', rfl⟩ := hz
    simp [hRe.toOpenPartialHomeomorph_left_inv]
  have hleftLD : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ D.left :=
    fun q => IsLocalDiffeomorphAt.comp (hf := hφ q) (hg := hval (φ q))
  let T : PartialDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) D.openPart D.capPart ∞ :=
    { toFun := Glue.transitionLR hl D.right
      invFun := Glue.transitionRL hr D.left
      source := Set.range D.left
      target := Set.range D.right
      map_source' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨q, (Glue.transitionLR_apply (he := hl) q).symm⟩
      map_target' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨q, (Glue.transitionRL_apply (hf := hr) q).symm⟩
      left_inv' := by
        rintro _ ⟨q, rfl⟩
        rw [Glue.transitionLR_apply, Glue.transitionRL_apply]
      right_inv' := by
        rintro _ ⟨q, rfl⟩
        rw [Glue.transitionRL_apply, Glue.transitionLR_apply]
      open_source := hl.isOpen_range
      open_target := hr.isOpen_range
      contMDiffOn_toFun := hLR
      contMDiffOn_invFun := hRL }
  have hrightLD : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ D.right := by
    intro q
    have h := IsLocalDiffeomorphAt.comp (hf := hleftLD q)
      (hg := T.isLocalDiffeomorphAt _ _ _ (x := D.left q) ⟨q, rfl⟩)
    have e : (T : D.openPart → D.capPart) ∘ D.left = D.right :=
      funext fun q => Glue.transitionLR_apply (he := hl) (f := D.right) q
    rwa [e] at h
  let S := Glue.smoothCharts (𝓘(ℝ,ModelSpace)) D.left D.right hl hr hleftLD hrightLD
  exact ⟨Glue.t2Space hl hr hsep, Glue.secondCountableTopology hl hr, hM, S.left, S.right⟩

private theorem mtProj_boundaryHomeomorph (r₁ r₂ : ℤ) (y : nativeData.Fibre) (s : ℝ) :
    mtProj (boundaryHomeomorph r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂) y s)) =
      (s : Circle₁) := rfl

theorem projection_match (D : AnnularAttachment) (q : D.Overlap) :
  ((residueData D.r₁ D.r₂).baseProjection (D.left q).1 : CompactBase)=
    ToricCap.capProjection (1/2) (by norm_num) (D.right q).1 := by
  obtain ⟨⟨z, r⟩, hr⟩ := q
  obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) z
  change ((residueData D.r₁ D.r₂).baseProjection
      (D.translatedEnd ⟨(nativeData.point _ (integerLattice.mkQ x) s, r), hr⟩) : CompactBase) =
    ToricCap.capProjection (1/2) _ (ToricCap.collar (boundaryHomeomorph D.r₁ D.r₂
      (nativeData.point _ (integerLattice.mkQ x) s), r))
  rw [translatedEnd_point, residueEnd_point, LatticeData.baseProjection_mk,
    ToricCap.capProjection_collar, mtProj_boundaryHomeomorph]
  rfl
/-- The projection of the truncated assembly to the compactified base. -/
def projection (D : AnnularAttachment) : D.Space → CompactBase :=
  _root_.Glue.lift (e := D.left) (f := D.right)
    (fun x => ((residueData D.r₁ D.r₂).baseProjection x.1 : CompactBase))
    (fun x => ToricCap.capProjection (1/2) (by norm_num) x.1) D.projection_match
theorem continuous_projection (D : AnnularAttachment) : Continuous D.projection :=
  Glue.continuous_lift _ _ _
    ((OnePoint.continuous_coe.comp (residueData D.r₁ D.r₂).continuous_baseProjection).comp
      continuous_subtype_val)
    ((ToricCap.continuous_capProjection le_rfl).comp continuous_subtype_val)
/-- The attachment datum with a smaller gluing annulus `lo < r < hi`. -/
def restrict (D : AnnularAttachment) (lo hi : ℝ) (hl : D.lo < lo) (hm : lo < hi) (hh : hi < D.hi) :
    AnnularAttachment :=
  { D with lo := lo, hi := hi, a_lo := lt_trans D.a_lo hl, lo_hi := hm, hi_b := lt_trans hh D.hi_b }

/-- A local diffeomorphism after a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_of_comp {E H M E' H' N E'' H'' P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] [TopologicalSpace P] [ChartedSpace H'' P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    {f : M → N} {g : P → M} {x : P} (hg : IsLocalDiffeomorphAt K I ∞ g x)
    (hfg : IsLocalDiffeomorphAt K J ∞ (f ∘ g) x) : IsLocalDiffeomorphAt I J ∞ f (g x) := by
  obtain ⟨Φ, hx, heq⟩ := hfg
  refine ⟨hg.localInverse.trans Φ, ⟨hg.localInverse_mem_source, ?_⟩, ?_⟩
  · change hg.localInverse (g x) ∈ Φ.source
    rw [hg.localInverse_left_inv hg.localInverse_mem_target]
    exact hx
  · rintro y ⟨hyL, hyΦ⟩
    exact (congrArg f (hg.localInverse_right_inv hyL)).symm.trans (heq hyΦ)

/-- An inclusion of open subsets is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_inclusion {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {U V : TopologicalSpace.Opens M} [Nonempty U] (h : U ≤ V) :
    IsLocalDiffeomorph I I ∞ (TopologicalSpace.Opens.inclusion h) := by
  have hemb : IsOpenEmbedding (TopologicalSpace.Opens.inclusion h) :=
    isOpenEmbedding_codRestrict _ U.isOpen.isOpenEmbedding_subtypeVal
  refine isLocalDiffeomorph_of_isOpenEmbedding hemb (contMDiff_inclusion h) ?_
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  apply (ContMDiffAt.subtypeVal_comp_iff U _ y).mp
  refine ((contMDiff_subtype_val (U := V)).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hemb.isOpen_range.mem_nhds hy] with z hz
  obtain ⟨z', rfl⟩ := hz
  simp [hemb.toOpenPartialHomeomorph_left_inv]

private theorem restrict_openPart (D : AnnularAttachment) (lo hi : ℝ) (hl : D.lo < lo)
    (hm : lo < hi) (hh : hi < D.hi) : (D.restrict lo hi hl hm hh).openPart ≤ D.openPart := by
  intro x hx hxD
  apply hx
  obtain ⟨w, hw, hwx⟩ := hxD
  exact ⟨w, le_trans hw hl.le, hwx⟩

private theorem restrict_capPart (D : AnnularAttachment) (lo hi : ℝ) (hl : D.lo < lo)
    (hm : lo < hi) (hh : hi < D.hi) : (D.restrict lo hi hl hm hh).capPart ≤ D.capPart :=
  fun _ hx => lt_trans hx hh

/-- The map of the assembly with the smaller gluing annulus into the assembly. -/
private def restrictMap (D : AnnularAttachment) (lo hi : ℝ) (hl : D.lo < lo) (hm : lo < hi)
    (hh : hi < D.hi) : (D.restrict lo hi hl hm hh).Space → D.Space :=
  _root_.Glue.lift
    (fun x => _root_.Glue.inl D.left D.right
      (TopologicalSpace.Opens.inclusion (D.restrict_openPart lo hi hl hm hh) x))
    (fun y => _root_.Glue.inr D.left D.right
      (TopologicalSpace.Opens.inclusion (D.restrict_capPart lo hi hl hm hh) y))
    fun q => Glue.inl_eq_inr D.left D.right ⟨q.1, lt_trans hl q.2.1, lt_trans q.2.2 hh⟩

private theorem restrictMap_bijective (D : AnnularAttachment) (lo hi : ℝ) (hl : D.lo < lo)
    (hm : lo < hi) (hh : hi < D.hi) : Function.Bijective (D.restrictMap lo hi hl hm hh) := by
  set D' := D.restrict lo hi hl hm hh
  have hlD := D.left_openEmbedding
  have hrD := D.right_openEmbedding
  have hlD' := D'.left_openEmbedding
  have hrD' := D'.right_openEmbedding
  constructor
  · intro z₁ z₂ hz
    obtain ⟨a₁, rfl⟩ := Glue.mk_surjective D'.left D'.right z₁
    obtain ⟨a₂, rfl⟩ := Glue.mk_surjective D'.left D'.right z₂
    have key : ∀ (x : D'.openPart) (y : D'.capPart) (q : D.Overlap),
        TopologicalSpace.Opens.inclusion (D.restrict_openPart lo hi hl hm hh) x = D.left q →
        TopologicalSpace.Opens.inclusion (D.restrict_capPart lo hi hl hm hh) y = D.right q →
        Glue.mk D'.left D'.right (Sum.inl x) = Glue.mk D'.left D'.right (Sum.inr y) := by
      intro x y q hx hy
      have hq1 : lo < (q.1.2 : ℝ) := by
        by_contra hle
        apply x.2
        refine ⟨D.shift 1 q.1, ?_, ?_⟩
        · change ((D.shift 1 q.1).2 : ℝ) ≤ lo
          rw [shift_snd]; exact not_lt.mp hle
        · exact (congrArg Subtype.val hx).symm
      have hq2 : (q.1.2 : ℝ) < hi := by
        have h1 : ‖ToricCap.capHeight y.1‖ < hi := y.2
        have h2 := congrArg Subtype.val hy
        change y.1 = residueCollar D.r₁ D.r₂ q.1 at h2
        rw [h2, D.norm_capHeight_residueCollar] at h1
        exact h1
      have e := Glue.inl_eq_inr D'.left D'.right (⟨q.1, hq1, hq2⟩ : D'.Overlap)
      have hx' : D'.left ⟨q.1, hq1, hq2⟩ = x := Subtype.ext (congrArg Subtype.val hx).symm
      have hy' : D'.right ⟨q.1, hq1, hq2⟩ = y := Subtype.ext (congrArg Subtype.val hy).symm
      rw [hx', hy'] at e
      exact e
    rcases a₁ with x₁ | y₁ <;> rcases a₂ with x₂ | y₂
    · have hz' : Glue.mk D.left D.right (Sum.inl (TopologicalSpace.Opens.inclusion
          (D.restrict_openPart lo hi hl hm hh) x₁)) = Glue.mk D.left D.right (Sum.inl
          (TopologicalSpace.Opens.inclusion (D.restrict_openPart lo hi hl hm hh) x₂)) := hz
      rcases (Glue.mk_eq_mk_iff hlD.injective hrD.injective).mp hz' with h | ⟨q, h1, h2⟩ |
        ⟨q, h1, h2⟩
      · have h' := congrArg Subtype.val (Sum.inl_injective h)
        rw [show x₁ = x₂ from Subtype.ext h']
      · exact absurd h2 Sum.inl_ne_inr
      · exact absurd h2 Sum.inl_ne_inr
    · have hz' : Glue.mk D.left D.right (Sum.inl (TopologicalSpace.Opens.inclusion
          (D.restrict_openPart lo hi hl hm hh) x₁)) = Glue.mk D.left D.right (Sum.inr
          (TopologicalSpace.Opens.inclusion (D.restrict_capPart lo hi hl hm hh) y₂)) := hz
      rcases (Glue.mk_eq_mk_iff hlD.injective hrD.injective).mp hz' with h | ⟨q, h1, h2⟩ |
        ⟨q, h1, h2⟩
      · exact absurd h Sum.inl_ne_inr
      · exact key x₁ y₂ q (Sum.inl_injective h1) (Sum.inr_injective h2)
      · exact absurd h1 Sum.inr_ne_inl
    · have hz' : Glue.mk D.left D.right (Sum.inr (TopologicalSpace.Opens.inclusion
          (D.restrict_capPart lo hi hl hm hh) y₁)) = Glue.mk D.left D.right (Sum.inl
          (TopologicalSpace.Opens.inclusion (D.restrict_openPart lo hi hl hm hh) x₂)) := hz
      rcases (Glue.mk_eq_mk_iff hlD.injective hrD.injective).mp hz' with h | ⟨q, h1, h2⟩ |
        ⟨q, h1, h2⟩
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h1 Sum.inr_ne_inl
      · exact (key x₂ y₁ q (Sum.inl_injective h1) (Sum.inr_injective h2)).symm
    · have hz' : Glue.mk D.left D.right (Sum.inr (TopologicalSpace.Opens.inclusion
          (D.restrict_capPart lo hi hl hm hh) y₁)) = Glue.mk D.left D.right (Sum.inr
          (TopologicalSpace.Opens.inclusion (D.restrict_capPart lo hi hl hm hh) y₂)) := hz
      rcases (Glue.mk_eq_mk_iff hlD.injective hrD.injective).mp hz' with h | ⟨q, h1, h2⟩ |
        ⟨q, h1, h2⟩
      · have h' := congrArg Subtype.val (Sum.inr_injective h)
        rw [show y₁ = y₂ from Subtype.ext h']
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd h1 Sum.inr_ne_inl
  · intro z
    rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
    · by_cases hx : x.1 ∈ D'.openSet
      · exact ⟨Glue.inl D'.left D'.right ⟨x.1, hx⟩, rfl⟩
      · have hx' : x.1 ∈ residueEnd D.r₁ D.r₂ '' {q | (q.2:ℝ) ≤ lo} := by
          by_contra h; exact hx h
        obtain ⟨w, hw, hwx⟩ := hx'
        have hlo : D.lo < (w.2 : ℝ) := by
          by_contra hle
          exact x.2 ⟨w, not_lt.mp hle, hwx⟩
        have hw' : (w.2 : ℝ) ≤ lo := hw
        set q : D.Overlap := ⟨D.shift (-1) w, by
          rw [shift_snd]; exact ⟨hlo, by linarith⟩⟩
        have hq : D.left q = x := by
          apply Subtype.ext
          change residueEnd D.r₁ D.r₂ (D.shift 1 (D.shift (-1) w)) = x.1
          have := D.shift_neg_shift (-1) w
          rw [neg_neg] at this
          rw [this, hwx]
        have hcap : (D.right q).1 ∈ D'.capSet := by
          change ‖ToricCap.capHeight (residueCollar D.r₁ D.r₂ q.1)‖ < hi
          rw [D.norm_capHeight_residueCollar]
          change ((D.shift (-1) w).2 : ℝ) < hi
          rw [shift_snd]; linarith
        refine ⟨Glue.inr D'.left D'.right ⟨(D.right q).1, hcap⟩, ?_⟩
        change Glue.inr D.left D.right _ = Glue.inl D.left D.right x
        rw [← hq, Glue.inl_eq_inr]
        rfl
    · by_cases hy' : y.1 ∈ D'.capSet
      · exact ⟨Glue.inr D'.left D'.right ⟨y.1, hy'⟩, rfl⟩
      · exfalso
        have hge : hi ≤ ‖ToricCap.capHeight y.1‖ := not_lt.mp hy'
        have hne0 : ToricCap.capHeight y.1 ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hge; linarith [hl, D.a_lo, D.a_pos]
        obtain ⟨w, hw⟩ : y.1 ∈ Set.range (residueCollar D.r₁ D.r₂) := by
          rw [(residue_collar_geometry D.r₁ D.r₂).2.1]; exact hne0
        have hnorm := D.norm_capHeight_residueCollar w
        rw [hw] at hnorm
        have hyhi : ‖ToricCap.capHeight y.1‖ < D.hi := y.2
        exact hy ⟨⟨w, by linarith, by linarith⟩, Subtype.ext hw⟩

/-- The inclusion of the smaller open piece is a local diffeomorphism. -/
private theorem restrict_openInclusion (D : AnnularAttachment) (lo hi : ℝ) (hl : D.lo < lo)
    (hm : lo < hi) (hh : hi < D.hi) :
    IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun x : (D.restrict lo hi hl hm hh).openPart =>
        (⟨x.1, D.restrict_openPart lo hi hl hm hh x.2⟩ : D.openPart)) := by
  have := (D.restrict lo hi hl hm hh).overlap_nonempty
  have : Nonempty (D.restrict lo hi hl hm hh).openPart :=
    ⟨(D.restrict lo hi hl hm hh).left (Classical.arbitrary _)⟩
  have hU : IsOpenEmbedding (fun x : (D.restrict lo hi hl hm hh).openPart =>
      (x.1 : (residueData D.r₁ D.r₂).OpenCenter)) :=
    (D.restrict lo hi hl hm hh).openPart.isOpen.isOpenEmbedding_subtypeVal
  have hemb := isOpenEmbedding_codRestrict
    (fun x : (D.restrict lo hi hl hm hh).openPart =>
      (⟨x.1, D.restrict_openPart lo hi hl hm hh x.2⟩ : D.openPart)) hU
  have hval : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun x : (D.restrict lo hi hl hm hh).openPart => (x.1 : (residueData D.r₁ D.r₂).OpenCenter)) :=
    contMDiff_subtype_val
  refine isLocalDiffeomorph_of_isOpenEmbedding hemb
    ((ContMDiff.subtypeVal_comp_iff D.openPart _).mp hval) ?_
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  apply (ContMDiffAt.subtypeVal_comp_iff (D.restrict lo hi hl hm hh).openPart _ y).mp
  have hval' : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun z : D.openPart => (z.1 : (residueData D.r₁ D.r₂).OpenCenter)) y :=
    contMDiff_subtype_val.contMDiffAt
  refine hval'.congr_of_eventuallyEq ?_
  filter_upwards [hemb.isOpen_range.mem_nhds hy] with z hz
  obtain ⟨z', rfl⟩ := hz
  simp only [Function.comp_apply, hemb.toOpenPartialHomeomorph_left_inv]
  rfl

private theorem restrictMap_isLocalDiffeomorph (D : AnnularAttachment) (lo hi : ℝ)
    (hl : D.lo < lo) (hm : lo < hi) (hh : hi < D.hi) :
    IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (D.restrictMap lo hi hl hm hh) := by
  have hne := (D.restrict lo hi hl hm hh).overlap_nonempty
  have : Nonempty (D.restrict lo hi hl hm hh).openPart :=
    ⟨(D.restrict lo hi hl hm hh).left (Classical.arbitrary _)⟩
  have : Nonempty (D.restrict lo hi hl hm hh).capPart :=
    ⟨(D.restrict lo hi hl hm hh).right (Classical.arbitrary _)⟩
  obtain ⟨hman, -, -, -⟩ := residue_manifold D.r₁ D.r₂
  obtain ⟨-, -, -, hinl, hinr⟩ := D.manifold
  obtain ⟨-, -, -, hinl', hinr'⟩ := (D.restrict lo hi hl hm hh).manifold
  intro z
  rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
  · have h := IsLocalDiffeomorphAt.comp
      (hf := D.restrict_openInclusion lo hi hl hm hh x)
      (hg := hinl ⟨x.1, D.restrict_openPart lo hi hl hm hh x.2⟩)
    exact isLocalDiffeomorphAt_of_comp (hinl' x) h
  · have h := IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_inclusion (I := 𝓘(ℝ,ModelSpace))
        (D.restrict_capPart lo hi hl hm hh) y)
      (hg := hinr (TopologicalSpace.Opens.inclusion (D.restrict_capPart lo hi hl hm hh) y))
    exact isLocalDiffeomorphAt_of_comp (hinr' y) h

/-- The assembly with a smaller gluing annulus is diffeomorphic to the assembly. -/
def restrictionDiffeomorph (D : AnnularAttachment) (lo hi : ℝ)
    (hl : D.lo < lo) (hm : lo < hi) (hh : hi < D.hi) :
  (D.restrict lo hi hl hm hh).Space ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ D.Space :=
  (D.restrictMap_isLocalDiffeomorph lo hi hl hm hh).diffeomorphOfBijective
    (D.restrictMap_bijective lo hi hl hm hh)
theorem restriction_projection (D : AnnularAttachment) (lo hi : ℝ)
    (hl : D.lo < lo) (hm : lo < hi) (hh : hi < D.hi) (x : (D.restrict lo hi hl hm hh).Space) :
  D.projection (D.restrictionDiffeomorph lo hi hl hm hh x)=(D.restrict lo hi hl hm hh).projection x := by
  obtain ⟨a, rfl⟩ := Glue.mk_surjective _ _ x
  rcases a with x | y <;> rfl

end AnnularAttachment


/-! ### The relative native cap shear -/

section CapShear

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations
open _root_.ComplexGeometry _root_.ComplexGeometry.CuspFilling
open _root_.Center.Native.Complex _root_.Center.Native.Complex.CuspFilling

/-- The orientation of the native cap: the orientation of its natural complex atlas, with sign `+1`
in every chart. -/
def nativeCapOrientation : SmoothOrientation.Data ModelSpace ToricCap.Cap :=
  SmoothOrientation.complexOrientation naturalCapAtlas

theorem nativeCapOrientation_sign :
  ∀ e ∈ atlas ModelSpace ToricCap.Cap, ∀ x ∈ e.source, nativeCapOrientation.sign e x=1 :=
  fun _ _ _ _ => rfl

/-- The periodic fan of the native cap with block `-B₀`. -/
def nativePeriodicFan : PeriodicFan 2 NativeFanIndex :=
  Center.Native.Complex.FixedCarrier.signedNativePeriodicFan

theorem nativePeriodicFan_fan : nativePeriodicFan.fan = nativeSmoothFan := rfl

theorem nativePeriodicFan_block : nativePeriodicFan.block = -B₀ := rfl

/-- The integral block `L_z = [[0, 0], [-z, 0]]` of the shear `S_z`. -/
def nativeIntegralBlock (z : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;-z,0]

/-- With the blocks `(e_γ, e_u)`, `(e_w, e_δ)` the shear `S_z` is `(x, y) ↦ (x, y + L_z x)`. -/
theorem nativeIntegralBlock_shear (z : ℤ) (x : Fin 4 → ℝ) :
  (realMat (shearMatrix z)).mulVec x =
    ![x 0,x 1,(x 2 + (realMat (nativeIntegralBlock z)).mulVec ![x 0,x 1] 0),
      (x 3 + (realMat (nativeIntegralBlock z)).mulVec ![x 0,x 1] 1)] := by
  rw [realMat_shear_mulVec]
  funext i
  fin_cases i <;> simp [realMat, nativeIntegralBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem capNeighborhood_open (ρ : ℝ) : IsOpen {x : ToricCap.Cap | ‖ToricCap.capHeight x‖ < ρ} :=
  isOpen_lt ToricCap.continuous_capHeight.norm continuous_const

/-- The part `‖t‖ < ρ` of the cap. -/
def capNeighborhood (ρ : ℝ) : TopologicalSpace.Opens ToricCap.Cap :=
  ⟨{x | ‖ToricCap.capHeight x‖ < ρ},capNeighborhood_open ρ⟩

/-- A point of the height tube of radius `ρ < 1`, read in the native threefold. -/
def nativeUpstairs (ρ : ℝ) (hρ : ρ < 1)
    (x : ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne ρ) : ToricCap.Tube :=
  ⟨nativeFanHomeomorph (cast (congrArg ToricFanSpace nativePeriodicFan_fan) x.val), by
    change ‖ToricCap.height _‖ < 1
    rw [nativeFanHomeomorph_height]
    exact x.property.trans hρ⟩

theorem nativeUpstairs_value (ρ : ℝ) (hρ : ρ < 1)
    (x : ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne ρ) :
  (nativeUpstairs ρ hρ x).val = nativeFanHomeomorph
    (cast (congrArg ToricFanSpace nativePeriodicFan_fan) x.val) := rfl

/-- The fan with the negated block is the positive native periodic fan. -/
private theorem negBlock_nativePeriodicFan :
    BlockSignReindex.negBlock nativePeriodicFan = Center.Native.Complex.CuspFilling.nativePeriodicFan :=
  BlockSignReindex.fan_block_ext _ _ rfl (by
    change -(-B₀) = Center.Native.Complex.CuspFilling.nativePeriodicFan.block
    rw [neg_neg]
    rfl)

/-- Equal periodic fans have the same filled quotients. -/
private def filledCast {P Q : PeriodicFan 2 NativeFanIndex} (h : P = Q) (C : Correction 2) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) :
    Filled P (scaledCorrection C 0) ρ hρ ≃ₜ Filled Q (scaledCorrection C 0) ρ hρ := by
  subst h
  exact Homeomorph.refl _

private theorem filledCast_mk {P Q : PeriodicFan 2 NativeFanIndex} (h : P = Q) (C : Correction 2)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (x : ToricTube P.fan P.heightOne ρ) :
    filledCast h C ρ hρ (filledMk P (scaledCorrection C 0) ρ hρ x) =
      filledMk Q (scaledCorrection C 0) ρ hρ
        (cast (congrArg (fun R : PeriodicFan 2 NativeFanIndex => ToricTube R.fan R.heightOne ρ) h) x) := by
  subst h
  rfl

private theorem filledCast_height {P Q : PeriodicFan 2 NativeFanIndex} (h : P = Q) (C : Correction 2)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (x : Filled P (scaledCorrection C 0) ρ hρ) :
    filledHeight Q (scaledCorrection C 0) ρ hρ (filledCast h C ρ hρ x) =
      filledHeight P (scaledCorrection C 0) ρ hρ x := by
  subst h
  rfl

private theorem filledCast_bihol {P Q : PeriodicFan 2 NativeFanIndex} (h : P = Q) (C : Correction 2)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε)
    (ha : (0:ℝ) ∈ Set.Icc (-ε) (1+ε)) :
    Bihol (A.atlas 0 ha).charts ((h ▸ A : FillingData Q C ρ hρ ε).atlas 0 ha).charts
      (filledCast h C ρ hρ) := by
  subst h
  let _ := (A.atlas 0 ha).charts
  exact ⟨contMDiff_id, contMDiff_id⟩

/-- The comparison of the filled quotient for the correction `0` with the part `‖t‖ < ρ` of the
cap: re-indexing to the positive native fan, followed by the zero-correction comparison. -/
def nativeFilledComparison (z : ℤ) (ρ : ℝ) (hρ : ρ ≤ (ToricBlockShear.integralCorrection (nativeIntegralBlock z)).radius)
    (hsmall : ρ < 1) :
  ToricBlockShear.Fibre nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0 ≃ₜ capNeighborhood ρ :=
  ((BlockSignReindex.filledNegBlock nativePeriodicFan
      (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) ρ hρ 0).symm.trans
    (filledCast negBlock_nativePeriodicFan (BlockSignReindex.negCorrection
      (ToricBlockShear.integralCorrection (nativeIntegralBlock z))) ρ hρ)).trans
    (zeroHomeomorph (BlockSignReindex.negCorrection
      (ToricBlockShear.integralCorrection (nativeIntegralBlock z))) ρ hρ hsmall.le)

theorem nativeFilledComparison_mk (z : ℤ) (ρ : ℝ)
    (hρ : ρ ≤ (ToricBlockShear.integralCorrection (nativeIntegralBlock z)).radius) (hsmall : ρ < 1)
    (x : ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne ρ) :
  (nativeFilledComparison z ρ hρ hsmall
    (filledMk nativePeriodicFan (scaledCorrection (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) 0) ρ hρ x)).val =
      ToricCap.capMk (nativeUpstairs ρ hsmall x) := by
  set C := ToricBlockShear.integralCorrection (nativeIntegralBlock z)
  have h1 : (BlockSignReindex.filledNegBlock nativePeriodicFan C ρ hρ 0).symm
      (filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x) =
      filledMk (BlockSignReindex.negBlock nativePeriodicFan)
        (scaledCorrection (BlockSignReindex.negCorrection C) 0) ρ hρ x := rfl
  have h2 := filledCast_mk negBlock_nativePeriodicFan (BlockSignReindex.negCorrection C) ρ hρ x
  change (zeroHomeomorph (BlockSignReindex.negCorrection C) ρ hρ hsmall.le
    (filledCast negBlock_nativePeriodicFan (BlockSignReindex.negCorrection C) ρ hρ
      ((BlockSignReindex.filledNegBlock nativePeriodicFan C ρ hρ 0).symm
        (filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x)))).val = _
  rw [h1, h2]
  rfl


/-- The zero-correction comparison of a filling of the positive native fan is the one of
`nativeZeroFilled`. -/
private theorem zeroFilled_eq (C : Correction 2) (ρ : ℝ) (hρ : ρ ≤ C.radius) (hρ1 : ρ < 1) (ε : ℝ)
    (A : FillingData Center.Native.Complex.CuspFilling.nativePeriodicFan C ρ hρ ε)
    (ha : (0:ℝ) ∈ Set.Icc (-ε) (1+ε)) :
    (∀ x, ToricCap.capHeight (zeroHomeomorph C ρ hρ hρ1.le x).val =
      (filledHeight Center.Native.Complex.CuspFilling.nativePeriodicFan (scaledCorrection C 0) ρ hρ x).val) ∧
    Bihol (A.atlas 0 ha).charts (naturalFilledAtlas ρ).charts (zeroHomeomorph C ρ hρ hρ1.le) := by
  obtain ⟨Z, hZh, hZb, hZv⟩ := nativeZeroFilled C ρ hρ hρ1.le ε A ha
  have hZ : Z = zeroHomeomorph C ρ hρ hρ1.le := by
    ext p
    induction p using Quotient.inductionOn with
    | h x =>
      have hx : ‖ToricCap.height (nativeFanHomeomorph x.val)‖ < 1 :=
        (congrArg norm (nativeFanHomeomorph_height x.val)).trans_lt (x.property.trans hρ1)
      exact Subtype.ext ((hZv x hx).trans rfl)
  rw [← hZ]
  exact ⟨hZh, hZb⟩

theorem nativeFilledComparison_smooth (z : ℤ) (ρ : ℝ)
    (hρ : ρ ≤ (ToricBlockShear.integralCorrection (nativeIntegralBlock z)).radius) (hsmall : ρ < 1)
    (A : ToricBlockShear.Family nativePeriodicFan (nativeIntegralBlock z) ρ hρ) :
  Smooth (A.atlas 0 (by norm_num)).charts (inferInstance : ChartedSpace ModelSpace (capNeighborhood ρ))
    (nativeFilledComparison z ρ hρ hsmall) ∧
  Smooth (inferInstance : ChartedSpace ModelSpace (capNeighborhood ρ)) (A.atlas 0 (by norm_num)).charts
    (nativeFilledComparison z ρ hρ hsmall).symm ∧

  (∀ x, ToricCap.capHeight (nativeFilledComparison z ρ hρ hsmall x).val =
    (filledHeight nativePeriodicFan (scaledCorrection (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) 0) ρ hρ x).val) ∧
  (letI := (A.atlas 0 (by norm_num)).charts
   SmoothOrientation.Preserving (E := ModelSpace)
     (SmoothOrientation.complexOrientation (A.atlas 0 (by norm_num)))
     (SmoothOrientation.restrict nativeCapOrientation (capNeighborhood ρ))
     (nativeFilledComparison z ρ hρ hsmall)) ∧
  ∀ x k, CrossingAt (A.atlas 0 (by norm_num))
    (fun y => (filledHeight nativePeriodicFan (scaledCorrection (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) 0) ρ hρ y).val) x k ↔
      CrossingAt naturalCapAtlas ToricCap.capHeight (nativeFilledComparison z ρ hρ hsmall x).val k := by
  have ha : (0:ℝ) ∈ Set.Icc (-1) (1+1) := by norm_num
  let A' := BlockSignReindex.fillingData_neg nativePeriodicFan
    (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) ρ hρ 1 A
  let A'' : FillingData Center.Native.Complex.CuspFilling.nativePeriodicFan
      (BlockSignReindex.negCorrection (ToricBlockShear.integralCorrection (nativeIntegralBlock z)))
      ρ hρ 1 := negBlock_nativePeriodicFan ▸ A'
  obtain ⟨hZh, hZb⟩ := zeroFilled_eq (BlockSignReindex.negCorrection
    (ToricBlockShear.integralCorrection (nativeIntegralBlock z))) ρ hρ hsmall 1 A'' ha
  have hR := BlockSignReindex.filledNegBlock_bihol nativePeriodicFan
    (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) ρ hρ 1 A A' 0 ha
  have hc := filledCast_bihol negBlock_nativePeriodicFan (BlockSignReindex.negCorrection
    (ToricBlockShear.integralCorrection (nativeIntegralBlock z))) ρ hρ 1 A' ha
  have hΦ : Bihol (A.atlas 0 ha).charts (naturalFilledAtlas ρ).charts
      (nativeFilledComparison z ρ hρ hsmall) :=
    Bihol.trans _ _ _ (Bihol.trans _ _ _ (Bihol.symm _ _ hR) hc) hZb
  have hΦ' : Bihol (A.atlas 0 ha).charts (inferInstance : ChartedSpace ModelSpace (capNeighborhood ρ))
      (nativeFilledComparison z ρ hρ hsmall) := hΦ
  have hheight : ∀ x, ToricCap.capHeight (nativeFilledComparison z ρ hρ hsmall x).val =
      (filledHeight nativePeriodicFan (scaledCorrection
        (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) 0) ρ hρ x).val := by
    intro x
    change ToricCap.capHeight (zeroHomeomorph (BlockSignReindex.negCorrection
        (ToricBlockShear.integralCorrection (nativeIntegralBlock z))) ρ hρ hsmall.le
      (filledCast negBlock_nativePeriodicFan (BlockSignReindex.negCorrection
          (ToricBlockShear.integralCorrection (nativeIntegralBlock z))) ρ hρ
        ((BlockSignReindex.filledNegBlock nativePeriodicFan
          (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) ρ hρ 0).symm x))).val = _
    rw [hZh, filledCast_height, ← BlockSignReindex.filledNegBlock_height nativePeriodicFan
      (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) ρ hρ 0,
      Homeomorph.apply_symm_apply]
  let _ := (A.atlas 0 ha).charts
  have := (A.atlas 0 ha).manifold
  refine ⟨fun x => ComplexManifold.contMDiffAt_real_of_holomorphic (hΦ'.1 x),
    fun x => ComplexManifold.contMDiffAt_real_of_holomorphic (hΦ'.2 x), hheight, ?_, ?_⟩
  · intro x
    have h := SmoothOrientation.complexOrientation_preserving (A.atlas 0 ha) (naturalFilledAtlas ρ)
      (nativeFilledComparison z ρ hρ hsmall) hΦ x
    rw [SmoothOrientation.restrict_sign nativeCapOrientation (capNeighborhood ρ) 1
      nativeCapOrientation_sign _ (chart_mem_atlas _ _) _ (mem_chart_source _ _)]
    exact h
  · intro x k
    rw [BlockSignReindex.crossingAt_bihol_iff (A.atlas 0 ha) (naturalFilledAtlas ρ) _
      (fun y => ToricCap.capHeight y.val) (nativeFilledComparison z ρ hρ hsmall) hΦ
      (fun y => (hheight y)) x k]
    exact BlockSignReindex.crossingAt_restricted_iff naturalCapAtlas (capNeighborhood ρ)
      ToricCap.capHeight (nativeFilledComparison z ρ hρ hsmall x) k


/-- A crossing point is a zero of the function. -/
private theorem crossingAt_zero {d : ℕ} {X : Type*} [TopologicalSpace X] {A : Atlas (Fin d → ℂ) X}
    {h : X → ℂ} {x : X} {k : ℕ} (hx : CrossingAt A h x k) : h x = 0 := by
  obtain ⟨hk, hkd, φ, hxφ, -, -, hz, hp⟩ := hx
  rw [hp x hxφ]
  exact Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    (hz _ hk)

/-! #### The collar shear on the torus part of the cap -/

/-- `S_z` commutes with the square-zero polynomial of a cusp shift. -/
private theorem cuspPolynomial_shear (z : ℤ) (d : Fin 4 → ℝ) (s : ℝ) :
    (realMat (shearMatrix z)).mulVec (cuspPolynomial d s) =
      cuspPolynomial ((realMat (shearMatrix z)).mulVec d) s := by
  simp only [realMat_shear_mulVec, cuspPolynomial, ToricCap.nilpotent]
  funext i
  fin_cases i <;> (simp; try ring)

/-- The collar lift for two residue pairs differs by the difference of their cusp polynomials. -/
private theorem residueCollarLift_shift (r₁ r₂ r₁' r₂' : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    residueCollarLift r₁ r₂ x s r = residueCollarLift r₁' r₂'
      (x + cuspPolynomial (residueCuspShift r₁' r₂') s - cuspPolynomial (residueCuspShift r₁ r₂) s)
        s r := by
  unfold residueCollarLift
  congr 1
  abel

private theorem shearBoundary_mem (z : ℤ) :
    (shearIntertwiner z).realMap (residueCuspShift 0 0) + 0 - nativeData.monodromy 0 -
      residueCuspShift (0-z) (0+z) ∈ nativeData.lattice := by
  convert zero_mem nativeData.lattice using 1
  rw [map_zero, add_zero, sub_zero, residue_cusp_shift_shear]
  exact sub_self _

/-- The shear `[x, s] ↦ [S_z x, s]` of residue boundaries. -/
private def shearBoundary (z : ℤ) : ResidueBoundary 0 0 ≃ₜ ResidueBoundary (0-z) (0+z) :=
  (shearIntertwiner z).affineConjugacy (residueCuspShift 0 0) (residueCuspShift (0-z) (0+z)) 0
    (shearBoundary_mem z)

private theorem shearBoundary_point (z : ℤ) (x : Fin 4 → ℝ) (s : ℝ) :
    shearBoundary z (nativeData.point (residueCuspShift 0 0) (integerLattice.mkQ x) s) =
      nativeData.point (residueCuspShift (0-z) (0+z))
        (integerLattice.mkQ ((realMat (shearMatrix z)).mulVec x)) s := by
  rw [shearBoundary, MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk,
    MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk, map_zero, add_zero]
  rfl

private theorem shearBoundary_symm_point (z : ℤ) (x : Fin 4 → ℝ) (s : ℝ) :
    (shearBoundary z).symm (nativeData.point (residueCuspShift (0-z) (0+z)) (integerLattice.mkQ x) s) =
      nativeData.point (residueCuspShift 0 0)
        (integerLattice.mkQ ((realMat (shearMatrix (-z))).mulVec x)) s := by
  rw [Homeomorph.symm_apply_eq, shearBoundary_point,
    realMat_mulVec_cancel _ _ (shearMatrix_mul_neg z)]

private theorem contMDiff_shearBoundary (z : ℤ) :
    ContMDiff (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞ (shearBoundary z) := by
  apply MappingTorus.LatticeModel.Data.contMDiff_total_of_comp
  have hlin : ContMDiff (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞
      (fun p : (Fin 4 → ℝ) × ℝ => ((realMat (shearMatrix z)).mulVec p.1, p.2)) := by
    apply ContDiff.contMDiff
    exact ((Matrix.mulVecLin (realMat (shearMatrix z))).toContinuousLinearMap.contDiff.comp
      contDiff_fst).prodMk contDiff_snd
  refine ((nativeData.total_smooth (residueCuspShift (0-z) (0+z))).2.contMDiff.comp hlin).congr ?_
  intro p
  exact shearBoundary_point z p.1 p.2

private theorem contMDiff_shearBoundary_symm (z : ℤ) :
    ContMDiff (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞ (shearBoundary z).symm := by
  apply MappingTorus.LatticeModel.Data.contMDiff_total_of_comp
  have hlin : ContMDiff (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) (𝓘(ℝ,(Fin 4 → ℝ) × ℝ)) ∞
      (fun p : (Fin 4 → ℝ) × ℝ => ((realMat (shearMatrix (-z))).mulVec p.1, p.2)) := by
    apply ContDiff.contMDiff
    exact ((Matrix.mulVecLin (realMat (shearMatrix (-z)))).toContinuousLinearMap.contDiff.comp
      contDiff_fst).prodMk contDiff_snd
  refine ((nativeData.total_smooth (residueCuspShift 0 0)).2.contMDiff.comp hlin).congr ?_
  intro p
  exact shearBoundary_symm_point z p.1 p.2

/-- The inverse of the residue collar on the torus part of the cap. -/
private def collarChart (r₁ r₂ : ℤ) :
    OpenPartialHomeomorph (ResidueBoundary r₁ r₂ × Collar) ToricCap.Cap :=
  (residue_collar_geometry r₁ r₂).1.toOpenPartialHomeomorph (residueCollar r₁ r₂)

private theorem collarChart_left (r₁ r₂ : ℤ) (q : ResidueBoundary r₁ r₂ × Collar) :
    (collarChart r₁ r₂).symm (residueCollar r₁ r₂ q) = q :=
  (residue_collar_geometry r₁ r₂).1.toOpenPartialHomeomorph_left_inv _

private theorem collarChart_right (r₁ r₂ : ℤ) {p : ToricCap.Cap} (hp : p ∈ ToricCap.torusPart) :
    residueCollar r₁ r₂ ((collarChart r₁ r₂).symm p) = p :=
  (residue_collar_geometry r₁ r₂).1.toOpenPartialHomeomorph_right_inv _
    (by rw [(residue_collar_geometry r₁ r₂).2.1]; exact hp)

private theorem contMDiffOn_collarChart_symm (r₁ r₂ : ℤ) :
    ContMDiffOn (𝓘(ℝ,ModelSpace)) ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
      (collarChart r₁ r₂).symm ToricCap.torusPart := by
  intro p hp
  set a := (collarChart r₁ r₂).symm p
  obtain ⟨Φ, ha, heq⟩ := (residue_collar_geometry r₁ r₂).2.2 a
  have hpa : residueCollar r₁ r₂ a = p := collarChart_right r₁ r₂ hp
  have hpt : p ∈ Φ.target := by
    rw [← hpa, heq ha]
    exact Φ.map_source ha
  refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hpt)).congr_of_eventuallyEq ?_
    |>.contMDiffWithinAt
  filter_upwards [Φ.open_target.mem_nhds hpt] with q hq
  have hs : Φ.invFun q ∈ Φ.source := Φ.toPartialEquiv.map_target hq
  have h1 : residueCollar r₁ r₂ (Φ.invFun q) = q := (heq hs).trans (Φ.toPartialEquiv.right_inv hq)
  rw [← h1, collarChart_left, h1]

/-- Every point of the torus part of the cap is a collar lift with radius its height. -/
private theorem exists_residueCollarLift {p : ToricCap.Cap} (hp : p ∈ ToricCap.torusPart) :
    ∃ x s r, residueCollarLift 0 0 x s r = p := by
  have hr : p ∈ Set.range (residueCollar 0 0) := by
    rw [(residue_collar_geometry 0 0).2.1]; exact hp
  obtain ⟨⟨b, r⟩, rfl⟩ := hr
  obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift 0 0) b
  exact ⟨x, s, r, (residueCollar_point 0 0 x s r).symm⟩

/-- The norm of the height of a collar lift is its radius. -/
private theorem norm_capHeight_residueCollarLift (r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    ‖ToricCap.capHeight (residueCollarLift r₁ r₂ x s r)‖ = r := by
  rw [residue_collar_height, Complex.norm_exp]
  simp [Real.exp_log r.2.1]

/-- The collar shear `[x, s, r] ↦ [S_z x, s, r]` on the torus part of the cap. -/
private def collarShear (z : ℤ) (p : ToricCap.Cap) : ToricCap.Cap :=
  residueCollar (0-z) (0+z) (Prod.map (shearBoundary z) id ((collarChart 0 0).symm p))

/-- The inverse collar shear. -/
private def collarShearInv (z : ℤ) (p : ToricCap.Cap) : ToricCap.Cap :=
  residueCollar 0 0 (Prod.map (shearBoundary z).symm id ((collarChart (0-z) (0+z)).symm p))

private theorem collarShear_lift (z r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    collarShear z (residueCollarLift r₁ r₂ x s r) =
      residueCollarLift (r₁-z) (r₂+z) ((realMat (shearMatrix z)).mulVec x) s r := by
  rw [residueCollarLift_shift r₁ r₂ 0 0, ← residueCollar_point, collarShear, collarChart_left]
  simp only [Prod.map, id]
  rw [shearBoundary_point, residueCollar_point, residueCollarLift_shift (0-z) (0+z) (r₁-z) (r₂+z)]
  congr 1
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, cuspPolynomial_shear, cuspPolynomial_shear,
    ← residue_cusp_shift_shear, ← residue_cusp_shift_shear]
  abel

private theorem capHeight_collarShear (z : ℤ) {p : ToricCap.Cap} (hp : p ∈ ToricCap.torusPart) :
    ToricCap.capHeight (collarShear z p) = ToricCap.capHeight p := by
  obtain ⟨x, s, r, rfl⟩ := exists_residueCollarLift hp
  rw [collarShear_lift, residue_collar_height, residue_collar_height]

private theorem collarShearInv_collarShear (z : ℤ) {p : ToricCap.Cap} (hp : p ∈ ToricCap.torusPart) :
    collarShearInv z (collarShear z p) = p := by
  rw [collarShear, collarShearInv, collarChart_left]
  simp only [Prod.map, id, Homeomorph.symm_apply_apply]
  exact collarChart_right 0 0 hp

private theorem collarShear_collarShearInv (z : ℤ) {p : ToricCap.Cap} (hp : p ∈ ToricCap.torusPart) :
    collarShear z (collarShearInv z p) = p := by
  rw [collarShear, collarShearInv, collarChart_left]
  simp only [Prod.map, id, Homeomorph.apply_symm_apply]
  exact collarChart_right _ _ hp

private theorem collarShearInv_mem (z : ℤ) (p : ToricCap.Cap) :
    collarShearInv z p ∈ ToricCap.torusPart := by
  have h : collarShearInv z p ∈ Set.range (residueCollar 0 0) := ⟨_, rfl⟩
  rwa [(residue_collar_geometry 0 0).2.1] at h

private theorem capHeight_collarShearInv (z : ℤ) {p : ToricCap.Cap} (hp : p ∈ ToricCap.torusPart) :
    ToricCap.capHeight (collarShearInv z p) = ToricCap.capHeight p := by
  conv_rhs => rw [← collarShear_collarShearInv z hp]
  rw [capHeight_collarShear z (collarShearInv_mem z p)]

private theorem contMDiffOn_collarShear (z : ℤ) :
    ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (collarShear z) ToricCap.torusPart := by
  have h1 := contMDiffOn_collarChart_symm 0 0
  have h2 : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞ (Prod.map (shearBoundary z) (id : Collar → Collar)) :=
    (contMDiff_shearBoundary z).prodMap contMDiff_id
  have h3 := (residue_collar_geometry (0-z) (0+z)).2.2.contMDiff
  exact h3.comp_contMDiffOn (h2.comp_contMDiffOn h1)

private theorem contMDiffOn_collarShearInv (z : ℤ) :
    ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (collarShearInv z) ToricCap.torusPart := by
  have h1 := contMDiffOn_collarChart_symm (0-z) (0+z)
  have h2 : ContMDiff ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ)))
      ((𝓘(ℝ,(Fin 4 → ℝ) × ℝ)).prod (𝓘(ℝ,ℝ))) ∞
        (Prod.map (shearBoundary z).symm (id : Collar → Collar)) :=
    (contMDiff_shearBoundary_symm z).prodMap contMDiff_id
  have h3 := (residue_collar_geometry 0 0).2.2.contMDiff
  exact h3.comp_contMDiffOn (h2.comp_contMDiffOn h1)


/-! #### Real period coordinates and collar coordinates -/

/-- In the native toric threefold the dense-torus point with coordinates `(u, q)` is the torus
point `(u₀, u₁, q)`. -/
private theorem nativeFanHomeomorph_dense (ρ : ℝ) (t : ToricOpen 2 ρ) :
    nativeFanHomeomorph (denseTorusPoint nativePeriodicFan ρ t).val =
      ToricCap.torusMk ![t.val.1 0, t.val.1 1, t.val.2] := by
  set u : Fin 3 → ℂ := ![t.val.1 0, t.val.1 1, t.val.2] with hu_def
  have hu : ∀ k, u k ≠ 0 := by
    intro k
    fin_cases k
    · exact t.property.1 0
    · exact t.property.1 1
    · exact norm_pos_iff.mp t.property.2.1
  set w : Fin 3 → ℂ := fun i => ToricCap.monomial u (ToricCap.dual ToricCap.baseCone i)
  have hd : toricChartMap nativeSmoothFan (nativeConeIndex ToricCap.baseCone)
      (nativeChartCharacter ToricCap.baseCone w) = (denseTorusPoint nativePeriodicFan ρ t).val := by
    refine denseTorusPoint_of_characters nativePeriodicFan ρ t (nativeConeIndex ToricCap.baseCone) _ ?_
    intro m
    change ToricCap.charValue (ToricCap.baseCone, w) m.val = _
    rw [ToricCap.charValue_eq_monomial ToricCap.baseCone hu]
    simp [ToricCap.monomial, Fin.prod_univ_three, Fin.prod_univ_two, u]
  rw [← hd, nativeFanHomeomorph_chart]
  rfl

/-- With `2πiζ = log r + 2πis`, the point of the filled quotient with real period coordinates
`((v₀, v₁), (v₂, v₃))` is the collar point of `v` at `(s, r)`. -/
private theorem nativeFilledComparison_collar (z : ℤ) (ρ : ℝ)
    (hρ : ρ ≤ (ToricBlockShear.integralCorrection (nativeIntegralBlock z)).radius) (hsmall : ρ < 1)
    (v : Fin 4 → ℝ) (s : ℝ) (r : Collar) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (hL : 2*Real.pi*Complex.I*ζ = ToricCap.logHeight s r) :
    (nativeFilledComparison z ρ hρ hsmall (ToricBlockShear.realPoint nativePeriodicFan
      (nativeIntegralBlock z) ρ hρ 0 ζ hζ ![v 0, v 1] ![v 2, v 3])).val =
      ToricCap.collarLift (v - ToricCap.isotopy s) s r := by
  unfold ToricBlockShear.realPoint realPeriodPoint
  rw [nativeFilledComparison_mk]
  unfold ToricCap.collarLift
  congr 1
  apply Subtype.ext
  rw [nativeUpstairs_value, ToricCap.collarTube_val]
  change nativeFanHomeomorph (denseTorusPoint nativePeriodicFan ρ _).val = _
  rw [nativeFanHomeomorph_dense]
  congr 1
  simp only [ToricCap.affineParam, sub_add_cancel]
  funext k
  fin_cases k <;>
    simp [ToricCap.param, ToricCap.logParam, ComplexGeometry.CuspFilling.periodMatrix,
      nativePeriodicFan_block, B₀,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hL] <;> ring_nf


/-- The sign condition of orientation preservation at a point depends only on the germ of the
map. -/
private theorem preservingAt_congr {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    [ChartedSpace E Y] (oX : SmoothOrientation.Data E X) (oY : SmoothOrientation.Data E Y)
    {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g)
    (hf : 0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) :
    0 < oY.sign (chartAt E (g x)) (g x) *
      LinearMap.det (fderiv ℝ ((chartAt E (g x)) ∘ g ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x := by
  have hx : f x = g x := h.eq_of_nhds
  have hcs : ContinuousAt (chartAt E x).symm (chartAt E x x) :=
    (chartAt E x).continuousAt_symm (mem_chart_target E x)
  have hc : ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)]
      ((chartAt E (f x)) ∘ g ∘ (chartAt E x).symm) := by
    have hpre : (chartAt E x).symm ⁻¹' {y | f y = g y} ∈ 𝓝 (chartAt E x x) :=
      hcs.preimage_mem_nhds (by rw [(chartAt E x).left_inv (mem_chart_source E x)]; exact h)
    filter_upwards [hpre] with w hw
    simp only [Function.comp_apply]
    rw [show f ((chartAt E x).symm w) = g ((chartAt E x).symm w) from hw]
  rw [← hx, ← hc.fderiv_eq]
  exact hf

/-- In real period coordinates the shear `S_z` is `(x, y) ↦ (x, y + L_z x)`. -/
private theorem shear_period_coords (z : ℤ) (v : Fin 4 → ℝ) :
    ![((realMat (shearMatrix z)).mulVec v) 0, ((realMat (shearMatrix z)).mulVec v) 1] = ![v 0, v 1] ∧
    ![((realMat (shearMatrix z)).mulVec v) 2, ((realMat (shearMatrix z)).mulVec v) 3] =
      ![v 2, v 3] + ((nativeIntegralBlock z).map (Int.cast : ℤ → ℝ)).mulVec ![v 0, v 1] := by
  rw [realMat_shear_mulVec]
  constructor <;> funext i <;> fin_cases i <;> (simp [nativeIntegralBlock]; try ring)

/-- The height parameter `ζ = s - i log r / 2π` of a collar point. -/
private theorem collar_logHeight (s : ℝ) (r : Collar) :
    2*Real.pi*Complex.I*((s:ℂ) + Complex.I * ((-Real.log r / (2*Real.pi) : ℝ) : ℂ)) =
      ToricCap.logHeight s r := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold ToricCap.logHeight
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem norm_collar_height (s : ℝ) (r : Collar) :
    ‖Complex.exp (2*Real.pi*Complex.I*((s:ℂ) + Complex.I * ((-Real.log r / (2*Real.pi) : ℝ) : ℂ)))‖ =
      r := by
  rw [collar_logHeight, ToricCap.logHeight, Complex.norm_exp]
  simp [Real.exp_log r.2.1]

/-- The part of the cap where the filled comparison and the collar shear are glued: on the annulus
`(2m/5, 4m/5)` the conjugated filled shear is the collar shear. -/
private theorem filled_shear_collar (z : ℤ) (ρ : ℝ)
    (hρ : ρ ≤ (ToricBlockShear.integralCorrection (nativeIntegralBlock z)).radius) (hsmall : ρ < 1)
    (F : ToricBlockShear.Fibre nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0 →
      ToricBlockShear.Fibre nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0)
    (U : Set ℝ) (hU : U ⊆ Set.Ioo 0 ρ)
    (hF : ∀ ζ hζ, ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈ U → ∀ x y,
        F (ToricBlockShear.realPoint nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0 ζ hζ x y) =
          ToricBlockShear.realPoint nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0 ζ hζ x
            (y+((nativeIntegralBlock z).map (Int.cast : ℤ → ℝ)).mulVec x))
    (p : capNeighborhood ρ) (hp : ‖ToricCap.capHeight p.val‖ ∈ U) :
    (nativeFilledComparison z ρ hρ hsmall (F ((nativeFilledComparison z ρ hρ hsmall).symm p))).val =
      collarShear z p.val := by
  have hpt : p.val ∈ ToricCap.torusPart := by
    change ToricCap.capHeight p.val ≠ 0
    intro h0
    have := (hU hp).1
    rw [h0, norm_zero] at this
    exact lt_irrefl _ this
  obtain ⟨x, s, r, hxsr⟩ := exists_residueCollarLift hpt
  set ζ : ℂ := (s:ℂ) + Complex.I * ((-Real.log r / (2*Real.pi) : ℝ) : ℂ)
  have hr : ‖ToricCap.capHeight p.val‖ = r := by
    rw [← hxsr, norm_capHeight_residueCollarLift]
  have hζU : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈ U := by
    rw [norm_collar_height, ← hr]; exact hp
  have hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ := (hU hζU).2
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℝ, v = x - cuspPolynomial (residueCuspShift 0 0) s := ⟨_, rfl⟩
  have hv' : (realMat (shearMatrix z)).mulVec v =
      (realMat (shearMatrix z)).mulVec x - cuspPolynomial (residueCuspShift (0-z) (0+z)) s := by
    rw [hv, Matrix.mulVec_sub, cuspPolynomial_shear, ← residue_cusp_shift_shear]
  have h1 : nativeFilledComparison z ρ hρ hsmall (ToricBlockShear.realPoint nativePeriodicFan
      (nativeIntegralBlock z) ρ hρ 0 ζ hζ ![v 0, v 1] ![v 2, v 3]) = p := by
    apply Subtype.ext
    rw [nativeFilledComparison_collar z ρ hρ hsmall v s r ζ hζ (collar_logHeight s r), ← hxsr, hv]
    rfl
  obtain ⟨hc1, hc2⟩ := shear_period_coords z v
  calc (nativeFilledComparison z ρ hρ hsmall (F ((nativeFilledComparison z ρ hρ hsmall).symm p))).val
      = (nativeFilledComparison z ρ hρ hsmall (F (ToricBlockShear.realPoint nativePeriodicFan
          (nativeIntegralBlock z) ρ hρ 0 ζ hζ ![v 0, v 1] ![v 2, v 3]))).val := by
        rw [← h1, Homeomorph.symm_apply_apply]
    _ = (nativeFilledComparison z ρ hρ hsmall (ToricBlockShear.realPoint nativePeriodicFan
          (nativeIntegralBlock z) ρ hρ 0 ζ hζ ![v 0, v 1]
          (![v 2, v 3] + ((nativeIntegralBlock z).map (Int.cast : ℤ → ℝ)).mulVec ![v 0, v 1]))).val := by
        rw [hF ζ hζ hζU]
    _ = (nativeFilledComparison z ρ hρ hsmall (ToricBlockShear.realPoint nativePeriodicFan
          (nativeIntegralBlock z) ρ hρ 0 ζ hζ
          ![((realMat (shearMatrix z)).mulVec v) 0, ((realMat (shearMatrix z)).mulVec v) 1]
          ![((realMat (shearMatrix z)).mulVec v) 2, ((realMat (shearMatrix z)).mulVec v) 3])).val := by
        rw [hc1, hc2]
    _ = ToricCap.collarLift ((realMat (shearMatrix z)).mulVec v - ToricCap.isotopy s) s r :=
        nativeFilledComparison_collar z ρ hρ hsmall _ s r ζ hζ (collar_logHeight s r)
    _ = collarShear z p.val := by
        rw [← hxsr, collarShear_lift, hv']
        rfl


/-- `x` is a point of the central divisor of the cap of crossing order `k`. -/
def CapStratum (x : ToricCap.Cap) (k : ℕ) : Prop := CrossingAt naturalCapAtlas ToricCap.capHeight x k

/-- `D` is an orientation-preserving diffeomorphism of the cap preserving the height and the
divisor strata which, for radii in an open set around `[a, b]`, is the collar shear
`(r₁, r₂, x) ↦ (r₁ - z, r₂ + z, S_z x)`. -/
def CapShear (z : ℤ) (a b : ℝ)
    (D : ToricCap.Cap ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ ToricCap.Cap) : Prop :=
  SmoothOrientation.Preserving nativeCapOrientation nativeCapOrientation D ∧
  (∀ x, ToricCap.capHeight (D x)=ToricCap.capHeight x) ∧
  (∀ x k, CapStratum (D x) k ↔ CapStratum x k) ∧
  ∃ J : Set ℝ, IsOpen J ∧ Set.Icc a b ⊆ J ∧ J ⊆ Set.Ioo 0 1 ∧
    ∀ r₁ r₂ (x : Fin 4 → ℝ) (s : ℝ) (r : Collar), (r:ℝ) ∈ J →
      D (residueCollarLift r₁ r₂ x s r)=
        residueCollarLift (r₁-z) (r₂+z) ((realMat (shearMatrix z)).mulVec x) s r

private theorem isOpen_torusPart : IsOpen ToricCap.torusPart :=
  isOpen_ne_fun ToricCap.continuous_capHeight continuous_const

/-- For every integer `z` and every compact radius interval `[a, b] ⊂ (0, 1)` the cap carries an
orientation-preserving diffeomorphism which preserves the height and the divisor strata and is the
collar shear `[x, s, r] ↦ [S_z x, s, r]` near `[a, b]`, i.e. on the collar lifts it is
`(r₁, r₂, x, s, r) ↦ (r₁ - z, r₂ + z, S_z x, s, r)`: the filled integral block shear of `L_z`,
transported by the zero-correction comparison, near the divisor, and the collar shear outside. -/
theorem native_relative_cap_shear (z : ℤ) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
  ∃ D : ToricCap.Cap ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ ToricCap.Cap, CapShear z a b D := by
  obtain ⟨ρ, hρ, hρ0, -, ⟨A₀⟩⟩ := filling_exists nativePeriodicFan
    (ToricBlockShear.integralCorrection (nativeIntegralBlock z)) 1 one_pos
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ (by norm_num [ToricBlockShear.integralCorrection])
  obtain ⟨m, hm0, hma, hmρ⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ a ∧ m ≤ ρ :=
    ⟨min a ρ, lt_min ha hρ0, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Df, hDfo, hDfh, hDfc, U, -, hUrs, hUsub, hUf⟩ := ToricBlockShear.filled_integral_shear
    nativePeriodicFan (nativeIntegralBlock z) ρ hρ A₀ (m/5) (4*m/5) (by positivity) (by linarith)
    (by linarith)
  let A := ToricBlockShear.coherentFamily nativePeriodicFan (nativeIntegralBlock z) ρ hρ A₀
  have ha0 : (0:ℝ) ∈ Set.Icc (-1) (1+1) := by norm_num
  let _ := (A.atlas 0 ha0).charts
  have := (A.atlas 0 ha0).manifold
  have hA := nativeFilledComparison_smooth z ρ hρ hρ1 A
  obtain ⟨hΦs, hΦis, hΦh, hΦo, hΦc⟩ := hA
  set Φ := nativeFilledComparison z ρ hρ hρ1 with hΦdef
  have htρ : 3*m/5 < ρ := by linarith
  have hann : ∀ p : capNeighborhood ρ, 2*m/5 < ‖ToricCap.capHeight p.val‖ →
      ‖ToricCap.capHeight p.val‖ < 4*m/5 → (Φ (Df (Φ.symm p))).val = collarShear z p.val :=
    fun p h1 h2 => filled_shear_collar z ρ hρ hρ1 Df U hUsub hUf p
      (hUrs ⟨by linarith, h2.le⟩)
  -- the two pieces and their inverses
  let G : capNeighborhood ρ → capNeighborhood ρ := fun p => Φ (Df (Φ.symm p))
  let Gi : capNeighborhood ρ → capNeighborhood ρ := fun p => Φ (Df.symm (Φ.symm p))
  have hGGi : ∀ p, Gi (G p) = p := fun p => by
    simp only [G, Gi, Homeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply,
      Homeomorph.apply_symm_apply]
  have hGiG : ∀ p, G (Gi p) = p := fun p => by
    simp only [G, Gi, Homeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]
  have hGh : ∀ p, ToricCap.capHeight (G p).val = ToricCap.capHeight p.val := fun p => by
    simp only [G]
    rw [hΦh, hDfh, ← hΦh, Homeomorph.apply_symm_apply]
  have hGih : ∀ p, ToricCap.capHeight (Gi p).val = ToricCap.capHeight p.val := fun p => by
    conv_rhs => rw [← hGiG p]
    rw [hGh]
  have htor : ∀ p : ToricCap.Cap, 0 < ‖ToricCap.capHeight p‖ → p ∈ ToricCap.torusPart :=
    fun p hp => norm_pos_iff.mp hp
  have hGi_ann : ∀ q : capNeighborhood ρ, 2*m/5 < ‖ToricCap.capHeight q.val‖ →
      ‖ToricCap.capHeight q.val‖ < 4*m/5 → (Gi q).val = collarShearInv z q.val := by
    intro q h1 h2
    have hq : q.val ∈ ToricCap.torusPart := htor _ (by linarith)
    have hpn : ‖ToricCap.capHeight (collarShearInv z q.val)‖ < ρ := by
      rw [capHeight_collarShearInv z hq]; exact q.property
    set p : capNeighborhood ρ := ⟨collarShearInv z q.val, hpn⟩
    have hph : ToricCap.capHeight p.val = ToricCap.capHeight q.val := capHeight_collarShearInv z hq
    have hGp : G p = q := by
      apply Subtype.ext
      rw [show (G p).val = collarShear z p.val from hann p (by rw [hph]; exact h1)
        (by rw [hph]; exact h2)]
      exact collarShear_collarShearInv z hq
    have hGiq : Gi q = p := by rw [← hGp, hGGi]
    rw [hGiq]
  let Dfun : ToricCap.Cap → ToricCap.Cap := fun p =>
    if h : ‖ToricCap.capHeight p‖ < 3*m/5 then (G ⟨p, h.trans htρ⟩).val else collarShear z p
  let Dinv : ToricCap.Cap → ToricCap.Cap := fun p =>
    if h : ‖ToricCap.capHeight p‖ < 3*m/5 then (Gi ⟨p, h.trans htρ⟩).val else collarShearInv z p
  have hDh : ∀ p, ToricCap.capHeight (Dfun p) = ToricCap.capHeight p := by
    intro p
    simp only [Dfun]
    split_ifs with h
    · exact hGh _
    · exact capHeight_collarShear z (htor p (by linarith [norm_nonneg (ToricCap.capHeight p)]))
  have hDih : ∀ p, ToricCap.capHeight (Dinv p) = ToricCap.capHeight p := by
    intro p
    simp only [Dinv]
    split_ifs with h
    · exact hGih _
    · exact capHeight_collarShearInv z (htor p (by linarith [norm_nonneg (ToricCap.capHeight p)]))
  have hleft : ∀ p, Dinv (Dfun p) = p := by
    intro p
    by_cases h : ‖ToricCap.capHeight p‖ < 3*m/5
    · have h' : ‖ToricCap.capHeight (Dfun p)‖ < 3*m/5 := by rw [hDh]; exact h
      simp only [Dinv, dif_pos h']
      simp only [Dfun, dif_pos h]
      rw [hGGi]
    · have h' : ¬ ‖ToricCap.capHeight (Dfun p)‖ < 3*m/5 := by rw [hDh]; exact h
      simp only [Dinv, dif_neg h']
      simp only [Dfun, dif_neg h]
      exact collarShearInv_collarShear z (htor p (by linarith [norm_nonneg (ToricCap.capHeight p)]))
  have hright : ∀ p, Dfun (Dinv p) = p := by
    intro p
    by_cases h : ‖ToricCap.capHeight p‖ < 3*m/5
    · have h' : ‖ToricCap.capHeight (Dinv p)‖ < 3*m/5 := by rw [hDih]; exact h
      simp only [Dfun, dif_pos h']
      simp only [Dinv, dif_pos h]
      rw [hGiG]
    · have h' : ¬ ‖ToricCap.capHeight (Dinv p)‖ < 3*m/5 := by rw [hDih]; exact h
      simp only [Dfun, dif_neg h']
      simp only [Dinv, dif_neg h]
      exact collarShear_collarShearInv z (htor p (by linarith [norm_nonneg (ToricCap.capHeight p)]))
  -- smoothness
  have hΦs' : ContMDiff 𝓘(ℝ, Fin (2+1) → ℂ) 𝓘(ℝ, ModelSpace) ∞ Φ := hΦs
  have hΦis' : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, Fin (2+1) → ℂ) ∞ Φ.symm := hΦis
  have hHs : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞ (fun q : capNeighborhood ρ => (G q).val) :=
    contMDiff_subtype_val.comp (hΦs'.comp (Df.contMDiff.comp hΦis'))
  have hHis : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞ (fun q : capNeighborhood ρ => (Gi q).val) :=
    contMDiff_subtype_val.comp (hΦs'.comp (Df.symm.contMDiff.comp hΦis'))
  have hsmooth : ∀ (H : capNeighborhood ρ → capNeighborhood ρ) (K : ToricCap.Cap → ToricCap.Cap),
      ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞ (fun q => (H q).val) →
      ContMDiffOn 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞ K ToricCap.torusPart →
      (∀ q : capNeighborhood ρ, 2*m/5 < ‖ToricCap.capHeight q.val‖ →
        ‖ToricCap.capHeight q.val‖ < 4*m/5 → (H q).val = K q.val) →
      ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞ (fun p =>
        if h : ‖ToricCap.capHeight p‖ < 3*m/5 then (H ⟨p, h.trans htρ⟩).val else K p) := by
    intro H K hH hK hHK p
    by_cases hp : ‖ToricCap.capHeight p‖ < 3*m/5
    · have hpρ : ‖ToricCap.capHeight p‖ < ρ := hp.trans htρ
      apply (contMDiffAt_subtype_iff (U := capNeighborhood ρ) (x := ⟨p, hpρ⟩)).mp
      refine (hH ⟨p, hpρ⟩).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : capNeighborhood ρ | ‖ToricCap.capHeight q.val‖ < 3*m/5} :=
        isOpen_lt (ToricCap.continuous_capHeight.comp continuous_subtype_val).norm continuous_const
      filter_upwards [hopen.mem_nhds hp] with q hq
      simp only [dif_pos (show ‖ToricCap.capHeight q.val‖ < 3*m/5 from hq)]
    · have hpt : p ∈ ToricCap.torusPart := htor p (by linarith)
      refine ((hK p hpt).contMDiffAt (isOpen_torusPart.mem_nhds hpt)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ToricCap.Cap | 2*m/5 < ‖ToricCap.capHeight q‖} :=
        isOpen_lt continuous_const ToricCap.continuous_capHeight.norm
      filter_upwards [hopen.mem_nhds (show 2*m/5 < ‖ToricCap.capHeight p‖ by linarith)] with q hq
      by_cases hq' : ‖ToricCap.capHeight q‖ < 3*m/5
      · simp only [dif_pos hq']
        exact hHK ⟨q, hq'.trans htρ⟩ hq (by linarith)
      · simp only [dif_neg hq']
  have hDs := hsmooth G (collarShear z) hHs (contMDiffOn_collarShear z) hann
  have hDis := hsmooth Gi (collarShearInv z) hHis (contMDiffOn_collarShearInv z) hGi_ann
  let D : ToricCap.Cap ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ ToricCap.Cap :=
    { toFun := Dfun
      invFun := Dinv
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hDs
      contMDiff_invFun := hDis }
  have hDapp : ∀ p, D p = Dfun p := fun _ => rfl
  refine ⟨D, ?_, hDh, ?_, ?_⟩
  · -- orientation
    have : IsManifold 𝓘(ℝ, ModelSpace) ∞
        (ToricBlockShear.Fibre nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0) :=
      ComplexManifold.induced_real_isManifold
    let Ψ : ToricBlockShear.Fibre nativePeriodicFan (nativeIntegralBlock z) ρ hρ 0 → ToricCap.Cap :=
      fun y => (Φ y).val
    have hΨs : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞ Ψ :=
      contMDiff_subtype_val.comp hΦs'
    have hΨ := fun y => (SmoothOrientation.preserving_comp_iff_at (E := ModelSpace)
      (SmoothOrientation.complexOrientation (A.atlas 0 ha0))
      (SmoothOrientation.restrict nativeCapOrientation (capNeighborhood ρ)) nativeCapOrientation
      (f := Φ) (g := Subtype.val) (hΦs' y) contMDiff_subtype_val.contMDiffAt (hΦo y)).mp
      (SmoothOrientation.restrict_inclusion nativeCapOrientation (capNeighborhood ρ) (Φ y))
    have hS : ∀ p, ‖ToricCap.capHeight p‖ < 3*m/5 → 0 < nativeCapOrientation.sign
        (chartAt ModelSpace (D p)) (D p) * LinearMap.det (fderiv ℝ ((chartAt ModelSpace (D p)) ∘ D ∘
          (chartAt ModelSpace p).symm) (chartAt ModelSpace p p)).toLinearMap *
        nativeCapOrientation.sign (chartAt ModelSpace p) p := by
      intro p hp
      set w := Φ.symm ⟨p, hp.trans htρ⟩ with hw
      have hΨw : Ψ w = p := by simp only [Ψ, w, Homeomorph.apply_symm_apply]
      have hΨD := (SmoothOrientation.preserving_comp_iff_at (E := ModelSpace)
        (SmoothOrientation.complexOrientation (A.atlas 0 ha0))
        (SmoothOrientation.complexOrientation (A.atlas 0 ha0)) nativeCapOrientation
        (f := Df) (g := Ψ) (Df.contMDiff w) (hΨs (Df w)) (hDfo w)).mp (hΨ (Df w))
      have heq : (Ψ ∘ Df) =ᶠ[𝓝 w] (D ∘ Ψ) := by
        have hopen : IsOpen (Ψ ⁻¹' {q | ‖ToricCap.capHeight q‖ < 3*m/5}) :=
          (isOpen_lt ToricCap.continuous_capHeight.norm continuous_const).preimage hΨs.continuous
        have hwmem : w ∈ Ψ ⁻¹' {q | ‖ToricCap.capHeight q‖ < 3*m/5} := by
          change ‖ToricCap.capHeight (Ψ w)‖ < 3*m/5
          rw [hΨw]; exact hp
        filter_upwards [hopen.mem_nhds hwmem] with y hy
        change Ψ (Df y) = Dfun (Ψ y)
        have hy' : ‖ToricCap.capHeight (Ψ y)‖ < 3*m/5 := hy
        simp only [Dfun, dif_pos hy']
        show (Φ (Df y)).val = (Φ (Df (Φ.symm (Φ y)))).val
        rw [Homeomorph.symm_apply_apply]
      have hDΨ := preservingAt_congr _ _ heq hΨD
      have h := (SmoothOrientation.preserving_comp_iff_at (E := ModelSpace)
        (SmoothOrientation.complexOrientation (A.atlas 0 ha0)) nativeCapOrientation
        nativeCapOrientation (f := Ψ) (g := D) (hΨs w) (D.contMDiff (Ψ w)) (hΨ w)).mpr hDΨ
      rw [hΨw] at h
      exact h
    have hcl := SmoothOrientation.isClopen_preserving_points nativeCapOrientation nativeCapOrientation D
    have : PreconnectedSpace (Set.Ioo (2*m/5) (1:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioo
    let g : (Fin 4 → ℝ) × ℝ × Set.Ioo (2*m/5) (1:ℝ) → ((Fin 4 → ℝ) × ℝ) × Collar := fun q =>
      ((q.1 - cuspPolynomial (residueCuspShift 0 0) q.2.1 - ToricCap.isotopy q.2.1, q.2.1),
        ⟨q.2.2.val, by linarith [q.2.2.2.1], q.2.2.2.2⟩)
    have hg : Continuous g := by
      refine Continuous.prodMk (Continuous.prodMk ?_ (continuous_fst.comp continuous_snd)) ?_
      · exact (continuous_fst.sub ((contDiff_cuspPolynomial _).continuous.comp
          (continuous_fst.comp continuous_snd))).sub
          (ToricCap.continuous_isotopy.comp (continuous_fst.comp continuous_snd))
      · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).subtype_mk _
    let κ : (Fin 4 → ℝ) × ℝ × Set.Ioo (2*m/5) (1:ℝ) → ToricCap.Cap :=
      (fun q : ((Fin 4 → ℝ) × ℝ) × Collar => ToricCap.collarLift q.1.1 q.1.2 q.2) ∘ g
    have hκ : Continuous κ := ToricCap.continuous_collarLift'.comp hg
    have hκv : ∀ (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) (hr : (r:ℝ) ∈ Set.Ioo (2*m/5) 1),
        κ (x, s, ⟨r, hr⟩) = residueCollarLift 0 0 x s r := fun _ _ _ _ => rfl
    have hne : (Set.range κ ∩ {x | 0 < nativeCapOrientation.sign
        (chartAt ModelSpace (D x)) (D x) * LinearMap.det (fderiv ℝ ((chartAt ModelSpace (D x)) ∘ D ∘
          (chartAt ModelSpace x).symm) (chartAt ModelSpace x x)).toLinearMap *
        nativeCapOrientation.sign (chartAt ModelSpace x) x}).Nonempty := by
      have hr : m/2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have hr' : ((⟨m/2, hr⟩ : Collar) : ℝ) ∈ Set.Ioo (2*m/5) 1 := ⟨by change 2*m/5 < m/2; linarith,
        by change m/2 < 1; linarith⟩
      refine ⟨κ (0, 0, ⟨_, hr'⟩), ⟨_, rfl⟩, hS _ ?_⟩
      rw [hκv, norm_capHeight_residueCollarLift]
      change m/2 < 3*m/5
      linarith
    have hKS := (isPreconnected_range hκ).subset_isClopen hcl hne
    intro p
    by_cases hp : ‖ToricCap.capHeight p‖ < 3*m/5
    · exact hS p hp
    · obtain ⟨x, s, r, rfl⟩ := exists_residueCollarLift (htor p (by linarith))
      rw [norm_capHeight_residueCollarLift] at hp
      have hr' : (r:ℝ) ∈ Set.Ioo (2*m/5) 1 := ⟨by linarith, r.2.2⟩
      rw [← hκv x s r hr']
      exact hKS ⟨_, rfl⟩
  · -- divisor strata
    intro x k
    change CrossingAt naturalCapAtlas ToricCap.capHeight (Dfun x) k ↔
      CrossingAt naturalCapAtlas ToricCap.capHeight x k
    by_cases hx : ToricCap.capHeight x = 0
    · have hx' : ‖ToricCap.capHeight x‖ < 3*m/5 := by rw [hx, norm_zero]; positivity
      have hDx : Dfun x = (Φ (Df (Φ.symm ⟨x, hx'.trans htρ⟩))).val := by
        simp only [Dfun, dif_pos hx']
        rfl
      rw [hDx, ← hΦc, ← hDfc, hΦc, Homeomorph.apply_symm_apply]
    · constructor
      · intro h
        have h0 := crossingAt_zero h
        rw [hDh] at h0
        exact absurd h0 hx
      · intro h
        exact absurd (crossingAt_zero h) hx
  · -- the collar formula
    refine ⟨Set.Ioo (3*m/5) 1, isOpen_Ioo, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      fun y hy => ⟨by linarith [hy.1], hy.2⟩, ?_⟩
    intro r₁ r₂ x s r hr
    have hnot : ¬ ‖ToricCap.capHeight (residueCollarLift r₁ r₂ x s r)‖ < 3*m/5 := by
      rw [norm_capHeight_residueCollarLift]
      exact not_lt.mpr hr.1.le
    rw [hDapp]
    simp only [Dfun, dif_neg hnot]
    exact collarShear_lift z r₁ r₂ x s r

end CapShear

/-! ### Orientations of the open centers and of the truncated assembly -/

section Orientation

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations
open scoped MatrixGroups
/-- The determinant of a block lower-triangular endomorphism of `P × Q`. -/
private theorem det_triangular {P Q : Type*} [AddCommGroup P] [Module ℝ P] [Module.Free ℝ P]
    [Module.Finite ℝ P] [AddCommGroup Q] [Module ℝ Q] [Module.Free ℝ Q] [Module.Finite ℝ Q]
    (F : (P × Q) →ₗ[ℝ] (P × Q)) (ℓ : P →ₗ[ℝ] P) (N : Q →ₗ[ℝ] Q)
    (h1 : ∀ a b, (F (a, b)).1 = ℓ a) (h2 : ∀ b, (F (0, b)).2 = N b) :
    LinearMap.det F = LinearMap.det ℓ * LinearMap.det N := by
  classical
  let bP := Module.Free.chooseBasis ℝ P
  let bQ := Module.Free.chooseBasis ℝ Q
  let b := bP.prod bQ
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bP, ← LinearMap.det_toMatrix bQ]
  have : LinearMap.toMatrix b b F = Matrix.fromBlocks (LinearMap.toMatrix bP bP ℓ) 0
      (Matrix.of fun i j => (b.repr (F (b (Sum.inl j)))) (Sum.inr i)) (LinearMap.toMatrix bQ bQ N) := by
    ext (i|i) (j|j)
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
        Module.Basis.prod_repr_inl]
      have : b (Sum.inl j) = (bP j, 0) := Prod.ext (bP.prod_apply_inl_fst bQ j) (bP.prod_apply_inl_snd bQ j)
      rw [this, h1]
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Module.Basis.prod_repr_inl]
      have : b (Sum.inr j) = (0, bQ j) := Prod.ext (bP.prod_apply_inr_fst bQ j) (bP.prod_apply_inr_snd bQ j)
      rw [this, h1, map_zero, map_zero]; rfl
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁]; rfl
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
        Module.Basis.prod_repr_inr]
      have : b (Sum.inr j) = (0, bQ j) := Prod.ext (bP.prod_apply_inr_fst bQ j) (bP.prod_apply_inr_snd bQ j)
      rw [this, h2]
  rw [this, Matrix.det_fromBlocks_zero₁₂]

/-- The splitting `ℂ³ ≅ ℂ × ℂ²` as a real linear equivalence. -/
private def orientSplit : ModelSpace ≃ₗ[ℝ] ℂ × (ℂ × ℂ) := tripleEquiv.symm.toLinearEquiv

/-- An endomorphism of `ℂ³` whose first output coordinate depends only on the first input
coordinate, through `ℓ`, and which acts on the last two coordinates of vectors with vanishing
first coordinate through `N`, has determinant `det ℓ · det N`. -/
private theorem det_block (f : ModelSpace →ₗ[ℝ] ModelSpace) (ℓ : ℂ →ₗ[ℝ] ℂ) (N : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ))
    (h1 : ∀ δ, f δ 0 = ℓ (δ 0)) (h2 : ∀ b : ℂ × ℂ, (f ![0, b.1, b.2] 1, f ![0, b.1, b.2] 2) = N b) :
    LinearMap.det f = LinearMap.det ℓ * LinearMap.det N := by
  rw [← LinearMap.det_conj f orientSplit]
  refine det_triangular _ ℓ N (fun a b => ?_) (fun b => ?_)
  · change f _ 0 = _
    rw [h1]; rfl
  · change (f ![0, b.1, b.2] 1, f ![0, b.1, b.2] 2) = _
    exact h2 b

/-- The cyclic permutation `(x₀, x₁, x₂) ↦ (x₂, x₀, x₁)` of the coordinates of `ℂ³`. -/
private def cycMap : ModelSpace →ₗ[ℝ] ModelSpace where
  toFun x := ![x 2, x 0, x 1]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

/-- The cyclic permutation of the coordinates of `ℂ³` has determinant one: its cube is the identity. -/
private theorem det_cycMap : LinearMap.det cycMap = 1 := by
  have h3 : cycMap ∘ₗ cycMap ∘ₗ cycMap = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> rfl
  have := congrArg LinearMap.det h3
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at this
  have h : (LinearMap.det cycMap)^3 = 1 := by rw [← this]; ring
  have h' := (pow_eq_one_iff_of_ne_zero (n := 3) (by norm_num)).mp h
  nlinarith [sq_nonneg (LinearMap.det cycMap - 1), sq_nonneg (LinearMap.det cycMap + 1/2)]

/-- A complex-differentiable map has nonnegative real Jacobian determinant `|det_ℂ|²`. -/
private theorem det_nonneg_of_complex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {F : V → V} {z : V}
    (h : DifferentiableAt ℂ F z) : 0 ≤ LinearMap.det (fderiv ℝ F z).toLinearMap := by
  rw [h.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- The derivative in a direction is the derivative along the corresponding line. -/
private theorem fderiv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {w v : E} {u : F} (hf : DifferentiableAt ℝ f w)
    (h : HasDerivAt (fun t : ℝ => f (w + t • v)) u 0) : fderiv ℝ f w v = u := by
  have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add w
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hf.hasFDerivAt hl (by simp)
  exact h2.unique h

/-- The derivative in a direction along which the map is affine. -/
private theorem fderiv_line_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {w v : E} {u : F} (hf : DifferentiableAt ℝ f w)
    (h : ∀ t : ℝ, f (w + t • v) = f w + t • u) : fderiv ℝ f w v = u := by
  refine fderiv_line hf ?_
  rw [show (fun t : ℝ => f (w + t • v)) = fun t => f w + t • u from funext h]
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add (f w)

/-- A coordinate of a map which depends only on the first coordinate has the derivative of that
dependence. -/
private theorem fderiv_component {F : ModelSpace → ModelSpace} {g : ℂ → ℂ} {w : ModelSpace} (k : Fin 3)
    (hF : DifferentiableAt ℝ F w) (hg : DifferentiableAt ℝ g (w 0))
    (hk : ∀ w', F w' k = g (w' 0)) (δ : ModelSpace) :
    fderiv ℝ F w δ k = fderiv ℝ g (w 0) (δ 0) := by
  have h1 := (hasFDerivAt_pi'.mp hF.hasFDerivAt) k
  have h2 : HasFDerivAt (fun w' : ModelSpace => F w' k)
      ((fderiv ℝ g (w 0)).comp (ContinuousLinearMap.proj 0)) w := by
    rw [show (fun w' : ModelSpace => F w' k) = g ∘ fun w' => w' 0 from funext hk]
    exact hg.hasFDerivAt.comp w (hasFDerivAt_apply 0 w)
  have := congrArg (fun L : ModelSpace →L[ℝ] ℂ => L δ) (h1.unique h2)
  simpa using this

/-- A smooth map with a smooth left inverse has an invertible derivative in any charts. -/
private theorem det_ne_zero_of_leftInverse {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold (𝓘(ℝ,E)) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold (𝓘(ℝ,E)) ∞ Y] {T : X → Y} {R : Y → X}
    {w : X} (hT : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ T w)
    (hR : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ R (T w)) (hRT : ∀ᶠ z in 𝓝 w, R (T z) = z)
    (x : X) (y : Y) (hx : w ∈ (chartAt E x).source) (hy : T w ∈ (chartAt E y).source) :
    LinearMap.det (fderiv ℝ (chartAt E y ∘ T ∘ (chartAt E x).symm) (chartAt E x w)).toLinearMap ≠ 0 := by
  set c := chartAt E x
  set d := chartAt E y
  have hRw : R (T w) = w := hRT.self_of_nhds
  have hF := (contDiffAt_chart_of_contMDiffAt (n := ∞) hT x y hx hy).differentiableAt (by simp)
  have hG := (contDiffAt_chart_of_contMDiffAt (n := ∞) hR y x hy (by rw [hRw]; exact hx)).differentiableAt
    (by simp)
  have hpt : (d ∘ T ∘ c.symm) (c w) = d (T w) := by simp only [Function.comp_apply, c.left_inv hx]
  have hcs : ContinuousAt c.symm (c w) := c.continuousAt_symm (c.map_source hx)
  have hTc : ContinuousAt (T ∘ c.symm) (c w) := by
    refine ContinuousAt.comp ?_ hcs
    rw [c.left_inv hx]; exact hT.continuousAt
  have hid : ((c ∘ R ∘ d.symm) ∘ (d ∘ T ∘ c.symm)) =ᶠ[𝓝 (c w)] id := by
    have h1 : (T ∘ c.symm) ⁻¹' d.source ∈ 𝓝 (c w) := by
      apply hTc.preimage_mem_nhds
      simp only [Function.comp_apply, c.left_inv hx]
      exact d.open_source.mem_nhds hy
    have h2 : c.symm ⁻¹' {z | R (T z) = z} ∈ 𝓝 (c w) :=
      hcs.preimage_mem_nhds (by rw [c.left_inv hx]; exact hRT)
    filter_upwards [c.open_target.mem_nhds (c.map_source hx), h1, h2] with z hz hz1 hz2
    simp only [mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at hz1 hz2 ⊢
    rw [d.left_inv hz1, hz2, c.right_inv hz]; rfl
  have hG' : DifferentiableAt ℝ (c ∘ R ∘ d.symm) ((d ∘ T ∘ c.symm) (c w)) := by
    rw [hpt]; exact hG
  have hcomp := fderiv_comp (c w) hG' hF
  rw [hid.fderiv_eq, fderiv_id] at hcomp
  intro h0
  have := congrArg (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) hcomp
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0, mul_zero,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at this
  exact one_ne_zero this

/-- The monodromy matrices have determinant one when the two generating monodromies do. -/
private theorem det_linRepReal (D : LatticeData 4) (h₁ : D.A₁.det = 1) (h₂ : D.A₂.det = 1) (g : Γ) :
    (D.linRepReal g).det = 1 := by
  have hint : ((D.linRep g : Matrix (Fin 4) (Fin 4) ℤ)).det = 1 := by
    induction g using Monoid.Coprod.induction_on with
    | inl x =>
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = Multiplicative.ofAdd 1 ^ k := ⟨_, Multiplicative.zmod_eq_pow x⟩
      rw [map_pow, ← a₁, map_pow, D.linRep_a₁, Units.val_pow_eq_pow_val, Matrix.det_pow]
      simp [LatticeData.A₁unit, h₁]
    | inr x =>
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = Multiplicative.ofAdd 1 ^ k := ⟨_, Multiplicative.zmod_eq_pow x⟩
      rw [map_pow, ← a₂, map_pow, D.linRep_a₂, Units.val_pow_eq_pow_val, Matrix.det_pow]
      simp [LatticeData.A₂unit, h₂]
    | mul x y hx hy => rw [map_mul, Units.val_mul, Matrix.det_mul, hx, hy, one_mul]
  rw [LatticeData.linRepReal, realMat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hint, map_one]

/-- The order-three monodromy has determinant one. -/
private theorem A₁_det_eq_one : A₁.det = 1 := by decide
/-- The order-four monodromy has determinant one. -/
private theorem A₂_det_eq_one : A₂.det = 1 := by decide

/-- In the chart of `ℍ × ℝ⁴` a deck transformation is an affine chart map. -/
private theorem totalChart_deck (D : LatticeData 4) (g : D.DeckGroup) :
    ∃ m : SL(2, ℝ), ∃ γ' : Γ, ∃ c : E 4, ∀ p : Total 4,
      totalChart (g • p) = affineChart m (D.linRepReal γ') c (totalChart p) := by
  obtain ⟨γ', c, hgc⟩ := D.deckGroup_le_affineLift g.2
  obtain ⟨m, hm⟩ := exists_sl_baseAction γ'
  refine ⟨m, γ', c, fun p => ?_⟩
  change totalChart ((g : Total 4 ≃ₜ Total 4) p) = _
  rw [hgc.1 p, hm]
  simp only [affineChart, totalChart, tripleEquiv_apply, slToHomeo_apply,
    UpperHalfPlane.coe_sl_smul]
  congr 2

/-- Near a point, a local inverse of the orbit projection composed with the projection is a deck
transformation. -/
private theorem localInverse_germ (D : LatticeData 4)
    (hq : IsQuotientCoveringMap D.openCenterMk D.DeckGroup) (a p₀ : Total 4)
    (hp : D.openCenterMk p₀ ∈ (CoveringQuotient.localInverse hq a).source) :
    ∃ g : D.DeckGroup, (CoveringQuotient.localInverse hq a ∘ D.openCenterMk) =ᶠ[𝓝 p₀]
      (fun p => g • p) := by
  have hcont : ContinuousAt (CoveringQuotient.localInverse hq a ∘ D.openCenterMk) p₀ :=
    ((CoveringQuotient.localInverse hq a).continuousAt hp).comp hq.continuous.continuousAt
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp (CoveringQuotient.project_localInverse hq a hp)
  have hsource : ∀ᶠ y in 𝓝 p₀, D.openCenterMk y ∈ (CoveringQuotient.localInverse hq a).source :=
    hq.continuous.continuousAt ((CoveringQuotient.localInverse hq a).open_source.mem_nhds hp)
  refine ⟨g, eventuallyEq_of_localHomeomorph_comp_eq hq.isCoveringMap.isLocalHomeomorph hcont
    (g : Total 4 ≃ₜ Total 4).continuous.continuousAt hg.symm ?_⟩
  exact hsource.mono fun y hy =>
    (CoveringQuotient.project_localInverse hq a hy).trans (hq.map_smul g).symm

/-- The affine chart map is affine along the fibre directions. -/
private theorem affineChart_line (m : SL(2, ℝ)) (A : Matrix (Fin 4) (Fin 4) ℝ) (c : E 4) (w : ModelSpace)
    (b : ℂ × ℂ) (t : ℝ) :
    affineChart m A c (w + t • ![0, b.1, b.2]) = affineChart m A c w +
      t • ![0, (fibreEquiv (A.mulVec (fibreEquiv.symm b))).1,
        (fibreEquiv (A.mulVec (fibreEquiv.symm b))).2] := by
  have h : fibreEquiv.symm ((w + t • ![0, b.1, b.2]) 1, (w + t • ![0, b.1, b.2]) 2) =
      fibreEquiv.symm (w 1, w 2) + t • fibreEquiv.symm b := by
    rw [← map_smul, ← map_add]
    congr 1
  simp only [affineChart, h, Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul]
  funext i
  fin_cases i <;> simp [tripleEquiv_apply] <;> ring

/-- An affine chart map with monodromy of nonnegative determinant has nonnegative Jacobian
determinant: it is block diagonal with a holomorphic Möbius block. -/
private theorem det_affineChart_nonneg (m : SL(2, ℝ)) (A : Matrix (Fin 4) (Fin 4) ℝ) (c : E 4)
    {w : ModelSpace} (hw : 0 < (w 0).im) (hA : 0 ≤ A.det) :
    0 ≤ LinearMap.det (fderiv ℝ (affineChart m A c) w).toLinearMap := by
  have hd : DifferentiableAt ℝ (affineChart m A c) w :=
    ((contDiffOn_affineChart m A c).contDiffAt
      (isOpen_range_totalChart.mem_nhds (by rw [range_totalChart]; exact hw))).differentiableAt
      (by simp)
  have hmc : DifferentiableAt ℂ (UpperHalfPlane.mobius m) (w 0) := by
    unfold UpperHalfPlane.mobius
    exact ((differentiableAt_id.const_mul _).add_const _).div
      ((differentiableAt_id.const_mul _).add_const _) (UpperHalfPlane.mobius_denom_ne_zero m hw)
  let N : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) :=
    fibreEquiv.toLinearEquiv.toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ fibreEquiv.symm.toLinearEquiv.toLinearMap
  have hdet := det_block (fderiv ℝ (affineChart m A c) w).toLinearMap
    (fderiv ℝ (UpperHalfPlane.mobius m) (w 0)).toLinearMap N
    (fun δ => fderiv_component 0 hd (hmc.restrictScalars ℝ) (fun w' => by
      simp [affineChart, tripleEquiv_apply]) δ)
    (fun b => by
      have := fderiv_line_affine hd (affineChart_line m A c w b)
      change (fderiv ℝ (affineChart m A c) w ![0, b.1, b.2] 1,
        fderiv ℝ (affineChart m A c) w ![0, b.1, b.2] 2) = _
      rw [this]
      rfl)
  rw [hdet]
  refine mul_nonneg (det_nonneg_of_complex hmc) ?_
  have : LinearMap.det N = A.det := by
    rw [show N = (fibreEquiv.toLinearEquiv : E 4 ≃ₗ[ℝ] ℂ × ℂ).toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ
      (fibreEquiv.toLinearEquiv : E 4 ≃ₗ[ℝ] ℂ × ℂ).symm.toLinearMap from rfl,
      LinearMap.det_conj, LinearMap.det_toLin']
  rw [this]; exact hA

/-- The transitions of the quotient charts of an open center whose monodromies have determinant
one have positive Jacobian determinant. -/
private theorem quotient_compatible (D : LatticeData 4)
    (hq : IsQuotientCoveringMap D.openCenterMk D.DeckGroup)
    (hG : ∀ g : D.DeckGroup, ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (fun p : Total 4 => g • p)) (h₁ : D.A₁.det = 1) (h₂ : D.A₂.det = 1) :
    letI := CoveringQuotient.chartedSpace (E := ModelSpace) hq
    ∀ e ∈ atlas ModelSpace D.OpenCenter, ∀ f ∈ atlas ModelSpace D.OpenCenter,
      ∀ x ∈ e.source ∩ f.source, 0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap := by
  let _ := CoveringQuotient.chartedSpace (E := ModelSpace) hq
  have := CoveringQuotient.isManifold hq ∞ hG
  rintro _ ⟨x₁, rfl⟩ _ ⟨y₁, rfl⟩ x ⟨hxe, hxf⟩
  have hne := det_ne_zero_of_leftInverse (T := id) (R := id) (w := x) contMDiffAt_id contMDiffAt_id
    (Eventually.of_forall fun _ => rfl) x₁ y₁ hxe hxf
  let oph := totalChart_isOpenEmbedding.toOpenPartialHomeomorph totalChart
  set e := CoveringQuotient.chart (E := ModelSpace) hq x₁ with he
  set f := CoveringQuotient.chart (E := ModelSpace) hq y₁ with hf
  have hmem : e x ∈ oph.target := by
    have := e.map_source hxe
    rw [he, CoveringQuotient.chart, OpenPartialHomeomorph.trans_target] at this
    exact this.1
  have hq₀ : D.openCenterMk (oph.symm (e x)) = x := by
    have h := congrFun (CoveringQuotient.chart_symm (E := ModelSpace) hq x₁) (e x)
    rw [e.left_inv hxe] at h
    exact h.symm
  have hp : D.openCenterMk (oph.symm (e x)) ∈
      (CoveringQuotient.localInverse hq (CoveringQuotient.representative hq y₁)).source := by
    rw [hq₀]
    rw [hf, CoveringQuotient.chart, OpenPartialHomeomorph.trans_source] at hxf
    exact hxf.1
  obtain ⟨g, hg⟩ := localInverse_germ D hq _ _ hp
  obtain ⟨m, γ', c, hgc⟩ := totalChart_deck D g
  have hgerm : (f ∘ e.symm) =ᶠ[𝓝 (e x)] affineChart m (D.linRepReal γ') c := by
    have hfun : (f ∘ e.symm : ModelSpace → ModelSpace) = totalChart ∘
        (CoveringQuotient.localInverse hq (CoveringQuotient.representative hq y₁) ∘
          D.openCenterMk) ∘ oph.symm := by
      rw [← OpenPartialHomeomorph.coe_trans, CoveringQuotient.transition_eq]
      rfl
    rw [hfun]
    have hc : ContinuousAt oph.symm (e x) := oph.continuousAt_symm hmem
    filter_upwards [hc.preimage_mem_nhds hg, oph.open_target.mem_nhds hmem] with w hw1 hw2
    simp only [mem_preimage, Set.mem_ofPred_eq] at hw1
    simp only [Function.comp_apply]
    rw [show (CoveringQuotient.localInverse hq (CoveringQuotient.representative hq y₁))
      (D.openCenterMk (oph.symm w)) = g • oph.symm w from hw1, hgc]
    congr 1
    exact oph.right_inv hw2
  have him : 0 < (e x 0).im := by
    have : e x ∈ Set.range totalChart := by
      simpa [oph] using hmem
    rwa [range_totalChart] at this
  rw [hgerm.fderiv_eq]
  refine lt_of_le_of_ne (det_affineChart_nonneg m _ c him
    (by rw [det_linRepReal D h₁ h₂]; norm_num)) ?_
  rw [← hgerm.fderiv_eq]
  exact Ne.symm hne

/-- The logarithmic height `ζ ↦ log ((1/2) / im ζ) + 2πi (2 re ζ)` in the cusp coordinate. -/
private def cuspLog (ζ : ℂ) : ℂ := ToricCap.logHeight (2 * ζ.re) ((1/2) / ζ.im)

/-- The logarithmic height is smooth on the upper half plane. -/
private theorem contDiffAt_cuspLog {ζ : ℂ} (hζ : 0 < ζ.im) : ContDiffAt ℝ ∞ cuspLog ζ := by
  have h : ContDiffAt ℝ ∞ (fun ζ : ℂ => ((2 * ζ.re, (1/2) / ζ.im) : ℝ × ℝ)) ζ :=
    ((contDiff_const.mul Complex.reCLM.contDiff).contDiffAt).prodMk
      (contDiffAt_const.div Complex.imCLM.contDiff.contDiffAt hζ.ne')
  exact (ToricCap.contDiffOn_logHeight.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
    (show (0:ℝ) < (1/2) / ζ.im from by positivity))).comp ζ h

/-- The logarithmic height has nonnegative Jacobian determinant: in the basis `1, i` its derivative
is `[[0, -1/im ζ], [4π, *]]`. -/
private theorem det_cuspLog_nonneg {ζ : ℂ} (hζ : 0 < ζ.im) :
    0 ≤ LinearMap.det (fderiv ℝ cuspLog ζ).toLinearMap := by
  have hd := (contDiffAt_cuspLog hζ).differentiableAt (by simp)
  set f := fderiv ℝ cuspLog ζ
  have h1 : f 1 = (4 * Real.pi : ℝ) * Complex.I := by
    refine fderiv_line_affine hd fun t => ?_
    simp only [cuspLog, ToricCap.logHeight, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    push_cast
    ring_nf
  have hI : (f Complex.I).re ≤ 0 := by
    have hre : HasDerivAt (fun t : ℝ => (cuspLog (ζ + t • Complex.I)).re) (f Complex.I).re 0 := by
      have hl' : HasDerivAt (fun t : ℝ => ζ + t • Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const Complex.I).const_add ζ
      have := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hd.hasFDerivAt hl' (by simp)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) this
    have hfun : (fun t : ℝ => (cuspLog (ζ + t • Complex.I)).re) =
        fun t => Real.log ((1/2) * (ζ.im + t)⁻¹) := by
      funext t
      simp [cuspLog, ToricCap.logHeight_re, div_eq_mul_inv]
    rw [hfun] at hre
    have hy : HasDerivAt (fun t : ℝ => ζ.im + t) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add ζ.im
    have h2 := ((hy.inv (by simp [hζ.ne'])).const_mul (1/2 : ℝ)).log
      (by simp [hζ.ne'])
    have := hre.unique h2
    rw [this]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    · have : 0 < ζ.im + 0 := by simpa using hζ
      exact mul_nonneg (by norm_num) (inv_nonneg.mpr this.le)
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe, h1]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  nlinarith [Real.pi_pos]

/-- The logarithmic torus coordinates of the collar, in the chart of `ℍ × ℝ⁴`, of the point
translated by `-φ (s, r)`: `w ↦ logParam (x - φ (s, r), s, r)` with `(x, s, r)` the horocyclic
parameters of `w`. -/
private def logChart (φ : ℝ × ℝ → Fin 4 → ℝ) (w : ModelSpace) : ModelSpace :=
  ToricCap.logParam ((ToricCap.horoParamChart (1/2) w).1 -
      φ ((ToricCap.horoParamChart (1/2) w).2.1, (ToricCap.horoParamChart (1/2) w).2.2),
    (ToricCap.horoParamChart (1/2) w).2.1, (ToricCap.horoParamChart (1/2) w).2.2)

/-- The last logarithmic coordinate is the logarithmic height of the cusp coordinate. -/
private theorem logChart_two (φ : ℝ × ℝ → Fin 4 → ℝ) (w : ModelSpace) :
    logChart φ w 2 = (cuspLog ∘ UpperHalfPlane.mobius cuspCoordMat) (w 0) := rfl

/-- The logarithmic collar coordinates are smooth where the translation is. -/
private theorem contDiffAt_logChart {φ : ℝ × ℝ → Fin 4 → ℝ} {w : ModelSpace} (hw : 0 < (w 0).im)
    (hφ : ContDiffAt ℝ ∞ φ ((ToricCap.horoParamChart (1/2) w).2.1,
      (ToricCap.horoParamChart (1/2) w).2.2)) : ContDiffAt ℝ ∞ (logChart φ) w := by
  have hH : ContDiffAt ℝ ∞ (ToricCap.horoParamChart (1/2)) w :=
    (ToricCap.contDiffOn_horoParamChart (1/2) (by norm_num)).contDiffAt
      (isOpen_range_totalChart.mem_nhds (by rw [range_totalChart]; exact hw))
  have hsr : ContDiffAt ℝ ∞ (fun w => ((ToricCap.horoParamChart (1/2) w).2.1,
      (ToricCap.horoParamChart (1/2) w).2.2)) w :=
    (contDiffAt_fst.comp w (contDiffAt_snd.comp w hH)).prodMk
      (contDiffAt_snd.comp w (contDiffAt_snd.comp w hH))
  have hin : ContDiffAt ℝ ∞ (fun w => ((ToricCap.horoParamChart (1/2) w).1 -
      φ ((ToricCap.horoParamChart (1/2) w).2.1, (ToricCap.horoParamChart (1/2) w).2.2),
    (ToricCap.horoParamChart (1/2) w).2.1, (ToricCap.horoParamChart (1/2) w).2.2)) w :=
    ((contDiffAt_fst.comp w hH).sub (hφ.comp w hsr)).prodMk (contDiffAt_snd.comp w hH)
  have hr : (0:ℝ) < (1/2) / (UpperHalfPlane.mobius cuspCoordMat (w 0)).im :=
    div_pos (by norm_num) (UpperHalfPlane.mobius_im_pos _ hw)
  exact (ToricCap.contDiffOn_logParam.contDiffAt (ToricCap.isOpen_posRadius.mem_nhds hr)).comp w hin

/-- The real matrix of `y ↦ (2πi y₂ - y₁ L, 2πi y₃ + y₀ L)` in real coordinates. -/
private def collarPeriodMatrix (L : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -L.re, 0, 0; 0, -L.im, 2 * Real.pi, 0; L.re, 0, 0, 0; L.im, 0, 0, 2 * Real.pi]

/-- The period matrix has determinant `-4π² (re L)²`. -/
private theorem det_collarPeriodMatrix (L : ℂ) : (collarPeriodMatrix L).det = -(4 * Real.pi ^ 2 * L.re ^ 2) := by
  simp [collarPeriodMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The logarithmic collar coordinates are affine along the fibre directions, with linear part the
period matrix. -/
private theorem logChart_line (φ : ℝ × ℝ → Fin 4 → ℝ) (w : ModelSpace) (b : ℂ × ℂ) (t : ℝ) :
    logChart φ (w + t • ![0, b.1, b.2]) = logChart φ w +
      t • ![(fibreEquiv ((collarPeriodMatrix (logChart φ w 2)).mulVec (fibreEquiv.symm b))).1,
        (fibreEquiv ((collarPeriodMatrix (logChart φ w 2)).mulVec (fibreEquiv.symm b))).2, 0] := by
  have h0 : (w + t • ![0, b.1, b.2]) 0 = w 0 := by simp
  have h : fibreEquiv.symm ((w + t • ![0, b.1, b.2]) 1, (w + t • ![0, b.1, b.2]) 2) =
      fibreEquiv.symm (w 1, w 2) + t • fibreEquiv.symm b := by
    rw [← map_smul, ← map_add]
    congr 1
  simp only [logChart, ToricCap.horoParamChart, h0, h]
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [ToricCap.logParam, collarPeriodMatrix, ToricCap.logHeight] <;> ring

/-- A Möbius transformation is holomorphic on the upper half plane. -/
private theorem differentiableAt_mobius (m : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (UpperHalfPlane.mobius m) z := by
  unfold UpperHalfPlane.mobius
  exact ((differentiableAt_id.const_mul _).add_const _).div
    ((differentiableAt_id.const_mul _).add_const _) (UpperHalfPlane.mobius_denom_ne_zero m hz)

/-- The logarithmic collar coordinates have nonpositive Jacobian determinant: the derivative is
block triangular with a height block of nonnegative determinant and the period block of
determinant `-4π² (re L)²`. -/
private theorem det_logChart_nonpos {φ : ℝ × ℝ → Fin 4 → ℝ} {w : ModelSpace} (hw : 0 < (w 0).im)
    (hφ : ContDiffAt ℝ ∞ φ ((ToricCap.horoParamChart (1/2) w).2.1,
      (ToricCap.horoParamChart (1/2) w).2.2)) :
    LinearMap.det (fderiv ℝ (logChart φ) w).toLinearMap ≤ 0 := by
  have hd := (contDiffAt_logChart hw hφ).differentiableAt (by simp)
  have hm := differentiableAt_mobius cuspCoordMat hw
  have hζ := UpperHalfPlane.mobius_im_pos cuspCoordMat hw
  have hc := (contDiffAt_cuspLog hζ).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (cuspLog ∘ UpperHalfPlane.mobius cuspCoordMat) (w 0) :=
    hc.comp (w 0) (hm.restrictScalars ℝ)
  let N : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) :=
    (fibreEquiv.toLinearEquiv : E 4 ≃ₗ[ℝ] ℂ × ℂ).toLinearMap ∘ₗ
      Matrix.toLin' (collarPeriodMatrix (logChart φ w 2)) ∘ₗ
      (fibreEquiv.toLinearEquiv : E 4 ≃ₗ[ℝ] ℂ × ℂ).symm.toLinearMap
  have hdet := det_block (cycMap ∘ₗ (fderiv ℝ (logChart φ) w).toLinearMap)
    (fderiv ℝ (cuspLog ∘ UpperHalfPlane.mobius cuspCoordMat) (w 0)).toLinearMap N
    (fun δ => fderiv_component 2 hd hg (logChart_two φ) δ)
    (fun b => by
      have := fderiv_line_affine hd (logChart_line φ w b)
      change (fderiv ℝ (logChart φ) w ![0, b.1, b.2] 0,
        fderiv ℝ (logChart φ) w ![0, b.1, b.2] 1) = _
      rw [this]
      rfl)
  rw [LinearMap.det_comp, det_cycMap, one_mul] at hdet
  rw [hdet]
  have hN : LinearMap.det N = -(4 * Real.pi ^ 2 * (logChart φ w 2).re ^ 2) := by
    rw [LinearMap.det_conj, LinearMap.det_toLin', det_collarPeriodMatrix]
  rw [hN, fderiv_comp (w 0) (hc) (hm.restrictScalars ℝ), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (det_cuspLog_nonneg hζ)
    (det_nonneg_of_complex hm)) ?_
  have := sq_nonneg (logChart φ w 2).re
  nlinarith [Real.pi_pos]

/-- A fixed point of the tube. -/
private def collarTubeBase : ToricCap.Tube := ToricCap.collarTube 0 0 ⟨1/2, by norm_num, by norm_num⟩

/-- The tube point `torusMk u` of a torus point `u` of height `< 1` (a fixed point otherwise). -/
private def tubeOf (u : ModelSpace) : ToricCap.Tube := by
  classical
  exact if h : ToricCap.torusMk u ∈ ToricCap.tubeSet then ⟨_, h⟩ else collarTubeBase

/-- The cap point of a torus point. -/
private def torusCap (u : ModelSpace) : ToricCap.Cap := ToricCap.capMk (tubeOf u)

/-- The torus points of height `< 1`. -/
private def goodTorus : Set ModelSpace := {u | (∀ k, u k ≠ 0) ∧ ‖u 2‖ < 1}

/-- The torus points of height `< 1` form an open set. -/
private theorem isOpen_goodTorus : IsOpen goodTorus := by
  have h : {u : ModelSpace | ∀ k, u k ≠ 0} = ⋂ k, {u | u k ≠ 0} := by ext; simp
  change IsOpen ({u : ModelSpace | ∀ k, u k ≠ 0} ∩ {u | ‖u 2‖ < 1})
  refine IsOpen.inter ?_ (isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const)
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_ne_fun (continuous_apply k) continuous_const

/-- On torus points of height `< 1` the tube point is the torus point. -/
private theorem tubeOf_val {u : ModelSpace} (hu : u ∈ goodTorus) : (tubeOf u : ToricCap.Threefold) =
    ToricCap.torusMk u := by
  have h : ToricCap.torusMk u ∈ ToricCap.tubeSet := by
    change ‖ToricCap.height (ToricCap.torusMk u)‖ < 1
    rw [ToricCap.height_torusMk hu.1]; exact hu.2
  simp [tubeOf, h]

/-- The torus point map is holomorphic on the torus. -/
private theorem torusMk_holomorphicAt {u : ModelSpace} (hu : ∀ k, u k ≠ 0) :
    ContMDiffAt 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 ToricCap.torusMk u := by
  have hm : ContDiffAt ℂ 1 (fun u : ModelSpace => fun i =>
      ToricCap.monomial u (ToricCap.dual ToricCap.baseCone i)) u := by
    refine contDiffAt_pi.mpr fun i => ?_
    unfold ToricCap.monomial
    refine contDiffAt_prod fun k _ => ?_
    exact (contDiffAt_zpow_complex _ (Or.inl (hu k)) 1).comp u (contDiff_apply ℂ ℂ k).contDiffAt
  exact (Center.Native.Complex.CuspFilling.nativeChart_holomorphic ToricCap.baseCone).contMDiffAt.comp u
    hm.contMDiffAt

/-- The cap point map is holomorphic on the torus points of height `< 1`. -/
private theorem torusCap_holomorphicAt {u : ModelSpace} (hu : u ∈ goodTorus) :
    ContMDiffAt 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 torusCap u := by
  have hval : ContMDiffAt 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1
      (Subtype.val ∘ tubeOf : ModelSpace → ToricCap.Threefold) u := by
    refine (torusMk_holomorphicAt hu.1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_goodTorus.mem_nhds hu] with v hv
    exact tubeOf_val hv
  have htube : ContMDiffAt 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 tubeOf u := by
    have := (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1) (U := ToricCap.tubeOpens)
      tubeOf Set.univ u).mp hval
    exact this
  exact Center.Native.Complex.CuspFilling.native_natural_complex.2.2.2.2.2.1.contMDiffAt.comp u htube

/-- In a chart of the cap, the cap point map is complex differentiable. -/
private theorem torusCap_chart_differentiableAt {u : ModelSpace} (hu : u ∈ goodTorus) (c : ToricCap.Cap)
    (hc : torusCap u ∈ (chartAt ModelSpace c).source) :
    DifferentiableAt ℂ (chartAt ModelSpace c ∘ torusCap) u := by
  have := Center.Native.Complex.CuspFilling.native_natural_complex.2.2.1
  have h := contDiffAt_chart_of_contMDiffAt (𝕜 := ℂ) (n := 1) (torusCap_holomorphicAt hu) u c
    (mem_chart_source ModelSpace u) hc
  simp only [chartAt_self_eq, mfld_simps] at h
  exact h.differentiableAt one_ne_zero

/-- Componentwise exponential `ℂ³ → ℂ³`. -/
private def coordExp (z : ModelSpace) : ModelSpace := fun k => Complex.exp (z k)

/-- The componentwise exponential is holomorphic. -/
private theorem coordExp_differentiableAt (z : ModelSpace) : DifferentiableAt ℂ coordExp z :=
  differentiableAt_pi.mpr fun k => Complex.differentiableAt_exp.comp z (differentiableAt_apply k z)

/-- The exponentiated logarithmic collar coordinates are torus points of height `< 1` below the unit
radius. -/
private theorem coordExp_logChart_mem {φ : ℝ × ℝ → Fin 4 → ℝ} {w : ModelSpace} (hw : 0 < (w 0).im)
    (hr : (ToricCap.horoParamChart (1/2) w).2.2 < 1) : coordExp (logChart φ w) ∈ goodTorus := by
  refine ⟨fun k => Complex.exp_ne_zero _, ?_⟩
  have h := ToricCap.norm_param_two (p := ((ToricCap.horoParamChart (1/2) w).1 -
      φ ((ToricCap.horoParamChart (1/2) w).2.1, (ToricCap.horoParamChart (1/2) w).2.2),
    (ToricCap.horoParamChart (1/2) w).2.1, (ToricCap.horoParamChart (1/2) w).2.2))
    (div_pos (by norm_num) (UpperHalfPlane.mobius_im_pos _ hw))
  change ‖ToricCap.param _ 2‖ < 1
  rw [h]; exact hr

/-- The orientation of the open center of the admitted residues: every quotient chart has sign
`-1` (its transitions are deck transformations, of positive Jacobian determinant). -/
def residueOrientation (r₁ r₂ : ℤ) :
  SmoothOrientation.Data ModelSpace (residueData r₁ r₂).OpenCenter where
  sign := fun _ _ => -1
  unit := fun _ _ _ _ => by norm_num
  continuous := fun _ _ => continuousOn_const
  compatible := fun e he f hf x hx => by
    have := quotient_compatible (residueData r₁ r₂) (residueHypotheses r₁ r₂).isQuotientCoveringMap
      (residue_deck_smooth r₁ r₂) A₁_det_eq_one A₂_det_eq_one e he f hf x hx
    show (0:ℝ) < -1 * _ * -1
    linarith

/-- Every installed chart of the open center of the admitted residues has sign `-1`. -/
theorem residueOrientation_sign (r₁ r₂ : ℤ) :
  ∀ e ∈ atlas ModelSpace (residueData r₁ r₂).OpenCenter, ∀ x ∈ e.source,
    (residueOrientation r₁ r₂).sign e x = -1 := fun _ _ _ _ => rfl

/-- The orientation of the native open center: every quotient chart has sign `-1`. -/
def nativeOpenOrientation : SmoothOrientation.Data ModelSpace OpenCenter where
  sign := fun _ _ => -1
  unit := fun _ _ _ _ => by norm_num
  continuous := fun _ _ => continuousOn_const
  compatible := fun e he f hf x hx => by
    have := quotient_compatible paperData isQuotientCoveringMap_openCenterMk contMDiff_deck_smul
      A₁_det_eq_one A₂_det_eq_one e he f hf x hx
    show (0:ℝ) < -1 * _ * -1
    linarith

/-- Every installed chart of the native open center has sign `-1`. -/
theorem nativeOpenOrientation_sign :
  ∀ e ∈ atlas ModelSpace OpenCenter, ∀ x ∈ e.source, nativeOpenOrientation.sign e x = -1 :=
  fun _ _ _ _ => rfl

/-- Transport of an orientation along an equality of charted structures. -/
private def transportData {X : Type*} [TopologicalSpace X] {c₁ c₂ : ChartedSpace ModelSpace X}
    (h : c₁ = c₂) (o : @SmoothOrientation.Data ModelSpace _ _ _ X _ c₂) :
    @SmoothOrientation.Data ModelSpace _ _ _ X _ c₁ :=
  h ▸ o

/-- Transport does not change the signs. -/
private theorem transportData_sign {X : Type*} [TopologicalSpace X]
    {c₁ c₂ : ChartedSpace ModelSpace X} (h : c₁ = c₂)
    (o : @SmoothOrientation.Data ModelSpace _ _ _ X _ c₂) :
    @SmoothOrientation.Data.sign ModelSpace _ _ _ X _ c₁ (transportData h o) =
      @SmoothOrientation.Data.sign ModelSpace _ _ _ X _ c₂ o := by
  subst h; rfl

/-- A map preserving an orientation preserves its transport. -/
private theorem transportData_preserving {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ModelSpace Y] {c₁ c₂ : ChartedSpace ModelSpace X} (h : c₁ = c₂)
    (o : @SmoothOrientation.Data ModelSpace _ _ _ X _ c₂) (oY : SmoothOrientation.Data ModelSpace Y)
    (f : Y → X) (hf : @SmoothOrientation.Preserving ModelSpace _ _ _ Y _ _ X _ c₂ oY o f) :
    @SmoothOrientation.Preserving ModelSpace _ _ _ Y _ _ X _ c₁ oY (transportData h o) f := by
  subst h; exact hf

namespace AnnularAttachment

/-- The translation `(s, r) ↦ v(s, r) + p_c(s)` of the collar coordinates. -/
private def collarShift (D : AnnularAttachment) (q : ℝ × ℝ) : Fin 4 → ℝ :=
  D.lift q + cuspPolynomial (residueCuspShift D.r₁ D.r₂) q.1

/-- The translation of the collar coordinates is smooth on the collar annulus. -/
private theorem contDiffAt_collarShift (D : AnnularAttachment) {q : ℝ × ℝ}
    (hq : q.2 ∈ Set.Ioo D.a D.b) : ContDiffAt ℝ ∞ D.collarShift q :=
  (D.smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _, hq⟩)).add
    ((contDiff_cuspPolynomial _).contDiffAt.comp q contDiffAt_fst)

/-- Over the gluing annulus the attachment identifies the open-center point `[p]` with the cap
point of the exponentiated logarithmic collar coordinates of `p`. -/
private theorem overlap_point (D : AnnularAttachment) {p : Total 4} (hp : p.1 ∈ horoball (1/2))
    (hr : D.lo < (ToricCap.horoParam (1/2) p).2.2 ∧ (ToricCap.horoParam (1/2) p).2.2 < D.hi) :
    ∃ q : D.Overlap, (D.left q).1 = (residueData D.r₁ D.r₂).openCenterMk p ∧
      (D.right q).1 = torusCap (coordExp (logChart D.collarShift (totalChart p))) := by
  obtain ⟨h, he⟩ := residueEnd_horoParam D.r₁ D.r₂ hp
  have hmem : coordExp (logChart D.collarShift (totalChart p)) ∈ goodTorus := by
    refine coordExp_logChart_mem (by simpa using p.1.im_pos) ?_
    rw [← ToricCap.horoParam_eq]; exact h.2
  refine ⟨⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ
    ((ToricCap.horoParam (1/2) p).1 - D.lift ((ToricCap.horoParam (1/2) p).2.1,
      (ToricCap.horoParam (1/2) p).2.2))) (ToricCap.horoParam (1/2) p).2.1, ⟨_, h⟩), hr⟩, ?_, ?_⟩
  · change D.translatedEnd _ = _
    rw [D.translatedEnd_point _ _ _ hr, sub_add_cancel]
    exact he
  · dsimp only [right]
    rw [residueCollar_point, residueCollarLift, ToricCap.collarLift]
    unfold torusCap
    congr 1
    apply Subtype.ext
    rw [ToricCap.collarTube_val, tubeOf_val hmem]
    congr 1
    rw [logChart, ← ToricCap.horoParam_eq]
    simp only [ToricCap.affineParam, collarShift, sub_add_cancel]
    rw [sub_sub]
    rfl

/-- Every point of the open side of the gluing annulus is the class of a point of the horoball
whose radius lies in the gluing annulus. -/
private theorem left_lift (D : AnnularAttachment) (q : D.Overlap) :
    ∃ p : Total 4, (p.1 ∈ horoball (1/2) ∧ D.lo < (ToricCap.horoParam (1/2) p).2.2 ∧
      (ToricCap.horoParam (1/2) p).2.2 < D.hi) ∧
      (D.left q).1 = (residueData D.r₁ D.r₂).openCenterMk p := by
  obtain ⟨⟨z, r⟩, hq⟩ := q
  obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) z
  refine ⟨(horoPoint (1/2) (by norm_num) s r, x + D.lift (s, r)), ?_, ?_⟩
  · have hr : (ToricCap.horoParam (1/2) (horoPoint (1/2) (by norm_num) s r, x + D.lift (s, r))).2.2
        = r := by
      change (1/2) / (cuspCoord (horoPoint (1/2) (by norm_num) s r)).im = _
      rw [im_cuspCoord_horoPoint]
      field_simp [r.2.1.ne']
    rw [hr]
    exact ⟨horoPoint_mem_horoball (1/2) (by norm_num) s r, hq⟩
  · change D.translatedEnd ⟨(nativeData.point _ (integerLattice.mkQ x) s, r), hq⟩ = _
    rw [D.translatedEnd_point _ _ _ hq, residueEnd_point]

/-- The collar transition reverses the standard orientations: with the open charts of sign `-1`
and the cap charts of sign `+1` its signed Jacobian determinant is positive. -/
private theorem orientation_transition (D : AnnularAttachment) [Nonempty D.Overlap] :
    ∀ x ∈ Set.range D.left,
      0 < (SmoothOrientation.restrict nativeCapOrientation D.capPart).sign
          (chartAt ModelSpace (Glue.transitionLR D.left_openEmbedding D.right x))
          (Glue.transitionLR D.left_openEmbedding D.right x) *
        LinearMap.det (fderiv ℝ
          ((chartAt ModelSpace (Glue.transitionLR D.left_openEmbedding D.right x)) ∘
            (Glue.transitionLR D.left_openEmbedding D.right) ∘ (chartAt ModelSpace x).symm)
          (chartAt ModelSpace x x)).toLinearMap *
        (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart).sign
          (chartAt ModelSpace x) x := by
  have hman := (residue_manifold D.r₁ D.r₂).1
  have : Nonempty D.openPart := ⟨D.left (Classical.arbitrary D.Overlap)⟩
  have : Nonempty D.capPart := ⟨D.right (Classical.arbitrary D.Overlap)⟩
  intro y hy
  rw [SmoothOrientation.restrict_sign _ _ 1 nativeCapOrientation_sign _ (chart_mem_atlas _ _) _
      (mem_chart_source _ _),
    SmoothOrientation.restrict_sign _ _ (-1) (residueOrientation_sign D.r₁ D.r₂) _
      (chart_mem_atlas _ _) _ (mem_chart_source _ _)]
  set T := Glue.transitionLR D.left_openEmbedding D.right with hT
  obtain ⟨q₁, rfl⟩ := hy
  have hTapp : ∀ q, T (D.left q) = D.right q := fun q =>
    Glue.transitionLR_apply (he := D.left_openEmbedding) q
  have hTq : T (D.left q₁) = D.right q₁ := hTapp q₁
  -- the derivative is invertible: the transition has the smooth inverse `transitionRL`
  have hTy : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ T (D.left q₁) :=
    (D.contMDiffOn_transitionLR).contMDiffAt
      (D.left_openEmbedding.isOpen_range.mem_nhds ⟨q₁, rfl⟩)
  have hR : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionRL D.right_openEmbedding D.left) (T (D.left q₁)) := by
    rw [hTq]
    exact (D.contMDiffOn_transitionRL).contMDiffAt
      (D.right_openEmbedding.isOpen_range.mem_nhds ⟨q₁, rfl⟩)
  have hRT : ∀ᶠ z in 𝓝 (D.left q₁), Glue.transitionRL D.right_openEmbedding D.left (T z) = z := by
    filter_upwards [D.left_openEmbedding.isOpen_range.mem_nhds ⟨q₁, rfl⟩] with z hz
    obtain ⟨q, rfl⟩ := hz
    rw [hTapp, Glue.transitionRL_apply]
  have hne := det_ne_zero_of_leftInverse hTy hR hRT (D.left q₁) (T (D.left q₁))
    (mem_chart_source _ _) (mem_chart_source _ _)
  -- the derivative has nonpositive determinant
  set y := D.left q₁ with hy
  have hq := (residueHypotheses D.r₁ D.r₂).isQuotientCoveringMap
  obtain ⟨p₁, hp₁S, hy₁⟩ := D.left_lift q₁
  rw [← hy] at hy₁
  let S : Set (Total 4) := {p | p.1 ∈ horoball (1/2) ∧ D.lo < (ToricCap.horoParam (1/2) p).2.2 ∧
    (ToricCap.horoParam (1/2) p).2.2 < D.hi}
  have hc : Continuous fun p : Total 4 => (ToricCap.horoParam (1/2) p).2.2 :=
    continuous_snd.comp (continuous_snd.comp
      (ToricCap.contMDiff_horoParam (1/2) (by norm_num)).continuous)
  have hS : IsOpen S :=
    (isOpen_horoTotal (1/2)).inter ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))
  let oph := totalChart_isOpenEmbedding.toOpenPartialHomeomorph totalChart
  set w₀ := chartAt ModelSpace y y with hw₀def
  have hw₀ : w₀ ∈ oph.target := by
    have := (chartAt ModelSpace (y : (residueData D.r₁ D.r₂).OpenCenter)).map_source
      (mem_chart_source ModelSpace (y : (residueData D.r₁ D.r₂).OpenCenter))
    change _ ∈ ((CoveringQuotient.localInverse hq _).trans oph).target at this
    rw [OpenPartialHomeomorph.trans_target] at this
    exact this.1
  have hsymm : ∀ w, ((chartAt ModelSpace (y : (residueData D.r₁ D.r₂).OpenCenter)).symm w) =
      (residueData D.r₁ D.r₂).openCenterMk (oph.symm w) := fun w =>
    congrFun (CoveringQuotient.chart_symm (E := ModelSpace) hq _) w
  have hq₀ : (residueData D.r₁ D.r₂).openCenterMk (oph.symm w₀) = y.1 := by
    rw [← hsymm]
    exact (chartAt ModelSpace (y : (residueData D.r₁ D.r₂).OpenCenter)).left_inv
      (mem_chart_source _ _)
  obtain ⟨g, hg'⟩ := hq.apply_eq_iff_mem_orbit.mp (hy₁.symm.trans hq₀.symm)
  have hg : g • oph.symm w₀ = p₁ := hg'
  obtain ⟨m, γ', c, hgc⟩ := totalChart_deck _ g
  set aff := affineChart m ((residueData D.r₁ D.r₂).linRepReal γ') c with haff
  have htot : ∀ w ∈ oph.target, totalChart (oph.symm w) = w := fun w hw => oph.right_inv hw
  have hpt : aff w₀ = totalChart p₁ := by
    rw [← hg, hgc, htot w₀ hw₀]
  -- the cap side at the image point
  obtain ⟨q₁', hl₁, hr₁⟩ := D.overlap_point hp₁S.1 hp₁S.2
  have hyq : D.left q₁' = y := Subtype.ext (hl₁.trans hy₁.symm)
  have hTy' : (T y).1 = torusCap (coordExp (logChart D.collarShift (aff w₀))) := by
    rw [hpt, ← hr₁, ← hyq, hTapp]
  -- the germ of the transition in charts
  have hcont : ContinuousAt (fun w => g • oph.symm w) w₀ :=
    (g : Total 4 ≃ₜ Total 4).continuous.continuousAt.comp (oph.continuousAt_symm hw₀)
  have hgerm : (chartAt ModelSpace (T y) ∘ T ∘ (chartAt ModelSpace y).symm) =ᶠ[𝓝 w₀]
      (chartAt ModelSpace (T y).1 ∘ torusCap) ∘ (coordExp ∘ logChart D.collarShift) ∘ aff := by
    have h3 : (fun w => g • oph.symm w) ⁻¹' S ∈ 𝓝 w₀ :=
      hcont.preimage_mem_nhds (hS.mem_nhds (by rw [hg]; exact hp₁S))
    filter_upwards [(chartAt ModelSpace y).open_target.mem_nhds (mem_chart_target ModelSpace y),
      oph.open_target.mem_nhds hw₀, h3] with w hw1 hw2 hw3
    obtain ⟨q', hl, hr⟩ := D.overlap_point hw3.1 hw3.2
    have hz : (chartAt ModelSpace y).symm w = D.left q' := by
      apply Subtype.ext
      rw [hl]
      have h1 := OpenPartialHomeomorph.subtypeRestr_symm_apply
        (chartAt ModelSpace (y : (residueData D.r₁ D.r₂).OpenCenter)) ⟨y⟩ hw1
      change ((chartAt ModelSpace y).symm w).1 = _ at h1
      rw [h1, hsymm]
      exact (hq.map_smul g).symm
    simp only [Function.comp_apply]
    rw [hz]
    change chartAt ModelSpace (T y).1 (T (D.left q')).1 = _
    rw [hTapp q', hr, hgc, htot w hw2]
  -- differentiability of the three factors
  have hwp : 0 < (totalChart p₁ 0).im := by simpa using p₁.1.im_pos
  have hhp : ToricCap.horoParamChart (1/2) (totalChart p₁) = ToricCap.horoParam (1/2) p₁ :=
    (ToricCap.horoParam_eq _ _).symm
  have hφ : ContDiffAt ℝ ∞ D.collarShift ((ToricCap.horoParamChart (1/2) (totalChart p₁)).2.1,
      (ToricCap.horoParamChart (1/2) (totalChart p₁)).2.2) := by
    refine D.contDiffAt_collarShift ?_
    rw [hhp]
    exact ⟨D.a_lo.trans hp₁S.2.1, hp₁S.2.2.trans D.hi_b⟩
  have hu₁ : coordExp (logChart D.collarShift (totalChart p₁)) ∈ goodTorus := by
    refine coordExp_logChart_mem hwp ?_
    rw [hhp]; linarith [hp₁S.2.2, D.hi_b, D.b_one]
  have hL := (contDiffAt_logChart hwp hφ).differentiableAt (by simp)
  have hE : DifferentiableAt ℝ (coordExp ∘ logChart D.collarShift) (aff w₀) := by
    rw [hpt]
    exact ((coordExp_differentiableAt _).restrictScalars ℝ).comp _ hL
  have hcsrc : torusCap (coordExp (logChart D.collarShift (aff w₀))) ∈
      (chartAt ModelSpace (T y).1).source := by
    rw [← hTy']; exact mem_chart_source _ _
  have hHc : DifferentiableAt ℂ (chartAt ModelSpace (T y).1 ∘ torusCap)
      ((coordExp ∘ logChart D.collarShift) (aff w₀)) := by
    refine torusCap_chart_differentiableAt ?_ _ hcsrc
    change coordExp (logChart D.collarShift (aff w₀)) ∈ goodTorus
    rw [hpt]; exact hu₁
  have hw₀im : 0 < (w₀ 0).im := by
    have : w₀ ∈ Set.range totalChart := by simpa [oph] using hw₀
    rwa [range_totalChart] at this
  have hA : DifferentiableAt ℝ aff w₀ :=
    ((contDiffOn_affineChart m _ c).contDiffAt
      (isOpen_range_totalChart.mem_nhds (by rw [range_totalChart]; exact hw₀im))).differentiableAt
      (by simp)
  have hle : LinearMap.det (fderiv ℝ (chartAt ModelSpace (T y) ∘ T ∘ (chartAt ModelSpace y).symm)
      w₀).toLinearMap ≤ 0 := by
    rw [hgerm.fderiv_eq, fderiv_comp w₀ (hHc.restrictScalars ℝ) (hE.comp w₀ hA),
      fderiv_comp w₀ hE hA, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp]
    have hEx : DifferentiableAt ℝ coordExp (logChart D.collarShift (aff w₀)) :=
      (coordExp_differentiableAt _).restrictScalars ℝ
    have hL' : DifferentiableAt ℝ (logChart D.collarShift) (aff w₀) := by rw [hpt]; exact hL
    rw [fderiv_comp (aff w₀) hEx hL', ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have h1 : 0 ≤ LinearMap.det (fderiv ℝ (chartAt ModelSpace (T y).1 ∘ torusCap)
        (((coordExp ∘ logChart D.collarShift) ∘ aff) w₀)).toLinearMap := det_nonneg_of_complex hHc
    have h2 := det_nonneg_of_complex (coordExp_differentiableAt (logChart D.collarShift (aff w₀)))
    have h3 : LinearMap.det (fderiv ℝ (logChart D.collarShift) (aff w₀)).toLinearMap ≤ 0 := by
      rw [hpt]; exact det_logChart_nonpos hwp hφ
    have hdet1 : 0 ≤ ((residueData D.r₁ D.r₂).linRepReal γ').det := by
      rw [det_linRepReal (residueData D.r₁ D.r₂) A₁_det_eq_one A₂_det_eq_one γ']; norm_num
    have h4 : 0 ≤ LinearMap.det (fderiv ℝ aff w₀).toLinearMap :=
      det_affineChart_nonneg m ((residueData D.r₁ D.r₂).linRepReal γ') c hw₀im hdet1
    have h23 := mul_nonpos_of_nonneg_of_nonpos h2 h3
    exact mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonpos_of_nonneg h23 h4)
  have hlt := lt_of_le_of_ne hle hne
  linarith

/-- With a nonempty overlap the charts of the truncated assembly are the glued charts. -/
private theorem charts_eq (D : AnnularAttachment) [Nonempty D.Overlap] [Nonempty D.openPart]
    [Nonempty D.capPart] :
    D.charts = Glue.chartedSpace (E := ModelSpace) D.left_openEmbedding D.right_openEmbedding := by
  unfold charts Glue.gluingCharts
  rw [dif_pos ‹_›]

/-- The orientation of the truncated assembly: the glued orientation of the open piece (charts of
sign `-1`) and the cap piece (charts of sign `+1`), along the orientation-reversing collar
transition. -/
def orientation (D : AnnularAttachment) : SmoothOrientation.Data ModelSpace D.Space :=
  haveI := D.overlap_nonempty
  haveI : Nonempty D.openPart := Nonempty.map D.left D.overlap_nonempty
  haveI : Nonempty D.capPart := Nonempty.map D.right D.overlap_nonempty
  haveI := (residue_manifold D.r₁ D.r₂).1
  transportData D.charts_eq
    (SmoothOrientation.gluedOrientation D.left_openEmbedding D.right_openEmbedding
      (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
      (SmoothOrientation.restrict nativeCapOrientation D.capPart)
      D.contMDiffOn_transitionLR D.contMDiffOn_transitionRL D.orientation_transition)

/-- Both inclusions preserve the orientation of the truncated assembly. -/
theorem orientation_inclusions (D : AnnularAttachment) :
  SmoothOrientation.Preserving
    (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
    D.orientation (_root_.Glue.inl D.left D.right) ∧
  SmoothOrientation.Preserving (SmoothOrientation.restrict nativeCapOrientation D.capPart)
    D.orientation (_root_.Glue.inr D.left D.right) := by
  have := D.overlap_nonempty
  have : Nonempty D.openPart := Nonempty.map D.left D.overlap_nonempty
  have : Nonempty D.capPart := Nonempty.map D.right D.overlap_nonempty
  have := (residue_manifold D.r₁ D.r₂).1
  have h := SmoothOrientation.gluedOrientation_inclusions D.left_openEmbedding D.right_openEmbedding
      (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
      (SmoothOrientation.restrict nativeCapOrientation D.capPart)
      D.contMDiffOn_transitionLR D.contMDiffOn_transitionRL D.orientation_transition
  exact ⟨transportData_preserving D.charts_eq _ _ _ h.1,
    transportData_preserving D.charts_eq _ _ _ h.2⟩

set_option linter.defProp false in
/-- The overlap of the truncated assembly is nonempty. -/
@[instance_reducible] def overlapNonempty (D : AnnularAttachment) : Nonempty D.Overlap := D.overlap_nonempty

/-- The orientation of the truncated assembly has sign `-1` on the charts from the open piece and
sign `+1` on the charts from the cap piece. -/
theorem orientation_signs (D : AnnularAttachment) :
  letI := overlapNonempty D
  letI : Nonempty D.openPart := Nonempty.map D.left (overlapNonempty D)
  letI : Nonempty D.capPart := Nonempty.map D.right (overlapNonempty D)
  (∀ x z, z ∈ (_root_.Glue.chartL (E := ModelSpace) D.left_openEmbedding D.right_openEmbedding x).source →
    D.orientation.sign (_root_.Glue.chartL (E := ModelSpace) D.left_openEmbedding D.right_openEmbedding x) z = -1) ∧
  ∀ y z, z ∈ (_root_.Glue.chartR (E := ModelSpace) D.left_openEmbedding D.right_openEmbedding y).source →
    D.orientation.sign (_root_.Glue.chartR (E := ModelSpace) D.left_openEmbedding D.right_openEmbedding y) z = 1 := by
  let _ := overlapNonempty D
  let _ : Nonempty D.openPart := Nonempty.map D.left (overlapNonempty D)
  let _ : Nonempty D.capPart := Nonempty.map D.right (overlapNonempty D)
  have := (residue_manifold D.r₁ D.r₂).1
  have h := SmoothOrientation.gluedOrientation_signs D.left_openEmbedding D.right_openEmbedding
      (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
      (SmoothOrientation.restrict nativeCapOrientation D.capPart)
      D.contMDiffOn_transitionLR D.contMDiffOn_transitionRL D.orientation_transition
  refine ⟨fun x z hz => ?_, fun y z hz => ?_⟩
  · change (transportData D.charts_eq _).sign _ z = _
    rw [transportData_sign, h.1 x z hz]
    exact SmoothOrientation.restrict_sign _ _ (-1) (residueOrientation_sign D.r₁ D.r₂) _
      (chart_mem_atlas _ _) _ ((Glue.mem_chartL_source_iff D.left_openEmbedding D.right_openEmbedding x z).mp hz).2
  · change (transportData D.charts_eq _).sign _ z = _
    rw [transportData_sign, h.2 y z hz]
    exact SmoothOrientation.restrict_sign _ _ 1 nativeCapOrientation_sign _
      (chart_mem_atlas _ _) _ ((Glue.mem_chartR_source_iff D.left_openEmbedding D.right_openEmbedding y z).mp hz).2

end AnnularAttachment

end Orientation

/-! ### The gauge moves and the smooth normal form of an attachment -/

section Gauge

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations

namespace AnnularAttachment

/-- Two attachments with the same collar and gluing annuli. -/
def SameWindow (D E : AnnularAttachment) : Prop := D.a=E.a ∧ D.lo=E.lo ∧ D.hi=E.hi ∧ D.b=E.b
/-- On the collar annulus of `D` the lift of `E` agrees with `v` modulo the lattice. -/
def LiftEqualsOn (D E : AnnularAttachment) (v : ℝ × ℝ → Fin 4 → ℝ) : Prop :=
  ∀ s r, r ∈ Set.Ioo D.a D.b → integerLattice.mkQ (E.lift (s,r))=integerLattice.mkQ (v (s,r))
/-- One gauge move: a finite lift change, a shear, a global translation, a change of lift within
the defect class, or a restriction to smaller annuli. -/
def GaugeStep (D E : AnnularAttachment) : Prop :=
  (SameWindow D E ∧ ∃ n₁ n₂ : ℤ, E.r₁=D.r₁+3*n₁ ∧ E.r₂=D.r₂+4*n₂ ∧ LiftEqualsOn D E D.lift) ∨
  (SameWindow D E ∧ ∃ z : ℤ, E.r₁=D.r₁-z ∧ E.r₂=D.r₂+z ∧
    LiftEqualsOn D E (fun p => (realMat (shearMatrix z)).mulVec (D.lift p))) ∨
  (SameWindow D E ∧ E.r₁=D.r₁ ∧ E.r₂=D.r₂ ∧ ∃ h : SmoothTranslationLift,
    ∀ s (r : Collar), (r:ℝ) ∈ Set.Ioo D.a D.b →
      integerLattice.mkQ (E.lift (s,r))=integerLattice.mkQ
        (D.lift (s,r)+h.lift (horoPoint (1/2) (by norm_num) s r))) ∨
  (SameWindow D E ∧ E.r₁=D.r₁ ∧ E.r₂=D.r₂ ∧ E.sigma=D.sigma) ∨
  E.r₁=D.r₁ ∧ E.r₂=D.r₂ ∧ D.a ≤ E.a ∧ E.b ≤ D.b ∧ D.lo < E.lo ∧ E.hi < D.hi ∧
    ∀ s r, r ∈ Set.Ioo E.a E.b → integerLattice.mkQ (E.lift (s,r))=integerLattice.mkQ (D.lift (s,r))
/-- Gauge equivalence: the equivalence relation generated by the gauge moves. -/
def GaugeEquivalent : AnnularAttachment → AnnularAttachment → Prop := Relation.EqvGen GaugeStep
/-- The normal lift `v_ℓ(s, r) = ℓ (s e_γ - s (s - 1)/2 e_δ)`. -/
def normalLift (ell : ℤ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  (ell:ℝ) • (p.1 • (fun i => (eγ i:ℝ)) - (p.1*(p.1-1)/2) • (fun i => (eδ i:ℝ)))
/-- The normal lift is smooth. -/
theorem normalLift_smooth (ell : ℤ) : ContDiff ℝ ∞ (normalLift ell) := by
  unfold normalLift
  fun_prop
/-- The normal lift has the constant defect `ℓ e_γ`. -/
theorem normalLift_equivariant (ell : ℤ) (s r : ℝ) :
  normalLift ell (s+1,r)-M₀ℝ.mulVec (normalLift ell (s,r))=(fun i => ((ell • eγ) i:ℝ)) := by
  rw [M₀ℝ_mulVec]
  funext i
  fin_cases i <;> simp [normalLift, eγ, eδ] <;> ring
/-- The normal form of the residues `(0, 0)` with the normal lift of `ℓ` on the annuli of `D`. -/
def normalForm (D : AnnularAttachment) (ell : ℤ) : AnnularAttachment :=
  { D with
    r₁ := 0
    r₂ := 0
    lift := normalLift ell
    smooth := (normalLift_smooth ell).contDiffOn
    lambda := ell • eγ
    equivariant := fun s r _ => normalLift_equivariant ell s r }
/-- The defect class of the normal form is `(ℓ, 0)`. -/
theorem normalForm_sigma (D : AnnularAttachment) (ell : ℤ) :
  integralCoinvariantCoordinates (D.normalForm ell).sigma=(ell,0) := by
  rw [sigma_coordinates]
  simp [normalForm, eγ]
/-- The points of the cap piece on the stratum of crossing order `k` of the central divisor. -/
def DivisorStratum (D : AnnularAttachment) (k : ℕ) : Set D.Space :=
  {x | ∃ p : D.capPart, CapStratum p.val k ∧ _root_.Glue.inr D.left D.right p=x}
/-- The algebraic marks carried along by the shear `S_z` to the residues `(0, 0)` and by the global
translation `h`. -/
def TransportedMarks (D : AnnularAttachment) (z n₁ n₂ : ℤ) (h : SmoothTranslationLift) : Prop :=
  D.r₁-z=3*n₁ ∧ D.r₂+z=4*n₂ ∧ boundaryClass h=(0,-D.lambda 1) ∧
  (∀ x, γ ((shearMatrix z).mulVec x)=γ x) ∧
  (∀ x y, latticeForm ((shearMatrix z).mulVec x) ((shearMatrix z).mulVec y)=latticeForm x y) ∧
  (∀ i, (shearMatrix z).mulVec (directedEdges i)=directedEdges i) ∧
  (shearMatrix z).mulVec (fillingVector 0 D.r₁)=fillingVector 0 0 + (3*n₁) • deltaVector ∧
  (shearMatrix z).mulVec (fillingVector 1 D.r₂)=fillingVector 1 0 + (4*n₂) • deltaVector ∧
  (translationHomeo (h.cocycle a₁) * (residueData 0 0).liftHomeo₁)^3=translationHomeo (fillingVector 0 0) ∧
  (translationHomeo (h.cocycle a₂) * (residueData 0 0).liftHomeo₂)^4=translationHomeo (fillingVector 1 0)

/-- Two continuous families congruent modulo the lattice have the same first defect coordinate. -/
private theorem first_defect_eq {u w : ℝ → Fin 4 → ℝ} (hu : Continuous u) (hw : Continuous w)
    (huw : ∀ s, integerLattice.mkQ (u s) = integerLattice.mkQ (w s)) :
    u 1 0 - u 0 0 = w 1 0 - w 0 0 := by
  have hk := lattice_const (fun s => u s - w s) (hu.sub hw)
    (fun s => (Submodule.Quotient.eq _).mp (huw s)) 1 0
  have h0 := congrFun hk 0
  simp only [Pi.sub_apply] at h0
  linarith

/-- The first defect coordinate of an attachment from its lift on one horocycle. -/
private theorem lambda_zero_eq (D : AnnularAttachment) {r : ℝ} (hr : r ∈ Set.Ioo D.a D.b) :
    (D.lambda 0 : ℝ) = D.lift (1, r) 0 - D.lift (0, r) 0 := by
  have h := congrFun (D.equivariant 0 r hr) 0
  rw [M₀ℝ_mulVec, zero_add] at h
  simpa using h.symm

/-- The shear fixes the first coordinate. -/
private theorem shear_zero (z : ℤ) (x : Fin 4 → ℝ) :
    (realMat (shearMatrix z)).mulVec x 0 = x 0 := by
  rw [realMat_shear_mulVec]; rfl

/-- The cusp loop moves the horocycle parameter by one. -/
private theorem horoPoint_one (s : ℝ) (r : Collar) :
    horoPoint (1/2) (by norm_num) (s + 1) r = a₀ • horoPoint (1/2) (by norm_num) s r := by
  have h := horoPoint_add_int (1/2) (by norm_num) s 1 r
  rw [Int.cast_one, zpow_one] at h
  exact h

/-- A global translation has vanishing first boundary coordinate. -/
private theorem cocycle_a₀_zero (h : SmoothTranslationLift) : h.cocycle a₀ 0 = 0 := by
  have : boundaryClass h ∈ Set.range boundaryClass := ⟨h, rfl⟩
  rw [global_boundary_image] at this
  exact this

theorem gauge_step_preserves_first (D E : AnnularAttachment) (h : GaugeStep D E) : D.lambda 0=E.lambda 0 := by
  have hElo : E.lo ∈ Set.Ioo E.a E.b := ⟨E.a_lo, E.lo_hi.trans E.hi_b⟩
  have hc : ∀ (F : AnnularAttachment) {r : ℝ}, r ∈ Set.Ioo F.a F.b →
      Continuous fun s : ℝ => F.lift (s, r) :=
    fun F _ hr => F.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨Set.mem_univ _, hr⟩
  -- the defect from the lift on the horocycle `r = E.lo`
  have key : (∃ w : ℝ → Fin 4 → ℝ, Continuous w ∧
      (∀ s, integerLattice.mkQ (E.lift (s, E.lo)) = integerLattice.mkQ (w s)) ∧
      w 1 0 - w 0 0 = D.lambda 0) → D.lambda 0 = E.lambda 0 := by
    rintro ⟨w, hw, hEw, hw0⟩
    have := first_defect_eq (hc E hElo) hw hEw
    rw [← lambda_zero_eq E hElo, hw0] at this
    exact_mod_cast this.symm
  rcases h with ⟨⟨ha, hlo, hhi, hb⟩, n₁, n₂, -, -, hl⟩ | ⟨⟨ha, hlo, hhi, hb⟩, z, -, -, hl⟩ |
    ⟨⟨ha, hlo, hhi, hb⟩, -, -, k, hl⟩ | ⟨⟨ha, hlo, hhi, hb⟩, -, -, hs⟩ |
    ⟨-, -, ha, hb, hlo, -, hl⟩
  · have hr : E.lo ∈ Set.Ioo D.a D.b := by rw [ha, hb]; exact hElo
    exact key ⟨fun s => D.lift (s, E.lo), hc D hr, fun s => hl s _ hr, by
      rw [lambda_zero_eq D hr]⟩
  · have hr : E.lo ∈ Set.Ioo D.a D.b := by rw [ha, hb]; exact hElo
    exact key ⟨fun s => (realMat (shearMatrix z)).mulVec (D.lift (s, E.lo)),
      ((Matrix.mulVecLin (realMat (shearMatrix z))).continuous_of_finiteDimensional).comp (hc D hr),
      fun s => hl s _ hr, by dsimp only; rw [shear_zero, shear_zero, lambda_zero_eq D hr]⟩
  · apply key
    have hr : E.lo ∈ Set.Ioo D.a D.b := by rw [ha, hb]; exact hElo
    have hr1 : E.lo ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨E.a_pos.trans E.a_lo, E.lo_hi.trans (E.hi_b.trans E.b_one)⟩
    refine ⟨fun s => D.lift (s, E.lo) + k.lift (horoPoint (1/2) (by norm_num) s ⟨E.lo, hr1⟩),
      (hc D hr).add (k.smooth.continuous.comp
        (Continuous.horoPoint (1/2) (by norm_num) continuous_id continuous_const)),
      fun s => hl s ⟨E.lo, hr1⟩ hr, ?_⟩
    have he := congrFun (k.equivariant a₀ (horoPoint (1/2) (by norm_num) 0 ⟨E.lo, hr1⟩)) 0
    rw [homologyRep_a₀, ← horoPoint_one, zero_add] at he
    have hM : (realMat M₀).mulVec (k.lift (horoPoint (1/2) (by norm_num) 0 ⟨E.lo, hr1⟩)) 0 =
        k.lift (horoPoint (1/2) (by norm_num) 0 ⟨E.lo, hr1⟩) 0 := by
      have := M₀ℝ_mulVec (k.lift (horoPoint (1/2) (by norm_num) 0 ⟨E.lo, hr1⟩))
      exact congrFun this 0
    simp only [Pi.add_apply]
    rw [he, Pi.add_apply, hM, cocycle_a₀_zero, lambda_zero_eq D hr]
    push_cast; ring
  · have h1 := congrArg Prod.fst (congrArg integralCoinvariantCoordinates hs)
    rw [sigma_coordinates, sigma_coordinates] at h1
    exact h1.symm
  · have hr : E.lo ∈ Set.Ioo D.a D.b := ⟨lt_of_le_of_lt ha hElo.1, lt_of_lt_of_le hElo.2 hb⟩
    exact key ⟨fun s => D.lift (s, E.lo), hc D hr, fun s => hl s _ hElo, by
      rw [lambda_zero_eq D hr]⟩


/-- The shear commutes with the cusp monodromy. -/
private theorem shear_monodromy (z : ℤ) (y : Fin 4 → ℝ) :
    M₀ℝ.mulVec ((realMat (shearMatrix z)).mulVec y) =
      (realMat (shearMatrix z)).mulVec (M₀ℝ.mulVec y) := by
  rw [M₀ℝ_mulVec, M₀ℝ_mulVec, realMat_shear_mulVec, realMat_shear_mulVec]
  funext i
  fin_cases i <;> simp
  ring

/-- The shear of a constant-defect family has the sheared defect. -/
private theorem shear_defect (z : ℤ) (v : ℝ × ℝ → Fin 4 → ℝ) (lambda : Λ) {s r : ℝ}
    (hv : v (s+1,r)-M₀ℝ.mulVec (v (s,r))=(fun i => (lambda i:ℝ))) :
    (realMat (shearMatrix z)).mulVec (v (s+1,r)) -
        M₀ℝ.mulVec ((realMat (shearMatrix z)).mulVec (v (s,r))) =
      (fun i => (((shearMatrix z).mulVec lambda) i:ℝ)) := by
  rw [shear_monodromy, ← Matrix.mulVec_sub, hv]
  exact realMat_mulVec_realVec _ _

/-- The difference of the normal lift and the sheared lift is realized on the gluing annulus by a
global translation of boundary class `(0, -λ₁)`, up to a constant integral vector. -/
private theorem normal_translation (D : AnnularAttachment) :
    ∃ h : SmoothTranslationLift, boundaryClass h = (0, -D.lambda 1) ∧ ∃ u : Λ, ∃ J : Set ℝ,
      IsOpen J ∧ Set.Icc D.lo D.hi ⊆ J ∧ J ⊆ Set.Ioo D.a D.b ∧
      ∀ (s : ℝ) (r : Collar), (r:ℝ) ∈ J →
        h.lift (horoPoint (1/2) (by norm_num) s r) = normalLift (D.lambda 0) (s, r) -
          (realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec (D.lift (s, r)) + fun i => (u i : ℝ) := by
  set z := 4*D.r₁+3*D.r₂
  set lam : Λ := D.lambda 0 • eγ - (shearMatrix z).mulVec D.lambda with hlam
  have hws : ContDiffOn ℝ ∞ (fun p => normalLift (D.lambda 0) p -
      (realMat (shearMatrix z)).mulVec (D.lift p)) (Set.univ ×ˢ Set.Ioo D.a D.b) :=
    (normalLift_smooth _).contDiffOn.sub
      ((LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (realMat (shearMatrix z)))).contDiff.comp_contDiffOn D.smooth)
  have hw : ∀ s r, r ∈ Set.Ioo D.a D.b →
      (normalLift (D.lambda 0) (s+1,r) - (realMat (shearMatrix z)).mulVec (D.lift (s+1,r))) -
        M₀ℝ.mulVec (normalLift (D.lambda 0) (s,r) -
          (realMat (shearMatrix z)).mulVec (D.lift (s,r))) =
        (fun i => (lam i:ℝ)) := by
    intro s r hr
    have h1 := normalLift_equivariant (D.lambda 0) s r
    have h2 := shear_defect z D.lift D.lambda (D.equivariant s r hr)
    rw [Matrix.mulVec_sub]
    funext i
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    simp only [Pi.sub_apply] at e1 e2 ⊢
    rw [hlam, Pi.sub_apply, Int.cast_sub]
    linarith
  have hl0 : lam 0 = 0 := by simp [hlam, shearMatrix_mulVec, eγ]
  obtain ⟨h, hh, u, J, hJ, hJ1, hJ2, hlift⟩ := second_coordinate_lift D.a D.lo D.hi D.b D.a_pos
    D.a_lo D.lo_hi D.hi_b D.b_one _ lam hws hw hl0
  refine ⟨h, ?_, u, J, hJ, hJ1, hJ2, hlift⟩
  rw [hh]
  congr 1
  simp [hlam, shearMatrix_mulVec, eγ]


/-- The attachment with the collar annulus shrunk to the gluing annulus `lo < r < hi` and the gluing
annulus to its middle third. -/
private def shrink (D : AnnularAttachment) : AnnularAttachment :=
  { D with
    a := D.lo
    lo := (2*D.lo+D.hi)/3
    hi := (D.lo+2*D.hi)/3
    b := D.hi
    a_pos := D.a_pos.trans D.a_lo
    a_lo := by linarith [D.lo_hi]
    lo_hi := by linarith [D.lo_hi]
    hi_b := by linarith [D.lo_hi]
    b_one := D.hi_b.trans D.b_one
    smooth := D.smooth.mono (Set.prod_mono subset_rfl (Set.Ioo_subset_Ioo D.a_lo.le D.hi_b.le))
    equivariant := fun s r hr => D.equivariant s r ⟨D.a_lo.trans hr.1, hr.2.trans D.hi_b⟩ }

/-- The sheared attachment of the residues `(r₁ - z, r₂ + z)` with lift `S_z v`. -/
private def shearAttachment (D : AnnularAttachment) (z : ℤ) : AnnularAttachment :=
  { D with
    r₁ := D.r₁ - z
    r₂ := D.r₂ + z
    lift := fun p => (realMat (shearMatrix z)).mulVec (D.lift p)
    smooth := (LinearMap.toContinuousLinearMap
      (Matrix.mulVecLin (realMat (shearMatrix z)))).contDiff.comp_contDiffOn D.smooth
    lambda := (shearMatrix z).mulVec D.lambda
    equivariant := fun s r hr => shear_defect z D.lift D.lambda (D.equivariant s r hr) }

/-- The same lift read with the residues `(0, 0)`. -/
private def zeroResidues (D : AnnularAttachment) : AnnularAttachment :=
  { D with r₁ := 0, r₂ := 0 }

/-- Every attachment is gauge equivalent to its normal form: restrict, shear by `z = 4 r₁ + 3 r₂`,
change the lift to the residues `(0, 0)`, translate globally to the normal lift, and return to the
annuli of `D`. -/
private theorem gauge_normal (D : AnnularAttachment) :
    GaugeEquivalent D (D.normalForm (D.lambda 0)) := by
  obtain ⟨h, -, u, J, -, hJ, -, hlift⟩ := normal_translation D
  have hm1 : D.lo < (2*D.lo+D.hi)/3 := by linarith [D.lo_hi]
  have hm2 : (D.lo+2*D.hi)/3 < D.hi := by linarith [D.lo_hi]
  have s1 : GaugeStep D (shrink D) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, D.a_lo.le, D.hi_b.le, hm1, hm2, fun _ _ _ => rfl⟩)))
  have s2 : GaugeStep (shrink D) (shearAttachment (shrink D) (4*D.r₁+3*D.r₂)) :=
    Or.inr (Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩, 4*D.r₁+3*D.r₂, rfl, rfl, fun _ _ _ => rfl⟩)
  have s3 : GaugeStep (zeroResidues (shearAttachment (shrink D) (4*D.r₁+3*D.r₂)))
      (shearAttachment (shrink D) (4*D.r₁+3*D.r₂)) :=
    Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩, -(D.r₁+D.r₂), D.r₁+D.r₂,
      show D.r₁ - (4*D.r₁+3*D.r₂) = 0 + 3*(-(D.r₁+D.r₂)) by ring,
      show D.r₂ + (4*D.r₁+3*D.r₂) = 0 + 4*(D.r₁+D.r₂) by ring, fun _ _ _ => rfl⟩
  have s4 : GaugeStep (zeroResidues (shearAttachment (shrink D) (4*D.r₁+3*D.r₂)))
      ((shrink D).normalForm (D.lambda 0)) := by
    refine Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, h, fun s r hr => ?_⟩))
    have hrJ : (r:ℝ) ∈ J := hJ ⟨hr.1.le, hr.2.le⟩
    change integerLattice.mkQ (normalLift (D.lambda 0) (s, r)) = integerLattice.mkQ
      ((realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec (D.lift (s, r)) +
        h.lift (horoPoint (1/2) (by norm_num) s r))
    have hu0 : integerLattice.mkQ (fun i => (u i : ℝ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((mem_integerLattice _).mpr ⟨u, fun _ => rfl⟩)
    rw [hlift s r hrJ, ← add_assoc, add_sub_cancel, map_add, hu0, add_zero]
  have s5 : GaugeStep (D.normalForm (D.lambda 0)) ((shrink D).normalForm (D.lambda 0)) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, D.a_lo.le, D.hi_b.le, hm1, hm2, fun _ _ _ => rfl⟩)))
  exact ((((Relation.EqvGen.rel _ _ s1).trans _ _ _ (Relation.EqvGen.rel _ _ s2)).trans _ _ _
    (Relation.EqvGen.rel _ _ s3).symm).trans _ _ _ (Relation.EqvGen.rel _ _ s4)).trans _ _ _
    (Relation.EqvGen.rel _ _ s5).symm


/-! ### The normalizing comparison of the pieces -/

private theorem shearNormal_conj (r₁ r₂ : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData r₁ r₂).DeckGroup) :
    totalLinear (shearMatrix (4*r₁+3*r₂)) (shearMatrix (-(4*r₁+3*r₂)))
      (shearMatrix_mul_neg _) (shearMatrix_neg_mul _) * g *
      (totalLinear (shearMatrix (4*r₁+3*r₂)) (shearMatrix (-(4*r₁+3*r₂)))
        (shearMatrix_mul_neg _) (shearMatrix_neg_mul _))⁻¹ ∈ (residueData 0 0).DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (native_shear _ 0 0 0).2.1 (native_shear _ 0 0 0).2.2.1
    ((-(r₁+r₂)) • deltaVector) ((r₁+r₂) • deltaVector)
    (by
      refine ((shear_fillings _ r₁ r₂).1).trans ?_
      rw [show r₁ - (4*r₁+3*r₂) = 0 + ((3:ℕ):ℤ) * (-(r₁+r₂)) by push_cast; ring,
        fillingVector_add_mul]
      rfl)
    (by
      refine ((shear_fillings _ r₁ r₂).2).trans ?_
      rw [show r₂ + (4*r₁+3*r₂) = 0 + ((4:ℕ):ℤ) * (r₁+r₂) by push_cast; ring,
        fillingVector_add_mul]
      rfl) hg

private theorem shearNormal_conj_symm (r₁ r₂ : ℤ) {g : Total 4 ≃ₜ Total 4}
    (hg : g ∈ (residueData 0 0).DeckGroup) :
    totalLinear (shearMatrix (-(4*r₁+3*r₂))) (shearMatrix (4*r₁+3*r₂))
      (shearMatrix_neg_mul _) (shearMatrix_mul_neg _) * g *
      (totalLinear (shearMatrix (-(4*r₁+3*r₂))) (shearMatrix (4*r₁+3*r₂))
        (shearMatrix_neg_mul _) (shearMatrix_mul_neg _))⁻¹ ∈ (residueData r₁ r₂).DeckGroup :=
  conj_mem_deckGroup _ _ _ _ (native_shear _ 0 0 0).2.1 (native_shear _ 0 0 0).2.2.1
    ((r₁+r₂) • deltaVector) ((-(r₁+r₂)) • deltaVector)
    (by
      refine ((shear_fillings _ 0 0).1).trans ?_
      rw [show (0:ℤ) - -(4*r₁+3*r₂) = r₁ + ((3:ℕ):ℤ) * (r₁+r₂) by push_cast; ring,
        fillingVector_add_mul]
      rfl)
    (by
      refine ((shear_fillings _ 0 0).2).trans ?_
      rw [show (0:ℤ) + -(4*r₁+3*r₂) = r₂ + ((4:ℕ):ℤ) * (-(r₁+r₂)) by push_cast; ring,
        fillingVector_add_mul]
      rfl) hg

/-- The shear `[b, x] ↦ [b, S_z x]`, `z = 4 r₁ + 3 r₂`, onto the open center of the residues
`(0, 0)`. -/
private def shearNormal (r₁ r₂ : ℤ) :
    (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
      (residueData 0 0).OpenCenter :=
  { toEquiv := (openHomeo (residueData r₁ r₂) (residueData 0 0) (shearMatrix (4*r₁+3*r₂))
      (shearMatrix (-(4*r₁+3*r₂))) (shearMatrix_mul_neg _) (shearMatrix_neg_mul _)
      (fun _ hg => shearNormal_conj r₁ r₂ hg) (fun _ hg => shearNormal_conj_symm r₁ r₂ hg)).toEquiv
    contMDiff_toFun := contMDiff_openMap (residueHypotheses r₁ r₂).isQuotientCoveringMap
      (residueHypotheses 0 0).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => shearNormal_conj r₁ r₂ hg)
    contMDiff_invFun := contMDiff_openMap (residueHypotheses 0 0).isQuotientCoveringMap
      (residueHypotheses r₁ r₂).isQuotientCoveringMap (residue_deck_smooth _ _) _ _ _ _
      (fun _ hg => shearNormal_conj_symm r₁ r₂ hg) }

/-- The normalizing open comparison `[b, x] ↦ [b, S_z x + h(b)]`. -/
private def normalOpen (r₁ r₂ : ℤ) (h : SmoothTranslationLift) :
    (residueData r₁ r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
      (residueData 0 0).OpenCenter :=
  (shearNormal r₁ r₂).trans (globalTranslation 0 0 h)

private theorem normalOpen_point (r₁ r₂ : ℤ) (h : SmoothTranslationLift) (b : UpperHalfPlane)
    (x : Fin 4 → ℝ) :
    normalOpen r₁ r₂ h ((residueData r₁ r₂).openCenterMk (b, x)) =
      (residueData 0 0).openCenterMk (b, (realMat (shearMatrix (4*r₁+3*r₂))).mulVec x + h.lift b) :=
  rfl

private theorem normalOpen_symm_point (r₁ r₂ : ℤ) (h : SmoothTranslationLift) (b : UpperHalfPlane)
    (y : Fin 4 → ℝ) :
    ∃ x, (normalOpen r₁ r₂ h).symm ((residueData 0 0).openCenterMk (b, y)) =
      (residueData r₁ r₂).openCenterMk (b, x) :=
  ⟨_, rfl⟩

private theorem normalOpen_base (r₁ r₂ : ℤ) (h : SmoothTranslationLift)
    (y : (residueData r₁ r₂).OpenCenter) :
    (residueData 0 0).baseProjection (normalOpen r₁ r₂ h y) =
      (residueData r₁ r₂).baseProjection y := by
  obtain ⟨⟨b, x⟩, rfl⟩ := Quotient.mk_surjective y
  change (residueData 0 0).baseProjection
      (normalOpen r₁ r₂ h ((residueData r₁ r₂).openCenterMk (b, x))) =
    (residueData r₁ r₂).baseProjection ((residueData r₁ r₂).openCenterMk (b, x))
  rw [normalOpen_point, LatticeData.baseProjection_mk, LatticeData.baseProjection_mk]

/-- A point of an open center lies on the end `r ≤ c` exactly when it is the class of a point of a
horocycle of radius `≤ c`. -/
private theorem mem_end_iff (r₁ r₂ : ℤ) (c : ℝ) (y : (residueData r₁ r₂).OpenCenter) :
    y ∈ residueEnd r₁ r₂ '' {q | (q.2:ℝ) ≤ c} ↔ ∃ (s : ℝ) (r : Collar) (x : Fin 4 → ℝ),
      (r:ℝ) ≤ c ∧ y = (residueData r₁ r₂).openCenterMk (horoPoint (1/2) (by norm_num) s r, x) := by
  constructor
  · rintro ⟨⟨w, r⟩, hr, rfl⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift r₁ r₂) w
    exact ⟨s, r, x, hr, residueEnd_point r₁ r₂ x s r⟩
  · rintro ⟨s, r, x, hr, rfl⟩
    exact ⟨(nativeData.point _ (integerLattice.mkQ x) s, r), hr, residueEnd_point r₁ r₂ x s r⟩

/-- The normalizing comparison respects the ends. -/
private theorem normalOpen_end (r₁ r₂ : ℤ) (h : SmoothTranslationLift) (c : ℝ)
    (y : (residueData r₁ r₂).OpenCenter) :
    normalOpen r₁ r₂ h y ∈ residueEnd 0 0 '' {q | (q.2:ℝ) ≤ c} ↔
      y ∈ residueEnd r₁ r₂ '' {q | (q.2:ℝ) ≤ c} := by
  rw [mem_end_iff, mem_end_iff]
  constructor
  · rintro ⟨s, r, x, hr, hx⟩
    obtain ⟨x', hx'⟩ := normalOpen_symm_point r₁ r₂ h (horoPoint (1/2) (by norm_num) s r) x
    refine ⟨s, r, x', hr, ?_⟩
    rw [← hx', ← hx, Diffeomorph.symm_apply_apply]
  · rintro ⟨s, r, x, hr, rfl⟩
    exact ⟨s, r, _, hr, normalOpen_point r₁ r₂ h _ x⟩

/-- The residues `(r₁ - z, r₂ + z)`, `z = 4 r₁ + 3 r₂`, have the cusp shift of `(0, 0)`. -/
private theorem residueCuspShift_normal (r₁ r₂ : ℤ) :
    residueCuspShift (r₁ - (4*r₁+3*r₂)) (r₂ + (4*r₁+3*r₂)) = residueCuspShift 0 0 := by
  rw [(residue_cusp_shift_formula _ _).1, (residue_cusp_shift_formula _ _).1]
  congr 2
  push_cast; ring

private theorem normalBoundary_mem (r₁ r₂ : ℤ) :
    (shearIntertwiner (4*r₁+3*r₂)).realMap (residueCuspShift r₁ r₂) + 0 -
      nativeData.monodromy 0 - residueCuspShift 0 0 ∈ nativeData.lattice := by
  convert zero_mem nativeData.lattice using 1
  rw [map_zero, add_zero, sub_zero, ← residueCuspShift_normal r₁ r₂, residue_cusp_shift_shear]
  exact sub_self _

/-- The boundary identification `[x, s] ↦ [S_z x, s]` with the boundary of the residues `(0, 0)`. -/
private def normalBoundary (r₁ r₂ : ℤ) : ResidueBoundary r₁ r₂ ≃ₜ ResidueBoundary 0 0 :=
  (shearIntertwiner (4*r₁+3*r₂)).affineConjugacy (residueCuspShift r₁ r₂) (residueCuspShift 0 0) 0
    (normalBoundary_mem r₁ r₂)

private theorem normalBoundary_point (r₁ r₂ : ℤ) (x : Fin 4 → ℝ) (s : ℝ) :
    normalBoundary r₁ r₂ (nativeData.point (residueCuspShift r₁ r₂) (integerLattice.mkQ x) s) =
      nativeData.point (residueCuspShift 0 0)
        (integerLattice.mkQ ((realMat (shearMatrix (4*r₁+3*r₂))).mulVec x)) s := by
  rw [normalBoundary, MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk,
    MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk, map_zero, add_zero]
  rfl


/-- A diffeomorphism carrying an open subset onto an open subset restricts to a diffeomorphism of
the subsets. -/
private def restrictDiffeo {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (h : ∀ x, Φ x ∈ V ↔ x ∈ U) :
    U ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ V where
  toFun x := ⟨Φ x, (h x).mpr x.2⟩
  invFun y := ⟨Φ.symm y, (h _).mp (by rw [Φ.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).mp (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (Φ.symm.contMDiff.comp contMDiff_subtype_val)

private theorem restrictDiffeo_val {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (h : ∀ x, Φ x ∈ V ↔ x ∈ U) (x : U) :
    (restrictDiffeo Φ U V h x : M') = Φ x := rfl

private theorem restrictDiffeo_symm_val {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (h : ∀ x, Φ x ∈ V ↔ x ∈ U) (y : V) :
    ((restrictDiffeo Φ U V h).symm y : M) = Φ.symm y := rfl

private theorem left_val (D : AnnularAttachment) (q : D.Overlap) :
    (D.left q : (residueData D.r₁ D.r₂).OpenCenter) = D.translatedEnd q := rfl

private theorem right_val (D : AnnularAttachment) (q : D.Overlap) :
    (D.right q : ToricCap.Cap) = residueCollar D.r₁ D.r₂ q.1 := rfl

/-- At a point where `g` preserves orientations, `f` preserves orientations as soon as `g ∘ f`
does. -/
private theorem preserving_of_comp_left {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] [IsManifold (𝓘(ℝ,E)) ∞ Z]
    (oX : SmoothOrientation.Data E X) (oY : SmoothOrientation.Data E Y)
    (oZ : SmoothOrientation.Data E Z) {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (hg : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g (f x))
    (hgx : 0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ g ∘ (chartAt E (f x)).symm)
        (chartAt E (f x) (f x))).toLinearMap * oY.sign (chartAt E (f x)) (f x))
    (hgf : 0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ (g ∘ f) ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) :
    0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x := by
  set c := chartAt E x
  set d := chartAt E (f x)
  set k := chartAt E (g (f x))
  have hx : x ∈ c.source := mem_chart_source E x
  have hy : f x ∈ d.source := mem_chart_source E (f x)
  have hz : g (f x) ∈ k.source := mem_chart_source E (g (f x))
  have hF : DifferentiableAt ℝ (d ∘ f ∘ c.symm) (c x) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) hf x (f x) hx hy).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (k ∘ g ∘ d.symm) (d (f x)) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) hg (f x) (g (f x)) hy hz).differentiableAt
      (by simp)
  have hpt : (d ∘ f ∘ c.symm) (c x) = d (f x) := by simp only [Function.comp_apply, c.left_inv hx]
  have hcs : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have hfc : ContinuousAt (f ∘ c.symm) (c x) := by
    refine ContinuousAt.comp ?_ hcs
    rw [c.left_inv hx]
    exact hf.continuousAt
  have hnear : (f ∘ c.symm) ⁻¹' d.source ∈ 𝓝 (c x) := by
    apply hfc.preimage_mem_nhds
    simp only [Function.comp_apply, c.left_inv hx]
    exact d.open_source.mem_nhds hy
  have heq : (k ∘ (g ∘ f) ∘ c.symm) =ᶠ[𝓝 (c x)] (k ∘ g ∘ d.symm) ∘ (d ∘ f ∘ c.symm) := by
    filter_upwards [hnear] with w hw
    simp only [mem_preimage, Function.comp_apply] at hw ⊢
    rw [d.left_inv hw]
  have hG' : DifferentiableAt ℝ (k ∘ g ∘ d.symm) ((d ∘ f ∘ c.symm) (c x)) := by rw [hpt]; exact hG
  have hder : fderiv ℝ (k ∘ (g ∘ f) ∘ c.symm) (c x) =
      (fderiv ℝ (k ∘ g ∘ d.symm) (d (f x))).comp (fderiv ℝ (d ∘ f ∘ c.symm) (c x)) := by
    rw [heq.fderiv_eq, fderiv_comp (c x) hG' hF, hpt]
  rw [hder, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hgf
  have hu := oY.unit d (chart_mem_atlas E (f x)) (f x) hy
  set a := LinearMap.det (fderiv ℝ (k ∘ g ∘ d.symm) (d (f x))).toLinearMap
  set b := LinearMap.det (fderiv ℝ (d ∘ f ∘ c.symm) (c x)).toLinearMap
  set sZ := oZ.sign k (g (f x))
  set sY := oY.sign d (f x)
  set sX := oX.sign c x
  have hprod : (sZ * a * sY) * (sY * b * sX) = sZ * (a * b) * sX := by
    linear_combination (sZ * a * b * sX) * hu
  rw [← hprod] at hgf
  exact (pos_iff_pos_of_mul_pos hgf).mp hgx

/-- The composition of maps preserving orientations at matching points. -/
private theorem preserving_comp_at {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] [IsManifold (𝓘(ℝ,E)) ∞ Z]
    (oX : SmoothOrientation.Data E X) (oY : SmoothOrientation.Data E Y)
    (oZ : SmoothOrientation.Data E Z) {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (hg : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g (f x))
    (hfx : 0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x)
    (hgx : 0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ g ∘ (chartAt E (f x)).symm)
        (chartAt E (f x) (f x))).toLinearMap * oY.sign (chartAt E (f x)) (f x)) :
    0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ (g ∘ f) ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x :=
  (SmoothOrientation.preserving_comp_iff_at oX oY oZ hf hg hfx).mp hgx


/-- A point of the end `r ≤ c` has a base point some translate of which lies in the closed horoball
`B̄_{1/(2c)}`. -/
private theorem end_base (r₁ r₂ : ℤ) {c : ℝ} {b : UpperHalfPlane} {x : Fin 4 → ℝ}
    (h : (residueData r₁ r₂).openCenterMk (b, x) ∈ residueEnd r₁ r₂ '' {q | (q.2:ℝ) ≤ c}) :
    b ∈ ⋃ γ : Γ, baseAction γ ⁻¹' closedHoroball ((1/2)/c) := by
  obtain ⟨s, r, y, hr, he⟩ := (mem_end_iff r₁ r₂ c _).mp h
  obtain ⟨g, hg⟩ := (residueHypotheses r₁ r₂).isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp he
  obtain ⟨γ', c', hgc⟩ := (residueData r₁ r₂).deckGroup_le_affineLift g.2
  have hb : baseAction γ' (horoPoint (1/2) (by norm_num) s r) = b := by
    have hg' : (g : Total 4 ≃ₜ Total 4) (horoPoint (1/2) (by norm_num) s r, y) = (b, x) := hg
    have := congrArg Prod.fst hg'
    rw [hgc.1] at this
    exact this
  refine Set.mem_iUnion.mpr ⟨γ'⁻¹, ?_⟩
  rw [Set.mem_preimage, ← hb]
  have hinv : baseAction γ'⁻¹ (baseAction γ' (horoPoint (1/2) (by norm_num) s r)) =
      horoPoint (1/2) (by norm_num) s r := by
    have := baseAction_mul_inv_apply γ'⁻¹ (horoPoint (1/2) (by norm_num) s r)
    rwa [inv_inv] at this
  rw [hinv, mem_closedHoroball_iff, im_cuspCoord_horoPoint]
  exact div_le_div_of_nonneg_left (by norm_num) r.2.1 hr

/-- A nontrivial element of finite order of `Γ` fixes no point of the horoball `B_{1/2}`, so no
point fixed by a conjugate of `a₁` or `a₂` has a translate in `B̄_H`, `H > 1/2`. -/
private theorem fixed_not_mem {H : ℝ} (hH : 1/2 < H) {b : UpperHalfPlane}
    (hb : ∃ g : Γ, a₁ • (g • b) = g • b ∨ a₂ • (g • b) = g • b) :
    b ∉ ⋃ γ : Γ, baseAction γ ⁻¹' closedHoroball H := by
  intro hmem
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨g, hg⟩ := hb
  have hP := horoballPreciselyInvariant (R := 1/2) le_rfl
  have hp : baseAction γ b ∈ horoball (1/2) := lt_of_lt_of_le hH hγ
  have key : ∀ (e : Γ) (n : ℕ), 0 < n → e ^ n = 1 → e • (g • b) = g • b → e = 1 := by
    intro e n hn hen hfix
    set t := γ * g⁻¹
    have hfp : baseAction (t * e * t⁻¹) (baseAction γ b) = baseAction γ b := by
      rw [← Γ_smul_def, ← Γ_smul_def, mul_smul, mul_smul, show t⁻¹ • γ • b = g • b by
        rw [smul_smul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one], hfix, smul_smul,
        mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hP _ _ hp (by rw [hfp]; exact hp))
    have hpow : a₀ ^ (k * n) = 1 := by
      rw [zpow_mul, hk, zpow_natCast, conj_pow, hen, mul_one, mul_inv_cancel]
    have hre := re_cuspCoord_a₀_zpow (k * n) (baseAction γ b)
    rw [hpow, map_one] at hre
    have hk0 : k = 0 := by
      have h1 : ((k * n : ℤ) : ℝ) = 0 := by
        change (cuspCoord (baseAction γ b)).re = _ at hre
        linarith
      have h2 : (k * n : ℤ) = 0 := by exact_mod_cast h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hn.ne')
    rw [hk0, zpow_zero] at hk
    have : e = t⁻¹ * (t * e * t⁻¹) * t := by group
    rw [this, ← hk]
    group
  rcases hg with hg | hg
  · have h1 := key a₁ 3 (by norm_num) a₁_pow_three hg
    have := congrArg (fun g => (homologyRep g : M4)) h1
    simp only [homologyRep_a₁, A₁gl_val, map_one, Units.val_one] at this
    exact absurd this (by decide)
  · have h1 := key a₂ 4 (by norm_num) a₂_pow_four hg
    have := congrArg (fun g => (homologyRep g : M4)) h1
    simp only [homologyRep_a₂, A₂gl_val, map_one, Units.val_one] at this
    exact absurd this (by decide)


/-- The normalizing open comparison into the open center of the normal form. -/
private def normalOpenN (D : AnnularAttachment) (ell : ℤ) (h : SmoothTranslationLift) :
    (residueData D.r₁ D.r₂).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯
      (residueData (D.normalForm ell).r₁ (D.normalForm ell).r₂).OpenCenter :=
  normalOpen D.r₁ D.r₂ h

private theorem normalOpenN_apply (D : AnnularAttachment) (ell : ℤ) (h : SmoothTranslationLift)
    (y : (residueData D.r₁ D.r₂).OpenCenter) :
    D.normalOpenN ell h y = normalOpen D.r₁ D.r₂ h y := rfl

/-- The identification of the gluing annuli `([x, s], r) ↦ ([S_z x, s], r)`. -/
private def overlapMap (D : AnnularAttachment) (ell : ℤ) (q : D.Overlap) :
    (D.normalForm ell).Overlap :=
  ⟨(normalBoundary D.r₁ D.r₂ q.1.1, q.1.2), q.2⟩

private def overlapInv (D : AnnularAttachment) (ell : ℤ) (q : (D.normalForm ell).Overlap) :
    D.Overlap :=
  ⟨((normalBoundary D.r₁ D.r₂).symm q.1.1, q.1.2), q.2⟩

private theorem overlapMap_apply (D : AnnularAttachment) (ell : ℤ) (q : D.Overlap) :
    D.overlapMap ell q = ⟨(normalBoundary D.r₁ D.r₂ q.1.1, q.1.2), q.2⟩ := rfl

private theorem overlapInv_apply (D : AnnularAttachment) (ell : ℤ)
    (q : (D.normalForm ell).Overlap) :
    D.overlapInv ell q = ⟨((normalBoundary D.r₁ D.r₂).symm q.1.1, q.1.2), q.2⟩ := rfl

/-- The identification of the gluing annuli as an equivalence. -/
private def overlapEquiv (D : AnnularAttachment) (ell : ℤ) :
    D.Overlap ≃ (D.normalForm ell).Overlap where
  toFun := D.overlapMap ell
  invFun := D.overlapInv ell
  left_inv q := by
    rw [overlapMap_apply, overlapInv_apply]
    exact Subtype.ext (Prod.ext ((normalBoundary D.r₁ D.r₂).symm_apply_apply _) rfl)
  right_inv q := by
    rw [overlapInv_apply, overlapMap_apply]
    exact Subtype.ext (Prod.ext ((normalBoundary D.r₁ D.r₂).apply_symm_apply _) rfl)

private theorem overlapEquiv_point (D : AnnularAttachment) (ell : ℤ) (x : Fin 4 → ℝ) (s : ℝ)
    (r : Collar) (hr : D.lo < (r:ℝ) ∧ (r:ℝ) < D.hi) :
    D.overlapEquiv ell
        ⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s, r), hr⟩ =
      ⟨(nativeData.point (residueCuspShift 0 0)
        (integerLattice.mkQ ((realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec x)) s, r), hr⟩ := by
  change D.overlapMap ell _ = _
  rw [overlapMap_apply]
  exact Subtype.ext (Prod.ext (normalBoundary_point _ _ x s) rfl)


/-- The normalizing diffeomorphism of the truncated assemblies, built from the open comparison
`[b, x] ↦ [b, S_z x + h(b)]`, a relative cap shear and the boundary identification. -/
private theorem normal_diffeomorph (D : AnnularAttachment) (h : SmoothTranslationLift) (u : Λ)
    (J : Set ℝ) (hJ : Set.Icc D.lo D.hi ⊆ J)
    (hlift : ∀ (s : ℝ) (r : Collar), (r:ℝ) ∈ J →
      h.lift (horoPoint (1/2) (by norm_num) s r) = normalLift (D.lambda 0) (s, r) -
        (realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec (D.lift (s, r)) + fun i => (u i : ℝ)) :
    ∃ F : D.Space ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ (D.normalForm (D.lambda 0)).Space,
      SmoothOrientation.Preserving D.orientation (D.normalForm (D.lambda 0)).orientation F ∧
      (∀ x, (D.normalForm (D.lambda 0)).projection (F x)=D.projection x) ∧
      (∀ x k, F x ∈ (D.normalForm (D.lambda 0)).DivisorStratum k ↔ x ∈ D.DivisorStratum k) ∧
      (∀ (p : D.openPart) (q : (D.normalForm (D.lambda 0)).openPart),
        q.val = D.normalOpenN (D.lambda 0) h p.val →
        F (_root_.Glue.inl D.left D.right p) = _root_.Glue.inl (D.normalForm (D.lambda 0)).left
          (D.normalForm (D.lambda 0)).right q) := by
  obtain ⟨C, hCo, hCh, hCs, J', -, hJ'1, -, hJ'f⟩ := native_relative_cap_shear (4*D.r₁+3*D.r₂)
    D.lo D.hi (D.a_pos.trans D.a_lo) D.lo_hi (D.hi_b.trans D.b_one)
  have hΦU : ∀ y, D.normalOpenN (D.lambda 0) h y ∈ (D.normalForm (D.lambda 0)).openPart ↔
      y ∈ D.openPart :=
    fun y => not_congr (normalOpen_end D.r₁ D.r₂ h D.lo y)
  have hCU : ∀ y, C y ∈ (D.normalForm (D.lambda 0)).capPart ↔ y ∈ D.capPart := fun y => by
    change ‖ToricCap.capHeight (C y)‖ < D.hi ↔ ‖ToricCap.capHeight y‖ < D.hi
    rw [hCh]
  have hu0 : integerLattice.mkQ (fun i => (u i : ℝ)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_integerLattice _).mpr ⟨u, fun _ => rfl⟩)
  have he : ∀ q, restrictDiffeo (D.normalOpenN (D.lambda 0) h) D.openPart _ hΦU (D.left q) =
      (D.normalForm (D.lambda 0)).left (D.overlapEquiv (D.lambda 0) q) := by
    rintro ⟨⟨w, r⟩, hq⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) w
    apply Subtype.ext
    rw [restrictDiffeo_val, left_val, left_val, normalOpenN_apply]
    change normalOpen D.r₁ D.r₂ h (D.translatedEnd
        ⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s, r), hq⟩) =
      (D.normalForm (D.lambda 0)).translatedEnd (D.overlapEquiv (D.lambda 0)
        ⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s, r), hq⟩)
    rw [overlapEquiv_point, D.translatedEnd_point _ _ _ hq, residueEnd_point, normalOpen_point,
      show (D.normalForm (D.lambda 0)).translatedEnd ⟨(nativeData.point (residueCuspShift 0 0)
        (integerLattice.mkQ ((realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec x)) s, r), hq⟩ =
        residueEnd 0 0 (nativeData.point (residueCuspShift 0 0) (integerLattice.mkQ
          ((realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec x + normalLift (D.lambda 0) (s, r)))
          s, r) from
        (D.normalForm (D.lambda 0)).translatedEnd_point _ s r hq,
      residueEnd_point, hlift s r (hJ ⟨hq.1.le, hq.2.le⟩), ← residueEnd_point, ← residueEnd_point]
    congr 2
    rw [Matrix.mulVec_add, show ∀ a b c d : Fin 4 → ℝ, a + b + (c - b + d) = (a + c) + d from
      fun a b c d => by abel, map_add, hu0, add_zero]
  have hf : ∀ q, restrictDiffeo C D.capPart _ hCU (D.right q) =
      (D.normalForm (D.lambda 0)).right (D.overlapEquiv (D.lambda 0) q) := by
    rintro ⟨⟨w, r⟩, hq⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift D.r₁ D.r₂) w
    apply Subtype.ext
    rw [restrictDiffeo_val, right_val, right_val]
    change C (residueCollar D.r₁ D.r₂
        (nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s, r)) =
      residueCollar 0 0 (D.overlapEquiv (D.lambda 0)
        ⟨(nativeData.point (residueCuspShift D.r₁ D.r₂) (integerLattice.mkQ x) s, r), hq⟩).1
    rw [overlapEquiv_point]
    change _ = residueCollar 0 0 (nativeData.point (residueCuspShift 0 0)
      (integerLattice.mkQ ((realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec x)) s, r)
    rw [residueCollar_point, residueCollar_point,
      hJ'f _ _ x s r (hJ'1 ⟨hq.1.le, hq.2.le⟩), residueCollarLift, residueCollarLift,
      residueCuspShift_normal]
  let F := _root_.Glue.pieceDiffeomorph D.left D.right (D.normalForm (D.lambda 0)).left
    (D.normalForm (D.lambda 0)).right
    (restrictDiffeo (D.normalOpenN (D.lambda 0) h) D.openPart _ hΦU)
    (restrictDiffeo C D.capPart _ hCU) (D.overlapEquiv (D.lambda 0)) he hf
    ⟨D.charts, D.manifold.2.2.2.1, D.manifold.2.2.2.2⟩
    ⟨(D.normalForm (D.lambda 0)).charts, (D.normalForm (D.lambda 0)).manifold.2.2.2.1,
      (D.normalForm (D.lambda 0)).manifold.2.2.2.2⟩
  refine ⟨F, ?_, ?_, ?_, fun p q hpq => ?_⟩
  · have := (residue_manifold D.r₁ D.r₂).1
    have := (residue_manifold (D.normalForm (D.lambda 0)).r₁ (D.normalForm (D.lambda 0)).r₂).1
    obtain ⟨-, -, hDM, hinlD, hinrD⟩ := D.manifold
    obtain ⟨-, -, hNM, hinlN, hinrN⟩ := (D.normalForm (D.lambda 0)).manifold
    have hoD := D.orientation_inclusions
    have hoN := (D.normalForm (D.lambda 0)).orientation_inclusions
    let K := restrictDiffeo (D.normalOpenN (D.lambda 0) h) D.openPart _ hΦU
    let L := restrictDiffeo C D.capPart _ hCU
    -- the cap piece preserves orientations
    have hL : SmoothOrientation.Preserving
        (SmoothOrientation.restrict nativeCapOrientation D.capPart)
        (SmoothOrientation.restrict nativeCapOrientation (D.normalForm (D.lambda 0)).capPart)
        L := by
      intro y
      have h1 := preserving_comp_at (SmoothOrientation.restrict nativeCapOrientation D.capPart)
        nativeCapOrientation nativeCapOrientation (f := Subtype.val) (g := C)
        contMDiff_subtype_val.contMDiffAt C.contMDiff.contMDiffAt
        (SmoothOrientation.restrict_inclusion _ _ y) (hCo y.1)
      have h2 := preservingAt_congr _ _ (f := C ∘ Subtype.val) (g := Subtype.val ∘ L)
        (Filter.Eventually.of_forall fun z => (restrictDiffeo_val _ _ _ _ z).symm) h1
      exact preserving_of_comp_left _ _ nativeCapOrientation (f := L) (g := Subtype.val)
        L.contMDiff.contMDiffAt contMDiff_subtype_val.contMDiffAt
        (SmoothOrientation.restrict_inclusion _ _ (L y)) h2
    -- hence `F` preserves orientations on the cap piece
    have hFr := fun y : D.capPart =>
      (SmoothOrientation.preserving_comp_iff_at
        (SmoothOrientation.restrict nativeCapOrientation D.capPart) D.orientation
        (D.normalForm (D.lambda 0)).orientation (f := _root_.Glue.inr D.left D.right) (g := F)
        (hinrD y).contMDiffAt F.contMDiff.contMDiffAt (hoD.2 y)).mpr
        (preservingAt_congr _ _ (f := _root_.Glue.inr (D.normalForm (D.lambda 0)).left
            (D.normalForm (D.lambda 0)).right ∘ L) (g := F ∘ _root_.Glue.inr D.left D.right)
          (Filter.Eventually.of_forall fun _ => rfl)
          (preserving_comp_at _ _ (D.normalForm (D.lambda 0)).orientation (f := L)
            (g := _root_.Glue.inr (D.normalForm (D.lambda 0)).left
              (D.normalForm (D.lambda 0)).right)
            L.contMDiff.contMDiffAt (hinrN (L y)).contMDiffAt (hL y) (hoN.2 (L y))))
    -- at a point of the gluing annulus the open comparison preserves orientations
    obtain ⟨q₀⟩ := D.overlapNonempty
    have hx₀ := hFr (D.right q₀)
    rw [← _root_.Glue.inl_eq_inr] at hx₀
    have h1 := (SmoothOrientation.preserving_comp_iff_at
      (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart) D.orientation
      (D.normalForm (D.lambda 0)).orientation (f := _root_.Glue.inl D.left D.right) (g := F)
      (hinlD _).contMDiffAt F.contMDiff.contMDiffAt (hoD.1 _)).mp hx₀
    have h2 := preservingAt_congr _ _ (f := F ∘ _root_.Glue.inl D.left D.right)
      (g := _root_.Glue.inl (D.normalForm (D.lambda 0)).left (D.normalForm (D.lambda 0)).right ∘ K)
      (Filter.Eventually.of_forall fun _ => rfl) h1
    have h3 := preserving_of_comp_left _
      (SmoothOrientation.restrict (residueOrientation (D.normalForm (D.lambda 0)).r₁
        (D.normalForm (D.lambda 0)).r₂) (D.normalForm (D.lambda 0)).openPart)
      (D.normalForm (D.lambda 0)).orientation (f := K)
      (g := _root_.Glue.inl (D.normalForm (D.lambda 0)).left (D.normalForm (D.lambda 0)).right)
      K.contMDiff.contMDiffAt (hinlN _).contMDiffAt (hoN.1 _) h2
    have h4 := preserving_comp_at _ _ (residueOrientation (D.normalForm (D.lambda 0)).r₁
        (D.normalForm (D.lambda 0)).r₂) (f := K) (g := Subtype.val)
      K.contMDiff.contMDiffAt contMDiff_subtype_val.contMDiffAt h3
      (SmoothOrientation.restrict_inclusion _ _ _)
    have h5 := preservingAt_congr _ _ (f := Subtype.val ∘ K)
      (g := D.normalOpenN (D.lambda 0) h ∘ Subtype.val)
      (Filter.Eventually.of_forall fun z => restrictDiffeo_val _ _ _ _ z) h4
    have h6 := (SmoothOrientation.preserving_comp_iff_at
      (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
      (residueOrientation D.r₁ D.r₂)
      (residueOrientation (D.normalForm (D.lambda 0)).r₁ (D.normalForm (D.lambda 0)).r₂)
      (f := Subtype.val) (g := D.normalOpenN (D.lambda 0) h) contMDiff_subtype_val.contMDiffAt
      (D.normalOpenN (D.lambda 0) h).contMDiff.contMDiffAt
      (SmoothOrientation.restrict_inclusion _ _ _)).mpr h5
    -- the open center is connected, so the open comparison preserves orientations everywhere
    have hΦ : SmoothOrientation.Preserving (residueOrientation D.r₁ D.r₂)
        (residueOrientation (D.normalForm (D.lambda 0)).r₁ (D.normalForm (D.lambda 0)).r₂)
        (D.normalOpenN (D.lambda 0) h) := by
      have hcl := SmoothOrientation.isClopen_preserving_points (residueOrientation D.r₁ D.r₂)
        (residueOrientation (D.normalForm (D.lambda 0)).r₁ (D.normalForm (D.lambda 0)).r₂)
        (D.normalOpenN (D.lambda 0) h)
      have huniv := hcl.eq_univ ⟨_, h6⟩
      intro y
      have hy : y ∈ (Set.univ : Set _) := Set.mem_univ y
      rw [← huniv] at hy
      exact hy
    have hK : SmoothOrientation.Preserving
        (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
        (SmoothOrientation.restrict (residueOrientation (D.normalForm (D.lambda 0)).r₁
          (D.normalForm (D.lambda 0)).r₂) (D.normalForm (D.lambda 0)).openPart) K := by
      intro p
      have k1 := preserving_comp_at _ (residueOrientation D.r₁ D.r₂)
        (residueOrientation (D.normalForm (D.lambda 0)).r₁ (D.normalForm (D.lambda 0)).r₂)
        (f := Subtype.val) (g := D.normalOpenN (D.lambda 0) h) contMDiff_subtype_val.contMDiffAt
        (D.normalOpenN (D.lambda 0) h).contMDiff.contMDiffAt
        (SmoothOrientation.restrict_inclusion _ _ p) (hΦ p.1)
      have k2 := preservingAt_congr _ _ (f := D.normalOpenN (D.lambda 0) h ∘ Subtype.val)
        (g := Subtype.val ∘ K)
        (Filter.Eventually.of_forall fun z => (restrictDiffeo_val _ _ _ _ z).symm) k1
      exact preserving_of_comp_left _ _ _ (f := K) (g := Subtype.val) K.contMDiff.contMDiffAt
        contMDiff_subtype_val.contMDiffAt (SmoothOrientation.restrict_inclusion _ _ (K p)) k2
    have hFl := fun p : D.openPart =>
      (SmoothOrientation.preserving_comp_iff_at
        (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart) D.orientation
        (D.normalForm (D.lambda 0)).orientation (f := _root_.Glue.inl D.left D.right) (g := F)
        (hinlD p).contMDiffAt F.contMDiff.contMDiffAt (hoD.1 p)).mpr
        (preservingAt_congr _ _ (f := _root_.Glue.inl (D.normalForm (D.lambda 0)).left
            (D.normalForm (D.lambda 0)).right ∘ K) (g := F ∘ _root_.Glue.inl D.left D.right)
          (Filter.Eventually.of_forall fun _ => rfl)
          (preserving_comp_at _ _ (D.normalForm (D.lambda 0)).orientation (f := K)
            (g := _root_.Glue.inl (D.normalForm (D.lambda 0)).left
              (D.normalForm (D.lambda 0)).right)
            K.contMDiff.contMDiffAt (hinlN (K p)).contMDiffAt (hK p) (hoN.1 (K p))))
    intro x
    rcases _root_.Glue.exists_rep x with ⟨p, rfl⟩ | ⟨y, -, rfl⟩
    · exact hFl p
    · exact hFr y
  · intro x
    rcases _root_.Glue.exists_rep x with ⟨p, rfl⟩ | ⟨y, -, rfl⟩
    · change (D.normalForm (D.lambda 0)).projection (_root_.Glue.inl _ _
        (restrictDiffeo (D.normalOpenN (D.lambda 0) h) D.openPart _ hΦU p)) = _
      rw [projection, projection, _root_.Glue.lift_inl, _root_.Glue.lift_inl, restrictDiffeo_val,
        normalOpenN_apply]
      exact congrArg _ (normalOpen_base D.r₁ D.r₂ h p.1)
    · change (D.normalForm (D.lambda 0)).projection (_root_.Glue.inr _ _
        (restrictDiffeo C D.capPart _ hCU y)) = _
      rw [projection, projection, _root_.Glue.lift_inr, _root_.Glue.lift_inr, restrictDiffeo_val]
      simp only [ToricCap.capProjection, ToricCap.depth, hCh]
  · intro x k
    constructor
    · rintro ⟨p', hp', hpx⟩
      refine ⟨(restrictDiffeo C D.capPart _ hCU).symm p', ?_, ?_⟩
      · rw [restrictDiffeo_symm_val]
        have := hCs (C.symm p'.val) k
        rw [C.apply_symm_apply] at this
        exact this.mp hp'
      · refine F.injective ?_
        change _root_.Glue.inr _ _ (restrictDiffeo C D.capPart _ hCU
          ((restrictDiffeo C D.capPart _ hCU).symm p')) = F x
        rw [Diffeomorph.apply_symm_apply, hpx]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨restrictDiffeo C D.capPart _ hCU p,
        by rw [restrictDiffeo_val]; exact (hCs p.val k).mpr hp, rfl⟩
  change _root_.Glue.inl _ _ (restrictDiffeo (D.normalOpenN (D.lambda 0) h) D.openPart _ hΦU p) = _
  congr 1
  exact Subtype.ext ((restrictDiffeo_val _ _ _ _ p).trans hpq.symm)


theorem smooth_normal_form (D : AnnularAttachment) :
  GaugeEquivalent D (D.normalForm (D.lambda 0)) ∧
  ∃ z n₁ n₂ : ℤ, ∃ h : SmoothTranslationLift,
    z=4*D.r₁+3*D.r₂ ∧ TransportedMarks D z n₁ n₂ h ∧
    ∃ F : D.Space ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ (D.normalForm (D.lambda 0)).Space,
      SmoothOrientation.Preserving D.orientation (D.normalForm (D.lambda 0)).orientation F ∧
      (∀ x, (D.normalForm (D.lambda 0)).projection (F x)=D.projection x) ∧
      (∀ x k, F x ∈ (D.normalForm (D.lambda 0)).DivisorStratum k ↔ x ∈ D.DivisorStratum k) ∧
      ∃ U : Set UpperHalfPlane, IsOpen U ∧
        (∀ b, (∃ g : Γ, a₁ • (g • b)=g • b ∨ a₂ • (g • b)=g • b) → b ∈ U) ∧
        (∀ g : Γ, ∀ b ∈ U, g • b ∈ U) ∧
        ∀ b ∈ U, ∀ x : Fin 4 → ℝ,
          ∃ p : D.openPart, p.val=(residueData D.r₁ D.r₂).openCenterMk (b,x) ∧
          ∃ q : (D.normalForm (D.lambda 0)).openPart,
            q.val=(residueData 0 0).openCenterMk (b,(realMat (shearMatrix z)).mulVec x+h.lift b) ∧
            F (_root_.Glue.inl D.left D.right p)=
              _root_.Glue.inl (D.normalForm (D.lambda 0)).left (D.normalForm (D.lambda 0)).right q := by
  obtain ⟨h, hcl, u, J, -, hJ, -, hlift⟩ := normal_translation D
  obtain ⟨F, hFo, hFp, hFs, hFl⟩ := normal_diffeomorph D h u J hJ hlift
  have hlo0 : 0 < D.lo := D.a_pos.trans D.a_lo
  have hlo1 : D.lo < 1 := D.lo_hi.trans (D.hi_b.trans D.b_one)
  have hH : (1/2 : ℝ) < (1/2)/D.lo := by
    rw [lt_div_iff₀ hlo0]; linarith
  refine ⟨gauge_normal D, 4*D.r₁+3*D.r₂, -(D.r₁+D.r₂), D.r₁+D.r₂, h, rfl, ⟨by ring, by ring, hcl,
    fun x => (native_shear_marks _ x).1, fun x y => (native_shear _ 0 x y).2.2.2.2.1, fun i => ?_,
    ?_, ?_, (global_translation_finite_lifts 0 0 h).2.2.1,
    (global_translation_finite_lifts 0 0 h).2.2.2⟩,
    F, hFo, hFp, hFs, (⋃ γ : Γ, baseAction γ ⁻¹' closedHoroball ((1/2)/D.lo))ᶜ,
    (isClosed_iUnion_closedHoroball (by norm_num) hH
      (horoballPreciselyInvariant le_rfl)).isOpen_compl, fun b hb => fixed_not_mem hH hb,
    fun g b hb hgb => ?_, fun b hb x => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (native_shear_marks (4*D.r₁+3*D.r₂) 0).2
    fin_cases i
    · exact h1
    · exact h3
    · change (shearMatrix _).mulVec (-eδ) = -eδ
      rw [Matrix.mulVec_neg, h2]
  · rw [(shear_fillings (4*D.r₁+3*D.r₂) D.r₁ D.r₂).1]
    simp only [fillingVector]
    rw [zero_smul, add_zero, show D.r₁ - (4*D.r₁+3*D.r₂) = 3 * -(D.r₁+D.r₂) by ring]
  · rw [(shear_fillings (4*D.r₁+3*D.r₂) D.r₁ D.r₂).2]
    simp only [fillingVector]
    rw [zero_smul, add_zero, show D.r₂ + (4*D.r₁+3*D.r₂) = 4 * (D.r₁+D.r₂) by ring]
  · obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hgb
    refine hb (Set.mem_iUnion.mpr ⟨γ * g, ?_⟩)
    rw [Set.mem_preimage, map_mul, Homeomorph.mul_apply]
    exact hγ
  · have hp : (residueData D.r₁ D.r₂).openCenterMk (b, x) ∈ D.openPart := fun hm =>
      hb (end_base D.r₁ D.r₂ hm)
    have hq : (residueData 0 0).openCenterMk
        (b, (realMat (shearMatrix (4*D.r₁+3*D.r₂))).mulVec x + h.lift b) ∈
        (D.normalForm (D.lambda 0)).openPart := fun hm => hb (end_base 0 0 hm)
    exact ⟨⟨_, hp⟩, rfl, ⟨_, hq⟩, rfl, hFl _ _ (normalOpen_point D.r₁ D.r₂ h b x).symm⟩


theorem gauge_orbits (D E : AnnularAttachment) : GaugeEquivalent D E ↔ D.lambda 0=E.lambda 0 := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact gauge_step_preserves_first _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hl
    -- a common larger window for the two normal forms
    let G : AnnularAttachment :=
      { r₁ := 0
        r₂ := 0
        a := min D.a E.a
        lo := (min D.a E.a + min D.lo E.lo)/2
        hi := (max D.hi E.hi + max D.b E.b)/2
        b := max D.b E.b
        a_pos := lt_min D.a_pos E.a_pos
        a_lo := by
          have := lt_min (min_le_left D.a E.a |>.trans_lt D.a_lo)
            (min_le_right D.a E.a |>.trans_lt E.a_lo)
          linarith
        lo_hi := by
          have h1 := min_le_left D.lo E.lo
          have h2 := le_max_left D.hi E.hi
          linarith [D.lo_hi, D.hi_b, le_max_left D.b E.b, min_le_left D.a E.a, D.a_lo]
        hi_b := by
          have := max_lt (D.hi_b.trans_le (le_max_left D.b E.b))
            (E.hi_b.trans_le (le_max_right D.b E.b))
          linarith
        b_one := max_lt D.b_one E.b_one
        lift := normalLift (D.lambda 0)
        smooth := (normalLift_smooth _).contDiffOn
        lambda := D.lambda 0 • eγ
        equivariant := fun s r _ => normalLift_equivariant _ s r }
    have hmin : min D.a E.a < min D.lo E.lo :=
      lt_min ((min_le_left _ _).trans_lt D.a_lo) ((min_le_right _ _).trans_lt E.a_lo)
    have hmax : max D.hi E.hi < max D.b E.b :=
      max_lt (D.hi_b.trans_le (le_max_left _ _)) (E.hi_b.trans_le (le_max_right _ _))
    have hGD : GaugeStep G (D.normalForm (D.lambda 0)) :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, min_le_left _ _, le_max_left _ _,
        show (min D.a E.a + min D.lo E.lo)/2 < D.lo by linarith [min_le_left D.lo E.lo],
        show D.hi < (max D.hi E.hi + max D.b E.b)/2 by linarith [le_max_left D.hi E.hi],
        fun _ _ _ => rfl⟩)))
    have hGE : GaugeStep G (E.normalForm (D.lambda 0)) :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, min_le_right _ _, le_max_right _ _,
        show (min D.a E.a + min D.lo E.lo)/2 < E.lo by linarith [min_le_right D.lo E.lo],
        show E.hi < (max D.hi E.hi + max D.b E.b)/2 by linarith [le_max_right D.hi E.hi],
        fun _ _ _ => rfl⟩)))
    have hD := gauge_normal D
    have hE := gauge_normal E
    rw [← hl] at hE
    exact (hD.trans _ _ _ (Relation.EqvGen.rel _ _ hGD).symm).trans _ _ _
      ((Relation.EqvGen.rel _ _ hGE).trans _ _ _ hE.symm)

end AnnularAttachment

end Gauge

/-! ### The exact native receipt -/

section Receipt

open _root_.Center.Native _root_.Center.Native.Algebra.MappingTorusTranslations

/-- The shear `S_0` is the identity. -/
private theorem shear_zero_mulVec (x : Fin 4 → ℝ) : (realMat (shearMatrix 0)).mulVec x = x := by
  rw [realMat_shear_mulVec]
  funext i
  fin_cases i <;> simp

/-- The residue cusp shift of the residues `(0, 0)` is the native cusp shift `c₀`. -/
private theorem residueCuspShift_zero : residueCuspShift 0 0 = paperData.cuspShift := by
  rw [(residue_cusp_shift_formula 0 0).1]
  simp

/-- The native open comparison of the residues `(0, 0)`: the normalizing shear `S_0 = 1`. -/
def nativeZeroOpen : (residueData 0 0).OpenCenter ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ OpenCenter :=
  normalizeOpen 0 0

/-- The native open comparison is the identity on representatives. -/
theorem nativeZeroOpen_point (p : Total 4) : nativeZeroOpen ((residueData 0 0).openCenterMk p)=openCenterMk p := by
  obtain ⟨b, x⟩ := p
  change normalizeOpen 0 0 ((residueData 0 0).openCenterMk (b, x)) = _
  rw [normalizeOpen_point, show (4*0+3*0 : ℤ) = 0 by norm_num, shear_zero_mulVec]

/-- The native open comparison preserves the orientations: in the quotient charts it is a deck
transformation of `ℍ × ℝ⁴`, of positive Jacobian determinant. -/
theorem nativeZeroOpen_orientation :
  SmoothOrientation.Preserving (residueOrientation 0 0) nativeOpenOrientation nativeZeroOpen := by
  intro y
  have hqr := (residueHypotheses 0 0).isQuotientCoveringMap
  have hqn := isQuotientCoveringMap_openCenterMk
  have := (residue_manifold 0 0).1
  let oph := totalChart_isOpenEmbedding.toOpenPartialHomeomorph totalChart
  set c := chartAt ModelSpace y with hc
  set d := chartAt ModelSpace (nativeZeroOpen y) with hd
  have hne := det_ne_zero_of_leftInverse (T := nativeZeroOpen) (R := nativeZeroOpen.symm) (w := y)
    nativeZeroOpen.contMDiff.contMDiffAt nativeZeroOpen.symm.contMDiff.contMDiffAt
    (Eventually.of_forall fun z => nativeZeroOpen.symm_apply_apply z) y (nativeZeroOpen y)
    (mem_chart_source _ _) (mem_chart_source _ _)
  have hmem : c y ∈ oph.target := by
    have := c.map_source (mem_chart_source ModelSpace y)
    change _ ∈ ((CoveringQuotient.localInverse hqr _).trans oph).target at this
    rw [OpenPartialHomeomorph.trans_target] at this
    exact this.1
  have hsymm : ∀ w, c.symm w = (residueData 0 0).openCenterMk (oph.symm w) := fun w =>
    congrFun (CoveringQuotient.chart_symm (E := ModelSpace) hqr y) w
  have hq₀ : (residueData 0 0).openCenterMk (oph.symm (c y)) = y := by
    rw [← hsymm]
    exact c.left_inv (mem_chart_source _ _)
  have hp : openCenterMk (oph.symm (c y)) ∈ (CoveringQuotient.localInverse hqn
      (CoveringQuotient.representative hqn (nativeZeroOpen y))).source := by
    rw [← nativeZeroOpen_point, hq₀]
    have := mem_chart_source ModelSpace (nativeZeroOpen y)
    change _ ∈ ((CoveringQuotient.localInverse hqn _).trans oph).source at this
    rw [OpenPartialHomeomorph.trans_source] at this
    exact this.1
  obtain ⟨g, hg⟩ := localInverse_germ paperData hqn _ _ hp
  obtain ⟨m, γ', c', hgc⟩ := totalChart_deck paperData g
  have hgerm : (d ∘ nativeZeroOpen ∘ c.symm) =ᶠ[𝓝 (c y)] affineChart m (paperData.linRepReal γ') c' := by
    have hfun : (d ∘ nativeZeroOpen ∘ c.symm : ModelSpace → ModelSpace) = totalChart ∘
        (CoveringQuotient.localInverse hqn (CoveringQuotient.representative hqn (nativeZeroOpen y)) ∘
          openCenterMk) ∘ oph.symm := by
      funext w
      simp only [Function.comp_apply]
      rw [hsymm, nativeZeroOpen_point]
      rfl
    rw [hfun]
    have hcs : ContinuousAt oph.symm (c y) := oph.continuousAt_symm hmem
    filter_upwards [hcs.preimage_mem_nhds hg, oph.open_target.mem_nhds hmem] with w hw1 hw2
    simp only [mem_preimage, Set.mem_ofPred_eq] at hw1
    simp only [Function.comp_apply]
    rw [show (CoveringQuotient.localInverse hqn (CoveringQuotient.representative hqn
      (nativeZeroOpen y))) (openCenterMk (oph.symm w)) = g • oph.symm w from hw1, hgc]
    congr 1
    exact oph.right_inv hw2
  have him : 0 < (c y 0).im := by
    have : c y ∈ Set.range totalChart := by simpa [oph] using hmem
    rwa [range_totalChart] at this
  have hpos : 0 < LinearMap.det (fderiv ℝ (d ∘ nativeZeroOpen ∘ c.symm) (c y)).toLinearMap := by
    rw [hgerm.fderiv_eq]
    refine lt_of_le_of_ne (det_affineChart_nonneg m _ c' him
      (by rw [det_linRepReal paperData A₁_det_eq_one A₂_det_eq_one]; norm_num)) ?_
    rw [← hgerm.fderiv_eq]
    exact Ne.symm hne
  show (0:ℝ) < -1 * _ * -1
  linarith

/-- The inclusion of an open subset is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_subtypeVal {M : Type*} [TopologicalSpace M]
    [ChartedSpace ModelSpace M] (R : TopologicalSpace.Opens M) [Nonempty R] :
    IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (Subtype.val : R → M) := by
  have hRe : IsOpenEmbedding (Subtype.val : R → M) := R.isOpen.isOpenEmbedding_subtypeVal
  refine isLocalDiffeomorph_of_isOpenEmbedding hRe contMDiff_subtype_val ?_
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  apply (ContMDiffAt.subtypeVal_comp_iff R _ y).mp
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [hRe.isOpen_range.mem_nhds hy] with z hz
  obtain ⟨z', rfl⟩ := hz
  simp [hRe.toOpenPartialHomeomorph_left_inv]

/-- Both inclusions of the pieces of the closed center are local diffeomorphisms. -/
private theorem native_inclusions_localDiffeo :
    letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
    letI : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
    IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (toricCuspCap.inclusion 0) ∧
    IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (toricCuspCap.capInclusion 0) := by
  let _ : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  have hl := toricCuspCap.cuspEnd_isOpenEmbedding
  have hr := toricCuspCap.shearedCollar_isOpenEmbedding 0
  have hLR : ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionLR hl (toricCuspCap.shearedCollar 0)) (Set.range toricCuspCap.cuspEnd) :=
    ToricCap.contMDiffOn_transitionLR (1/2) le_rfl
  have hRL : ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionRL hr toricCuspCap.cuspEnd) (Set.range (toricCuspCap.shearedCollar 0)) :=
    ToricCap.contMDiffOn_transitionRL (1/2) le_rfl
  let R : TopologicalSpace.Opens OpenCenter := ⟨Set.range toricCuspCap.cuspEnd, hl.isOpen_range⟩
  have : Nonempty R := ⟨⟨toricCuspCap.cuspEnd (Classical.arbitrary _), Set.mem_range_self _⟩⟩
  let φ : (_root_.Center.Native.MappingTorus × Collar) ≃ₜ R := hl.isEmbedding.toHomeomorph
  let _ : ChartedSpace ModelSpace (_root_.Center.Native.MappingTorus × Collar) := φ.symm.chartedSpace
  obtain ⟨hφsymm, hφs⟩ := Glue.pushed_homeomorph_smooth (I := 𝓘(ℝ,ModelSpace)) φ.symm
  let Δ : R ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ (_root_.Center.Native.MappingTorus × Collar) :=
    { toEquiv := φ.symm.toEquiv
      contMDiff_toFun := hφsymm.contMDiff
      contMDiff_invFun := hφs }
  have hφ : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ φ :=
    Δ.symm.isLocalDiffeomorph
  have hval := isLocalDiffeomorph_subtypeVal R
  have hleftLD : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ toricCuspCap.cuspEnd :=
    fun q => IsLocalDiffeomorphAt.comp (hf := hφ q) (hg := hval (φ q))
  let T : PartialDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) OpenCenter toricCuspCap.Cap ∞ :=
    { toFun := Glue.transitionLR hl (toricCuspCap.shearedCollar 0)
      invFun := Glue.transitionRL hr toricCuspCap.cuspEnd
      source := Set.range toricCuspCap.cuspEnd
      target := Set.range (toricCuspCap.shearedCollar 0)
      map_source' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨q, (Glue.transitionLR_apply (he := hl) q).symm⟩
      map_target' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨q, (Glue.transitionRL_apply (hf := hr) q).symm⟩
      left_inv' := by
        rintro _ ⟨q, rfl⟩
        rw [Glue.transitionLR_apply, Glue.transitionRL_apply]
      right_inv' := by
        rintro _ ⟨q, rfl⟩
        rw [Glue.transitionRL_apply, Glue.transitionLR_apply]
      open_source := hl.isOpen_range
      open_target := hr.isOpen_range
      contMDiffOn_toFun := hLR
      contMDiffOn_invFun := hRL }
  have hrightLD : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (toricCuspCap.shearedCollar 0) := by
    intro q
    have h := IsLocalDiffeomorphAt.comp (hf := hleftLD q)
      (hg := T.isLocalDiffeomorphAt _ _ _ (x := toricCuspCap.cuspEnd q) ⟨q, rfl⟩)
    have e : (T : OpenCenter → toricCuspCap.Cap) ∘ toricCuspCap.cuspEnd = toricCuspCap.shearedCollar 0 :=
      funext fun q => Glue.transitionLR_apply (he := hl) (f := toricCuspCap.shearedCollar 0) q
    rwa [e] at h
  let S := Glue.smoothCharts (𝓘(ℝ,ModelSpace)) _ _ hl hr hleftLD hrightLD
  have hcs : Glue.gluingCharts (H := ModelSpace) toricCuspCap.cuspEnd (toricCuspCap.shearedCollar 0)
      hl hr = (toricSmoothZero.chartedSpace : ChartedSpace ModelSpace (ToricClosed 0)) := by
    unfold Glue.gluingCharts
    rw [dif_pos ⟨Classical.arbitrary _⟩]
    rfl
  have key : ∀ c : ChartedSpace ModelSpace (ToricClosed 0),
      c = Glue.gluingCharts toricCuspCap.cuspEnd (toricCuspCap.shearedCollar 0) hl hr →
      (letI := c
       IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (toricCuspCap.inclusion 0) ∧
       IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ (toricCuspCap.capInclusion 0)) := by
    rintro c rfl
    exact ⟨S.left, S.right⟩
  exact key _ hcs.symm

namespace AnnularAttachment

/-- The normal lift of the class `0` vanishes. -/
private theorem normalLift_zero (p : ℝ × ℝ) : normalLift 0 p = 0 := by
  simp [normalLift]

/-- The shift of the normal form of the class `0` is the identity. -/
private theorem shift_normalForm_zero (D : AnnularAttachment)
    (w : ResidueBoundary (D.normalForm 0).r₁ (D.normalForm 0).r₂ × Collar) :
    (D.normalForm 0).shift 1 w = w := by
  obtain ⟨z, r⟩ := w
  by_cases hr : (r : ℝ) ∈ Set.Ioo (D.normalForm 0).a (D.normalForm 0).b
  · obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective
      (residueCuspShift (D.normalForm 0).r₁ (D.normalForm 0).r₂) z
    change (D.normalForm 0).shift 1
        (nativeData.point (residueCuspShift (D.normalForm 0).r₁ (D.normalForm 0).r₂)
          (integerLattice.mkQ x) s, r) =
      (nativeData.point (residueCuspShift (D.normalForm 0).r₁ (D.normalForm 0).r₂)
        (integerLattice.mkQ x) s, r)
    rw [(D.normalForm 0).shift_point 1 x s r hr,
      show (D.normalForm 0).lift (s, (r:ℝ)) = 0 from normalLift_zero (s, r), smul_zero, add_zero]
  · unfold shift
    exact dif_neg hr

end AnnularAttachment

/-- The boundary identifications of the residues `(0, 0)` with `MT(g₀)` agree. -/
private theorem zero_boundary (z : ResidueBoundary 0 0) :
    nativeHomeomorph (boundaryShear 0 0 z) = boundaryHomeomorph 0 0 z := by
  obtain ⟨⟨x, s⟩, rfl⟩ := nativeData.total_projection_surjective (residueCuspShift 0 0) z
  change nativeHomeomorph (boundaryShear 0 0
      (nativeData.point (residueCuspShift 0 0) (integerLattice.mkQ x) s)) =
    boundaryHomeomorph 0 0 (nativeData.point (residueCuspShift 0 0) (integerLattice.mkQ x) s)
  simp only [boundaryHomeomorph, boundaryShear, Homeomorph.trans_apply]
  rw [MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk,
    MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk, map_zero, add_zero]
  erw [MappingTorus.LatticeModel.Data.untwist_mk, MappingTorus.LatticeModel.Data.untwist_symm_mk,
    nativeHomeomorph_mk, nativeHomeomorph_mk]
  have h1 : (shearIntertwiner (4*0+3*0)).realMap x = x := shear_zero_mulVec x
  have h2 : integerLattice.mkQ x - integerLattice.mkQ (cuspPath (residueCuspShift 0 0) s) +
      integerLattice.mkQ (cuspPath paperData.cuspShift s) = integerLattice.mkQ x := by
    have : cuspPath (residueCuspShift 0 0) s = cuspPath paperData.cuspShift s := by
      change cuspPolynomial (residueCuspShift 0 0) s = cuspPolynomial paperData.cuspShift s
      rw [residueCuspShift_zero]
    rw [this, sub_add_cancel]
  erw [h1, h2]

/-- The boundary identification of the residues `(0, 0)` with `MT(g₀)`. -/
private def zeroBoundary : ResidueBoundary 0 0 ≃ₜ _root_.Center.Native.MappingTorus :=
  (boundaryShear 0 0).trans nativeHomeomorph

/-- The native comparison carries the cusp end of the residues `(0, 0)` to the native cusp end. -/
private theorem zero_end (w : ResidueBoundary 0 0 × Collar) :
    nativeZeroOpen (residueEnd 0 0 w) = toricCuspCap.cuspEnd (zeroBoundary w.1, w.2) := by
  change normalizeOpen 0 0 ((normalizeOpen 0 0).symm
    (toricCusp.toCuspCapData.cuspEnd (zeroBoundary w.1, w.2))) = _
  rw [Diffeomorph.apply_symm_apply]

/-- The literal collar of the residues `(0, 0)` is the native sheared collar. -/
private theorem zero_collar (w : ResidueBoundary 0 0 × Collar) :
    residueCollar 0 0 w = toricCuspCap.shearedCollar 0 (zeroBoundary w.1, w.2) := by
  rw [ToricCap.shearedCollar_zero toricCusp]
  change ToricCap.collar (boundaryHomeomorph 0 0 w.1, w.2) =
    ToricCap.collar (nativeHomeomorph (boundaryShear 0 0 w.1), w.2)
  rw [zero_boundary]

namespace AnnularAttachment

private theorem normalForm_zero_left (D : AnnularAttachment) (q : (D.normalForm 0).Overlap) :
    nativeZeroOpen ((D.normalForm 0).left q).1 = toricCuspCap.cuspEnd (zeroBoundary q.1.1, q.1.2) := by
  change nativeZeroOpen (residueEnd (D.normalForm 0).r₁ (D.normalForm 0).r₂
    ((D.normalForm 0).shift 1 q.1)) = _
  rw [shift_normalForm_zero]
  exact zero_end q.1

private theorem normalForm_zero_right (D : AnnularAttachment) (q : (D.normalForm 0).Overlap) :
    ((D.normalForm 0).right q).1 = toricCuspCap.shearedCollar 0 (zeroBoundary q.1.1, q.1.2) :=
  zero_collar q.1

end AnnularAttachment

/-- The native collar transition from the open center (charts of sign `-1`) to the cap (charts of
sign `+1`) has negative Jacobian determinant: near each point it is the collar transition of an
annular attachment of the residues `(0, 0)` with vanishing lift, read through the native open
comparison. -/
private theorem native_transition :
    letI : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
    ∀ x ∈ Set.range toricCuspCap.cuspEnd,
      0 < nativeCapOrientation.sign
          (chartAt ModelSpace (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding
            (toricCuspCap.shearedCollar 0) x))
          (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar 0) x) *
        LinearMap.det (fderiv ℝ
          ((chartAt ModelSpace (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding
            (toricCuspCap.shearedCollar 0) x)) ∘
            (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar 0)) ∘
            (chartAt ModelSpace x).symm)
          (chartAt ModelSpace x x)).toLinearMap *
        nativeOpenOrientation.sign (chartAt ModelSpace x) x := by
  let _ : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  rintro _ ⟨w, rfl⟩
  have hr0 := w.2.2.1
  have hr1 := w.2.2.2
  let D₀ : AnnularAttachment :=
    { r₁ := 0, r₂ := 0, a := (w.2:ℝ)/4, lo := (w.2:ℝ)/2, hi := (1 + (w.2:ℝ))/2, b := (3 + (w.2:ℝ))/4
      a_pos := by positivity
      a_lo := by linarith
      lo_hi := by linarith
      hi_b := by linarith
      b_one := by linarith
      lift := fun _ => 0
      smooth := contDiffOn_const
      lambda := 0
      equivariant := fun s r _ => by funext i; simp }
  let D := D₀.normalForm 0
  let q : D.Overlap := ⟨(zeroBoundary.symm w.1, w.2),
    ⟨show (w.2:ℝ)/2 < (w.2:ℝ) by linarith, show (w.2:ℝ) < (1 + (w.2:ℝ))/2 by linarith⟩⟩
  have hq : nativeZeroOpen (D.left q).1 = toricCuspCap.cuspEnd w := by
    rw [AnnularAttachment.normalForm_zero_left]
    change toricCuspCap.cuspEnd (zeroBoundary (zeroBoundary.symm w.1), w.2) = _
    rw [Homeomorph.apply_symm_apply]
  rw [← hq]
  have : Nonempty D.Overlap := ⟨q⟩
  have : Nonempty D.openPart := ⟨D.left q⟩
  have : Nonempty D.capPart := ⟨D.right q⟩
  have := (residue_manifold D.r₁ D.r₂).1
  have := (residue_manifold 0 0).1
  have hTD := D.orientation_transition (D.left q) ⟨q, rfl⟩
  have hTDs : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionLR D.left_openEmbedding D.right) (D.left q) :=
    (D.contMDiffOn_transitionLR).contMDiffAt (D.left_openEmbedding.isOpen_range.mem_nhds ⟨q, rfl⟩)
  have h1 := AnnularAttachment.preserving_comp_at
    (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
    (SmoothOrientation.restrict nativeCapOrientation D.capPart) nativeCapOrientation
    (f := Glue.transitionLR D.left_openEmbedding D.right) (g := Subtype.val) hTDs
    contMDiff_subtype_val.contMDiffAt hTD (SmoothOrientation.restrict_inclusion _ _ _)
  have heq : (Subtype.val ∘ Glue.transitionLR D.left_openEmbedding D.right) =ᶠ[𝓝 (D.left q)]
      (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar 0) ∘
        (nativeZeroOpen ∘ Subtype.val)) := by
    filter_upwards [D.left_openEmbedding.isOpen_range.mem_nhds ⟨q, rfl⟩] with z hz
    obtain ⟨q', rfl⟩ := hz
    simp only [Function.comp_apply]
    rw [Glue.transitionLR_apply (he := D.left_openEmbedding)]
    exact (AnnularAttachment.normalForm_zero_right D₀ q').trans
      ((Glue.transitionLR_apply (he := toricCuspCap.cuspEnd_isOpenEmbedding) _).symm.trans
        (congrArg _ (AnnularAttachment.normalForm_zero_left D₀ q').symm))
  have h2 := preservingAt_congr _ _ heq h1
  have hN : SmoothOrientation.Preserving (residueOrientation D.r₁ D.r₂) nativeOpenOrientation
      (nativeZeroOpen : (residueData D.r₁ D.r₂).OpenCenter → OpenCenter) := nativeZeroOpen_orientation
  have hNs : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (nativeZeroOpen : (residueData D.r₁ D.r₂).OpenCenter → OpenCenter) := nativeZeroOpen.contMDiff
  have h3 := AnnularAttachment.preserving_comp_at
    (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart)
    (residueOrientation D.r₁ D.r₂) nativeOpenOrientation (f := Subtype.val) (g := nativeZeroOpen) (x := D.left q)
    contMDiff_subtype_val.contMDiffAt hNs.contMDiffAt
    (SmoothOrientation.restrict_inclusion _ _ _) (hN _)
  have hTs : ContMDiffAt (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar 0))
      (nativeZeroOpen (D.left q).1) := by
    have hLR : ContMDiffOn (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
        (Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar 0))
        (Set.range toricCuspCap.cuspEnd) :=
      ToricCap.contMDiffOn_transitionLR (1/2) le_rfl
    refine hLR.contMDiffAt (toricCuspCap.cuspEnd_isOpenEmbedding.isOpen_range.mem_nhds ?_)
    rw [hq]; exact ⟨w, rfl⟩
  exact (SmoothOrientation.preserving_comp_iff_at
    (SmoothOrientation.restrict (residueOrientation D.r₁ D.r₂) D.openPart) nativeOpenOrientation
    nativeCapOrientation (f := nativeZeroOpen ∘ Subtype.val)
    (g := Glue.transitionLR toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar 0))
    (hNs.contMDiffAt.comp (D.left q) (contMDiff_subtype_val (U := D.openPart)).contMDiffAt) hTs h3).mpr h2

/-- The orientation of the closed center `X_0`: the glued orientation of the open center (charts
of sign `-1`) and the cap (charts of sign `+1`) along the orientation-reversing collar
transition. -/
def nativeOrientation :
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  SmoothOrientation.Data ModelSpace (ToricClosed 0) :=
  letI : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  haveI : IsManifold (𝓘(ℝ,ModelSpace)) ∞ toricCuspCap.Cap := ToricCap.Cap.instIsManifold
  haveI : Nonempty toricCuspCap.Cap := ⟨toricCuspCap.collar (Classical.arbitrary _)⟩
  SmoothOrientation.gluedOrientation toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) nativeOpenOrientation nativeCapOrientation
    (ToricCap.contMDiffOn_transitionLR (1/2) le_rfl) (ToricCap.contMDiffOn_transitionRL (1/2) le_rfl)
    native_transition

/-- Both inclusions preserve the orientation of the closed center. -/
theorem nativeOrientation_inclusions :
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  SmoothOrientation.Preserving nativeOpenOrientation nativeOrientation (toricCuspCap.inclusion 0) ∧
  SmoothOrientation.Preserving nativeCapOrientation nativeOrientation (toricCuspCap.capInclusion 0) := by
  let _ : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  have : IsManifold (𝓘(ℝ,ModelSpace)) ∞ toricCuspCap.Cap := ToricCap.Cap.instIsManifold
  have : Nonempty toricCuspCap.Cap := ⟨toricCuspCap.collar (Classical.arbitrary _)⟩
  exact SmoothOrientation.gluedOrientation_inclusions toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) nativeOpenOrientation nativeCapOrientation
    (ToricCap.contMDiffOn_transitionLR (1/2) le_rfl) (ToricCap.contMDiffOn_transitionRL (1/2) le_rfl)
    native_transition

/-- The orientation of the closed center has sign `-1` on the charts from the open center and
sign `+1` on the charts from the cap. -/
theorem nativeOrientation_signs :
  letI : ChartedSpace ModelSpace toricCuspCap.Cap := inferInstanceAs (ChartedSpace ModelSpace ToricCap.Cap)
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  (∀ x z, z ∈ (_root_.Glue.chartL (E := ModelSpace)
      toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar_isOpenEmbedding 0) x).source →
    nativeOrientation.sign (_root_.Glue.chartL (E := ModelSpace)
      toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar_isOpenEmbedding 0) x) z = -1) ∧
  ∀ y z, z ∈ (_root_.Glue.chartR (E := ModelSpace)
      toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar_isOpenEmbedding 0) y).source →
    nativeOrientation.sign (_root_.Glue.chartR (E := ModelSpace)
      toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar_isOpenEmbedding 0) y) z = 1 := by
  let _ : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  have : IsManifold (𝓘(ℝ,ModelSpace)) ∞ toricCuspCap.Cap := ToricCap.Cap.instIsManifold
  have : Nonempty toricCuspCap.Cap := ⟨toricCuspCap.collar (Classical.arbitrary _)⟩
  have h := SmoothOrientation.gluedOrientation_signs toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) nativeOpenOrientation nativeCapOrientation
    (ToricCap.contMDiffOn_transitionLR (1/2) le_rfl) (ToricCap.contMDiffOn_transitionRL (1/2) le_rfl)
    native_transition
  exact ⟨fun x z hz => h.1 x z hz, fun y z hz => h.2 y z hz⟩

/-- The points of the closed center on the stratum of crossing order `k` of the central divisor of
the cap. -/
def nativeDivisorStratum (k : ℕ) : Set (ToricClosed 0) :=
  {x | ∃ p : ToricCap.Cap, CapStratum p k ∧ toricCuspCap.capInclusion 0 p=x}

namespace AnnularAttachment

/-- The comparison of the normal form of the class `0` with the closed center: the native open
comparison on the open piece and the inclusion on the cap piece. -/
private def zeroAssemblyMap (D : AnnularAttachment) : (D.normalForm 0).Space → ToricClosed 0 :=
  _root_.Glue.lift (fun p => toricCuspCap.inclusion 0 (nativeZeroOpen p.val))
    (fun p => toricCuspCap.capInclusion 0 p.val) fun q => by
      rw [normalForm_zero_left, normalForm_zero_right]
      exact Glue.inl_eq_inr _ _ _

/-- On the collar the literal collar of the residues `(0, 0)` has height of norm `r`. -/
private theorem norm_capHeight_zeroCollar (D : AnnularAttachment) (w : ResidueBoundary 0 0 × Collar) :
    ‖ToricCap.capHeight (residueCollar 0 0 w)‖ = (w.2 : ℝ) :=
  (D.normalForm 0).norm_capHeight_residueCollar w

private theorem zeroAssemblyMap_bijective (D : AnnularAttachment) :
    Function.Bijective (D.zeroAssemblyMap) := by
  have hl := toricCuspCap.cuspEnd_isOpenEmbedding
  have hr := toricCuspCap.shearedCollar_isOpenEmbedding 0
  refine ⟨Glue.lift_injective _ _ _ ?_ ?_ ?_, Glue.lift_surjective _ _ _ ?_⟩
  · intro p₁ p₂ h
    exact Subtype.ext (nativeZeroOpen.injective (Glue.inl_injective hl.injective hr.injective h))
  · intro c₁ c₂ h
    exact Subtype.ext (Glue.inr_injective hl.injective hr.injective h)
  · intro p c h
    obtain ⟨w, hw1, hw2⟩ :=
      (ComplexManifold.glue_inl_eq_inr_iff hl.injective hr.injective _ _).mp h
    let v : ResidueBoundary 0 0 × Collar := (zeroBoundary.symm w.1, w.2)
    have hvw : (zeroBoundary v.1, v.2) = w := by
      change (zeroBoundary (zeroBoundary.symm w.1), w.2) = w
      rw [Homeomorph.apply_symm_apply]
    have hv1 : p.val = residueEnd 0 0 v := by
      have e : nativeZeroOpen (residueEnd 0 0 v) = nativeZeroOpen p.val := by
        rw [zero_end, hvw]; exact hw1
      exact (nativeZeroOpen.injective e).symm
    have hv2 : c.val = residueCollar 0 0 v := by
      rw [zero_collar, hvw]
      exact hw2.symm
    have hlo : (D.normalForm 0).lo < (v.2 : ℝ) := by
      by_contra hle
      exact p.2 ⟨v, not_lt.mp hle, hv1.symm⟩
    have hhi : (v.2 : ℝ) < (D.normalForm 0).hi := by
      have h1 : ‖ToricCap.capHeight c.val‖ < (D.normalForm 0).hi := c.2
      rw [hv2, norm_capHeight_zeroCollar D] at h1
      exact h1
    refine ⟨⟨v, hlo, hhi⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact hv1.trans (congrArg (residueEnd 0 0) (shift_normalForm_zero D v).symm)
    · exact Subtype.ext hv2
  · apply Set.eq_univ_of_forall
    intro z
    rcases Glue.exists_rep z with ⟨y, rfl⟩ | ⟨c, hc, rfl⟩
    · by_cases hy : nativeZeroOpen.symm y ∈ (D.normalForm 0).openSet
      · left
        refine ⟨⟨_, hy⟩, ?_⟩
        change Glue.inl _ _ (nativeZeroOpen (nativeZeroOpen.symm y)) = _
        rw [Diffeomorph.apply_symm_apply]
      · right
        obtain ⟨v, hv, hvy⟩ : nativeZeroOpen.symm y ∈
            residueEnd 0 0 '' {q | (q.2:ℝ) ≤ (D.normalForm 0).lo} := not_not.mp hy
        have hv' : (v.2 : ℝ) ≤ (D.normalForm 0).lo := hv
        have hcap : residueCollar 0 0 v ∈ (D.normalForm 0).capSet := by
          change ‖ToricCap.capHeight (residueCollar 0 0 v)‖ < (D.normalForm 0).hi
          rw [norm_capHeight_zeroCollar D]
          linarith [(D.normalForm 0).lo_hi]
        refine ⟨⟨residueCollar 0 0 v, hcap⟩, ?_⟩
        have hy' : toricCuspCap.cuspEnd (zeroBoundary v.1, v.2) = y := by
          rw [← zero_end, hvy, Diffeomorph.apply_symm_apply]
        exact (congrArg (Glue.inr toricCuspCap.cuspEnd (toricCuspCap.shearedCollar 0))
          (zero_collar v)).trans ((Glue.inl_eq_inr _ _ _).symm.trans
            (congrArg (Glue.inl toricCuspCap.cuspEnd (toricCuspCap.shearedCollar 0)) hy'))
    · right
      have h0 : ToricCap.capHeight c = 0 := by
        by_contra hne
        obtain ⟨w, hw⟩ : c ∈ Set.range ToricCap.collar := by
          rw [range_collar]; exact hne
        exact hc ⟨w, (ToricCap.shearedCollar_zero toricCusp w).trans hw⟩
      refine ⟨⟨c, ?_⟩, rfl⟩
      change ‖ToricCap.capHeight c‖ < (D.normalForm 0).hi
      rw [h0, norm_zero]
      linarith [(D.normalForm 0).a_pos, (D.normalForm 0).a_lo, (D.normalForm 0).lo_hi]

private theorem zeroAssemblyMap_isLocalDiffeomorph (D : AnnularAttachment) :
    letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
    IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞ D.zeroAssemblyMap := by
  let _ : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  let _ : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  have hne := (D.normalForm 0).overlap_nonempty
  have : Nonempty (D.normalForm 0).openPart := ⟨(D.normalForm 0).left (Classical.arbitrary _)⟩
  have : Nonempty (D.normalForm 0).capPart := ⟨(D.normalForm 0).right (Classical.arbitrary _)⟩
  obtain ⟨-, -, -, hinl, hinr⟩ := (D.normalForm 0).manifold
  obtain ⟨hnl, hnr⟩ := native_inclusions_localDiffeo
  have hN : IsLocalDiffeomorph (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
      (nativeZeroOpen : (residueData (D.normalForm 0).r₁ (D.normalForm 0).r₂).OpenCenter → OpenCenter) :=
    nativeZeroOpen.isLocalDiffeomorph
  intro z
  rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
  · have h := IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_subtypeVal (D.normalForm 0).openPart x) (hg := hN x.val))
      (hg := hnl (nativeZeroOpen x.val))
    exact isLocalDiffeomorphAt_of_comp (f := D.zeroAssemblyMap) (hinl x) h
  · have h := IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_subtypeVal (D.normalForm 0).capPart y) (hg := hnr y.val)
    exact isLocalDiffeomorphAt_of_comp (f := D.zeroAssemblyMap) (hinr y) h

end AnnularAttachment

/-- The comparison of the normal form of the class `0` of an attachment with the closed center
`X_0`: the native open comparison on the open piece, the inclusion on the cap piece. -/
def zeroAssemblyComparison (D : AnnularAttachment) :
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  (D.normalForm 0).Space ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ ToricClosed 0 :=
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  (D.zeroAssemblyMap_isLocalDiffeomorph).diffeomorphOfBijective D.zeroAssemblyMap_bijective

/-- The comparison is the native open comparison on the open piece and the inclusion on the cap
piece; it covers the identity of the compactified base and preserves the orientations. -/
theorem zeroAssemblyComparison_values (D : AnnularAttachment) :
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  (∀ p : (D.normalForm 0).openPart,
    (zeroAssemblyComparison D).toHomeomorph (_root_.Glue.inl (D.normalForm 0).left (D.normalForm 0).right p)=
      toricCuspCap.inclusion 0 (nativeZeroOpen p.val)) ∧
  (∀ p : (D.normalForm 0).capPart,
    (zeroAssemblyComparison D).toHomeomorph (_root_.Glue.inr (D.normalForm 0).left (D.normalForm 0).right p)=
      toricCuspCap.capInclusion 0 p.val) ∧
  (∀ x, toricProjection 0 ((zeroAssemblyComparison D).toHomeomorph x)=(D.normalForm 0).projection x) ∧
  SmoothOrientation.Preserving (D.normalForm 0).orientation nativeOrientation (zeroAssemblyComparison D).toHomeomorph := by
  let _ : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  let _ : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  have : IsManifold (𝓘(ℝ,ModelSpace)) ∞ toricCuspCap.Cap := ToricCap.Cap.instIsManifold
  have : IsManifold (𝓘(ℝ,ModelSpace)) ∞ (ToricClosed 0) := toricSmoothZero.isManifold
  set E := D.normalForm 0 with hE
  set F := zeroAssemblyComparison D with hF
  refine ⟨fun p => rfl, fun p => rfl, fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := Glue.mk_surjective _ _ x
    rcases a with p | c
    · change (baseProjection (nativeZeroOpen p.val) : CompactBase) =
        ((residueData 0 0).baseProjection p.val : CompactBase)
      exact congrArg _ ((open_comparisons_base 0 0 0).2 p.val)
    · rfl
  · have hne := E.overlap_nonempty
    have : Nonempty E.openPart := ⟨E.left (Classical.arbitrary _)⟩
    have : Nonempty E.capPart := ⟨E.right (Classical.arbitrary _)⟩
    have := (residue_manifold E.r₁ E.r₂).1
    obtain ⟨-, -, hEM, hinl, hinr⟩ := E.manifold
    obtain ⟨hnl, hnr⟩ := native_inclusions_localDiffeo
    have hoE := E.orientation_inclusions
    have hoN := nativeOrientation_inclusions
    have hN : SmoothOrientation.Preserving (residueOrientation E.r₁ E.r₂) nativeOpenOrientation
        (nativeZeroOpen : (residueData E.r₁ E.r₂).OpenCenter → OpenCenter) := nativeZeroOpen_orientation
    have hNs : ContMDiff (𝓘(ℝ,ModelSpace)) (𝓘(ℝ,ModelSpace)) ∞
        (nativeZeroOpen : (residueData E.r₁ E.r₂).OpenCenter → OpenCenter) := nativeZeroOpen.contMDiff
    rcases Glue.exists_rep x with ⟨p, rfl⟩ | ⟨c, -, rfl⟩
    · have h1 := AnnularAttachment.preserving_comp_at
        (SmoothOrientation.restrict (residueOrientation E.r₁ E.r₂) E.openPart)
        (residueOrientation E.r₁ E.r₂) nativeOpenOrientation (f := Subtype.val) (g := nativeZeroOpen)
        (x := p) (contMDiff_subtype_val (U := E.openPart)).contMDiffAt hNs.contMDiffAt
        (SmoothOrientation.restrict_inclusion _ _ _) (hN _)
      have h2 := AnnularAttachment.preserving_comp_at
        (SmoothOrientation.restrict (residueOrientation E.r₁ E.r₂) E.openPart)
        nativeOpenOrientation nativeOrientation (f := nativeZeroOpen ∘ Subtype.val)
        (g := toricCuspCap.inclusion 0) (x := p)
        (hNs.contMDiffAt.comp p (contMDiff_subtype_val (U := E.openPart)).contMDiffAt)
        (hnl _).contMDiffAt h1 (hoN.1 _)
      exact (SmoothOrientation.preserving_comp_iff_at
        (SmoothOrientation.restrict (residueOrientation E.r₁ E.r₂) E.openPart) E.orientation
        nativeOrientation (f := _root_.Glue.inl E.left E.right) (g := F.toHomeomorph)
        (hinl p).contMDiffAt F.contMDiff.contMDiffAt (hoE.1 p)).mpr h2
    · have h2 := AnnularAttachment.preserving_comp_at
        (SmoothOrientation.restrict nativeCapOrientation E.capPart)
        nativeCapOrientation nativeOrientation (f := Subtype.val)
        (g := toricCuspCap.capInclusion 0) (x := c)
        (contMDiff_subtype_val (U := E.capPart)).contMDiffAt
        (hnr _).contMDiffAt (SmoothOrientation.restrict_inclusion _ _ _) (hoN.2 _)
      exact (SmoothOrientation.preserving_comp_iff_at
        (SmoothOrientation.restrict nativeCapOrientation E.capPart) E.orientation
        nativeOrientation (f := _root_.Glue.inr E.left E.right) (g := F.toHomeomorph)
        (hinr c).contMDiffAt F.contMDiff.contMDiffAt (hoE.2 c)).mpr h2

/-- The comparison preserves the divisor strata. -/
private theorem zeroAssemblyComparison_divisor (D : AnnularAttachment) (y : (D.normalForm 0).Space)
    (k : ℕ) :
    letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
    (zeroAssemblyComparison D).toHomeomorph y ∈ nativeDivisorStratum k ↔
      y ∈ (D.normalForm 0).DivisorStratum k := by
  let _ : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  constructor
  · rintro ⟨c, hc, hcy⟩
    have h0 : ToricCap.capHeight c = 0 := crossingAt_zero hc
    have hcap : c ∈ (D.normalForm 0).capSet := by
      change ‖ToricCap.capHeight c‖ < (D.normalForm 0).hi
      rw [h0, norm_zero]
      linarith [(D.normalForm 0).a_pos, (D.normalForm 0).a_lo, (D.normalForm 0).lo_hi]
    refine ⟨⟨c, hcap⟩, hc, ?_⟩
    apply (zeroAssemblyComparison D).toHomeomorph.injective
    rw [(zeroAssemblyComparison_values D).2.1]
    exact hcy
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.val, hp, ((zeroAssemblyComparison_values D).2.1 p).symm⟩

/-- **The exact native receipt.** An attachment whose full defect class has coordinates `(0, b)`
is, by an orientation-preserving diffeomorphism over the compactified base respecting the divisor
strata, the closed center `X_0`; away from the fixed points and the cusp it is
`[b, x] ↦ [b, S_z x + h(b)]`. -/
theorem exact_native_smooth_receipt (D : AnnularAttachment) (b : ℤ)
    (hsigma : integralCoinvariantCoordinates D.sigma=(0,b)) :
  letI : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  ∃ z n₁ n₂ : ℤ, ∃ h : SmoothTranslationLift,
    z=4*D.r₁+3*D.r₂ ∧ D.TransportedMarks z n₁ n₂ h ∧
    ∃ F : D.Space ≃ₘ^∞⟮𝓘(ℝ,ModelSpace),𝓘(ℝ,ModelSpace)⟯ ToricClosed 0,
      SmoothOrientation.Preserving D.orientation nativeOrientation F ∧
      (∀ x, toricProjection 0 (F x)=D.projection x) ∧
      (∀ x k, F x ∈ nativeDivisorStratum k ↔ x ∈ D.DivisorStratum k) ∧
      ∃ U : Set UpperHalfPlane, IsOpen U ∧
        (∀ b, (∃ g : Γ, a₁ • (g • b)=g • b ∨ a₂ • (g • b)=g • b) → b ∈ U) ∧
        (∀ g : Γ, ∀ b ∈ U, g • b ∈ U) ∧
        ∀ b ∈ U, ∀ x : Fin 4 → ℝ,
          ∃ p : D.openPart, p.val=(residueData D.r₁ D.r₂).openCenterMk (b,x) ∧
            F (_root_.Glue.inl D.left D.right p)=
              toricCuspCap.inclusion 0 (openCenterMk (b,(realMat (shearMatrix z)).mulVec x+h.lift b)) := by
  let _ : ChartedSpace ModelSpace (ToricClosed 0) := toricSmoothZero.chartedSpace
  have : IsManifold (𝓘(ℝ,ModelSpace)) ∞ (ToricClosed 0) := toricSmoothZero.isManifold
  have hl0 : D.lambda 0 = 0 := by
    have h := D.sigma_coordinates
    rw [hsigma] at h
    exact (Prod.mk.inj h).1.symm
  have key := (AnnularAttachment.smooth_normal_form D).2
  rw [hl0] at key
  obtain ⟨z, n₁, n₂, h, hz, hm, F, hFo, hFp, hFs, U, hU, hU1, hU2, hU3⟩ := key
  have hG := zeroAssemblyComparison_values D
  have hDM := D.manifold.2.2.1
  have hEM := (D.normalForm 0).manifold.2.2.1
  refine ⟨z, n₁, n₂, h, hz, hm, F.trans (zeroAssemblyComparison D), fun x => ?_, fun x => ?_,
    fun x k => ?_, U, hU, hU1, hU2, fun b hb x => ?_⟩
  · exact AnnularAttachment.preserving_comp_at D.orientation (D.normalForm 0).orientation
      nativeOrientation (f := F) (g := (zeroAssemblyComparison D).toHomeomorph) (x := x) F.contMDiff.contMDiffAt
      (zeroAssemblyComparison D).contMDiff.contMDiffAt (hFo x) (hG.2.2.2 (F x))
  · exact (hG.2.2.1 (F x)).trans (hFp x)
  · rw [← hFs x k]
    exact zeroAssemblyComparison_divisor D (F x) k
  · obtain ⟨p, hp, q, hq, hFq⟩ := hU3 b hb x
    refine ⟨p, hp, ?_⟩
    change (zeroAssemblyComparison D).toHomeomorph (F (_root_.Glue.inl D.left D.right p)) = _
    rw [hFq, hG.1 q, hq, nativeZeroOpen_point]

/-- An attachment whose translated meridian has charge `-1` has full defect class `(0, b)`. -/
theorem signed_minus_one_full_defect (D : AnnularAttachment)
    (hp : residueCharacter D.r₁ D.r₂ (translatedMeridian D.r₁ D.r₂ D.lambda)=Multiplicative.ofAdd (-1)) :
  ∃ b : ℤ, integralCoinvariantCoordinates D.sigma=(0,b) := by
  refine ⟨D.lambda 1, ?_⟩
  rw [D.sigma_coordinates]
  rw [(signed_attachment_charge D.r₁ D.r₂ D.lambda).1] at hp
  have h1 : 12 * D.lambda 0 - 1 = -1 := Multiplicative.ofAdd.injective hp
  have h0 : D.lambda 0 = 0 := by omega
  rw [h0]

end Receipt

end Center.Native.Algebra.SmoothFillingGauge
