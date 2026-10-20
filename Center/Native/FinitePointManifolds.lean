/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Center.Native.FinitePointMappingTori

/-!
# The two finite cone-point quotients as manifolds

The torus `T⁴ = (ℝ/ℤ)⁴` carries the atlas transported from `ℝ⁴` along the covering by the
lattice translations, and the quotient `Sᵢ = T⁴/Cᵢ` the atlas transported from the torus along
the orbit covering (P003: the quotient restrictions of the orbit map on neighbourhoods with
disjoint translates are the charts).  Both are analytic manifolds: the deck transformations are
translations of `ℝ⁴` and the affine maps `x ↦ Aᵢ x + vᵢ/mᵢ` of the torus.  `Sᵢ` is compact,
connected, second countable and Hausdorff.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint SingularIntegralCohomology IntegralCellularCohomology
  OrientedManifoldCohomology
open scoped Manifold ContDiff

namespace Center.Native.FinitePoint.Manifolds

/-- The atlas of the torus transported from `ℝ⁴`. -/
instance torusAtlas : ChartedSpace (Fin 4 → ℝ) (torus 4) :=
  EquivariantQuotientGeometry.unitTorusAtlas 4

/-- The torus is an analytic manifold. -/
instance torusSmooth : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ⊤ (torus 4) :=
  EquivariantQuotientGeometry.unitTorusSmooth 4

/-- The affine map `x ↦ A x + v/m` of the torus lifts to the affine map of `ℝ⁴`. -/
theorem affineCap_unitTorusMk (A : Center.Native.M4) (v : Center.Native.Λ) (m : ℕ)
    (x : Fin 4 → ℝ) :
    Center.Native.affineCap A v m (EquivariantQuotientGeometry.unitTorusMk 4 x) =
      EquivariantQuotientGeometry.unitTorusMk 4
        ((A.map (Int.cast : ℤ → ℝ)).mulVec x + fun i => (v i : ℝ) / m) := by
  change Center.Native.affineCap A v m (Center.Native.toTorus x) =
    Center.Native.toTorus ((A.map (Int.cast : ℤ → ℝ)).mulVec x + fun i => (v i : ℝ) / m)
  rw [Center.Native.affineCap, Center.Native.intAct_toTorus, Center.Native.capTranslation]
  funext i
  simp [Center.Native.toTorus]

/-- The affine maps `x ↦ A x + v/m` of the torus are analytic. -/
theorem contMDiff_affineCap (A : Center.Native.M4) (v : Center.Native.Λ) (m : ℕ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ⊤ (Center.Native.affineCap A v m) :=
  EquivariantQuotientGeometry.unitTorus_contMDiff_of_lift 4 ⊤
    (L := fun x => (A.map (Int.cast : ℤ → ℝ)).mulVec x + fun i => (v i : ℝ) / m)
    ((LinearMap.toContinuousLinearMap (A.map (Int.cast : ℤ → ℝ)).mulVecLin).contDiff.add
      contDiff_const)
    (affineCap_unitTorusMk A v m)

/-- The action of `Cᵢ` on the torus is by analytic maps. -/
theorem contMDiff_cyclicAction (i : Fin 2) (g : Multiplicative (ZMod (order i))) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ⊤ (fun x : Center.Native.Torus 4 => g • x) := by
  have hg : g = Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod (order i)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  have hfun : (fun x : Center.Native.Torus 4 => g • x) =
      (generatorMap i)^[(Multiplicative.toAdd g).val] := by
    funext x
    change cyclicAction i g x = _
    have h1 : cyclicAction i g x = cyclicAction i
        (Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod (order i))) x := by
      rw [← hg]
    rw [h1, cyclicAction_nat, generatorMap_iterate]
    congr 2
    funext j
    ring
  rw [hfun]
  induction (Multiplicative.toAdd g).val with
  | zero => exact contMDiff_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (contMDiff_affineCap _ _ _).comp ih

/-- The atlas of `Sᵢ` transported from the torus along the orbit covering. -/
instance spaceAtlas (i : Fin 2) : ChartedSpace (Fin 4 → ℝ) (Space i) :=
  EquivariantQuotientGeometry.quotientAtlas _ (E := Fin 4 → ℝ) (cyclicAction_free i)

/-- `Sᵢ` is an analytic manifold: the deck transformations are the affine maps of the torus. -/
instance spaceSmooth (i : Fin 2) : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ⊤ (Space i) :=
  CoveringQuotient.isManifold (EquivariantQuotientGeometry.finiteFreeCover _ (cyclicAction_free i))
    ⊤ (contMDiff_cyclicAction i)

/-- `Sᵢ` is second countable. -/
instance spaceSecondCountable (i : Fin 2) : SecondCountableTopology (Space i) :=
  ContinuousConstSMul.secondCountableTopology

/-- `Sᵢ` is Hausdorff. -/
instance spaceT2 (i : Fin 2) : T2Space (Space i) :=
  inferInstance

/-! ## The fixed and rotating planes of the monodromy -/

/-- The real monodromy `Aᵢ ⊗ ℝ` as an endomorphism of `ℝ⁴`. -/
abbrev realLin (i : Fin 2) : Module.End ℝ (Fin 4 → ℝ) :=
  Matrix.toLin' ((matrix i).map (Int.castRingHom ℝ))

theorem realLin_pow_order (i : Fin 2) : realLin i ^ order i = 1 := by
  rw [realLin, ← Matrix.toLin'_pow, ← RingHom.mapMatrix_apply, ← map_pow, matrix_order,
    map_one, Matrix.toLin'_one]
  rfl

theorem order_eq_succ (i : Fin 2) : order i = (order i - 1) + 1 :=
  (Nat.sub_add_cancel (order_pos i)).symm

theorem sum_pow_succ (i : Fin 2) :
    ∑ x ∈ Finset.range (order i), realLin i ^ (x + 1) =
      ∑ j ∈ Finset.range (order i), realLin i ^ j := by
  have h := realLin_pow_order i
  rw [order_eq_succ i] at h ⊢
  rw [Finset.sum_range_succ, h, Finset.sum_range_succ' (fun j => realLin i ^ j), pow_zero]

/-- The averaging operator `(1/mᵢ) ∑ⱼ Aᵢʲ`, the projection onto the fixed plane along the rotating
plane. -/
def averaging (i : Fin 2) : Module.End ℝ (Fin 4 → ℝ) :=
  (order i : ℝ)⁻¹ • ∑ j ∈ Finset.range (order i), Matrix.toLin' ((matrix i).map (Int.castRingHom ℝ)) ^ j

theorem realLin_mul_sum (i : Fin 2) :
    realLin i * ∑ j ∈ Finset.range (order i), realLin i ^ j =
      ∑ j ∈ Finset.range (order i), realLin i ^ j := by
  rw [Finset.mul_sum]
  simp only [← pow_succ']
  exact sum_pow_succ i

theorem realLin_mul_averaging (i : Fin 2) : realLin i * averaging i = averaging i := by
  rw [averaging, mul_smul_comm, realLin_mul_sum]

theorem sum_mul_realLin (i : Fin 2) :
    (∑ j ∈ Finset.range (order i), realLin i ^ j) * realLin i =
      ∑ j ∈ Finset.range (order i), realLin i ^ j := by
  rw [Finset.sum_mul]
  simp only [← pow_succ]
  exact sum_pow_succ i

theorem averaging_mul_realLin (i : Fin 2) : averaging i * realLin i = averaging i := by
  rw [averaging, smul_mul_assoc, sum_mul_realLin]

theorem averaging_mul_realLin_pow (i : Fin 2) (j : ℕ) : averaging i * realLin i ^ j = averaging i := by
  induction j with
  | zero => rw [pow_zero, mul_one]
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, averaging_mul_realLin]

theorem averaging_idem (i : Fin 2) : averaging i * averaging i = averaging i := by
  conv_lhs => rw [show averaging i * averaging i = averaging i *
    ((order i : ℝ)⁻¹ • ∑ j ∈ Finset.range (order i), realLin i ^ j) from rfl]
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [averaging_mul_realLin_pow]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (order_pos i).ne'), one_smul]

/-- The fixed plane of the monodromy, the image of the averaging operator. -/
abbrev fixedPlane (i : Fin 2) : Submodule ℝ (Fin 4 → ℝ) :=
  (averaging i).range

/-- The rotating plane of the monodromy, the kernel of the averaging operator. -/
abbrev rotatingPlane (i : Fin 2) : Submodule ℝ (Fin 4 → ℝ) :=
  (averaging i).ker

/-- The fixed plane is the fixed space of the monodromy. -/
theorem mem_fixedPlane_iff (i : Fin 2) (x : Fin 4 → ℝ) : x ∈ fixedPlane i ↔ realLin i x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (realLin_mul_averaging i) y
  · intro hx
    refine ⟨x, ?_⟩
    have hpow : ∀ j : ℕ, (realLin i ^ j) x = x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
    rw [averaging, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast (order_pos i).ne'), one_smul]

/-- The fixed and rotating planes are complementary. -/
theorem planes_complement (i : Fin 2) : IsCompl (fixedPlane i) (rotatingPlane i) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hx
    rw [LinearMap.mem_ker] at hx
    rw [← hx]
    exact (LinearMap.congr_fun (averaging_idem i) y).symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨averaging i x, ⟨x, rfl⟩, x - averaging i x, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, averaging_idem, sub_self]

/-- The fixed plane as the span of its two generators. -/
theorem fixedPlane_eq_span (i : Fin 2) :
    fixedPlane i = Submodule.span ℝ (Set.range ![(fun j => ((sign i * translation i j : ℤ) : ℝ)), ![0, 0, 0, 1]]) := by
  apply le_antisymm
  · intro x hx
    rw [mem_fixedPlane_iff] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    have h3 := congrFun hx 3
    have hw : x = x 0 • (fun j => ((sign i * translation i j : ℤ) : ℝ)) + x 3 • ![0, 0, 0, 1] := by
      fin_cases i <;>
        simp [realLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          Matrix.map_apply, matrix, Center.Native.A₁, Center.Native.A₂] at h0 h1 h2 h3 <;>
        funext j <;> fin_cases j <;>
        simp [translation, sign, Center.Native.v₁, Center.Native.v₂, Center.Native.ε,
          Center.Native.ε'] <;>
        linarith
    rw [hw]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, mem_fixedPlane_iff]
    fin_cases k <;> fin_cases i <;> funext j <;> fin_cases j <;>
      simp [realLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Matrix.map_apply, matrix, Center.Native.A₁, Center.Native.A₂, translation, sign,
        Center.Native.v₁, Center.Native.v₂, Center.Native.ε, Center.Native.ε'] <;> norm_num

/-- The two generators of the fixed plane are independent. -/
theorem fixedPlane_generators_linearIndependent (i : Fin 2) :
    LinearIndependent ℝ ![(fun j => ((sign i * translation i j : ℤ) : ℝ)), ![0, 0, 0, 1]] := by
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 3
    simp at this
  · intro a h
    have := congrFun h 0
    fin_cases i <;> simp [translation, sign, Center.Native.v₁, Center.Native.v₂, Center.Native.ε,
      Center.Native.ε'] at this

/-- Both planes are two-dimensional. -/
theorem planes_dimension (i : Fin 2) :
    Module.finrank ℝ (fixedPlane i)=2 ∧ Module.finrank ℝ (rotatingPlane i)=2 := by
  have h1 : Module.finrank ℝ (fixedPlane i) = 2 := by
    rw [fixedPlane_eq_span, finrank_span_eq_card (fixedPlane_generators_linearIndependent i)]
    rfl
  refine ⟨h1, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker (averaging i)
  rw [Module.finrank_fin_fun] at h
  change Module.finrank ℝ (fixedPlane i) + Module.finrank ℝ (rotatingPlane i) = 4 at h
  omega

end Center.Native.FinitePoint.Manifolds

end
