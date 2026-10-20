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

/-! ## The complex structure commuting with the monodromy -/

/-- The quarter turn of the rotating plane: `(2 Aᵢ + 1)/√3` for order three (where `Aᵢ` rotates by a
third of a turn), `Aᵢ` itself for order four. -/
def rotatingQuarter (i : Fin 2) : Module.End ℝ (Fin 4 → ℝ) :=
  if i = 0 then (Real.sqrt 3)⁻¹ • ((2 : ℝ) • realLin i + 1) else realLin i

theorem rotatingQuarter_apply (i : Fin 2) (x : Fin 4 → ℝ) :
    rotatingQuarter i x = if i=0 then
      (Real.sqrt 3)⁻¹ • ((2 : ℝ) • ((matrix i).map (Int.castRingHom ℝ)).mulVec x + x)
    else ((matrix i).map (Int.castRingHom ℝ)).mulVec x := by
  unfold rotatingQuarter
  split_ifs <;> simp [realLin, Matrix.toLin'_apply]

theorem realLin_mem_rotatingPlane (i : Fin 2) {x : Fin 4 → ℝ} (hx : x ∈ rotatingPlane i) :
    realLin i x ∈ rotatingPlane i := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← Module.End.mul_apply, averaging_mul_realLin, hx]

theorem rotatingQuarter_mem (i : Fin 2) {x : Fin 4 → ℝ} (hx : x ∈ rotatingPlane i) :
    rotatingQuarter i x ∈ rotatingPlane i := by
  unfold rotatingQuarter
  split_ifs
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (realLin_mem_rotatingPlane i hx)) hx)
  · exact realLin_mem_rotatingPlane i hx

/-- The quarter turn restricted to the rotating plane. -/
def rotatingStructure (i : Fin 2) : rotatingPlane i →ₗ[ℝ] rotatingPlane i :=
  (rotatingQuarter i).restrict (fun _ hx => rotatingQuarter_mem i hx)

theorem rotatingStructure_val (i : Fin 2) (x : rotatingPlane i) :
    (rotatingStructure i x : Fin 4 → ℝ) = rotatingQuarter i x.val :=
  rfl

/-- The quarter turn of the fixed plane in the basis `b`: `b₀ ↦ b₁ ↦ -b₀`. -/
def fixedStructure (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    fixedPlane i →ₗ[ℝ] fixedPlane i :=
  b.constr ℝ ![b 1, -(b 0)]

theorem fixedStructure_zero (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    fixedStructure i b (b 0) = b 1 := by
  rw [fixedStructure, Module.Basis.constr_basis]; rfl

theorem fixedStructure_one (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    fixedStructure i b (b 1) = -(b 0) := by
  rw [fixedStructure, Module.Basis.constr_basis]; rfl

/-- The decomposition `ℝ⁴ = fixed plane ⊕ rotating plane`. -/
abbrev planesEquiv (i : Fin 2) : (fixedPlane i × rotatingPlane i) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  Submodule.prodEquivOfIsCompl _ _ (planes_complement i)

/-- The complex structure `J` on `ℝ⁴`: the quarter turn `b₀ ↦ b₁` of the fixed plane in the basis
`b` and the quarter turn `(2 Aᵢ + 1)/√3`, resp. `Aᵢ`, of the rotating plane. -/
def complexStructure (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    Module.End ℝ (Fin 4 → ℝ) :=
  (planesEquiv i).toLinearMap ∘ₗ (LinearMap.prodMap (fixedStructure i b) (rotatingStructure i)) ∘ₗ
    (planesEquiv i).symm.toLinearMap

theorem complexStructure_apply_fixed (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i))
    (p : fixedPlane i) : complexStructure i b p.val = (fixedStructure i b p).val := by
  simp [complexStructure]

theorem complexStructure_apply_rotating (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i))
    (q : rotatingPlane i) : complexStructure i b q.val = (rotatingStructure i q).val := by
  simp [complexStructure]

theorem complexStructure_apply (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i))
    (p : fixedPlane i) (q : rotatingPlane i) :
    complexStructure i b (p.val + q.val) = (fixedStructure i b p).val + (rotatingStructure i q).val := by
  rw [map_add, complexStructure_apply_fixed, complexStructure_apply_rotating]

/-- `J` is the quarter turn `b₀ ↦ b₁ ↦ -b₀` on the fixed plane. -/
theorem complexStructure_fixed (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    complexStructure i b (b 0).val=(b 1).val ∧ complexStructure i b (b 1).val=-(b 0).val := by
  rw [complexStructure_apply_fixed, complexStructure_apply_fixed, fixedStructure_zero,
    fixedStructure_one]
  exact ⟨rfl, rfl⟩

/-- `J` is the quarter turn of the rotating plane. -/
theorem complexStructure_rotating (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i))
    (x : rotatingPlane i) :
    complexStructure i b x.val = if i=0 then
      (Real.sqrt 3)⁻¹ • ((2 : ℝ) • ((matrix i).map (Int.castRingHom ℝ)).mulVec x.val + x.val)
    else ((matrix i).map (Int.castRingHom ℝ)).mulVec x.val := by
  rw [complexStructure_apply_rotating, rotatingStructure_val, rotatingQuarter_apply]

/-- `F² = -1` on the fixed plane. -/
theorem fixedStructure_sq (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) (p : fixedPlane i) :
    fixedStructure i b (fixedStructure i b p) = -p := by
  have h : fixedStructure i b ∘ₗ fixedStructure i b = -LinearMap.id := by
    apply b.ext
    intro j
    fin_cases j
    · simp [fixedStructure_zero, fixedStructure_one]
    · simp [fixedStructure_zero, fixedStructure_one]
  exact LinearMap.congr_fun h p

/-- On the rotating plane of order three, `1 + A + A² = 0`. -/
theorem rotating_three (x : Fin 4 → ℝ) (hx : x ∈ rotatingPlane 0) :
    x + realLin 0 x + realLin 0 (realLin 0 x) = 0 := by
  rw [LinearMap.mem_ker, averaging] at hx
  have h3 : order 0 = 3 := rfl
  rw [h3] at hx
  simp only [LinearMap.smul_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, pow_two] at hx
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

/-- On the rotating plane of order four, `1 + A + A² + A³ = 0`. -/
theorem rotating_four (x : Fin 4 → ℝ) (hx : x ∈ rotatingPlane 1) :
    x + realLin 1 x + realLin 1 (realLin 1 x) + realLin 1 (realLin 1 (realLin 1 x)) = 0 := by
  rw [LinearMap.mem_ker, averaging] at hx
  have h4 : order 1 = 4 := rfl
  rw [h4] at hx
  simp only [LinearMap.smul_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_succ] at hx
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

/-- `A₂ + 1` is invertible: `det (A₂ + 1) = 8`. -/
theorem realLin_one_add_injective :
    Function.Injective ((1 : Module.End ℝ (Fin 4 → ℝ)) + realLin 1) := by
  intro x y hxy
  have hM : ((matrix 1 + 1).map (Int.castRingHom ℝ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have : (matrix 1 + 1).det = 8 := by decide
    rw [this]
    norm_num
  have h : ((matrix 1 + 1).map (Int.castRingHom ℝ)).mulVec (x - y) = 0 := by
    rw [Matrix.map_add _ (fun _ _ => map_add _ _ _), Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _),
      Matrix.add_mulVec, Matrix.one_mulVec]
    have := sub_eq_zero.mpr hxy
    rw [← map_sub, LinearMap.add_apply, Module.End.one_apply] at this
    rw [add_comm]
    exact this
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hM h)

theorem rotatingQuarter_zero_apply (x : Fin 4 → ℝ) :
    rotatingQuarter 0 x = (Real.sqrt 3)⁻¹ • ((2 : ℝ) • realLin 0 x + x) := by
  simp [rotatingQuarter]

theorem rotatingQuarter_one_apply (x : Fin 4 → ℝ) : rotatingQuarter 1 x = realLin 1 x := by
  simp [rotatingQuarter]

/-- `((2A + 1)/√3)² = -1` on the rotating plane of order three. -/
theorem rotatingQuarter_sq_zero (q : rotatingPlane 0) :
    rotatingQuarter 0 (rotatingQuarter 0 q.val) = -q.val := by
  have h := rotating_three q.val q.property
  have hw : realLin 0 (realLin 0 q.val) = -(q.val + realLin 0 q.val) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  set s := (Real.sqrt 3)⁻¹ with hs_def
  have hs : s * s = 3⁻¹ := by
    rw [hs_def, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have e1 : rotatingQuarter 0 (rotatingQuarter 0 q.val) =
      (s * s) • ((4 : ℝ) • realLin 0 (realLin 0 q.val) + (4 : ℝ) • realLin 0 q.val + q.val) := by
    rw [rotatingQuarter_zero_apply, rotatingQuarter_zero_apply, map_smul, map_add, map_smul]
    module
  rw [e1, hs, hw]
  module

/-- `A² = -1` on the rotating plane of order four. -/
theorem rotatingQuarter_sq_one (q : rotatingPlane 1) :
    rotatingQuarter 1 (rotatingQuarter 1 q.val) = -q.val := by
  have h := rotating_four q.val q.property
  rw [rotatingQuarter_one_apply, rotatingQuarter_one_apply]
  apply realLin_one_add_injective
  rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.one_apply,
    map_neg]
  have h' : realLin 1 (realLin 1 q.val) + realLin 1 (realLin 1 (realLin 1 q.val)) =
      -(q.val + realLin 1 q.val) := by
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  rw [h', neg_add]

/-- `R² = -1` on the rotating plane. -/
theorem rotatingStructure_sq (i : Fin 2) (q : rotatingPlane i) :
    rotatingStructure i (rotatingStructure i q) = -q := by
  apply Subtype.ext
  rw [rotatingStructure_val, rotatingStructure_val, Submodule.coe_neg]
  fin_cases i
  · exact rotatingQuarter_sq_zero q
  · exact rotatingQuarter_sq_one q

/-- `J² = -1`. -/
theorem complexStructure_square (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    complexStructure i b ^ 2 = -1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨⟨p, q⟩, rfl⟩ := (planesEquiv i).surjective x
  rw [Submodule.coe_prodEquivOfIsCompl', pow_two, Module.End.mul_apply, complexStructure_apply,
    complexStructure_apply, fixedStructure_sq, rotatingStructure_sq, Submodule.coe_neg,
    Submodule.coe_neg, LinearMap.neg_apply, Module.End.one_apply, neg_add]

/-- `J` commutes with the monodromy. -/
theorem complexStructure_commute (i : Fin 2) (b : Module.Basis (Fin 2) ℝ (fixedPlane i)) :
    Commute (complexStructure i b) (Matrix.toLin' ((matrix i).map (Int.castRingHom ℝ))) := by
  change complexStructure i b * realLin i = realLin i * complexStructure i b
  apply LinearMap.ext
  intro x
  obtain ⟨⟨p, q⟩, rfl⟩ := (planesEquiv i).surjective x
  rw [Submodule.coe_prodEquivOfIsCompl', Module.End.mul_apply, Module.End.mul_apply]
  -- `A` fixes the fixed plane and preserves the rotating plane
  have hp : realLin i p.val = p.val := (mem_fixedPlane_iff i p.val).mp p.property
  have hAq : realLin i q.val ∈ rotatingPlane i := realLin_mem_rotatingPlane i q.property
  have hFp : realLin i (fixedStructure i b p).val = (fixedStructure i b p).val :=
    (mem_fixedPlane_iff i _).mp (fixedStructure i b p).property
  have hcomm : realLin i (rotatingQuarter i q.val) = rotatingQuarter i (realLin i q.val) := by
    unfold rotatingQuarter
    split_ifs
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, map_smul, map_add]
    · rfl
  simp only
  rw [map_add, hp, complexStructure_apply i b p ⟨realLin i q.val, hAq⟩, complexStructure_apply,
    map_add, hFp, rotatingStructure_val, rotatingStructure_val, hcomm]

/-! ## The orientation of the torus and of the quotients -/

instance orientationOrderNeZero (i : Fin 2) : NeZero (order i) :=
  ⟨by change (if i = 0 then 3 else 4) ≠ 0; split <;> norm_num⟩

theorem realMatrix_det (i : Fin 2) : ((matrix i).map (Int.cast : ℤ → ℝ)).det = 1 := by
  rw [show (matrix i).map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix (matrix i) from rfl,
    ← RingHom.map_det, matrix_det, map_one]

/-- The linear part `Aᵢ ⊗ ℝ` of the affine lift of the generator. -/
def affineLinearLift (i : Fin 2) : OrientedManifoldCohomology.Euclidean4 ≃L[ℝ] OrientedManifoldCohomology.Euclidean4 :=
  LinearEquiv.toContinuousLinearEquiv (Matrix.toLinearEquiv' ((matrix i).map (Int.cast : ℤ → ℝ))
    (Matrix.invertibleOfIsUnitDet _ (by rw [realMatrix_det]; exact isUnit_one)))

theorem affineLinearLift_apply (i : Fin 2) (x : OrientedManifoldCohomology.Euclidean4) : affineLinearLift i x = ((matrix i).map (Int.cast : ℤ → ℝ)).mulVec x :=
  rfl

theorem affineLinearLift_det (i : Fin 2) : (affineLinearLift i).toLinearEquiv.toLinearMap.det = 1 := by
  change LinearMap.det (Matrix.toLin' ((matrix i).map (Int.cast : ℤ → ℝ))) = 1
  rw [LinearMap.det_toLin', realMatrix_det]

/-- The affine lift `x ↦ Aᵢ x + vᵢ/mᵢ` of the generator to `ℝ⁴`. -/
def affineLift (i : Fin 2) : OrientedManifoldCohomology.Euclidean4 ≃ₜ OrientedManifoldCohomology.Euclidean4 :=
  OrientedManifoldCohomology.affineHomeomorph (affineLinearLift i) (fun j => (translation i j : ℝ) / (order i : ℝ))

/-- The generator `gᵢ` of the action. -/
def generatorHomeomorph (i : Fin 2) : torus 4 ≃ₜ torus 4 :=
  cyclicAction i (Multiplicative.ofAdd (1 : ZMod (order i)))

theorem generatorHomeomorph_apply (i : Fin 2) (t : torus 4) : generatorHomeomorph i t = generatorMap i t := by
  have h := cyclicAction_nat i 1 t
  rw [Nat.cast_one] at h
  rw [generatorHomeomorph, h, ← Function.iterate_one (generatorMap i), generatorMap_iterate]
  congr 2
  funext j
  ring

theorem affineLift_square (i : Fin 2) (x : OrientedManifoldCohomology.Euclidean4) : OrientedManifoldCohomology.euclideanTorusProjection (affineLift i x) = generatorHomeomorph i (OrientedManifoldCohomology.euclideanTorusProjection x) := by
  rw [generatorHomeomorph_apply]
  exact (affineCap_unitTorusMk (matrix i) (translation i) (order i) x).symm

theorem relativeHomologyEquiv_homeomorphLocalMap {X : TopCat.{0}} (F : X ≃ₜ X) (x : X) (n : ℕ)
    (a : relativeHomology X ({x}ᶜ) n) :
    OrientedManifoldCohomology.relativeHomologyEquiv X ({F x}ᶜ) n
        (OrientedManifoldCohomology.homeomorphLocalMap n F x a) =
      RelativeSingularHomology.relativeHomologyMap (F : C(X, X))
        (OrientedManifoldCohomology.homeomorph_mapsTo_compl_singleton F x) n
        (OrientedManifoldCohomology.relativeHomologyEquiv X ({x}ᶜ) n a) :=
  OrientedManifoldCohomology.relativeHomologyEquiv_relativeMap _ _ _ _ n a

/-- The local map of a composite of homeomorphisms is the composite of the local maps. -/
theorem homeomorphLocalMap_mul {X : TopCat.{0}} (F G : X ≃ₜ X) (x : X) (n : ℕ)
    (a : relativeHomology X ({x}ᶜ) n) :
    OrientedManifoldCohomology.homeomorphLocalMap n (F * G) x a =
      OrientedManifoldCohomology.homeomorphLocalMap n F (G x)
        (OrientedManifoldCohomology.homeomorphLocalMap n G x a) := by
  have h1 := relativeHomologyEquiv_homeomorphLocalMap (F * G) x n a
  have h2 := relativeHomologyEquiv_homeomorphLocalMap F (G x) n
    (OrientedManifoldCohomology.homeomorphLocalMap n G x a)
  have h3 := relativeHomologyEquiv_homeomorphLocalMap G x n a
  apply (OrientedManifoldCohomology.relativeHomologyEquiv X ({F (G x)}ᶜ) n).injective
  refine (h1.trans ?_).trans h2.symm
  rw [h3, RelativeSingularHomology.relativeHomologyMap_comp_apply (G : C(X, X)) (F : C(X, X)) _ _
    ((OrientedManifoldCohomology.homeomorph_mapsTo_compl_singleton F (G x)).comp
      (OrientedManifoldCohomology.homeomorph_mapsTo_compl_singleton G x))]
  rfl

theorem homeomorphLocalMap_one {X : TopCat.{0}} (x : X) (n : ℕ) (a : relativeHomology X ({x}ᶜ) n) :
    OrientedManifoldCohomology.homeomorphLocalMap n (1 : X ≃ₜ X) x a = a := by
  have h1 := relativeHomologyEquiv_homeomorphLocalMap (1 : X ≃ₜ X) x n a
  apply (OrientedManifoldCohomology.relativeHomologyEquiv X ({x}ᶜ) n).injective
  refine h1.trans ?_
  exact LinearMap.congr_fun (RelativeSingularHomology.relativeHomologyMap_id _ n) _

theorem cast_linearMap_apply {M : Type} [AddCommGroup M] [Module ℤ M] {Y : TopCat.{0}} {n : ℕ}
    {y y' : Y} (h : y' = y) (L : M →ₗ[ℤ] relativeHomology Y ({y'}ᶜ) n) (a : M) :
    (cast (congrArg (fun y => M →ₗ[ℤ] relativeHomology Y ({y}ᶜ) n) h) L) a =
      cast (congrArg (fun y => relativeHomology Y ({y}ᶜ) n) h) (L a) := by
  subst h
  rfl

theorem eq_of_cast_eq {Y : TopCat.{0}} {n : ℕ} (o : Orientation Y n) {y y' : Y} (h : y' = y)
    (b : relativeHomology Y ({y'}ᶜ) n) (k : ℤ)
    (hb : cast (congrArg (fun y => relativeHomology Y ({y}ᶜ) n) h) b = o.localGenerator y k) :
    b = o.localGenerator y' k := by
  subst h
  exact hb

theorem generator_preserves_orientation (i : Fin 2) (t : torus 4) (k : ℤ) : OrientedManifoldCohomology.homeomorphLocalMap 4 (generatorHomeomorph i) t (OrientedManifoldCohomology.torusOrientation.localGenerator t k) = OrientedManifoldCohomology.torusOrientation.localGenerator (generatorHomeomorph i t) k := by
  obtain ⟨x, rfl⟩ := OrientedManifoldCohomology.euclideanTorusSurjective t
  have hdet : 0 < (affineLinearLift i).toLinearEquiv.toLinearMap.det := by
    rw [affineLinearLift_det]; exact one_pos
  have hA := OrientedManifoldCohomology.euclideanOrientation_affine (affineLinearLift i) hdet
    (fun j => (translation i j : ℝ) / (order i : ℝ)) x k
  have hsq : ∀ z, OrientedManifoldCohomology.euclideanTorusProjection
      (OrientedManifoldCohomology.affineHomeomorph (affineLinearLift i)
        (fun j => (translation i j : ℝ) / (order i : ℝ)) z) =
      generatorHomeomorph i (OrientedManifoldCohomology.euclideanTorusProjection z) :=
    affineLift_square i
  have hnat := LinearMap.congr_fun (OrientedManifoldCohomology.coveringLocalEquiv_naturality 4
    OrientedManifoldCohomology.euclideanTorusProjection OrientedManifoldCohomology.euclideanTorusCover
    _ (generatorHomeomorph i) hsq x)
    (OrientedManifoldCohomology.euclideanOrientation.localGenerator x k)
  rw [LinearMap.comp_apply, cast_linearMap_apply (hsq x).symm, LinearMap.comp_apply] at hnat
  rw [hA] at hnat
  simp only [LinearEquiv.coe_coe] at hnat
  rw [← OrientedManifoldCohomology.torusOrientation_local,
    ← OrientedManifoldCohomology.torusOrientation_local] at hnat
  exact eq_of_cast_eq _ (hsq x).symm _ k hnat.symm

theorem cyclicAction_pow (i : Fin 2) (g : Multiplicative (ZMod (order i))) :
    cyclicAction i g = generatorHomeomorph i ^ (Multiplicative.toAdd g).val := by
  have hg : g = Multiplicative.ofAdd (1 : ZMod (order i)) ^ (Multiplicative.toAdd g).val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  conv_lhs => rw [hg]
  rw [map_pow]
  rfl

theorem generatorPow_preserves_orientation (i : Fin 2) (m : ℕ) (t : torus 4) (k : ℤ) :
    OrientedManifoldCohomology.homeomorphLocalMap 4 (generatorHomeomorph i ^ m) t
        (OrientedManifoldCohomology.torusOrientation.localGenerator t k) =
      OrientedManifoldCohomology.torusOrientation.localGenerator ((generatorHomeomorph i ^ m) t) k := by
  induction m generalizing t with
  | zero => exact homeomorphLocalMap_one t 4 _
  | succ m ih =>
    rw [pow_succ, homeomorphLocalMap_mul, generator_preserves_orientation]
    exact ih _

theorem cyclicAction_preserves_orientation (i : Fin 2) (g : Multiplicative (ZMod (order i))) (t : torus 4) (k : ℤ) : OrientedManifoldCohomology.homeomorphLocalMap 4 (X := torus 4) (Y := torus 4) (cyclicAction i g) t (OrientedManifoldCohomology.torusOrientation.localGenerator t k) = OrientedManifoldCohomology.torusOrientation.localGenerator (cyclicAction i g t) k := by
  rw [cyclicAction_pow]
  exact generatorPow_preserves_orientation i _ t k

theorem cyclicAction_orientation (i : Fin 2) : actionOrientation (Multiplicative (ZMod (order i))) 4 (torus 4) (cyclicAction_free i) OrientedManifoldCohomology.torusOrientation :=
  fun g t => cyclicAction_preserves_orientation i g t 1

/-- The orientation of the torus. -/
def torusOrientation : Orientation (torus 4) 4 :=
  OrientedManifoldCohomology.torusOrientation

/-- The orientation of `Sᵢ` descended from the torus. -/
def spaceOrientation (i : Fin 2) : Orientation (TopCat.of (Space i)) 4 :=
  quotientOrientation (Multiplicative (ZMod (order i))) 4 (torus 4) (cyclicAction_free i) torusOrientation (cyclicAction_orientation i)

theorem cover_orientation (i : Fin 2) :
    localDegreePreserving 4 (torus 4) (TopCat.of (Space i)) torusOrientation (spaceOrientation i)
      (TopCat.ofHom (orbitMap i)) (order i) (orbitMap_cover i).isCoveringMap (orbitMap_degree i) :=
  fun t => (quotientOrientation_localOfT1 (Multiplicative (ZMod (order i))) 4 (torus 4)
    (cyclicAction_free i) torusOrientation (cyclicAction_orientation i) t).symm

theorem spaceOrientation_local (i : Fin 2) (t : torus 4) (k : ℤ) : (spaceOrientation i).localGenerator (orbitMap i t) k = localCoverMap 4 (TopCat.ofHom (orbitMap i)) (orbitMap_cover i).isCoveringMap t (torusOrientation.localGenerator t k) := by
  have hk : ∀ (M : Type) [AddCommGroup M] [Module ℤ M] (e : ℤ ≃ₗ[ℤ] M), e k = k • e 1 := by
    intro M _ _ e
    rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [hk _ ((spaceOrientation i).localGenerator (orbitMap i t)), hk _ (torusOrientation.localGenerator t),
    map_zsmul]
  congr 1
  exact quotientOrientation_local (Multiplicative (ZMod (order i))) 4 (torus 4)
    (cyclicAction_free i) torusOrientation (cyclicAction_orientation i) t

end Center.Native.FinitePoint.Manifolds

end
