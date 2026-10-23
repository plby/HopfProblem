/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.Model

/-!
# Sector trivializations and the monodromy of the marked `A₂` model

On a sector of the punctured disc, with a continuous argument `s` and `t = r e^{2πis}`,
`λ = log r + 2πis`, the sector marking
`J_{r,s}(z, y) = [(exp(−λ B₀ z + 2πi y), r e^{2πis})]` is a continuous product trivialization of
the cap over the sector (`sectorTrivialization`): every point over `t ≠ 0` has its torus
representative in `(ℂ*)²`, whose moduli determine `z` modulo the base lattice (`log r ≠ 0` and
`B₀` is invertible) and whose arguments then determine `y` modulo the fibre lattice, and the
logarithms in these coordinates give the continuous inverse.  Moreover
`J_{r,s+1} ∘ M₀ = J_{r,s}` (`sectorMark_circuit`), since `M₀(z, y) = (z, y + B₀ z)` adds the
angular exponent cancelling `−2πi B₀ z`; so `s ↦ J_{r,s}` is a homotopy in the tube from the
marking `j_r` to `j_r ∘ M₀⁻¹` (`marking_circuit_homotopic`).  Translations of a torus are
homotopic to the identity (`affine_translation_homotopic`).

## Main definitions and results

* `Geometry.Toric.A2.Sector`: a sector of the punctured unit disc with a continuous argument.
* `Geometry.Toric.A2.sectorTrivialization`: the homeomorphism `O × F ≃ₜ q⁻¹(O)`.
* `Geometry.Toric.A2.sectorMark_circuit`, `marking_circuit_homotopic`: the circuit relation and
  the monodromy homotopy.
* `Geometry.Toric.A2.affine_translation_homotopic`: translations of `F` are null-homotopic.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open PeriodTorusHigherHomology

/-! ### Evaluation and continuity of the sector marking -/

/-- The sector marking at the class of `z` is the lifted marking at `z`. -/
theorem sectorMark_coordinateProjection [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ)
    (z : Fin 4 → ℝ) :
    sectorMark r hr s (coordinateProjection 4 z) = sectorMarkLift r hr s z :=
  sectorMarkLift_eq_of_coordinateProjection_eq r hr s
    (Function.surjInv_eq (coordinateProjection_surjective 4) _)

/-- The height of the lifted sector marking is the parameter `t = r e^{2πis}`. -/
theorem q_sectorMarkLift (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (z : Fin 4 → ℝ) :
    q (sectorMarkLift r hr s z) = (r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I) := by
  show height (torusPoint (sectorCoordinates r s z) (sectorCoordinates_ne_zero hr.1 s z)) = _
  rw [height_torusPoint]
  rfl

/-- The height of the sector marking is the parameter `t = r e^{2πis}`. -/
theorem q_sectorMark [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (x : F) :
    q (sectorMark r hr s x) = (r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I) := by
  obtain ⟨z, rfl⟩ := coordinateProjection_surjective 4 x
  rw [sectorMark_coordinateProjection, q_sectorMarkLift]

/-- Lifted markings with the same sector coordinates agree. -/
theorem sectorMarkLift_congr {r : ℝ} (hr : 0 < r ∧ r < 1) {s s' : ℝ} {z z' : Fin 4 → ℝ}
    (h : sectorCoordinates r s z = sectorCoordinates r s' z') :
    sectorMarkLift r hr s z = sectorMarkLift r hr s' z' :=
  congrArg capMk (Subtype.ext (torusPoint_congr h (sectorCoordinates_ne_zero hr.1 s z)
    (sectorCoordinates_ne_zero hr.1 s' z')))

/-- The sector coordinates depend continuously on `(r, s, z)` for `r > 0`. -/
theorem continuous_sectorCoordinates {X : Type} [TopologicalSpace X] {r s : X → ℝ}
    {z : X → Fin 4 → ℝ} (hr : Continuous r) (hr0 : ∀ x, 0 < r x) (hs : Continuous s)
    (hz : Continuous z) : Continuous fun x => sectorCoordinates (r x) (s x) (z x) := by
  have hlog : Continuous fun x => Real.log (r x) := hr.log fun x => (hr0 x).ne'
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [sectorCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.mk_one, Fin.reduceFinMk,
    Fin.zero_eta, Fin.isValue] <;> fun_prop

/-- The lifted sector marking depends continuously on `(r, s, z)`. -/
theorem continuous_sectorMarkLift {X : Type} [TopologicalSpace X] {r s : X → ℝ}
    {z : X → Fin 4 → ℝ} (hr : Continuous r) (hr1 : ∀ x, 0 < r x ∧ r x < 1) (hs : Continuous s)
    (hz : Continuous z) : Continuous fun x => sectorMarkLift (r x) (hr1 x) (s x) (z x) := by
  unfold sectorMarkLift
  exact capMk.continuous.comp (Continuous.subtype_mk
    (Continuous.torusPoint (continuous_sectorCoordinates hr (fun x => (hr1 x).1) hs hz) _) _)

/-- The covering `ℝ⁴ → F` is an open map. -/
theorem isOpenMap_coordinateProjection : IsOpenMap (coordinateProjection 4) :=
  IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

/-- The product of a space with the covering `ℝ⁴ → F` is a quotient map. -/
theorem isQuotientMap_prodMap_coordinateProjection (X : Type) [TopologicalSpace X] :
    IsQuotientMap (Prod.map (id : X → X) (coordinateProjection 4)) :=
  (IsOpenMap.id.prodMap isOpenMap_coordinateProjection).isQuotientMap
    (continuous_id.prodMap (coordinateProjection_continuous 4))
    (Function.surjective_id.prodMap (coordinateProjection_surjective 4))

/-- The sector marking depends continuously on `(r, s, x)` jointly. -/
theorem continuous_sectorMark_uncurry [ModelHypotheses] {X : Type} [TopologicalSpace X]
    {r s : X → ℝ} (hr : Continuous r) (hr1 : ∀ x, 0 < r x ∧ r x < 1) (hs : Continuous s) :
    Continuous fun p : X × F => sectorMark (r p.1) (hr1 p.1) (s p.1) p.2 := by
  rw [(isQuotientMap_prodMap_coordinateProjection X).continuous_iff]
  have : (fun p : X × F => sectorMark (r p.1) (hr1 p.1) (s p.1) p.2) ∘
      Prod.map id (coordinateProjection 4) =
      fun p : X × (Fin 4 → ℝ) => sectorMarkLift (r p.1) (hr1 p.1) (s p.1) p.2 := by
    funext p
    exact sectorMark_coordinateProjection _ _ _ _
  rw [this]
  exact continuous_sectorMarkLift (hr.comp continuous_fst) _ (hs.comp continuous_fst)
    continuous_snd

/-! ### Exponential coordinates -/

/-- The real coordinates `(e^{(log t) z₀}, e^{(log t) z₁}, t)`. -/
def expVector (z : Fin 2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (Real.log t * z 0), Real.exp (Real.log t * z 1), t]

theorem expVector_pos (z : Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) (k : Fin 3) :
    0 < expVector z t k := by
  fin_cases k <;> simp [expVector, Real.exp_pos, ht]

theorem expVector_complex (z : Fin 2 → ℝ) (t : ℝ) :
    (![Complex.exp ((Real.log t)*z 0), Complex.exp ((Real.log t)*z 1),(t:ℂ)] : C3) =
      fun k => ((expVector z t k : ℝ) : ℂ) := by
  funext k
  fin_cases k <;> simp [expVector, Complex.ofReal_exp]

/-! ### Torus coordinates of a point of the dense torus -/

/-- The torus coordinates `u_k = χ^{e_k}` of a point of `Y`. -/
def torusCoordinate (y : Y) : C3 := fun k =>
  Quotient.lift (fun p : Tri × C3 => charValue p (Pi.single k 1))
    (fun _ _ h => congrFun (congrArg Prod.snd h) _) y

/-- The torus coordinates of a chart point are its character values at the basis characters. -/
theorem torusCoordinate_chart (σ : Tri) (x : C3) (k : Fin 3) :
    torusCoordinate (chart σ x) k = charValue (σ, x) (Pi.single k 1) := rfl

/-- The last torus coordinate is the height. -/
theorem torusCoordinate_two_eq_height (y : Y) : torusCoordinate y 2 = height y := by
  induction y using Quotient.inductionOn with
  | h p =>
    show charValue p (Pi.single 2 1) = ∏ i, p.2 i
    rw [prod_eq_charValue]
    rfl

/-- The pairing with a basis character is a coordinate. -/
theorem pair_single (k : Fin 3) (v : N) : pair (Pi.single k 1) v = v k := by
  simp [pair, Pi.single_apply]

/-- A power with a sum of three exponents is a product of three powers. -/
theorem zpow_sum_three {x : ℂ} (hx : x ≠ 0) (f : Fin 3 → ℤ) :
    x ^ (∑ k, f k) = ∏ k, x ^ f k := by
  rw [Fin.sum_univ_three, Fin.prod_univ_three, zpow_add₀ hx, zpow_add₀ hx]

/-- The character values of a chart point with nonzero coordinates are the monomials of its
torus coordinates. -/
theorem charValue_eq_prod_single (σ : Tri) (x : C3) (hx : ∀ i, x i ≠ 0) (m : N) :
    charValue (σ, x) m = ∏ k, charValue (σ, x) (Pi.single k 1) ^ m k := by
  simp only [charValue, pair_single]
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pair, zpow_sum_three (hx i)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_mul, mul_comm]

/-- The torus coordinates of a chart point with nonzero coordinates are nonzero. -/
theorem torusCoordinate_chart_ne_zero (σ : Tri) (x : C3) (hx : ∀ i, x i ≠ 0) (k : Fin 3) :
    torusCoordinate (chart σ x) k ≠ 0 := by
  rw [torusCoordinate_chart, charValue]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i)

/-- A chart point with nonzero coordinates is the torus point of its torus coordinates. -/
theorem chart_eq_torusPoint (σ : Tri) (x : C3) (hx : ∀ i, x i ≠ 0) :
    chart σ x = torusPoint (torusCoordinate (chart σ x)) (torusCoordinate_chart_ne_zero σ x hx) := by
  show chart σ x = chart (0,0,true) (torusCoordinates (torusCoordinate (chart σ x)))
  rw [chart_eq_chart_iff]
  unfold chartInv
  refine Prod.ext ?_ ?_
  · show zeroRays (σ, x) = zeroRays _
    rw [zeroRays_eq_empty _ hx,
      zeroRays_eq_empty _ (torusCoordinates_ne_zero _ (torusCoordinate_chart_ne_zero σ x hx))]
  · show charValue (σ, x) = charValue _
    funext m
    rw [charValue_torusCoordinates _ (torusCoordinate_chart_ne_zero σ x hx),
      charValue_eq_prod_single σ x hx]
    rfl

/-- The torus coordinates of a torus point are its coordinates. -/
theorem torusCoordinate_torusPoint (u : C3) (hu : ∀ i, u i ≠ 0) :
    torusCoordinate (torusPoint u hu) = u := by
  funext k
  show charValue ((0,0,true), torusCoordinates u) (Pi.single k 1) = u k
  rw [charValue_torusCoordinates u hu]
  fin_cases k <;> simp [Pi.single_apply]

/-- A point of nonzero height is a torus point. -/
theorem eq_torusPoint_of_height_ne_zero {y : Y} (hy : height y ≠ 0) :
    ∃ hu : ∀ k, torusCoordinate y k ≠ 0, y = torusPoint (torusCoordinate y) hu := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    have hx : ∀ i, x i ≠ 0 := fun i =>
      Finset.prod_ne_zero_iff.mp (show ∏ i, x i ≠ 0 from hy) i (Finset.mem_univ i)
    exact ⟨torusCoordinate_chart_ne_zero σ x hx, chart_eq_torusPoint σ x hx⟩

/-- The torus coordinates are continuous at every point of nonzero height. -/
theorem continuousAt_torusCoordinate [ModelHypotheses] {y : Y} (hy : height y ≠ 0) :
    ContinuousAt torusCoordinate y := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    have hx : ∀ i, x i ≠ 0 := fun i =>
      Finset.prod_ne_zero_iff.mp (show ∏ i, x i ≠ 0 from hy) i (Finset.mem_univ i)
    show ContinuousAt torusCoordinate (chart σ x)
    rw [← (ModelHypotheses.charts σ).continuousAt_iff]
    show ContinuousAt (fun x : C3 => fun k => charValue (σ, x) (Pi.single k 1)) x
    refine continuousAt_pi.mpr fun k => ?_
    show ContinuousAt (fun x : C3 => ∏ i, x i ^ pair (Pi.single k 1) (ray σ i)) x
    refine tendsto_finsetProd _ fun i _ => ?_
    exact (continuous_apply i).continuousAt.zpow₀ _ (Or.inl (hx i))

/-- The torus coordinates are continuous on the locus of nonzero height. -/
theorem continuousOn_torusCoordinate [ModelHypotheses] :
    ContinuousOn torusCoordinate {y : Y | height y ≠ 0} :=
  fun _ hy => (continuousAt_torusCoordinate hy).continuousWithinAt

/-! ### The inverse of the sector marking -/

/-- The angle `θ ∈ ℝ/2πℤ` as the class of `θ/2π` in `ℝ/ℤ`. -/
def angleToCircle : Real.Angle ≃ₜ AddCircle (1:ℝ) :=
  AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

theorem angleToCircle_coe (θ : ℝ) :
    angleToCircle (θ : Real.Angle) = ((θ * ((2 * Real.pi)⁻¹ * 1) : ℝ) : AddCircle (1:ℝ)) := rfl

theorem angleToCircle_add (a b : Real.Angle) :
    angleToCircle (a + b) = angleToCircle a + angleToCircle b :=
  map_add (AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero) a b

theorem angleToCircle_zsmul (n : ℤ) (a : Real.Angle) :
    angleToCircle (n • a) = n • angleToCircle a :=
  map_zsmul (AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero) n a

/-- The argument of an exponential is its imaginary part, as an angle. -/
theorem arg_exp_coe_angle (w : ℂ) : (Complex.arg (Complex.exp w) : Real.Angle) = (w.im : Real.Angle) := by
  rw [Complex.arg_exp, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) w.im, ?_⟩
  rw [toIocMod_sub_self, zsmul_eq_mul]
  push_cast
  ring

/-- The torus point of `F` over `(r, s)` whose lifted sector coordinates are `u`:
`z₀ = log|u₁|/log r`, `z₁ = −log|u₀|/log r`, `z₂ ≡ arg u₀/2π + s z₁`, `z₃ ≡ arg u₁/2π − s z₀`. -/
def inverseTorus (r s : ℝ) (u : C3) : F :=
  ![((Real.log ‖u 1‖ / Real.log r : ℝ) : AddCircle (1:ℝ)),
    ((-Real.log ‖u 0‖ / Real.log r : ℝ) : AddCircle (1:ℝ)),
    angleToCircle (Complex.arg (u 0) : Real.Angle) +
      ((s * (-Real.log ‖u 0‖ / Real.log r) : ℝ) : AddCircle (1:ℝ)),
    angleToCircle (Complex.arg (u 1) : Real.Angle) -
      ((s * (Real.log ‖u 1‖ / Real.log r) : ℝ) : AddCircle (1:ℝ))]

/-- A real lift of `inverseTorus`. -/
def inverseLift (r s : ℝ) (u : C3) : Fin 4 → ℝ :=
  ![Real.log ‖u 1‖ / Real.log r, -Real.log ‖u 0‖ / Real.log r,
    Complex.arg (u 0) / (2 * Real.pi) + s * (-Real.log ‖u 0‖ / Real.log r),
    Complex.arg (u 1) / (2 * Real.pi) - s * (Real.log ‖u 1‖ / Real.log r)]

/-- The class of the real lift is `inverseTorus`. -/
theorem coordinateProjection_inverseLift (r s : ℝ) (u : C3) :
    coordinateProjection 4 (inverseLift r s u) = inverseTorus r s u := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · show (((Complex.arg (u 0) / (2 * Real.pi) + s * (-Real.log ‖u 0‖ / Real.log r) : ℝ)) :
      AddCircle (1:ℝ)) = angleToCircle (Complex.arg (u 0) : Real.Angle) +
        ((s * (-Real.log ‖u 0‖ / Real.log r) : ℝ) : AddCircle (1:ℝ))
    rw [AddCircle.coe_add, angleToCircle_coe, mul_one, div_eq_mul_inv]
  · show (((Complex.arg (u 1) / (2 * Real.pi) - s * (Real.log ‖u 1‖ / Real.log r) : ℝ)) :
      AddCircle (1:ℝ)) = angleToCircle (Complex.arg (u 1) : Real.Angle) -
        ((s * (Real.log ‖u 1‖ / Real.log r) : ℝ) : AddCircle (1:ℝ))
    rw [AddCircle.coe_sub, angleToCircle_coe, mul_one, div_eq_mul_inv]

/-- The inverse torus coordinates depend continuously on `(r, s, u)`. -/
theorem continuous_inverseTorus {X : Type} [TopologicalSpace X] {r s : X → ℝ} {u : X → C3}
    (hr : Continuous r) (hr1 : ∀ x, 0 < r x ∧ r x < 1) (hs : Continuous s) (hu : Continuous u)
    (hu0 : ∀ x i, u x i ≠ 0) : Continuous fun x => inverseTorus (r x) (s x) (u x) := by
  have hlog : Continuous fun x => Real.log (r x) := hr.log fun x => (hr1 x).1.ne'
  have hlog0 : ∀ x, Real.log (r x) ≠ 0 := fun x => (Real.log_neg (hr1 x).1 (hr1 x).2).ne
  have hn : ∀ k, Continuous fun x => Real.log ‖u x k‖ := fun k =>
    (((continuous_apply k).comp hu).norm).log fun x => norm_ne_zero_iff.mpr (hu0 x k)
  have harg : ∀ k, Continuous fun x => angleToCircle (Complex.arg (u x k) : Real.Angle) := by
    intro k
    have hk : Continuous fun x => u x k := (continuous_apply k).comp hu
    refine angleToCircle.continuous.comp (continuous_iff_continuousAt.mpr fun x => ?_)
    exact ContinuousAt.comp (f := fun y => u y k) (x := x)
      (Complex.continuousAt_arg_coe_angle (hu0 x k)) hk.continuousAt
  have hc : Continuous ((↑) : ℝ → AddCircle (1:ℝ)) := AddCircle.continuous_mk' (1:ℝ)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hc.comp ((hn 1).div hlog hlog0)
  · exact hc.comp ((hn 0).neg.div hlog hlog0)
  · exact (harg 0).add (hc.comp (hs.mul ((hn 0).neg.div hlog hlog0)))
  · exact (harg 1).sub (hc.comp (hs.mul ((hn 1).div hlog hlog0)))

/-- The real part of the first lifted sector coordinate's exponent. -/
theorem norm_sectorCoordinates_zero (r s : ℝ) (z : Fin 4 → ℝ) :
    ‖sectorCoordinates r s z 0‖ = Real.exp (-(Real.log r * z 1)) := by
  simp [sectorCoordinates, Complex.norm_exp]

theorem norm_sectorCoordinates_one (r s : ℝ) (z : Fin 4 → ℝ) :
    ‖sectorCoordinates r s z 1‖ = Real.exp (Real.log r * z 0) := by
  simp [sectorCoordinates, Complex.norm_exp]

theorem arg_sectorCoordinates_zero (r s : ℝ) (z : Fin 4 → ℝ) :
    (Complex.arg (sectorCoordinates r s z 0) : Real.Angle) =
      ((-(2 * Real.pi * s * z 1) + 2 * Real.pi * z 2 : ℝ) : Real.Angle) := by
  simp only [sectorCoordinates, Matrix.cons_val_zero]
  rw [arg_exp_coe_angle]
  congr 1
  simp

theorem arg_sectorCoordinates_one (r s : ℝ) (z : Fin 4 → ℝ) :
    (Complex.arg (sectorCoordinates r s z 1) : Real.Angle) =
      ((2 * Real.pi * s * z 0 + 2 * Real.pi * z 3 : ℝ) : Real.Angle) := by
  simp only [sectorCoordinates, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [arg_exp_coe_angle]
  congr 1
  simp

/-- The inverse torus coordinates of the lifted sector coordinates of `z` are the class of `z`. -/
theorem inverseTorus_sectorCoordinates {r : ℝ} (hr : 0 < r ∧ r < 1) (s : ℝ) (z : Fin 4 → ℝ) :
    inverseTorus r s (sectorCoordinates r s z) = coordinateProjection 4 z := by
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
  have h0 : -Real.log ‖sectorCoordinates r s z 0‖ / Real.log r = z 1 := by
    rw [norm_sectorCoordinates_zero, Real.log_exp]
    field_simp
  have h1 : Real.log ‖sectorCoordinates r s z 1‖ / Real.log r = z 0 := by
    rw [norm_sectorCoordinates_one, Real.log_exp]
    field_simp
  ext i
  fin_cases i
  · show ((Real.log ‖sectorCoordinates r s z 1‖ / Real.log r : ℝ) : AddCircle (1:ℝ)) = (z 0 : AddCircle (1:ℝ))
    rw [h1]
  · show ((-Real.log ‖sectorCoordinates r s z 0‖ / Real.log r : ℝ) : AddCircle (1:ℝ)) = (z 1 : AddCircle (1:ℝ))
    rw [h0]
  · show angleToCircle (Complex.arg (sectorCoordinates r s z 0) : Real.Angle) +
      ((s * (-Real.log ‖sectorCoordinates r s z 0‖ / Real.log r) : ℝ) : AddCircle (1:ℝ)) =
      (z 2 : AddCircle (1:ℝ))
    rw [h0, arg_sectorCoordinates_zero, angleToCircle_coe, ← AddCircle.coe_add]
    congr 1
    field_simp
    ring
  · show angleToCircle (Complex.arg (sectorCoordinates r s z 1) : Real.Angle) -
      ((s * (Real.log ‖sectorCoordinates r s z 1‖ / Real.log r) : ℝ) : AddCircle (1:ℝ)) =
      (z 3 : AddCircle (1:ℝ))
    rw [h1, arg_sectorCoordinates_one, angleToCircle_coe, ← AddCircle.coe_sub]
    congr 1
    field_simp
    ring

/-- A nonzero complex number is the exponential of `log|u| + i arg u`. -/
theorem exp_log_norm_add_arg {u : ℂ} (hu : u ≠ 0) :
    Complex.exp (Real.log ‖u‖ + Complex.arg u * Complex.I) = u :=
  Complex.exp_log hu

/-- The lifted sector coordinates of the real lift of `u` are `u`. -/
theorem sectorCoordinates_inverseLift {r : ℝ} (hr : 0 < r ∧ r < 1) (s : ℝ) (u : C3)
    (hu : ∀ i, u i ≠ 0) (hu2 : u 2 = (r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)) :
    sectorCoordinates r s (inverseLift r s u) = u := by
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
  have hlog' : (Real.log r : ℂ) ≠ 0 := by exact_mod_cast hlog
  ext i
  fin_cases i
  · show Complex.exp (-(Real.log r + 2*Real.pi*s*Complex.I) *
      ((-Real.log ‖u 0‖ / Real.log r : ℝ) : ℂ) +
      2*Real.pi*((Complex.arg (u 0) / (2 * Real.pi) + s * (-Real.log ‖u 0‖ / Real.log r) : ℝ) : ℂ)
        *Complex.I) = u 0
    refine (congrArg Complex.exp ?_).trans (exp_log_norm_add_arg (hu 0))
    push_cast
    field_simp
    ring
  · show Complex.exp ((Real.log r + 2*Real.pi*s*Complex.I) *
      ((Real.log ‖u 1‖ / Real.log r : ℝ) : ℂ) +
      2*Real.pi*((Complex.arg (u 1) / (2 * Real.pi) - s * (Real.log ‖u 1‖ / Real.log r) : ℝ) : ℂ)
        *Complex.I) = u 1
    refine (congrArg Complex.exp ?_).trans (exp_log_norm_add_arg (hu 1))
    push_cast
    field_simp
    ring
  · exact hu2.symm

/-- The argument of the parameter `r e^{2πis}` is `2πs`. -/
theorem arg_parameter_coe_angle {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (Complex.arg ((r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)) : Real.Angle) =
      ((2 * Real.pi * s : ℝ) : Real.Angle) := by
  rw [Complex.arg_real_mul _ hr, arg_exp_coe_angle]
  congr 1
  simp

/-- The norm of the parameter `r e^{2πis}` is `r`. -/
theorem norm_parameter {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖(r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)‖ = r := by
  have : (2*Real.pi*s*Complex.I : ℂ) = ((2*Real.pi*s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp [this, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

/-- The inverse torus coordinates are invariant under the deck twist
`(u₀, u₁, t) ↦ (u₀ t^{μ₀}, u₁ t^{μ₁}, t)`. -/
theorem inverseTorus_twist {r : ℝ} (hr : 0 < r ∧ r < 1) (s : ℝ) (u : C3) (hu : ∀ i, u i ≠ 0)
    (hu2 : u 2 = (r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)) (μ : L) :
    inverseTorus r s ![u 0 * u 2 ^ μ 0, u 1 * u 2 ^ μ 1, u 2] = inverseTorus r s u := by
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
  have hnorm : ∀ (k : Fin 3) (n : ℤ), Real.log ‖u k * u 2 ^ n‖ =
      Real.log ‖u k‖ + n * Real.log r := by
    intro k n
    rw [norm_mul, norm_zpow, Real.log_mul (norm_ne_zero_iff.mpr (hu k))
      (zpow_ne_zero _ (norm_ne_zero_iff.mpr (hu 2))), Real.log_zpow, hu2, norm_parameter hr.1]
  have harg : ∀ (k : Fin 3) (n : ℤ), (Complex.arg (u k * u 2 ^ n) : Real.Angle) =
      (Complex.arg (u k) : Real.Angle) + n • ((2 * Real.pi * s : ℝ) : Real.Angle) := by
    intro k n
    rw [Complex.arg_mul_coe_angle (hu k) (zpow_ne_zero _ (hu 2)), Complex.arg_zpow_coe_angle,
      hu2, arg_parameter_coe_angle hr.1]
  have hc : ∀ a b : ℝ, ((a : ℝ) : AddCircle (1:ℝ)) = (b : AddCircle (1:ℝ)) ↔
      ∃ n : ℤ, a - b = n := by
    intro a b
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    simp [eq_comm]
  ext i
  fin_cases i
  · show ((Real.log ‖u 1 * u 2 ^ μ 1‖ / Real.log r : ℝ) : AddCircle (1:ℝ)) =
      ((Real.log ‖u 1‖ / Real.log r : ℝ) : AddCircle (1:ℝ))
    rw [hc, hnorm]
    exact ⟨μ 1, by field_simp; ring⟩
  · show ((-Real.log ‖u 0 * u 2 ^ μ 0‖ / Real.log r : ℝ) : AddCircle (1:ℝ)) =
      ((-Real.log ‖u 0‖ / Real.log r : ℝ) : AddCircle (1:ℝ))
    rw [hc, hnorm]
    exact ⟨-μ 0, by push_cast; field_simp; ring⟩
  · show angleToCircle (Complex.arg (u 0 * u 2 ^ μ 0) : Real.Angle) +
        ((s * (-Real.log ‖u 0 * u 2 ^ μ 0‖ / Real.log r) : ℝ) : AddCircle (1:ℝ)) =
      angleToCircle (Complex.arg (u 0) : Real.Angle) +
        ((s * (-Real.log ‖u 0‖ / Real.log r) : ℝ) : AddCircle (1:ℝ))
    rw [harg, hnorm, angleToCircle_add, angleToCircle_zsmul]
    simp only [angleToCircle_coe, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
    rw [hc]
    exact ⟨0, by push_cast; field_simp; ring⟩
  · show angleToCircle (Complex.arg (u 1 * u 2 ^ μ 1) : Real.Angle) -
        ((s * (Real.log ‖u 1 * u 2 ^ μ 1‖ / Real.log r) : ℝ) : AddCircle (1:ℝ)) =
      angleToCircle (Complex.arg (u 1) : Real.Angle) -
        ((s * (Real.log ‖u 1‖ / Real.log r) : ℝ) : AddCircle (1:ℝ))
    rw [harg, hnorm, angleToCircle_add, angleToCircle_zsmul]
    simp only [angleToCircle_coe, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, ← AddCircle.coe_sub,
      zsmul_eq_mul]
    rw [hc]
    exact ⟨0, by push_cast; field_simp; ring⟩

/-! ### Sectors and their trivializations -/

/-- A sector of the punctured unit disc: an open set of parameters `0 < |t| < 1` with a
continuous argument `s`, `t = |t| e^{2πis}`. -/
structure Sector where
  domain : Opens ℂ
  radius : ∀ t ∈ domain, 0 < ‖t‖ ∧ ‖t‖ < 1
  argument : C(domain,ℝ)
  polar : ∀ t : domain, (t:ℂ) = (‖(t:ℂ)‖:ℂ)*Complex.exp (2*Real.pi*argument t*Complex.I)

namespace Sector

variable (O : Sector)

/-- The points of the cap over the sector. -/
def capSet : Set Cap := {p | q p ∈ O.domain}

theorem isOpen_capSet : IsOpen O.capSet := O.domain.isOpen.preimage q.continuous

/-- The sector marking as a map into the cap over the sector. -/
def toCap [ModelHypotheses] (p : O.domain × F) : O.capSet :=
  ⟨sectorMark ‖(p.1:ℂ)‖ (O.radius p.1 p.1.2) (O.argument p.1) p.2, by
    show q (sectorMark ‖(p.1:ℂ)‖ (O.radius p.1 p.1.2) (O.argument p.1) p.2) ∈ O.domain
    rw [q_sectorMark, ← O.polar p.1]
    exact p.1.2⟩

theorem continuous_toCap [ModelHypotheses] : Continuous O.toCap :=
  Continuous.subtype_mk (continuous_sectorMark_uncurry (r := fun t : O.domain => ‖(t:ℂ)‖)
    (continuous_subtype_val.norm) (fun t => O.radius t t.2) O.argument.continuous) _

/-- The height of a tube point over the sector is nonzero. -/
theorem height_ne_zero (y : ↥(capMk ⁻¹' O.capSet)) : height y.1.1 ≠ 0 := by
  have h : height y.1.1 ∈ O.domain := y.2
  exact norm_pos_iff.mp (O.radius _ h).1

/-- The inverse of the sector marking on tube representatives. -/
def ofTube (y : ↥(capMk ⁻¹' O.capSet)) : O.domain × F :=
  (⟨height y.1.1, y.2⟩,
    inverseTorus ‖height y.1.1‖ (O.argument ⟨height y.1.1, y.2⟩) (torusCoordinate y.1.1))

theorem continuous_ofTube [ModelHypotheses] : Continuous O.ofTube := by
  have hh : Continuous fun y : ↥(capMk ⁻¹' O.capSet) => height y.1.1 :=
    height.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hd : Continuous fun y : ↥(capMk ⁻¹' O.capSet) => (⟨height y.1.1, y.2⟩ : O.domain) :=
    hh.subtype_mk _
  refine hd.prodMk ?_
  refine continuous_inverseTorus hh.norm (fun y => O.radius _ y.2) (O.argument.continuous.comp hd)
    (continuousOn_torusCoordinate.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun y => O.height_ne_zero y)
    fun y => (eq_torusPoint_of_height_ne_zero (O.height_ne_zero y)).1

/-- The lifted sector marking of `z` over `t`, as a point of the tube. -/
def sectorTube (t : O.domain) (z : Fin 4 → ℝ) : Tube :=
  ⟨torusPoint (sectorCoordinates ‖(t:ℂ)‖ (O.argument t) z)
      (sectorCoordinates_ne_zero (O.radius t t.2).1 (O.argument t) z), by
    rw [height_torusPoint, norm_sectorCoordinates_two (O.radius t t.2).1]
    exact (O.radius t t.2).2⟩

theorem capMk_sectorTube (t : O.domain) (z : Fin 4 → ℝ) :
    capMk (O.sectorTube t z) = sectorMarkLift ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) z := rfl

theorem height_sectorTube (t : O.domain) (z : Fin 4 → ℝ) : height (O.sectorTube t z).1 = (t:ℂ) := by
  show height (torusPoint (sectorCoordinates ‖(t:ℂ)‖ (O.argument t) z)
    (sectorCoordinates_ne_zero (O.radius t t.2).1 (O.argument t) z)) = (t:ℂ)
  rw [height_torusPoint]
  exact (O.polar t).symm

/-- The parameter of a tube point over the sector in polar form. -/
theorem torusCoordinate_two (y : ↥(capMk ⁻¹' O.capSet)) :
    torusCoordinate y.1.1 2 = (‖height y.1.1‖ : ℂ) *
      Complex.exp (2*Real.pi*(O.argument ⟨height y.1.1, y.2⟩)*Complex.I) := by
  obtain ⟨hu, hy⟩ := eq_torusPoint_of_height_ne_zero (O.height_ne_zero y)
  rw [← O.polar ⟨height y.1.1, y.2⟩]
  show _ = height y.1.1
  conv_rhs => rw [hy, height_torusPoint]

/-- The sector marking of the inverse of a tube point is its class. -/
theorem toCap_ofTube [ModelHypotheses] (y : ↥(capMk ⁻¹' O.capSet)) :
    O.toCap (O.ofTube y) = ⟨capMk y.1, y.2⟩ := by
  obtain ⟨hu, hy⟩ := eq_torusPoint_of_height_ne_zero (O.height_ne_zero y)
  have hr : 0 < ‖height y.1.1‖ ∧ ‖height y.1.1‖ < 1 := O.radius _ y.2
  refine Subtype.ext ?_
  show sectorMark ‖height y.1.1‖ hr (O.argument ⟨height y.1.1, y.2⟩)
    (inverseTorus ‖height y.1.1‖ (O.argument ⟨height y.1.1, y.2⟩) (torusCoordinate y.1.1)) =
    capMk y.1
  rw [← coordinateProjection_inverseLift, sectorMark_coordinateProjection]
  refine congrArg capMk (Subtype.ext ?_)
  conv_rhs => rw [hy]
  exact torusPoint_congr (sectorCoordinates_inverseLift hr _ _ hu (O.torusCoordinate_two y))
    (sectorCoordinates_ne_zero hr.1 _ _) hu

/-- The inverse of a tube point only depends on its class. -/
theorem ofTube_congr [ModelHypotheses] {y y' : ↥(capMk ⁻¹' O.capSet)}
    (h : capMk y.1 = capMk y'.1) : O.ofTube y = O.ofTube y' := by
  obtain ⟨μ, hμ⟩ := Quotient.exact h
  obtain ⟨hu, hy⟩ := eq_torusPoint_of_height_ne_zero (O.height_ne_zero y)
  have hr : 0 < ‖height y.1.1‖ ∧ ‖height y.1.1‖ < 1 := O.radius _ y.2
  have hu2 := O.torusCoordinate_two y
  have hy' : y'.1.1 = torusPoint ![torusCoordinate y.1.1 0 * torusCoordinate y.1.1 2 ^ μ 0,
      torusCoordinate y.1.1 1 * torusCoordinate y.1.1 2 ^ μ 1, torusCoordinate y.1.1 2]
      (fun i => by fin_cases i <;> simp [hu, zpow_ne_zero]) := by
    rw [← hμ]
    conv_lhs => rw [hy, deck_torusPoint]
  have hh : height y'.1.1 = height y.1.1 := by rw [← hμ, height_deck_apply]
  unfold ofTube
  have hd : (⟨height y'.1.1, y'.2⟩ : O.domain) = ⟨height y.1.1, y.2⟩ := Subtype.ext hh
  rw [hd]
  refine Prod.ext rfl ?_
  show inverseTorus ‖height y.1.1‖ (O.argument ⟨height y.1.1, y.2⟩) (torusCoordinate y.1.1) =
    inverseTorus ‖height y'.1.1‖ (O.argument ⟨height y.1.1, y.2⟩) (torusCoordinate y'.1.1)
  rw [hh, hy', torusCoordinate_torusPoint]
  exact (inverseTorus_twist hr _ _ hu hu2 μ).symm

/-- The inverse of the lifted marking of `z` over `t` is `(t, [z])`. -/
theorem ofTube_sectorTube [ModelHypotheses] (t : O.domain) (z : Fin 4 → ℝ)
    (hz : O.sectorTube t z ∈ capMk ⁻¹' O.capSet) :
    O.ofTube ⟨O.sectorTube t z, hz⟩ = (t, coordinateProjection 4 z) := by
  unfold ofTube
  have ht : (⟨height (O.sectorTube t z).1, hz⟩ : O.domain) = t :=
    Subtype.ext (O.height_sectorTube t z)
  refine Prod.ext ht ?_
  show inverseTorus ‖height (O.sectorTube t z).1‖ (O.argument ⟨height (O.sectorTube t z).1, hz⟩)
    (torusCoordinate (O.sectorTube t z).1) = coordinateProjection 4 z
  rw [ht, O.height_sectorTube]
  change inverseTorus ‖(t:ℂ)‖ (O.argument t) (torusCoordinate
    (torusPoint (sectorCoordinates ‖(t:ℂ)‖ (O.argument t) z)
      (sectorCoordinates_ne_zero (O.radius t t.2).1 (O.argument t) z))) = coordinateProjection 4 z
  rw [torusCoordinate_torusPoint]
  exact inverseTorus_sectorCoordinates (O.radius t t.2) _ z

/-- The restricted quotient map of the cap over the sector. -/
theorem isQuotientMap_restrict :
    IsQuotientMap (O.capSet.restrictPreimage capMk) :=
  (isQuotientMap_quotient_mk' (s := capRel)).restrictPreimage_isOpen O.isOpen_capSet

theorem capMk_surjective : Function.Surjective capMk := Quotient.mk_surjective

/-- The inverse of the sector marking on the cap over the sector. -/
def ofCap [ModelHypotheses] (p : O.capSet) : O.domain × F :=
  O.ofTube (Function.surjInv (capMk_surjective.restrictPreimage O.capSet) p)

theorem ofCap_restrict [ModelHypotheses] (y : ↥(capMk ⁻¹' O.capSet)) :
    O.ofCap (O.capSet.restrictPreimage capMk y) = O.ofTube y := by
  unfold ofCap
  refine O.ofTube_congr ?_
  have := Function.surjInv_eq (capMk_surjective.restrictPreimage O.capSet)
    (O.capSet.restrictPreimage capMk y)
  exact congrArg Subtype.val this

theorem continuous_ofCap [ModelHypotheses] : Continuous O.ofCap := by
  rw [O.isQuotientMap_restrict.continuous_iff]
  have : O.ofCap ∘ O.capSet.restrictPreimage capMk = O.ofTube := funext O.ofCap_restrict
  rw [this]
  exact O.continuous_ofTube

theorem toCap_ofCap [ModelHypotheses] (p : O.capSet) : O.toCap (O.ofCap p) = p := by
  unfold ofCap
  rw [O.toCap_ofTube]
  exact Function.surjInv_eq (capMk_surjective.restrictPreimage O.capSet) p

theorem ofCap_toCap [ModelHypotheses] (p : O.domain × F) : O.ofCap (O.toCap p) = p := by
  obtain ⟨t, x⟩ := p
  obtain ⟨z, rfl⟩ := coordinateProjection_surjective 4 x
  have hz : O.sectorTube t z ∈ capMk ⁻¹' O.capSet := by
    show sectorMarkLift ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) z ∈ O.capSet
    rw [← sectorMark_coordinateProjection]
    exact (O.toCap (t, coordinateProjection 4 z)).2
  have h : O.toCap (t, coordinateProjection 4 z) =
      O.capSet.restrictPreimage capMk ⟨O.sectorTube t z, hz⟩ :=
    Subtype.ext (sectorMark_coordinateProjection _ _ _ _)
  rw [h, O.ofCap_restrict, O.ofTube_sectorTube]

end Sector

/-- The sector trivialization `O × F ≃ₜ q⁻¹(O)` of the cap over a sector. -/
def sectorTrivialization [ModelHypotheses] (O : Sector) : (O.domain × F) ≃ₜ {p : Cap // q p ∈ O.domain} where
  toFun := O.toCap
  invFun := O.ofCap
  left_inv := O.ofCap_toCap
  right_inv := O.toCap_ofCap
  continuous_toFun := O.continuous_toCap
  continuous_invFun := O.continuous_ofCap

theorem sectorTrivialization_val [ModelHypotheses] (O : Sector) (t : O.domain) (x : F) :
  (sectorTrivialization O (t,x)).1 = sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x := rfl

theorem sectorTrivialization_base [ModelHypotheses] (O : Sector) (x : O.domain × F) : q (sectorTrivialization O x).1 = x.1 := by
  obtain ⟨t, x⟩ := x
  rw [sectorTrivialization_val, q_sectorMark]
  exact (O.polar t).symm

/-! ### The circuit and the monodromy -/

/-- The monodromy matrix acts on `ℝ⁴` by `(z₀, z₁, z₂, z₃) ↦ (z₀, z₁, z₁ + z₂, z₃ − z₀)`. -/
theorem M0_mulVec (z : Fin 4 → ℝ) :
    M0.map (Int.castRingHom ℝ) *ᵥ z = ![z 0, z 1, z 1 + z 2, -z 0 + z 3] := by
  ext i
  fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Increasing the argument by one and applying `M₀` leaves the sector coordinates unchanged. -/
theorem sectorCoordinates_succ_M0 (r s : ℝ) (z : Fin 4 → ℝ) :
    sectorCoordinates r (s + 1) (M0.map (Int.castRingHom ℝ) *ᵥ z) = sectorCoordinates r s z := by
  rw [M0_mulVec]
  ext i
  fin_cases i
  · show Complex.exp (-(Real.log r + 2*Real.pi*((s + 1 : ℝ) : ℂ)*Complex.I)*(z 1) +
      2*Real.pi*((z 1 + z 2 : ℝ) : ℂ)*Complex.I) =
      Complex.exp (-(Real.log r + 2*Real.pi*s*Complex.I)*(z 1) + 2*Real.pi*(z 2)*Complex.I)
    congr 1
    push_cast
    ring
  · show Complex.exp ((Real.log r + 2*Real.pi*((s + 1 : ℝ) : ℂ)*Complex.I)*(z 0) +
      2*Real.pi*((-z 0 + z 3 : ℝ) : ℂ)*Complex.I) =
      Complex.exp ((Real.log r + 2*Real.pi*s*Complex.I)*(z 0) + 2*Real.pi*(z 3)*Complex.I)
    congr 1
    push_cast
    ring
  · show (r:ℂ) * Complex.exp (2*Real.pi*((s + 1 : ℝ) : ℂ)*Complex.I) =
      (r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)
    congr 1
    rw [show (2*Real.pi*((s + 1 : ℝ) : ℂ)*Complex.I : ℂ) =
      2*Real.pi*s*Complex.I + 2*Real.pi*Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]

theorem sectorMark_circuit [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (x : F) :
  sectorMark r hr (s+1) (PeriodTorusHigherHomology.torusMatrixMap M0 x) = sectorMark r hr s x := by
  obtain ⟨z, rfl⟩ := coordinateProjection_surjective 4 x
  rw [torusMatrixMap_coordinateProjection, sectorMark_coordinateProjection,
    sectorMark_coordinateProjection]
  exact sectorMarkLift_congr hr (sectorCoordinates_succ_M0 r s z)

/-- The marking `j_r` as a map into the tube `{|t| < ε}`. -/
def markingInto [ModelHypotheses] (ε r : ℝ) (h : 0 < r ∧ r < ε ∧ ε ≤ 1) : C(F,TubeAt ε) :=
  ⟨fun x => ⟨marking r ⟨h.1, lt_of_lt_of_le h.2.1 h.2.2⟩ x, by
    show ‖q (sectorMark r _ 0 x)‖ < ε
    rw [q_sectorMark, norm_parameter h.1]
    exact h.2.1⟩,
  Continuous.subtype_mk (marking r ⟨h.1, lt_of_lt_of_le h.2.1 h.2.2⟩).continuous _⟩

theorem markingInto_val [ModelHypotheses] (ε r : ℝ) (h : 0 < r ∧ r < ε ∧ ε ≤ 1) (x : F) :
  (markingInto ε r h x).1 = marking r ⟨h.1,lt_of_lt_of_le h.2.1 h.2.2⟩ x := rfl

/-- The monodromy matrix and its inverse multiply to the identity. -/
theorem M0_mul_M0inv : M0 * M0inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M0, M0inv, Matrix.mul_apply, Fin.sum_univ_four]

theorem torusMatrixMap_M0_M0inv (x : F) : torusMatrixMap M0 (torusMatrixMap M0inv x) = x := by
  have := congrArg (fun f : C(F, F) => f x) (torusMatrixMap_mul M0 M0inv)
  simp only [M0_mul_M0inv, torusMatrixMap_one, ContinuousMap.id_apply, ContinuousMap.comp_apply]
    at this
  exact this.symm

theorem marking_circuit_homotopic [ModelHypotheses] (ε r : ℝ) (h : 0 < r ∧ r < ε ∧ ε ≤ 1) :
  (markingInto ε r h).Homotopic ((markingInto ε r h).comp (PeriodTorusHigherHomology.torusMatrixMap M0inv)) := by
  have hr : 0 < r ∧ r < 1 := ⟨h.1, lt_of_lt_of_le h.2.1 h.2.2⟩
  refine ⟨{ toFun := fun p => ⟨sectorMark r hr p.1 p.2, ?_⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · show ‖q (sectorMark r hr p.1 p.2)‖ < ε
    rw [q_sectorMark, norm_parameter h.1]
    exact h.2.1
  · exact Continuous.subtype_mk (continuous_sectorMark_uncurry (r := fun _ : unitInterval => r)
      continuous_const (fun _ => hr) continuous_subtype_val) _
  · intro x
    rfl
  · intro x
    refine Subtype.ext ?_
    show sectorMark r hr 1 x = sectorMark r hr 0 (torusMatrixMap M0inv x)
    have := sectorMark_circuit r hr 0 (torusMatrixMap M0inv x)
    rw [zero_add, torusMatrixMap_M0_M0inv] at this
    exact this

theorem monodromy_inverse_transpose : T0 = M0inv.transpose := rfl

theorem affine_translation_homotopic (a : F) :
  (⟨fun x : F => x+a, continuous_id.add continuous_const⟩ : C(F,F)).Homotopic (ContinuousMap.id F) := by
  obtain ⟨z, rfl⟩ := coordinateProjection_surjective 4 a
  refine ⟨{ toFun := fun p => p.2 + coordinateProjection 4 ((1 - (p.1 : ℝ)) • z)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact continuous_snd.add ((coordinateProjection_continuous 4).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))
  · intro x
    simp
  · intro x
    simp

end Geometry.Toric.A2
