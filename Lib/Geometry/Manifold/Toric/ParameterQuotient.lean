/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Filling
import Lib.Geometry.Complex.Cusp.PeriodLattice
import Lib.Geometry.Complex.Cusp.RelativeDeformation
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The filled parameter quotient of an integral block shear

For a periodic fan `P` with block `P.block = -B` and an integral matrix `L`, the constant
correction `L` (`integralCorrection`) scaled by `a ∈ ℝ` gives the filled quotients
`Fibre P L ρ hρ a` of the height tube by the action
`(u, q) ↦ (u q^{P.block m} e^{2πi a L m}, q)` of `ℤ^g` on the dense torus
(`integral_action_dense`). Their period matrices are `-ζB + aL` (`periodVector_formula`), with
imaginary part `-Im ζ · B` independent of `a` (`imaginary_periods`), and for some radius all the
fillings with parameter in `[-1, 2]` exist together with the smooth joint quotient `Total` over
`(-1, 2)` (`common_filling`).

In real period coordinates `(x, y)`, the point `realPoint P L ρ hρ a ζ hζ x y` of the filling for
`aL` with height `q = e^{2πiζ}` has dense-torus coordinates `e^{2πi(y + (ζ P.block + aL)x)}`. It is
invariant under integral shifts of `(x, y)` (`period_lattice_transition`), and for `P.block = -B`
the base change `ζ ↦ ζ + 1` acts as `(x, y) ↦ (x, y + Bx)` (`period_base_transition`,
`period_base_transition_quotient`). With the smooth structure of the joint quotient induced from the
tube, the field keeping `(x, y)` and `q` fixed while the parameter grows is smooth on the
positive-height part, with the curves of fixed real period coordinates as integral curves
(`descended_period_field`, `coherent_period_field`).
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace ToricBlockShear
open _root_.ComplexGeometry _root_.ComplexGeometry.CuspFilling

/-- The constant integral correction `L` on the disc of radius `1/2`. -/
def integralCorrection {g : ℕ} (L : Matrix (Fin g) (Fin g) ℤ) : Correction g where
  radius := 1/2
  positive := by norm_num
  less_one := by norm_num
  value _ := L.map (Int.cast : ℤ → ℂ)
  holomorphic _ _ := analyticOnNhd_const

variable {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (L : Matrix (Fin g) (Fin g) ℤ)

/-- The filled quotient for the correction `aL`. -/
abbrev Fibre (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius) (a : ℝ) :=
  Filled P (scaledCorrection (integralCorrection L) a) ρ hρ

/-- The joint quotient over the open parameter interval `(-1, 2)`. -/
abbrev Total (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius) :=
  JointOpen P (integralCorrection L) ρ hρ 1

/-- The filling data of the corrections `aL`, `a ∈ [-1, 2]`. -/
abbrev Family (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius) :=
  FillingData P (integralCorrection L) ρ hρ 1

/-- The period vector `y + Q x` of real period coordinates `(x, y)` for the period matrix
`Q = ζ P.block + aL`. -/
def periodVector (a : ℝ) (ζ : ℂ) (x y : Fin g → ℝ) : Fin g → ℂ :=
  (fun j => (y j:ℂ)) + (periodMatrix P.block (integralCorrection L) a ζ).mulVec (fun j => (x j:ℂ))

/-- For `P.block = -B` the period vector is `y + (-ζB + aL) x`. -/
theorem periodVector_formula (B : Matrix (Fin g) (Fin g) ℤ) (hB : P.block = -B)
    (a : ℝ) (ζ : ℂ) (x y : Fin g → ℝ) :
  periodVector P L a ζ x y = (fun j => (y j:ℂ)) +
    (-ζ • B.map (Int.cast : ℤ → ℂ) + (a:ℂ) • L.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (x j:ℂ)) := by
  have hneg : (-B).map (Int.cast : ℤ → ℂ) = -B.map (Int.cast : ℤ → ℂ) := by ext; simp
  simp only [periodVector, periodMatrix, integralCorrection, hB, hneg, smul_neg, neg_smul]

/-- For `P.block = -B` the imaginary part of the period matrix is `-Im ζ · B`. -/
theorem imaginary_periods (B : Matrix (Fin g) (Fin g) ℤ) (hB : P.block = -B)
    (a : ℝ) (ζ : ℂ) :
  (periodMatrix P.block (integralCorrection L) a ζ).map Complex.im =
    -ζ.im • B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [periodMatrix, integralCorrection, hB, Complex.mul_im]

/-- Some radius carries the fillings of all corrections `aL`, `a ∈ [-1, 2]`. -/
theorem common_filling [Countable ι] :
  ∃ ρ : ℝ, ∃ hρ : ρ ≤ (integralCorrection L).radius,
    0 < ρ ∧ ρ < (integralCorrection L).radius ∧ Nonempty (Family P L ρ hρ) :=
  filling_exists P (integralCorrection L) 1 one_pos

/-- On the dense torus `m ∈ ℤ^g` acts on the filling for `aL` by
`(u, q) ↦ (u q^{P.block m} e^{2πi a L m}, q)`. -/
theorem integral_action_dense (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius)
    (a : ℝ) (j : Fin g → ℤ) (p : ToricOpen g ρ) (p' : ToricOpen g ρ)
    (hp' : p'.val = ((fun i => p.val.1 i * p.val.2 ^ (P.block.mulVec j i) *
      Complex.exp (2*Real.pi*Complex.I*a*(L.map (Int.cast : ℤ → ℂ)).mulVec (fun k => (j k:ℂ)) i)),p.val.2)) :
  letI := correctedAction P (scaledCorrection (integralCorrection L) a) ρ hρ
  (Multiplicative.ofAdd j) • denseTorusPoint P ρ p = denseTorusPoint P ρ p' := by
  refine (correctedAction_dense_formula P (scaledCorrection (integralCorrection L) a) ρ hρ j p).trans ?_
  congr 1
  apply Subtype.ext
  rw [hp']
  simp only [scaledCorrection, integralCorrection, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

variable (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius)

/-- The cones of a smooth fan are determined by their dimension and integral basis, so the index
type of a periodic fan is countable. -/
private theorem periodicFan_countable (P : PeriodicFan g ι) : Countable ι := by
  let F : ℕ × (Fin (g+1) → Fin (g+1) → ℤ) → Set (Fin (g+1) → ℝ) := fun p =>
    {v | ∃ t : Fin (g+1) → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, p.1 ≤ i.val → t i=0) ∧
      v=∑ i, t i • (fun j => (p.2 i j : ℝ))}
  have hF : ∀ i, (P.fan.cone i).realCone =
      F ((P.fan.cone i).dimension, fun k => (P.fan.cone i).basis k) := fun _ => rfl
  have : Countable (Set.range F) := (Set.countable_range F).to_subtype
  refine Function.Injective.countable
    (f := fun i => (⟨_, Set.mem_range_self ((P.fan.cone i).dimension,
      fun k => (P.fan.cone i).basis k)⟩ : Set.range F)) ?_
  intro i j h
  apply P.fan.injective
  change (P.fan.cone i).realCone = (P.fan.cone j).realCone
  rw [hF, hF]
  exact congrArg Subtype.val h

/-- The parameter of the joint quotient. -/
def parameter (z : Total P L ρ hρ) : ℝ := (jointHeightParameter P (integralCorrection L) ρ hρ 1 z.val).2.val

/-- The height of the joint quotient. -/
def height (z : Total P L ρ hρ) : ℂ := (jointHeightParameter P (integralCorrection L) ρ hρ 1 z.val).1.val

/-- The filling for `aL` as the fibre of the joint quotient over `a ∈ (-1, 2)`. -/
def fibreInJoint (a : ℝ) (ha : a ∈ Set.Ioo (-1:ℝ) 2) : Fibre P L ρ hρ a → Total P L ρ hρ :=
  letI := correctedAction P (scaledCorrection (integralCorrection L) a) ρ hρ
  letI := jointAction P (integralCorrection L) ρ hρ 1
  Quotient.lift (fun z : ToricTube P.fan P.heightOne ρ =>
      (⟨Quotient.mk _ (z,⟨a,by constructor <;> linarith [ha.1,ha.2]⟩),
        by change a ∈ Set.Ioo (-1:ℝ) (1+1); constructor <;> linarith [ha.1,ha.2]⟩ :
        Total P L ρ hρ)) (by
    rintro z z' ⟨m, rfl⟩
    exact Subtype.ext (Quotient.sound ⟨m, rfl⟩))

/-- The fibre inclusion sends the class of `z` to the class of `(z, a)`. -/
theorem fibreInJoint_mk (a : ℝ) (ha : a ∈ Set.Ioo (-1:ℝ) 2) (z : ToricTube P.fan P.heightOne ρ) :
  letI := jointAction P (integralCorrection L) ρ hρ 1
  (fibreInJoint P L ρ hρ a ha (filledMk P (scaledCorrection (integralCorrection L) a) ρ hρ z)).val =
    Quotient.mk _ (z,⟨a,by constructor <;> linarith [ha.1,ha.2]⟩) := rfl

/-- The point of the filling for `aL` with height `e^{2πiζ}` and real period coordinates
`(x, y)`. -/
def realPoint (a : ℝ) (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (x y : Fin g → ℝ) : Fibre P L ρ hρ a :=
  realPeriodPoint P (integralCorrection L) ρ hρ a ζ hζ y x

/-- The point of the joint quotient over `a` with height `e^{2πiζ}` and real period coordinates
`(x, y)`. -/
def jointRealPoint (a : ℝ) (ha : a ∈ Set.Ioo (-1:ℝ) 2)
    (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (x y : Fin g → ℝ) : Total P L ρ hρ :=
  fibreInJoint P L ρ hρ a ha (realPoint P L ρ hρ a ζ hζ x y)

/-- The real period point is the image of the dense-torus point with coordinates
`e^{2πi(y + Qx)}`. -/
private theorem realPoint_eq (a : ℝ) (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (x y : Fin g → ℝ) :
    realPoint P L ρ hρ a ζ hζ x y = filledMk P (scaledCorrection (integralCorrection L) a) ρ hρ
      (denseTorusPoint P ρ ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*periodVector P L a ζ x y j)),
        Complex.exp (2*Real.pi*Complex.I*ζ)),
        ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩⟩) := rfl

/-- Integral shifts of the real period coordinates give the same point. -/
theorem period_lattice_transition (a : ℝ) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (x y : Fin g → ℝ) (m n : Fin g → ℤ) :
  realPoint P L ρ hρ a ζ hζ (x+fun j => (m j:ℝ)) (y+fun j => (n j:ℝ)) = realPoint P L ρ hρ a ζ hζ x y := by
  let _ := correctedAction P (scaledCorrection (integralCorrection L) a) ρ hρ
  rw [realPoint_eq, realPoint_eq]
  apply Quotient.sound
  refine ⟨Multiplicative.ofAdd m, ?_⟩
  refine (integral_action_dense P L ρ hρ a m _ _ ?_)
  refine Prod.ext (funext fun j => ?_) rfl
  have hq : Complex.exp (2*Real.pi*Complex.I*ζ) ^ (P.block.mulVec m j) =
      Complex.exp (2*Real.pi*Complex.I*(ζ*((P.block.mulVec m j : ℤ) : ℂ))) := by
    rw [← Complex.exp_int_mul]; ring_nf
  have hn : Complex.exp (2*Real.pi*Complex.I*(n j : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨n j, by ring⟩
  have key : 2*Real.pi*Complex.I*periodVector P L a ζ (x+fun j => (m j:ℝ)) (y+fun j => (n j:ℝ)) j =
      (2*Real.pi*Complex.I*periodVector P L a ζ x y j +
        2*Real.pi*Complex.I*(ζ*((P.block.mulVec m j : ℤ) : ℂ)) +
        2*Real.pi*Complex.I*a*(L.map (Int.cast : ℤ → ℂ)).mulVec (fun k => (m k:ℂ)) j) +
      2*Real.pi*Complex.I*(n j : ℂ) := by
    simp only [periodVector, periodMatrix, integralCorrection, Pi.add_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.ofReal_add, Complex.ofReal_intCast, Int.cast_sum, Int.cast_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  change Complex.exp (2*Real.pi*Complex.I*periodVector P L a ζ _ _ j) = _
  rw [key, Complex.exp_add, hn, mul_one, Complex.exp_add, Complex.exp_add]
  dsimp only
  rw [hq]

/-- The base change `ζ ↦ ζ + 1` acts on period vectors as `(x, y) ↦ (x, y + Bx)`. -/
theorem period_base_transition (B : Matrix (Fin g) (Fin g) ℤ) (hB : P.block = -B)
    (a : ℝ) (ζ : ℂ) (x y : Fin g → ℝ) :
  periodVector P L a (ζ+1) x (y+(B.map (Int.cast : ℤ → ℝ)).mulVec x) = periodVector P L a ζ x y := by
  rw [periodVector_formula P L B hB, periodVector_formula P L B hB]
  have hBx : (fun j => (((y + (B.map (Int.cast : ℤ → ℝ)).mulVec x) j : ℝ) : ℂ)) =
      (fun j => (y j : ℂ)) + (B.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (x j : ℂ)) := by
    ext j
    simp [Matrix.mulVec, dotProduct]
  rw [hBx, neg_add, add_smul, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    neg_one_smul, Matrix.neg_mulVec]
  abel

/-- The base change `ζ ↦ ζ + 1` acts on real period points as `(x, y) ↦ (x, y + Bx)`. -/
theorem period_base_transition_quotient (B : Matrix (Fin g) (Fin g) ℤ) (hB : P.block = -B)
    (a : ℝ) (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (hζ' : ‖Complex.exp (2*Real.pi*Complex.I*(ζ+1))‖ < ρ) (x y : Fin g → ℝ) :
  realPoint P L ρ hρ a (ζ+1) hζ' x (y+(B.map (Int.cast : ℤ → ℝ)).mulVec x) =
    realPoint P L ρ hρ a ζ hζ x y := by
  have hq : Complex.exp (2*Real.pi*Complex.I*(ζ+1)) = Complex.exp (2*Real.pi*Complex.I*ζ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [realPoint_eq, realPoint_eq]
  congr 2
  apply Subtype.ext
  refine Prod.ext (funext fun j => ?_) hq
  change Complex.exp _ = Complex.exp _
  rw [period_base_transition P L B hB]

/-- The joint real period point lies over the parameter `a` at height `e^{2πiζ}`. -/
theorem jointRealPoint_coordinates (a : ℝ) (ha : a ∈ Set.Ioo (-1:ℝ) 2)
    (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (x y : Fin g → ℝ) :
  parameter P L ρ hρ (jointRealPoint P L ρ hρ a ha ζ hζ x y)=a ∧
  height P L ρ hρ (jointRealPoint P L ρ hρ a ha ζ hζ x y)=Complex.exp (2*Real.pi*Complex.I*ζ) :=
  ⟨rfl, toricHeight_dense P _⟩

/-- The curve of fixed height `e^{2πiζ}` and fixed real period coordinates `(x, y)`, with the
parameter as time on `(-1, 2)`. -/
def realPeriodCurve (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (x y : Fin g → ℝ) (a : ℝ) : Total P L ρ hρ :=
  if ha : a ∈ Set.Ioo (-1:ℝ) 2 then jointRealPoint P L ρ hρ a ha ζ hζ x y
  else jointRealPoint P L ρ hρ 0 (by norm_num) ζ hζ x y

/-- For the smooth structure of the joint quotient induced from the tube, the field keeping the
real period coordinates and the height fixed is smooth on the positive-height part, has the
parameter as time, and has the curves of fixed real period coordinates as integral curves. -/
theorem descended_period_field (A₀ : Family P L ρ hρ) :
  ∃ A : Family P L ρ hρ,
    letI := A.joint_charts
    letI := A.joint_smooth
    ∃ W : (z : Total P L ρ hρ) → TangentSpace (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) z,
      ContMDiffOn (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)).tangent ∞
        (fun z => (⟨z,W z⟩ : TangentBundle (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (Total P L ρ hρ)))
        {z | height P L ρ hρ z ≠ 0} ∧
      (∀ z, height P L ρ hρ z ≠ 0 →
        mfderiv (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (𝓘(ℝ,ℝ)) (parameter P L ρ hρ) z (W z)=1 ∧
        mfderiv (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (𝓘(ℝ,ℂ)) (height P L ρ hρ) z (W z)=0) ∧
      ∀ ζ hζ x y, IsMIntegralCurveOn (realPeriodCurve P L ρ hρ ζ hζ x y) W (Set.Ioo (-1:ℝ) 2) := by
  have := periodicFan_countable P
  have hJ := A₀.coherent_joint P (integralCorrection L) ρ hρ 1
  refine ⟨{ A₀ with
    joint_charts := hJ.choose
    joint_smooth := hJ.choose_spec.1
    joint_product := hJ.choose_spec.2.2 }, ?_⟩
  obtain ⟨W, hW, hd, hc⟩ := realPeriod_field P (integralCorrection L) ρ hρ 1 A₀
  refine ⟨W, hW, hd, fun ζ hζ x y => ?_⟩
  have hI : Set.Ioo (-1:ℝ) 2 = Set.Ioo (-1) (1+1) := by norm_num
  rw [hI]
  refine hc ζ hζ y x _ fun a ha => ?_
  have ha' : a ∈ Set.Ioo (-1:ℝ) 2 := hI ▸ ha
  simp only [realPeriodCurve, dif_pos ha']
  rfl

/-- The family witness of `descended_period_field`. -/
def coherentFamily (A₀ : Family P L ρ hρ) : Family P L ρ hρ :=
  Classical.choose (descended_period_field P L ρ hρ A₀)

/-- The field of `descended_period_field` for its family witness `coherentFamily`. -/
theorem coherent_period_field (A₀ : Family P L ρ hρ) :
  let A := coherentFamily P L ρ hρ A₀
  letI := A.joint_charts
  letI := A.joint_smooth
  ∃ W : (z : Total P L ρ hρ) → TangentSpace (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) z,
    ContMDiffOn (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)).tangent ∞
      (fun z => (⟨z,W z⟩ : TangentBundle (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (Total P L ρ hρ)))
      {z | height P L ρ hρ z ≠ 0} ∧
    (∀ z, height P L ρ hρ z ≠ 0 →
      mfderiv (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (𝓘(ℝ,ℝ)) (parameter P L ρ hρ) z (W z)=1 ∧
      mfderiv (𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ)) (𝓘(ℝ,ℂ)) (height P L ρ hρ) z (W z)=0) ∧
    ∀ ζ hζ x y, IsMIntegralCurveOn (realPeriodCurve P L ρ hρ ζ hζ x y) W (Set.Ioo (-1:ℝ) 2) :=
  Classical.choose_spec (descended_period_field P L ρ hρ A₀)

end ToricBlockShear
