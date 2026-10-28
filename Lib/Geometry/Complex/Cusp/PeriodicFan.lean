/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Toric.UnitAction
import Lib.Geometry.Complex.Cusp.Characters

/-!
# Full-period correction on a periodic toric space

A periodic fan (`PeriodicFan`) is a height-one smooth fan in dimension `g + 1` whose slices at
height one form a locally finite periodic triangulation of `ℝ^g`, invariant under the shears of a
unimodular block `B`. A holomorphic correction matrix `C` (`Correction`) gives the holomorphic
unit cocycle `exp(2πi C(q) m)` (`correctionUnits`) and hence the corrected action
`T_m^C = exp(2πi C(h) m) · τ_{Bm}` of `ℤ^g` on a height tube (`correctedAction`), by
biholomorphisms (`correctedAction_holomorphic`). A point `(u, q)` of the dense torus is the
character point `m ↦ u^m q^{m_g}` of every cone (`denseTorusPoint`,
`denseTorusPoint_characters`), and there the action is `(u, q) ↦ (u q^{Bm} exp(2πi C(q) m), q)`
(`correctedAction_dense_formula`).
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling
universe u

/-- The slice of a cone at height one. -/
def fanSlice {g : ℕ} {ι : Type u} (fan : SmoothFan (g+1) ι) (i : ι) : Set (Fin g → ℝ) :=
  {v | Fin.lastCases 1 v ∈ (fan.cone i).realCone}

/-- A height-one smooth fan over a locally finite periodic triangulation of `ℝ^g`, invariant
under the shears of a unimodular block. -/
structure PeriodicFan (g : ℕ) (ι : Type u) where
  positive_rank : 0 < g
  fan : SmoothFan (g+1) ι
  heightOne : HeightOneFan fan
  block : Matrix (Fin g) (Fin g) ℤ
  unimodular : IsUnit block.det
  shears : ShearInvariantFan fan block
  complete : (⋃ i, fanSlice fan i)=Set.univ
  locallyFinite : LocallyFinite (fanSlice fan)
  pure : ∀ i, ∃ j, (fan.cone j).dimension=g+1 ∧ (fan.cone i).IsFace (fan.cone j)
  finite_mod_translation : ∃ J : Finset ι, ∀ i, ∃ j ∈ J, ∃ m : Fin g → ℤ,
    shears.permutation (Multiplicative.ofAdd m) j=i

/-- A holomorphic matrix-valued correction on a disc of radius less than one. -/
structure Correction (g : ℕ) where
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  value : ℂ → Matrix (Fin g) (Fin g) ℂ
  holomorphic : ∀ i j, AnalyticOnNhd ℂ (fun q => value q i j) (Metric.ball 0 radius)

section DenseTorus
variable {g : ℕ} {ι : Type u}

/-- The dense-torus character `m ↦ u^m q^{m_g}` restricted to the character monoid of a cone. -/
def torusCharacter (fan : SmoothFan (g+1) ι) (i : ι) (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) : (fan.cone i).characterPoint where
  toFun m := (∏ j : Fin g, u j ^ (Multiplicative.toAdd m).val j.castSucc) *
    q ^ (Multiplicative.toAdd m).val (Fin.last g)
  map_one' := by simp
  map_mul' m m' := by
    simp only [toAdd_mul, AddSubmonoid.coe_add, Pi.add_apply, zpow_add₀ (hu _), zpow_add₀ hq,
      Finset.prod_mul_distrib]
    ring

theorem torusCharacter_apply (fan : SmoothFan (g+1) ι) (i : ι) (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) (m : (fan.cone i).characterMonoid) :
    torusCharacter fan i u q hu hq (Multiplicative.ofAdd m) =
      (∏ j : Fin g, u j ^ m.val j.castSucc) * q ^ m.val (Fin.last g) := rfl

/-- The dense-torus characters of all cones define one point of the toric space. -/
private theorem torusCharacter_eq (fan : SmoothFan (g+1) ι) (i j : ι) (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) :
    toricChartMap fan i (torusCharacter fan i u q hu hq) =
      toricChartMap fan j (torusCharacter fan j u q hu hq) := by
  obtain ⟨k, hi, hj, -⟩ := fan.intersections i j
  exact Quotient.sound ⟨k, hi, hj, torusCharacter fan k u q hu hq, MonoidHom.ext fun _ => rfl,
    MonoidHom.ext fun _ => rfl⟩

/-- An integer power of a nonzero number with exponent a finite sum is the product of the powers. -/
theorem zpow_sum_of_ne {x : ℂ} (hx : x ≠ 0) {κ : Type*} (s : Finset κ) (n : κ → ℤ) :
    x ^ (∑ i ∈ s, n i) = ∏ i ∈ s, x ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

private theorem periodicFan_nonempty (P : PeriodicFan g ι) : Nonempty ι := by
  have h : (0 : Fin g → ℝ) ∈ ⋃ i, fanSlice P.fan i := by rw [P.complete]; trivial
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp h
  exact ⟨i⟩

private theorem toricOpen_ne (ρ : ℝ) (p : ToricOpen g ρ) : (∀ j, p.val.1 j ≠ 0) ∧ p.val.2 ≠ 0 :=
  ⟨p.property.1, norm_pos_iff.mp p.property.2.1⟩

private theorem torusCharacter_height (P : PeriodicFan g ι) (i : ι) (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) :
    toricHeight P.fan P.heightOne (toricChartMap P.fan i (torusCharacter P.fan i u q hu hq))=q := by
  rw [toricHeight_chart, torusCharacter_apply]
  simp [heightCharacter, Fin.castSucc_ne_last]

end DenseTorus

/-- The point of the height tube with dense-torus coordinates `(u, q)`. -/
def denseTorusPoint {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (ρ : ℝ) (p : ToricOpen g ρ) : ToricTube P.fan P.heightOne ρ :=
  have : Nonempty ι := periodicFan_nonempty P
  ⟨toricChartMap P.fan (Classical.arbitrary ι)
      (torusCharacter P.fan _ p.val.1 p.val.2 (toricOpen_ne ρ p).1 (toricOpen_ne ρ p).2), by
    rw [torusCharacter_height]
    exact p.property.2.2⟩

/-- In every character chart the dense-torus point has the characters `u^m q^{m_g}`. -/
theorem denseTorusPoint_characters {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (ρ : ℝ) (p : ToricOpen g ρ) (i : ι)
    (x : (P.fan.cone i).characterPoint)
    (hx : toricChartMap P.fan i x=(denseTorusPoint P ρ p).val)
    (m : (P.fan.cone i).characterMonoid) :
    x (Multiplicative.ofAdd m) =
      (∏ j : Fin g, p.val.1 j ^ m.val j.castSucc) * p.val.2 ^ m.val (Fin.last g) := by
  have : Nonempty ι := periodicFan_nonempty P
  have he : x = torusCharacter P.fan i p.val.1 p.val.2 (toricOpen_ne ρ p).1 (toricOpen_ne ρ p).2 := by
    apply toricChartMap_injective P.fan i
    rw [hx]
    exact torusCharacter_eq P.fan _ i _ _ _ _
  rw [he]
  rfl

/-- A character point with the dense-torus characters of `(u, q)` is the dense-torus point. -/
theorem denseTorusPoint_of_characters {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (ρ : ℝ) (p : ToricOpen g ρ) (i : ι) (x : (P.fan.cone i).characterPoint)
    (hx : ∀ m : (P.fan.cone i).characterMonoid, x (Multiplicative.ofAdd m) =
      (∏ j : Fin g, p.val.1 j ^ m.val j.castSucc) * p.val.2 ^ m.val (Fin.last g)) :
    toricChartMap P.fan i x=(denseTorusPoint P ρ p).val := by
  have : Nonempty ι := periodicFan_nonempty P
  have he : x = torusCharacter P.fan i p.val.1 p.val.2 (toricOpen_ne ρ p).1 (toricOpen_ne ρ p).2 :=
    MonoidHom.ext fun m => hx (Multiplicative.toAdd m)
  rw [he]
  exact torusCharacter_eq P.fan i _ _ _ _ _

/-- The holomorphic unit cocycle `exp(2πi C(q) m)` of a correction. -/
def correctionUnits {g : ℕ} (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) :
    HolomorphicUnitCocycle g ρ where
  value m q j := Complex.exp (2*Real.pi*Complex.I*(C.value q).mulVec (fun i => (m i:ℂ)) j)
  holomorphic := by
    intro m j
    unfold Matrix.mulVec dotProduct
    apply AnalyticOnNhd.cexp
    refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ =>
      ((C.holomorphic j i).mono (Metric.ball_subset_ball hρ)).mul analyticOnNhd_const)
  nonzero := fun _ _ _ _ => Complex.exp_ne_zero _
  zero := by
    intro q _ j
    simp [Matrix.mulVec, dotProduct]
  add := by
    intro m n q _ j
    have he : (fun i => ((m+n) i : ℂ)) = (fun i => (m i : ℂ))+(fun i => (n i : ℂ)) := by
      ext i; simp
    rw [he, Matrix.mulVec_add, Pi.add_apply, mul_add, Complex.exp_add]

/-- The corrected action `T_m^C` of `ℤ^g` on the height tube. -/
def correctedAction {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) :
    MulAction (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) where
  smul m x := correctedToricAction P.fan P.heightOne P.block P.shears ρ
    (correctionUnits C ρ hρ) m.toAdd x
  one_smul := fun x =>
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ (correctionUnits C ρ hρ) 0 0 x).1
  mul_smul := fun m n x =>
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ (correctionUnits C ρ hρ)
      m.toAdd n.toAdd x).2.1

/-- Each corrected transformation is a biholomorphism of the height tube. -/
theorem correctedAction_holomorphic {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (m : Fin g → ℤ) :
    Bihol (toricTubeAtlas P.fan P.heightOne ρ).charts
      (toricTubeAtlas P.fan P.heightOne ρ).charts
      (correctedToricAction P.fan P.heightOne P.block P.shears ρ (correctionUnits C ρ hρ) m) :=
  correctedToricAction_biholomorphic P.fan P.heightOne P.block P.shears ρ (correctionUnits C ρ hρ) m

/-- On the dense torus the corrected action multiplies by `q^{Bm} exp(2πi C(q) m)`. -/
theorem correctedAction_dense_formula {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (m : Fin g → ℤ) (p : ToricOpen g ρ) :
    letI := correctedAction P C ρ hρ
    Multiplicative.ofAdd m • denseTorusPoint P ρ p =
      denseTorusPoint P ρ ⟨((fun j => p.val.1 j * p.val.2 ^ (P.block.mulVec m j) *
        Complex.exp (2*Real.pi*Complex.I*(C.value p.val.2).mulVec (fun i => (m i:ℂ)) j)),p.val.2),by
          refine ⟨fun j => ?_, p.property.2⟩
          exact mul_ne_zero (mul_ne_zero (p.property.1 j)
            (zpow_ne_zero _ (norm_pos_iff.mp p.property.2.1))) (Complex.exp_ne_zero _)⟩ := by
  have : Nonempty ι := periodicFan_nonempty P
  let _a := correctedAction P C ρ hρ
  obtain ⟨hu, hq⟩ := toricOpen_ne ρ p
  set i := Classical.arbitrary ι
  set U := correctionUnits C ρ hρ
  have hp : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i
      (torusCharacter P.fan i p.val.1 p.val.2 hu hq))‖ < ρ := by
    rw [torusCharacter_height]; exact p.property.2.2
  apply Subtype.ext
  change (correctedToricAction P.fan P.heightOne P.block P.shears ρ U m
    ⟨toricChartMap P.fan i (torusCharacter P.fan i p.val.1 p.val.2 hu hq), hp⟩).val = _
  rw [correctedToricAction_chart]
  refine Eq.trans ?_ (torusCharacter_eq P.fan (P.shears.permutation (Multiplicative.ofAdd m) i) i _ _ _ _)
  congr 1
  refine MonoidHom.ext fun n => ?_
  rw [show n = Multiplicative.ofAdd (Multiplicative.toAdd n) from rfl,
    correctedChartAction_character, torusCharacter_apply, torusCharacter_apply,
    torusCharacter_height]
  simp only [shearCharacter, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [zpow_add₀ hq, zpow_sum_of_ne hq]
  have h1 : ∀ x : Fin g, (Multiplicative.toAdd n).val x.castSucc * (P.block *ᵥ m) x =
      (P.block *ᵥ m) x * (Multiplicative.toAdd n).val x.castSucc := fun _ => mul_comm _ _
  simp only [U, correctionUnits, mul_zpow, Finset.prod_mul_distrib, h1, zpow_mul]
  ring
end ComplexGeometry.CuspFilling
end
