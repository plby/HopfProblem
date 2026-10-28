/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.SmallDrift
import Lib.Geometry.Complex.Cusp.PeriodLattice

/-!
# The filled quotient is separated and proper

For a periodic fan and a holomorphic correction, the corrected action of `ℤ^g` on a sufficiently
thin height tube is free and properly discontinuous, uniformly for the scaled corrections `aC`
with `a ∈ [-ε, 1 + ε]` (`FillingData.proper_action`, `FillingData.free`). Each quotient
(`Filled`) is a Hausdorff second-countable complex manifold onto which the tube projects by a
holomorphic local diffeomorphism; the height descends to a proper holomorphic map
(`filledHeight`) whose zero fibre is a reduced divisor with local normal crossings
(`NormalCrossings`). The joint quotient over the parameter interval (`JointFilled`) has proper
height and parameter, and over the open interval (`JointOpen`) it is a real smooth manifold with
product charts in which the height is the product of the coordinates (`filling_exists`).
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling
universe u v

/-- The correction `aC`. -/
def scaledCorrection {g : ℕ} (C : Correction g) (a : ℝ) : Correction g where
  radius := C.radius
  positive := C.positive
  less_one := C.less_one
  value q := (a:ℂ) • C.value q
  holomorphic := by
    intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul] using analyticOnNhd_const.mul (C.holomorphic i j)

/-- The quotient of the height tube by the corrected action. -/
def Filled {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) :=
  letI := correctedAction P C ρ hρ
  MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ)

instance filledTopology {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) : TopologicalSpace (Filled P C ρ hρ) := by
  unfold Filled
  letI := correctedAction P C ρ hρ
  infer_instance

instance scaledFilledTopology {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (a : ℝ) :
    TopologicalSpace (Filled P (scaledCorrection C a) ρ hρ) :=
  filledTopology P (scaledCorrection C a) ρ hρ

/-- The projection of the tube onto the filled quotient. -/
def filledMk {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (x : ToricTube P.fan P.heightOne ρ) : Filled P C ρ hρ :=
  letI := correctedAction P C ρ hρ
  Quotient.mk _ x

/-- The height on the filled quotient. -/
def filledHeight {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) : Filled P C ρ hρ → Metric.ball (0:ℂ) ρ :=
  letI := correctedAction P C ρ hρ
  Quotient.lift (fun x : ToricTube P.fan P.heightOne ρ =>
      (⟨toricHeight P.fan P.heightOne x.val, mem_ball_zero_iff.mpr x.property⟩ :
        Metric.ball (0:ℂ) ρ)) (by
    rintro x y ⟨m, rfl⟩
    apply Subtype.ext
    exact (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ
      (correctionUnits C ρ hρ) m.toAdd 0 y).2.2.2)

theorem filledHeight_mk {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (x : ToricTube P.fan P.heightOne ρ) :
    (filledHeight P C ρ hρ (filledMk P C ρ hρ x)).val=toricHeight P.fan P.heightOne x.val := rfl

/-- A function has a reduced normal-crossing zero set: at every zero there is a holomorphic
chart in which it is the product of the first `k` coordinates, all vanishing at the point. -/
def NormalCrossings {d : ℕ} {X : Type v} [TopologicalSpace X]
    (a : Atlas (Fin d → ℂ) X) (h : X → ℂ) : Prop :=
  ∀ x, h x=0 → ∃ φ : OpenPartialHomeomorph X (Fin d → ℂ),
    x ∈ φ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
      HolOn a.charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) φ φ.source ∧
      HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) a.charts φ.symm φ.target ∧
      (∀ i : Fin d, i.val < k → φ x i=0) ∧
      ∀ y ∈ φ.source, h y=∏ i : Fin d with i.val < k, φ y i

/-- The corrected action with correction `aC` on the tube times the parameter interval. -/
def jointAction {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :
    MulAction (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)) where
  smul m x :=
    (correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C x.2.val) ρ hρ) m.toAdd x.1,x.2)
  one_smul := fun x => Prod.ext
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C x.2.val) ρ hρ) 0 0 x.1).1 rfl
  mul_smul := fun m n x => Prod.ext
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C x.2.val) ρ hρ) m.toAdd n.toAdd x.1).2.1 rfl

/-- The joint quotient over the parameter interval. -/
def JointFilled {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :=
  letI := jointAction P C ρ hρ ε
  MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
    (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε))

instance jointFilledTopology {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :
    TopologicalSpace (JointFilled P C ρ hρ ε) := by
  unfold JointFilled
  letI := jointAction P C ρ hρ ε
  infer_instance

/-- The height and the parameter on the joint quotient. -/
def jointHeightParameter {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :
    JointFilled P C ρ hρ ε → Metric.ball (0:ℂ) ρ × Set.Icc (-ε) (1+ε) :=
  letI := jointAction P C ρ hρ ε
  Quotient.lift (fun x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) =>
      ((⟨toricHeight P.fan P.heightOne x.1.val, mem_ball_zero_iff.mpr x.1.property⟩ :
        Metric.ball (0:ℂ) ρ), x.2)) (by
    rintro x y ⟨m, rfl⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    exact (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C y.2.val) ρ hρ) m.toAdd 0 y.1).2.2.2)

theorem jointHeightParameter_mk {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)) :
    letI := jointAction P C ρ hρ ε
    ((jointHeightParameter P C ρ hρ ε (Quotient.mk _ x)).1.val,
      (jointHeightParameter P C ρ hρ ε (Quotient.mk _ x)).2)=
      (toricHeight P.fan P.heightOne x.1.val,x.2) := rfl

/-- The part of the joint quotient over the open parameter interval. -/
def JointOpen {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :=
  {x : JointFilled P C ρ hρ ε //
    (jointHeightParameter P C ρ hρ ε x).2.val ∈ Set.Ioo (-ε) (1+ε)}

instance jointOpenTopology {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :
    TopologicalSpace (JointOpen P C ρ hρ ε) := by unfold JointOpen; infer_instance

/-- The separated, proper, normal-crossing filled quotients for all scaled corrections, and the
smooth joint quotient over the open parameter interval. -/
structure FillingData {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) where
  positive : 0 < ρ
  nondegenerate : ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ ζ : ℂ,
    -Real.log ρ/(2*Real.pi) < ζ.im → IsUnit ((periodMatrix P.block C a ζ).map Complex.im).det
  free : ∀ a ∈ Set.Icc (-ε) (1+ε),
    letI := correctedAction P (scaledCorrection C a) ρ hρ
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ)
  proper_action : letI := jointAction P C ρ hρ ε
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε))
  atlas : ∀ a ∈ Set.Icc (-ε) (1+ε), Atlas (Fin (g+1) → ℂ) (Filled P (scaledCorrection C a) ρ hρ)
  hausdorff : ∀ a ∈ Set.Icc (-ε) (1+ε), T2Space (Filled P (scaledCorrection C a) ρ hρ)
  countable : ∀ a ∈ Set.Icc (-ε) (1+ε), SecondCountableTopology (Filled P (scaledCorrection C a) ρ hρ)
  quotient_holomorphic : ∀ a (ha : a ∈ Set.Icc (-ε) (1+ε)),
    Hol (toricTubeAtlas P.fan P.heightOne ρ).charts (atlas a ha).charts
      (filledMk P (scaledCorrection C a) ρ hρ)
  quotient_local : ∀ a (ha : a ∈ Set.Icc (-ε) (1+ε)),
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    letI := (atlas a ha).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (filledMk P (scaledCorrection C a) ρ hρ)
  height_holomorphic : ∀ a (ha : a ∈ Set.Icc (-ε) (1+ε)),
    Hol (atlas a ha).charts complexCharts (fun x => (filledHeight P (scaledCorrection C a) ρ hρ x).val)
  normal_crossings : ∀ a (ha : a ∈ Set.Icc (-ε) (1+ε)),
    NormalCrossings (atlas a ha) (fun x => (filledHeight P (scaledCorrection C a) ρ hρ x).val)
  proper_height : ∀ a ∈ Set.Icc (-ε) (1+ε), IsProperMap (filledHeight P (scaledCorrection C a) ρ hρ)
  joint_proper : IsProperMap (jointHeightParameter P C ρ hρ ε)
  joint_hausdorff : T2Space (JointOpen P C ρ hρ ε)
  joint_countable : SecondCountableTopology (JointOpen P C ρ hρ ε)
  joint_charts : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε)
  joint_smooth : letI := joint_charts
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hρ ε)
  joint_product : letI := joint_charts
    ∀ x : JointOpen P C ρ hρ ε,
      ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hρ ε) ((Fin (g+1) → ℂ) × ℝ),
        x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source,
          (jointHeightParameter P C ρ hρ ε y.val).1.val=∏ i, (e y).1 i ∧
          (jointHeightParameter P C ρ hρ ε y.val).2.val=(e y).2


section Toric
variable {g : ℕ} {ι : Type u}

private theorem zpow_sum_ne {x : ℂ} (hx : x ≠ 0) {κ : Type*} (s : Finset κ) (n : κ → ℤ) :
    x ^ (∑ i ∈ s, n i) = ∏ i ∈ s, x ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

/-- A cone of full dimension. -/
def IsMaximalCone (P : PeriodicFan g ι) (i : ι) : Prop := (P.fan.cone i).dimension=g+1

/-- Every coordinate vector lies in the chart domain of a maximal cone. -/
theorem mem_smoothChartOpen_of_maximal (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    (z : Fin (g+1) → ℂ) : z ∈ (P.fan.cone i).smoothChartOpen := by
  intro k hk
  exfalso
  have := k.isLt
  unfold IsMaximalCone at hi
  omega

/-- The character point of a maximal cone with chart coordinates `z`. -/
def maximalChartPoint (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i) (z : Fin (g+1) → ℂ) :
    (P.fan.cone i).characterPoint :=
  (P.fan.cone i).characterOfCoordinates ⟨z, mem_smoothChartOpen_of_maximal P hi z⟩

/-- The characters of a maximal chart point are monomials in its coordinates. -/
theorem maximalChartPoint_apply (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    (z : Fin (g+1) → ℂ) (m : (P.fan.cone i).characterMonoid) :
    maximalChartPoint P hi z (Multiplicative.ofAdd m) = ∏ k, z k ^ dotProduct m.val ((P.fan.cone i).basis k) :=
  rfl

/-- The coordinates of the maximal chart point with coordinates `z` are `z`. -/
theorem coordinates_maximalChartPoint (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    (z : Fin (g+1) → ℂ) : ((P.fan.cone i).coordinateHomeomorph (maximalChartPoint P hi z)).val = z :=
  congrArg Subtype.val ((P.fan.cone i).coordinates_character ⟨z, _⟩)

/-- A character point of a maximal cone is the chart point of its coordinates. -/
theorem maximalChartPoint_coordinates (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    (p : (P.fan.cone i).characterPoint) :
    maximalChartPoint P hi ((P.fan.cone i).coordinateHomeomorph p).val = p :=
  (P.fan.cone i).character_coordinates p

/-- The rays of a maximal cone lie at height one. -/
theorem maximal_basis_last (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i) (k : Fin (g+1)) :
    (P.fan.cone i).basis k (Fin.last g) = 1 :=
  P.heightOne i k (by unfold IsMaximalCone at hi; omega)

/-- In a maximal chart the height is the product of the coordinates. -/
theorem toricHeight_maximalChartPoint (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    (z : Fin (g+1) → ℂ) :
    toricHeight P.fan P.heightOne (toricChartMap P.fan i (maximalChartPoint P hi z)) = ∏ k, z k := by
  rw [toricHeight_chart, maximalChartPoint_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : dotProduct (heightCharacter g) ((P.fan.cone i).basis k) = 1 := by
    simp [heightCharacter, dotProduct, Pi.single_apply, maximal_basis_last P hi k]
  rw [this, zpow_one]

/-- Every point of the toric space lies in a maximal chart. -/
theorem exists_maximalChartPoint (P : PeriodicFan g ι) (x : ToricFanSpace P.fan) :
    ∃ i, ∃ hi : IsMaximalCone P i, ∃ z, toricChartMap P.fan i (maximalChartPoint P hi z) = x := by
  obtain ⟨i₀, p₀, rfl⟩ := toricChartMap_surjective P.fan x
  obtain ⟨j, hj, hface⟩ := P.pure i₀
  have hj : IsMaximalCone P j := hj
  refine ⟨j, hj, ((P.fan.cone j).coordinateHomeomorph
    ((P.fan.cone i₀).faceEmbedding (P.fan.cone j) hface p₀)).val, ?_⟩
  rw [maximalChartPoint_coordinates]
  have h := toricChartMap_overlap P.fan j i₀ i₀ hface (SmoothCone.IsFace.refl _) p₀
  rwa [SmoothCone.faceEmbedding_refl] at h

/-- The dense-torus coordinates `(u, q)` of a maximal chart point with nonzero coordinates. -/
def maximalTorusCoordinates (P : PeriodicFan g ι) (i : ι) (z : Fin (g+1) → ℂ) : (Fin g → ℂ) × ℂ :=
  (fun l => ∏ k, z k ^ (P.fan.cone i).basis k l.castSucc, ∏ k, z k)

/-- A maximal chart point with nonzero coordinates has the dense-torus characters of its torus
coordinates. -/
theorem maximalChartPoint_characters (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    {z : Fin (g+1) → ℂ} (hz : ∀ k, z k ≠ 0) (m : (P.fan.cone i).characterMonoid) :
    maximalChartPoint P hi z (Multiplicative.ofAdd m) =
      (∏ l : Fin g, (maximalTorusCoordinates P i z).1 l ^ m.val l.castSucc) * (maximalTorusCoordinates P i z).2 ^ m.val (Fin.last g) := by
  rw [maximalChartPoint_apply]
  simp only [maximalTorusCoordinates, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_sum_ne (hz k), ← zpow_add₀ (hz k)]
  congr 1
  rw [dotProduct, Fin.sum_univ_castSucc, maximal_basis_last P hi k]
  simp only [mul_one]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The dense-torus characters determine the dense-torus coordinates. -/
theorem torusCharacters_unique (P : PeriodicFan g ι) {i : ι} (hi : IsMaximalCone P i)
    (x : (P.fan.cone i).characterPoint) {u u' : Fin g → ℂ} {q q' : ℂ} (hq : q ≠ 0)
    (h : ∀ m : (P.fan.cone i).characterMonoid, x (Multiplicative.ofAdd m) =
      (∏ l : Fin g, u l ^ m.val l.castSucc) * q ^ m.val (Fin.last g))
    (h' : ∀ m : (P.fan.cone i).characterMonoid, x (Multiplicative.ofAdd m) =
      (∏ l : Fin g, u' l ^ m.val l.castSucc) * q' ^ m.val (Fin.last g)) :
    u = u' ∧ q = q' := by
  have hmem : heightCharacter g ∈ (P.fan.cone i).characterMonoid :=
    heightCharacter_mem P.fan P.heightOne i
  have hqq : q = q' := by
    have := (h ⟨_, hmem⟩).symm.trans (h' ⟨_, hmem⟩)
    simpa [heightCharacter, Fin.castSucc_ne_last] using this
  subst hqq
  refine ⟨funext fun l => ?_, rfl⟩
  let N : ℤ := ∑ k, |(P.fan.cone i).basis k l.castSucc|
  let m := Pi.single l.castSucc 1 + N • heightCharacter g
  have hm : m ∈ (P.fan.cone i).characterMonoid := by
    intro k hk
    have hb := maximal_basis_last P hi k
    have hN : |(P.fan.cone i).basis k l.castSucc| ≤ N :=
      Finset.single_le_sum (f := fun k => |(P.fan.cone i).basis k l.castSucc|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have e1 : dotProduct (Pi.single l.castSucc 1) ((P.fan.cone i).basis k) =
        (P.fan.cone i).basis k l.castSucc := by
      simp [dotProduct, Pi.single_apply]
    have e2 : dotProduct (heightCharacter g) ((P.fan.cone i).basis k) = 1 := by
      simp [heightCharacter, dotProduct, Pi.single_apply, hb]
    change 0 ≤ dotProduct m ((P.fan.cone i).basis k)
    rw [show m = Pi.single l.castSucc 1 + N • heightCharacter g from rfl, add_dotProduct,
      smul_dotProduct, e1, e2, smul_eq_mul, mul_one]
    have := neg_abs_le ((P.fan.cone i).basis k l.castSucc)
    linarith
  have := (h ⟨m, hm⟩).symm.trans (h' ⟨m, hm⟩)
  have hml : ∀ l' : Fin g, m l'.castSucc = if l' = l then 1 else 0 := by
    intro l'
    simp [m, heightCharacter, Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj]
  have hsel : ∀ v : Fin g → ℂ, ∏ l', v l' ^ m l'.castSucc = v l := by
    intro v
    simp only [hml]
    rw [Finset.prod_eq_single l]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [hsel] at this
  exact mul_right_cancel₀ (zpow_ne_zero _ hq) this

end Toric


section Position
variable {g : ℕ} {ι : Type u}

/-- The position `log |u| / log |q|` of a dense-torus point. -/
private def position (v : (Fin g → ℂ) × ℂ) : Fin g → ℝ :=
  fun l => Real.log ‖v.1 l‖ / Real.log ‖v.2‖

/-- The real ray vector of a cone at height one. -/
private def rayVec (P : PeriodicFan g ι) (i : ι) (k : Fin (g+1)) : Fin g → ℝ :=
  fun l => ((P.fan.cone i).basis k l.castSucc : ℝ)

private theorem log_norm_prod_zpow {κ : Type*} (s : Finset κ) (z : κ → ℂ) (hz : ∀ k, z k ≠ 0)
    (e : κ → ℤ) : Real.log ‖∏ k ∈ s, z k ^ e k‖ = ∑ k ∈ s, (e k : ℝ) * Real.log ‖z k‖ := by
  rw [norm_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_zpow, Real.log_zpow]
  · intro k _
    exact norm_ne_zero_iff.mpr (zpow_ne_zero _ (hz k))

private theorem position_torusOf (P : PeriodicFan g ι) (i : ι) {z : Fin (g+1) → ℂ}
    (hz : ∀ k, z k ≠ 0) :
    position (maximalTorusCoordinates P i z) =
      ∑ k, (Real.log ‖z k‖ / Real.log ‖∏ k, z k‖) • rayVec P i k := by
  funext l
  simp only [position, maximalTorusCoordinates, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rayVec]
  rw [log_norm_prod_zpow _ _ hz, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Positions of chart points with bounded coordinates are bounded. -/
private theorem position_bound (P : PeriodicFan g ι) (i : ι) {z : Fin (g+1) → ℂ}
    (hz : ∀ k, z k ≠ 0) {S ρ : ℝ} (hS1 : 1 ≤ S) (hS : ∀ k, ‖z k‖ ≤ S) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : ‖∏ k, z k‖ < ρ) :
    ‖position (maximalTorusCoordinates P i z)‖ ≤
      (1 + (g+1) * (Real.log S / -Real.log ρ)) * ∑ k, ‖rayVec P i k‖ := by
  set ℓ := Real.log ‖∏ k, z k‖
  have hq0 : 0 < ‖∏ k, z k‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => hz k)
  have hℓρ : ℓ < Real.log ρ := Real.log_lt_log hq0 hq
  have hρneg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hℓ : ℓ < 0 := hℓρ.trans hρneg
  set β := Real.log S / -Real.log ρ
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hβ : 0 ≤ β := div_nonneg hlogS (by linarith)
  set α : Fin (g+1) → ℝ := fun k => Real.log ‖z k‖ / ℓ
  have hsum : ∑ k, α k = 1 := by
    simp only [α, ← Finset.sum_div]
    have : ∑ k, Real.log ‖z k‖ = ℓ := by
      simp only [ℓ]
      rw [norm_prod, Real.log_prod]
      intro k _; exact norm_ne_zero_iff.mpr (hz k)
    rw [this, div_self hℓ.ne]
  have hlow (k : Fin (g+1)) : -β ≤ α k := by
    have h1 : Real.log ‖z k‖ ≤ Real.log S := Real.log_le_log (norm_pos_iff.mpr (hz k)) (hS k)
    have h2 : -β ≤ Real.log S / ℓ := by
      rw [show Real.log S / ℓ = -(Real.log S / -ℓ) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hlogS (by linarith) (by linarith)
    exact h2.trans (div_le_div_of_nonpos_of_le hℓ.le h1)
  have habs (k : Fin (g+1)) : |α k| ≤ 1 + (g+1) * β := by
    rw [abs_le]
    constructor
    · have := hlow k
      have : 0 ≤ g * β := mul_nonneg (Nat.cast_nonneg _) hβ
      nlinarith
    · have hrest : ∑ l ∈ Finset.univ.erase k, α l ≥ -(g * β) := by
        have hcard : (Finset.univ.erase k).card = g := by simp
        calc ∑ l ∈ Finset.univ.erase k, α l ≥ ∑ l ∈ Finset.univ.erase k, -β :=
              Finset.sum_le_sum fun l _ => hlow l
          _ = -(g * β) := by rw [Finset.sum_const, hcard]; simp
      have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      nlinarith
  rw [position_torusOf P i hz]
  calc ‖∑ k, α k • rayVec P i k‖ ≤ ∑ k, ‖α k • rayVec P i k‖ := norm_sum_le _ _
    _ = ∑ k, |α k| * ‖rayVec P i k‖ := by simp [norm_smul]
    _ ≤ ∑ k, (1 + (g+1) * β) * ‖rayVec P i k‖ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (habs k) (norm_nonneg _)
    _ = (1 + (g+1) * β) * ∑ k, ‖rayVec P i k‖ := by rw [Finset.mul_sum]

/-- Under the corrected action the position moves by `L_a(q) m`. -/
private theorem position_shift (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g) (a : ℝ)
    (m : Fin g → ℤ) (u : Fin g → ℂ) (q : ℂ) (hu : ∀ l, u l ≠ 0) (hq : q ≠ 0)
    (hl : Real.log ‖q‖ ≠ 0) :
    position ((fun l => u l * q ^ (B.mulVec m l) *
        Complex.exp (2*Real.pi*Complex.I*((scaledCorrection C a).value q).mulVec
          (fun i => (m i:ℂ)) l)), q) =
      position (u, q) + (B.map (Int.cast : ℤ → ℝ) + a • perturbation C q).mulVec
        (fun i => (m i:ℝ)) := by
  funext l
  have h1 : u l * q ^ (B.mulVec m l) ≠ 0 := mul_ne_zero (hu l) (zpow_ne_zero _ hq)
  simp only [position, Pi.add_apply]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (by simp [Complex.exp_ne_zero]),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hu l)) (norm_ne_zero_iff.mpr (zpow_ne_zero _ hq)),
    norm_zpow, Real.log_zpow, Complex.norm_exp, Real.log_exp]
  have hre : (2*Real.pi*Complex.I*((scaledCorrection C a).value q).mulVec (fun i => (m i:ℂ)) l).re =
      -2*Real.pi * (a * ∑ j, (C.value q l j).im * m j) := by
    simp only [scaledCorrection, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hre]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, perturbation]
  push_cast
  have hs : ∑ x, ((B l x : ℝ) + a * (-2 * Real.pi / Real.log ‖q‖ * (C.value q l x).im)) * (m x : ℝ) =
      ∑ x, (B l x : ℝ) * (m x : ℝ) +
        a * (-2 * Real.pi / Real.log ‖q‖) * ∑ x, (C.value q l x).im * (m x : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hs]
  field_simp
  ring

end Position


section JointContinuity
variable {g : ℕ} {ι : Type u}

/-- The units `exp(2πi a C(q) m)`, defined for every `q`. -/
private def unitsAt (C : Correction g) (a : ℝ) (m : Fin g → ℤ) (q : ℂ) : Fin g → ℂˣ :=
  fun j => Units.mk0 (Complex.exp (2*Real.pi*Complex.I*(((a:ℂ) • C.value q).mulVec
    (fun i => (m i:ℂ))) j)) (Complex.exp_ne_zero _)

/-- The corrected action in a character chart. -/
private theorem action_chart (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (a : ℝ) (m : Fin g → ℤ) (x : ToricTube P.fan P.heightOne ρ) (i : ι)
    (p : (P.fan.cone i).characterPoint) (hx : x.val = toricChartMap P.fan i p) :
    (correctedToricAction P.fan P.heightOne P.block P.shears ρ
        (correctionUnits (scaledCorrection C a) ρ hρ) m x).val =
      toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i)
        (unitShearChart P.fan P.block P.shears m i
          (unitsAt C a m (toricHeight P.fan P.heightOne (toricChartMap P.fan i p))) p) := by
  obtain ⟨x, hxρ⟩ := x
  change x = _ at hx
  subst hx
  change toricUnitShear P.fan P.heightOne P.block P.shears ρ _ m (toricChartMap P.fan i p) = _
  rw [toricUnitShear_chart]
  congr 2
  funext j
  simp only [toricUnitValue, dif_pos hxρ]
  rfl

private theorem continuousAt_correctionValue (C : Correction g) {q₀ : ℂ} (hq : ‖q₀‖ < C.radius)
    (i j : Fin g) : ContinuousAt (fun q => C.value q i j) q₀ :=
  ((C.holomorphic i j).continuousOn).continuousAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hq))

/-- The unit-scaled shear depends continuously on the chart point and the parameter. -/
private theorem continuousAt_unitShear (P : PeriodicFan g ι) (C : Correction g) (m : Fin g → ℤ)
    (i : ι) (p₀ : (P.fan.cone i).characterPoint) (a₀ : ℝ)
    (h₀ : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i p₀)‖ < C.radius) :
    ContinuousAt (fun z : (P.fan.cone i).characterPoint × ℝ =>
      unitShearChart P.fan P.block P.shears m i
        (unitsAt C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1))) z.1) (p₀, a₀) := by
  have hq : Continuous (fun z : (P.fan.cone i).characterPoint × ℝ =>
      toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1)) := by
    let _ := (toricFanAtlas P.fan).charts
    exact ((toricHeight_holomorphic P.fan P.heightOne).continuous.comp
      (toricChartMap_continuous P.fan i)).comp continuous_fst
  apply (Topology.IsInducing.induced (fun p : (P.fan.cone (P.shears.permutation
    (Multiplicative.ofAdd m) i)).characterPoint => fun n => p n)).continuousAt_iff.mpr
  refine continuousAt_pi.mpr fun n => ?_
  change ContinuousAt (fun z : (P.fan.cone i).characterPoint × ℝ =>
    (∏ j : Fin g, ((unitsAt C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1)) j : ℂˣ) : ℂ)
      ^ (Multiplicative.toAdd n).val j.castSucc) *
      z.1 (Multiplicative.ofAdd ⟨shearCharacter P.block m (Multiplicative.toAdd n).val,
        shearCharacter_mem P.fan P.block P.shears m i (Multiplicative.toAdd n)⟩)) (p₀, a₀)
  refine ContinuousAt.mul ?_ ?_
  · refine tendsto_finsetProd _ fun j _ => ?_
    refine ContinuousAt.zpow₀ ?_ _ (Or.inl (Units.ne_zero _))
    simp only [unitsAt, Units.val_mk0]
    refine Complex.continuous_exp.continuousAt.comp ?_
    refine continuousAt_const.mul ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine tendsto_finsetSum _ fun k _ => ?_
    refine ContinuousAt.mul ?_ continuousAt_const
    refine (Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul ?_
    exact ContinuousAt.comp_of_eq (continuousAt_correctionValue C h₀ j k) hq.continuousAt rfl
  · exact ((continuous_apply _).comp continuous_induced_dom).continuousAt.comp
      continuous_fst.continuousAt

/-- The corrected action is jointly continuous in the point and the parameter. -/
private theorem joint_continuous (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) (m : Fin g → ℤ) :
    Continuous (fun x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) =>
      correctedToricAction P.fan P.heightOne P.block P.shears ρ
        (correctionUnits (scaledCorrection C x.2.val) ρ hρ) m x.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, a₀⟩
  obtain ⟨i, p₀, hp₀⟩ := toricChartMap_surjective P.fan x₀.val
  have h₀ : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i p₀)‖ < C.radius := by
    have hx : ‖toricHeight P.fan P.heightOne x₀.val‖ < ρ := x₀.property
    rw [hp₀]; exact lt_of_lt_of_le hx hρ
  let e := (toricChartMap_isOpenEmbedding P.fan i).toOpenPartialHomeomorph (toricChartMap P.fan i)
  have htarget : e.target = Set.range (toricChartMap P.fan i) :=
    (toricChartMap_isOpenEmbedding P.fan i).toOpenPartialHomeomorph_target
  have hmem : x₀.val ∈ e.target := by rw [htarget, ← hp₀]; exact Set.mem_range_self _
  have hep : e.symm x₀.val = p₀ := by
    rw [← hp₀]
    exact (toricChartMap_isOpenEmbedding P.fan i).toOpenPartialHomeomorph_left_inv
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr ?_
  have hev : ∀ᶠ x in 𝓝 (x₀, a₀), (x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)).1.val ∈ e.target :=
    (continuous_subtype_val.comp continuous_fst).continuousAt (e.open_target.mem_nhds hmem)
  have hH : ContinuousAt (fun x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) =>
      toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i)
        (unitShearChart P.fan P.block P.shears m i
          (unitsAt C x.2.val m (toricHeight P.fan P.heightOne (toricChartMap P.fan i (e.symm x.1.val))))
          (e.symm x.1.val))) (x₀, a₀) := by
    let F : (P.fan.cone i).characterPoint × ℝ → _ := fun z =>
      unitShearChart P.fan P.block P.shears m i
        (unitsAt C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1))) z.1
    let G : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) → (P.fan.cone i).characterPoint × ℝ :=
      fun x => (e.symm x.1.val, x.2.val)
    have hc : ContinuousAt G (x₀, a₀) :=
      ((e.continuousAt_symm hmem).comp (x := (x₀, a₀))
        (continuous_subtype_val.comp continuous_fst).continuousAt).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousAt
    have h₀' : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i (e.symm x₀.val))‖ < C.radius := by
      rw [hep]; exact h₀
    have hF : ContinuousAt F (G (x₀, a₀)) := continuousAt_unitShear P C m i (e.symm x₀.val) a₀.val h₀'
    have hFG : ContinuousAt (toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i) ∘ F ∘ G)
        (x₀, a₀) :=
      (toricChartMap_continuous P.fan _).continuousAt.comp (hF.comp hc)
    exact hFG
  refine hH.congr ?_
  filter_upwards [hev] with x hx
  symm
  apply action_chart
  have := e.right_inv hx
  exact this.symm

end JointContinuity


section Proper
variable {g : ℕ} {ι : Type u}

/-- The hypotheses on the radius used for finite returns: the uniform lower bound of `L_a`. -/
private structure RadiusBound (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (ε : ℝ) : Prop where
  pos : 0 < ρ
  lt_one : ρ < 1
  le_radius : ρ ≤ C.radius
  margin_pos : 0 < margin P.block
  lower : ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
    ∀ v : Fin g → ℝ, margin P.block*‖v‖ ≤
      ‖(P.block.map (Int.cast : ℤ → ℝ)+a • perturbation C q).mulVec v‖
  upper : ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
    ‖realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ)+a • perturbation C q)‖ ≤
      ‖realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ))‖+margin P.block

private theorem dense_torus (g : ℕ) : Dense {z : Fin (g+1) → ℂ | ∀ k, z k ≠ 0} := by
  have : {z : Fin (g+1) → ℂ | ∀ k, z k ≠ 0} = Set.pi Set.univ (fun _ => ({0}ᶜ : Set ℂ)) := by
    ext z; simp
  rw [this]
  exact dense_pi Set.univ fun _ _ => dense_compl_singleton 0

/-- A maximal chart neighbourhood with coordinates bounded by `S`. -/
private def chartBall (P : PeriodicFan g ι) (i : ι) (S : ℝ) : Set (ToricFanSpace P.fan) :=
  toricChartMap P.fan i '' {p | ∀ k, ‖((P.fan.cone i).coordinateHomeomorph p).val k‖ < S}

private theorem isOpen_chartBall (P : PeriodicFan g ι) (i : ι) (S : ℝ) :
    IsOpen (chartBall P i S) := by
  apply toricChartMap_isOpenMap
  have : {p : (P.fan.cone i).characterPoint |
      ∀ k, ‖((P.fan.cone i).coordinateHomeomorph p).val k‖ < S} =
      ⋂ k, {p | ‖((P.fan.cone i).coordinateHomeomorph p).val k‖ < S} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt
    (((continuous_apply k).comp continuous_subtype_val).comp
      (P.fan.cone i).coordinateHomeomorph.continuous).norm continuous_const

private theorem mem_chartBall (P : PeriodicFan g ι) (x : ToricFanSpace P.fan) :
    ∃ i, IsMaximalCone P i ∧ ∃ n : ℕ, x ∈ chartBall P i (n+1) := by
  obtain ⟨i, hi, z, rfl⟩ := exists_maximalChartPoint P x
  refine ⟨i, hi, ⌈‖z‖⌉₊, maximalChartPoint P hi z, fun k => ?_, rfl⟩
  rw [coordinates_maximalChartPoint]
  calc ‖z k‖ ≤ ‖z‖ := norm_le_pi_norm z k
    _ ≤ ⌈‖z‖⌉₊ := Nat.le_ceil _
    _ < ⌈‖z‖⌉₊ + 1 := by linarith

/-- The position bound for a maximal chart ball. -/
private def ballBound (P : PeriodicFan g ι) (i : ι) (S ρ : ℝ) : ℝ :=
  (1 + (g+1) * (Real.log S / -Real.log ρ)) * ∑ k, ‖rayVec P i k‖

/-- Finite returns between two maximal chart balls: a uniform bound on the translation. -/
private theorem return_bound (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {i j : ι} (hi : IsMaximalCone P i) (hj : IsMaximalCone P j)
    {S S' : ℝ} (hS : 1 ≤ S) (hS' : 1 ≤ S') {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε))
    {m : Fin g → ℤ} (x : ToricTube P.fan P.heightOne ρ) (hx : x.val ∈ chartBall P i S)
    (hy : (correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x).val ∈ chartBall P j S') :
    margin P.block * ‖(fun l => (m l : ℝ))‖ ≤ ballBound P i S ρ + ballBound P j S' ρ := by
  set T := correctedToricAction P.fan P.heightOne P.block P.shears ρ
    (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m
  -- an open set of chart coordinates realizing the return
  let φ : (Fin (g+1) → ℂ) → ToricFanSpace P.fan := fun z => toricChartMap P.fan i (maximalChartPoint P hi z)
  have hφ : Continuous φ := (toricChartMap_continuous P.fan i).comp
    ((P.fan.cone i).coordinateHomeomorph.symm.continuous.comp
      (continuous_id.subtype_mk fun z => mem_smoothChartOpen_of_maximal P hi z))
  let V : Set (ToricFanSpace P.fan) :=
    Subtype.val '' (T ⁻¹' (Subtype.val ⁻¹' chartBall P j S'))
  have hV : IsOpen V := by
    let _ := (toricFanAtlas P.fan).charts
    have ho : IsOpen {y : ToricFanSpace P.fan | ‖toricHeight P.fan P.heightOne y‖ < ρ} :=
      isOpen_lt (toricHeight_holomorphic P.fan P.heightOne).continuous.norm continuous_const
    exact ho.isOpenMap_subtype_val _ (((isOpen_chartBall P j S').preimage continuous_subtype_val).preimage
      T.continuous)
  let O : Set (Fin (g+1) → ℂ) := {z | ∀ k, ‖z k‖ < S} ∩ φ ⁻¹' V
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (hV.preimage hφ)
    have : {z : Fin (g+1) → ℂ | ∀ k, ‖z k‖ < S} = ⋂ k, {z | ‖z k‖ < S} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_apply k).norm continuous_const
  have hOne : O.Nonempty := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨((P.fan.cone i).coordinateHomeomorph p).val, hp, ?_⟩
    change φ _ ∈ V
    simp only [φ, maximalChartPoint_coordinates P hi]
    exact ⟨x, hy, hpx.symm⟩
  obtain ⟨z, hzO, hz⟩ := (dense_torus g).inter_open_nonempty O hO hOne
  obtain ⟨hzS, ⟨x', hx'T, hx'⟩⟩ := hzO
  -- the torus point and its image
  have hz' : ∀ k, z k ≠ 0 := hz
  have hq0 : ∏ k, z k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hz' k
  have hheight : toricHeight P.fan P.heightOne x'.val = ∏ k, z k := by
    rw [hx']; exact toricHeight_maximalChartPoint P hi z
  have hqρ : ‖∏ k, z k‖ < ρ := by rw [← hheight]; exact x'.property
  let pt : ToricOpen g ρ := ⟨maximalTorusCoordinates P i z, fun l => by
    simp only [maximalTorusCoordinates]; exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hz' k),
    norm_pos_iff.mpr hq0, hqρ⟩
  have hx'd : x' = denseTorusPoint P ρ pt := by
    apply Subtype.ext
    rw [hx']
    exact denseTorusPoint_of_characters P ρ pt i _ (maximalChartPoint_characters P hi hz')
  have hdense := correctedAction_dense_formula P (scaledCorrection C a) ρ hR.le_radius m pt
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  have hTx' : T x' = Multiplicative.ofAdd m • denseTorusPoint P ρ pt := by rw [hx'd]; rfl
  rw [hdense] at hTx'
  set u' : Fin g → ℂ := fun l => pt.val.1 l * pt.val.2 ^ (P.block.mulVec m l) *
    Complex.exp (2*Real.pi*Complex.I*((scaledCorrection C a).value pt.val.2).mulVec
      (fun i => (m i:ℂ)) l) with hu'
  -- the image lies in the second chart ball with nonzero coordinates
  obtain ⟨p', hp'S, hp'⟩ := hx'T
  have hp'd : toricChartMap P.fan j p' = (denseTorusPoint P ρ ⟨(u', pt.val.2), by
      refine ⟨fun l => ?_, pt.property.2⟩
      exact mul_ne_zero (mul_ne_zero (pt.property.1 l)
        (zpow_ne_zero _ (norm_pos_iff.mp pt.property.2.1))) (Complex.exp_ne_zero _)⟩).val := by
    rw [hp', hTx']
  have hchar := denseTorusPoint_characters P ρ _ j p' hp'd
  set z' := ((P.fan.cone j).coordinateHomeomorph p').val
  have hz'0 : ∀ k, z' k ≠ 0 := by
    intro k
    change p' (Multiplicative.ofAdd ((P.fan.cone j).characterCoordinate k)) ≠ 0
    rw [hchar]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ ?_)
      (zpow_ne_zero _ (norm_pos_iff.mp pt.property.2.1))
    exact mul_ne_zero (mul_ne_zero (pt.property.1 l)
        (zpow_ne_zero _ (norm_pos_iff.mp pt.property.2.1))) (Complex.exp_ne_zero _)
  have hp'eq : maximalChartPoint P hj z' = p' := maximalChartPoint_coordinates P hj p'
  have huniq := torusCharacters_unique P hj p' (q := pt.val.2) (norm_pos_iff.mp pt.property.2.1) hchar
    (fun m' => by rw [← hp'eq]; exact maximalChartPoint_characters P hj hz'0 m')
  -- positions
  have hρ1 := hR.lt_one
  have hlog : Real.log ‖pt.val.2‖ ≠ 0 :=
    (Real.log_neg pt.property.2.1 (lt_trans pt.property.2.2 hρ1)).ne
  have hshift := position_shift P.block C a m pt.val.1 pt.val.2 pt.property.1
    (norm_pos_iff.mp pt.property.2.1) hlog
  have hb1 : ‖position (maximalTorusCoordinates P i z)‖ ≤ ballBound P i S ρ :=
    position_bound P i hz' hS (fun k => (hzS k).le) hR.pos hρ1 hqρ
  have hqz' : ∏ k, z' k = pt.val.2 := by
    have := huniq.2
    simp only [maximalTorusCoordinates] at this
    exact this.symm
  have hb2 : ‖position (maximalTorusCoordinates P j z')‖ ≤ ballBound P j S' ρ := by
    refine position_bound P j hz'0 hS' (fun k => (hp'S k).le) hR.pos hρ1 ?_
    rw [hqz']; exact pt.property.2.2
  have htor : maximalTorusCoordinates P j z' = (u', pt.val.2) := by
    ext1
    · exact huniq.1.symm
    · exact hqz'
  have hL := hR.lower a ha pt.val.2 pt.property.2.1 pt.property.2.2 (fun l => (m l : ℝ))
  have : (P.block.map (Int.cast : ℤ → ℝ) + a • perturbation C pt.val.2).mulVec (fun l => (m l : ℝ)) =
      position (maximalTorusCoordinates P j z') - position (maximalTorusCoordinates P i z) := by
    rw [htor, hshift]
    simp [pt]
  rw [this] at hL
  calc margin P.block * ‖(fun l => (m l : ℝ))‖
      ≤ ‖position (maximalTorusCoordinates P j z') - position (maximalTorusCoordinates P i z)‖ := hL
    _ ≤ ‖position (maximalTorusCoordinates P j z')‖ + ‖position (maximalTorusCoordinates P i z)‖ := norm_sub_le _ _
    _ ≤ ballBound P i S ρ + ballBound P j S' ρ := by linarith

private theorem finite_bounded (g : ℕ) (R : ℝ) :
    {m : Fin g → ℤ | ‖(fun l => (m l : ℝ))‖ ≤ R}.Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin g => Set.Icc (-⌈R⌉) ⌈R⌉)
    (fun _ => Set.finite_Icc _ _)).subset
  intro m hm l _
  have h := (norm_le_pi_norm (fun l => (m l:ℝ)) l).trans hm
  rw [Real.norm_eq_abs, abs_le] at h
  have hc := Int.le_ceil R
  constructor
  · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ (m l : ℝ) := by push_cast; linarith [h.1]
    exact_mod_cast this
  · have : (m l : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith [h.2]
    exact_mod_cast this

/-- The joint corrected action is properly discontinuous on the tube times the interval. -/
private theorem joint_properly_discontinuous (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) :
    letI := jointAction P C ρ hR.le_radius ε
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)) := by
  let _ := jointAction P C ρ hR.le_radius ε
  refine ⟨fun {K L} hK hL => ?_⟩
  let W : {i // IsMaximalCone P i} × ℕ → Set (ToricFanSpace P.fan) := fun t => chartBall P t.1.1 (t.2+1)
  have hWo : ∀ t, IsOpen (W t) := fun t => isOpen_chartBall P _ _
  have hcov : ∀ y, ∃ t, y ∈ W t := by
    intro y
    obtain ⟨i, hi, n, hn⟩ := mem_chartBall P y
    exact ⟨(⟨i, hi⟩, n), hn⟩
  have hc : Continuous (fun x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨T₁, hT₁⟩ := (hK.image hc).elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.mpr (hcov y))
  obtain ⟨T₂, hT₂⟩ := (hL.image hc).elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.mpr (hcov y))
  set R := (∑ t ∈ T₁, |ballBound P t.1.1 (t.2+1) ρ| + ∑ t ∈ T₂, |ballBound P t.1.1 (t.2+1) ρ|) /
    margin P.block
  refine ((finite_bounded g R).image Multiplicative.ofAdd).subset ?_
  rintro γ ⟨_, ⟨⟨x, a⟩, hk, rfl⟩, hLk⟩
  obtain ⟨t₁, ht₁, hxt⟩ := Set.mem_iUnion₂.mp (hT₁ ⟨(x, a), hk, rfl⟩)
  obtain ⟨t₂, ht₂, hyt⟩ := Set.mem_iUnion₂.mp (hT₂ ⟨γ • (x, a), hLk, rfl⟩)
  have hb := return_bound P C hR t₁.1.2 t₂.1.2 (S := t₁.2+1) (S' := t₂.2+1)
    (by have := t₁.2.cast_nonneg (α := ℝ); linarith)
    (by have := t₂.2.cast_nonneg (α := ℝ); linarith) a.2 (m := Multiplicative.toAdd γ) x hxt hyt
  refine ⟨Multiplicative.toAdd γ, ?_, rfl⟩
  change ‖(fun l => ((Multiplicative.toAdd γ) l : ℝ))‖ ≤ R
  rw [le_div_iff₀ hR.margin_pos, mul_comm]
  refine hb.trans (add_le_add ?_ ?_)
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |ballBound P t.1.1 (t.2+1) ρ|)
      (fun _ _ => abs_nonneg _) ht₁)
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |ballBound P t.1.1 (t.2+1) ρ|)
      (fun _ _ => abs_nonneg _) ht₂)

private theorem pow_injective_of_ne_one {g : ℕ} {γ : Multiplicative (Fin g → ℤ)} (hγ : γ ≠ 1) :
    Function.Injective (fun k : ℕ => γ ^ k) := by
  intro k k' h
  simp only at h
  by_contra hk
  apply hγ
  have h' : ((k : ℤ) - k') • Multiplicative.toAdd γ = 0 := by
    have := congrArg Multiplicative.toAdd h
    simp only [toAdd_pow] at this
    rw [sub_smul, natCast_zsmul, natCast_zsmul, this, sub_self]
  apply Multiplicative.toAdd.injective
  funext l
  have := congrFun h' l
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h0 | h0
  · exact absurd (by omega : k = k') hk
  · simpa using h0

/-- For each parameter the corrected action is properly discontinuous and free. -/
private theorem slice_properly_discontinuous (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) ρ hR.le_radius
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) ∧
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  have hJ := joint_properly_discontinuous P C hR
  let _ := jointAction P C ρ hR.le_radius ε
  let b : Set.Icc (-ε) (1+ε) := ⟨a, ha⟩
  have hslice : ∀ (γ : Multiplicative (Fin g → ℤ)) (x : ToricTube P.fan P.heightOne ρ),
      γ • (x, b) = (γ • x, b) := fun _ _ => rfl
  constructor
  · refine ⟨fun {K L} hK hL => ?_⟩
    refine (hJ.finite_disjoint_inter_image (hK.prod (isCompact_singleton (x := b)))
      (hL.prod (isCompact_singleton (x := b)))).subset ?_
    rintro γ ⟨_, ⟨x, hx, rfl⟩, hL'⟩
    exact ⟨(γ • x, b), ⟨(x, b), ⟨hx, rfl⟩, hslice γ x⟩, ⟨hL', rfl⟩⟩
  · refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ x hγ => ?_
    by_contra hne
    have hfin := hJ.finite_disjoint_inter_image (isCompact_singleton (x := (x, b)))
      (isCompact_singleton (x := (x, b)))
    apply Set.infinite_range_of_injective (pow_injective_of_ne_one hne)
    refine hfin.subset ?_
    rintro _ ⟨k, rfl⟩
    have hk : γ ^ k • x = x := by
      induction k with
      | zero => rw [pow_zero]; exact one_smul (Multiplicative (Fin g → ℤ)) x
      | succ k ih => rw [pow_succ, mul_smul, hγ, ih]
    exact ⟨(x, b), ⟨(x, b), rfl, by show γ ^ k • (x, b) = (x, b); rw [hslice, hk]⟩, rfl⟩

end Proper


section Slice
variable {g : ℕ} {ι : Type u}

private theorem tube_t2_secondCountable [Countable ι] (P : PeriodicFan g ι) (ρ : ℝ) :
    T2Space (ToricTube P.fan P.heightOne ρ) ∧ SecondCountableTopology (ToricTube P.fan P.heightOne ρ) := by
  obtain ⟨h1, h2⟩ := toricFan_hausdorff_secondCountable P.fan
  exact ⟨inferInstanceAs (T2Space {x : ToricFanSpace P.fan // _}),
    Topology.IsInducing.subtypeVal.secondCountableTopology⟩

private theorem tube_locallyCompact (P : PeriodicFan g ι) (ρ : ℝ) :
    LocallyCompactSpace (ToricTube P.fan P.heightOne ρ) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  exact ChartedSpace.locallyCompactSpace (Fin (g+1) → ℂ) _

/-- Each corrected transformation is holomorphic on the tube. -/
private theorem action_holomorphic (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ) :
    letI := correctedAction P (scaledCorrection C a) ρ hρ
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    ∀ γ : Multiplicative (Fin g → ℤ),
      ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
        (fun x : ToricTube P.fan P.heightOne ρ => γ • x) := fun γ =>
  (correctedAction_holomorphic P (scaledCorrection C a) ρ hρ (Multiplicative.toAdd γ)).1

/-- The quotient by the corrected action is a covering quotient with Hausdorff second-countable
base. -/
private theorem slice_covering [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) ρ hR.le_radius
    IsQuotientCoveringMap (filledMk P (scaledCorrection C a) ρ hR.le_radius)
      (Multiplicative (Fin g → ℤ)) ∧
    T2Space (Filled P (scaledCorrection C a) ρ hR.le_radius) ∧
    SecondCountableTopology (Filled P (scaledCorrection C a) ρ hR.le_radius) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  obtain ⟨hpd, hfree⟩ := slice_properly_discontinuous P C hR ha
  obtain ⟨ht2, hsc⟩ := tube_t2_secondCountable P ρ
  have := tube_locallyCompact P ρ
  have hcont : ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) :=
    ⟨fun γ => (correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hR.le_radius) (Multiplicative.toAdd γ)).continuous⟩
  exact free_quotient_topology

/-- The complex atlas of a filled quotient. -/
private def sliceAtlas [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Atlas (Fin (g+1) → ℂ) (Filled P (scaledCorrection C a) ρ hR.le_radius) :=
  letI := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
  haveI := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  ⟨CoveringQuotient.chartedSpace (E := Fin (g+1) → ℂ) (slice_covering P C hR ha).1,
    (ComplexManifold.quotient_isManifold (slice_covering P C hR ha).1
      (action_holomorphic P C ρ hR.le_radius a)).1⟩

private theorem slice_local [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    letI := (sliceAtlas P C hR ha).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (filledMk P (scaledCorrection C a) ρ hR.le_radius) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  exact (ComplexManifold.quotient_isManifold (slice_covering P C hR ha).1
    (action_holomorphic P C ρ hR.le_radius a)).2

private theorem tubeHeight_holomorphic (P : PeriodicFan g ι) (ρ : ℝ) :
    Hol (toricTubeAtlas P.fan P.heightOne ρ).charts complexCharts
      (fun x : ToricTube P.fan P.heightOne ρ => toricHeight P.fan P.heightOne x.val) := by
  let _ := (toricFanAtlas P.fan).charts
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  exact (toricHeight_holomorphic P.fan P.heightOne).comp
    (toricTube_inclusion_localBiholomorphic P.fan P.heightOne ρ).contMDiff

private theorem slice_height_holomorphic [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
    {ρ ε : ℝ} (hR : RadiusBound P C ρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Hol (sliceAtlas P C hR ha).charts complexCharts
      (fun x => (filledHeight P (scaledCorrection C a) ρ hR.le_radius x).val) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  exact (ComplexManifold.holomorphic_quotient_iff (slice_covering P C hR ha).1
    (action_holomorphic P C ρ hR.le_radius a) _).mpr (tubeHeight_holomorphic P ρ)

end Slice


section NormalCoordinates

/-- A holomorphic coordinate change near a point of a coordinate hyperplane arrangement in which
the product of all coordinates becomes the product of the first `k` coordinates, all vanishing at
the point. -/
private theorem normal_coordinates {d : ℕ} (w₀ : Fin d → ℂ) (h0 : ∏ l, w₀ l = 0) :
    ∃ ψ : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ), w₀ ∈ ψ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
      ContDiffOn ℂ 1 ψ ψ.source ∧ ContDiffOn ℂ 1 ψ.symm ψ.target ∧
      (∀ i : Fin d, i.val < k → ψ w₀ i = 0) ∧
      ∀ w ∈ ψ.source, ∏ l, w l = ∏ i : Fin d with i.val < k, ψ w i := by
  classical
  set Z := Finset.univ.filter (fun l => w₀ l = 0) with hZ
  set k := Z.card with hkdef
  have hk0 : 0 < k := by
    obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.mp h0
    exact Finset.card_pos.mpr ⟨l, by simp [hZ, hl]⟩
  have hkd : k ≤ d := by
    have := Finset.card_le_univ Z
    simpa using this
  have h1 : Fintype.card {i : Fin d // i.val < k} = Fintype.card {l // l ∈ Z} := by
    rw [Fintype.card_fin_lt_of_le hkd, Fintype.card_coe]
  have h2 : Fintype.card {i : Fin d // ¬ i.val < k} = Fintype.card {l // l ∉ Z} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin_lt_of_le hkd,
      Fintype.card_coe]
  let π : Fin d ≃ Fin d :=
    Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2)
  have hπ : ∀ i, π i ∈ Z ↔ i.val < k := by
    intro i
    by_cases hi : i.val < k
    · have : π i = (Fintype.equivOfCardEq h1 ⟨i, hi⟩ : Fin d) := by
        have e1 : (Equiv.sumCompl (fun x : Fin d => x.val < k)).symm i = Sum.inl ⟨i, hi⟩ :=
          Equiv.sumCompl_symm_apply_of_pos (p := fun x : Fin d => x.val < k) hi
        simp only [π, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCongr_apply, e1, Sum.map_inl,
          Equiv.sumCompl_apply_inl]
      rw [this]
      exact iff_of_true ((Fintype.equivOfCardEq h1) ⟨i, hi⟩).property hi
    · have : π i = (Fintype.equivOfCardEq h2 ⟨i, hi⟩ : Fin d) := by
        have e1 : (Equiv.sumCompl (fun x : Fin d => x.val < k)).symm i = Sum.inr ⟨i, hi⟩ :=
          Equiv.sumCompl_symm_apply_of_neg (p := fun x : Fin d => x.val < k) hi
        simp only [π, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCongr_apply, e1, Sum.map_inr,
          Equiv.sumCompl_apply_inr]
      rw [this]
      exact iff_of_false ((Fintype.equivOfCardEq h2) ⟨i, hi⟩).property hi
  let i₀ : Fin d := ⟨0, by omega⟩
  have hi₀ : i₀.val < k := hk0
  let u : (Fin d → ℂ) → ℂ := fun w => ∏ i : Fin d with ¬ i.val < k, w (π i)
  let u' : (Fin d → ℂ) → ℂ := fun w => ∏ i : Fin d with ¬ i.val < k, w i
  let f : (Fin d → ℂ) → (Fin d → ℂ) := fun w i => w (π i) * (if i = i₀ then u w else 1)
  let f' : (Fin d → ℂ) → (Fin d → ℂ) := fun w l =>
    w (π.symm l) / (if π.symm l = i₀ then u' w else 1)
  let S : Set (Fin d → ℂ) := {w | ∀ i : Fin d, ¬ i.val < k → w (π i) ≠ 0}
  let T : Set (Fin d → ℂ) := {w | ∀ i : Fin d, ¬ i.val < k → w i ≠ 0}
  have hne (i : Fin d) (hi : ¬ i.val < k) : i ≠ i₀ := by rintro rfl; exact hi hi₀
  have huS (w) (hw : w ∈ S) : u w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    hw i (Finset.mem_filter.mp hi).2
  have huT (w) (hw : w ∈ T) : u' w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    hw i (Finset.mem_filter.mp hi).2
  have hfS (w) (i : Fin d) (hi : ¬ i.val < k) : f w i = w (π i) := by
    simp [f, hne i hi]
  have hu'f (w) : u' (f w) = u w := by
    refine Finset.prod_congr rfl fun i hi => hfS w i (Finset.mem_filter.mp hi).2
  have hf'T (w) (i : Fin d) (hi : ¬ i.val < k) : f' w (π i) = w i := by
    simp [f', hne i hi]
  have huf' (w) : u (f' w) = u' w := by
    refine Finset.prod_congr rfl fun i hi => hf'T w i (Finset.mem_filter.mp hi).2
  have hSopen : IsOpen S := by
    have : S = ⋂ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < k), {w | w (π i) ≠ 0} := by
      ext w; simp [S]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (continuous_apply _) continuous_const
  have hTopen : IsOpen T := by
    have : T = ⋂ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < k), {w | w i ≠ 0} := by
      ext w; simp [T]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (continuous_apply _) continuous_const
  have hfc : ContDiff ℂ 1 f := by
    refine contDiff_pi.mpr fun i => ?_
    refine (contDiff_apply ℂ ℂ (π i)).mul ?_
    split
    · exact contDiff_prod fun j _ => contDiff_apply ℂ ℂ (π j)
    · exact contDiff_const
  have hf'c : ContDiffOn ℂ 1 f' T := by
    refine contDiffOn_pi.mpr fun l => ?_
    refine ((contDiff_apply ℂ ℂ (π.symm l)).contDiffOn).div ?_ ?_
    · split
      · exact (contDiff_prod fun j _ => contDiff_apply ℂ ℂ j).contDiffOn
      · exact contDiffOn_const
    · intro w hw
      split
      · exact huT w hw
      · exact one_ne_zero
  let ψ : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ) :=
    { toFun := f
      invFun := f'
      source := S
      target := T
      map_source' := fun w hw i hi => by rw [hfS w i hi]; exact hw i hi
      map_target' := fun w hw i hi => by rw [hf'T w i hi]; exact hw i hi
      left_inv' := by
        intro w hw
        funext l
        simp only [f', f]
        by_cases hl : π.symm l = i₀
        · rw [if_pos hl, if_pos hl, hu'f, Equiv.apply_symm_apply, mul_div_cancel_right₀ _ (huS w hw)]
        · rw [if_neg hl, if_neg hl, mul_one, div_one, Equiv.apply_symm_apply]
      right_inv' := by
        intro w hw
        funext i
        simp only [f, f']
        by_cases hi : i = i₀
        · rw [if_pos hi, Equiv.symm_apply_apply, if_pos hi, huf', div_mul_cancel₀ _ (huT w hw)]
        · rw [if_neg hi, Equiv.symm_apply_apply, if_neg hi, div_one, mul_one]
      open_source := hSopen
      open_target := hTopen
      continuousOn_toFun := hfc.continuous.continuousOn
      continuousOn_invFun := hf'c.continuousOn }
  refine ⟨ψ, ?_, k, hk0, hkd, hfc.contDiffOn, hf'c, ?_, ?_⟩
  · intro i hi hzero
    have : π i ∈ Z := by simp [hZ, hzero]
    exact hi ((hπ i).mp this)
  · intro i hi
    change w₀ (π i) * _ = 0
    have : π i ∈ Z := (hπ i).mpr hi
    rw [(Finset.mem_filter.mp this).2, zero_mul]
  · intro w hw
    change ∏ l, w l = ∏ i : Fin d with i.val < k, f w i
    simp only [f]
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin d => i.val < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos hmem, ← Equiv.prod_comp π,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => i.val < k)]

end NormalCoordinates

section Crossings
variable {g : ℕ} {ι : Type u}

/-- The height of each filled quotient has reduced local normal crossings. -/
private theorem slice_normal_crossings [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
    {ρ ε : ℝ} (hR : RadiusBound P C ρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    NormalCrossings (sliceAtlas P C hR ha)
      (fun x => (filledHeight P (scaledCorrection C a) ρ hR.le_radius x).val) := by
  intro x hx0
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have hTm := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let _ := (toricFanAtlas P.fan).charts
  have hFm := (toricFanAtlas P.fan).manifold
  have hq := (slice_covering P C hR ha).1
  have hG := action_holomorphic P C ρ hR.le_radius a
  let _ := (sliceAtlas P C hR ha).charts
  obtain ⟨y₀, rfl⟩ := hq.surjective x
  obtain ⟨i, hi, z₀, hz₀⟩ := exists_maximalChartPoint P y₀.val
  have hprod : ∏ k, z₀ k = 0 := by
    rw [← toricHeight_maximalChartPoint P hi, hz₀]; exact hx0
  obtain ⟨ψ, hψ0, k, hk0, hkd, hψc, hψc', hψz, hψp⟩ := normal_coordinates z₀ hprod
  obtain ⟨hθs, hθt, hθv, hθh, hθh'⟩ := toricChartPartialHomeomorph_spec P.fan i
  set θ := toricChartPartialHomeomorph P.fan i with hθdef
  let U := toricTubeOpen P.fan P.heightOne ρ
  have hU : Nonempty U := ⟨y₀⟩
  let θT : OpenPartialHomeomorph (ToricTube P.fan P.heightOne ρ) (Fin (g+1) → ℂ) :=
    θ.subtypeRestr hU
  have hθTs : θT.source = Subtype.val ⁻¹' θ.source := θ.subtypeRestr_source hU
  let σ := CoveringQuotient.localInverse hq y₀
  have hσs : (filledMk P (scaledCorrection C a) ρ hR.le_radius y₀) ∈ σ.source :=
    hq.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hσv : σ (filledMk P (scaledCorrection C a) ρ hR.le_radius y₀) = y₀ :=
    hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
  have hy₀θ : y₀ ∈ θT.source := by
    rw [hθTs]; show y₀.val ∈ θ.source; rw [hθs, ← hz₀]; exact Set.mem_range_self _
  have hθTy₀ : θT y₀ = z₀ := by
    change θ y₀.val = z₀
    rw [← hz₀, hθv, coordinates_maximalChartPoint]
  -- holomorphy of the pieces
  have hσh : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 σ σ.source :=
    CoveringQuotient.localInverse_holomorphic hq 1 hG y₀
  have hθTh : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θT θT.source := by
    have h1 : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ θ.source := hθh
    refine h1.comp (contMDiff_subtype_val (U := U)).contMDiffOn ?_
    intro y hy; rw [hθTs] at hy; exact hy
  have hψh : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 ψ ψ.source :=
    hψc.contMDiffOn
  have hqh : ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (filledMk P (scaledCorrection C a) ρ hR.le_radius) :=
    (ComplexManifold.quotient_isManifold hq hG).2.contMDiff
  have hθTh' : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θT.symm θT.target := by
    intro w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hwθ : w ∈ θ.target := θ.subtypeRestr_target_subset hU hw
    have h1 : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ.symm w :=
      (show ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ.symm θ.target from hθh').contMDiffAt
        (θ.open_target.mem_nhds hwθ)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
        (Subtype.val ∘ θT.symm) w := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [θT.open_target.mem_nhds hw] with w' hw'
      exact θ.subtypeRestr_symm_apply hU hw'
    exact ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
      (ComplexManifold.open_inclusion U (θT.symm w)) (θT.continuousAt_symm hw) h2
  have hψh' : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 ψ.symm ψ.target :=
    hψc'.contMDiffOn
  refine ⟨σ.trans (θT.trans ψ), ?_, k, hk0, hkd, ?_, ?_, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨hσs, ?_⟩
    rw [hσv]
    refine ⟨hy₀θ, ?_⟩
    rw [hθTy₀]; exact hψ0
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage] at hy
    obtain ⟨hyσ, hyθ, hyψ⟩ := hy
    have h1 := hσh.contMDiffAt (σ.open_source.mem_nhds hyσ)
    have h2 := hθTh.contMDiffAt (θT.open_source.mem_nhds hyθ)
    have h3 := hψh.contMDiffAt (ψ.open_source.mem_nhds hyψ)
    exact (h3.comp y (h2.comp y h1)).contMDiffWithinAt
  · intro w hw
    simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage,
      OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply] at hw
    obtain ⟨⟨hwψ, hwθ⟩, -⟩ := hw
    have h3 := hψh'.contMDiffAt (ψ.open_target.mem_nhds hwψ)
    have h2 := hθTh'.contMDiffAt (θT.open_target.mem_nhds hwθ)
    have h1 : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 σ.symm (θT.symm (ψ.symm w)) := by
      have : (σ.symm : ToricTube P.fan P.heightOne ρ → Filled P (scaledCorrection C a) ρ hR.le_radius) =
          filledMk P (scaledCorrection C a) ρ hR.le_radius :=
        CoveringQuotient.localInverse_symm hq y₀
      rw [this]; exact hqh _
    have := h1.comp w (h2.comp w h3)
    simp only [OpenPartialHomeomorph.coe_trans_symm]
    exact this.contMDiffWithinAt
  · intro l hl
    change ψ (θT (σ _)) l = 0
    rw [hσv, hθTy₀]
    exact hψz l hl
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage] at hy
    obtain ⟨hyσ, hyθ, hyψ⟩ := hy
    have hqy : filledMk P (scaledCorrection C a) ρ hR.le_radius (σ y) = y :=
      hq.isCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hyσ
    have hmem : (σ y).val ∈ θ.source := by rw [hθTs] at hyθ; exact hyθ
    rw [hθs] at hmem
    obtain ⟨p, hp⟩ := hmem
    change (filledHeight P (scaledCorrection C a) ρ hR.le_radius y).val = ∏ l : Fin (g+1) with l.val < k,
      ψ (θT (σ y)) l
    have hh : (filledHeight P (scaledCorrection C a) ρ hR.le_radius y).val =
        toricHeight P.fan P.heightOne (σ y).val := by
      conv_lhs => rw [← hqy]
      rfl
    rw [hh, ← hp, ← maximalChartPoint_coordinates P hi p, toricHeight_maximalChartPoint]
    have hθT : θT (σ y) = ((P.fan.cone i).coordinateHomeomorph p).val := by
      change θ (σ y).val = _
      rw [← hp, hθv]
    rw [← hψp _ (hθT ▸ hyψ), hθT]

end Crossings


section Translate
variable {g : ℕ} {ι : Type u}

/-- Positive-height points have translates in finitely many maximal charts with coordinates of
modulus at most one. -/
private theorem translate_into_charts (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) :
    ∃ J₀ : Finset ι, ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ x : ToricTube P.fan P.heightOne ρ,
      toricHeight P.fan P.heightOne x.val ≠ 0 →
      ∃ m : Fin g → ℤ, ∃ j ∈ J₀, ∃ hj : IsMaximalCone P j, ∃ w : Fin (g+1) → ℂ, (∀ k, ‖w k‖ ≤ 1) ∧
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x).val =
          toricChartMap P.fan j (maximalChartPoint P hj w) := by
  classical
  set R₀ := ‖realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ))‖ + margin P.block
  have hF := P.locallyFinite.finite_nonempty_inter_compact
    (isCompact_closedBall (0 : Fin g → ℝ) R₀)
  choose jmax hjmax hjface using P.pure
  refine ⟨hF.toFinset.image jmax, ?_⟩
  intro a ha x hx
  obtain ⟨i, hi, z, hz⟩ := exists_maximalChartPoint P x.val
  have hheight : toricHeight P.fan P.heightOne x.val = ∏ k, z k := by
    rw [← hz]; exact toricHeight_maximalChartPoint P hi z
  have hq0 : ∏ k, z k ≠ 0 := by rw [← hheight]; exact hx
  have hz' : ∀ k, z k ≠ 0 := fun k => (Finset.prod_ne_zero_iff.mp hq0) k (Finset.mem_univ k)
  have hqρ : ‖∏ k, z k‖ < ρ := by rw [← hheight]; exact x.property
  let pt : ToricOpen g ρ := ⟨maximalTorusCoordinates P i z, fun l => by
    simp only [maximalTorusCoordinates]; exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hz' k),
    norm_pos_iff.mpr hq0, hqρ⟩
  have hxd : x = denseTorusPoint P ρ pt := by
    apply Subtype.ext
    rw [← hz]
    exact denseTorusPoint_of_characters P ρ pt i _ (maximalChartPoint_characters P hi hz')
  set q := pt.val.2
  have hq0' : 0 < ‖q‖ := pt.property.2.1
  have hqρ' : ‖q‖ < ρ := pt.property.2.2
  have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq0' (lt_trans hqρ' hR.lt_one)
  set L := P.block.map (Int.cast : ℤ → ℝ) + a • perturbation C q
  -- solve `L α = p`
  have hinj : Function.Injective L.mulVec := by
    intro v w hvw
    have h := hR.lower a ha q hq0' hqρ' (v - w)
    rw [Matrix.mulVec_sub, hvw, sub_self, norm_zero] at h
    have : ‖v - w‖ = 0 := le_antisymm
      (by nlinarith [hR.margin_pos, norm_nonneg (v - w)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  obtain ⟨α, hα⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)) (position pt.val)
  set m : Fin g → ℤ := fun l => -⌊α l⌋
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  have hdense := correctedAction_dense_formula P (scaledCorrection C a) ρ hR.le_radius m pt
  have hT : correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x =
      Multiplicative.ofAdd m • denseTorusPoint P ρ pt := by rw [hxd]; rfl
  rw [hdense] at hT
  set u' : Fin g → ℂ := fun l => pt.val.1 l * q ^ (P.block.mulVec m l) *
    Complex.exp (2*Real.pi*Complex.I*((scaledCorrection C a).value q).mulVec
      (fun i => (m i:ℂ)) l) with hu'
  have hu'0 : ∀ l, u' l ≠ 0 := fun l => mul_ne_zero (mul_ne_zero (pt.property.1 l)
    (zpow_ne_zero _ (norm_pos_iff.mp hq0'))) (Complex.exp_ne_zero _)
  -- the translated position lies in the bounded ball
  have hpos : position (u', q) = L.mulVec (α - fun l => (⌊α l⌋ : ℝ)) := by
    have := position_shift P.block C a m pt.val.1 q pt.property.1 (norm_pos_iff.mp hq0') hlog.ne
    rw [this, Matrix.mulVec_sub, ← hα]
    have hm : (fun l => (m l : ℝ)) = -(fun l => (⌊α l⌋ : ℝ)) := by funext l; simp [m]
    rw [hm, Matrix.mulVec_neg, ← sub_eq_add_neg]
  have hball : position (u', q) ∈ Metric.closedBall (0 : Fin g → ℝ) R₀ := by
    rw [mem_closedBall_zero_iff, hpos, ← realMatrixOperator_apply]
    calc ‖realMatrixOperator L (α - fun l => (⌊α l⌋ : ℝ))‖
        ≤ ‖realMatrixOperator L‖ * ‖α - fun l => (⌊α l⌋ : ℝ)‖ := (realMatrixOperator L).le_opNorm _
      _ ≤ R₀ * 1 := by
          refine mul_le_mul (hR.upper a ha q hq0' hqρ') ?_ (norm_nonneg _)
            (add_nonneg (norm_nonneg _) hR.margin_pos.le)
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          rw [abs_le]
          constructor <;> linarith [Int.floor_le (α l), Int.lt_floor_add_one (α l)]
      _ = R₀ := mul_one _
  -- the slice containing it and the corresponding maximal chart
  have hcov : position (u', q) ∈ ⋃ i, fanSlice P.fan i := by rw [P.complete]; trivial
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hcov
  have hi'F : i' ∈ hF.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨_, hi', hball⟩
  set j := jmax i'
  have hj : IsMaximalCone P j := hjmax i'
  have hslice : Fin.lastCases 1 (position (u', q)) ∈ (P.fan.cone j).realCone :=
    (hjface i').subset hi'
  let pt' : ToricOpen g ρ := ⟨(u', q), fun l => hu'0 l, pt.property.2⟩
  let tc := torusCharacter P.fan j u' q hu'0 (norm_pos_iff.mp hq0')
  have hyc : (correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x).val =
      toricChartMap P.fan j tc := by
    rw [hT]
    exact (denseTorusPoint_of_characters P ρ pt' j tc
      (torusCharacter_apply P.fan j u' q hu'0 (norm_pos_iff.mp hq0'))).symm
  refine ⟨m, j, Finset.mem_image.mpr ⟨i', hi'F, rfl⟩, hj,
    ((P.fan.cone j).coordinateHomeomorph tc).val, fun k => ?_, ?_⟩
  · -- the coordinates have modulus at most one
    set c := (P.fan.cone j).characterCoordinate k
    change ‖tc (Multiplicative.ofAdd c)‖ ≤ 1
    rw [torusCharacter_apply]
    have hpos' : 0 < ‖(∏ l : Fin g, u' l ^ c.val l.castSucc) * q ^ c.val (Fin.last g)‖ :=
      norm_pos_iff.mpr (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (hu'0 l))
        (zpow_ne_zero _ (norm_pos_iff.mp hq0')))
    rw [← Real.log_nonpos_iff hpos'.le]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun l _ =>
        zpow_ne_zero _ (hu'0 l)))
      (norm_ne_zero_iff.mpr (zpow_ne_zero (c.val (Fin.last g)) (norm_pos_iff.mp hq0'))),
      log_norm_prod_zpow _ _ hu'0, norm_zpow, Real.log_zpow]
    have hnn := (P.fan.cone j).character_nonneg c _ hslice
    have hdot : dotProduct (fun t => (c.val t : ℝ)) (Fin.lastCases 1 (position (u', q))) =
        ∑ l : Fin g, (c.val l.castSucc : ℝ) * (Real.log ‖u' l‖ / Real.log ‖q‖) + c.val (Fin.last g) := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp [position]
    rw [hdot] at hnn
    have key : ∑ l : Fin g, (c.val l.castSucc : ℝ) * Real.log ‖u' l‖ + c.val (Fin.last g) * Real.log ‖q‖ =
        Real.log ‖q‖ * (∑ l : Fin g, (c.val l.castSucc : ℝ) * (Real.log ‖u' l‖ / Real.log ‖q‖) +
          c.val (Fin.last g)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hl := hlog.ne
        field_simp
      · ring
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg hlog.le hnn
  · rw [hyc, maximalChartPoint_coordinates]

end Translate


section Sublevel
variable {g : ℕ} {ι : Type u}

private def unitCompact (g : ℕ) (η : ℝ) : Set (Fin (g+1) → ℂ) :=
  {z | (∀ k, ‖z k‖ ≤ 1) ∧ ‖∏ k, z k‖ ≤ η}

private theorem isCompact_unitCompact (g : ℕ) (η : ℝ) : IsCompact (unitCompact g η) := by
  refine (isCompact_closedBall (0 : Fin (g+1) → ℂ) 1).of_isClosed_subset ?_ ?_
  · refine IsClosed.inter ?_ ?_
    · show IsClosed {z : Fin (g+1) → ℂ | ∀ k, ‖z k‖ ≤ 1}
      have : {z : Fin (g+1) → ℂ | ∀ k, ‖z k‖ ≤ 1} = ⋂ k, {z | ‖z k‖ ≤ 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_le (continuous_apply k).norm continuous_const
    · exact isClosed_le (continuous_finsetProd _ fun k _ => continuous_apply k).norm continuous_const
  · intro z hz
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz.1

/-- The union of the unit polydisc pieces of height at most `η` in finitely many maximal charts. -/
private def chartCompact (P : PeriodicFan g ι) (J₀ : Finset ι) (η : ℝ) : Set (ToricFanSpace P.fan) :=
  ⋃ j ∈ J₀, {y | ∃ hj : IsMaximalCone P j, ∃ z ∈ unitCompact g η, toricChartMap P.fan j (maximalChartPoint P hj z) = y}

private theorem continuous_maxPoint_chart (P : PeriodicFan g ι) {j : ι} (hj : IsMaximalCone P j) :
    Continuous (fun z => toricChartMap P.fan j (maximalChartPoint P hj z)) :=
  (toricChartMap_continuous P.fan j).comp
    ((P.fan.cone j).coordinateHomeomorph.symm.continuous.comp
      (continuous_id.subtype_mk fun z => mem_smoothChartOpen_of_maximal P hj z))

private theorem isCompact_chartCompact (P : PeriodicFan g ι) (J₀ : Finset ι) (η : ℝ) :
    IsCompact (chartCompact P J₀ η) := by
  refine J₀.isCompact_biUnion fun j _ => ?_
  by_cases hj : IsMaximalCone P j
  · have : {y | ∃ hj : IsMaximalCone P j, ∃ z ∈ unitCompact g η,
        toricChartMap P.fan j (maximalChartPoint P hj z) = y} =
        (fun z => toricChartMap P.fan j (maximalChartPoint P hj z)) '' unitCompact g η := by
      ext y; constructor
      · rintro ⟨_, z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨hj, z, hz, rfl⟩
    rw [this]
    exact (isCompact_unitCompact g η).image (continuous_maxPoint_chart P hj)
  · have : {y | ∃ hj : IsMaximalCone P j, ∃ z ∈ unitCompact g η,
        toricChartMap P.fan j (maximalChartPoint P hj z) = y} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩; exact hj h
    rw [this]; exact isCompact_empty

private theorem chartCompact_height (P : PeriodicFan g ι) (J₀ : Finset ι) (η : ℝ)
    {y : ToricFanSpace P.fan} (hy : y ∈ chartCompact P J₀ η) :
    ‖toricHeight P.fan P.heightOne y‖ ≤ η := by
  obtain ⟨j, -, hj, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hy
  rw [toricHeight_maximalChartPoint]
  exact hz.2

/-- The compact part of the tube over the chart pieces. -/
private def tubeCompact (P : PeriodicFan g ι) (ρ : ℝ) (J₀ : Finset ι) (η : ℝ) :
    Set (ToricTube P.fan P.heightOne ρ) :=
  Subtype.val ⁻¹' chartCompact P J₀ η

private theorem isCompact_tubeCompact (P : PeriodicFan g ι) {ρ η : ℝ} (hη : η < ρ)
    (J₀ : Finset ι) : IsCompact (tubeCompact P ρ J₀ η) := by
  refine (Topology.IsInducing.isCompact_iff
    (f := (Subtype.val : ToricTube P.fan P.heightOne ρ → ToricFanSpace P.fan))
    Topology.IsInducing.subtypeVal).mpr ?_
  have : Subtype.val '' tubeCompact P ρ J₀ η = chartCompact P J₀ η := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      exact ⟨⟨y, lt_of_le_of_lt (chartCompact_height P J₀ η hy) hη⟩, hy, rfl⟩
  rw [this]
  exact isCompact_chartCompact P J₀ η

/-- Translates of positive-height points of height at most `η` meet the compact part. -/
private theorem positive_translate (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {J₀ : Finset ι}
    (hJ : ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ x : ToricTube P.fan P.heightOne ρ,
      toricHeight P.fan P.heightOne x.val ≠ 0 →
      ∃ m : Fin g → ℤ, ∃ j ∈ J₀, ∃ hj : IsMaximalCone P j, ∃ w : Fin (g+1) → ℂ, (∀ k, ‖w k‖ ≤ 1) ∧
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x).val =
          toricChartMap P.fan j (maximalChartPoint P hj w))
    {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) {η : ℝ} (x : ToricTube P.fan P.heightOne ρ)
    (hx0 : toricHeight P.fan P.heightOne x.val ≠ 0) (hxη : ‖toricHeight P.fan P.heightOne x.val‖ ≤ η) :
    ∃ m : Fin g → ℤ, correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x ∈ tubeCompact P ρ J₀ η := by
  obtain ⟨m, j, hjJ, hj, w, hw, hT⟩ := hJ a ha x hx0
  refine ⟨m, Set.mem_iUnion₂.mpr ⟨j, hjJ, hj, w, ⟨hw, ?_⟩, hT.symm⟩⟩
  rw [← toricHeight_maximalChartPoint P hj w, ← hT,
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ _ m 0 x).2.2.2]
  exact hxη

end Sublevel


section Properness
variable {g : ℕ} {ι : Type u}

/-- Every central point is a limit of nearby positive-height points of small height in a
maximal chart, all lying in a prescribed closed set. -/
private theorem central_limit (P : PeriodicFan g ι) {ρ η : ℝ} (hη0 : 0 < η) (hηρ : η < ρ)
    {Y : Type*} [TopologicalSpace Y] (F : ToricTube P.fan P.heightOne ρ → Y) (hF : Continuous F)
    (t : Set Y) (ht : IsClosed t)
    (hpos : ∀ x : ToricTube P.fan P.heightOne ρ, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ‖toricHeight P.fan P.heightOne x.val‖ ≤ η → F x ∈ t)
    (x : ToricTube P.fan P.heightOne ρ) (hx0 : toricHeight P.fan P.heightOne x.val = 0) :
    F x ∈ t := by
  obtain ⟨j, hj, z₀, hz₀⟩ := exists_maximalChartPoint P x.val
  have hprod : ∏ k, z₀ k = 0 := by rw [← toricHeight_maximalChartPoint P hj, hz₀, hx0]
  let V : Set (Fin (g+1) → ℂ) := {z | ‖∏ k, z k‖ < ρ}
  let G : V → ToricTube P.fan P.heightOne ρ := fun v =>
    ⟨toricChartMap P.fan j (maximalChartPoint P hj v.val), by
      rw [toricHeight_maximalChartPoint]; exact v.property⟩
  have hG : Continuous G :=
    ((continuous_maxPoint_chart P hj).comp continuous_subtype_val).subtype_mk _
  let v₀ : V := ⟨z₀, by show ‖∏ k, z₀ k‖ < ρ; rw [hprod, norm_zero]; linarith⟩
  have hGv₀ : G v₀ = x := Subtype.ext hz₀
  let O : Set (Fin (g+1) → ℂ) := {z | ‖∏ k, z k‖ < η}
  have hO : IsOpen O := isOpen_lt (continuous_finsetProd _ fun k _ => continuous_apply k).norm
    continuous_const
  let A : Set V := Subtype.val ⁻¹' (O ∩ {z | ∀ k, z k ≠ 0})
  have hA : v₀ ∈ closure A := by
    rw [closure_subtype]
    have hsub : Subtype.val '' A = O ∩ {z | ∀ k, z k ≠ 0} := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hz
        exact ⟨⟨z, lt_trans hz.1 hηρ⟩, hz, rfl⟩
    rw [hsub]
    exact (dense_torus g).open_subset_closure_inter hO
      (show ‖∏ k, z₀ k‖ < η by rw [hprod, norm_zero]; exact hη0)
  have hmap : Set.MapsTo (F ∘ G) A t := by
    intro v hv
    have hne : ∏ k, v.val k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hv.2 k
    apply hpos
    · change toricHeight P.fan P.heightOne (toricChartMap P.fan j (maximalChartPoint P hj v.val)) ≠ 0
      rw [toricHeight_maximalChartPoint]; exact hne
    · change ‖toricHeight P.fan P.heightOne (toricChartMap P.fan j (maximalChartPoint P hj v.val))‖ ≤ η
      rw [toricHeight_maximalChartPoint]; exact hv.1.le
  have := map_mem_closure (hF.comp hG) hA hmap
  rw [ht.closure_eq, Function.comp_apply, hGv₀] at this
  exact this

private theorem continuous_tubeHeight (P : PeriodicFan g ι) (ρ : ℝ) :
    Continuous (fun x : ToricTube P.fan P.heightOne ρ =>
      (⟨toricHeight P.fan P.heightOne x.val, mem_ball_zero_iff.mpr x.property⟩ :
        Metric.ball (0:ℂ) ρ)) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  exact (tubeHeight_holomorphic P ρ).continuous.subtype_mk _

/-- A compact subset of the open disc of radius `ρ` lies in a smaller closed disc. -/
private theorem compact_in_ball {ρ : ℝ} (hρ : 0 < ρ) {K : Set (Metric.ball (0:ℂ) ρ)}
    (hK : IsCompact K) : ∃ η, 0 < η ∧ η < ρ ∧ ∀ v ∈ K, ‖(v : ℂ)‖ ≤ η := by
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball hK'.isClosed (x := (0:ℂ)) (r := ρ) (by
    rintro _ ⟨v, -, rfl⟩; exact v.property)
  refine ⟨max r (ρ/2), lt_max_of_lt_right (by linarith), max_lt hr (by linarith), fun v hv => ?_⟩
  have := hsub ⟨v, hv, rfl⟩
  rw [mem_ball_zero_iff] at this
  exact this.le.trans (le_max_left _ _)

/-- The height of each filled quotient is proper. -/
private theorem slice_proper [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {J₀ : Finset ι}
    (hJ : ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ x : ToricTube P.fan P.heightOne ρ,
      toricHeight P.fan P.heightOne x.val ≠ 0 →
      ∃ m : Fin g → ℤ, ∃ j ∈ J₀, ∃ hj : IsMaximalCone P j, ∃ w : Fin (g+1) → ℂ, (∀ k, ‖w k‖ ≤ 1) ∧
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x).val =
          toricChartMap P.fan j (maximalChartPoint P hj w))
    {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    IsProperMap (filledHeight P (scaledCorrection C a) ρ hR.le_radius) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hR.le_radius
  obtain ⟨hq, hT2, -⟩ := slice_covering P C hR ha
  have hcont : Continuous (filledHeight P (scaledCorrection C a) ρ hR.le_radius) :=
    (continuous_tubeHeight P ρ).quotient_lift _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨η, hη0, hηρ, hKη⟩ := compact_in_ball hR.pos hK
  have himage : IsCompact (filledMk P (scaledCorrection C a) ρ hR.le_radius ''
      tubeCompact P ρ J₀ η) := (isCompact_tubeCompact P hηρ J₀).image hq.continuous
  refine himage.of_isClosed_subset (hK.isClosed.preimage hcont) ?_
  intro y hy
  have hyη := hKη _ hy
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hpos : ∀ x : ToricTube P.fan P.heightOne ρ, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ‖toricHeight P.fan P.heightOne x.val‖ ≤ η →
      filledMk P (scaledCorrection C a) ρ hR.le_radius x ∈
        filledMk P (scaledCorrection C a) ρ hR.le_radius '' tubeCompact P ρ J₀ η := by
    intro x hx0 hxη
    obtain ⟨m, hm⟩ := positive_translate P C hR hJ ha x hx0 hxη
    exact ⟨_, hm, Quotient.sound ⟨Multiplicative.ofAdd m, rfl⟩⟩
  by_cases hx0 : toricHeight P.fan P.heightOne x.val = 0
  · exact central_limit P hη0 hηρ _ hq.continuous _ himage.isClosed hpos x hx0
  · exact hpos x hx0 hyη

end Properness


section JointTopology
variable {g : ℕ} {ι : Type u}

private theorem joint_continuousConstSMul (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) :
    letI := jointAction P C ρ hρ ε
    ContinuousConstSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)) := by
  let _ := jointAction P C ρ hρ ε
  exact ⟨fun γ => (joint_continuous P C ρ hρ ε (Multiplicative.toAdd γ)).prodMk continuous_snd⟩

private theorem joint_t2_secondCountable [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
    {ρ ε : ℝ} (hR : RadiusBound P C ρ ε) :
    T2Space (JointFilled P C ρ hR.le_radius ε) ∧
    SecondCountableTopology (JointFilled P C ρ hR.le_radius ε) := by
  let _ := jointAction P C ρ hR.le_radius ε
  have := joint_continuousConstSMul P C ρ hR.le_radius ε
  have := joint_properly_discontinuous P C hR
  obtain ⟨h1, h2⟩ := tube_t2_secondCountable P ρ
  have := tube_locallyCompact P ρ
  exact ⟨t2Space_of_properlyDiscontinuousSMul_of_t2Space,
    ContinuousConstSMul.secondCountableTopology⟩

/-- The joint height and parameter are proper. -/
private theorem joint_proper_map [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) {J₀ : Finset ι}
    (hJ : ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ x : ToricTube P.fan P.heightOne ρ,
      toricHeight P.fan P.heightOne x.val ≠ 0 →
      ∃ m : Fin g → ℤ, ∃ j ∈ J₀, ∃ hj : IsMaximalCone P j, ∃ w : Fin (g+1) → ℂ, (∀ k, ‖w k‖ ≤ 1) ∧
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (scaledCorrection C a) ρ hR.le_radius) m x).val =
          toricChartMap P.fan j (maximalChartPoint P hj w)) :
    IsProperMap (jointHeightParameter P C ρ hR.le_radius ε) := by
  let _ := jointAction P C ρ hR.le_radius ε
  obtain ⟨hT2, -⟩ := joint_t2_secondCountable P C hR
  let mk : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) → JointFilled P C ρ hR.le_radius ε :=
    Quotient.mk _
  have hmk : Continuous mk := continuous_quot_mk
  have hcont : Continuous (jointHeightParameter P C ρ hR.le_radius ε) :=
    ((continuous_tubeHeight P ρ).comp continuous_fst).prodMk continuous_snd |>.quotient_lift _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨η, hη0, hηρ, hKη⟩ := compact_in_ball hR.pos (hK.image continuous_fst)
  have himage : IsCompact (mk '' (tubeCompact P ρ J₀ η ×ˢ Set.univ)) :=
    ((isCompact_tubeCompact P hηρ J₀).prod isCompact_univ).image hmk
  refine himage.of_isClosed_subset (hK.isClosed.preimage hcont) ?_
  intro y hy
  obtain ⟨⟨x, a⟩, rfl⟩ := Quotient.mk_surjective y
  have hyη := hKη _ ⟨_, hy, rfl⟩
  have hpos : ∀ x : ToricTube P.fan P.heightOne ρ, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ‖toricHeight P.fan P.heightOne x.val‖ ≤ η →
      mk (x, a) ∈ mk '' (tubeCompact P ρ J₀ η ×ˢ Set.univ) := by
    intro x hx0 hxη
    obtain ⟨m, hm⟩ := positive_translate P C hR hJ a.2 x hx0 hxη
    exact ⟨_, ⟨hm, Set.mem_univ a⟩, Quotient.sound ⟨Multiplicative.ofAdd m, rfl⟩⟩
  by_cases hx0 : toricHeight P.fan P.heightOne x.val = 0
  · exact central_limit P hη0 hηρ (fun x => mk (x, a)) (hmk.comp (continuous_id.prodMk continuous_const))
      _ himage.isClosed hpos x hx0
  · exact hpos x hx0 hyη

end JointTopology


section LocalDiffeoComp
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂} {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₁ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₂ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₃ N] {n : WithTop ℕ∞}

/-- A map into the source of a local diffeomorphism is smooth when its composite is. -/
private theorem contMDiffAt_of_localDiffeo_comp {φ : M → N} {f : X → M} {x : X}
    (hφ : IsLocalDiffeomorphAt I₂ I₃ n φ (f x)) (hf : ContinuousAt f x)
    (h : ContMDiffAt I₁ I₃ n (φ ∘ f) x) : ContMDiffAt I₁ I₂ n f x := by
  have h1 := hφ.localInverse_contMDiffAt.comp x h
  refine h1.congr_of_eventuallyEq ?_
  have := hf.eventually hφ.localInverse_eventuallyEq_left
  filter_upwards [this] with y hy
  exact hy.symm

end LocalDiffeoComp

section ComplexParameter
variable {g : ℕ} {ι : Type u}

/-- The correction `sC` for a complex scalar `s`. -/
private def complexScaled (C : Correction g) (s : ℂ) : Correction g where
  radius := C.radius
  positive := C.positive
  less_one := C.less_one
  value q := s • C.value q
  holomorphic := by
    intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul] using analyticOnNhd_const.mul (C.holomorphic i j)

/-- The units `exp(2πi s C(q) m)`. -/
private def unitsAtC (C : Correction g) (s : ℂ) (m : Fin g → ℤ) (q : ℂ) : Fin g → ℂˣ :=
  fun j => Units.mk0 (Complex.exp (2*Real.pi*Complex.I*((s • C.value q).mulVec
    (fun i => (m i:ℂ))) j)) (Complex.exp_ne_zero _)

/-- The complex-scaled corrected action in a character chart. -/
private theorem action_chartC (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (s : ℂ) (m : Fin g → ℤ) (x : ToricTube P.fan P.heightOne ρ) (i : ι)
    (p : (P.fan.cone i).characterPoint) (hx : x.val = toricChartMap P.fan i p) :
    (correctedToricAction P.fan P.heightOne P.block P.shears ρ
        (correctionUnits (complexScaled C s) ρ hρ) m x).val =
      toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i)
        (unitShearChart P.fan P.block P.shears m i
          (unitsAtC C s m (toricHeight P.fan P.heightOne (toricChartMap P.fan i p))) p) := by
  obtain ⟨x, hxρ⟩ := x
  change x = _ at hx
  subst hx
  change toricUnitShear P.fan P.heightOne P.block P.shears ρ _ m (toricChartMap P.fan i p) = _
  rw [toricUnitShear_chart]
  congr 2
  funext j
  simp only [toricUnitValue, dif_pos hxρ]
  rfl

/-- The unit-scaled shear is holomorphic in the chart point and the complex parameter. -/
private theorem holomorphicAt_unitShearC (P : PeriodicFan g ι) (C : Correction g) (m : Fin g → ℤ)
    (i : ι) (p₀ : (P.fan.cone i).characterPoint) (s₀ : ℂ)
    (h₀ : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i p₀)‖ < C.radius) :
    letI := (P.fan.cone i).atlas.charts
    letI := (P.fan.cone (P.shears.permutation (Multiplicative.ofAdd m) i)).atlas.charts
    ContMDiffAt (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun z : (P.fan.cone i).characterPoint × ℂ => unitShearChart P.fan P.block P.shears m i
        (unitsAtC C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1))) z.1)
      (p₀, s₀) := by
  let σ := P.fan.cone i
  let τ := P.fan.cone (P.shears.permutation (Multiplicative.ofAdd m) i)
  let _ := σ.atlas.charts
  let _ := τ.atlas.charts
  have := σ.atlas.manifold
  let q : σ.characterPoint → ℂ := fun w => toricHeight P.fan P.heightOne (toricChartMap P.fan i w)
  have hq : Hol σ.atlas.charts complexCharts q :=
    σ.characterEvaluation_holomorphic ⟨heightCharacter g, heightCharacter_mem P.fan P.heightOne i⟩
  have hqz : ContMDiffAt (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) 1 (fun z : σ.characterPoint × ℂ => q z.1)
      (p₀, s₀) := ContMDiffAt.comp (x := (p₀, s₀)) (g := q) (f := Prod.fst) (hq p₀) contMDiffAt_fst
  let G : σ.characterPoint × ℂ → τ.characterPoint := fun z => unitShearChart P.fan P.block P.shears m i
    (unitsAtC C z.2 m (q z.1)) z.1
  have hu (j : Fin g) : ContMDiffAt (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) 1
      (fun z : σ.characterPoint × ℂ => ((unitsAtC C z.2 m (q z.1) j : ℂˣ) : ℂ)) (p₀, s₀) := by
    simp only [unitsAtC, Units.val_mk0]
    refine ((Complex.contDiff_exp (n := 1)).contMDiff.contMDiffAt).comp _ ?_
    refine contMDiffAt_const.mul ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine ContMDiffAt.sum fun l _ => ?_
    refine ContMDiffAt.mul ?_ contMDiffAt_const
    refine contMDiffAt_snd.mul ?_
    have hC : AnalyticAt ℂ (fun q => C.value q j l) (q p₀) :=
      C.holomorphic j l (q p₀) (by simpa using h₀)
    exact ContMDiffAt.comp (x := (p₀, s₀)) (f := fun z : σ.characterPoint × ℂ => q z.1)
      (g := fun w => C.value w j l) hC.contDiffAt.contMDiffAt hqz
  have hcoords : ContMDiffAt (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun z => (τ.coordinateHomeomorph (G z)).val) (p₀, s₀) := by
    apply contMDiffAt_pi_space.mpr
    intro k
    let n := τ.characterCoordinate k
    have hv : ContMDiffAt (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) 1
        (fun z : σ.characterPoint × ℂ => ∏ j, ((unitsAtC C z.2 m (q z.1) j : ℂˣ) : ℂ) ^ n.val j.castSucc)
        (p₀, s₀) := by
      apply ContMDiffAt.prod
      intro j _
      exact ContMDiffAt.comp (x := (p₀, s₀))
        (f := fun z : σ.characterPoint × ℂ => ((unitsAtC C z.2 m (q z.1) j : ℂˣ) : ℂ))
        (g := fun w : ℂ => w ^ n.val j.castSucc)
        ((analyticAt_id.zpow (Units.ne_zero (unitsAtC C s₀ m (q p₀) j))).contDiffAt.contMDiffAt) (hu j)
    exact hv.mul (ContMDiffAt.comp (x := (p₀, s₀)) (f := Prod.fst) (σ.characterEvaluation_holomorphic
      ⟨shearCharacter P.block m n.val, shearCharacter_mem P.fan P.block P.shears m i n⟩ p₀)
        contMDiffAt_fst)
  have hgc : ContinuousAt G (p₀, s₀) := τ.coordinateHomeomorph.isEmbedding.continuousAt_iff.mpr
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcoords.continuousAt)
  exact contMDiffAt_of_localDiffeo_comp (τ.coordinate_localDiffeomorph (G (p₀, s₀))) hgc hcoords

/-- The complex-scaled corrected action is jointly holomorphic in the point and the scalar. -/
private theorem holomorphic_actionC (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (m : Fin g → ℤ) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    letI := (toricFanAtlas P.fan).charts
    ContMDiff (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun w : ToricTube P.fan P.heightOne ρ × ℂ =>
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (complexScaled C w.2) ρ hρ) m w.1).val) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ := (toricFanAtlas P.fan).charts
  rintro ⟨x₀, s₀⟩
  obtain ⟨i, p₀, hp₀⟩ := toricChartMap_surjective P.fan x₀.val
  let _ := (P.fan.cone i).atlas.charts
  let _ := (P.fan.cone (P.shears.permutation (Multiplicative.ofAdd m) i)).atlas.charts
  have hl := toricChartMap_localDiffeomorph P.fan i p₀
  set L := hl.localInverse
  have hLp₀ : L (toricChartMap P.fan i p₀) = p₀ := hl.localInverse_left_inv hl.localInverse_mem_target
  have hLs : toricChartMap P.fan i p₀ ∈ L.source := hl.localInverse_mem_source
  have hLc : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 L (toricChartMap P.fan i p₀) :=
    hl.localInverse_contMDiffAt
  have hval : ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun x : ToricTube P.fan P.heightOne ρ => x.val) :=
    (toricTube_inclusion_localBiholomorphic P.fan P.heightOne ρ).contMDiff
  -- the chart representation
  let G : ToricTube P.fan P.heightOne ρ × ℂ → (P.fan.cone i).characterPoint × ℂ :=
    fun w => (L w.1.val, w.2)
  have hG : ContMDiffAt (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin (g+1) → ℂ).prod 𝓘(ℂ)) 1 G
      (x₀, s₀) := by
    refine ContMDiffAt.prodMk ?_ contMDiffAt_snd
    have h1 : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 L x₀.val := by rw [← hp₀]; exact hLc
    exact ContMDiffAt.comp (x := (x₀, s₀)) (g := L) (f := fun w : ToricTube P.fan P.heightOne ρ × ℂ => w.1.val)
      h1 ((hval.comp contMDiff_fst) (x₀, s₀))
  have hGx : G (x₀, s₀) = (p₀, s₀) := by
    simp only [G]; rw [← hp₀, hLp₀]
  have h₀ : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i p₀)‖ < C.radius := by
    have hx : ‖toricHeight P.fan P.heightOne x₀.val‖ < ρ := x₀.property
    rw [hp₀]; exact lt_of_lt_of_le hx hρ
  have hF := holomorphicAt_unitShearC P C m i p₀ s₀ h₀
  rw [← hGx] at hF
  have hmap := (toricChartMap_open P.fan (P.shears.permutation (Multiplicative.ofAdd m) i)).2
  have hcomp := ContMDiffAt.comp (x := (x₀, s₀)) (hmap _) (hF.comp (x₀, s₀) hG)
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ w in 𝓝 (x₀, s₀), (w : ToricTube P.fan P.heightOne ρ × ℂ).1.val ∈ L.source := by
    have : x₀.val ∈ L.source := by rw [← hp₀]; exact hLs
    exact (continuous_subtype_val.comp continuous_fst).continuousAt (L.open_source.mem_nhds this)
  filter_upwards [hev] with w hw
  exact action_chartC P C ρ hρ w.2 m w.1 i (L w.1.val) (hl.localInverse_right_inv hw).symm

end ComplexParameter


section OpenJoint
variable {g : ℕ} {ι : Type u}

/-- The open parameter interval as an open subset of the real line. -/
private def openInterval (ε : ℝ) : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩

/-- The corrected action is real smooth jointly in the point and the real parameter. -/
private theorem open_action_smooth (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) (m : Fin g → ℤ) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    ContMDiff (𝓘(ℝ, Fin (g+1) → ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin (g+1) → ℂ) ∞
      (fun w : ToricTube P.fan P.heightOne ρ × openInterval ε =>
        correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (scaledCorrection C w.2.val) ρ hρ) m w.1) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have hTm := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let _ := (toricFanAtlas P.fan).charts
  have hFm := (toricFanAtlas P.fan).manifold
  have hTr : IsManifold 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (ToricTube P.fan P.heightOne ρ) :=
    ComplexManifold.induced_real_isManifold
  have hFr : IsManifold 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (ToricFanSpace P.fan) :=
    ComplexManifold.induced_real_isManifold
  -- the complex-scaled action is holomorphic, hence real smooth
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℂ) (ToricTube P.fan P.heightOne ρ × ℂ) :=
    prodChartedSpace _ _ _ _
  have hC : ContMDiff 𝓘(ℂ, (Fin (g+1) → ℂ) × ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun w : ToricTube P.fan P.heightOne ρ × ℂ =>
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (complexScaled C w.2) ρ hρ) m w.1).val) := by
    rw [modelWithCornersSelf_prod]; exact holomorphic_actionC P C ρ hρ m
  have hR : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞
      (fun w : ToricTube P.fan P.heightOne ρ × ℂ =>
        (correctedToricAction P.fan P.heightOne P.block P.shears ρ
          (correctionUnits (complexScaled C w.2) ρ hρ) m w.1).val) :=
    fun w => ComplexManifold.contMDiffAt_real_of_holomorphic (hC w)
  rw [modelWithCornersSelf_prod] at hR
  -- the inclusion of the real parameter
  have hι : ContMDiff (𝓘(ℝ, Fin (g+1) → ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, Fin (g+1) → ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun w : ToricTube P.fan P.heightOne ρ × openInterval ε => (w.1, ((w.2.val : ℝ) : ℂ))) := by
    refine contMDiff_fst.prodMk ?_
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun a : ℝ => (a : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff
    exact h1.comp ((contMDiff_subtype_val (U := openInterval ε)).comp contMDiff_snd)
  have hval := hR.comp hι
  intro w
  apply (ContMDiffAt.subtypeVal_comp_iff (toricTubeOpen P.fan P.heightOne ρ) _ w).mp
  exact hval w

/-- The corrected action on the tube times the open parameter interval. -/
@[instance_reducible]
private def openAction (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) : MulAction (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × openInterval ε) where
  smul m x :=
    (correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C x.2.val) ρ hρ) m.toAdd x.1,x.2)
  one_smul := fun x => Prod.ext
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C x.2.val) ρ hρ) 0 0 x.1).1 rfl
  mul_smul := fun m n x => Prod.ext
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C x.2.val) ρ hρ) m.toAdd n.toAdd x.1).2.1 rfl

/-- The inclusion of the open parameter interval into the closed one. -/
private def inclOpen (P : PeriodicFan g ι) (ρ ε : ℝ) :
    ToricTube P.fan P.heightOne ρ × openInterval ε → ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) :=
  fun w => (w.1, ⟨w.2.val, Set.Ioo_subset_Icc_self w.2.property⟩)

private theorem inclOpen_injective (P : PeriodicFan g ι) (ρ ε : ℝ) :
    Function.Injective (inclOpen P ρ ε) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  simp only [inclOpen, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext h.1 (Subtype.ext h.2)

private theorem inclOpen_isOpenEmbedding (P : PeriodicFan g ι) (ρ ε : ℝ) :
    Topology.IsOpenEmbedding (inclOpen P ρ ε) := by
  let ι₂ : openInterval ε → Set.Icc (-ε) (1+ε) :=
    fun a => ⟨a.val, Set.Ioo_subset_Icc_self a.property⟩
  have h₂ : Topology.IsOpenEmbedding ι₂ := by
    refine ⟨(Topology.IsEmbedding.subtypeVal.of_comp_iff (f := ι₂)).mp
      Topology.IsEmbedding.subtypeVal, ?_⟩
    have : Set.range ι₂ = Subtype.val ⁻¹' Set.Ioo (-ε) (1+ε) := by
      ext b; constructor
      · rintro ⟨a, rfl⟩; exact a.property
      · intro hb; exact ⟨⟨b.val, hb⟩, rfl⟩
    rw [this]
    exact isOpen_Ioo.preimage continuous_subtype_val
  exact Topology.IsOpenEmbedding.id.prodMap h₂

/-- The projection from the open joint space onto the open joint quotient. -/
private def openMk (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (w : ToricTube P.fan P.heightOne ρ × openInterval ε) : JointOpen P C ρ hρ ε :=
  letI := jointAction P C ρ hρ ε
  ⟨Quotient.mk _ (inclOpen P ρ ε w), w.2.property⟩

private theorem openMk_covering_of_action [Countable ι] (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (hfree : ∀ a ∈ Set.Icc (-ε) (1+ε),
      letI := correctedAction P (scaledCorrection C a) ρ hρ
      IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ))
    (hproper : letI := jointAction P C ρ hρ ε
      ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
        (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε))) :
    letI := openAction P C ρ hρ ε
    IsQuotientCoveringMap (openMk P C ρ hρ ε) (Multiplicative (Fin g → ℤ)) := by
  let _ := jointAction P C ρ hρ ε
  let _ := openAction P C ρ hρ ε
  have hequi : ∀ (γ : Multiplicative (Fin g → ℤ)) w, inclOpen P ρ ε (γ • w) = γ • inclOpen P ρ ε w :=
    fun _ _ => rfl
  have hcJ := joint_continuousConstSMul P C ρ hρ ε
  have hpJ := hproper
  have hemb := inclOpen_isOpenEmbedding P ρ ε
  obtain ⟨ht2, hsc⟩ := tube_t2_secondCountable P ρ
  have hlc := tube_locallyCompact P ρ
  have hlcI : LocallyCompactSpace (openInterval ε) :=
    isOpen_Ioo.locallyCompactSpace (s := Set.Ioo (-ε) (1+ε))
  have hcont : ContinuousConstSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × openInterval ε) := by
    refine ⟨fun γ => ?_⟩
    refine (hemb.isEmbedding.continuous_iff).mpr ?_
    have : (inclOpen P ρ ε ∘ fun w => γ • w) = (fun z => γ • z) ∘ inclOpen P ρ ε :=
      funext fun w => hequi γ w
    rw [this]
    exact (continuous_const_smul γ).comp hemb.continuous
  have hpd : ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × openInterval ε) := by
    refine ⟨fun {K L} hK hL => ?_⟩
    refine (hpJ.finite_disjoint_inter_image (hK.image hemb.continuous)
      (hL.image hemb.continuous)).subset ?_
    rintro γ ⟨_, ⟨w, hw, rfl⟩, hwL⟩
    exact ⟨inclOpen P ρ ε (γ • w), ⟨inclOpen P ρ ε w, ⟨w, hw, rfl⟩, (hequi γ w).symm⟩,
      ⟨γ • w, hwL, rfl⟩⟩
  have hfree : IsCancelSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × openInterval ε) := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ w hw => ?_
    have ha : w.2.val ∈ Set.Icc (-ε) (1+ε) := Set.Ioo_subset_Icc_self w.2.property
    have hfr := hfree w.2.val ha
    let _ := correctedAction P (scaledCorrection C w.2.val) ρ hρ
    exact IsCancelSMul.eq_one_of_smul (congrArg Prod.fst hw)
  have hmkopen : IsOpenMap (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)))) := isOpenMap_quotient_mk'_mul
  have hq : Topology.IsQuotientMap (openMk P C ρ hρ ε) := by
    refine IsOpenQuotientMap.isQuotientMap ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨⟨x, a⟩, rfl⟩ := Quotient.mk_surjective y
      exact ⟨(x, ⟨a.val, hy⟩), rfl⟩
    · exact (continuous_quot_mk.comp hemb.continuous).subtype_mk _
    · intro U hU
      have : openMk P C ρ hρ ε '' U = Subtype.val ⁻¹'
          (Quotient.mk _ '' (inclOpen P ρ ε '' U)) := by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨w, hw, hwy⟩
          rw [← hwy]
          exact ⟨inclOpen P ρ ε w, ⟨w, hw, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, hwy⟩
          exact ⟨w, hw, Subtype.ext hwy⟩
      rw [this]
      exact (hmkopen _ (hemb.isOpenMap _ hU)).preimage continuous_subtype_val
  refine hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul (fun {w₁ w₂} => ?_)
  constructor
  · intro h
    have h' : Quotient.mk _ (inclOpen P ρ ε w₁) = Quotient.mk _ (inclOpen P ρ ε w₂) :=
      congrArg Subtype.val h
    obtain ⟨γ, hγ⟩ := Quotient.exact h'
    refine ⟨γ, inclOpen_injective P ρ ε ?_⟩
    rw [hequi]; exact hγ
  · rintro ⟨γ, rfl⟩
    apply Subtype.ext
    exact Quotient.sound ⟨γ, (hequi γ w₂).symm⟩

private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) :
    letI := openAction P C ρ hR.le_radius ε
    IsQuotientCoveringMap (openMk P C ρ hR.le_radius ε) (Multiplicative (Fin g → ℤ)) := by
  exact openMk_covering_of_action P C ρ hR.le_radius ε
    (fun _ ha => (slice_properly_discontinuous P C hR ha).2)
    (joint_properly_discontinuous P C hR)

/-- The product charts of the tube and the open parameter interval. -/
@[instance_reducible]
private def openCharts (P : PeriodicFan g ι) (ρ ε : ℝ) :
    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (ToricTube P.fan P.heightOne ρ × openInterval ε) :=
  letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
  prodChartedSpace _ _ _ _

private theorem open_isManifold (P : PeriodicFan g ι) (ρ ε : ℝ) :
    letI := openCharts P ρ ε
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (ToricTube P.fan P.heightOne ρ × openInterval ε) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  have : IsManifold 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (ToricTube P.fan P.heightOne ρ) :=
    ComplexManifold.induced_real_isManifold
  have hI : IsManifold 𝓘(ℝ) ∞ (openInterval ε) := inferInstance
  have h : IsManifold (𝓘(ℝ, Fin (g+1) → ℂ).prod 𝓘(ℝ)) ∞
      (ToricTube P.fan P.heightOne ρ × openInterval ε) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

private theorem open_smul_smooth (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) :
    letI := openCharts P ρ ε
    letI := openAction P C ρ hρ ε
    ∀ γ : Multiplicative (Fin g → ℤ), ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      (fun w : ToricTube P.fan P.heightOne ρ × openInterval ε => γ • w) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ := openAction P C ρ hρ ε
  intro γ
  rw [modelWithCornersSelf_prod]
  exact (open_action_smooth P C ρ hρ ε (Multiplicative.toAdd γ)).prodMk contMDiff_snd

/-- Smooth quotient charts for a covering of the open parameter interval. -/
@[instance_reducible]
private def jointChartsOfCovering (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (hq : letI := openAction P C ρ hρ ε
      IsQuotientCoveringMap (openMk P C ρ hρ ε) (Multiplicative (Fin g → ℤ))) :
    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε) :=
  letI := openCharts P ρ ε
  letI := openAction P C ρ hρ ε
  CoveringQuotient.chartedSpace (E := (Fin (g+1) → ℂ) × ℝ) hq

/-- The smooth charts of the open joint quotient. -/
@[instance_reducible]
private def jointCharts [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) :
    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hR.le_radius ε) :=
  letI := openCharts P ρ ε
  letI := openAction P C ρ hR.le_radius ε
  CoveringQuotient.chartedSpace (E := (Fin (g+1) → ℂ) × ℝ) (openMk_covering P C hR)

private theorem joint_isManifold [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
    (hR : RadiusBound P C ρ ε) :
    letI := jointCharts P C hR
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hR.le_radius ε) := by
  let _ := openCharts P ρ ε
  let _ := openAction P C ρ hR.le_radius ε
  have := open_isManifold P ρ ε
  exact CoveringQuotient.isManifold (openMk_covering P C hR) ∞ (open_smul_smooth P C ρ hR.le_radius ε)

/-- A toric chart restricted to the tube. -/
private def tubeChart (P : PeriodicFan g ι) (ρ : ℝ) (j : ι)
    (hU : Nonempty (toricTubeOpen P.fan P.heightOne ρ)) :
    OpenPartialHomeomorph (ToricTube P.fan P.heightOne ρ) (Fin (g+1) → ℂ) :=
  (toricChartPartialHomeomorph P.fan j).subtypeRestr hU

private theorem tubeChart_source (P : PeriodicFan g ι) (ρ : ℝ) (j : ι)
    (hU : Nonempty (toricTubeOpen P.fan P.heightOne ρ)) :
    (tubeChart P ρ j hU).source = Subtype.val ⁻¹' (toricChartPartialHomeomorph P.fan j).source :=
  (toricChartPartialHomeomorph P.fan j).subtypeRestr_source hU

private theorem tubeChart_apply (P : PeriodicFan g ι) (ρ : ℝ) (j : ι)
    (hU : Nonempty (toricTubeOpen P.fan P.heightOne ρ)) (y : ToricTube P.fan P.heightOne ρ) :
    tubeChart P ρ j hU y = toricChartPartialHomeomorph P.fan j y.val := rfl

/-- A maximal toric chart restricted to the tube is holomorphic with holomorphic inverse. -/
private theorem tubeChart_holomorphic (P : PeriodicFan g ι) (ρ : ℝ) (j : ι)
    (hU : Nonempty (toricTubeOpen P.fan P.heightOne ρ)) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (tubeChart P ρ j hU) (tubeChart P ρ j hU).source ∧
    ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (tubeChart P ρ j hU).symm (tubeChart P ρ j hU).target := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let _ := (toricFanAtlas P.fan).charts
  have := (toricFanAtlas P.fan).manifold
  obtain ⟨-, -, -, hθh, hθh'⟩ := toricChartPartialHomeomorph_spec P.fan j
  set θ := toricChartPartialHomeomorph P.fan j
  set U := toricTubeOpen P.fan P.heightOne ρ
  set θT := tubeChart P ρ j hU
  have hθTs : θT.source = Subtype.val ⁻¹' θ.source := tubeChart_source P ρ j hU
  constructor
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ θ.source := hθh
    refine h1.comp (contMDiff_subtype_val (U := U)).contMDiffOn ?_
    intro y hy; rw [hθTs] at hy; exact hy
  · intro w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hwθ : w ∈ θ.target := θ.subtypeRestr_target_subset hU hw
    have h1 : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ.symm w :=
      (show ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ.symm θ.target from hθh').contMDiffAt
        (θ.open_target.mem_nhds hwθ)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
        (fun v => (θT.symm v).val) w := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [θT.open_target.mem_nhds hw] with w' hw'
      exact θ.subtypeRestr_symm_apply hU hw'
    exact ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
      (ComplexManifold.open_inclusion U (θT.symm w)) (θT.continuousAt_symm hw) h2

/-- Product charts on the open joint quotient: the height is the product of the coordinates and
the parameter is the last coordinate. -/
private theorem joint_product_charts_of_covering [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (hq : letI := openAction P C ρ hρ ε
      IsQuotientCoveringMap (openMk P C ρ hρ ε) (Multiplicative (Fin g → ℤ))) :
    letI := jointChartsOfCovering P C ρ hρ ε hq
    ∀ x : JointOpen P C ρ hρ ε,
      ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hρ ε) ((Fin (g+1) → ℂ) × ℝ),
        x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source,
          (jointHeightParameter P C ρ hρ ε y.val).1.val=∏ i, (e y).1 i ∧
          (jointHeightParameter P C ρ hρ ε y.val).2.val=(e y).2 := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have hTm := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let _ := (toricFanAtlas P.fan).charts
  let _ := openCharts P ρ ε
  let _ := openAction P C ρ hρ ε
  let _ := jointAction P C ρ hρ ε
  have hYm := open_isManifold P ρ ε
  have hG := open_smul_smooth P C ρ hρ ε
  let _ := jointChartsOfCovering P C ρ hρ ε hq
  intro x
  obtain ⟨w, rfl⟩ := hq.surjective x
  obtain ⟨j, hj, z₀, hz₀⟩ := exists_maximalChartPoint P w.1.val
  obtain ⟨hθs, -, hθv, -, -⟩ := toricChartPartialHomeomorph_spec P.fan j
  set θ := toricChartPartialHomeomorph P.fan j
  have hU : Nonempty (toricTubeOpen P.fan P.heightOne ρ) := ⟨w.1⟩
  set θT := tubeChart P ρ j hU
  have hθTs : θT.source = Subtype.val ⁻¹' θ.source := tubeChart_source P ρ j hU
  obtain ⟨hθTh, hθTh'⟩ := tubeChart_holomorphic P ρ j hU
  have hI : Nonempty (openInterval ε) := ⟨w.2⟩
  set τI := (OpenPartialHomeomorph.refl ℝ).subtypeRestr hI
  have hτIs : τI.source = Set.univ := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]; simp
  set e₂ := θT.prod τI
  set σ := CoveringQuotient.localInverse hq w
  have hσs : openMk P C ρ hρ ε w ∈ σ.source :=
    hq.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hσv : σ (openMk P C ρ hρ ε w) = w :=
    hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
  -- smoothness of the pieces
  have hσh : ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ σ σ.source :=
    CoveringQuotient.contMDiffOn_of_comp hq _ ∞ σ.open_source
      (CoveringQuotient.contMDiffOn_lift hq ∞ hG w)
  have hθTr : ∀ y ∈ θT.source, ContMDiffAt 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ θT y :=
    fun y hy => ComplexManifold.contMDiffAt_real_of_holomorphic
      (hθTh.contMDiffAt (θT.open_source.mem_nhds hy))
  have hθTr' : ∀ v ∈ θT.target, ContMDiffAt 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ θT.symm v :=
    fun v hv => ComplexManifold.contMDiffAt_real_of_holomorphic
      (hθTh'.contMDiffAt (θT.open_target.mem_nhds hv))
  have hτr : ∀ a, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ τI a := fun a =>
    (contMDiff_subtype_val (U := openInterval ε)) a
  have hτr' : ∀ b ∈ τI.target, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ τI.symm b := by
    intro b hb
    apply (ContMDiffAt.subtypeVal_comp_iff (openInterval ε) _ b).mp
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [τI.open_target.mem_nhds hb] with b' hb'
    exact (OpenPartialHomeomorph.refl ℝ).subtypeRestr_symm_apply hI hb'
  have hqs : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      (openMk P C ρ hρ ε) := CoveringQuotient.contMDiff_project hq ∞ hG
  refine ⟨σ.trans e₂, ?_, ?_, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨hσs, ?_⟩
    rw [hσv, OpenPartialHomeomorph.prod_source]
    refine ⟨?_, by rw [hτIs]; trivial⟩
    rw [hθTs]; show w.1.val ∈ θ.source; rw [hθs, ← hz₀]; exact Set.mem_range_self _
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage] at hy
    obtain ⟨hyσ, hyθ, -⟩ := hy
    have h1 := hσh.contMDiffAt (σ.open_source.mem_nhds hyσ)
    have hfst : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞
        (Prod.fst : ToricTube P.fan P.heightOne ρ × openInterval ε → ToricTube P.fan P.heightOne ρ) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_fst
    have hsnd : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ) ∞
        (Prod.snd : ToricTube P.fan P.heightOne ρ × openInterval ε → openInterval ε) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_snd
    have hA := (hθTr _ hyθ).comp y ((hfst _).comp y h1)
    have hB := (hτr _).comp y ((hsnd _).comp y h1)
    exact (hA.prodMk_space hB).contMDiffWithinAt
  · intro v hv
    simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] at hv
    obtain ⟨⟨hvθ, hvτ⟩, -⟩ := hv
    have hA := (hθTr' _ hvθ).comp v (contDiff_fst.contMDiff (n := ∞) v)
    have hB := (hτr' _ hvτ).comp v (contDiff_snd.contMDiff (n := ∞) v)
    have hpair : ContMDiffAt 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
        (fun v : (Fin (g+1) → ℂ) × ℝ => ((θT.symm v.1, τI.symm v.2) :
          ToricTube P.fan P.heightOne ρ × openInterval ε)) v := by
      rw [modelWithCornersSelf_prod]; exact hA.prodMk hB
    have hσsymm : (σ.symm : ToricTube P.fan P.heightOne ρ × openInterval ε →
        JointOpen P C ρ hρ ε) = openMk P C ρ hρ ε :=
      CoveringQuotient.localInverse_symm hq w
    have := (hqs _).comp v hpair
    simp only [OpenPartialHomeomorph.coe_trans_symm, hσsymm]
    exact this.contMDiffWithinAt
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage] at hy
    obtain ⟨hyσ, hyθ, -⟩ := hy
    have hqy : openMk P C ρ hρ ε (σ y) = y :=
      hq.isCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hyσ
    have hval : y.val = Quotient.mk _ (inclOpen P ρ ε (σ y)) := by
      conv_lhs => rw [← hqy]
      rfl
    have hmem : (σ y).1.val ∈ θ.source := by rw [hθTs] at hyθ; exact hyθ
    rw [hθs] at hmem
    obtain ⟨p, hp⟩ := hmem
    rw [hval]
    refine ⟨?_, rfl⟩
    change toricHeight P.fan P.heightOne (σ y).1.val = ∏ i, θ (σ y).1.val i
    rw [← hp, hθv, ← maximalChartPoint_coordinates P hj p, toricHeight_maximalChartPoint, coordinates_maximalChartPoint]

private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
    {ρ ε : ℝ} (hR : RadiusBound P C ρ ε) :
    letI := jointCharts P C hR
    ∀ x : JointOpen P C ρ hR.le_radius ε,
      ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hR.le_radius ε) ((Fin (g+1) → ℂ) × ℝ),
        x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source,
          (jointHeightParameter P C ρ hR.le_radius ε y.val).1.val=∏ i, (e y).1 i ∧
          (jointHeightParameter P C ρ hR.le_radius ε y.val).2.val=(e y).2 :=
  joint_product_charts_of_covering P C ρ hR.le_radius ε (openMk_covering P C hR)

/-- The projection from the height tube times the open parameter interval to its quotient. -/
def jointProjection {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (w : ToricTube P.fan P.heightOne ρ ×
      (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    JointOpen P C ρ hρ ε := openMk P C ρ hρ ε w

/-- The smooth quotient structure induced by the product of the tube and the parameter interval,
with local product coordinates for the height and the parameter. -/
theorem FillingData.coherent_joint {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    ∃ J : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε),
      letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
      letI : ChartedSpace ((Fin (g+1) → ℂ) × ℝ)
          (ToricTube P.fan P.heightOne ρ ×
            (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :=
        prodChartedSpace _ _ _ _
      letI := J
      IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hρ ε) ∧
      IsLocalDiffeomorph 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
        (jointProjection P C ρ hρ ε) ∧
      ∀ x : JointOpen P C ρ hρ ε,
        ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hρ ε) ((Fin (g+1) → ℂ) × ℝ),
          x ∈ e.source ∧
          ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
          ∀ y ∈ e.source,
            (jointHeightParameter P C ρ hρ ε y.val).1.val=∏ i, (e y).1 i ∧
            (jointHeightParameter P C ρ hρ ε y.val).2.val=(e y).2 := by
  let _ := openCharts P ρ ε
  let _ := openAction P C ρ hρ ε
  have hq := openMk_covering_of_action P C ρ hρ ε A.free A.proper_action
  let J := jointChartsOfCovering P C ρ hρ ε hq
  let _ := J
  have := open_isManifold P ρ ε
  have hG := open_smul_smooth P C ρ hρ ε
  have hsm := CoveringQuotient.isManifold hq ∞ hG
  refine ⟨J, hsm, ?_, joint_product_charts_of_covering P C ρ hρ ε hq⟩
  intro w
  let σ := CoveringQuotient.localInverse hq w
  have hσ : ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      σ σ.source :=
    CoveringQuotient.contMDiffOn_of_comp hq _ ∞ σ.open_source
      (CoveringQuotient.contMDiffOn_lift hq ∞ hG w)
  let e : PartialDiffeomorph 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)
      (ToricTube P.fan P.heightOne ρ × openInterval ε) (JointOpen P C ρ hρ ε) ∞ :=
    { toPartialEquiv := σ.symm.toPartialEquiv
      open_source := σ.open_target
      open_target := σ.open_source
      contMDiffOn_toFun := by
        change ContMDiffOn _ _ ∞ σ.symm σ.target
        have heq : (σ.symm : ToricTube P.fan P.heightOne ρ × openInterval ε →
            JointOpen P C ρ hρ ε) = openMk P C ρ hρ ε :=
          CoveringQuotient.localInverse_symm hq w
        rw [heq]
        exact (CoveringQuotient.contMDiff_project hq ∞ hG).contMDiffOn
      contMDiffOn_invFun := hσ }
  refine ⟨e, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, ?_⟩
  intro y _
  exact (congrFun (CoveringQuotient.localInverse_symm hq w) y).symm

end OpenJoint

/-- For every margin `ε > 0` there is a radius below which all the filled quotients with
corrections `aC`, `a ∈ [-ε, 1 + ε]`, exist with the stated properties. -/
theorem filling_exists {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∃ hρ : ρ ≤ C.radius,
      0 < ρ ∧ ρ < C.radius ∧ Nonempty (FillingData P C ρ hρ ε) := by
  obtain ⟨hmarg, ρ, hρ0, hρlt, -, hunif⟩ := uniform_radius P.positive_rank P.block P.unimodular C ε hε
  have hR : RadiusBound P C ρ ε :=
    { pos := hρ0
      lt_one := lt_trans hρlt C.less_one
      le_radius := hρlt.le
      margin_pos := hmarg
      lower := fun a ha q h0 h1 => (hunif a ha q h0 h1).1
      upper := fun a ha q h0 h1 => (hunif a ha q h0 h1).2.1 }
  obtain ⟨J₀, hJ⟩ := translate_into_charts P C hR
  refine ⟨ρ, hρlt.le, hρ0, hρlt, ⟨?_⟩⟩
  exact
    { positive := hρ0
      nondegenerate := by
        intro a ha ζ hζ
        set q := Complex.exp (2*Real.pi*Complex.I*ζ)
        have hnorm : ‖q‖ = Real.exp (-2*Real.pi*ζ.im) := by
          rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        have hq0 : 0 < ‖q‖ := by rw [hnorm]; exact Real.exp_pos _
        have hqρ : ‖q‖ < ρ := by
          rw [hnorm, ← Real.exp_log hρ0]
          apply Real.exp_lt_exp.mpr
          have := Real.pi_pos
          rw [div_lt_iff₀ (by positivity)] at hζ
          linarith
        obtain ⟨hlow, -, him⟩ := hunif a ha q hq0 hqρ
        rw [him ζ rfl, Matrix.det_smul]
        have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq0 (lt_trans hqρ hR.lt_one)
        have hs : -Real.log ‖q‖ / (2*Real.pi) ≠ 0 := by
          have := Real.pi_pos
          exact div_ne_zero (by linarith) (by positivity)
        refine (IsUnit.mk0 _ (pow_ne_zero _ hs)).mul ?_
        have hinj : Function.Injective
            (P.block.map (Int.cast : ℤ → ℝ) + a • perturbation C q).mulVec := by
          intro v w hvw
          have h := hlow (v - w)
          rw [Matrix.mulVec_sub, hvw, sub_self, norm_zero] at h
          have : ‖v - w‖ = 0 := le_antisymm
            (by nlinarith [hmarg, norm_nonneg (v - w)]) (norm_nonneg _)
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      free := fun a ha => (slice_properly_discontinuous P C hR ha).2
      proper_action := joint_properly_discontinuous P C hR
      atlas := fun a ha => sliceAtlas P C hR ha
      hausdorff := fun a ha => (slice_covering P C hR ha).2.1
      countable := fun a ha => (slice_covering P C hR ha).2.2
      quotient_holomorphic := fun a ha => by
        let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
        let _ := (sliceAtlas P C hR ha).charts
        exact (slice_local P C hR ha).contMDiff
      quotient_local := fun a ha => slice_local P C hR ha
      height_holomorphic := fun a ha => slice_height_holomorphic P C hR ha
      normal_crossings := fun a ha => slice_normal_crossings P C hR ha
      proper_height := fun a ha => slice_proper P C hR hJ ha
      joint_proper := joint_proper_map P C hR hJ
      joint_hausdorff := by
        have := (joint_t2_secondCountable P C hR).1
        exact inferInstanceAs (T2Space {x : JointFilled P C ρ hR.le_radius ε // _})
      joint_countable := by
        have := (joint_t2_secondCountable P C hR).2
        exact Topology.IsInducing.subtypeVal.secondCountableTopology
      joint_charts := jointCharts P C hR
      joint_smooth := joint_isManifold P C hR
      joint_product := joint_product_charts P C hR }

end ComplexGeometry.CuspFilling
end
