/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.HurewiczMap
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.ChartTransition
import Lib.Geometry.Toric.A2.LocalTopology
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The marked divisor and its fan

The divisor `S` of the ray `(0,0,1)` in the toric model `Y` is the toric surface of the six-ray
fan `w, d, d−w, −w, −d, w−d`, and it is the blowup of `ℙ²` at its three coordinate points.

The projective spaces carry the quotient topology of the nonzero vectors; the blowup is the
subset of `ℙ² × (ℙ¹)³` cut out by the equations `p_{i+1} ℓᵢ₁ = p_{i+2} ℓᵢ₀`.  The divisor is
covered by the six face charts `y ↦ chart σ (y with 0 inserted at the ray (0,0,1))` of the cones
containing `(0,0,1)`; their transitions are monomial, which gives `S` its complex structure, and
the cap `{|t| < 1}/L` gets its complex structure from the local inverses of the monomial chart maps.
The map `S → Bl₃ℙ²` is the projective character map `[χ^{(1,1,0)} : χ^{(1,0,0)} : 1]` with the three
exceptional coordinates `ℓᵢ = [χ^{a_{i+1}} : χ^{a_{i+2}}]`; it is a homeomorphism, its inverse
being given on the six affine regions of the blowup by the face charts.  The six boundary curves
are parametrized by `ℙ¹` through the two face charts containing their rays; these
parametrizations and the generic line `x + y + z = 0` are holomorphic embeddings, each with a
holomorphic left inverse given by an exceptional coordinate.

## Main definitions

* `Geometry.Toric.A2.surfaceBlowupHomeo`: the homeomorphism `S ≃ₜ Bl₃ℙ²`.
* `Geometry.Toric.A2.boundaryParam`: the parametrizations of the boundary curves.
* `Geometry.Toric.A2.surfaceComplexCharts`, `projectiveLineComplexCharts`, `capComplexCharts`:
  the complex charts of `S`, `ℙ¹` and the cap.
* `Geometry.Toric.A2.projectiveLineClass`, `lineClass`, `boundaryFundamentalClass`,
  `surfaceGenerator`: the fundamental classes of the projective line and of the curves in `S`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)
instance topologyCP (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
abbrev BlowupThree := {p : CP 2 × (Fin 3 → CP 1) // ∀ i : Fin 3,
  p.1.rep (i+1) * (p.2 i).rep 1 = p.1.rep (i+2) * (p.2 i).rep 0}
def blowupTransition (p : ℂ × ℂ) : ℂ × ℂ := (p.2⁻¹,p.1*p.2)
def blowupTransitionInv (p : ℂ × ℂ) : ℂ × ℂ := (p.1*p.2,p.1⁻¹)

theorem blowupTransition_inverse (a b : ℂ) (hb : b ≠ 0) :
    blowupTransitionInv (blowupTransition (a,b)) = (a,b) := by
  simp only [blowupTransition, blowupTransitionInv, inv_inv]
  refine Prod.ext ?_ rfl
  show b⁻¹ * (a * b) = a
  field_simp

def boundaryRay : Fin 6 → L := ![![1,0],![1,-1],![0,-1],![-1,0],![-1,1],![0,1]]
def boundaryCurve (k : Fin 6) : Set S := {s | ![boundaryRay k 0,boundaryRay k 1,1] ∈ zeroRaySet s.1}
def surfaceCharacter (m : N) : Y → ℂ :=
  Quotient.lift (fun p : Tri × C3 => charValue p m)
    (by intro a b h; exact congrFun (congrArg Prod.snd h) m)

def boundaryCharacter : Fin 6 → N := ![![0,1,0],![-1,-1,0],![1,0,0],![0,1,0],![-1,-1,0],![1,0,0]]

/-! ### Projective spaces -/

section Projective

variable {n : ℕ}

/-- The quotient map onto projective space is continuous. -/
theorem continuous_projMk' : Continuous (Projectivization.mk' ℂ : {v : Fin (n+1) → ℂ // v ≠ 0} → CP n) :=
  continuous_coinduced_rng

/-- Open sets of projective space are those with open preimage in the nonzero vectors. -/
theorem isOpen_CP_iff (U : Set (CP n)) :
    IsOpen U ↔ IsOpen (Projectivization.mk' ℂ ⁻¹' U : Set {v : Fin (n+1) → ℂ // v ≠ 0}) :=
  isOpen_coinduced

/-- A map out of projective space is continuous when its composite with the quotient map is. -/
theorem continuous_CP_iff {X : Type} [TopologicalSpace X] {f : CP n → X} :
    Continuous f ↔ Continuous (f ∘ Projectivization.mk' ℂ) :=
  continuous_coinduced_dom

/-- The class of a continuous nonvanishing vector-valued map is continuous. -/
theorem continuous_projMk {X : Type} [TopologicalSpace X] {v : X → Fin (n+1) → ℂ}
    (hv : Continuous v) (h : ∀ x, v x ≠ 0) :
    Continuous (fun x => Projectivization.mk ℂ (v x) (h x) : X → CP n) :=
  continuous_projMk'.comp (hv.subtype_mk h)

/-- Two nonzero vectors span the same line exactly when all their `2 × 2` minors vanish. -/
theorem projMk_eq_projMk_iff {v w : Fin (n+1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw ↔ ∀ i j, v i * w j = v j * w i := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext hc)
    refine ⟨v i / w i, ?_⟩
    have hwi : w i ≠ 0 := by
      intro hwi
      apply hw
      funext j
      have := h i j
      rw [hwi, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hi
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (h i j)

/-- The representative of the class of a vector is a nonzero multiple of it. -/
theorem rep_projMk {v : Fin (n+1) → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (Projectivization.mk ℂ v hv).rep = c • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

/-- The class of the representative is the point. -/
theorem projMk_rep (p : CP n) : Projectivization.mk ℂ p.rep p.rep_nonzero = p :=
  Projectivization.mk_rep p

/-- The vanishing of a coordinate of the representative does not depend on the representative. -/
theorem rep_projMk_eq_zero_iff {v : Fin (n+1) → ℂ} (hv : v ≠ 0) (i : Fin (n+1)) :
    (Projectivization.mk ℂ v hv).rep i = 0 ↔ v i = 0 := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  rw [h, Pi.smul_apply, smul_eq_mul, mul_eq_zero]
  simp [hc]

/-- A homogeneous linear relation between the representatives of two points. -/
theorem rep_mul_rep_eq_iff {m : ℕ} {v : Fin (n+1) → ℂ} {w : Fin (m+1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (i j : Fin (n+1)) (k l : Fin (m+1)) :
    (Projectivization.mk ℂ v hv).rep i * (Projectivization.mk ℂ w hw).rep k =
      (Projectivization.mk ℂ v hv).rep j * (Projectivization.mk ℂ w hw).rep l ↔
    v i * w k = v j * w l := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  obtain ⟨d, hd, h'⟩ := rep_projMk hw
  rw [h, h']
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor
  · intro e
    have : (c * d) * (v i * w k) = (c * d) * (v j * w l) := by linear_combination e
    exact mul_left_cancel₀ (mul_ne_zero hc hd) this
  · intro e
    linear_combination (c * d) * e

/-- The quotient map onto projective space is open. -/
theorem isOpenMap_projMk' : IsOpenMap (Projectivization.mk' ℂ : {v : Fin (n+1) → ℂ // v ≠ 0} → CP n) := by
  intro U hU
  rw [isOpen_CP_iff]
  have hsm : ∀ (c : ℂˣ) (v : {v : Fin (n+1) → ℂ // v ≠ 0}), c • v.1 ≠ 0 := by
    intro c v h
    apply v.2
    have := congrArg (fun w => c⁻¹ • w) h
    simpa [smul_smul] using this
  have : (Projectivization.mk' ℂ ⁻¹' (Projectivization.mk' ℂ '' U) : Set {v : Fin (n+1) → ℂ // v ≠ 0}) =
      ⋃ c : ℂˣ, (fun v : {v : Fin (n+1) → ℂ // v ≠ 0} =>
        (⟨c • v.1, hsm c v⟩ : {v : Fin (n+1) → ℂ // v ≠ 0})) ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, e⟩
      rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff] at e
      obtain ⟨c, hc⟩ := e
      refine ⟨c, ?_⟩
      convert hu using 1
      exact Subtype.ext hc
    · rintro ⟨c, hc⟩
      refine ⟨_, hc, ?_⟩
      rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨c, rfl⟩
  rw [this]
  refine isOpen_iUnion fun c => hU.preimage ?_
  exact ((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _

theorem isOpenQuotientMap_projMk' :
    IsOpenQuotientMap (Projectivization.mk' ℂ : {v : Fin (n+1) → ℂ // v ≠ 0} → CP n) :=
  ⟨fun p => ⟨⟨p.rep, p.rep_nonzero⟩, projMk_rep p⟩, continuous_projMk', isOpenMap_projMk'⟩

/-- Projective space is compact: it is the image of the unit sphere. -/
instance compactSpace_CP : CompactSpace (CP n) := by
  refine ⟨?_⟩
  have hS : IsCompact (Metric.sphere (0 : Fin (n+1) → ℂ) 1) := isCompact_sphere 0 1
  have hne : ∀ v ∈ Metric.sphere (0 : Fin (n+1) → ℂ) 1, v ≠ 0 := by
    intro v hv h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv; exact zero_ne_one hv
  have : (univ : Set (CP n)) = (fun v : Metric.sphere (0 : Fin (n+1) → ℂ) 1 =>
      Projectivization.mk ℂ v.1 (hne v.1 v.2)) '' univ := by
    refine (eq_univ_of_forall fun p => ?_).symm
    refine ⟨⟨(‖p.rep‖⁻¹ : ℂ) • p.rep, ?_⟩, mem_univ _, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.rep_nonzero)]
    · conv_rhs => rw [← projMk_rep p]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(‖p.rep‖⁻¹ : ℂ), rfl⟩
  rw [this]
  exact (isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hS)).image
    (continuous_projMk continuous_subtype_val _)

end Projective

/-! ### The fundamental class of the projective line -/

/-- The coordinate `2t - 1 ∈ [-1, 1]` of `t ∈ [0, 1]` has modulus at most one. -/
theorem abs_two_mul_sub_one_le (t : unitInterval) : |2*(t:ℝ)-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

/-- The vector of the square map is nonzero. -/
theorem squareVector_ne_zero (x : Fin 2 → unitInterval) :
    (![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
      ((1-max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| : ℝ):ℂ)] : Fin 2 → ℂ) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp at hre him
  have h1' : (1 - max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| : ℝ) = 0 := by exact_mod_cast h1
  rw [hre, him] at h1'
  norm_num at h1'

def squareProjectiveLine : C((Fin 2 → unitInterval),CP 1) :=
  ⟨fun x => Projectivization.mk ℂ
    ![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
      ((1-max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| : ℝ):ℂ)] (squareVector_ne_zero x), by
    refine continuous_projMk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop⟩

/-- The square map sends the boundary of the square to `[1 : 0]`. -/
theorem squareProjectiveLine_boundary (x : Fin 2 → unitInterval) (hx : x ∈ Cube.boundary (Fin 2)) :
    squareProjectiveLine x = Projectivization.mk ℂ ![1,0] (by simp) := by
  obtain ⟨i, hi⟩ := hx
  have hmax : max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| = 1 := by
    have h0 := abs_two_mul_sub_one_le (x 0)
    have h1 := abs_two_mul_sub_one_le (x 1)
    have hi' : |2*(x i:ℝ)-1| = 1 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    refine le_antisymm (max_le h0 h1) ?_
    fin_cases i
    · calc (1:ℝ) = |2*(x 0:ℝ)-1| := hi'.symm
        _ ≤ _ := le_max_left _ _
    · calc (1:ℝ) = |2*(x 1:ℝ)-1| := hi'.symm
        _ ≤ _ := le_max_right _ _
  show Projectivization.mk ℂ _ (squareVector_ne_zero x) = _
  rw [projMk_eq_projMk_iff]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hmax]

/-- The square map as a based square at `[1 : 0]`. -/
def squareProjectiveLoop : GenLoop (Fin 2) (CP 1) (Projectivization.mk ℂ ![1,0] (by simp)) :=
  ⟨squareProjectiveLine, squareProjectiveLine_boundary⟩

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
/-- The pushed fundamental square chain of the projective line is a cycle. -/
theorem squareProjectiveLine_cycle :
    ((SingularChains.singularComplex (CP 1)).d 2 (2-1)).hom
      (SingularChains.inducedChain squareProjectiveLine 2 Hurewicz.DegreeTwo.fundamentalSquareChain) = 0 := by
  have h : SingularChains.inducedChain squareProjectiveLine 2 Hurewicz.DegreeTwo.fundamentalSquareChain =
      Hurewicz.DegreeTwo.squareChain squareProjectiveLoop := by
    rw [Hurewicz.DegreeTwo.squareChain, Hurewicz.DegreeTwo.suspensionOne_toLoop,
      Hurewicz.DegreeTwo.fundamentalSquareChain, ← LinearMap.comp_apply,
      ← SingularChains.inducedChain_comp]
    rfl
  rw [h]
  exact Hurewicz.DegreeTwo.squareChain_boundary squareProjectiveLoop

def projectiveLineClass : H (CP 1) 2 :=
  SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex (CP 1)) 2
    (SingularMayerVietoris.ModuleHomology.mkCycle _ _
      (SingularChains.inducedChain squareProjectiveLine 2 Hurewicz.DegreeTwo.fundamentalSquareChain)
      squareProjectiveLine_cycle)

/-! ### The generic line -/

/-- The point `(v₀, v₁, -v₀-v₁)` of the line `x + y + z = 0`. -/
abbrev lineVector (v : Fin 2 → ℂ) : Fin 3 → ℂ := ![v 0,v 1,-v 0-v 1]

/-- The vector of the line `x + y + z = 0` depends continuously on its first two coordinates. -/
theorem continuous_lineVector : Continuous lineVector := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [lineVector] <;> fun_prop

/-- A pair of coordinates of the line vector depends continuously on the vector. -/
theorem continuous_linePair (i : Fin 3) :
    Continuous fun v : Fin 2 → ℂ => (![lineVector v (i+1),lineVector v (i+2)] : Fin 2 → ℂ) := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact (continuous_apply (i+1)).comp continuous_lineVector
  · exact (continuous_apply (i+2)).comp continuous_lineVector

/-- The vector of the generic line is nonzero. -/
theorem lineVector_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : lineVector v ≠ 0 := by
  intro h
  apply hv
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

/-- No coordinate pair `(p_{i+1}, p_{i+2})` of a point of the line `x + y + z = 0` vanishes: the
line avoids the three coordinate points. -/
theorem linePair_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) (i : Fin 3) :
    (![lineVector v (i+1),lineVector v (i+2)] : Fin 2 → ℂ) ≠ 0 := by
  intro h
  have h0 : lineVector v (i+1) = 0 := congrFun h 0
  have h1 : lineVector v (i+2) = 0 := congrFun h 1
  apply hv
  funext j
  fin_cases i <;> fin_cases j <;> simp [lineVector] at h0 h1 ⊢ <;>
    first | assumption | linear_combination -h1 - h0

def genericLinePoint (p : CP 1) : CP 2 := Projectivization.mk ℂ ![p.rep 0,p.rep 1,-p.rep 0-p.rep 1] (lineVector_ne_zero p.rep_nonzero)

/-- The generic line point of a class is computed from any representative. -/
theorem genericLinePoint_mk {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    genericLinePoint (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (lineVector v) (lineVector_ne_zero hv) := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  unfold genericLinePoint
  apply (projMk_eq_projMk_iff _ _).mpr
  intro i j
  simp only [h, Pi.smul_apply, smul_eq_mul, lineVector]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The pair of coordinates of a class, computed from any representative. -/
theorem projMk_pair_rep {w : Fin 3 → ℂ} (hw : w ≠ 0) (a b : Fin 3)
    (h : (![(Projectivization.mk ℂ w hw).rep a,(Projectivization.mk ℂ w hw).rep b] : Fin 2 → ℂ) ≠ 0)
    (h' : (![w a,w b] : Fin 2 → ℂ) ≠ 0) :
    Projectivization.mk ℂ ![(Projectivization.mk ℂ w hw).rep a,(Projectivization.mk ℂ w hw).rep b] h =
      Projectivization.mk ℂ ![w a,w b] h' := by
  obtain ⟨c, hc, hr⟩ := rep_projMk hw
  rw [projMk_eq_projMk_iff]
  intro i j
  simp only [hr, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The pair of coordinates of a point, computed from any representative. -/
theorem projMk_pair_rep' (P : CP 2) {w : Fin 3 → ℂ} (hw : w ≠ 0) (hP : P = Projectivization.mk ℂ w hw)
    (a b : Fin 3) (h : (![P.rep a,P.rep b] : Fin 2 → ℂ) ≠ 0) (h' : (![w a,w b] : Fin 2 → ℂ) ≠ 0) :
    Projectivization.mk ℂ ![P.rep a,P.rep b] h = Projectivization.mk ℂ ![w a,w b] h' := by
  subst hP
  exact projMk_pair_rep hw a b h h'

/-- No coordinate pair of a point of the generic line vanishes. -/
theorem genericLinePair_ne_zero (p : CP 1) (i : Fin 3) :
    (![(genericLinePoint p).rep (i+1),(genericLinePoint p).rep (i+2)] : Fin 2 → ℂ) ≠ 0 := by
  intro h
  apply linePair_ne_zero p.rep_nonzero i
  have h0 : (genericLinePoint p).rep (i+1) = 0 := congrFun h 0
  have h1 : (genericLinePoint p).rep (i+2) = 0 := congrFun h 1
  unfold genericLinePoint at h0 h1
  rw [rep_projMk_eq_zero_iff] at h0 h1
  funext j
  fin_cases j
  · exact h0
  · exact h1

/-- The generic line point is continuous. -/
theorem continuous_genericLinePoint : Continuous genericLinePoint := by
  rw [continuous_CP_iff]
  have : genericLinePoint ∘ Projectivization.mk' ℂ = fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
      Projectivization.mk ℂ (lineVector v.1) (lineVector_ne_zero v.2) := by
    funext v
    exact genericLinePoint_mk v.2
  rw [this]
  exact continuous_projMk (continuous_lineVector.comp continuous_subtype_val) _

/-- The `i`-th blowup coordinate of the generic line is continuous. -/
theorem continuous_genericLinePair (i : Fin 3) :
    Continuous fun p : CP 1 => Projectivization.mk ℂ
      ![(genericLinePoint p).rep (i+1),(genericLinePoint p).rep (i+2)] (genericLinePair_ne_zero p i) := by
  rw [continuous_CP_iff]
  have : (fun p : CP 1 => Projectivization.mk ℂ
      ![(genericLinePoint p).rep (i+1),(genericLinePoint p).rep (i+2)] (genericLinePair_ne_zero p i)) ∘
      Projectivization.mk' ℂ = fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
      Projectivization.mk ℂ ![lineVector v.1 (i+1),lineVector v.1 (i+2)] (linePair_ne_zero v.2 i) := by
    funext v
    exact projMk_pair_rep' _ _ (genericLinePoint_mk v.2) _ _ _ _
  rw [this]
  exact continuous_projMk ((continuous_linePair i).comp continuous_subtype_val) _

def genericLineBlowup : C(CP 1,BlowupThree) :=
  ⟨fun p => ⟨(genericLinePoint p, fun i : Fin 3 => Projectivization.mk ℂ
    ![(genericLinePoint p).rep (i+1),(genericLinePoint p).rep (i+2)] (genericLinePair_ne_zero p i)),by
      intro i
      show (genericLinePoint p).rep (i+1) * (Projectivization.mk ℂ _ (genericLinePair_ne_zero p i)).rep 1 =
        (genericLinePoint p).rep (i+2) * (Projectivization.mk ℂ _ (genericLinePair_ne_zero p i)).rep 0
      obtain ⟨c, hc, h⟩ := rep_projMk (genericLinePair_ne_zero p i)
      rw [h]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring⟩,by
    refine Continuous.subtype_mk ?_ _
    exact continuous_genericLinePoint.prodMk (continuous_pi fun i => continuous_genericLinePair i)⟩

open scoped Manifold ContDiff
abbrev C2 := Fin 2 → ℂ
/-- The affine chart `z ↦ [z : 1]` of `ℙ¹`. -/
def projectiveNorth (z : ℂ) : CP 1 := Projectivization.mk ℂ ![z,1] (by
  intro h
  have := congrFun h 1
  simp at this)

/-- The affine chart `z ↦ [1 : z]` of `ℙ¹`. -/
def projectiveSouth (z : ℂ) : CP 1 := Projectivization.mk ℂ ![1,z] (by
  intro h
  have := congrFun h 0
  simp at this)

theorem projectiveNorthSouth (z : ℂ) (hz : z≠0) : projectiveNorth z=projectiveSouth z⁻¹ := by
  unfold projectiveNorth projectiveSouth
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 z hz, ?_⟩
  funext i
  fin_cases i
  · show z * 1 = z
    ring
  · show z * z⁻¹ = 1
    exact mul_inv_cancel₀ hz

/-! ### The complex structure of the projective line -/

/-- `[v₀ : v₁] = [z : 1]` exactly when `v₁ ≠ 0` and `z = v₀/v₁`. -/
theorem projMk_eq_projectiveNorth_iff {v : Fin 2 → ℂ} (hv : v ≠ 0) (z : ℂ) :
    Projectivization.mk ℂ v hv = projectiveNorth z ↔ v 1 ≠ 0 ∧ z = v 0 / v 1 := by
  unfold projectiveNorth
  rw [projMk_eq_projMk_iff]
  constructor
  · intro h
    have h01 := h 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
    have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      funext i
      fin_cases i
      · simpa [h1] using h01
      · simpa using h1
    refine ⟨hv1, ?_⟩
    field_simp
    linear_combination -h01
  · rintro ⟨hv1, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- `[v₀ : v₁] = [1 : z]` exactly when `v₀ ≠ 0` and `z = v₁/v₀`. -/
theorem projMk_eq_projectiveSouth_iff {v : Fin 2 → ℂ} (hv : v ≠ 0) (z : ℂ) :
    Projectivization.mk ℂ v hv = projectiveSouth z ↔ v 0 ≠ 0 ∧ z = v 1 / v 0 := by
  unfold projectiveSouth
  rw [projMk_eq_projMk_iff]
  constructor
  · intro h
    have h01 := h 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i
      fin_cases i
      · simpa using h0
      · simpa [h0] using h01.symm
    refine ⟨hv0, ?_⟩
    field_simp
    linear_combination h01
  · rintro ⟨hv0, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- A point of the projective line is in the range of the north chart iff the second coordinate of
its representative is nonzero. -/
theorem mem_range_projectiveNorth (p : CP 1) : p ∈ range projectiveNorth ↔ p.rep 1 ≠ 0 := by
  conv_lhs => rw [← projMk_rep p]
  constructor
  · rintro ⟨z, hz⟩
    exact ((projMk_eq_projectiveNorth_iff _ z).mp hz.symm).1
  · intro h
    exact ⟨_, ((projMk_eq_projectiveNorth_iff p.rep_nonzero _).mpr ⟨h, rfl⟩).symm⟩

/-- A point of the projective line is in the range of the south chart iff the first coordinate of
its representative is nonzero. -/
theorem mem_range_projectiveSouth (p : CP 1) : p ∈ range projectiveSouth ↔ p.rep 0 ≠ 0 := by
  conv_lhs => rw [← projMk_rep p]
  constructor
  · rintro ⟨z, hz⟩
    exact ((projMk_eq_projectiveSouth_iff _ z).mp hz.symm).1
  · intro h
    exact ⟨_, ((projMk_eq_projectiveSouth_iff p.rep_nonzero _).mpr ⟨h, rfl⟩).symm⟩

/-- Every point of the projective line lies in one of the two affine charts. -/
theorem mem_range_projectiveNorth_or_south (p : CP 1) :
    p ∈ range projectiveNorth ∨ p ∈ range projectiveSouth := by
  rw [mem_range_projectiveNorth, mem_range_projectiveSouth]
  by_contra h
  push Not at h
  apply p.rep_nonzero
  funext i
  fin_cases i
  · exact h.2
  · exact h.1

theorem continuous_projectiveNorth : Continuous projectiveNorth :=
  continuous_projMk (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) _

theorem continuous_projectiveSouth : Continuous projectiveSouth :=
  continuous_projMk (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) _

theorem projectiveNorth_injective : Function.Injective projectiveNorth := by
  intro z w h
  have := ((projMk_eq_projectiveNorth_iff _ w).mp h).2
  simpa using this.symm

theorem projectiveSouth_injective : Function.Injective projectiveSouth := by
  intro z w h
  have := ((projMk_eq_projectiveSouth_iff _ w).mp h).2
  simpa using this.symm

theorem isOpenMap_projectiveNorth : IsOpenMap projectiveNorth := by
  intro U hU
  rw [isOpen_CP_iff]
  have : (Projectivization.mk' ℂ ⁻¹' (projectiveNorth '' U) : Set {v : Fin 2 → ℂ // v ≠ 0}) =
      {v | v.1 1 ≠ 0} ∩ (fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 0 / v.1 1) ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, Projectivization.mk'_eq_mk, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨h1, h2⟩ := (projMk_eq_projectiveNorth_iff v.2 z).mp e.symm
      exact ⟨h1, h2 ▸ hz⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, ((projMk_eq_projectiveNorth_iff v.2 _).mpr ⟨h1, rfl⟩).symm⟩
  rw [this]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const) hU
  intro v hv
  refine ContinuousAt.continuousWithinAt ?_
  exact ((continuous_apply 0).comp continuous_subtype_val).continuousAt.div
    ((continuous_apply 1).comp continuous_subtype_val).continuousAt hv

theorem isOpenMap_projectiveSouth : IsOpenMap projectiveSouth := by
  intro U hU
  rw [isOpen_CP_iff]
  have : (Projectivization.mk' ℂ ⁻¹' (projectiveSouth '' U) : Set {v : Fin 2 → ℂ // v ≠ 0}) =
      {v | v.1 0 ≠ 0} ∩ (fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 1 / v.1 0) ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, Projectivization.mk'_eq_mk, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨h1, h2⟩ := (projMk_eq_projectiveSouth_iff v.2 z).mp e.symm
      exact ⟨h1, h2 ▸ hz⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, ((projMk_eq_projectiveSouth_iff v.2 _).mpr ⟨h1, rfl⟩).symm⟩
  rw [this]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const) hU
  intro v hv
  refine ContinuousAt.continuousWithinAt ?_
  exact ((continuous_apply 1).comp continuous_subtype_val).continuousAt.div
    ((continuous_apply 0).comp continuous_subtype_val).continuousAt hv

theorem isOpenEmbedding_projectiveNorth : IsOpenEmbedding projectiveNorth :=
  .of_continuous_injective_isOpenMap continuous_projectiveNorth projectiveNorth_injective
    isOpenMap_projectiveNorth

theorem isOpenEmbedding_projectiveSouth : IsOpenEmbedding projectiveSouth :=
  .of_continuous_injective_isOpenMap continuous_projectiveSouth projectiveSouth_injective
    isOpenMap_projectiveSouth

/-- The projective line is compact: it is covered by the images of the closed unit discs of the
two affine charts. -/
instance compactSpace_CP1 : CompactSpace (CP 1) := by
  refine ⟨?_⟩
  have : (univ : Set (CP 1)) = projectiveNorth '' Metric.closedBall 0 1 ∪
      projectiveSouth '' Metric.closedBall 0 1 := by
    refine (eq_univ_of_forall fun p => ?_).symm
    rw [← projMk_rep p]
    by_cases h : ‖p.rep 0‖ ≤ ‖p.rep 1‖
    · have h1 : p.rep 1 ≠ 0 := by
        intro h1
        rw [h1, norm_zero] at h
        apply p.rep_nonzero
        funext i
        fin_cases i
        · exact norm_le_zero_iff.mp h
        · exact h1
      refine Or.inl ⟨p.rep 0 / p.rep 1, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_div]
        exact div_le_one_of_le₀ h (norm_nonneg _)
      · exact ((projMk_eq_projectiveNorth_iff _ _).mpr ⟨h1, rfl⟩).symm
    · push Not at h
      have h0 : p.rep 0 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg _))
      refine Or.inr ⟨p.rep 1 / p.rep 0, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_div]
        exact div_le_one_of_le₀ h.le (norm_nonneg _)
      · exact ((projMk_eq_projectiveSouth_iff _ _).mpr ⟨h0, rfl⟩).symm
  rw [this]
  exact ((isCompact_closedBall 0 1).image continuous_projectiveNorth).union
    ((isCompact_closedBall 0 1).image continuous_projectiveSouth)

/-- The north chart `[z : 1] ↦ z` of the projective line. -/
def northChart : OpenPartialHomeomorph (CP 1) ℂ :=
  (isOpenEmbedding_projectiveNorth.toOpenPartialHomeomorph projectiveNorth).symm

/-- The south chart `[1 : z] ↦ z` of the projective line. -/
def southChart : OpenPartialHomeomorph (CP 1) ℂ :=
  (isOpenEmbedding_projectiveSouth.toOpenPartialHomeomorph projectiveSouth).symm

theorem northChart_source : northChart.source = range projectiveNorth := by
  simp [northChart]

theorem southChart_source : southChart.source = range projectiveSouth := by
  simp [southChart]

theorem northChart_target : northChart.target = univ := by
  simp [northChart]

theorem southChart_target : southChart.target = univ := by
  simp [southChart]

theorem northChart_symm_apply (z : ℂ) : northChart.symm z = projectiveNorth z := by
  simp [northChart]

theorem southChart_symm_apply (z : ℂ) : southChart.symm z = projectiveSouth z := by
  simp [southChart]

theorem northChart_projectiveNorth (z : ℂ) : northChart (projectiveNorth z) = z :=
  isOpenEmbedding_projectiveNorth.toOpenPartialHomeomorph_left_inv _

theorem southChart_projectiveSouth (z : ℂ) : southChart (projectiveSouth z) = z :=
  isOpenEmbedding_projectiveSouth.toOpenPartialHomeomorph_left_inv _

instance projectiveLineComplexCharts : ChartedSpace ℂ (CP 1) where
  atlas := {northChart, southChart}
  chartAt p := if p.rep 1 ≠ 0 then northChart else southChart
  mem_chart_source p := by
    by_cases h : p.rep 1 ≠ 0
    · rw [if_pos h, northChart_source, mem_range_projectiveNorth]
      exact h
    · rw [if_neg h, southChart_source]
      exact (mem_range_projectiveNorth_or_south p).resolve_left
        (by rw [mem_range_projectiveNorth]; exact h)
  chart_mem_atlas p := by
    by_cases h : p.rep 1 ≠ 0
    · rw [if_pos h]; exact Or.inl rfl
    · rw [if_neg h]; exact Or.inr rfl

/-- A function that agrees near each point of a set with a function analytic there is `C^ω` on
the set. -/
theorem contDiffOn_of_locally_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {s : Set E}
    (h : ∀ z ∈ s, ∃ g : E → F, f =ᶠ[𝓝 z] g ∧ AnalyticAt ℂ g z) : ContDiffOn ℂ ω f s := by
  intro z hz
  obtain ⟨g, hfg, hg⟩ := h z hz
  exact (hg.contDiffAt.congr_of_eventuallyEq hfg).contDiffWithinAt

/-- The north chart and the south chart are related by `z ↦ 1/z`. -/
theorem southChart_projectiveNorth {z : ℂ} (h : projectiveNorth z ∈ southChart.source) :
    z ≠ 0 ∧ southChart (projectiveNorth z) = z⁻¹ := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [southChart_source] at h
    obtain ⟨w, hw⟩ := h
    have := ((projMk_eq_projectiveSouth_iff _ w).mp hw.symm).1
    simp at this
  exact ⟨hz, by rw [projectiveNorthSouth z hz, southChart_projectiveSouth]⟩

/-- The south chart and the north chart are related by `z ↦ 1/z`. -/
theorem northChart_projectiveSouth {z : ℂ} (h : projectiveSouth z ∈ northChart.source) :
    z ≠ 0 ∧ northChart (projectiveSouth z) = z⁻¹ := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [northChart_source] at h
    obtain ⟨w, hw⟩ := h
    have := ((projMk_eq_projectiveNorth_iff _ w).mp hw.symm).1
    simp at this
  refine ⟨hz, ?_⟩
  have := projectiveNorthSouth z⁻¹ (inv_ne_zero hz)
  rw [inv_inv] at this
  rw [← this, northChart_projectiveNorth]

instance projectiveLineComplexManifold : IsManifold 𝓘(ℂ,ℂ) ω (CP 1) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  refine contDiffOn_of_locally_analytic fun z hz => ?_
  have hsrc : (e.symm ≫ₕ e').source ∈ 𝓝 z := (e.symm ≫ₕ e').open_source.mem_nhds hz
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · refine ⟨id, Filter.eventuallyEq_of_mem hsrc fun w _ => ?_, analyticAt_id⟩
    simp [northChart_symm_apply, northChart_projectiveNorth]
  · refine ⟨fun w => w⁻¹, Filter.eventuallyEq_of_mem hsrc fun w hw => ?_, ?_⟩
    · have hw' : projectiveNorth w ∈ southChart.source := by
        simpa [northChart_symm_apply] using hw.2
      simpa [northChart_symm_apply] using (southChart_projectiveNorth hw').2
    · have hz' : projectiveNorth z ∈ southChart.source := by
        simpa [northChart_symm_apply] using hz.2
      exact analyticAt_inv (southChart_projectiveNorth hz').1
  · refine ⟨fun w => w⁻¹, Filter.eventuallyEq_of_mem hsrc fun w hw => ?_, ?_⟩
    · have hw' : projectiveSouth w ∈ northChart.source := by
        simpa [southChart_symm_apply] using hw.2
      simpa [southChart_symm_apply] using (northChart_projectiveSouth hw').2
    · have hz' : projectiveSouth z ∈ northChart.source := by
        simpa [southChart_symm_apply] using hz.2
      exact analyticAt_inv (northChart_projectiveSouth hz').1
  · refine ⟨id, Filter.eventuallyEq_of_mem hsrc fun w _ => ?_, analyticAt_id⟩
    simp [southChart_symm_apply, southChart_projectiveSouth]

theorem projectiveLineCharts_standard :
  ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω projectiveNorth ∧ IsOpenEmbedding projectiveNorth ∧
  ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω projectiveSouth ∧ IsOpenEmbedding projectiveSouth := by
  have hN : northChart ∈ atlas ℂ (CP 1) := Or.inl rfl
  have hS : southChart ∈ atlas ℂ (CP 1) := Or.inr rfl
  refine ⟨?_, isOpenEmbedding_projectiveNorth, ?_, isOpenEmbedding_projectiveSouth⟩
  · have := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) (n := ω)
      (IsManifold.subset_maximalAtlas hN)
    rw [northChart_target, contMDiffOn_univ] at this
    convert this using 1
    funext z
    exact (northChart_symm_apply z).symm
  · have := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) (n := ω)
      (IsManifold.subset_maximalAtlas hS)
    rw [southChart_target, contMDiffOn_univ] at this
    convert this using 1
    funext z
    exact (southChart_symm_apply z).symm

/-! ### The monomial charts of the divisor -/

/-- A chart point lies on the divisor of `(0,0,1)` exactly when the coordinate of that ray
vanishes. -/
theorem mem_S_chart_iff (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) (x : C3) :
    ![0,0,1] ∈ zeroRaySet (chart σ x) ↔ x i = 0 := by
  constructor
  · rintro ⟨j, hj, hj'⟩
    have : j = i := ray_injective σ (hj'.trans hi.symm)
    subst this
    exact hj
  · intro h
    exact ⟨i, h, hi⟩

/-- The point of the divisor with face coordinates `y` in the chart `σ`, whose `i`-th ray is
`(0,0,1)`. -/
def facePoint (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) (y : C2) : S :=
  ⟨chart σ (Fin.insertNth i 0 y), (mem_S_chart_iff σ i hi _).mpr (Fin.insertNth_apply_same _ _ _)⟩

theorem facePoint_val (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) (y : C2) :
    (facePoint σ i hi y).1 = chart σ (Fin.insertNth i 0 y) := rfl

/-- The face coordinates of a chart point. -/
theorem insertNth_removeNth {x : C3} {i : Fin 3} (hx : x i = 0) :
    Fin.insertNth i 0 (fun j => x (i.succAbove j)) = x := by
  rw [Fin.insertNth_eq_iff]
  exact ⟨hx.symm, rfl⟩

/-- The chart maps are continuous. -/
theorem continuous_chart (σ : Tri) : Continuous (chart σ) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem continuous_insertNth_zero (i : Fin 3) :
    Continuous (fun y : C2 => (Fin.insertNth i 0 y : C3)) :=
  continuous_const.finInsertNth i continuous_id

theorem continuous_facePoint (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) :
    Continuous (facePoint σ i hi) :=
  ((continuous_chart σ).comp (continuous_insertNth_zero i)).subtype_mk _

/-- The image of a face chart is the part of the divisor in the chart. -/
theorem range_facePoint (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) :
    range (facePoint σ i hi) = Subtype.val ⁻¹' range (chart σ) := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, hx⟩
    have hs := s.2
    rw [← hx, mem_S_chart_iff σ i hi] at hs
    refine ⟨fun j => x (i.succAbove j), Subtype.ext ?_⟩
    rw [facePoint_val, insertNth_removeNth hs, hx]

theorem isOpenEmbedding_facePoint [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) :
    IsOpenEmbedding (facePoint σ i hi) := by
  have he : IsEmbedding (fun y : C2 => (Fin.insertNth i 0 y : C3)) :=
    Function.LeftInverse.isEmbedding (f := fun x : C3 => fun j => x (i.succAbove j))
      (fun y => by simp) (by fun_prop) (continuous_insertNth_zero i)
  have hY : IsEmbedding (fun y : C2 => chart σ (Fin.insertNth i 0 y)) :=
    (ModelHypotheses.charts σ).isEmbedding.comp he
  refine ⟨IsEmbedding.of_comp (continuous_facePoint σ i hi) continuous_subtype_val hY, ?_⟩
  rw [range_facePoint]
  exact (ModelHypotheses.charts σ).isOpen_range.preimage continuous_subtype_val

def surfaceMonomialChart [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i=![0,0,1]) :
  OpenPartialHomeomorph S C2 :=
  ((isOpenEmbedding_facePoint σ i hi).toOpenPartialHomeomorph (facePoint σ i hi)).symm

theorem surfaceMonomialChart_source [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) :
    (surfaceMonomialChart σ i hi).source = range (facePoint σ i hi) := by
  simp [surfaceMonomialChart]

theorem surfaceMonomialChart_target [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) :
    (surfaceMonomialChart σ i hi).target = univ := by
  simp [surfaceMonomialChart]

theorem surfaceMonomialChart_symm_apply [ModelHypotheses] (σ : Tri) (i : Fin 3)
    (hi : ray σ i = ![0,0,1]) (y : C2) :
    (surfaceMonomialChart σ i hi).symm y = facePoint σ i hi y := by
  simp [surfaceMonomialChart]

theorem surfaceMonomialChart_facePoint [ModelHypotheses] (σ : Tri) (i : Fin 3)
    (hi : ray σ i = ![0,0,1]) (y : C2) :
    surfaceMonomialChart σ i hi (facePoint σ i hi y) = y :=
  (isOpenEmbedding_facePoint σ i hi).toOpenPartialHomeomorph_left_inv _

/-- Every point of the divisor lies in the face chart of a cone containing `(0,0,1)`. -/
theorem exists_facePoint (s : S) :
    ∃ p : Tri × Fin 3, ∃ hi : ray p.1 p.2 = ![0,0,1], s ∈ range (facePoint p.1 p.2 hi) := by
  obtain ⟨⟨σ, x⟩, hx⟩ := Quotient.exists_rep s.1
  have hs := s.2
  rw [← hx] at hs
  obtain ⟨i, hi0, hi⟩ := hs
  refine ⟨(σ, i), hi, fun j => x (i.succAbove j), Subtype.ext ?_⟩
  rw [facePoint_val, insertNth_removeNth hi0]
  exact hx

/-- The chosen face chart data at a point of the divisor. -/
def surfaceChartIndex (s : S) : Tri × Fin 3 := (exists_facePoint s).choose

theorem surfaceChartIndex_spec (s : S) :
    ∃ hi : ray (surfaceChartIndex s).1 (surfaceChartIndex s).2 = ![0,0,1],
      s ∈ range (facePoint (surfaceChartIndex s).1 (surfaceChartIndex s).2 hi) :=
  (exists_facePoint s).choose_spec

instance surfaceComplexCharts [ModelHypotheses] : ChartedSpace C2 S where
  atlas := {e | ∃ (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]), e = surfaceMonomialChart σ i hi}
  chartAt s := surfaceMonomialChart _ _ (surfaceChartIndex_spec s).1
  mem_chart_source s := by
    rw [surfaceMonomialChart_source]
    exact (surfaceChartIndex_spec s).2
  chart_mem_atlas s := ⟨_, _, _, rfl⟩

theorem surfaceMonomialChart_atlas [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i=![0,0,1]) :
  surfaceMonomialChart σ i hi∈atlas C2 S := ⟨σ, i, hi, rfl⟩

theorem surfaceMonomialChart_value [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i=![0,0,1])
  (z : C3) (hz : z i=0) : ∃ hs,
    (⟨chart σ z,hs⟩ : S)∈(surfaceMonomialChart σ i hi).source ∧
    surfaceMonomialChart σ i hi ⟨chart σ z,hs⟩ = fun j => z (i.succAbove j) := by
  have hp : (⟨chart σ z, (mem_S_chart_iff σ i hi z).mpr hz⟩ : S) =
      facePoint σ i hi (fun j => z (i.succAbove j)) :=
    Subtype.ext (by rw [facePoint_val, insertNth_removeNth hz])
  refine ⟨(mem_S_chart_iff σ i hi z).mpr hz, ?_, ?_⟩
  · rw [surfaceMonomialChart_source, hp]
    exact mem_range_self _
  · rw [hp, surfaceMonomialChart_facePoint]

/-- The insertion of a zero coordinate is analytic. -/
theorem analyticAt_insertNth_zero (i : Fin 3) (y₀ : C2) :
    AnalyticAt ℂ (fun y : C2 => (Fin.insertNth i 0 y : C3)) y₀ := by
  refine AnalyticAt.pi fun k => ?_
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact analyticAt_const
  · simp only [Fin.insertNth_apply_succAbove]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) l).analyticAt y₀

/-- A face chart, read in a second face chart, is analytic near every point of the overlap. -/
theorem analyticAt_surfaceChart_facePoint [ModelHypotheses] (σ τ : Tri) (i j : Fin 3)
    (hi : ray σ i = ![0,0,1]) (hj : ray τ j = ![0,0,1]) (y₀ : C2)
    (h : facePoint σ i hi y₀ ∈ range (facePoint τ j hj)) :
    ∃ g : C2 → C2, (fun y => surfaceMonomialChart τ j hj (facePoint σ i hi y)) =ᶠ[𝓝 y₀] g ∧
      AnalyticAt ℂ g y₀ := by
  let g : C2 → C2 := fun y l => charValue (σ, Fin.insertNth i 0 y) (dualChar τ (j.succAbove l))
  have hopen : IsOpen (facePoint σ i hi ⁻¹' range (facePoint τ j hj)) :=
    (isOpenEmbedding_facePoint τ j hj).isOpen_range.preimage (continuous_facePoint σ i hi)
  refine ⟨g, Filter.eventuallyEq_of_mem (hopen.mem_nhds h) fun y hy => ?_, ?_⟩
  · obtain ⟨y', hy'⟩ := hy
    have e : chart σ (Fin.insertNth i 0 y) = chart τ (Fin.insertNth j 0 y') :=
      (congrArg Subtype.val hy').symm
    have e' := eq_of_chart_eq_chart e
    show surfaceMonomialChart τ j hj (facePoint σ i hi y) = g y
    rw [← hy', surfaceMonomialChart_facePoint]
    funext l
    have := congrFun e' (j.succAbove l)
    rw [Fin.insertNth_apply_succAbove] at this
    exact this
  · obtain ⟨y', hy'⟩ := h
    have e : chart σ (Fin.insertNth i 0 y₀) = chart τ (Fin.insertNth j 0 y') :=
      (congrArg Subtype.val hy').symm
    refine AnalyticAt.pi fun l => ?_
    refine (analyticAt_charValue σ _ _ fun k hk => ?_).comp (analyticAt_insertNth_zero i y₀)
    obtain ⟨k', hk', _⟩ := exists_ray_eq_of_chart_eq_chart e k hk
    rw [hk', pair_dualChar_ray]
    split_ifs <;> norm_num

instance surfaceComplexManifold [ModelHypotheses] : IsManifold 𝓘(ℂ,C2) ω S := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨σ, i, hi, rfl⟩ ⟨τ, j, hj, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  refine contDiffOn_of_locally_analytic fun y hy => ?_
  have hy' : facePoint σ i hi y ∈ range (facePoint τ j hj) := by
    have : (surfaceMonomialChart σ i hi).symm y ∈ (surfaceMonomialChart τ j hj).source := hy.2
    rwa [surfaceMonomialChart_symm_apply, surfaceMonomialChart_source] at this
  obtain ⟨g, hg, hga⟩ := analyticAt_surfaceChart_facePoint σ τ i j hi hj y hy'
  refine ⟨g, Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun w => ?_) hg, hga⟩
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, surfaceMonomialChart_symm_apply]

/-! ### The complex structure of the cap -/

/-- The height of the origin of a chart is zero. -/
theorem norm_height_chart_zero_lt (σ : Tri) : ‖height (chart σ 0)‖ < 1 := by
  simp

/-- The monomial chart map `ℂ³ → Cap` of a cone, extended by a constant outside the tube. -/
def capChartMap (σ : Tri) (z : C3) : Cap :=
  if h : ‖height (chart σ z)‖<1 then capMk ⟨chart σ z,h⟩ else capMk ⟨chart σ 0,norm_height_chart_zero_lt σ⟩

theorem capChartMap_of_lt {σ : Tri} {z : C3} (h : ‖height (chart σ z)‖ < 1) :
    capChartMap σ z = capMk ⟨chart σ z, h⟩ := dif_pos h

/-- A chart of the cap: a partial inverse of the monomial chart map of a cone, with target in the
tube. -/
def IsCapChart (e : OpenPartialHomeomorph Cap C3) (σ : Tri) : Prop :=
  ∃ h : ∀ z ∈ e.target, ‖height (chart σ z)‖ < 1, ∀ z (hz : z ∈ e.target),
    e.symm z = capMk ⟨chart σ z, h z hz⟩

/-- Every point of the cap lies in the source of a chart. -/
theorem exists_isCapChart [ModelHypotheses] (p : Cap) :
    ∃ e : OpenPartialHomeomorph Cap C3, (∃ σ, IsCapChart e σ) ∧ p ∈ e.source := by
  obtain ⟨σ, x, hx, rfl⟩ := exists_tubeChart_eq p
  obtain ⟨eQ, hy, heQ⟩ := isLocalHomeomorph_capMk (tubeChart σ x)
  set f := (tubeChart σ).trans eQ with hf
  have hxf : x ∈ f.source := by
    rw [hf, OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hy⟩
  have hfw : ∀ w ∈ f.source, f w = capMk (tubeChart σ w) := fun w _ => by
    rw [hf, OpenPartialHomeomorph.trans_apply, ← heQ]
  have hsrc : ∀ w ∈ f.source, ‖height (chart σ w)‖ < 1 := by
    intro w hw
    rw [hf, OpenPartialHomeomorph.trans_source] at hw
    rw [height_chart]
    exact (mem_tubeChart_source σ w).mp hw.1
  refine ⟨f.symm, ⟨σ, ⟨fun z hz => hsrc z hz, fun z hz => ?_⟩⟩, ?_⟩
  · rw [OpenPartialHomeomorph.symm_symm, hfw z hz, tubeChart_apply σ z]
    rw [← height_chart]
    exact hsrc z hz
  · rw [← hfw x hxf]
    exact f.map_source hxf

/-- The chosen chart of the cap at a point. -/
def capChartAt [ModelHypotheses] (p : Cap) : OpenPartialHomeomorph Cap C3 := (exists_isCapChart p).choose

instance capComplexCharts [ModelHypotheses] : ChartedSpace C3 Cap where
  atlas := {e | ∃ σ, IsCapChart e σ}
  chartAt p := capChartAt p
  mem_chart_source p := (exists_isCapChart p).choose_spec.2
  chart_mem_atlas p := (exists_isCapChart p).choose_spec.1

/-- Two chart points of the tube with the same class in the cap differ by a translation. -/
theorem exists_deck_of_capMk_eq {σ τ : Tri} {z w : C3} (hz : ‖height (chart σ z)‖ < 1)
    (hw : ‖height (chart τ w)‖ < 1) (h : capMk ⟨chart τ w, hw⟩ = capMk ⟨chart σ z, hz⟩) :
    ∃ μ : L, chart (shift μ σ) z = chart τ w := by
  obtain ⟨μ, hμ⟩ := Quotient.exact h.symm
  exact ⟨μ, hμ⟩

/-- A chart of the cap, read on the monomial chart map of a cone, is analytic near every point of
the tube where it is defined. -/
theorem analyticAt_capChart_capChartMap [ModelHypotheses] {e' : OpenPartialHomeomorph Cap C3}
    {τ : Tri} (he' : IsCapChart e' τ) (σ : Tri) (z₀ : C3) (hz₀ : ‖height (chart σ z₀)‖ < 1)
    (hmem : capChartMap σ z₀ ∈ e'.source) :
    ∃ g : C3 → C3, (fun z => e' (capChartMap σ z)) =ᶠ[𝓝 z₀] g ∧ AnalyticAt ℂ g z₀ := by
  obtain ⟨htube, hsymm⟩ := he'
  set w₀ := e' (capChartMap σ z₀) with hw₀
  have hw₀t : w₀ ∈ e'.target := e'.map_source hmem
  have hcap : capMk ⟨chart τ w₀, htube w₀ hw₀t⟩ = capMk ⟨chart σ z₀, hz₀⟩ := by
    rw [← hsymm w₀ hw₀t, hw₀, e'.left_inv hmem, capChartMap_of_lt hz₀]
  obtain ⟨μ, hμ⟩ := exists_deck_of_capMk_eq hz₀ (htube w₀ hw₀t) hcap
  let g : C3 → C3 := fun z k => charValue (shift μ σ, z) (dualChar τ k)
  have hgz₀ : g z₀ = w₀ := (eq_of_chart_eq_chart hμ).symm
  have hga : AnalyticAt ℂ g z₀ := by
    refine AnalyticAt.pi fun k => analyticAt_charValue _ _ _ fun j hj => ?_
    obtain ⟨k', hk', _⟩ := exists_ray_eq_of_chart_eq_chart hμ j hj
    rw [hk', pair_dualChar_ray]
    split_ifs <;> norm_num
  refine ⟨g, ?_, hga⟩
  have h1 : {z : C3 | ∀ k, z₀ k ≠ 0 → z k ≠ 0} ∈ 𝓝 z₀ := by
    have : {z : C3 | ∀ k, z₀ k ≠ 0 → z k ≠ 0} = ⋂ k ∈ {k | z₀ k ≠ 0}, {z : C3 | z k ≠ 0} := by
      ext z; simp
    rw [this]
    refine (Filter.biInter_mem (Set.toFinite _)).mpr fun k hk => ?_
    exact (isOpen_ne_fun (continuous_apply k) continuous_const).mem_nhds hk
  have h2 : {z : C3 | ‖height (chart σ z)‖ < 1} ∈ 𝓝 z₀ := by
    refine (isOpen_lt ?_ continuous_const).mem_nhds hz₀
    exact continuous_norm.comp (height.continuous.comp (continuous_chart σ))
  have h3 : g ⁻¹' e'.target ∈ 𝓝 z₀ :=
    hga.continuousAt.preimage_mem_nhds (by rw [hgz₀]; exact e'.open_target.mem_nhds hw₀t)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  have hT : chart (shift μ σ) z = chart τ (g z) := by
    refine chart_eq_chart_dual _ _ z fun j hj => ?_
    have hj0 : z₀ j = 0 := by
      by_contra hne
      exact hz1 j hne hj
    obtain ⟨k', hk', _⟩ := exists_ray_eq_of_chart_eq_chart hμ j hj0
    exact ⟨k', hk'⟩
  have hsy : e'.symm (g z) = capChartMap σ z := by
    rw [hsymm _ hz3, capChartMap_of_lt hz2]
    refine Quotient.sound ⟨-μ, ?_⟩
    show deck (-μ) (chart τ (g z)) = chart σ z
    rw [← hT, deck_chart, shift_shift, neg_add_cancel, shift_zero]
  show e' (capChartMap σ z) = g z
  rw [← hsy, e'.right_inv hz3]

instance capComplexManifold [ModelHypotheses] : IsManifold 𝓘(ℂ,C3) ω Cap := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨σ, hσ⟩ ⟨τ, hτ⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  refine contDiffOn_of_locally_analytic fun z hz => ?_
  obtain ⟨htube, hsymm⟩ := hσ
  have hzt : z ∈ e.target := hz.1
  have hmem : capChartMap σ z ∈ e'.source := by
    have : e.symm z ∈ e'.source := hz.2
    rwa [hsymm z hzt, ← capChartMap_of_lt (htube z hzt)] at this
  obtain ⟨g, hg, hga⟩ := analyticAt_capChart_capChartMap hτ σ z (htube z hzt) hmem
  refine ⟨g, Filter.EventuallyEq.trans ?_ hg, hga⟩
  filter_upwards [e.open_target.mem_nhds hzt] with w hw
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [hsymm w hw, capChartMap_of_lt (htube w hw)]

theorem capCharts_monomial [ModelHypotheses] (σ : Tri) :
  ContMDiffOn 𝓘(ℂ,C3) 𝓘(ℂ,C3) ω (fun z => if h : ‖height (chart σ z)‖<1 then capMk ⟨chart σ z,h⟩ else capMk ⟨chart σ 0,norm_height_chart_zero_lt σ⟩)
    {z | ‖height (chart σ z)‖<1} := by
  intro z₀ hz₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  show ContMDiffAt 𝓘(ℂ,C3) 𝓘(ℂ,C3) ω (capChartMap σ) z₀
  rw [contMDiffAt_iff]
  have hmem : capChartMap σ z₀ ∈ (chartAt C3 (capChartMap σ z₀)).source := mem_chart_source _ _
  obtain ⟨g, hg, hga⟩ := analyticAt_capChart_capChartMap (chart_mem_atlas C3 (capChartMap σ z₀)).choose_spec
    σ z₀ hz₀ hmem
  refine ⟨?_, ?_⟩
  · have hopen : IsOpen {z : C3 | ‖height (chart σ z)‖ < 1} :=
      isOpen_lt (continuous_norm.comp (height.continuous.comp (continuous_chart σ))) continuous_const
    have : capChartMap σ =ᶠ[𝓝 z₀] fun z => capMk (tubeChart σ z) := by
      filter_upwards [hopen.mem_nhds hz₀] with z hz
      rw [capChartMap_of_lt hz, tubeChart_apply σ z (by rw [← height_chart]; exact hz)]
    refine ContinuousAt.congr ?_ this.symm
    refine capMk.continuous.continuousAt.comp ?_
    refine (tubeChart σ).continuousAt ?_
    rw [mem_tubeChart_source, ← height_chart]
    exact hz₀
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Function.comp_id, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, range_id,
      id_eq]
    exact (hga.contDiffAt.congr_of_eventuallyEq hg).contDiffWithinAt

/-! ### Projective character maps of the divisor -/

/-- The six maximal cones containing the ray `(0,0,1)`, with the position of that ray. -/
theorem ray_eq_v0_cases (σ : Tri) (i : Fin 3) (h : ray σ i = ![0,0,1]) :
    (σ = (0,-1,false) ∧ i = 1) ∨ (σ = (0,-1,true) ∧ i = 2) ∨ (σ = (-1,-1,false) ∧ i = 2) ∨
    (σ = (-1,0,true) ∧ i = 1) ∨ (σ = (-1,0,false) ∧ i = 0) ∨ (σ = (0,0,true) ∧ i = 0) := by
  obtain ⟨a, b, c⟩ := σ
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases c <;> fin_cases i <;> simp [ray] at h0 h1 <;> simp <;> omega

/-- A family of characters admits, on every cone containing `(0,0,1)`, an index whose character is
minimal on all rays of the cone. -/
def SurfaceAdmissible {r : ℕ} (A : Fin (r+1) → N) : Prop :=
  ∀ σ i, ray σ i = ![0,0,1] → ∃ κ, ∀ l j, pair (A κ) (ray σ l) ≤ pair (A j) (ray σ l)

/-- The canonical representative of a point of `Y`. -/
theorem chart_out (y : Y) : chart (Quotient.out y).1 (Quotient.out y).2 = y := Quotient.out_eq y

theorem zeroRays_out (y : Y) : zeroRays (Quotient.out y) = zeroRaySet y := by
  conv_rhs => rw [← chart_out y]
  rfl

/-- A minimal index exists on the vanishing rays of every chart point of the divisor. -/
theorem exists_minIndex {r : ℕ} {A : Fin (r+1) → N} (hA : SurfaceAdmissible A) (p : Tri × C3)
    (hp : ![0,0,1] ∈ zeroRays p) : ∃ κ, IsMinIndex A (zeroRays p) κ := by
  obtain ⟨i, _, hi⟩ := hp
  obtain ⟨κ, hκ⟩ := hA p.1 i hi
  refine ⟨κ, ?_⟩
  rintro v ⟨l, _, rfl⟩ j
  exact hκ l j

/-- The projective character map `s ↦ [χ^{A 0}(s) : … : χ^{A r}(s)]` of the divisor. -/
def projCharMap {r : ℕ} (A : Fin (r+1) → N) (hA : SurfaceAdmissible A) (s : S) : CP r :=
  Projectivization.mk ℂ (projChar A (exists_minIndex hA (Quotient.out s.1) (by
    rw [zeroRays_out]; exact s.2)).choose (Quotient.out s.1)) (projChar_ne_zero _ _ _)

/-- The projective character map is computed in any chart and at any minimal index. -/
theorem projCharMap_eq {r : ℕ} {A : Fin (r+1) → N} (hA : SurfaceAdmissible A) (s : S)
    (p : Tri × C3) (hp : chart p.1 p.2 = s.1) {κ : Fin (r+1)} (hκ : IsMinIndex A (zeroRays p) κ) :
    projCharMap A hA s = Projectivization.mk ℂ (projChar A κ p) (projChar_ne_zero _ _ _) := by
  have hq : chart (Quotient.out s.1).1 (Quotient.out s.1).2 = chart p.1 p.2 := by
    rw [chart_out, hp]
  have hinv := (chart_eq_chart_iff _ _ _ _).mp hq
  have hZ : zeroRays (Quotient.out s.1) = zeroRays p := congrArg Prod.fst hinv
  have hC : charValue (Quotient.out s.1) = charValue p := congrArg Prod.snd hinv
  have hpc : projChar A κ p = projChar A κ (Quotient.out s.1) := by
    funext j
    simp only [projChar, hC]
  unfold projCharMap
  rw [projMk_eq_projMk_iff, hpc]
  intro a b
  have h0 := (exists_minIndex hA (Quotient.out s.1) (by rw [zeroRays_out]; exact s.2)).choose_spec
  exact projChar_cross A _ h0 (hZ ▸ hκ) a b

/-- The representative of the projective character map has a nonzero entry exactly at the
characters minimal on the vanishing rays. -/
theorem projCharMap_rep_ne_zero_iff {r : ℕ} {A : Fin (r+1) → N} (hA : SurfaceAdmissible A) (s : S)
    (j : Fin (r+1)) : (projCharMap A hA s).rep j ≠ 0 ↔ IsMinIndex A (zeroRaySet s.1) j := by
  unfold projCharMap
  rw [Ne, rep_projMk_eq_zero_iff, projChar_eq_zero_iff, not_not, zeroRays_out]
  exact (exists_minIndex hA (Quotient.out s.1) (by rw [zeroRays_out]; exact s.2)).choose_spec

/-- On a face chart, the projective character map is the class of the normalized character
vector. -/
theorem projCharMap_facePoint {r : ℕ} {A : Fin (r+1) → N} (hA : SurfaceAdmissible A)
    (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) {κ : Fin (r+1)}
    (hκ : ∀ l j, pair (A κ) (ray σ l) ≤ pair (A j) (ray σ l)) (y : C2) :
    projCharMap A hA (facePoint σ i hi y) =
      Projectivization.mk ℂ (projChar A κ (σ, Fin.insertNth i 0 y)) (projChar_ne_zero _ _ _) :=
  projCharMap_eq hA _ (σ, Fin.insertNth i 0 y) rfl (by rintro v ⟨l, _, rfl⟩ j; exact hκ l j)

/-- The projective character map is continuous. -/
theorem continuous_projCharMap [ModelHypotheses] {r : ℕ} {A : Fin (r+1) → N}
    (hA : SurfaceAdmissible A) : Continuous (projCharMap A hA) := by
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  obtain ⟨⟨σ, i⟩, hi, hs₀⟩ := exists_facePoint s₀
  obtain ⟨κ, hκ⟩ := hA σ i hi
  have hopen : IsOpen (range (facePoint σ i hi)) := (isOpenEmbedding_facePoint σ i hi).isOpen_range
  let G : C2 → CP r := fun y =>
    Projectivization.mk ℂ (projChar A κ (σ, Fin.insertNth i 0 y)) (projChar_ne_zero _ _ _)
  have hG : Continuous G :=
    continuous_projMk ((continuous_projChar A σ hκ).comp (continuous_insertNth_zero i)) _
  have heq : projCharMap A hA =ᶠ[𝓝 s₀] fun s => G (surfaceMonomialChart σ i hi s) := by
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    obtain ⟨y, rfl⟩ := hs
    rw [surfaceMonomialChart_facePoint, projCharMap_facePoint hA σ i hi hκ]
  refine ContinuousAt.congr ?_ heq.symm
  refine hG.continuousAt.comp ?_
  refine (surfaceMonomialChart σ i hi).continuousAt ?_
  rw [surfaceMonomialChart_source]
  exact hs₀

/-! ### The blowup of the projective plane -/

/-- The characters `(χ^{(1,1,0)}, χ^{(1,0,0)}, 1)` of the blowdown to `ℙ²`. -/
def blowdownChar : Fin 3 → N := ![![1,1,0],![1,0,0],0]

/-- The characters of the `i`-th exceptional coordinate: the pair `(i+1, i+2)` of the blowdown
characters. -/
def blowupChar (i : Fin 3) : Fin 2 → N := ![blowdownChar (i+1), blowdownChar (i+2)]

theorem blowdownChar_admissible : SurfaceAdmissible blowdownChar := by
  intro σ i h
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

theorem blowupChar_admissible (k : Fin 3) : SurfaceAdmissible (blowupChar k) := by
  intro σ i h
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> fin_cases k <;> decide

/-- The blowup equations hold for the projective character maps. -/
theorem blowup_equation (s : S) (i : Fin 3) :
    (projCharMap blowdownChar blowdownChar_admissible s).rep (i+1) *
      (projCharMap (blowupChar i) (blowupChar_admissible i) s).rep 1 =
    (projCharMap blowdownChar blowdownChar_admissible s).rep (i+2) *
      (projCharMap (blowupChar i) (blowupChar_admissible i) s).rep 0 := by
  set p := Quotient.out s.1
  have hp : ![0,0,1] ∈ zeroRays p := by rw [zeroRays_out]; exact s.2
  obtain ⟨κ, hκ⟩ := exists_minIndex blowdownChar_admissible p hp
  obtain ⟨κ', hκ'⟩ := exists_minIndex (blowupChar_admissible i) p hp
  rw [projCharMap_eq _ s p (chart_out _) hκ, projCharMap_eq _ s p (chart_out _) hκ',
    rep_mul_rep_eq_iff]
  exact charValue_mul_charValue_eq _ _ p hκ hκ' _ _ _ _ (by simp [blowupChar]; abel)

/-- The map of the divisor to the blowup `Bl₃ℙ² ⊂ ℙ² × (ℙ¹)³`. -/
def blowupMap (s : S) : BlowupThree :=
  ⟨(projCharMap blowdownChar blowdownChar_admissible s,
    fun i => projCharMap (blowupChar i) (blowupChar_admissible i) s), blowup_equation s⟩

theorem continuous_blowupMap [ModelHypotheses] : Continuous blowupMap :=
  ((continuous_projCharMap _).prodMk (continuous_pi fun _ => continuous_projCharMap _)).subtype_mk _

/-! ### The six affine charts of the blowup -/

theorem insertNth_one_eq (y : C2) : (Fin.insertNth 1 (0:ℂ) y : C3) = ![y 0, 0, y 1] := by
  funext k; fin_cases k <;> rfl

theorem insertNth_two_eq (y : C2) : (Fin.insertNth 2 (0:ℂ) y : C3) = ![y 0, y 1, 0] := by
  funext k; fin_cases k <;> rfl

theorem cons_zero_two (a : ℂ) (y : C2) : (Fin.cons a y : C3) 2 = y 1 := rfl

/-- The six maximal cones containing `(0,0,1)`, in the cyclic order of the hexagon. -/
def chartCone : Fin 6 → Tri :=
  ![(0,-1,false),(0,-1,true),(-1,-1,false),(-1,0,true),(-1,0,false),(0,0,true)]

/-- The position of the ray `(0,0,1)` in the six cones. -/
def chartPos : Fin 6 → Fin 3 := ![1,2,2,1,0,0]

theorem chartPos_spec (c : Fin 6) : ray (chartCone c) (chartPos c) = ![0,0,1] := by
  fin_cases c <;> decide

/-- The two exceptional coordinates `ℓ_a` giving the face coordinates of the `c`-th chart. -/
def chartLine : Fin 6 → Fin 2 → Fin 3 := ![![2,1],![1,0],![2,0],![1,2],![0,1],![0,2]]

/-- The normalizing index of the exceptional coordinates of the `c`-th chart: `1` for the charts
`[z : 1]`, `0` for the charts `[1 : z]`. -/
def sideIndex (c : Fin 6) : Fin 2 := if c.val % 2 = 1 then 1 else 0

/-- The other index. -/
def otherIndex (c : Fin 6) : Fin 2 := if c.val % 2 = 1 then 0 else 1

/-- The affine chart of `ℙ¹` used by the `c`-th chart. -/
def lineChart (c : Fin 6) : OpenPartialHomeomorph (CP 1) ℂ :=
  if c.val % 2 = 1 then northChart else southChart

theorem mem_lineChart_source (c : Fin 6) (p : CP 1) :
    p ∈ (lineChart c).source ↔ p.rep (sideIndex c) ≠ 0 := by
  unfold lineChart sideIndex
  split_ifs
  · rw [northChart_source, mem_range_projectiveNorth]
  · rw [southChart_source, mem_range_projectiveSouth]

theorem lineChart_target (c : Fin 6) : (lineChart c).target = univ := by
  unfold lineChart
  split_ifs
  · exact northChart_target
  · exact southChart_target

/-- The point `[z : 1]` or `[1 : z]`. -/
theorem lineChart_symm_apply (c : Fin 6) (z : ℂ) :
    (lineChart c).symm z = Projectivization.mk ℂ (fun j => if j = otherIndex c then z else 1)
      (by intro h; have := congrFun h (sideIndex c); fin_cases c <;> simp [sideIndex, otherIndex] at this) := by
  unfold lineChart
  fin_cases c <;> simp [northChart_symm_apply, southChart_symm_apply, otherIndex, projectiveNorth,
    projectiveSouth] <;> congr 1 <;> funext j <;> fin_cases j <;> rfl

/-- The `c`-th affine region of the blowup. -/
def blowupRegion (c : Fin 6) : Set BlowupThree :=
  {b | ∀ k, b.1.2 (chartLine c k) ∈ (lineChart c).source}

/-- The coordinates of the `c`-th affine region of the blowup. -/
def blowupCoords (c : Fin 6) (b : BlowupThree) : C2 := fun k => lineChart c (b.1.2 (chartLine c k))

theorem isOpen_blowupRegion (c : Fin 6) : IsOpen (blowupRegion c) := by
  have : blowupRegion c = ⋂ k, (fun b : BlowupThree => b.1.2 (chartLine c k)) ⁻¹' (lineChart c).source := by
    ext b; simp [blowupRegion]
  rw [this]
  refine isOpen_iInter_of_finite fun k => ?_
  refine (lineChart c).open_source.preimage ?_
  exact (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)

theorem continuousOn_blowupCoords (c : Fin 6) : ContinuousOn (blowupCoords c) (blowupRegion c) := by
  refine continuousOn_pi.mpr fun k => ?_
  refine (lineChart c).continuousOn.comp ?_ fun b hb => hb k
  exact ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)).continuousOn

/-- Every point of the blowup lies in one of the six affine regions. -/
theorem exists_blowupRegion (b : BlowupThree) : ∃ c, b ∈ blowupRegion c := by
  have h : ∀ i, (b.1.2 i).rep 0 ≠ 0 ∨ (b.1.2 i).rep 1 ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    apply (b.1.2 i).rep_nonzero
    funext j
    fin_cases j
    · exact hc.1
    · exact hc.2
  simp only [blowupRegion, mem_ofPred_eq, mem_lineChart_source]
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2
  · exact ⟨0, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨4, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨2, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨3, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨0, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨5, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨1, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩
  · exact ⟨1, fun k => by fin_cases k <;> simpa [chartLine, sideIndex]⟩

/-- The rays of a cone of the divisor satisfying the conditions of the `c`-th region are rays of
the `c`-th cone. -/
theorem ray_mem_chartCone (c : Fin 6) (σ : Tri) (i : Fin 3) (h : ray σ i = ![0,0,1]) :
    ∀ l, (∀ k j, pair (blowupChar (chartLine c k) (sideIndex c)) (ray σ l) ≤
      pair (blowupChar (chartLine c k) j) (ray σ l)) → ∃ m, ray σ l = ray (chartCone c) m := by
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> fin_cases c <;> decide

/-- A point of the divisor whose image lies in the `c`-th region of the blowup lies in the `c`-th
face chart. -/
theorem mem_range_facePoint_of_blowupRegion (s : S) (c : Fin 6)
    (h : blowupMap s ∈ blowupRegion c) :
    s ∈ range (facePoint (chartCone c) (chartPos c) (chartPos_spec c)) := by
  rw [range_facePoint]
  set p := Quotient.out s.1
  have hp : ![0,0,1] ∈ zeroRays p := by rw [zeroRays_out]; exact s.2
  obtain ⟨i, _, hi⟩ := hp
  have hmin : ∀ k, IsMinIndex (blowupChar (chartLine c k)) (zeroRaySet s.1) (sideIndex c) := by
    intro k
    rw [← projCharMap_rep_ne_zero_iff (blowupChar_admissible _), ← mem_lineChart_source]
    exact h k
  have hx : ∀ j, p.2 j = 0 → ∃ m, ray p.1 j = ray (chartCone c) m := by
    intro j hj
    refine ray_mem_chartCone c p.1 i hi j fun k l => ?_
    refine hmin k _ ?_ l
    rw [← zeroRays_out]
    exact ⟨j, hj, rfl⟩
  exact ⟨_, (chart_eq_chart_dual _ _ _ hx).symm.trans (chart_out s.1)⟩

/-- The normalizing index of the `c`-th chart is minimal on all rays of the `c`-th cone. -/
theorem sideIndex_min (c : Fin 6) (k : Fin 2) :
    ∀ l j, pair (blowupChar (chartLine c k) (sideIndex c)) (ray (chartCone c) l) ≤
      pair (blowupChar (chartLine c k) j) (ray (chartCone c) l) := by
  fin_cases c <;> fin_cases k <;> decide

/-- The exceptional coordinates of a face point are its face coordinates. -/
theorem charValue_chartLine (c : Fin 6) (k : Fin 2) (y : C2) :
    charValue (chartCone c, Fin.insertNth (chartPos c) 0 y)
      (blowupChar (chartLine c k) (otherIndex c) - blowupChar (chartLine c k) (sideIndex c)) = y k := by
  fin_cases c <;> fin_cases k <;> simp [charValue, pair, ray, Fin.prod_univ_three, Fin.sum_univ_three,
    insertNth_one_eq, insertNth_two_eq, cons_zero_two, blowupChar, blowdownChar, chartCone, chartPos,
    chartLine, sideIndex, otherIndex]

/-- The exceptional coordinates of the image of a face point. -/
theorem blowupMap_facePoint_line (c : Fin 6) (k : Fin 2) (y : C2) :
    (blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) y)).1.2 (chartLine c k) =
      (lineChart c).symm (y k) := by
  show projCharMap _ (blowupChar_admissible _) _ = _
  rw [projCharMap_facePoint _ _ _ _ (sideIndex_min c k), lineChart_symm_apply, projMk_eq_projMk_iff]
  intro a b
  have hs : projChar (blowupChar (chartLine c k)) (sideIndex c)
      (chartCone c, Fin.insertNth (chartPos c) 0 y) (sideIndex c) = 1 := projChar_self _ _ _
  have ho : projChar (blowupChar (chartLine c k)) (sideIndex c)
      (chartCone c, Fin.insertNth (chartPos c) 0 y) (otherIndex c) = y k := charValue_chartLine c k y
  have hso : ∀ j : Fin 2, j = sideIndex c ∨ j = otherIndex c := by
    intro j; fin_cases c <;> fin_cases j <;> simp [sideIndex, otherIndex]
  have hne : sideIndex c ≠ otherIndex c := by fin_cases c <;> simp [sideIndex, otherIndex]
  rcases hso a with rfl | rfl <;> rcases hso b with rfl | rfl <;>
    simp [hs, ho, hne]

theorem blowupMap_facePoint_mem (c : Fin 6) (y : C2) :
    blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) y) ∈ blowupRegion c := by
  intro k
  rw [blowupMap_facePoint_line]
  exact (lineChart c).map_target (by rw [lineChart_target]; trivial)

theorem blowupCoords_blowupMap_facePoint (c : Fin 6) (y : C2) :
    blowupCoords c (blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) y)) = y := by
  funext k
  unfold blowupCoords
  rw [blowupMap_facePoint_line]
  exact (lineChart c).right_inv (by rw [lineChart_target]; trivial)

/-- The blowdown coordinates of a face point of the `c`-th chart. -/
def blowdownVec (c : Fin 6) (y : C2) : Fin 3 → ℂ :=
  ![![y 1, y 0 * y 1, 1], ![1, y 0 * y 1, y 0], ![1, y 0, y 0 * y 1], ![y 1, 1, y 0 * y 1],
    ![y 0 * y 1, 1, y 0], ![y 0 * y 1, y 0, 1]] c

/-- The index of the blowdown coordinate equal to one in the `c`-th chart. -/
def blowdownIndex : Fin 6 → Fin 3 := ![2,0,0,1,1,2]

theorem blowdownVec_index (c : Fin 6) (y : C2) : blowdownVec c y (blowdownIndex c) = 1 := by
  fin_cases c <;> rfl

theorem blowdownVec_ne_zero (c : Fin 6) (y : C2) : blowdownVec c y ≠ 0 := by
  intro h
  have := congrFun h (blowdownIndex c)
  rw [blowdownVec_index] at this
  exact one_ne_zero this

theorem blowdownIndex_min (c : Fin 6) :
    ∀ l j, pair (blowdownChar (blowdownIndex c)) (ray (chartCone c) l) ≤
      pair (blowdownChar j) (ray (chartCone c) l) := by
  fin_cases c <;> decide

theorem blowupMap_facePoint_P (c : Fin 6) (y : C2) :
    (blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) y)).1.1 =
      Projectivization.mk ℂ (blowdownVec c y) (blowdownVec_ne_zero c y) := by
  show projCharMap _ blowdownChar_admissible _ = _
  rw [projCharMap_facePoint _ _ _ _ (blowdownIndex_min c)]
  congr 1
  funext j
  fin_cases c <;> fin_cases j <;> simp [projChar, charValue, pair, ray, Fin.prod_univ_three,
    Fin.sum_univ_three, insertNth_one_eq, insertNth_two_eq, cons_zero_two, blowdownChar, chartCone,
    chartPos, blowdownIndex, blowdownVec] <;> ring

/-- The exceptional coordinate of the `c`-th chart not among its face coordinates. -/
def thirdLine : Fin 6 → Fin 3 := ![0,2,1,0,2,1]

/-- The third exceptional coordinate of a face point: `[1 : y₀y₁]` or `[y₀y₁ : 1]`. -/
def thirdVec (c : Fin 6) (y : C2) : Fin 2 → ℂ :=
  fun j => if j = sideIndex c then y 0 * y 1 else 1

/-- The index of the third coordinate equal to one. -/
theorem thirdVec_other (c : Fin 6) (y : C2) : thirdVec c y (otherIndex c) = 1 := by
  fin_cases c <;> simp [thirdVec, sideIndex, otherIndex]

theorem thirdVec_ne_zero (c : Fin 6) (y : C2) : thirdVec c y ≠ 0 := by
  intro h
  have := congrFun h (otherIndex c)
  rw [thirdVec_other] at this
  exact one_ne_zero this

theorem otherIndex_min (c : Fin 6) :
    ∀ l j, pair (blowupChar (thirdLine c) (otherIndex c)) (ray (chartCone c) l) ≤
      pair (blowupChar (thirdLine c) j) (ray (chartCone c) l) := by
  fin_cases c <;> decide

theorem blowupMap_facePoint_third (c : Fin 6) (y : C2) :
    (blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) y)).1.2 (thirdLine c) =
      Projectivization.mk ℂ (thirdVec c y) (thirdVec_ne_zero c y) := by
  show projCharMap _ (blowupChar_admissible _) _ = _
  rw [projCharMap_facePoint _ _ _ _ (otherIndex_min c)]
  congr 1
  funext j
  fin_cases c <;> fin_cases j <;> simp [projChar, charValue, pair, ray, Fin.prod_univ_three,
    Fin.sum_univ_three, insertNth_one_eq, insertNth_two_eq, cons_zero_two, blowdownChar, blowupChar,
    chartCone, chartPos, thirdLine, thirdVec, sideIndex, otherIndex] <;> ring

/-- Proportional nonzero vectors span the same line. -/
theorem projMk_eq_of_eq_smul {n : ℕ} {v w : Fin (n+1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (t : ℂ)
    (h : ∀ j, w j = t * v j) : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv := by
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨t, funext fun j => (h j).symm⟩

/-- The blowup equation for a point whose `i`-th exceptional coordinate is the class of `w`. -/
theorem blowup_eq_of_line (b : BlowupThree) (i : Fin 3) {w : Fin 2 → ℂ} (hw : w ≠ 0)
    (h : b.1.2 i = Projectivization.mk ℂ w hw) :
    b.1.1.rep (i+1) * w 1 = b.1.1.rep (i+2) * w 0 := by
  have E := b.2 i
  rw [h] at E
  obtain ⟨t, ht, hr⟩ := rep_projMk hw
  rw [hr] at E
  simp only [Pi.smul_apply, smul_eq_mul] at E
  have : t * (b.1.1.rep (i+1) * w 1) = t * (b.1.1.rep (i+2) * w 0) := by linear_combination E
  exact mul_left_cancel₀ ht this

/-- The algebra of the six affine regions: the blowdown coordinates and the third exceptional
coordinate of a point of the `c`-th region are determined by its two face coordinates. -/
theorem blowupRegion_algebra (c : Fin 6) (b : BlowupThree) (y : C2)
    (E : ∀ k, b.1.1.rep (chartLine c k + 1) * (fun j => if j = otherIndex c then y k else 1 : Fin 2 → ℂ) 1 =
      b.1.1.rep (chartLine c k + 2) * (fun j => if j = otherIndex c then y k else 1 : Fin 2 → ℂ) 0) :
    (∀ j, b.1.1.rep j = b.1.1.rep (blowdownIndex c) * blowdownVec c y j) ∧
    (∀ j, (b.1.2 (thirdLine c)).rep j =
      (b.1.2 (thirdLine c)).rep (otherIndex c) * thirdVec c y j) := by
  set p := b.1.1.rep with hpdef
  have hp : p ≠ 0 := b.1.1.rep_nonzero
  set q := (b.1.2 (thirdLine c)).rep with hqdef
  have E3 : p (thirdLine c + 1) * q 1 = p (thirdLine c + 2) * q 0 := b.2 (thirdLine c)
  fin_cases c
  · -- the chart 0
    have e0 : p 0 * y 0 = p 1 := by simpa [chartLine, otherIndex] using E 0
    have e1 : p 2 * y 1 = p 0 := by simpa [chartLine, otherIndex] using E 1
    have e3 : p 1 * q 1 = p 2 * q 0 := by simpa [thirdLine] using E3
    have hpk : p 2 ≠ 0 := by
      intro h0
      have h0' : p 0 = 0 := by rw [← e1, h0, zero_mul]
      have h1' : p 1 = 0 := by rw [← e0, h0', zero_mul]
      apply hp
      funext j
      fin_cases j
      all_goals assumption
    have hq : q 0 = q 1 * (y 0 * y 1) := by
      have h : p 2 * (q 0 - q 1 * (y 0 * y 1)) = 0 := by linear_combination -e3 + q 1 * (-e0 - y 0 * e1)
      have := (mul_eq_zero.mp h).resolve_left hpk
      linear_combination this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · show p 0 = p 2 * (y 1)
        linear_combination -e1
      · show p 1 = p 2 * (y 0 * y 1)
        linear_combination -e0 - y 0 * e1
      · show p 2 = p 2 * (1)
        ring
    · fin_cases j
      · show q 0 = q 1 * (y 0 * y 1)
        exact hq
      · show q 1 = q 1 * 1
        ring
  · -- the chart 1
    have e0 : p 2 = p 0 * y 0 := by simpa [chartLine, otherIndex] using E 0
    have e1 : p 1 = p 2 * y 1 := by simpa [chartLine, otherIndex] using E 1
    have e3 : p 0 * q 1 = p 1 * q 0 := by simpa [thirdLine] using E3
    have hpk : p 0 ≠ 0 := by
      intro h0
      have h2' : p 2 = 0 := by rw [e0, h0, zero_mul]
      have h1' : p 1 = 0 := by rw [e1, h2', zero_mul]
      apply hp
      funext j
      fin_cases j
      all_goals assumption
    have hq : q 1 = q 0 * (y 0 * y 1) := by
      have h : p 0 * (q 1 - q 0 * (y 0 * y 1)) = 0 := by linear_combination e3 + q 0 * (e1 + y 1 * e0)
      have := (mul_eq_zero.mp h).resolve_left hpk
      linear_combination this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · show p 0 = p 0 * (1)
        ring
      · show p 1 = p 0 * (y 0 * y 1)
        linear_combination e1 + y 1 * e0
      · show p 2 = p 0 * (y 0)
        linear_combination e0
    · fin_cases j
      · show q 0 = q 0 * 1
        ring
      · show q 1 = q 0 * (y 0 * y 1)
        exact hq
  · -- the chart 2
    have e0 : p 0 * y 0 = p 1 := by simpa [chartLine, otherIndex] using E 0
    have e1 : p 1 * y 1 = p 2 := by simpa [chartLine, otherIndex] using E 1
    have e3 : p 2 * q 1 = p 0 * q 0 := by simpa [thirdLine] using E3
    have hpk : p 0 ≠ 0 := by
      intro h0
      have h1' : p 1 = 0 := by rw [← e0, h0, zero_mul]
      have h2' : p 2 = 0 := by rw [← e1, h1', zero_mul]
      apply hp
      funext j
      fin_cases j
      all_goals assumption
    have hq : q 0 = q 1 * (y 0 * y 1) := by
      have h : p 0 * (q 0 - q 1 * (y 0 * y 1)) = 0 := by linear_combination -e3 + q 1 * (-e1 - y 1 * e0)
      have := (mul_eq_zero.mp h).resolve_left hpk
      linear_combination this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · show p 0 = p 0 * (1)
        ring
      · show p 1 = p 0 * (y 0)
        linear_combination -e0
      · show p 2 = p 0 * (y 0 * y 1)
        linear_combination -e1 - y 1 * e0
    · fin_cases j
      · show q 0 = q 1 * (y 0 * y 1)
        exact hq
      · show q 1 = q 1 * 1
        ring
  · -- the chart 3
    have e0 : p 2 = p 0 * y 0 := by simpa [chartLine, otherIndex] using E 0
    have e1 : p 0 = p 1 * y 1 := by simpa [chartLine, otherIndex] using E 1
    have e3 : p 1 * q 1 = p 2 * q 0 := by simpa [thirdLine] using E3
    have hpk : p 1 ≠ 0 := by
      intro h0
      have h0' : p 0 = 0 := by rw [e1, h0, zero_mul]
      have h2' : p 2 = 0 := by rw [e0, h0', zero_mul]
      apply hp
      funext j
      fin_cases j
      all_goals assumption
    have hq : q 1 = q 0 * (y 0 * y 1) := by
      have h : p 1 * (q 1 - q 0 * (y 0 * y 1)) = 0 := by linear_combination e3 + q 0 * (e0 + y 0 * e1)
      have := (mul_eq_zero.mp h).resolve_left hpk
      linear_combination this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · show p 0 = p 1 * (y 1)
        linear_combination e1
      · show p 1 = p 1 * (1)
        ring
      · show p 2 = p 1 * (y 0 * y 1)
        linear_combination e0 + y 0 * e1
    · fin_cases j
      · show q 0 = q 0 * 1
        ring
      · show q 1 = q 0 * (y 0 * y 1)
        exact hq
  · -- the chart 4
    have e0 : p 1 * y 0 = p 2 := by simpa [chartLine, otherIndex] using E 0
    have e1 : p 2 * y 1 = p 0 := by simpa [chartLine, otherIndex] using E 1
    have e3 : p 0 * q 1 = p 1 * q 0 := by simpa [thirdLine] using E3
    have hpk : p 1 ≠ 0 := by
      intro h0
      have h2' : p 2 = 0 := by rw [← e0, h0, zero_mul]
      have h0' : p 0 = 0 := by rw [← e1, h2', zero_mul]
      apply hp
      funext j
      fin_cases j
      all_goals assumption
    have hq : q 0 = q 1 * (y 0 * y 1) := by
      have h : p 1 * (q 0 - q 1 * (y 0 * y 1)) = 0 := by linear_combination -e3 + q 1 * (-e1 - y 1 * e0)
      have := (mul_eq_zero.mp h).resolve_left hpk
      linear_combination this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · show p 0 = p 1 * (y 0 * y 1)
        linear_combination -e1 - y 1 * e0
      · show p 1 = p 1 * (1)
        ring
      · show p 2 = p 1 * (y 0)
        linear_combination -e0
    · fin_cases j
      · show q 0 = q 1 * (y 0 * y 1)
        exact hq
      · show q 1 = q 1 * 1
        ring
  · -- the chart 5
    have e0 : p 1 = p 2 * y 0 := by simpa [chartLine, otherIndex] using E 0
    have e1 : p 0 = p 1 * y 1 := by simpa [chartLine, otherIndex] using E 1
    have e3 : p 2 * q 1 = p 0 * q 0 := by simpa [thirdLine] using E3
    have hpk : p 2 ≠ 0 := by
      intro h0
      have h1' : p 1 = 0 := by rw [e0, h0, zero_mul]
      have h0' : p 0 = 0 := by rw [e1, h1', zero_mul]
      apply hp
      funext j
      fin_cases j
      all_goals assumption
    have hq : q 1 = q 0 * (y 0 * y 1) := by
      have h : p 2 * (q 1 - q 0 * (y 0 * y 1)) = 0 := by linear_combination e3 + q 0 * (e1 + y 1 * e0)
      have := (mul_eq_zero.mp h).resolve_left hpk
      linear_combination this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · show p 0 = p 2 * (y 0 * y 1)
        linear_combination e1 + y 1 * e0
      · show p 1 = p 2 * (y 0)
        linear_combination e0
      · show p 2 = p 2 * (1)
        ring
    · fin_cases j
      · show q 0 = q 0 * 1
        ring
      · show q 1 = q 0 * (y 0 * y 1)
        exact hq

/-- Over the `c`-th region, the divisor maps onto the blowup through the face chart. -/
theorem blowupMap_facePoint_blowupCoords (c : Fin 6) (b : BlowupThree) (hb : b ∈ blowupRegion c) :
    blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) (blowupCoords c b)) = b := by
  set y := blowupCoords c b
  have hl : ∀ k, b.1.2 (chartLine c k) = (lineChart c).symm (y k) :=
    fun k => ((lineChart c).left_inv (hb k)).symm
  have E : ∀ k, b.1.1.rep (chartLine c k + 1) *
      (fun j => if j = otherIndex c then y k else 1 : Fin 2 → ℂ) 1 =
      b.1.1.rep (chartLine c k + 2) * (fun j => if j = otherIndex c then y k else 1 : Fin 2 → ℂ) 0 :=
    fun k => blowup_eq_of_line b _ _ ((hl k).trans (lineChart_symm_apply c (y k)))
  obtain ⟨hP, hT⟩ := blowupRegion_algebra c b y E
  refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
  · rw [blowupMap_facePoint_P]
    conv_rhs => rw [← projMk_rep b.1.1]
    exact (projMk_eq_of_eq_smul _ _ _ hP).symm
  · have hcover : i = chartLine c 0 ∨ i = chartLine c 1 ∨ i = thirdLine c := by
      fin_cases c <;> fin_cases i <;> simp [chartLine, thirdLine]
    rcases hcover with rfl | rfl | rfl
    · exact (blowupMap_facePoint_line c 0 y).trans (hl 0).symm
    · exact (blowupMap_facePoint_line c 1 y).trans (hl 1).symm
    · rw [blowupMap_facePoint_third]
      conv_rhs => rw [← projMk_rep (b.1.2 (thirdLine c))]
      exact (projMk_eq_of_eq_smul _ _ _ hT).symm

/-- The chosen region of a point of the blowup. -/
def blowupRegionIndex (b : BlowupThree) : Fin 6 := (exists_blowupRegion b).choose

theorem mem_blowupRegionIndex (b : BlowupThree) : b ∈ blowupRegion (blowupRegionIndex b) :=
  (exists_blowupRegion b).choose_spec

/-- The inverse of the blowup map: the face point of the chosen region. -/
def blowupInv (b : BlowupThree) : S :=
  facePoint (chartCone (blowupRegionIndex b)) (chartPos (blowupRegionIndex b))
    (chartPos_spec _) (blowupCoords (blowupRegionIndex b) b)

theorem blowupMap_blowupInv (b : BlowupThree) : blowupMap (blowupInv b) = b :=
  blowupMap_facePoint_blowupCoords _ b (mem_blowupRegionIndex b)

theorem blowupInv_blowupMap (s : S) : blowupInv (blowupMap s) = s := by
  obtain ⟨y, hy⟩ := mem_range_facePoint_of_blowupRegion s _ (mem_blowupRegionIndex (blowupMap s))
  unfold blowupInv
  have : blowupCoords (blowupRegionIndex (blowupMap s)) (blowupMap s) = y := by
    conv_lhs => arg 2; rw [← hy]
    exact blowupCoords_blowupMap_facePoint _ y
  rw [this, hy]

theorem blowupMap_injective : Function.Injective blowupMap :=
  Function.LeftInverse.injective blowupInv_blowupMap

/-- On every region the inverse of the blowup map is the face chart of the region. -/
theorem blowupInv_eq_of_mem (c : Fin 6) (b : BlowupThree) (hb : b ∈ blowupRegion c) :
    blowupInv b = facePoint (chartCone c) (chartPos c) (chartPos_spec c) (blowupCoords c b) :=
  blowupMap_injective (by rw [blowupMap_blowupInv, blowupMap_facePoint_blowupCoords c b hb])

theorem continuous_blowupInv [ModelHypotheses] : Continuous blowupInv := by
  refine continuous_iff_continuousAt.mpr fun b₀ => ?_
  set c := blowupRegionIndex b₀
  have hb₀ := mem_blowupRegionIndex b₀
  have heq : blowupInv =ᶠ[𝓝 b₀] fun b =>
      facePoint (chartCone c) (chartPos c) (chartPos_spec c) (blowupCoords c b) := by
    filter_upwards [(isOpen_blowupRegion c).mem_nhds hb₀] with b hb
    exact blowupInv_eq_of_mem c b hb
  refine ContinuousAt.congr ?_ heq.symm
  exact (continuous_facePoint _ _ _).continuousAt.comp
    ((continuousOn_blowupCoords c).continuousAt ((isOpen_blowupRegion c).mem_nhds hb₀))

def surfaceBlowupHomeo [ModelHypotheses] : S ≃ₜ BlowupThree where
  toFun := blowupMap
  invFun := blowupInv
  left_inv := blowupInv_blowupMap
  right_inv := blowupMap_blowupInv
  continuous_toFun := continuous_blowupMap
  continuous_invFun := continuous_blowupInv

theorem surfaceBlowupHomeo_apply [ModelHypotheses] (s : S) : surfaceBlowupHomeo s = blowupMap s := rfl

/-- The surface character of a point of the divisor is the character of any chart point. -/
theorem surfaceCharacter_chart (m : N) (σ : Tri) (x : C3) :
    surfaceCharacter m (chart σ x) = charValue (σ,x) m := rfl

theorem surfaceBlowupHomeo_torus [ModelHypotheses] (s : S)
  (hs : zeroRaySet s.1 = {![0,0,1]}) :
  (surfaceBlowupHomeo s).1.1 = Projectivization.mk ℂ
    ![surfaceCharacter ![1,1,0] s.1,surfaceCharacter ![1,0,0] s.1,1] (by
      intro h; have := congrFun h 2; simp at this) := by
  rw [surfaceBlowupHomeo_apply]
  show projCharMap _ blowdownChar_admissible s = _
  have hmin : IsMinIndex blowdownChar (zeroRays (Quotient.out s.1)) 2 := by
    rw [zeroRays_out, hs]
    rintro v rfl j
    fin_cases j <;> decide
  rw [projCharMap_eq _ s _ (chart_out _) hmin]
  congr 1
  conv_rhs => rw [← chart_out s.1]
  funext j
  fin_cases j <;> simp [projChar, blowdownChar, surfaceCharacter_chart, charValue_zero]

/-! ### The boundary curves -/

/-- The affine vector `[z : 1]` or `[1 : z]` of the `c`-th chart. -/
def lineW (c : Fin 6) (z : ℂ) : Fin 2 → ℂ := fun j => if j = otherIndex c then z else 1

theorem lineW_ne_zero (c : Fin 6) (z : ℂ) : lineW c z ≠ 0 := by
  intro h; have := congrFun h (sideIndex c); fin_cases c <;> simp [lineW, sideIndex, otherIndex] at this

/-- All three exceptional coordinates of a face point of the `c`-th chart. -/
def fullLineVec (c : Fin 6) (y : C2) (i : Fin 3) : Fin 2 → ℂ :=
  if i = chartLine c 0 then lineW c (y 0) else if i = chartLine c 1 then lineW c (y 1) else thirdVec c y

theorem fullLineVec_ne_zero (c : Fin 6) (y : C2) (i : Fin 3) : fullLineVec c y i ≠ 0 := by
  unfold fullLineVec
  split_ifs
  · exact lineW_ne_zero c _
  · exact lineW_ne_zero c _
  · exact thirdVec_ne_zero c y

theorem blowupMap_facePoint_lines (c : Fin 6) (y : C2) (i : Fin 3) :
    (blowupMap (facePoint (chartCone c) (chartPos c) (chartPos_spec c) y)).1.2 i =
      Projectivization.mk ℂ (fullLineVec c y i) (fullLineVec_ne_zero c y i) := by
  have hcover : i = chartLine c 0 ∨ i = chartLine c 1 ∨ i = thirdLine c := by
    fin_cases c <;> fin_cases i <;> simp [chartLine, thirdLine]
  have h01 : chartLine c 0 ≠ chartLine c 1 := by fin_cases c <;> decide
  have h0t : thirdLine c ≠ chartLine c 0 := by fin_cases c <;> decide
  have h1t : thirdLine c ≠ chartLine c 1 := by fin_cases c <;> decide
  rcases hcover with rfl | rfl | rfl
  · rw [blowupMap_facePoint_line, lineChart_symm_apply]
    congr 1
    simp only [fullLineVec]
    rfl
  · rw [blowupMap_facePoint_line, lineChart_symm_apply]
    congr 1
    simp only [fullLineVec, if_neg h01.symm]
    rfl
  · rw [blowupMap_facePoint_third]
    congr 1
    simp [fullLineVec, h0t, h1t]

/-- Two face points are equal when their blowdown and exceptional coordinates agree. -/
theorem facePoint_eq_of_coords (c c' : Fin 6) (y y' : C2)
    (hP : Projectivization.mk ℂ (blowdownVec c y) (blowdownVec_ne_zero c y) =
      Projectivization.mk ℂ (blowdownVec c' y') (blowdownVec_ne_zero c' y'))
    (hl : ∀ i, Projectivization.mk ℂ (fullLineVec c y i) (fullLineVec_ne_zero c y i) =
      Projectivization.mk ℂ (fullLineVec c' y' i) (fullLineVec_ne_zero c' y' i)) :
    facePoint (chartCone c) (chartPos c) (chartPos_spec c) y =
      facePoint (chartCone c') (chartPos c') (chartPos_spec c') y' := by
  refine blowupMap_injective (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))
  · rw [blowupMap_facePoint_P, blowupMap_facePoint_P]
    exact hP
  · rw [blowupMap_facePoint_lines, blowupMap_facePoint_lines]
    exact hl i

/-- The chart of the `k`-th boundary curve containing `[z : 1]`. -/
def curveNorth : Fin 6 → Fin 6 := ![5,1,1,3,3,5]

/-- The chart of the `k`-th boundary curve containing `[1 : w]`. -/
def curveSouth : Fin 6 → Fin 6 := ![0,0,2,2,4,4]

/-- The position of the nonvanishing face coordinate along the curve in the north chart. -/
def curveNorthPos : Fin 6 → Fin 2 := ![1,0,1,1,0,0]

/-- The position of the nonvanishing face coordinate along the curve in the south chart. -/
def curveSouthPos : Fin 6 → Fin 2 := ![0,1,1,0,1,0]

/-- The point `[z : 1]` of the `k`-th boundary curve. -/
def curveNorthPt (k : Fin 6) (z : ℂ) : S :=
  facePoint (chartCone (curveNorth k)) (chartPos (curveNorth k)) (chartPos_spec _)
    (fun j => if j = curveNorthPos k then z else 0)

/-- The point `[1 : w]` of the `k`-th boundary curve. -/
def curveSouthPt (k : Fin 6) (w : ℂ) : S :=
  facePoint (chartCone (curveSouth k)) (chartPos (curveSouth k)) (chartPos_spec _)
    (fun j => if j = curveSouthPos k then w else 0)

/-- The two charts of a boundary curve agree on the overlap. -/
theorem curveNorthPt_eq_curveSouthPt (k : Fin 6) (z : ℂ) (hz : z ≠ 0) :
    curveNorthPt k z = curveSouthPt k z⁻¹ := by
  refine facePoint_eq_of_coords _ _ _ _ ?_ fun i => ?_
  · rw [projMk_eq_projMk_iff]
    intro a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [blowdownVec, curveNorth, curveSouth, curveNorthPos, curveSouthPos, hz]
  · rw [projMk_eq_projMk_iff]
    intro a b
    fin_cases k <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [fullLineVec, lineW, thirdVec, chartLine, sideIndex, otherIndex, curveNorth, curveSouth,
        curveNorthPos, curveSouthPos, hz]

/-- The parametrization of the `k`-th boundary curve by the projective line. -/
def curveMap (k : Fin 6) (p : CP 1) : S :=
  if p.rep 1 ≠ 0 then curveNorthPt k (northChart p) else curveSouthPt k (southChart p)

theorem curveMap_north (k : Fin 6) (z : ℂ) : curveMap k (projectiveNorth z) = curveNorthPt k z := by
  have h : (projectiveNorth z).rep 1 ≠ 0 := (mem_range_projectiveNorth _).mp (mem_range_self z)
  rw [curveMap, if_pos h, northChart_projectiveNorth]

theorem curveMap_south (k : Fin 6) (w : ℂ) : curveMap k (projectiveSouth w) = curveSouthPt k w := by
  by_cases hw : w = 0
  · have h : ¬ (projectiveSouth w).rep 1 ≠ 0 := by
      rw [not_not]
      unfold projectiveSouth
      rw [rep_projMk_eq_zero_iff]
      simp [hw]
    rw [curveMap, if_neg h, southChart_projectiveSouth]
  · have hm : projectiveSouth w ∈ northChart.source := by
      rw [northChart_source, mem_range_projectiveNorth]
      unfold projectiveSouth
      rw [Ne, rep_projMk_eq_zero_iff]
      simpa using hw
    have h : (projectiveSouth w).rep 1 ≠ 0 := by
      rwa [northChart_source, mem_range_projectiveNorth] at hm
    rw [curveMap, if_pos h, (northChart_projectiveSouth hm).2,
      curveNorthPt_eq_curveSouthPt k _ (inv_ne_zero hw), inv_inv]

theorem continuous_curveNorthPt (k : Fin 6) : Continuous (curveNorthPt k) :=
  (continuous_facePoint _ _ _).comp (continuous_pi fun j => by
    split_ifs <;> fun_prop)

theorem continuous_curveSouthPt (k : Fin 6) : Continuous (curveSouthPt k) :=
  (continuous_facePoint _ _ _).comp (continuous_pi fun j => by
    split_ifs <;> fun_prop)

/-- Near a point of the north chart the curve map is the north parametrization. -/
theorem curveMap_eventually_north (k : Fin 6) {p : CP 1} (hp : p ∈ northChart.source) :
    curveMap k =ᶠ[𝓝 p] fun q => curveNorthPt k (northChart q) := by
  filter_upwards [northChart.open_source.mem_nhds hp] with q hq
  rw [northChart_source] at hq
  obtain ⟨z, rfl⟩ := hq
  rw [curveMap_north, northChart_projectiveNorth]

/-- Near a point of the south chart the curve map is the south parametrization. -/
theorem curveMap_eventually_south (k : Fin 6) {p : CP 1} (hp : p ∈ southChart.source) :
    curveMap k =ᶠ[𝓝 p] fun q => curveSouthPt k (southChart q) := by
  filter_upwards [southChart.open_source.mem_nhds hp] with q hq
  rw [southChart_source] at hq
  obtain ⟨w, rfl⟩ := hq
  rw [curveMap_south, southChart_projectiveSouth]

theorem continuous_curveMap (k : Fin 6) : Continuous (curveMap k) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rcases mem_range_projectiveNorth_or_south p with hp | hp
  · rw [← northChart_source] at hp
    exact ((continuous_curveNorthPt k).continuousAt.comp (northChart.continuousAt hp)).congr
      (curveMap_eventually_north k hp).symm
  · rw [← southChart_source] at hp
    exact ((continuous_curveSouthPt k).continuousAt.comp (southChart.continuousAt hp)).congr
      (curveMap_eventually_south k hp).symm

/-- The exceptional coordinate restricting to the identity on the `k`-th boundary curve. -/
def freeLine : Fin 6 → Fin 3 := ![2,1,0,2,1,0]

theorem curveMap_freeLine (k : Fin 6) (p : CP 1) :
    (blowupMap (curveMap k p)).1.2 (freeLine k) = p := by
  rcases mem_range_projectiveNorth_or_south p with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · rw [curveMap_north, curveNorthPt, blowupMap_facePoint_lines]
    unfold projectiveNorth
    rw [projMk_eq_projMk_iff]
    intro a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [fullLineVec, lineW, chartLine, otherIndex, curveNorth, curveNorthPos, freeLine]
  · rw [curveMap_south, curveSouthPt, blowupMap_facePoint_lines]
    unfold projectiveSouth
    rw [projMk_eq_projMk_iff]
    intro a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [fullLineVec, lineW, chartLine, otherIndex, curveSouth, curveSouthPos, freeLine]

theorem curveMap_injective (k : Fin 6) : Function.Injective (curveMap k) := by
  intro p p' h
  rw [← curveMap_freeLine k p, ← curveMap_freeLine k p', h]

theorem curveNorthPt_mem (k : Fin 6) (z : ℂ) : curveNorthPt k z ∈ boundaryCurve k := by
  show ![boundaryRay k 0, boundaryRay k 1, 1] ∈ zeroRays (_, _)
  fin_cases k <;> simp [zeroRays, Fin.exists_fin_succ, ray, chartCone, chartPos, curveNorth,
    curveNorthPos, boundaryRay, insertNth_one_eq, insertNth_two_eq]

theorem curveSouthPt_mem (k : Fin 6) (w : ℂ) : curveSouthPt k w ∈ boundaryCurve k := by
  show ![boundaryRay k 0, boundaryRay k 1, 1] ∈ zeroRays (_, _)
  fin_cases k <;> simp [zeroRays, Fin.exists_fin_succ, ray, chartCone, chartPos, curveSouth,
    curveSouthPos, boundaryRay, insertNth_one_eq, insertNth_two_eq]

/-- The only cones containing the `k`-th boundary ray are the two charts of the `k`-th curve. -/
theorem chartCone_ray_eq_boundary (k c : Fin 6) (l : Fin 3)
    (h : ray (chartCone c) l = ![boundaryRay k 0, boundaryRay k 1, 1]) :
    (c = curveNorth k ∧ l = ![1,1,0,0,2,2] k) ∨ (c = curveSouth k ∧ l = ![2,0,0,1,1,2] k) := by
  revert h
  fin_cases k <;> fin_cases c <;> fin_cases l <;> decide

/-- A face point on the `k`-th boundary curve is in the range of the curve map. -/
theorem facePoint_mem_range_curveMap (k c : Fin 6) (y : C2)
    (h : ![boundaryRay k 0, boundaryRay k 1, 1] ∈
      zeroRays (chartCone c, Fin.insertNth (chartPos c) 0 y)) :
    ∃ p, curveMap k p = facePoint (chartCone c) (chartPos c) (chartPos_spec c) y := by
  obtain ⟨l, hl0, hl⟩ := h
  rcases chartCone_ray_eq_boundary k c l hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨projectiveNorth (y (curveNorthPos k)), ?_⟩
    rw [curveMap_north, curveNorthPt]
    congr 1
    funext j
    fin_cases k <;> fin_cases j <;>
      simp [curveNorth, curveNorthPos, chartPos, insertNth_one_eq, insertNth_two_eq] at hl0 ⊢ <;>
      first | rfl | exact hl0.symm
  · refine ⟨projectiveSouth (y (curveSouthPos k)), ?_⟩
    rw [curveMap_south, curveSouthPt]
    congr 1
    funext j
    fin_cases k <;> fin_cases j <;>
      simp [curveSouth, curveSouthPos, chartPos, insertNth_one_eq, insertNth_two_eq] at hl0 ⊢ <;>
      first | rfl | exact hl0.symm

theorem range_curveMap (k : Fin 6) : range (curveMap k) = boundaryCurve k := by
  ext s
  constructor
  · rintro ⟨p, rfl⟩
    rcases mem_range_projectiveNorth_or_south p with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · rw [curveMap_north]; exact curveNorthPt_mem k z
    · rw [curveMap_south]; exact curveSouthPt_mem k w
  · intro hs
    have hs' := (blowupInv_blowupMap s).symm
    unfold blowupInv at hs'
    rw [hs'] at hs ⊢
    exact facePoint_mem_range_curveMap k _ _ hs

theorem isClosedEmbedding_curveMap [ModelHypotheses] (k : Fin 6) : IsClosedEmbedding (curveMap k) :=
  (continuous_curveMap k).isClosedEmbedding (curveMap_injective k)

def boundaryParam [ModelHypotheses] (k : Fin 6) : CP 1 ≃ₜ boundaryCurve k :=
  (isClosedEmbedding_curveMap k).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_curveMap k))

theorem boundaryParam_val [ModelHypotheses] (k : Fin 6) (p : CP 1) :
    (boundaryParam k p).1 = curveMap k p := rfl

set_option linter.unusedVariables false in
theorem boundaryParam_character [ModelHypotheses] (k : Fin 6) (z : ℂ) (hz : z≠0) :
  surfaceCharacter (boundaryCharacter k)
    (boundaryParam k (Projectivization.mk ℂ ![z,1] (by
      intro h; have := congrFun h 1; simp at this))).1.1 = z := by
  rw [boundaryParam_val]
  have : (Projectivization.mk ℂ ![z,1] (by intro h; have := congrFun h 1; simp at this) : CP 1) =
      projectiveNorth z := rfl
  rw [this, curveMap_north]
  show charValue _ _ = z
  fin_cases k <;> simp [charValue, pair, ray, Fin.prod_univ_three, Fin.sum_univ_three,
    insertNth_one_eq, insertNth_two_eq, cons_zero_two, boundaryCharacter, chartCone, chartPos,
    curveNorth, curveNorthPos]

def lineParam [ModelHypotheses] : C(CP 1,S) := (surfaceBlowupHomeo.symm : C(BlowupThree,S)).comp genericLineBlowup
def lineClass [ModelHypotheses] : H S 2 := Hmap lineParam 2 projectiveLineClass
def boundaryFundamentalClass [ModelHypotheses] (k : Fin 6) : H S 2 :=
  Hmap (⟨fun z => (boundaryParam k z).1,by fun_prop⟩ : C(CP 1,S)) 2 projectiveLineClass
def surfaceGenerator [ModelHypotheses] : Fin 4 → H S 2 :=
  ![lineClass,boundaryFundamentalClass 0,boundaryFundamentalClass 2,boundaryFundamentalClass 4]

def boundaryCurveMap [ModelHypotheses] (k : Fin 6) : C(CP 1,S) := ⟨fun z => (boundaryParam k z).1,by fun_prop⟩

theorem boundaryCurveMap_apply [ModelHypotheses] (k : Fin 6) (p : CP 1) :
    boundaryCurveMap k p = curveMap k p := rfl

/-! ### Holomorphic maps -/

/-- The class of an analytic nonvanishing vector-valued function is holomorphic into `ℙ¹`. -/
theorem contMDiffAt_projMk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → Fin 2 → ℂ} {x₀ : E} (hV : AnalyticAt ℂ V x₀) (h : ∀ x, V x ≠ 0) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ω (fun x => (Projectivization.mk ℂ (V x) (h x) : CP 1)) x₀ := by
  have hV0 : AnalyticAt ℂ (fun x => V x 0) x₀ := (analyticAt_pi_iff.mp hV) 0
  have hV1 : AnalyticAt ℂ (fun x => V x 1) x₀ := (analyticAt_pi_iff.mp hV) 1
  by_cases h1 : V x₀ 1 ≠ 0
  · have hev : (fun x => (Projectivization.mk ℂ (V x) (h x) : CP 1)) =ᶠ[𝓝 x₀]
        fun x => projectiveNorth (V x 0 / V x 1) := by
      filter_upwards [hV1.continuousAt.eventually_ne h1] with x hx
      exact (projMk_eq_projectiveNorth_iff (h x) _).mpr ⟨hx, rfl⟩
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact projectiveLineCharts_standard.1.contMDiffAt.comp x₀ ((hV0.div hV1 h1).contDiffAt.contMDiffAt)
  · have h0 : V x₀ 0 ≠ 0 := by
      intro h0
      apply h x₀
      funext j
      fin_cases j
      · exact h0
      · exact not_not.mp h1
    have hev : (fun x => (Projectivization.mk ℂ (V x) (h x) : CP 1)) =ᶠ[𝓝 x₀]
        fun x => projectiveSouth (V x 1 / V x 0) := by
      filter_upwards [hV0.continuousAt.eventually_ne h0] with x hx
      exact (projMk_eq_projectiveSouth_iff (h x) _).mpr ⟨hx, rfl⟩
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact projectiveLineCharts_standard.2.2.1.contMDiffAt.comp x₀
      ((hV1.div hV0 h0).contDiffAt.contMDiffAt)

/-- A map out of the projective line is holomorphic when it is holomorphic in both affine charts. -/
theorem contMDiff_of_projectiveCharts {M : Type} [TopologicalSpace M] {H : Type}
    [TopologicalSpace H] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : ModelWithCorners ℂ E H} [ChartedSpace H M] {f : CP 1 → M}
    (hN : ContMDiff 𝓘(ℂ,ℂ) I ω (f ∘ projectiveNorth)) (hS : ContMDiff 𝓘(ℂ,ℂ) I ω (f ∘ projectiveSouth)) :
    ContMDiff 𝓘(ℂ,ℂ) I ω f := by
  intro p
  have hNa : northChart ∈ atlas ℂ (CP 1) := Or.inl rfl
  have hSa : southChart ∈ atlas ℂ (CP 1) := Or.inr rfl
  rcases mem_range_projectiveNorth_or_south p with hp | hp
  · rw [← northChart_source] at hp
    have hev : f =ᶠ[𝓝 p] (f ∘ projectiveNorth) ∘ northChart := by
      filter_upwards [northChart.open_source.mem_nhds hp] with q hq
      rw [northChart_source] at hq
      obtain ⟨z, rfl⟩ := hq
      simp [northChart_projectiveNorth]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (hN _).comp p ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (n := ω) hNa)).contMDiffAt (northChart.open_source.mem_nhds hp))
  · rw [← southChart_source] at hp
    have hev : f =ᶠ[𝓝 p] (f ∘ projectiveSouth) ∘ southChart := by
      filter_upwards [southChart.open_source.mem_nhds hp] with q hq
      rw [southChart_source] at hq
      obtain ⟨z, rfl⟩ := hq
      simp [southChart_projectiveSouth]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (hS _).comp p ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (n := ω) hSa)).contMDiffAt (southChart.open_source.mem_nhds hp))

/-- A face chart parametrization is holomorphic. -/
theorem contMDiff_facePoint [ModelHypotheses] (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1]) :
    ContMDiff 𝓘(ℂ,C2) 𝓘(ℂ,C2) ω (facePoint σ i hi) := by
  have := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ,C2)) (n := ω)
    (IsManifold.subset_maximalAtlas (surfaceMonomialChart_atlas σ i hi))
  rw [surfaceMonomialChart_target, contMDiffOn_univ] at this
  have heq : facePoint σ i hi = (surfaceMonomialChart σ i hi).symm :=
    funext fun y => (surfaceMonomialChart_symm_apply σ i hi y).symm
  rw [heq]
  exact this

/-- A projective character map into `ℙ¹` is holomorphic. -/
theorem contMDiff_projCharMap [ModelHypotheses] {A : Fin 2 → N} (hA : SurfaceAdmissible A) :
    ContMDiff 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) ω (projCharMap A hA) := by
  intro s₀
  obtain ⟨⟨σ, i⟩, hi, hs₀⟩ := exists_facePoint s₀
  obtain ⟨κ, hκ⟩ := hA σ i hi
  have hsrc : s₀ ∈ (surfaceMonomialChart σ i hi).source := by
    rw [surfaceMonomialChart_source]; exact hs₀
  have heq : projCharMap A hA =ᶠ[𝓝 s₀] fun s => (Projectivization.mk ℂ
      (projChar A κ (σ, Fin.insertNth i 0 (surfaceMonomialChart σ i hi s))) (projChar_ne_zero _ _ _) : CP 1) := by
    filter_upwards [(surfaceMonomialChart σ i hi).open_source.mem_nhds hsrc] with s hs
    rw [surfaceMonomialChart_source] at hs
    obtain ⟨y, rfl⟩ := hs
    rw [surfaceMonomialChart_facePoint, projCharMap_facePoint hA σ i hi hκ]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hG : ContMDiffAt 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) ω (fun y : C2 => (Projectivization.mk ℂ
      (projChar A κ (σ, Fin.insertNth i 0 y)) (projChar_ne_zero _ _ _) : CP 1))
      (surfaceMonomialChart σ i hi s₀) :=
    contMDiffAt_projMk ((analyticAt_projChar A σ hκ _).comp (analyticAt_insertNth_zero i _)) _
  exact hG.comp s₀ ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ω)
    (surfaceMonomialChart_atlas σ i hi))).contMDiffAt
    ((surfaceMonomialChart σ i hi).open_source.mem_nhds hsrc))

def HolomorphicEmbedding [ModelHypotheses] (c : C(CP 1,S)) : Prop :=
  ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω c ∧ IsClosedEmbedding c ∧
  ∀ p, Function.Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) c p)

/-- A holomorphic map of the projective line with a holomorphic left inverse is a holomorphic
embedding. -/
theorem holomorphicEmbedding_of_leftInverse [ModelHypotheses] (c : C(CP 1,S))
    (hc : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω c) (g : S → CP 1) (hg : ContMDiff 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) ω g)
    (hgc : ∀ p, g (c p) = p) : HolomorphicEmbedding c := by
  have hinj : Function.Injective c := Function.LeftInverse.injective hgc
  refine ⟨hc, c.continuous.isClosedEmbedding hinj, fun p => ?_⟩
  have hcomp : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (g ∘ c) p =
      (mfderiv 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) g (c p)).comp (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) c p) :=
    mfderiv_comp p (hg.mdifferentiableAt (by decide)) (hc.mdifferentiableAt (by decide))
  have hid : g ∘ c = id := funext hgc
  rw [hid, mfderiv_id] at hcomp
  intro v w hvw
  have := congrArg (mfderiv 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) g (c p)) hvw
  have hv := congrArg (fun L => L v) hcomp
  have hw := congrArg (fun L => L w) hcomp
  simp only [ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw]
  exact this

theorem contMDiff_curveNorthPt [ModelHypotheses] (k : Fin 6) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω (curveNorthPt k) := by
  refine (contMDiff_facePoint _ _ _).comp (ContDiff.contMDiff ?_)
  refine contDiff_pi.mpr fun j => ?_
  split_ifs
  · exact contDiff_id
  · exact contDiff_const

theorem contMDiff_curveSouthPt [ModelHypotheses] (k : Fin 6) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω (curveSouthPt k) := by
  refine (contMDiff_facePoint _ _ _).comp (ContDiff.contMDiff ?_)
  refine contDiff_pi.mpr fun j => ?_
  split_ifs
  · exact contDiff_id
  · exact contDiff_const

theorem contMDiff_curveMap [ModelHypotheses] (k : Fin 6) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω (curveMap k) := by
  refine contMDiff_of_projectiveCharts ?_ ?_
  · have : curveMap k ∘ projectiveNorth = curveNorthPt k := funext (curveMap_north k)
    rw [this]; exact contMDiff_curveNorthPt k
  · have : curveMap k ∘ projectiveSouth = curveSouthPt k := funext (curveMap_south k)
    rw [this]; exact contMDiff_curveSouthPt k

theorem boundaryCurve_holomorphic [ModelHypotheses] (k : Fin 6) : HolomorphicEmbedding (boundaryCurveMap k) := by
  refine holomorphicEmbedding_of_leftInverse _ ?_ (projCharMap _ (blowupChar_admissible (freeLine k)))
    (contMDiff_projCharMap _) fun p => ?_
  · exact contMDiff_curveMap k
  · exact curveMap_freeLine k p

/-- The coordinate pair `(p_{a+1}, p_{a+2})` of the line vector. -/
def linePairVec (v : Fin 2 → ℂ) (a : Fin 3) : Fin 2 → ℂ := ![lineVector v (a+1),lineVector v (a+2)]

theorem linePairVec_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) (a : Fin 3) : linePairVec v a ≠ 0 :=
  linePair_ne_zero hv a

theorem genericLineBlowup_line {v : Fin 2 → ℂ} (hv : v ≠ 0) (a : Fin 3) :
    (genericLineBlowup (Projectivization.mk ℂ v hv)).1.2 a =
      Projectivization.mk ℂ (linePairVec v a) (linePairVec_ne_zero hv a) :=
  projMk_pair_rep' _ _ (genericLinePoint_mk hv) _ _ _ _

/-- An affine chart of the projective line on the class of a vector. -/
theorem lineChart_projMk (c : Fin 6) {W : Fin 2 → ℂ} (hW : W ≠ 0) (h : W (sideIndex c) ≠ 0) :
    lineChart c (Projectivization.mk ℂ W hW) = W (otherIndex c) / W (sideIndex c) := by
  unfold lineChart sideIndex otherIndex at *
  split_ifs at * with hc
  · rw [(projMk_eq_projectiveNorth_iff hW _).mpr ⟨h, rfl⟩, northChart_projectiveNorth]
  · rw [(projMk_eq_projectiveSouth_iff hW _).mpr ⟨h, rfl⟩, southChart_projectiveSouth]

/-- The generic line, read in an affine chart of the projective line, is holomorphic. -/
theorem contMDiffAt_lineParam_chart [ModelHypotheses] {v : ℂ → Fin 2 → ℂ} (hv : ContDiff ℂ ω v)
    (hv0 : ∀ z, v z ≠ 0) (z₀ : ℂ) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω
      (fun z => blowupInv (genericLineBlowup (Projectivization.mk ℂ (v z) (hv0 z)))) z₀ := by
  set b := fun z => genericLineBlowup (Projectivization.mk ℂ (v z) (hv0 z))
  have hb : Continuous b := genericLineBlowup.continuous.comp (continuous_projMk hv.continuous _)
  set c := blowupRegionIndex (b z₀)
  have hreg : ∀ᶠ z in 𝓝 z₀, b z ∈ blowupRegion c :=
    hb.continuousAt.preimage_mem_nhds ((isOpen_blowupRegion c).mem_nhds (mem_blowupRegionIndex _))
  let W : ℂ → Fin 2 → Fin 2 → ℂ := fun z k => linePairVec (v z) (chartLine c k)
  have hWne : ∀ z k, W z k ≠ 0 := fun z k => linePairVec_ne_zero (hv0 z) _
  have hWline : ∀ z k, (b z).1.2 (chartLine c k) = Projectivization.mk ℂ (W z k) (hWne z k) :=
    fun z k => genericLineBlowup_line (hv0 z) _
  have hside : ∀ z, b z ∈ blowupRegion c → ∀ k, W z k (sideIndex c) ≠ 0 := by
    intro z hz k
    have := hz k
    rw [mem_lineChart_source, hWline, Ne, rep_projMk_eq_zero_iff] at this
    exact this
  let G : ℂ → C2 := fun z k => W z k (otherIndex c) / W z k (sideIndex c)
  have hev : (fun z => blowupInv (b z)) =ᶠ[𝓝 z₀]
      fun z => facePoint (chartCone c) (chartPos c) (chartPos_spec c) (G z) := by
    filter_upwards [hreg] with z hz
    rw [blowupInv_eq_of_mem c _ hz]
    congr 1
    funext k
    unfold blowupCoords
    rw [hWline, lineChart_projMk c _ (hside z hz k)]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine (contMDiff_facePoint _ _ _).contMDiffAt.comp z₀ (ContDiffAt.contMDiffAt ?_)
  refine contDiffAt_pi.mpr fun k => ?_
  have hv0' : ContDiff ℂ ω fun z => v z 0 := contDiff_pi.mp hv 0
  have hv1' : ContDiff ℂ ω fun z => v z 1 := contDiff_pi.mp hv 1
  have hpair : ∀ a : Fin 3, ContDiff ℂ ω fun z => linePairVec (v z) a := by
    intro a
    refine contDiff_pi.mpr fun j => ?_
    fin_cases a <;> fin_cases j <;> simp [linePairVec, lineVector] <;>
      first | exact hv0' | exact hv1' | exact hv0'.neg.sub hv1'
  have hWc : ContDiff ℂ ω fun z => W z k := hpair (chartLine c k)
  exact ((contDiff_pi.mp hWc) _).contDiffAt.div ((contDiff_pi.mp hWc) _).contDiffAt
    (hside z₀ (mem_blowupRegionIndex _) k)

theorem contMDiff_lineParam [ModelHypotheses] : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) ω lineParam := by
  refine contMDiff_of_projectiveCharts (fun z₀ => ?_) (fun z₀ => ?_)
  · have := contMDiffAt_lineParam_chart (v := fun z => ![z,1])
      (contDiff_pi.mpr fun j => by fin_cases j <;> simp <;> fun_prop)
      (fun z h => by have := congrFun h 1; simp at this) z₀
    exact this
  · have := contMDiffAt_lineParam_chart (v := fun z => ![1,z])
      (contDiff_pi.mpr fun j => by fin_cases j <;> simp <;> fun_prop)
      (fun z h => by have := congrFun h 0; simp at this) z₀
    exact this

/-- The exceptional coordinate `ℓ₂ = [p₀ : p₁]` inverts the generic line. -/
theorem lineParam_line_two [ModelHypotheses] (p : CP 1) :
    projCharMap _ (blowupChar_admissible 2) (lineParam p) = p := by
  show (blowupMap (blowupInv (genericLineBlowup p))).1.2 2 = p
  rw [blowupMap_blowupInv]
  conv_lhs => rw [← projMk_rep p]
  rw [genericLineBlowup_line]
  conv_rhs => rw [← projMk_rep p]
  rw [projMk_eq_projMk_iff]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [linePairVec, lineVector] <;> ring

theorem lineParam_holomorphic [ModelHypotheses] : HolomorphicEmbedding lineParam :=
  holomorphicEmbedding_of_leftInverse _ contMDiff_lineParam _ (contMDiff_projCharMap _)
    lineParam_line_two

/-- The blowup is a closed subset of `ℙ² × (ℙ¹)³`. -/
theorem isClosed_blowupThree : IsClosed {p : CP 2 × (Fin 3 → CP 1) | ∀ i : Fin 3,
    p.1.rep (i+1) * (p.2 i).rep 1 = p.1.rep (i+2) * (p.2 i).rep 0} := by
  have hq : IsQuotientMap (Prod.map (Projectivization.mk' ℂ : {v : Fin 3 → ℂ // v ≠ 0} → CP 2)
      (fun w : Fin 3 → {w : Fin 2 → ℂ // w ≠ 0} => fun i => Projectivization.mk' ℂ (w i))) :=
    (isOpenQuotientMap_projMk'.prodMap (IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_projMk')).isQuotientMap
  rw [← hq.isClosed_preimage]
  have : (Prod.map (Projectivization.mk' ℂ : {v : Fin 3 → ℂ // v ≠ 0} → CP 2)
      (fun w : Fin 3 → {w : Fin 2 → ℂ // w ≠ 0} => fun i => Projectivization.mk' ℂ (w i))) ⁻¹'
      {p : CP 2 × (Fin 3 → CP 1) | ∀ i : Fin 3,
        p.1.rep (i+1) * (p.2 i).rep 1 = p.1.rep (i+2) * (p.2 i).rep 0} =
      {q : {v : Fin 3 → ℂ // v ≠ 0} × (Fin 3 → {w : Fin 2 → ℂ // w ≠ 0}) |
        ∀ i : Fin 3, q.1.1 (i+1) * (q.2 i).1 1 = q.1.1 (i+2) * (q.2 i).1 0} := by
    ext q
    simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, Projectivization.mk'_eq_mk]
    refine forall_congr' fun i => ?_
    exact rep_mul_rep_eq_iff q.1.2 (q.2 i).2 _ _ _ _
  rw [this, Set.ofPred_forall]
  refine isClosed_iInter fun i : Fin 3 => isClosed_eq ?_ ?_
  · exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply 1).comp (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))
  · exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply 0).comp (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))

instance compactSpace_blowupThree : CompactSpace BlowupThree :=
  isCompact_iff_compactSpace.mp isClosed_blowupThree.isCompact

instance compactSpace_S [ModelHypotheses] : CompactSpace S :=
  surfaceBlowupHomeo.symm.compactSpace

end Geometry.Toric.A2
