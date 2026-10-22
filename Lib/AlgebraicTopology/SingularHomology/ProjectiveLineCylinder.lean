/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.HurewiczMap
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularHomology.Relative.Functoriality
import Lib.AlgebraicTopology.SingularHomology.Relative.Disconnected
import Lib.AlgebraicTopology.SingularHomology.Relative.Support

/-!
# The projective line as a collapsed cylinder

Let `I = [0, 1]` and `S¹ = ℝ/ℤ`.  The map

  `Φₙ : I × S¹ → ℙ¹,   Φₙ(t, s) = [t e(ns) : 1 - t]`

collapses the two boundary circles of the cylinder separately, to the poles `[0 : 1]` and
`[1 : 0]`.  For `n = 1` it induces a homeomorphism of the cylinder with its boundary circles
collapsed onto `ℙ¹` (`twoPoleQuotientHomeo`).  The relative cylinder class
`κ = [I, ∂I] × [S¹]` generates `H₂(I × S¹, ∂I × S¹)` (`cylinderClass_generates`), and
`(Φₙ)_* κ = n · j[ℙ¹]` in `H₂(ℙ¹, poles)` (`polarMap_degree`), where `[ℙ¹]` is the class of the
square `I² → ℙ¹`, `x ↦ [z : 1 - ‖z‖_∞]`, `z = (2x₀ - 1) + i(2x₁ - 1)`, whose boundary collapses
to `[1 : 0]` (`positiveClass`).

A primitive integral character `a` of the torus `(S¹)ᵐ` has connected kernel and identifies the
torus modulo its fibres with `S¹` (`torusCharacter_primitive_kernel`, `characterQuotientHomeo`).

## Main statements

* `polarMap_degree`: `(Φₙ)_* κ = n · j[ℙ¹]`.
* `cylinderClass_generates`: `κ` generates the relative homology of the cylinder.
* `twoPoleQuotientHomeo`, `characterQuotientHomeo`: the two quotient homeomorphisms.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], Theorem 2.10, Theorem 2.13 and
  Proposition 2.30
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularHomology.ProjectiveLineCylinder
open _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology

/-- The complex projective line `ℙ¹ = ℙ(ℂ²)`. -/
abbrev Line : Type := Projectivization ℂ (Fin 2 → ℂ)

/-- The quotient topology of `ℙ¹` from `ℂ² ∖ 0`. -/
instance lineTopology : TopologicalSpace Line :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

/-- The circle `ℝ/ℤ`. -/
abbrev Circle : Type := AddCircle (1 : ℝ)

/-- The pole `[0 : 1]`. -/
def zeroPole : Line := Projectivization.mk ℂ ![0,1] (by simp)

/-- The pole `[1 : 0]`. -/
def infinityPole : Line := Projectivization.mk ℂ ![1,0] (by simp)

/-- The two poles of `ℙ¹`. -/
def poles : Set Line := {zeroPole, infinityPole}

/-- The boundary `∂I × S¹` of the cylinder. -/
def cylinderBoundary : Set (unitInterval × Circle) := {p | p.1 = 0 ∨ p.1 = 1}

/-- The homogeneous vector `(t e(ns), 1 - t)` of the polar map. -/
def polarVector (n : ℤ) (p : unitInterval × Circle) : Fin 2 → ℂ :=
  ![(p.1 : ℝ) * (AddCircle.toCircle (n • p.2) : ℂ), (1 - (p.1 : ℝ) : ℝ)]

theorem polarVector_ne_zero (n : ℤ) (p : unitInterval × Circle) : polarVector n p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [polarVector, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have ht : (p.1 : ℝ) = 1 := by
    have := congrArg Complex.re h1
    simp at this
    linarith
  rw [ht] at h0
  simp only [Complex.ofReal_one, one_mul] at h0
  exact Circle.coe_ne_zero _ h0

/-- The continuity of the class of a continuous nonvanishing vector. -/
theorem continuous_mk {X : Type} [TopologicalSpace X] {v : X → Fin 2 → ℂ}
    (hv : Continuous v) (h : ∀ x, v x ≠ 0) :
    Continuous (fun x => Projectivization.mk ℂ (v x) (h x) : X → Line) :=
  (continuous_coinduced_rng (f := Projectivization.mk' ℂ)).comp (hv.subtype_mk h)

theorem continuous_polarVector (n : ℤ) : Continuous (polarVector n) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [polarVector, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul ?_
    exact continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_snd.zsmul n))
  · simp only [polarVector, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

/-- The polar map `Φₙ(t, s) = [t e(ns) : 1 - t]`. -/
def polarMap (n : ℤ) : C(unitInterval × Circle, Line) :=
  ⟨fun p => Projectivization.mk ℂ (polarVector n p) (polarVector_ne_zero n p),
    continuous_mk (continuous_polarVector n) (polarVector_ne_zero n)⟩

theorem polarMap_apply (n : ℤ) (p : unitInterval × Circle) :
    polarMap n p = Projectivization.mk ℂ (polarVector n p) (polarVector_ne_zero n p) := rfl

theorem polarMap_zero_left (n : ℤ) (s : Circle) : polarMap n (0, s) = zeroPole := by
  rw [polarMap_apply, zeroPole]
  congr 1
  funext i
  fin_cases i <;> simp [polarVector]

theorem polarMap_one_left (n : ℤ) (s : Circle) : polarMap n (1, s) = infinityPole := by
  rw [polarMap_apply, infinityPole, Projectivization.mk_eq_mk_iff']
  refine ⟨(AddCircle.toCircle (n • s) : ℂ), ?_⟩
  funext i
  fin_cases i <;> simp [polarVector]

theorem polarMap_boundary (n : ℤ) : Set.MapsTo (polarMap n) cylinderBoundary poles := by
  rintro ⟨t, s⟩ (h | h)
  · change t = 0 at h
    subst h
    exact Or.inl (polarMap_zero_left n s)
  · change t = 1 at h
    subst h
    exact Or.inr (polarMap_one_left n s)

/-- The homogeneous vector `(z, 1 - ‖z‖_∞)` of the square map. -/
def squareVector (x : Fin 2 → unitInterval) : Fin 2 → ℂ :=
  ![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
    ((1-max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| : ℝ):ℂ)]

theorem squareVector_ne_zero (x : Fin 2 → unitInterval) : squareVector x ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [squareVector, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp at hre him
  have h1' : (1 - max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| : ℝ) = 0 := by exact_mod_cast h1
  rw [hre, him] at h1'
  norm_num at h1'

theorem continuous_squareVector : Continuous squareVector := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [squareVector, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [squareVector, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

/-- The square map `I² → ℙ¹`, `x ↦ [z : 1 - ‖z‖_∞]`. -/
def squareMap : C((Fin 2 → unitInterval),Line) :=
  ⟨fun x => Projectivization.mk ℂ (squareVector x) (squareVector_ne_zero x),
    continuous_mk continuous_squareVector squareVector_ne_zero⟩

theorem squareMap_apply (x : Fin 2 → unitInterval) :
    squareMap x = Projectivization.mk ℂ (squareVector x) (squareVector_ne_zero x) := rfl


/-- Two nonzero vectors of `ℂ²` span the same line exactly when their minor vanishes. -/
theorem mk_eq_mk_iff_minor {v w : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (Projectivization.mk ℂ v hv : Line) = Projectivization.mk ℂ w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := by
        intro hw1; apply hw; funext i; fin_cases i <;> assumption
      have hv0 : v 0 = 0 := by
        have : v 0 * w 1 = 0 := by rw [h, hw0, mul_zero]
        exact (mul_eq_zero.mp this).resolve_right hw1
      refine ⟨v 1 / w 1, ?_⟩
      funext i
      fin_cases i
      · simp [hv0, hw0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
    · refine ⟨v 0 / w 0, ?_⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination h

/-- The square map sends the boundary of the square to `[1 : 0]`. -/
theorem squareMap_boundary (x : Fin 2 → unitInterval) (hx : x ∈ Cube.boundary (Fin 2)) :
    squareMap x = infinityPole := by
  obtain ⟨i, hi⟩ := hx
  have hle : ∀ t : unitInterval, |2*(t:ℝ)-1| ≤ 1 := fun t => by
    rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
  have hmax : max |2*(x 0:ℝ)-1| |2*(x 1:ℝ)-1| = 1 := by
    have hi' : |2*(x i:ℝ)-1| = 1 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    refine le_antisymm (max_le (hle _) (hle _)) ?_
    fin_cases i
    · exact hi'.symm.le.trans (le_max_left _ _)
    · exact hi'.symm.le.trans (le_max_right _ _)
  rw [squareMap_apply, infinityPole, Projectivization.mk_eq_mk_iff']
  refine ⟨((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I, ?_⟩
  funext j
  fin_cases j
  · simp [squareVector]
  · simp [squareVector, hmax]

/-- The square map as a based square at `[1 : 0]`. -/
def squareGenLoop : GenLoop (Fin 2) Line infinityPole :=
  ⟨squareMap, fun x hx => squareMap_boundary x hx⟩

theorem squareMap_chain_eq_squareChain :
    inducedChain squareMap 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain =
      _root_.Hurewicz.DegreeTwo.squareChain squareGenLoop := by
  rw [_root_.Hurewicz.DegreeTwo.squareChain, _root_.Hurewicz.DegreeTwo.suspensionOne_toLoop,
    _root_.Hurewicz.DegreeTwo.fundamentalSquareChain, ← LinearMap.comp_apply,
    ← SingularChains.inducedChain_comp]
  rfl

theorem squareMap_cycle : ((singularComplex Line).d 2 1).hom
    (inducedChain squareMap 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) = 0 := by
  rw [squareMap_chain_eq_squareChain]
  exact _root_.Hurewicz.DegreeTwo.squareChain_boundary squareGenLoop

/-- The positive generator `[ℙ¹]`: the class of the square map. -/
def positiveClass : SingularHomology Line 2 :=
  ModuleHomology.cycleClass (singularComplex Line) 2
    (ModuleHomology.mkCycle (singularComplex Line) 2
      (inducedChain squareMap 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) squareMap_cycle)

/-- The oriented interval `t ↦ t`. -/
def intervalPath : Path (0 : unitInterval) 1 := { toFun := id, continuous_toFun := continuous_id, source' := rfl, target' := rfl }

/-- The cylinder chain `[I] × [S¹]`. -/
def cylinderChain : Chains (unitInterval × Circle) 2 :=
  _root_.SingularHomology.crossProductEdge unitInterval Circle 1 (pathChain intervalPath)
    (pathChain _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop)

/-- A pushforward along a map with range in `B` is supported in `B`. -/
theorem inducedChain_mem_supported_of_range {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {B : Set Y} (h : ∀ x, f x ∈ B) (n : ℕ) (c : Chains X n) :
    inducedChain f n c ∈ supportedChainSubmodule B n := by
  have hmaps : Set.MapsTo f (Set.univ : Set X) B := fun x _ => h x
  refine inducedChain_mem_supported_of_mapsTo f hmaps n c ?_
  rw [supportedChainSubmodule_univ]
  trivial

/-- The boundary of the cylinder chain: the top circle minus the bottom circle. -/
theorem cylinderChain_boundary :
    ((singularComplex (unitInterval × Circle)).d 2 1).hom cylinderChain =
      inducedChain (_root_.SingularHomology.crossInsertLeft (1 : unitInterval)) 1
          (pathChain _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop) -
        inducedChain (_root_.SingularHomology.crossInsertLeft (0 : unitInterval)) 1
          (pathChain _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop) := by
  rw [cylinderChain, _root_.SingularHomology.crossProductEdge_boundary 0]
  have hl : ((singularComplex Circle).d 1 0).hom
      (pathChain _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop) = 0 :=
    boundaryOne_loop _
  have hi : ((singularComplex unitInterval).d 1 0).hom (pathChain intervalPath) =
      pointChain 1 - pointChain 0 := boundaryOne_pathChain intervalPath
  rw [hl, hi, map_zero, sub_zero, map_sub, LinearMap.sub_apply,
    _root_.SingularHomology.crossProductZeroLeft_pointChain,
    _root_.SingularHomology.crossProductZeroLeft_pointChain]

theorem cylinderChain_boundary_mem :
    ((singularComplex (unitInterval × Circle)).d 2 1).hom cylinderChain ∈
      supportedChainSubmodule cylinderBoundary 1 := by
  rw [cylinderChain_boundary]
  refine Submodule.sub_mem _ ?_ ?_
  · exact inducedChain_mem_supported_of_range
      (_root_.SingularHomology.crossInsertLeft (Y := Circle) (1 : unitInterval))
      (fun _ => Or.inr rfl) 1 _
  · exact inducedChain_mem_supported_of_range
      (_root_.SingularHomology.crossInsertLeft (Y := Circle) (0 : unitInterval))
      (fun _ => Or.inl rfl) 1 _

theorem cylinderChain_relative_cycle : ((relativeComplex (unitInterval × Circle) cylinderBoundary).d 2 1).hom
    (relativeClass cylinderBoundary 2 cylinderChain) = 0 := by
  rw [relativeComplex_d_relativeClass, relativeClass_eq_zero_iff]
  exact cylinderChain_boundary_mem

/-- The relative cylinder class `κ = [I, ∂I] × [S¹]`. -/
def cylinderClass : RelativeHomology (unitInterval × Circle) cylinderBoundary 2 :=
  ModuleHomology.cycleClass (relativeComplex (unitInterval × Circle) cylinderBoundary) 2
    (ModuleHomology.mkCycle (relativeComplex (unitInterval × Circle) cylinderBoundary) 2
      (relativeClass cylinderBoundary 2 cylinderChain) cylinderChain_relative_cycle)

/-! ### The first homology of the circle -/

theorem singularHomologyMap_comp_apply' {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : SingularHomology X n) :
    singularHomologyMap g n (singularHomologyMap f n x) = singularHomologyMap (g.comp f) n x := by
  rw [_root_.SingularHomology.singularHomologyMap_comp]
  rfl

/-- The generator `[S¹] ∈ H₁(S¹)`: the class of the positive loop. -/
def circleClass : SingularHomology Circle 1 :=
  loopHomologyClass _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop

/-- The circle as the one-dimensional product torus. -/
def circleToTorusOne : C(Circle, _root_.PeriodTorusHigherHomology.ProductTorus 1) :=
  _root_.PeriodTorusHigherHomology.coordinateCircleMap (fun _ => 1)

/-- The coordinate of the one-dimensional product torus. -/
def torusOneToCircle : C(_root_.PeriodTorusHigherHomology.ProductTorus 1, Circle) :=
  ⟨fun y => y 0, continuous_apply 0⟩

theorem torusOneToCircle_comp_circleToTorusOne :
    torusOneToCircle.comp circleToTorusOne = ContinuousMap.id Circle := by
  ext s
  change (1 : ℤ) • s = s
  rw [one_zsmul]

theorem circleToTorusOne_comp_torusOneToCircle :
    circleToTorusOne.comp torusOneToCircle =
      ContinuousMap.id (_root_.PeriodTorusHigherHomology.ProductTorus 1) := by
  ext y i
  rw [Fin.eq_zero i]
  change (1 : ℤ) • y 0 = y 0
  rw [one_zsmul]

/-- The coordinate circle map of `(v₀)` is the image of `[S¹]` under `coordinateH1`. -/
theorem coordinateCircleMap_circleClass (v : Fin 1 → ℤ) :
    singularHomologyMap (_root_.PeriodTorusHigherHomology.coordinateCircleMap v) 1 circleClass =
      _root_.PeriodTorusHigherHomology.coordinateH1 1 v := by
  rw [_root_.PeriodTorusHigherHomology.coordinateH1_apply]
  exact _root_.PeriodTorusHigherHomology.coordinateCircleMap_positiveHomology v

/-- Every class of `H₁(S¹)` is an integral multiple of `[S¹]`. -/
theorem circle_homology_one_eq_smul (y : SingularHomology Circle 1) :
    ∃ k : ℤ, y = k • circleClass := by
  obtain ⟨w, hw⟩ := (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 1).surjective
    (singularHomologyMap circleToTorusOne 1 y)
  refine ⟨w 0, ?_⟩
  have hwv : w = (w 0) • (fun _ : Fin 1 => (1 : ℤ)) := by
    funext i; rw [Fin.eq_zero i]; simp
  have h1 : singularHomologyMap circleToTorusOne 1 y =
      (w 0) • singularHomologyMap circleToTorusOne 1 circleClass := by
    rw [← hw]
    change _root_.PeriodTorusHigherHomology.coordinateH1 1 w = _
    conv_lhs => rw [hwv]
    rw [map_zsmul, ← coordinateCircleMap_circleClass]
    rfl
  have h2 := congrArg (singularHomologyMap torusOneToCircle 1) h1
  rw [map_zsmul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← _root_.SingularHomology.singularHomologyMap_comp,
    torusOneToCircle_comp_circleToTorusOne, _root_.SingularHomology.singularHomologyMap_id] at h2
  exact h2

/-- Multiplication by `n` on the circle. -/
def circleMul (n : ℤ) : C(Circle, Circle) := ⟨fun s => n • s, continuous_id.zsmul n⟩

/-- Multiplication by `n` has degree `n`. -/
theorem circleMul_circleClass (n : ℤ) :
    singularHomologyMap (circleMul n) 1 circleClass = n • circleClass := by
  have hmul : circleMul n = torusOneToCircle.comp
      (_root_.PeriodTorusHigherHomology.coordinateCircleMap (fun _ => n)) := by
    ext s; rfl
  have hn : (fun _ : Fin 1 => n) = n • (fun _ : Fin 1 => (1 : ℤ)) := by
    funext i; simp
  rw [hmul, _root_.SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply,
    coordinateCircleMap_circleClass, hn, map_zsmul, map_zsmul, ← coordinateCircleMap_circleClass,
    ← LinearMap.comp_apply, ← _root_.SingularHomology.singularHomologyMap_comp]
  change n • singularHomologyMap (torusOneToCircle.comp circleToTorusOne) 1 circleClass = _
  rw [torusOneToCircle_comp_circleToTorusOne, _root_.SingularHomology.singularHomologyMap_id]
  rfl

/-! ### The relative homology of the cylinder -/

instance contractibleSpace_unitInterval : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

theorem cylinder_homology_two_subsingleton :
    Subsingleton (SingularHomology (unitInterval × Circle) 2) := by
  have := _root_.SingularHomology.circle_homology_subsingleton 0
  exact (_root_.SingularHomology.homotopyEquivHomologyEquiv
    (_root_.SingularHomology.CircleTopology.contractibleProdHomotopyEquiv unitInterval Circle)
      2).injective.subsingleton

/-- The connecting map of a pair on the class of a relative cycle. -/
theorem pairConnecting_relativeHomologyClass' {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains X (n + 1)) (hc)
    (z : ModuleHomology.Cycle (singularComplex A) n)
    (hz : inducedChain (subtypeInclusion A) n z.1 = ((singularComplex X).d (n + 1) n).hom c) :
    pairConnecting X A n (relativeHomologyClass A (n + 1) c hc) =
      ModuleHomology.cycleClass (singularComplex A) n z :=
  _root_.SingularHomology.connectingMap_cycleClass (pairSequence_shortExact A) n
    (relativeCycle A (n + 1) c hc) c rfl z hz

/-- The bottom circle `{0} × S¹` of the cylinder. -/
def bottomCircle : C(Circle, cylinderBoundary) :=
  ⟨fun s => ⟨((0 : unitInterval), s), Or.inl rfl⟩, by fun_prop⟩

/-- The top circle `{1} × S¹` of the cylinder. -/
def topCircle : C(Circle, cylinderBoundary) :=
  ⟨fun s => ⟨((1 : unitInterval), s), Or.inr rfl⟩, by fun_prop⟩

theorem cylinderClass_eq :
    cylinderClass = relativeHomologyClass cylinderBoundary 2 cylinderChain cylinderChain_boundary_mem :=
  rfl

/-- The class of the difference of two loops pushed into a space. -/
theorem cycleClass_loop_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) {x : X} (p : Path x x) (z : ModuleHomology.Cycle (singularComplex Y) 1)
    (hz : z.1 = inducedChain f 1 (pathChain p) - inducedChain g 1 (pathChain p)) :
    ModuleHomology.cycleClass (singularComplex Y) 1 z =
      singularHomologyMap f 1 (loopHomologyClass p) - singularHomologyMap g 1 (loopHomologyClass p) := by
  apply homologyToChainClass_injective
  have h1 : homologyToChainClass Y (ModuleHomology.cycleClass (singularComplex Y) 1 z) =
      chainClass Y z.1 := homologyToChainClass_cycleClass Y z
  rw [h1, hz, map_sub, map_sub]
  change _ = homologyToChainClass Y (inducedHomology f (loopHomologyClass p)) -
    homologyToChainClass Y (inducedHomology g (loopHomologyClass p))
  rw [inducedHomology_loopHomologyClass, inducedHomology_loopHomologyClass,
    homologyToChainClass_loopHomologyClass, homologyToChainClass_loopHomologyClass,
    inducedChain_pathChain, inducedChain_pathChain]
  rfl

/-- The boundary of the cylinder class: the top circle minus the bottom circle. -/
theorem pairConnecting_cylinderClass :
    pairConnecting (unitInterval × Circle) cylinderBoundary 1 cylinderClass =
      singularHomologyMap topCircle 1 circleClass - singularHomologyMap bottomCircle 1 circleClass := by
  let L := _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop
  have hcyc : ((singularComplex cylinderBoundary).d 1 (1 - 1)).hom
      (inducedChain topCircle 1 (pathChain L) - inducedChain bottomCircle 1 (pathChain L)) = 0 := by
    change boundaryOne _ _ = 0
    rw [map_sub, inducedChain_pathChain, inducedChain_pathChain, boundaryOne_loop,
      boundaryOne_loop, sub_zero]
  rw [cylinderClass_eq, pairConnecting_relativeHomologyClass' _ 1 _ _
    (ModuleHomology.mkCycle _ 1 _ hcyc)]
  · exact cycleClass_loop_sub topCircle bottomCircle L _ rfl
  · change inducedChain (subtypeInclusion cylinderBoundary) 1
      (inducedChain topCircle 1 (pathChain L) - inducedChain bottomCircle 1 (pathChain L)) = _
    rw [cylinderChain_boundary, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← SingularChains.inducedChain_comp, ← SingularChains.inducedChain_comp]
    rfl

/-- Every class of `H₁(∂I × S¹)` is a sum of classes of the two circles. -/
theorem cylinderBoundary_homology_decompose (y : SingularHomology cylinderBoundary 1) :
    ∃ a b : SingularHomology Circle 1,
      y = singularHomologyMap bottomCircle 1 a + singularHomologyMap topCircle 1 b := by
  let E : C(Circle ⊕ Circle, cylinderBoundary) :=
    _root_.SingularHomology.sumElimMap bottomCircle topCircle
  have h01 : (0 : unitInterval) ≠ 1 := fun h => by
    have := congrArg Subtype.val h; norm_num at this
  have hbij : Function.Bijective E := by
    constructor
    · intro u v h
      have h' := congrArg (fun x : cylinderBoundary => x.1) h
      rcases u with s | s <;> rcases v with r | r <;>
        obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      · exact congrArg Sum.inl h2
      · exact absurd h1 h01
      · exact absurd h1.symm h01
      · exact congrArg Sum.inr h2
    · rintro ⟨⟨t, s⟩, ht | ht⟩
      · change t = 0 at ht
        subst ht
        exact ⟨Sum.inl s, rfl⟩
      · change t = 1 at ht
        subst ht
        exact ⟨Sum.inr s, rfl⟩
  let e : (Circle ⊕ Circle) ≃ₜ cylinderBoundary :=
    E.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E hbij)
  let a' := singularHomologyMap (⟨e.symm, e.symm.continuous⟩ : C(cylinderBoundary, Circle ⊕ Circle)) 1 y
  refine ⟨(_root_.SingularHomology.sumHomologyEquiv Circle Circle 1 a').1,
    (_root_.SingularHomology.sumHomologyEquiv Circle Circle 1 a').2, ?_⟩
  rw [← _root_.SingularHomology.sumHomologyEquiv_sumElim]
  change y = singularHomologyMap E 1 a'
  rw [← LinearMap.comp_apply, ← _root_.SingularHomology.singularHomologyMap_comp]
  have : E.comp (⟨e.symm, e.symm.continuous⟩ : C(cylinderBoundary, Circle ⊕ Circle)) =
      ContinuousMap.id _ :=
    ContinuousMap.ext fun x => e.apply_symm_apply x
  rw [this, _root_.SingularHomology.singularHomologyMap_id]
  rfl

theorem cylinderClass_generates : Submodule.span ℤ {cylinderClass} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hinj := pairConnecting_injective cylinderBoundary 1 cylinder_homology_two_subsingleton
  set y := pairConnecting (unitInterval × Circle) cylinderBoundary 1 x with hy
  obtain ⟨a, b, hab⟩ := cylinderBoundary_homology_decompose y
  -- the image of `y` in the cylinder vanishes
  have hker : y ∈ LinearMap.ker (subspaceHomologyMap cylinderBoundary 1) := by
    rw [← pair_exact_at_subspace]; exact ⟨x, rfl⟩
  rw [LinearMap.mem_ker] at hker
  -- project to the circle factor
  have hproj := congrArg (singularHomologyMap (ContinuousMap.snd : C(unitInterval × Circle, Circle)) 1) hker
  rw [map_zero, hab, map_add, map_add] at hproj
  have hsb : ((ContinuousMap.snd : C(unitInterval × Circle, Circle)).comp
      (subtypeInclusion cylinderBoundary)).comp bottomCircle = ContinuousMap.id Circle := by
    ext s; rfl
  have hst : ((ContinuousMap.snd : C(unitInterval × Circle, Circle)).comp
      (subtypeInclusion cylinderBoundary)).comp topCircle = ContinuousMap.id Circle := by
    ext s; rfl
  have e1 : singularHomologyMap (ContinuousMap.snd : C(unitInterval × Circle, Circle)) 1
      (subspaceHomologyMap cylinderBoundary 1 (singularHomologyMap bottomCircle 1 a)) = a := by
    change singularHomologyMap ContinuousMap.snd 1 (singularHomologyMap (subtypeInclusion _) 1
      (singularHomologyMap bottomCircle 1 a)) = a
    rw [singularHomologyMap_comp_apply', singularHomologyMap_comp_apply', hsb,
      _root_.SingularHomology.singularHomologyMap_id]
    rfl
  have e2 : singularHomologyMap (ContinuousMap.snd : C(unitInterval × Circle, Circle)) 1
      (subspaceHomologyMap cylinderBoundary 1 (singularHomologyMap topCircle 1 b)) = b := by
    change singularHomologyMap ContinuousMap.snd 1 (singularHomologyMap (subtypeInclusion _) 1
      (singularHomologyMap topCircle 1 b)) = b
    rw [singularHomologyMap_comp_apply', singularHomologyMap_comp_apply', hst,
      _root_.SingularHomology.singularHomologyMap_id]
    rfl
  rw [e1, e2] at hproj
  obtain ⟨k, rfl⟩ := circle_homology_one_eq_smul a
  have hb : b = (-k) • circleClass := by
    rw [neg_zsmul]; exact eq_neg_of_add_eq_zero_right hproj
  have hx : x = (-k) • cylinderClass := hinj (by
    rw [← hy, map_zsmul, pairConnecting_cylinderClass, hab, hb, map_zsmul, map_zsmul, zsmul_sub,
      neg_zsmul, neg_zsmul]
    abel)
  rw [hx]
  have hmem : cylinderClass ∈ Submodule.span ℤ {cylinderClass} := Submodule.subset_span rfl
  exact (Submodule.span ℤ {cylinderClass}).toAddSubgroup.zsmul_mem hmem (-k)

/-! ### The radial chart of the square -/

/-- The sup norm `max (|Re e(s)|, |Im e(s)|)` of the point `e(s)` of the unit circle. -/
def circleSupNorm (s : Circle) : ℝ :=
  max |(AddCircle.toCircle s : ℂ).re| |(AddCircle.toCircle s : ℂ).im|

theorem continuous_circleSupNorm : Continuous circleSupNorm := by
  have h : Continuous fun s : Circle => (AddCircle.toCircle s : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact (Complex.continuous_re.comp h).abs.max (Complex.continuous_im.comp h).abs

theorem circleSupNorm_pos (s : Circle) : 0 < circleSupNorm s := by
  have hn : Complex.normSq (AddCircle.toCircle s : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at hn
  by_contra h
  push Not at h
  have h1 : |(AddCircle.toCircle s : ℂ).re| ≤ 0 := (le_max_left _ _).trans h
  have h2 : |(AddCircle.toCircle s : ℂ).im| ≤ 0 := (le_max_right _ _).trans h
  have hr : (AddCircle.toCircle s : ℂ).re = 0 := abs_nonpos_iff.mp h1
  have hi : (AddCircle.toCircle s : ℂ).im = 0 := abs_nonpos_iff.mp h2
  rw [hr, hi] at hn
  norm_num at hn

theorem circleSupNorm_le_one (s : Circle) : circleSupNorm s ≤ 1 := by
  have hn : Complex.normSq (AddCircle.toCircle s : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at hn
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The positive denominator `1 - t + t ‖e(s)‖_∞`. -/
def radialDenom (p : unitInterval × Circle) : ℝ := 1 - (p.1 : ℝ) + p.1 * circleSupNorm p.2

theorem radialDenom_pos (p : unitInterval × Circle) : 0 < radialDenom p := by
  have ht0 := p.1.2.1
  have ht1 := p.1.2.2
  have hm := circleSupNorm_pos p.2
  unfold radialDenom
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; norm_num
  · nlinarith

/-- The radius `t / (1 - t + t ‖e(s)‖_∞)` of the radial chart. -/
def radialRadius (p : unitInterval × Circle) : ℝ := p.1 / radialDenom p

theorem radialRadius_nonneg (p : unitInterval × Circle) : 0 ≤ radialRadius p :=
  div_nonneg p.1.2.1 (radialDenom_pos p).le

theorem radialRadius_mul_le (p : unitInterval × Circle) : radialRadius p * circleSupNorm p.2 ≤ 1 := by
  unfold radialRadius
  rw [div_mul_eq_mul_div, div_le_one (radialDenom_pos p)]
  unfold radialDenom
  linarith [p.1.2.2]

theorem continuous_radialRadius : Continuous radialRadius := by
  refine Continuous.div (continuous_subtype_val.comp continuous_fst) ?_ fun p =>
    (radialDenom_pos p).ne'
  have h1 : Continuous fun p : unitInterval × Circle => ((p.1 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : unitInterval × Circle => circleSupNorm p.2 :=
    continuous_circleSupNorm.comp continuous_snd
  exact (continuous_const.sub h1).add (h1.mul h2)

theorem radial_coordinate_mem (p : unitInterval × Circle) {x : ℝ}
    (hx : |x| ≤ circleSupNorm p.2) : (1 + radialRadius p * x) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := radialRadius_mul_le p
  have hr := radialRadius_nonneg p
  have h1 : |radialRadius p * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hx hr).trans hb
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- The radial chart `I × S¹ → I²`: the point `c + ρ e(s) / 2`, `c` the centre. -/
def radialPoint : C(unitInterval × Circle, Fin 2 → unitInterval) :=
  ⟨fun p => ![⟨(1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).re) / 2,
      radial_coordinate_mem p (le_max_left _ _)⟩,
    ⟨(1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).im) / 2,
      radial_coordinate_mem p (le_max_right _ _)⟩], by
    have h : Continuous fun p : unitInterval × Circle => (AddCircle.toCircle p.2 : ℂ) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_const.add (continuous_radialRadius.mul
        (Complex.continuous_re.comp h))).div_const _
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_const.add (continuous_radialRadius.mul
        (Complex.continuous_im.comp h))).div_const _⟩

theorem radialPoint_zero (p : unitInterval × Circle) :
    ((radialPoint p 0 : unitInterval) : ℝ) = (1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).re) / 2 :=
  rfl

theorem radialPoint_one (p : unitInterval × Circle) :
    ((radialPoint p 1 : unitInterval) : ℝ) = (1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).im) / 2 :=
  rfl

/-- The radial chart followed by the square map is the polar map. -/
theorem squareMap_comp_radialPoint : squareMap.comp radialPoint = polarMap 1 := by
  ext1 p
  rw [ContinuousMap.comp_apply, squareMap_apply, polarMap_apply, mk_eq_mk_iff_minor]
  simp only [squareVector, polarVector, one_zsmul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [radialPoint_zero, radialPoint_one]
  have hr := radialRadius_nonneg p
  have hmax : max |2 * ((1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).re) / 2) - 1|
      |2 * ((1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).im) / 2) - 1| =
      radialRadius p * circleSupNorm p.2 := by
    rw [show 2 * ((1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).re) / 2) - 1 =
      radialRadius p * (AddCircle.toCircle p.2 : ℂ).re by ring,
      show 2 * ((1 + radialRadius p * (AddCircle.toCircle p.2 : ℂ).im) / 2) - 1 =
      radialRadius p * (AddCircle.toCircle p.2 : ℂ).im by ring,
      abs_mul, abs_mul, abs_of_nonneg hr, circleSupNorm, mul_max_of_nonneg _ _ hr]
  rw [hmax]
  have hD := radialDenom_pos p
  have hρ : radialRadius p * radialDenom p = p.1 := by
    unfold radialRadius; field_simp
  have key : radialRadius p * (1 - (p.1 : ℝ)) = (1 - radialRadius p * circleSupNorm p.2) * p.1 := by
    have : radialDenom p = 1 - (p.1 : ℝ) + p.1 * circleSupNorm p.2 := rfl
    nlinarith [hρ]
  have key' : ((radialRadius p : ℝ) : ℂ) * ((1 - (p.1 : ℝ) : ℝ) : ℂ) =
      ((1 - radialRadius p * circleSupNorm p.2 : ℝ) : ℂ) * ((p.1 : ℝ) : ℂ) := by
    exact_mod_cast key
  have hre := Complex.re_add_im (AddCircle.toCircle p.2 : ℂ)
  push_cast at key' ⊢
  linear_combination (AddCircle.toCircle p.2 : ℂ) * key' +
    (radialRadius p : ℂ) * (1 - ((p.1 : ℝ) : ℂ)) * hre

/-! ### The boundary of the square as a circle -/

theorem toCircle_re (x : ℝ) :
    (AddCircle.toCircle (x : Circle) : ℂ).re = Real.cos (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]

theorem toCircle_im (x : ℝ) :
    (AddCircle.toCircle (x : Circle) : ℂ).im = Real.sin (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_one]

/-- On the outer circle the radial chart is the radial projection onto `∂I²`. -/
theorem radialPoint_one_of (s : Circle) (l w₀ w₁ : ℝ) (hl : 0 < l)
    (hre : (AddCircle.toCircle s : ℂ).re = l * w₀) (him : (AddCircle.toCircle s : ℂ).im = l * w₁)
    (hw : max |w₀| |w₁| = 1) :
    ((radialPoint (1, s) 0 : unitInterval) : ℝ) = (1 + w₀) / 2 ∧
      ((radialPoint (1, s) 1 : unitInterval) : ℝ) = (1 + w₁) / 2 := by
  have hm : circleSupNorm s = l := by
    rw [circleSupNorm, hre, him, abs_mul, abs_mul, abs_of_pos hl, ← mul_max_of_nonneg _ _ hl.le,
      hw, mul_one]
  have hD : radialDenom (1, s) = l := by
    rw [radialDenom, hm]; simp
  have hρ : radialRadius (1, s) = 1 / l := by
    rw [radialRadius, hD]; simp
  rw [radialPoint_zero, radialPoint_one, hρ, hre, him]
  constructor <;> field_simp

theorem radialPoint_one_mem_boundary (s : Circle) : radialPoint (1, s) ∈ Cube.boundary (Fin 2) := by
  have hm := circleSupNorm_pos s
  set re := (AddCircle.toCircle s : ℂ).re
  set im := (AddCircle.toCircle s : ℂ).im
  have hw : max |re / circleSupNorm s| |im / circleSupNorm s| = 1 := by
    rw [abs_div, abs_div, abs_of_pos hm, max_div_div_right hm.le,
      show max |re| |im| = circleSupNorm s from rfl, div_self hm.ne']
  obtain ⟨h0, h1⟩ := radialPoint_one_of s (circleSupNorm s) (re / circleSupNorm s)
    (im / circleSupNorm s) hm (by field_simp; rfl) (by field_simp; rfl) hw
  rcases le_total |re / circleSupNorm s| |im / circleSupNorm s| with h | h
  · rw [max_eq_right h] at hw
    refine ⟨1, ?_⟩
    rcases abs_eq (zero_le_one) |>.mp hw with h' | h'
    · right; apply Subtype.ext; rw [h1, h']; norm_num
    · left; apply Subtype.ext; rw [h1, h']; norm_num
  · rw [max_eq_left h] at hw
    refine ⟨0, ?_⟩
    rcases abs_eq (zero_le_one) |>.mp hw with h' | h'
    · right; apply Subtype.ext; rw [h0, h']; norm_num
    · left; apply Subtype.ext; rw [h0, h']; norm_num

/-- The radial projection `S¹ → ∂I²`. -/
def boundaryCircleMap : C(Circle, Cube.boundary (Fin 2)) :=
  ⟨fun s => ⟨radialPoint (1, s), radialPoint_one_mem_boundary s⟩,
    (radialPoint.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem boundaryCircleMap_injective : Function.Injective boundaryCircleMap := by
  intro s r h
  have h' := congrArg Subtype.val h
  have e0 := congrArg (fun x : Fin 2 → unitInterval => ((x 0 : unitInterval) : ℝ)) h'
  have e1 := congrArg (fun x : Fin 2 → unitInterval => ((x 1 : unitInterval) : ℝ)) h'
  simp only [boundaryCircleMap, ContinuousMap.coe_mk, radialPoint_zero, radialPoint_one] at e0 e1
  have hs := circleSupNorm_pos s
  have hr := circleSupNorm_pos r
  have hρs : radialRadius (1, s) = 1 / circleSupNorm s := by
    rw [radialRadius, radialDenom]; simp
  have hρr : radialRadius (1, r) = 1 / circleSupNorm r := by
    rw [radialRadius, radialDenom]; simp
  rw [hρs, hρr] at e0 e1
  have a0 : (AddCircle.toCircle s : ℂ).re * circleSupNorm r =
      (AddCircle.toCircle r : ℂ).re * circleSupNorm s := by
    field_simp at e0; linarith
  have a1 : (AddCircle.toCircle s : ℂ).im * circleSupNorm r =
      (AddCircle.toCircle r : ℂ).im * circleSupNorm s := by
    field_simp at e1; linarith
  -- `e(s) m(r) = e(r) m(s)`; taking norms gives `m(r) = m(s)`
  have hc : (AddCircle.toCircle s : ℂ) * (circleSupNorm r : ℂ) =
      (AddCircle.toCircle r : ℂ) * (circleSupNorm s : ℂ) := by
    apply Complex.ext <;> simp [a0, a1]
  have hn := congrArg norm hc
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, one_mul,
    abs_of_pos hs, abs_of_pos hr] at hn
  rw [hn] at hc
  have hsr : (AddCircle.toCircle s : ℂ) = AddCircle.toCircle r :=
    mul_right_cancel₀ (by exact_mod_cast hs.ne') hc
  exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Circle.ext hsr)

theorem boundaryCircleMap_surjective : Function.Surjective boundaryCircleMap := by
  rintro ⟨x, i, hi⟩
  have hle : ∀ t : unitInterval, |2 * (t : ℝ) - 1| ≤ 1 := fun t => by
    rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
  set w₀ := 2 * ((x 0 : unitInterval) : ℝ) - 1
  set w₁ := 2 * ((x 1 : unitInterval) : ℝ) - 1
  have hw : max |w₀| |w₁| = 1 := by
    have hi' : |2 * ((x i : unitInterval) : ℝ) - 1| = 1 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    refine le_antisymm (max_le (hle _) (hle _)) ?_
    fin_cases i
    · exact hi'.symm.le.trans (le_max_left _ _)
    · exact hi'.symm.le.trans (le_max_right _ _)
  set z : ℂ := (w₀ : ℂ) + (w₁ : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro h
    have h0 : w₀ = 0 := by simpa [z] using congrArg Complex.re h
    have h1 : w₁ = 0 := by simpa [z] using congrArg Complex.im h
    rw [h0, h1] at hw
    norm_num at hw
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : (AddCircle.toCircle ((z.arg / (2 * Real.pi) : ℝ) : Circle) : ℂ) = z / (‖z‖ : ℂ) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : 2 * Real.pi / 1 * (z.arg / (2 * Real.pi)) = z.arg := by field_simp
    rw [this, eq_div_iff (by exact_mod_cast hzn.ne'), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  refine ⟨((z.arg / (2 * Real.pi) : ℝ) : Circle), ?_⟩
  obtain ⟨h0, h1⟩ := radialPoint_one_of _ (1 / ‖z‖) w₀ w₁ (by positivity)
    (by rw [he, Complex.div_ofReal_re]; simp [z]; ring)
    (by rw [he, Complex.div_ofReal_im]; simp [z]; ring) hw
  apply Subtype.ext
  funext j
  apply Subtype.ext
  fin_cases j
  · change ((radialPoint (1, _) 0 : unitInterval) : ℝ) = _
    rw [h0]; simp [w₀]
  · change ((radialPoint (1, _) 1 : unitInterval) : ℝ) = _
    rw [h1]; simp [w₁]

/-- The radial projection `S¹ ≅ ∂I²`. -/
def boundaryCircleHomeo : Circle ≃ₜ Cube.boundary (Fin 2) :=
  boundaryCircleMap.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective boundaryCircleMap
      ⟨boundaryCircleMap_injective, boundaryCircleMap_surjective⟩)

theorem boundaryCircleHomeo_apply (s : Circle) : boundaryCircleHomeo s = boundaryCircleMap s := rfl

/-! ### Lifts of the four sides of the square -/

/-- The covering map `ℝ → ℝ/ℤ`. -/
def realToCircle : C(ℝ, Circle) := ⟨fun x => (x : Circle), AddCircle.continuous_mk' (1 : ℝ)⟩

/-- A path of real numbers, seen in the circle. -/
def circlePath {a b : ℝ} (γ : Path a b) : Path (a : Circle) (b : Circle) :=
  γ.map realToCircle.continuous

theorem circlePath_trans {a b c : ℝ} (γ : Path a b) (γ' : Path b c) :
    circlePath (γ.trans γ') = (circlePath γ).trans (circlePath γ') :=
  Path.map_trans γ γ' realToCircle.continuous

theorem circlePath_symm {a b : ℝ} (γ : Path a b) : circlePath γ.symm = (circlePath γ).symm :=
  (Path.map_symm γ realToCircle.continuous).symm

/-- The class of a circle path depends only on the end points of its lift. -/
theorem pathClass_circlePath {a b : ℝ} (γ γ' : Path a b) :
    pathClass (circlePath γ) = pathClass (circlePath γ') :=
  pathClass_homotopic ((SimplyConnectedSpace.paths_homotopic γ γ').map realToCircle)

/-- The angle `arctan (2u - 1) / 2π` of the side of the square at parameter `u`. -/
def edgeAngle (u : unitInterval) : ℝ := Real.arctan (2 * (u : ℝ) - 1) / (2 * Real.pi)

theorem continuous_edgeAngle : Continuous edgeAngle := by
  unfold edgeAngle
  have : Continuous fun u : unitInterval => 2 * (u : ℝ) - 1 := by fun_prop
  exact (Real.continuous_arctan.comp this).div_const _

theorem edgeAngle_zero : edgeAngle 0 = -1 / 8 := by
  rw [edgeAngle]
  norm_num [Real.arctan_neg, Real.arctan_one]
  field_simp
  ring

theorem edgeAngle_one : edgeAngle 1 = 1 / 8 := by
  rw [edgeAngle]
  norm_num [Real.arctan_one]
  field_simp
  ring

/-- The lift of the bottom side `u ↦ (u, 0)`. -/
def bottomLift : Path (-3 / 8 : ℝ) (-1 / 8) where
  toFun u := edgeAngle u - 1 / 4
  continuous_toFun := continuous_edgeAngle.sub continuous_const
  source' := by simp only [edgeAngle_zero]; norm_num
  target' := by simp only [edgeAngle_one]; norm_num

/-- The lift of the right side `u ↦ (1, u)`. -/
def rightLift : Path (-1 / 8 : ℝ) (1 / 8) where
  toFun u := edgeAngle u
  continuous_toFun := continuous_edgeAngle
  source' := edgeAngle_zero
  target' := edgeAngle_one

/-- The lift of the top side `u ↦ (u, 1)`. -/
def topLift : Path (3 / 8 : ℝ) (1 / 8) where
  toFun u := 1 / 4 - edgeAngle u
  continuous_toFun := continuous_const.sub continuous_edgeAngle
  source' := by simp only [edgeAngle_zero]; norm_num
  target' := by simp only [edgeAngle_one]; norm_num

/-- The lift of the left side `u ↦ (0, u)`. -/
def leftLift : Path (5 / 8 : ℝ) (3 / 8) where
  toFun u := 1 / 2 - edgeAngle u
  continuous_toFun := continuous_const.sub continuous_edgeAngle
  source' := by simp only [edgeAngle_zero]; norm_num
  target' := by simp only [edgeAngle_one]; norm_num

theorem two_pi_mul_edgeAngle (u : unitInterval) :
    2 * Real.pi * edgeAngle u = Real.arctan (2 * (u : ℝ) - 1) := by
  rw [edgeAngle]; field_simp

theorem abs_two_mul_sub_one (u : unitInterval) : |2 * (u : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [u.2.1, u.2.2]

/-- The radial projection of a lifted side, coordinatewise. -/
theorem radialPoint_lift (x : ℝ) (u : unitInterval) (w₀ w₁ : ℝ)
    (hc : Real.cos (2 * Real.pi * x) = w₀ / √(1 + (2 * (u : ℝ) - 1) ^ 2))
    (hs : Real.sin (2 * Real.pi * x) = w₁ / √(1 + (2 * (u : ℝ) - 1) ^ 2))
    (hw : max |w₀| |w₁| = 1) :
    ((radialPoint (1, (x : Circle)) 0 : unitInterval) : ℝ) = (1 + w₀) / 2 ∧
      ((radialPoint (1, (x : Circle)) 1 : unitInterval) : ℝ) = (1 + w₁) / 2 := by
  have hq : 0 < √(1 + (2 * (u : ℝ) - 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine radialPoint_one_of _ (1 / √(1 + (2 * (u : ℝ) - 1) ^ 2)) w₀ w₁ (by positivity) ?_ ?_ hw
  · rw [toCircle_re, hc]; ring
  · rw [toCircle_im, hs]; ring

theorem max_abs_one_left (a : ℝ) (ha : |a| ≤ 1) : max |(1 : ℝ)| |a| = 1 := by
  rw [abs_one]; exact max_eq_left ha

theorem max_abs_neg_one_left (a : ℝ) (ha : |a| ≤ 1) : max |(-1 : ℝ)| |a| = 1 := by
  rw [abs_neg, abs_one]; exact max_eq_left ha

theorem max_abs_one_right (a : ℝ) (ha : |a| ≤ 1) : max |a| |(1 : ℝ)| = 1 := by
  rw [abs_one]; exact max_eq_right ha

theorem max_abs_neg_one_right (a : ℝ) (ha : |a| ≤ 1) : max |a| |(-1 : ℝ)| = 1 := by
  rw [abs_neg, abs_one]; exact max_eq_right ha

theorem eq_squareCoordinates_of (x : Fin 2 → unitInterval) (a b : unitInterval)
    (h0 : ((x 0 : unitInterval) : ℝ) = a) (h1 : ((x 1 : unitInterval) : ℝ) = b) :
    x = _root_.Hurewicz.DegreeTwo.squareCoordinates (a, b) := by
  funext i
  apply Subtype.ext
  fin_cases i
  · exact h0.trans
      (congrArg Subtype.val (_root_.Hurewicz.DegreeTwo.squareCoordinates_zero (a, b))).symm
  · exact h1.trans
      (congrArg Subtype.val (_root_.Hurewicz.DegreeTwo.squareCoordinates_one (a, b))).symm

theorem radialPoint_bottomLift (u : unitInterval) :
    radialPoint (1, ((bottomLift u : ℝ) : Circle)) =
      _root_.Hurewicz.DegreeTwo.squareCoordinates (u, 0) := by
  have h2 : 2 * Real.pi * bottomLift u = Real.arctan (2 * (u : ℝ) - 1) - Real.pi / 2 := by
    change 2 * Real.pi * (edgeAngle u - 1 / 4) = _
    rw [mul_sub, two_pi_mul_edgeAngle]; ring
  obtain ⟨h0, h1⟩ := radialPoint_lift (bottomLift u) u (2 * (u : ℝ) - 1) (-1)
    (by rw [h2, Real.cos_sub_pi_div_two, Real.sin_arctan])
    (by rw [h2, Real.sin_sub_pi_div_two, Real.cos_arctan]; ring)
    (max_abs_neg_one_right _ (abs_two_mul_sub_one u))
  exact eq_squareCoordinates_of _ u 0 (by rw [h0]; ring) (by rw [h1]; simp)

theorem radialPoint_rightLift (u : unitInterval) :
    radialPoint (1, ((rightLift u : ℝ) : Circle)) =
      _root_.Hurewicz.DegreeTwo.squareCoordinates (1, u) := by
  have h2 : 2 * Real.pi * rightLift u = Real.arctan (2 * (u : ℝ) - 1) :=
    two_pi_mul_edgeAngle u
  obtain ⟨h0, h1⟩ := radialPoint_lift (rightLift u) u 1 (2 * (u : ℝ) - 1)
    (by rw [h2, Real.cos_arctan])
    (by rw [h2, Real.sin_arctan])
    (max_abs_one_left _ (abs_two_mul_sub_one u))
  exact eq_squareCoordinates_of _ 1 u (by rw [h0]; simp) (by rw [h1]; ring)

theorem radialPoint_topLift (u : unitInterval) :
    radialPoint (1, ((topLift u : ℝ) : Circle)) =
      _root_.Hurewicz.DegreeTwo.squareCoordinates (u, 1) := by
  have h2 : 2 * Real.pi * topLift u = Real.pi / 2 - Real.arctan (2 * (u : ℝ) - 1) := by
    change 2 * Real.pi * (1 / 4 - edgeAngle u) = _
    rw [mul_sub, two_pi_mul_edgeAngle]; ring
  obtain ⟨h0, h1⟩ := radialPoint_lift (topLift u) u (2 * (u : ℝ) - 1) 1
    (by rw [h2, Real.cos_pi_div_two_sub, Real.sin_arctan])
    (by rw [h2, Real.sin_pi_div_two_sub, Real.cos_arctan])
    (max_abs_one_right _ (abs_two_mul_sub_one u))
  exact eq_squareCoordinates_of _ u 1 (by rw [h0]; ring) (by rw [h1]; simp)

theorem radialPoint_leftLift (u : unitInterval) :
    radialPoint (1, ((leftLift u : ℝ) : Circle)) =
      _root_.Hurewicz.DegreeTwo.squareCoordinates (0, u) := by
  have h2 : 2 * Real.pi * leftLift u = Real.pi - Real.arctan (2 * (u : ℝ) - 1) := by
    change 2 * Real.pi * (1 / 2 - edgeAngle u) = _
    rw [mul_sub, two_pi_mul_edgeAngle]; ring
  obtain ⟨h0, h1⟩ := radialPoint_lift (leftLift u) u (-1) (2 * (u : ℝ) - 1)
    (by rw [h2, Real.cos_pi_sub, Real.cos_arctan]; ring)
    (by rw [h2, Real.sin_pi_sub, Real.sin_arctan])
    (max_abs_neg_one_left _ (abs_two_mul_sub_one u))
  exact eq_squareCoordinates_of _ 0 u (by rw [h0]; simp) (by rw [h1]; ring)

/-! ### The boundary loop of the square -/

/-- A lifted path, projected radially onto `∂I²`. -/
def sidePath {a b : ℝ} (γ : Path a b) :
    Path (boundaryCircleMap (a : Circle)) (boundaryCircleMap (b : Circle)) :=
  (circlePath γ).map boundaryCircleMap.continuous

/-- The pushforward of a side into the square is the corresponding edge of `∂I²`. -/
theorem inducedChain_sidePath {a b : ℝ} (γ : Path a b) (g : C(unitInterval, unitInterval × unitInterval))
    (h : ∀ u, radialPoint (1, ((γ u : ℝ) : Circle)) = _root_.Hurewicz.DegreeTwo.squareCoordinates (g u)) :
    inducedChain (subtypeInclusion (Cube.boundary (Fin 2))) 1 (pathChain (sidePath γ)) =
      inducedChain (_root_.Hurewicz.DegreeTwo.squareCoordinates.comp g) 1
        _root_.Hurewicz.DegreeTwo.intervalChain := by
  rw [inducedChain_pathChain, ← _root_.Hurewicz.DegreeTwo.induced_intervalChain]
  congr 2
  ext1 u
  exact h u

/-- The boundary loop of the square: the radial projection of the positive loop. -/
def boundaryLoop : Path (boundaryCircleMap 0) (boundaryCircleMap 0) :=
  _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop.map boundaryCircleMap.continuous

/-- The four sides of the square, as a chain of `∂I²`. -/
def sideChain : Chains (Cube.boundary (Fin 2)) 1 :=
  pathChain (sidePath rightLift) - pathChain (sidePath leftLift) -
    (pathChain (sidePath topLift) - pathChain (sidePath bottomLift))

theorem inducedChain_sideChain :
    inducedChain (subtypeInclusion (Cube.boundary (Fin 2))) 1 sideChain =
      ((singularComplex (Fin 2 → unitInterval)).d 2 1).hom
        _root_.Hurewicz.DegreeTwo.fundamentalSquareChain := by
  rw [_root_.Hurewicz.DegreeTwo.fundamentalSquareChain, ← SingularChains.inducedChain_boundary]
  change _ = inducedChain _ 1 (boundaryTwo _ _root_.Hurewicz.DegreeTwo.productSquareChain)
  rw [_root_.Hurewicz.DegreeTwo.productSquareChain_boundary, sideChain]
  simp only [map_sub]
  rw [inducedChain_sidePath rightLift (_root_.SingularHomology.crossInsertLeft 1) radialPoint_rightLift,
    inducedChain_sidePath leftLift (_root_.SingularHomology.crossInsertLeft 0) radialPoint_leftLift,
    inducedChain_sidePath topLift (_root_.SingularHomology.crossInsertRight 1) radialPoint_topLift,
    inducedChain_sidePath bottomLift (_root_.SingularHomology.crossInsertRight 0)
      radialPoint_bottomLift]
  simp only [SingularChains.inducedChain_comp, LinearMap.comp_apply]

theorem sideChain_cycle :
    ((singularComplex (Cube.boundary (Fin 2))).d 1 (1 - 1)).hom sideChain = 0 := by
  apply SingularMayerVietoris.subtypeInclusion_chain_injective (Cube.boundary (Fin 2)) 0
  rw [map_zero]
  change inducedChain _ 0 (((singularComplex _).d 1 0).hom sideChain) = 0
  rw [SingularChains.inducedChain_boundary, inducedChain_sideChain]
  exact congrArg (fun f => ModuleCat.Hom.hom f _root_.Hurewicz.DegreeTwo.fundamentalSquareChain)
    ((singularComplex (Fin 2 → unitInterval)).d_comp_d 2 1 0)

/-- The radial coordinate `∂I² → S¹`. -/
def boundaryAngle : C(Cube.boundary (Fin 2), Circle) :=
  ⟨boundaryCircleHomeo.symm, boundaryCircleHomeo.symm.continuous⟩

theorem boundaryAngle_boundaryCircleMap (s : Circle) : boundaryAngle (boundaryCircleMap s) = s :=
  boundaryCircleHomeo.symm_apply_apply s

theorem boundaryAngle_sidePath {a b : ℝ} (γ : Path a b) :
    (sidePath γ).map boundaryAngle.continuous =
      (circlePath γ).cast (boundaryAngle_boundaryCircleMap _)
        (boundaryAngle_boundaryCircleMap _) := by
  ext u
  exact boundaryAngle_boundaryCircleMap _

/-- The straight lift `u ↦ -3/8 + u` of the boundary loop. -/
def turnLift : Path (-3 / 8 : ℝ) (5 / 8) where
  toFun u := -3 / 8 + u
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

theorem pathClass_turn :
    pathClass (circlePath turnLift) =
      pathClass _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop := by
  have h1 : ((-3 / 8 : ℝ) : Circle) =
      _root_.PeriodTorusHigherHomology.CirclePaths.circleTranslation (-3 / 8) 0 := by
    rw [_root_.PeriodTorusHigherHomology.CirclePaths.circleTranslation_apply, add_zero]
  have h2 : ((5 / 8 : ℝ) : Circle) =
      _root_.PeriodTorusHigherHomology.CirclePaths.circleTranslation (-3 / 8) 0 := by
    rw [_root_.PeriodTorusHigherHomology.CirclePaths.circleTranslation_apply, add_zero,
      show (5 / 8 : ℝ) = -3 / 8 + 1 by norm_num, AddCircle.coe_add_period]
  have hp : circlePath turnLift =
      (_root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop.map
        (_root_.PeriodTorusHigherHomology.CirclePaths.circleTranslation (-3 / 8)).continuous).cast h1 h2 := by
    ext u
    change ((-3 / 8 + (u : ℝ) : ℝ) : Circle) = ((-3 / 8 : ℝ) : Circle) + ((u : ℝ) : Circle)
    rw [AddCircle.coe_add]
  rw [hp, pathClass_cast, ← homologyToChainClass_loopHomologyClass,
    _root_.PeriodTorusHigherHomology.CirclePaths.loopHomologyClass_map_circleTranslation,
    homologyToChainClass_loopHomologyClass]

/-- The four sides and the boundary loop have the same class in `H₁(∂I²)`. -/
theorem sideChain_class :
    ModuleHomology.cycleClass (singularComplex (Cube.boundary (Fin 2))) 1
      (ModuleHomology.mkCycle _ 1 sideChain sideChain_cycle) = loopHomologyClass boundaryLoop := by
  apply (_root_.SingularHomology.homeomorphHomologyEquiv boundaryCircleHomeo.symm 1).injective
  change inducedHomology boundaryAngle _ = inducedHomology boundaryAngle _
  apply homologyToChainClass_injective
  have hL : homologyToChainClass Circle (inducedHomology boundaryAngle
      (ModuleHomology.cycleClass (singularComplex (Cube.boundary (Fin 2))) 1
        (ModuleHomology.mkCycle _ 1 sideChain sideChain_cycle))) =
      chainClass Circle (inducedChain boundaryAngle 1 sideChain) := by
    have hz : ModuleHomology.cycleClass (singularComplex (Cube.boundary (Fin 2))) 1
        (ModuleHomology.mkCycle _ 1 sideChain sideChain_cycle) =
        cycleClass _ (mkCycle1 _ sideChain sideChain_cycle) := rfl
    rw [hz, inducedHomology_cycleClass, homologyToChainClass_cycleClass, inducedCycles_val]
    rfl
  rw [hL, inducedHomology_loopHomologyClass, homologyToChainClass_loopHomologyClass]
  have hloop : boundaryLoop.map boundaryAngle.continuous =
      _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop.cast
        (boundaryAngle_boundaryCircleMap 0) (boundaryAngle_boundaryCircleMap 0) := by
    ext u
    exact boundaryAngle_boundaryCircleMap _
  rw [hloop, pathClass_cast, ← pathClass_turn, sideChain]
  simp only [map_sub, inducedChain_pathChain, boundaryAngle_sidePath]
  change pathClass ((circlePath rightLift).cast _ _) - pathClass ((circlePath leftLift).cast _ _) -
    (pathClass ((circlePath topLift).cast _ _) - pathClass ((circlePath bottomLift).cast _ _)) = _
  rw [pathClass_cast, pathClass_cast, pathClass_cast, pathClass_cast,
    pathClass_circlePath turnLift (bottomLift.trans (rightLift.trans (topLift.symm.trans leftLift.symm))),
    circlePath_trans, circlePath_trans, circlePath_trans, circlePath_symm, circlePath_symm,
    pathClass_trans, pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm]
  abel

instance contractibleSpace_square : ContractibleSpace (Fin 2 → unitInterval) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - p.1.1) * (p.2 i).1 + p.1.1 * (1 / 2), ?_⟩
      continuous_toFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => by funext i; apply Subtype.ext; simp
      map_one_left := fun x => by funext i; apply Subtype.ext; simp }
  have h1 := p.1.2.1; have h2 := p.1.2.2; have h3 := (p.2 i).2.1; have h4 := (p.2 i).2.2
  constructor <;> nlinarith

/-- The centre of the square. -/
def squareCentre : Fin 2 → unitInterval := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

theorem radialPoint_zero_left (s : Circle) : radialPoint (0, s) = squareCentre := by
  have hρ : radialRadius (0, s) = 0 := by simp [radialRadius]
  funext i
  apply Subtype.ext
  fin_cases i
  · change ((radialPoint (0, s) 0 : unitInterval) : ℝ) = 1 / 2
    rw [radialPoint_zero, hρ]; norm_num
  · change ((radialPoint (0, s) 1 : unitInterval) : ℝ) = 1 / 2
    rw [radialPoint_one, hρ]; norm_num

/-- Two relative cycles differing by a chain of `A` have the same class. -/
theorem relativeHomologyClass_congr' {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c c' : Chains X n} (hc) (hc') (h : c - c' ∈ supportedChainSubmodule A n) :
    relativeHomologyClass A n c hc = relativeHomologyClass A n c' hc' := by
  unfold relativeHomologyClass
  congr 1
  apply Subtype.ext
  show relativeClass A n c = relativeClass A n c'
  exact (Submodule.Quotient.eq _).mpr h

/-- The radial chart of the cylinder chain, capped by the constant triangle at the centre. -/
def cappedCylinderChain : Chains (Fin 2 → unitInterval) 2 :=
  inducedChain radialPoint 2 cylinderChain + constantTriangleChain squareCentre

theorem cappedCylinderChain_boundary :
    ((singularComplex (Fin 2 → unitInterval)).d 2 1).hom cappedCylinderChain =
      inducedChain (subtypeInclusion (Cube.boundary (Fin 2))) 1 (pathChain boundaryLoop) := by
  rw [cappedCylinderChain, map_add, ← SingularChains.inducedChain_boundary, cylinderChain_boundary]
  change _ + boundaryTwo _ (constantTriangleChain squareCentre) = _
  rw [boundaryTwo_constantTriangleChain, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← SingularChains.inducedChain_comp, ← SingularChains.inducedChain_comp, inducedChain_pathChain,
    inducedChain_pathChain, inducedChain_pathChain]
  have h0 : _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop.map
      (radialPoint.comp (_root_.SingularHomology.crossInsertLeft (0 : unitInterval))).continuous =
      (Path.refl squareCentre).cast (radialPoint_zero_left _) (radialPoint_zero_left _) :=
    Path.ext (funext fun _ => radialPoint_zero_left _)
  rw [h0]
  change _ - pathChain (Path.refl squareCentre) + _ = _
  rw [pathChain_refl, sub_add_cancel]
  rfl

theorem cappedCylinderChain_boundary_mem :
    ((singularComplex (Fin 2 → unitInterval)).d 2 1).hom cappedCylinderChain ∈
      supportedChainSubmodule (Cube.boundary (Fin 2)) 1 := by
  rw [cappedCylinderChain_boundary]
  exact subtypeInclusion_chain_mem _ 1 _

theorem fundamentalSquareChain_boundary_mem :
    ((singularComplex (Fin 2 → unitInterval)).d 2 1).hom
        _root_.Hurewicz.DegreeTwo.fundamentalSquareChain ∈
      supportedChainSubmodule (Cube.boundary (Fin 2)) 1 := by
  rw [← inducedChain_sideChain]
  exact subtypeInclusion_chain_mem _ 1 _

/-- The capped radial cylinder and the square have the same class in `H₂(I², ∂I²)`. -/
theorem cappedCylinder_eq_square :
    relativeHomologyClass (Cube.boundary (Fin 2)) 2 cappedCylinderChain
        cappedCylinderChain_boundary_mem =
      relativeHomologyClass (Cube.boundary (Fin 2)) 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain
        fundamentalSquareChain_boundary_mem := by
  have hinj := pairConnecting_injective (Cube.boundary (Fin 2)) 1
    (_root_.SingularHomology.contractible_homology_subsingleton _ 2 (by norm_num))
  apply hinj
  rw [pairConnecting_relativeHomologyClass' _ 1 _ _
      (ModuleHomology.mkCycle _ 1 (pathChain boundaryLoop) (boundaryOne_loop _))
      cappedCylinderChain_boundary.symm,
    pairConnecting_relativeHomologyClass' _ 1 _ _
      (ModuleHomology.mkCycle _ 1 sideChain sideChain_cycle) inducedChain_sideChain,
    sideChain_class]
  rfl

/-- `(Φ₁)_* κ = j[ℙ¹]`. -/
theorem polarMap_one_degree :
    relativeHomologyMap (polarMap 1) (polarMap_boundary 1) 2 cylinderClass =
      relativeProjectionHomologyMap poles 2 positiveClass := by
  have hk : Set.MapsTo radialPoint cylinderBoundary (squareMap ⁻¹' poles) := fun p hp => by
    change squareMap.comp radialPoint p ∈ poles
    rw [squareMap_comp_radialPoint]
    exact polarMap_boundary 1 hp
  have hsq : Set.MapsTo squareMap (squareMap ⁻¹' poles) poles := fun _ hx => hx
  have hbd : Cube.boundary (Fin 2) ⊆ squareMap ⁻¹' poles := fun x hx => by
    change squareMap x ∈ poles
    rw [squareMap_boundary x hx]
    exact Or.inr rfl
  have hc : squareCentre ∈ squareMap ⁻¹' poles := by
    change squareMap squareCentre ∈ poles
    left
    rw [squareMap_apply, zeroPole]
    congr 1
    funext i
    fin_cases i <;> simp [squareVector, squareCentre]
  have hcap : ((singularComplex (Fin 2 → unitInterval)).d 2 1).hom cappedCylinderChain ∈
      supportedChainSubmodule (squareMap ⁻¹' poles) 1 :=
    supportedChainSubmodule_mono hbd 1 cappedCylinderChain_boundary_mem
  have hsqc : ((singularComplex (Fin 2 → unitInterval)).d 2 1).hom
      _root_.Hurewicz.DegreeTwo.fundamentalSquareChain ∈ supportedChainSubmodule (squareMap ⁻¹' poles) 1 :=
    supportedChainSubmodule_mono hbd 1 fundamentalSquareChain_boundary_mem
  have e1 := relativeHomologyMap_comp_apply radialPoint squareMap hk hsq (hsq.comp hk) 2 cylinderClass
  have e2 : relativeHomologyMap radialPoint hk 2 cylinderClass =
      relativeHomologyClass (squareMap ⁻¹' poles) 2 cappedCylinderChain hcap := by
    rw [cylinderClass_eq, relativeHomologyMap_relativeHomologyClass]
    refine relativeHomologyClass_congr' _ _ ?_
    rw [cappedCylinderChain, sub_add_cancel_left]
    refine Submodule.neg_mem _ ?_
    refine simplexChain_mem_supported _ 2 _ ?_
    rintro _ ⟨_, rfl⟩
    exact hc
  have e3 : relativeHomologyClass (squareMap ⁻¹' poles) 2 cappedCylinderChain hcap =
      relativeHomologyClass (squareMap ⁻¹' poles) 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain
        hsqc := by
    rw [← restriction_relativeHomologyClass hbd 2 _ cappedCylinderChain_boundary_mem,
      ← restriction_relativeHomologyClass hbd 2 _ fundamentalSquareChain_boundary_mem,
      cappedCylinder_eq_square]
  rw [relativeHomologyMap_congr squareMap_comp_radialPoint.symm _ (hsq.comp hk) 2, ← e1, e2, e3,
    relativeHomologyMap_relativeHomologyClass, positiveClass, relativeProjectionHomologyMap_cycleClass]
  rfl

/-- The map `(t, s) ↦ (t, ns)` of the cylinder. -/
def cylinderMul (n : ℤ) : C(unitInterval × Circle, unitInterval × Circle) :=
  (ContinuousMap.id unitInterval).prodMap (circleMul n)

theorem cylinderMul_boundary (n : ℤ) : Set.MapsTo (cylinderMul n) cylinderBoundary cylinderBoundary :=
  fun _ hp => hp

theorem polarMap_eq_comp (n : ℤ) : polarMap n = (polarMap 1).comp (cylinderMul n) := by
  ext1 p
  rw [ContinuousMap.comp_apply, polarMap_apply, polarMap_apply]
  congr 1
  simp only [polarVector, cylinderMul, circleMul, ContinuousMap.prodMap_apply,
    ContinuousMap.coe_mk, one_zsmul]
  rfl

/-- `(t, s) ↦ (t, ns)` multiplies the cylinder class by `n`. -/
theorem cylinderMul_cylinderClass (n : ℤ) :
    relativeHomologyMap (cylinderMul n) (cylinderMul_boundary n) 2 cylinderClass = n • cylinderClass := by
  apply pairConnecting_injective cylinderBoundary 1 cylinder_homology_two_subsingleton
  have hnat := LinearMap.congr_fun
    (pairConnecting_naturality (cylinderMul n) (cylinderMul_boundary n) 1) cylinderClass
  simp only [LinearMap.comp_apply] at hnat
  rw [← hnat, map_zsmul, pairConnecting_cylinderClass, map_sub, singularHomologyMap_comp_apply',
    singularHomologyMap_comp_apply']
  have ht : (pairRestrict (cylinderMul n) (cylinderMul_boundary n)).comp topCircle =
      topCircle.comp (circleMul n) := by
    ext1 s; rfl
  have hb : (pairRestrict (cylinderMul n) (cylinderMul_boundary n)).comp bottomCircle =
      bottomCircle.comp (circleMul n) := by
    ext1 s; rfl
  rw [ht, hb, ← singularHomologyMap_comp_apply', ← singularHomologyMap_comp_apply',
    circleMul_circleClass, map_zsmul, map_zsmul, zsmul_sub]

theorem polarMap_degree (n : ℤ) :
    relativeHomologyMap (polarMap n) (polarMap_boundary n) 2 cylinderClass =
      n • relativeProjectionHomologyMap poles 2 positiveClass := by
  rw [relativeHomologyMap_congr (polarMap_eq_comp n) _
      ((polarMap_boundary 1).comp (cylinderMul_boundary n)) 2,
    ← relativeHomologyMap_comp_apply (cylinderMul n) (polarMap 1) (cylinderMul_boundary n)
      (polarMap_boundary 1), cylinderMul_cylinderClass, map_zsmul, polarMap_one_degree]

/-! ### Characters of the torus -/

/-- The character `y ↦ ∑ aᵢ yᵢ` of the torus `(S¹)ᵐ`. -/
def torusCharacter (m : ℕ) (a : Fin m → ℤ) : C(_root_.PeriodTorusHigherHomology.ProductTorus m, Circle) :=
  ⟨fun y => ∑ i, a i • y i,
    continuous_finsetSum _ fun i _ => (continuous_apply i).zsmul (a i)⟩

theorem torusCharacter_apply (m : ℕ) (a : Fin m → ℤ)
    (y : _root_.PeriodTorusHigherHomology.ProductTorus m) :
    torusCharacter m a y = ∑ i, a i • y i := rfl

theorem torusCharacter_loop (m : ℕ) (a v : Fin m → ℤ) (s : Circle) :
    torusCharacter m a (_root_.PeriodTorusHigherHomology.coordinateCircleMap v s) =
      (∑ i, a i * v i) • s := by
  rw [torusCharacter_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.PeriodTorusHigherHomology.coordinateCircleMap_apply, mul_smul]

/-- The character on the image of a real vector. -/
theorem torusCharacter_coordinateProjection (m : ℕ) (a : Fin m → ℤ) (x : Fin m → ℝ) :
    torusCharacter m a (_root_.PeriodTorusHigherHomology.coordinateProjection m x) =
      ((∑ i, (a i : ℝ) * x i : ℝ) : Circle) := by
  rw [torusCharacter_apply]
  have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun i : Fin m => (a i : ℝ) * x i) Finset.univ
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  change a i • ((x i : ℝ) : Circle) = (((a i : ℝ) * x i : ℝ) : Circle)
  rw [← zsmul_eq_mul]
  rfl

theorem torusCharacter_primitive_kernel (m : ℕ) (a : Fin m → ℤ)
    (ha : ∃ v : Fin m → ℤ, ∑ i, a i * v i = 1) :
    IsConnected {y : _root_.PeriodTorusHigherHomology.ProductTorus m | torusCharacter m a y = 0} := by
  obtain ⟨v, hv⟩ := ha
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, (a i : ℝ) * x i
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hL : _root_.IsConnected (LinearMap.ker φ : Set (Fin m → ℝ)) :=
    ⟨⟨0, Submodule.zero_mem _⟩, (Submodule.convex _).isPreconnected⟩
  have hcont : Continuous (_root_.PeriodTorusHigherHomology.coordinateProjection m) :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  convert hL.image _ hcont.continuousOn using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ : ∃ x, _root_.PeriodTorusHigherHomology.coordinateProjection m x = y :=
      ⟨fun i => (QuotientAddGroup.mk_surjective (y i)).choose, funext fun i =>
        (QuotientAddGroup.mk_surjective (y i)).choose_spec⟩
    rw [torusCharacter_coordinateProjection] at hy
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy
    refine ⟨x - (k : ℝ) • fun i => (v i : ℝ), ?_, ?_⟩
    · change ∑ i, (a i : ℝ) * (x - (k : ℝ) • fun i => (v i : ℝ)) i = 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i, (a i : ℝ) * ((k : ℝ) * (v i : ℝ)) = k := by
        have : ∑ i, (a i : ℝ) * (v i : ℝ) = 1 := by exact_mod_cast hv
        calc ∑ i, (a i : ℝ) * ((k : ℝ) * (v i : ℝ)) = k * ∑ i, (a i : ℝ) * (v i : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = k := by rw [this, mul_one]
      rw [h1, ← hk]
      simp
    · rw [map_sub]
      have : _root_.PeriodTorusHigherHomology.coordinateProjection m
          ((k : ℝ) • fun i => (v i : ℝ)) = 0 := by
        funext i
        change (((k : ℝ) * (v i : ℝ) : ℝ) : Circle) = 0
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨k * v i, by simp⟩
      rw [this, sub_zero]
  · rintro ⟨x, hx, rfl⟩
    rw [torusCharacter_coordinateProjection]
    change (((∑ i, (a i : ℝ) * x i : ℝ)) : Circle) = 0
    have hx' : ∑ i, (a i : ℝ) * x i = 0 := hx
    rw [hx']
    rfl


/-! ### The projective line is Hausdorff -/

/-- The Hermitian coordinates `(|v₀|², v₀ v̄₁) / ‖v‖²` of a nonzero vector. -/
def hermitianCoordinates (v : Fin 2 → ℂ) : ℝ × ℂ :=
  (Complex.normSq (v 0) / (Complex.normSq (v 0) + Complex.normSq (v 1)),
    v 0 * (starRingEnd ℂ) (v 1) / ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ))

theorem normSq_add_pos {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
  by_contra h
  push Not at h
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 1)
  have a : v 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have b : v 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  apply hv
  funext i
  fin_cases i
  · exact a
  · exact b

theorem hermitianCoordinates_smul (v : Fin 2 → ℂ) (c : ℂ) (hc : c ≠ 0) :
    hermitianCoordinates (c • v) = hermitianCoordinates v := by
  have hcn : Complex.normSq c ≠ 0 := by simpa using hc
  simp only [hermitianCoordinates, Pi.smul_apply, smul_eq_mul, map_mul]
  ext
  · simp only
    rw [← mul_add, mul_div_mul_left _ _ hcn]
  · simp only
    rw [← mul_add]
    push_cast
    rw [show c * v 0 * ((starRingEnd ℂ) c * (starRingEnd ℂ) (v 1)) =
      (c * (starRingEnd ℂ) c) * (v 0 * (starRingEnd ℂ) (v 1)) by ring, Complex.mul_conj]
    have : (Complex.normSq c : ℂ) ≠ 0 := by exact_mod_cast hcn
    rw [mul_div_mul_left _ _ this]

/-- The Hermitian coordinates of a point of `ℙ¹`. -/
def lineCoordinates : Line → ℝ × ℂ :=
  Projectivization.lift (fun v => hermitianCoordinates v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
    exact hermitianCoordinates_smul b t (by rintro rfl; exact ha (by simp)))

theorem lineCoordinates_mk (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    lineCoordinates (Projectivization.mk ℂ v hv) = hermitianCoordinates v := rfl

theorem continuous_lineCoordinates : Continuous lineCoordinates := by
  refine continuous_coinduced_dom.mpr ?_
  change Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => hermitianCoordinates v.1
  have c0 : Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have c1 : Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have n0 := Complex.continuous_normSq.comp c0
  have n1 := Complex.continuous_normSq.comp c1
  have hN : Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
      Complex.normSq (v.1 0) + Complex.normSq (v.1 1) := n0.add n1
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.div n0 hN fun v => (normSq_add_pos v.2).ne'
  · refine Continuous.div (c0.mul (Complex.continuous_conj.comp c1))
      (Complex.continuous_ofReal.comp hN) fun v => ?_
    exact_mod_cast (normSq_add_pos v.2).ne'

theorem lineCoordinates_injective : Function.Injective lineCoordinates := by
  intro x y e
  induction x using Projectivization.ind with | h v hv => ?_
  induction y using Projectivization.ind with | h w hw => ?_
  rw [lineCoordinates_mk, lineCoordinates_mk] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [hermitianCoordinates] at e1 e2
  have hNv := normSq_add_pos hv
  have hNw := normSq_add_pos hw
  rw [mk_eq_mk_iff_minor]
  by_cases hv1 : v 1 = 0
  · -- then `|v₀|² / ‖v‖² = 1`, forcing `w₁ = 0`
    have hv0 : v 0 ≠ 0 := by
      intro h; apply hv; funext i; fin_cases i <;> simp [h, hv1]
    have h1 : Complex.normSq (v 0) / (Complex.normSq (v 0) + Complex.normSq (v 1)) = 1 := by
      rw [hv1, map_zero, add_zero, div_self (by simpa using hv0)]
    rw [h1, eq_div_iff hNw.ne', one_mul] at e1
    have hw1 : w 1 = 0 := by
      have : Complex.normSq (w 1) = 0 := by linarith
      exact Complex.normSq_eq_zero.mp this
    rw [hv1, hw1, mul_zero, zero_mul]
  · have hw1 : w 1 ≠ 0 := by
      intro hw1
      have hw0 : w 0 ≠ 0 := by
        intro h; apply hw; funext i; fin_cases i <;> simp [h, hw1]
      have h1 : Complex.normSq (w 0) / (Complex.normSq (w 0) + Complex.normSq (w 1)) = 1 := by
        rw [hw1, map_zero, add_zero, div_self (by simpa using hw0)]
      rw [h1, div_eq_iff hNv.ne', one_mul] at e1
      have : Complex.normSq (v 1) = 0 := by linarith
      exact hv1 (Complex.normSq_eq_zero.mp this)
    -- the second coordinates divided by `|v₁|² / ‖v‖²` give `v₀ / v₁`
    have hs1 : Complex.normSq (v 1) / (Complex.normSq (v 0) + Complex.normSq (v 1)) =
        Complex.normSq (w 1) / (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
      have a : Complex.normSq (v 1) / (Complex.normSq (v 0) + Complex.normSq (v 1)) =
          1 - Complex.normSq (v 0) / (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
        field_simp; ring
      have b : Complex.normSq (w 1) / (Complex.normSq (w 0) + Complex.normSq (w 1)) =
          1 - Complex.normSq (w 0) / (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
        field_simp; ring
      rw [a, b, e1]
    have hv1n : Complex.normSq (v 1) ≠ 0 := by simpa using hv1
    have hw1n : Complex.normSq (w 1) ≠ 0 := by simpa using hw1
    have hNv' : ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hNv.ne'
    have hNw' : ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hNw.ne'
    have hs1' : ((Complex.normSq (v 1) : ℝ) : ℂ) / ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) =
        ((Complex.normSq (w 1) : ℝ) : ℂ) / ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_div, hs1]
    have hc1 : ((Complex.normSq (v 1) : ℝ) : ℂ) = v 1 * (starRingEnd ℂ) (v 1) :=
      (Complex.mul_conj (v 1)).symm
    have hc2 : ((Complex.normSq (w 1) : ℝ) : ℂ) = w 1 * (starRingEnd ℂ) (w 1) :=
      (Complex.mul_conj (w 1)).symm
    rw [hc1, hc2] at hs1'
    have hcv : (starRingEnd ℂ) (v 1) ≠ 0 := by simpa using hv1
    have hcw : (starRingEnd ℂ) (w 1) ≠ 0 := by simpa using hw1
    -- `v₀ / v₁ = (second coordinate) / (|v₁|² / ‖v‖²)`
    have key : v 0 / v 1 = w 0 / w 1 := by
      have hv' : v 0 / v 1 = (v 0 * (starRingEnd ℂ) (v 1) /
          ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ)) /
          (v 1 * (starRingEnd ℂ) (v 1) / ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ)) := by
        field_simp
      have hw' : w 0 / w 1 = (w 0 * (starRingEnd ℂ) (w 1) /
          ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ)) /
          (w 1 * (starRingEnd ℂ) (w 1) / ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ)) := by
        field_simp
      rw [hv', hw', e2, hs1']
    field_simp at key
    linear_combination key

instance t2Space_line : T2Space Line :=
  T2Space.of_injective_continuous lineCoordinates_injective continuous_lineCoordinates

/-! ### The polar map collapses exactly the two boundary circles -/

theorem polarMap_one_eq_iff (p q : unitInterval × Circle) :
    polarMap 1 p = polarMap 1 q ↔ p = q ∨ (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = 1 ∧ q.1 = 1) := by
  obtain ⟨⟨t, ht⟩, s⟩ := p
  obtain ⟨⟨u, hu⟩, r⟩ := q
  constructor
  · intro h
    rw [polarMap_apply, polarMap_apply, mk_eq_mk_iff_minor] at h
    simp only [polarVector, one_zsmul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hs : ‖(AddCircle.toCircle s : ℂ)‖ = 1 := Circle.norm_coe _
    have hr : ‖(AddCircle.toCircle r : ℂ)‖ = 1 := Circle.norm_coe _
    -- the norms give `t (1 - u) = u (1 - t)`
    have hn := congrArg norm h
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, hr, mul_one] at hn
    rw [abs_of_nonneg ht.1, abs_of_nonneg hu.1, abs_of_nonneg (by linarith [hu.2]),
      abs_of_nonneg (by linarith [ht.2])] at hn
    have htu : t = u := by nlinarith
    subst htu
    by_cases h0 : t = 0
    · right; left; exact ⟨Subtype.ext h0, Subtype.ext h0⟩
    by_cases h1 : t = 1
    · right; right; exact ⟨Subtype.ext h1, Subtype.ext h1⟩
    left
    have hne : ((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ ?_ <;> norm_cast
      exact sub_ne_zero.mpr (Ne.symm h1)
    have hsr : (AddCircle.toCircle s : ℂ) = AddCircle.toCircle r := by
      have : ((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) * (AddCircle.toCircle s : ℂ) =
          ((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) * (AddCircle.toCircle r : ℂ) := by
        linear_combination h
      exact mul_left_cancel₀ hne this
    have := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Circle.ext hsr)
    subst this
    rfl
  · rintro (h | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [h]
    · rw [show ((⟨t, ht⟩ : unitInterval), s) = (0, s) from Prod.ext h0 rfl,
        show ((⟨u, hu⟩ : unitInterval), r) = (0, r) from Prod.ext h1 rfl,
        polarMap_zero_left, polarMap_zero_left]
    · rw [show ((⟨t, ht⟩ : unitInterval), s) = (1, s) from Prod.ext h0 rfl,
        show ((⟨u, hu⟩ : unitInterval), r) = (1, r) from Prod.ext h1 rfl,
        polarMap_one_left, polarMap_one_left]

theorem toCircle_surjective : Function.Surjective (AddCircle.toCircle : Circle → _root_.Circle) := by
  intro z
  refine ⟨((z : ℂ).arg / (2 * Real.pi) : ℝ), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  have : 2 * Real.pi / 1 * ((z : ℂ).arg / (2 * Real.pi)) = (z : ℂ).arg := by
    field_simp
  rw [this]
  exact Circle.exp_arg z

theorem polarMap_one_surjective : Function.Surjective (polarMap 1) := by
  intro x
  induction x using Projectivization.ind with | h v hv => ?_
  by_cases hv1 : v 1 = 0
  · refine ⟨(1, 0), ?_⟩
    rw [polarMap_one_left, infinityPole]
    symm
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [hv1]
  · set w := v 0 / v 1 with hw
    have hwv : v 0 = w * v 1 := by rw [hw]; field_simp
    set t : ℝ := ‖w‖ / (1 + ‖w‖) with htdef
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [htdef, div_le_one (by positivity)]; linarith
    refine ⟨(⟨t, ht0, ht1⟩, ((w.arg / (2 * Real.pi) : ℝ) : Circle)), ?_⟩
    rw [polarMap_apply, mk_eq_mk_iff_minor]
    simp only [polarVector, one_zsmul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he : (AddCircle.toCircle ((w.arg / (2 * Real.pi) : ℝ) : Circle) : ℂ) =
        Complex.exp (w.arg * Complex.I) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 2
      field_simp
    rw [he, hwv]
    have hw' : w = ‖w‖ * Complex.exp (w.arg * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hpos : (1 + ‖w‖ : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + ‖w‖ := by positivity
      exact_mod_cast this.ne'
    change ((t : ℝ) : ℂ) * Complex.exp (w.arg * Complex.I) * v 1 = ((1 - t : ℝ) : ℂ) * (w * v 1)
    conv_rhs => rw [hw']
    rw [htdef]
    push_cast
    field_simp
    ring

theorem isQuotientMap_polarMap_one : IsQuotientMap (polarMap 1) :=
  IsClosedMap.isQuotientMap (polarMap 1).continuous.isClosedMap (polarMap 1).continuous
    polarMap_one_surjective

/-- The cylinder with its two boundary circles collapsed separately is `ℙ¹`. -/
def twoPoleQuotientHomeo : Quotient (Setoid.ker (polarMap 1)) ≃ₜ Line :=
  isQuotientMap_polarMap_one.homeomorph

theorem twoPoleQuotientHomeo_mk (p : unitInterval × Circle) :
    twoPoleQuotientHomeo (Quotient.mk (Setoid.ker (polarMap 1)) p) = polarMap 1 p := rfl

theorem torusCharacter_surjective (m : ℕ) (a : Fin m → ℤ)
    (ha : ∃ v : Fin m → ℤ, ∑ i, a i * v i = 1) : Function.Surjective (torusCharacter m a) := by
  obtain ⟨v, hv⟩ := ha
  intro s
  exact ⟨_root_.PeriodTorusHigherHomology.coordinateCircleMap v s, by
    rw [torusCharacter_loop, hv, one_smul]⟩

/-- A primitive character identifies the torus modulo its fibres with the circle. -/
def characterQuotientHomeo (m : ℕ) (a : Fin m → ℤ)
    (ha : ∃ v : Fin m → ℤ, ∑ i, a i * v i = 1) :
    Quotient (Setoid.ker (torusCharacter m a)) ≃ₜ Circle :=
  (IsClosedMap.isQuotientMap (torusCharacter m a).continuous.isClosedMap
    (torusCharacter m a).continuous (torusCharacter_surjective m a ha)).homeomorph

theorem characterQuotientHomeo_mk (m : ℕ) (a : Fin m → ℤ)
    (ha : ∃ v : Fin m → ℤ, ∑ i, a i * v i = 1) (y : _root_.PeriodTorusHigherHomology.ProductTorus m) :
    characterQuotientHomeo m a ha (Quotient.mk (Setoid.ker (torusCharacter m a)) y) = torusCharacter m a y :=
  rfl

end SingularHomology.ProjectiveLineCylinder
